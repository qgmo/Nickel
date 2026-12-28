import Neume.Optional
open Neumatic
variable {Neume : Type} [Neumatic Neume]

def Neumatic.power (X : Neume) : Nat -> Neume := fun n : Nat => match n with
  | 0 => <>
  | k + 1 => X * power X k

instance : Pow Neume Nat := ⟨power⟩

theorem neume_power_zero (X : Neume) : X ^ 0 = <> := @rfl Neume <>

theorem neume_power_one (X : Neume) : X ^ 1 = X := by exact (skip_law X)

/-- 同底谱幂连接律 -/
theorem neume_power_concatenation (X : Neume) (m n : Nat) : X ^ m * X ^ n = X ^ (m + n) :=
  match m with
  | 0 => (by
    rw [neume_power_zero X, skip_concatenation]
    simp
  )
  | k + 1 => (by
    have eq : X ^ (k + 1) = X ^ k * X ^ 1 := by rw [neume_power_concatenation X k 1]
    rw [eq, concatenation_associativity]
    have eq2 : X ^ 1 * X ^ n = X ^ (1 + n) := (by
      rw [neume_power_one X, Nat.add_comm]
      exact @rfl Neume (X ^ (n + 1))
    )
    rw [eq2]
    rw [neume_power_concatenation, Nat.add_assoc]
  )

/-- 忽略幂律 -/
theorem skip_power (n : Nat) : <> ^ n = (<> : Neume) :=
  match n with
  | 0 => neume_power_zero <>
  | k + 1 => by rw[(neume_power_concatenation <> k 1).symm, neume_power_one <>, skip_law, skip_power]

/-- 终止幂律 -/
theorem terminal_power (X : Neume) (terminal : Terminal X) (n : Nat) (require : n > 0) : X ^ n = X :=
  match n with
  | 1 => neume_power_one X
  | k + 1 => by rw [Nat.add_comm,(neume_power_concatenation X 1 k).symm, neume_power_one, terminal]

/-- 谱幂乘方律 -/
theorem neume_power_multiply (X : Neume) (m n: Nat) : (X ^ m) ^ n = X ^ (m * n) :=
  match n with
  | 0 => (by
    rw [neume_power_zero (X ^ m)]
    simp
    rw [neume_power_zero]
  )
  | k + 1 =>(by
    rw [Nat.mul_succ, (neume_power_concatenation X (m * k) m).symm, (neume_power_concatenation (X^m) k 1).symm,
    neume_power_one, neume_power_multiply]
  )

/-- 兜底幂律-/
theorem catch_all_power (X : Neume) (catch_all : CatchAll X) (n : Nat) : CatchAll (X^n) := match n with
  | 0 => skip_catch_all
  | k + 1 =>(by
    rw [(neume_power_concatenation X k 1).symm, neume_power_one]
    exact catch_all_concatenation (X^k) X (catch_all_power X catch_all k) catch_all
  )

/-- 谱幂遮蔽律 -/
theorem power_shadowing (X : Neume) (m n: Nat) (not_zero: n>0) : Shadow (X^m) (X^n) := by
  rw [shadow_equivalence]
  unfold AdjacentShadow
  exact match Classical.em (CatchAll X) with
  | Or.inl catch_all => catch_all_power X catch_all m (X^n)
  | Or.inr no_catch_all => match m with
    | 0 => by rw [neume_power_zero, skip_catch_all]
    | k + 1 => match n with
      | s + 1 => (by
        rw[(Nat.add_comm k 1), (Nat.add_comm s 1), (neume_power_concatenation X 1 k).symm,
        (neume_power_concatenation X 1 s).symm, neume_power_one]
        have shadow : Shadow (X * X ^ k) (X * X ^ s) := shadowing X (X ^ k) (X ^ s) (Or.inl no_catch_all)
        rw [shadow_equivalence] at shadow
        exact shadow
      )

theorem skippable_power (X: Neume) (n : Nat) : [X]? ^ (n + 1) = [X * [X]? ^ n]? :=
  match Classical.em (CatchAll X) with
  |Or.inl catch_all => (by
    rw [catch_all, catch_all_concatenation X (X^n) catch_all (catch_all_power X catch_all n)]
    have eq: X * X ^ n = X ^ 1 * X ^ n := by rw[neume_power_one]
    rw [eq, neume_power_concatenation, Nat.add_comm]
  )
  |Or.inr no_catch_all =>(by
    rw [Nat.add_comm,(neume_power_concatenation (X 丨 <>) 1 n).symm, neume_power_one,
      neume_distributivity X <> ([X]? ^ n) no_catch_all, skip_concatenation]
    exact match n with
    | 0 => by rw [neume_power_zero]
    | k + 1 => (by
      have shadow : Shadow (X * [X]? ^ (k + 1)) (X * [X]? ^ k) := shadowing X ([X]? ^ (k + 1)) ([X]? ^ k) (Or.inl no_catch_all)
      rw [shadow_equivalence] at shadow
      have replace_tail (A : Neume) : A 丨 [X]? ^ (k + 1) = A 丨 X * [X]? ^ k 丨 <> := by rw [skippable_power X k]
      rw [replace_tail, ← or_associativity, shadow]
    )
  )