import Neume.congruent.Congruent
import Neume.Power
open Neumatic
variable {Neume : Type} [Neumatic Neume]

/-- 谱幂同余律 -/
theorem power_congruence (X Y: Neume) (n k : Nat) (mod : X ≡_n Y) : X ^ k ≡_n Y ^ k :=
  match k with
  |0 => Congruent.reflexivity n <>
  |j + 1 => (by
    rw [(neume_power_concatenation X j 1).symm, (neume_power_concatenation Y j 1).symm, neume_power_one, neume_power_one]
    exact Congruent.concatenation n (X^j) (Y^j) X Y (power_congruence X Y n j mod) mod
  )

/-- 谱幂加深律 -/
theorem power_deeper (X A B : Neume) (m n : Nat) (unskippable : Unskippable X) (mod : A ≡_m B)
: X ^ n * A ≡_(m + n) X ^ n * B :=
  match n with
  |0 =>(by
    rw [neume_power_zero, skip_concatenation, skip_concatenation, Nat.add_zero]
    exact mod
  )
  |k + 1 =>(by
    rw [Nat.add_comm k 1, (neume_power_concatenation X 1 k).symm, neume_power_one, concatenation_associativity X (X ^ k) A,
    concatenation_associativity X (X ^ k) B, Nat.add_comm 1 k, (Nat.add_assoc m k 1).symm]
    exact Congruent.deeper (m + k) X (X ^ k * A) (X ^ k * B) unskippable (power_deeper X A B m k unskippable mod)
  )

/-- 谱幂渐稳律 -/
theorem power_steady (X : Neume) (n : Nat) (unskippable : Unskippable X): [X]? ^ n ≡_n [X]? ^ (n + 1) := match n with
  |0 => Congruent.zero ([X]? ^ 0) ([X]? ^ 1)
  |k + 1 =>(by
    have known : [X]? ^ k ≡_k [X]? ^ (k + 1) := power_steady X k unskippable
    have inside : X * [X]? ^ k ≡_(k + 1) X * [X]? ^ (k + 1) := Congruent.deeper k X ([X]? ^ k) ([X]? ^ (k + 1)) unskippable known
    rw [skippable_power X k, skippable_power X (k + 1)] -- [X * [X]? ^k]? ≡ [X * [X]? ^ (k + 1)]?
    exact skippable_congruence (k + 1) (X * [X]? ^ k) (X * [X]? ^ (k + 1)) inside
  )