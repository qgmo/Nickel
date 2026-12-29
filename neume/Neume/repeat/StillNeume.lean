import Neume.repeat.SteadySequence
import Neume.congruent.Operators
import Neume.congruent.Terminal
open Neumatic
variable {Neume : Type} [Neumatic Neume]

/-- 渐稳谱列在谱列同余意义上等价 -/
instance : Setoid (SteadySequence Neume) :={
  r:= SequenceCongruent
  iseqv := {
    refl := fun S => sequence_reflexivity S
    symm := fun {S T} => sequence_symmetry S T
    trans := fun {S T U} => sequence_transitivity S T U
  }
}

/-- 息谱 -/
def StillNeume (Neume : Type) [Neumatic Neume]: Type :=  Quotient (inferInstance : Setoid (SteadySequence Neume))

/-- 常息谱 -/
def ConstantStill (X : Neume): StillNeume Neume := Quotient.mk' (ConstantSequence X)

/-- 息谱连接 -/
instance : Mul (StillNeume Neume) := {
  mul:= fun A B => Quotient.liftOn₂ A B (fun S T => Quotient.mk' (S * T)) (fun S1 T1 S2 T2 eq1 eq2 =>(
    have eq : S1 * T1 ≡ S2 * T2 := fun n : Nat =>
      Congruent.concatenation n (S1.neume n) (S2.neume n) (T1.neume n) (T2.neume n) (eq1 n) (eq2 n)
    Quotient.sound eq
  ))
}

/-- 息谱或 -/
instance : OrOp (StillNeume Neume) := {
  or:= fun A B => Quotient.liftOn₂ A B (fun S T => Quotient.mk' (S 丨 T)) (fun S1 T1 S2 T2 eq1 eq2 =>(
    have eq : S1 丨 T1 ≡ S2 丨 T2 := fun n : Nat =>
      Congruent.or n (S1.neume n) (S2.neume n) (T1.neume n) (T2.neume n) (eq1 n) (eq2 n)
    Quotient.sound eq
  ))
}

/-- 息谱兜底判定律 -/
theorem still_catch_all_criterion (S : SteadySequence Neume) :
CatchAll (Neume := StillNeume Neume) (Quotient.mk' S) ↔ CatchAll (S.neume 1) :=
  have can_to : CatchAll (Neume := StillNeume Neume) (Quotient.mk' S) -> CatchAll (S.neume 1) := fun catch_all Y =>(by
    have mod : S 丨 ConstantSequence Y ≡ S := Quotient.exact (catch_all (ConstantStill Y))
    have mod1 : S.neume 1 丨 Y ≡_1 S.neume 1 := mod 1
    have shadow : Shadow (S.neume 1) (S.neume 1 丨 Y) := (congruence_shadow 1 (S.neume 1 丨 Y) (S.neume 1) Nat.one_pos mod1).left.right
    rw [shadow_equivalence] at shadow
    unfold AdjacentShadow at shadow
    rw [(or_associativity (S.neume 1) (S.neume 1) Y).symm, or_idempotence] at shadow
    exact shadow
  )
  have can_from : CatchAll (S.neume 1) -> CatchAll (Neume := StillNeume Neume) (Quotient.mk' S) := fun catch_all A =>(
    Quotient.inductionOn A (fun T =>(
      have mod : S 丨 T ≡ S := fun n : Nat => match n with
        |0 => Congruent.zero (S.neume 0 丨 T.neume 0) (S.neume 0)
        |k + 1 =>(by
          have catch_all_k : CatchAll (S.neume (k + 1)) := (steady_catch_all S k).mp catch_all
          have eq : S.neume (k + 1) 丨 T.neume (k + 1) = S.neume (k + 1) := catch_all_k (T.neume (k + 1))
          show S.neume (k + 1) 丨 T.neume (k + 1) ≡_(k + 1) S.neume (k + 1)
          rw [eq]
          exact Congruent.reflexivity (k + 1) (S.neume (k + 1))
        )
      Quotient.sound mod
    ))
  )
  Iff.intro can_to can_from

-- 息谱的公理

/-- 息谱算子不等律 -/
theorem still_operator_distinctness : ConstantStill (# : Neume) ≠ ConstantStill <> := fun if_eq =>
  have mod : (ConstantSequence (# : Neume)) ≡ (ConstantSequence <>) := Quotient.exact if_eq
  have eq : (# : Neume) ≡_1 <> := mod 1
  absurd eq (operator_incongruence 1 Nat.one_pos)

/-- 息谱连接结合律 -/
theorem still_concatenation_associativity (A B C: StillNeume Neume) : <A * B> * C = A * <B * C> :=
  Quotient.inductionOn₃ A B C (fun S T U => (
    have eq : <S * T> * U ≡ S * <T * U> := fun n : Nat => (by
      show <S.neume n * T.neume n> * U.neume n ≡_n S.neume n * <T.neume n * U.neume n>
      rw [concatenation_associativity]
      exact Congruent.reflexivity n (S.neume n * <T.neume n * U.neume n>)
    )
    Quotient.sound eq
  ))

/-- 息谱忽略律 -/
theorem still_skip_law (A : StillNeume Neume) : Absorb A (ConstantStill <>) :=
  Quotient.inductionOn A (fun S => (
    have eq : S * (ConstantSequence <>) ≡ S := fun n : Nat => (by
      show S.neume n * <> ≡_n S.neume n
      rw [skip_law]
      exact Congruent.reflexivity n (S.neume n)
    )
    Quotient.sound eq
  ))

/-- 息谱收尾律 -/
theorem still_closing_law : Terminal (ConstantStill ($ : Neume)) := by
  intro X
  exact Quotient.inductionOn X (fun S => (
    have eq : (ConstantSequence $) * S ≡ (ConstantSequence $) := fun n : Nat =>(by
      show $ * S.neume n ≡_n $
      rw [closing_law]
      exact Congruent.reflexivity n $
    )
    Quotient.sound eq
  ))

/-- 息谱截止律 -/
theorem still_cutoff_law : Terminal (ConstantStill (! : Neume)) := by
  intro X
  exact Quotient.inductionOn X (fun S => (
    have eq : (ConstantSequence !) * S ≡ (ConstantSequence !) := fun n : Nat =>(by
      show ! * S.neume n ≡_n ! ;
      rw [cutoff_law]
      exact Congruent.reflexivity n !
    )
    Quotient.sound eq
  ))

/-- 息谱或结合律 -/
theorem still_or_associativity (X Y Z : StillNeume Neume) : <X 丨 Y> 丨 Z = X 丨 <Y 丨 Z> :=
  Quotient.inductionOn₃ X Y Z (fun S T U => (
    have eq : <S 丨 T> 丨 U ≡ S 丨 <T 丨 U> := fun n : Nat => (by
      show <S.neume n 丨 T.neume n> 丨 U.neume n ≡_n S.neume n 丨 <T.neume n 丨 U.neume n>
      rw [or_associativity]
      exact Congruent.reflexivity n (S.neume n 丨 <T.neume n 丨 U.neume n>)
    )
    Quotient.sound eq
  ))

/-- 息谱略过律 -/
theorem still_bypass_law : ∀ X : StillNeume Neume, (ConstantStill (# : Neume)) 丨 X = X := by
  intro X
  exact Quotient.inductionOn X (fun S => (
    have eq : (ConstantSequence (#)) 丨 S ≡ S := fun n : Nat => (by
      show # 丨 S.neume n ≡_n S.neume n
      rw [bypass_law]
      exact Congruent.reflexivity n (S.neume n)
    )
    Quotient.sound eq
  ))

/-- 息谱终止律 -/
theorem still_terminal_law (X Y : StillNeume Neume) : <X 丨 Y> * (ConstantStill (#)) = <X 丨 Y> * (ConstantStill ($)) -> Terminal X :=
  Quotient.inductionOn₂ X Y (fun S T eq A => Quotient.inductionOn A (fun U =>(
    have mod : S * U ≡ S := fun n : Nat =>(
      have same : <S 丨 T> * ConstantSequence (#) ≡ <S 丨 T> * ConstantSequence ($) := Quotient.exact eq
      have same_n : <S.neume n 丨 T.neume n> * # ≡_n <S.neume n 丨 T.neume n> * $ := same n
      have absorb : CongruentAbsorb n (S.neume n) $ := Congruent.terminal n (S.neume n) (T.neume n) same_n
      have terminal : CongruentTerminal n (S.neume n) := (terminal_congruence_first_criterion n (S.neume n)).mpr absorb
      terminal (U.neume n)
    )
    Quotient.sound mod
  )))

/-- 息谱分配率 -/
theorem still_neume_distributivity (X Y Z: StillNeume Neume) : ¬ CatchAll X -> <X 丨 Y> * Z =   X * Z 丨 Y * Z :=
  Quotient.inductionOn₃ X Y Z (fun S T U no_catch_all =>(
    have mod : <S 丨 T> * U ≡ S * U 丨 T * U := fun n : Nat => match n with
      |0 => Congruent.zero (<S.neume 0 丨 T.neume 0> * U.neume 0) (S.neume 0 * U.neume 0 丨 T.neume 0 * U.neume 0)
      |k + 1 => (by
        have no_catch_all_k : ¬ CatchAll (S.neume (k + 1)) := fun if_catch_all =>(
          have catch_all_1 : CatchAll (S.neume 1) := (steady_catch_all S k).mpr if_catch_all
          no_catch_all ((still_catch_all_criterion S).mpr catch_all_1)
        )
        show <S.neume (k + 1) 丨 T.neume (k + 1)> * U.neume (k + 1) ≡_(k + 1) S.neume (k + 1) * U.neume (k + 1) 丨 T.neume (k + 1) * U.neume (k + 1)
        rw [neume_distributivity (S.neume (k + 1)) (T.neume (k + 1)) (U.neume (k + 1)) no_catch_all_k]
        exact Congruent.reflexivity (k + 1) (S.neume (k + 1) * U.neume (k + 1) 丨 T.neume (k + 1) * U.neume (k + 1))
      )
    Quotient.sound mod
  ))

/-- 息谱跳过律 -/
theorem still_skippable_law (X Y : StillNeume Neume) :
X * (ConstantStill (# : Neume)) 丨 <X 丨 (ConstantStill <>)> * Y = X * (ConstantStill (#)) 丨 Y :=
  Quotient.inductionOn₂ X Y (fun S T => (
    have eq : S * (ConstantSequence (#)) 丨 <S 丨 (ConstantSequence <>)> * T ≡ S * (ConstantSequence (#)) 丨 T := fun n : Nat => (by
      show S.neume n * # 丨 <S.neume n 丨 <>> * T.neume n ≡_n S.neume n * # 丨 T.neume n
      rw [skippable_law]
      exact Congruent.reflexivity n (S.neume n * # 丨 T.neume n)
    )
  Quotient.sound eq
  ))

/-- 息谱遮蔽律 -/
theorem still_shadowing (X Y Z : StillNeume Neume) : Shadow Y Z -> Shadow (X * Y) (X * Z) :=
  Quotient.inductionOn₃ X Y Z (fun S T U shadowYZ A=> Quotient.inductionOn A (fun W =>(
    have mod : S * T 丨 W 丨 S * U ≡ S * T 丨 W := fun n : Nat =>(by
      let s := S.neume n
      let t := T.neume n
      let u := U.neume n
      let w := W.neume n
      have known : t 丨 u ≡_n t := (by
        have eq : T 丨 ConstantSequence (#) 丨 U ≡ T 丨 ConstantSequence (#) := Quotient.exact (shadowYZ (ConstantStill (#)))
        have mod_n : t 丨 # 丨 u ≡_n t 丨 # := eq n
        rw [bypass_law, or_mask] at mod_n
        exact mod_n
      )
      show s * t 丨 w  丨 s * u ≡_n s * t 丨 w
      have magic (r : Neume) : s * t 丨 r ≡_n s * <t 丨 u> 丨 r :=(
        have eq : s * <t 丨 u> ≡_n s * t := Congruent.concatenation n s s (t 丨 u) t (Congruent.reflexivity n s) known
        have eq2 : s * <t 丨 u> 丨 r ≡_n s * t 丨 r := Congruent.or n (s * <t 丨 u>) (s * t) r r eq (Congruent.reflexivity n r)
        Congruent.symmetry n (s * <t 丨 u> 丨 r) (s * t 丨 r) eq2
      )
      have middle: s * <t 丨 u> 丨 w 丨 s * u = s * <t 丨 u> 丨 w := (
        have cover : Shadow (t 丨 u) u := (by
          rw [shadow_equivalence]
          unfold AdjacentShadow
          rw [or_associativity, or_idempotence]
        )
        shadowing s <t 丨 u> u cover w
      )
      have front : s * t 丨 w 丨 s * u ≡_n s * <t 丨 u> 丨 w 丨 s * u := magic (w 丨 s * u)
      rw [middle] at front
      have final : s * <t 丨 u> 丨 w ≡_n s * t 丨 w := Congruent.symmetry n (s * t 丨 w) (s * <t 丨 u> 丨 w) (magic w)
      exact Congruent.transitivity n (s * t 丨 w 丨 s * u) (s * <t 丨 u> 丨 w) (s * t 丨 w) front final
    )
    Quotient.sound mod
  )))

-- 息谱是令谱

instance : Neumatic (StillNeume Neume) := {
  skip := ConstantStill <>
  mask := ConstantStill #
  closing := ConstantStill ($)
  cutoff := ConstantStill (!)
  operator_distinctness := still_operator_distinctness
  concatenation_associativity := still_concatenation_associativity
  skip_law := still_skip_law
  closing_law := still_closing_law
  cutoff_law := still_cutoff_law
  or_associativity := still_or_associativity
  bypass_law := still_bypass_law
  terminal_law := still_terminal_law
  neume_distributivity := still_neume_distributivity
  skippable_law := still_skippable_law
  shadowing := still_shadowing
}