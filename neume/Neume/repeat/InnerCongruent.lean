import Neume.repeat.StillNeume
open Neumatic
variable {Neume : Type} [Neumatic Neume]

/-- 内同余 -/
def InnerCongruent (n : Nat) (A B: StillNeume Neume) : Prop :=
  (RepresentativeSequence A).neume n ≡_n (RepresentativeSequence B).neume n

notation:50 A:51 " ⊜_" n:max B:51 => InnerCongruent n A B -- A ⊜_n B A 与 B n阶内同余

/-- 内同余判定律 -/
theorem inner_congruent_criterion (n : Nat) (A B : StillNeume Neume) (S T : SteadySequence Neume)
(eqA : A = Quotient.mk' S) (eqB : B = Quotient.mk' T): A ⊜_n B ↔ S.neume n ≡_n T.neume n := (
  let Ra := RepresentativeSequence A
  let Rb := RepresentativeSequence B
  have eq1 : A = Quotient.mk' Ra := representative_sequence_law A
  have eq2 : B = Quotient.mk' Rb := representative_sequence_law B
  have eqS : S ≡ Ra := (by
    rw [eqA] at eq1
    exact Quotient.exact eq1
  )
  have eqT : T ≡ Rb := (by
    rw [eqB] at eq2
    exact Quotient.exact eq2
  )
  have can_to : A ⊜_n B -> S.neume n ≡_n T.neume n := fun eq => (
    have middle : S.neume n ≡_n Rb.neume n := Congruent.transitivity n (S.neume n) (Ra.neume n) (Rb.neume n) (eqS n) eq
    Congruent.transitivity n (S.neume n) (Rb.neume n) (T.neume n) middle (Congruent.symmetry n (T.neume n) (Rb.neume n) (eqT n))
  )
  have can_back : S.neume n ≡_n T.neume n -> A ⊜_n B := fun eq => (
    have middle : Ra.neume n ≡_n T.neume n := Congruent.transitivity n (Ra.neume n) (S.neume n) (T.neume n)
      (Congruent.symmetry n (S.neume n) (Ra.neume n) (eqS n)) eq
    Congruent.transitivity n (Ra.neume n) (T.neume n) (Rb.neume n) middle (eqT n)
  )
  Iff.intro can_to can_back
)

/-- 内同余相等律 -/
theorem inner_congruent_equality (A B : StillNeume Neume) : (∀ n : Nat , A ⊜_n B) ↔ A = B := (
  let Ra := RepresentativeSequence A
  let Rb := RepresentativeSequence B
  have eqA : A = Quotient.mk' Ra := representative_sequence_law A
  have eqB : B = Quotient.mk' Rb := representative_sequence_law B
  have can_to : (∀ n : Nat, A ⊜_n B) -> A = B := fun mod => (by
    have eq : Ra ≡ Rb := fun n : Nat => mod n
    rw [eqA, eqB]
    exact Quotient.sound eq
  )
  have can_back : A = B -> (∀ n : Nat, A ⊜_n B) := fun eq n => (by
    rw [eq]
    exact Congruent.reflexivity n (Rb.neume n)
  )
  Iff.intro can_to can_back
)

/-- 内同余连接律 -/
theorem inner_congruent_concatenation (n : Nat) (X1 Y1 X2 Y2 : StillNeume Neume) (mod1 : X1 ⊜_n Y1) (mod2 : X2 ⊜_n Y2)
: X1 * X2 ⊜_n Y1 * Y2 := (by
  let Rx1 := RepresentativeSequence X1
  let Rx2 := RepresentativeSequence X2
  let Ry1 := RepresentativeSequence Y1
  let Ry2 := RepresentativeSequence Y2
  have eqX : X1 * X2 = Quotient.mk' (Rx1 * Rx2) := (by
    rw [representative_sequence_law X1, representative_sequence_law X2]
    exact rfl
  )
  have eqY : Y1 * Y2 = Quotient.mk' (Ry1 * Ry2) := (by
    rw [representative_sequence_law Y1, representative_sequence_law Y2]
    exact rfl
  )
  have known : (Rx1 * Rx2).neume n ≡_n (Ry1 * Ry2).neume n :=
    Congruent.concatenation n (Rx1.neume n) (Ry1.neume n) (Rx2.neume n) (Ry2.neume n) mod1 mod2
  rw [inner_congruent_criterion n (X1 * X2) (Y1 * Y2) (Rx1 * Rx2) (Ry1 * Ry2) eqX eqY]
  exact known
)

/-- 内同余或律 -/
theorem inner_congruent_or (n : Nat) (X1 Y1 X2 Y2 : StillNeume Neume) (mod1 : X1 ⊜_n Y1) (mod2 : X2 ⊜_n Y2)
: X1 丨 X2 ⊜_n Y1 丨 Y2 := (by
  let Rx1 := RepresentativeSequence X1
  let Rx2 := RepresentativeSequence X2
  let Ry1 := RepresentativeSequence Y1
  let Ry2 := RepresentativeSequence Y2
  have eqX : X1 丨 X2 = Quotient.mk' (Rx1 丨 Rx2) := (by
    rw [representative_sequence_law X1, representative_sequence_law X2]
    exact rfl
  )
  have eqY : Y1 丨 Y2 = Quotient.mk' (Ry1 丨 Ry2) := (by
    rw [representative_sequence_law Y1, representative_sequence_law Y2]
    exact rfl
  )
  have known : (Rx1 丨 Rx2).neume n ≡_n (Ry1 丨 Ry2).neume n :=
    Congruent.or n (Rx1.neume n) (Ry1.neume n) (Rx2.neume n) (Ry2.neume n) mod1 mod2
  rw [inner_congruent_criterion n (X1 丨 X2) (Y1 丨 Y2) (Rx1 丨 Rx2) (Ry1 丨 Ry2) eqX eqY]
  exact known
)
