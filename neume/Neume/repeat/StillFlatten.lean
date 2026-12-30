import Neume.repeat.StillNeume
open Neumatic
variable {Neume : Type} [Neumatic Neume]

/-- 对角谱列 -/
noncomputable def DiagonalSequence (S : SteadySequence (StillNeume Neume)) : SteadySequence Neume :={
  neume:= fun n : Nat => (RepresentativeSequence (S.neume n)).neume n
  steady := fun n : Nat => (
    let A := S.neume n
    let B := S.neume (n + 1)
    let Sa := RepresentativeSequence A
    let Sb := RepresentativeSequence B
    have down : Sa.neume n ≡_n Sb.neume n := still_congruence n A B (S.steady n) Sa Sb
      (representative_sequence_law A) (representative_sequence_law B)
    have rignt : Sb.neume n ≡_n Sb.neume (n + 1) := Sb.steady n
    Congruent.transitivity n (Sa.neume n) (Sb.neume n) (Sb.neume (n + 1)) down rignt
  )
}

/-- 息谱展平 -/
noncomputable def StillFlatten (X : StillNeume (StillNeume Neume)) : StillNeume Neume :=
  Quotient.liftOn X (fun S => Quotient.mk' (DiagonalSequence S)) (fun S T mod => (
    have eq : DiagonalSequence S ≡ DiagonalSequence T := fun n : Nat =>
      still_congruence n (S.neume n) (T.neume n) (mod n) (RepresentativeSequence (S.neume n)) (RepresentativeSequence (T.neume n))
      (representative_sequence_law (S.neume n)) (representative_sequence_law (T.neume n))
    Quotient.sound eq
  ))

/-- 常息谱展平律 -/
theorem constant_still_flattening (X : StillNeume Neume) : StillFlatten (ConstantStill X) = X := (by
  have eq : DiagonalSequence (ConstantSequence X) ≡ RepresentativeSequence X := fun n : Nat =>
    Congruent.reflexivity n ((RepresentativeSequence X).neume n)
  have compute : StillFlatten (ConstantStill X) = Quotient.mk' (DiagonalSequence (ConstantSequence X)) := rfl
  have same : Quotient.mk' (DiagonalSequence (ConstantSequence X)) = Quotient.mk' (RepresentativeSequence X) := Quotient.sound eq
  rw [compute.symm, (representative_sequence_law X).symm] at same
  exact same
)

/-- 息谱展平连接律 -/
theorem still_flatten_concatenation (X Y: StillNeume (StillNeume Neume)) : StillFlatten (X * Y) = StillFlatten X * StillFlatten Y :=
  Quotient.inductionOn₂ X Y (fun S T => (
    have eq : DiagonalSequence (S * T) ≡ DiagonalSequence S * DiagonalSequence T := fun n : Nat =>(by
      let A := S.neume n
      let B := T.neume n
      let Sa := RepresentativeSequence A
      let Sb := RepresentativeSequence B
      have left : A * B = Quotient.mk' (RepresentativeSequence (A * B)) := representative_sequence_law (A * B)
      have right : A * B = Quotient.mk' (Sa * Sb) := (by
        rw [representative_sequence_law A]
        rw [representative_sequence_law B]
        exact rfl
      )
      have same : RepresentativeSequence (A * B) ≡ Sa * Sb := (by
        rw [left] at right
        exact Quotient.exact right
      )
      exact same n
    )
    Quotient.sound eq
  ))

/-- 息谱展平或律 -/
theorem still_flatten_or (X Y: StillNeume (StillNeume Neume)) : StillFlatten (X 丨 Y) = StillFlatten X 丨 StillFlatten Y :=
  Quotient.inductionOn₂ X Y (fun S T => (
    have eq : DiagonalSequence (S 丨 T) ≡ DiagonalSequence S 丨 DiagonalSequence T := fun n : Nat =>(by
      let A := S.neume n
      let B := T.neume n
      let Sa := RepresentativeSequence A
      let Sb := RepresentativeSequence B
      have left : A 丨 B = Quotient.mk' (RepresentativeSequence (A 丨 B)) := representative_sequence_law (A 丨 B)
      have right : A 丨 B = Quotient.mk' (Sa 丨 Sb) := (by
        rw [representative_sequence_law A]
        rw [representative_sequence_law B]
        exact rfl
      )
      have same : RepresentativeSequence (A 丨 B) ≡ Sa 丨 Sb := (by
        rw [left] at right
        exact Quotient.exact right
      )
      exact same n
    )
    Quotient.sound eq
  ))