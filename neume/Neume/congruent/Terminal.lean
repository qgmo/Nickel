import Neume.congruent.Congruent
open Neumatic
variable {Neume : Type} [Neumatic Neume]

/-- 同余终止第三判定律 -/
theorem terminal_congruence_third_criterion (n : Nat) (X Y : Neume) (y_terminal : Terminal Y):
CongruentTerminal n X ↔ CongruentAbsorb n X Y :=
  have can_to : CongruentTerminal n X -> CongruentAbsorb n X Y := fun known => known Y
  have can_back : CongruentAbsorb n X Y -> CongruentTerminal n X := fun mod => (by
    intro Z
    have eq1 : X * Y * Z ≡_n X * Z := Congruent.concatenation n (X * Y) X Z Z mod (Congruent.reflexivity n Z)
    rw [concatenation_associativity, y_terminal] at eq1
    have eq2 : X * Z ≡_n X * Y := Congruent.symmetry n (X * Y) (X * Z) eq1
    exact Congruent.transitivity n (X * Z) (X * Y) X eq2 mod
  )
  Iff.intro can_to can_back

/-- 同余终止第一判定律 -/
theorem terminal_congruence_first_criterion (n : Nat) (X : Neume) : CongruentTerminal n X ↔ CongruentAbsorb n X $ :=
  terminal_congruence_third_criterion n X ($) closing_law

/-- 同余终止第二判定律 -/
theorem terminal_congruence_second_criterion (n : Nat) (X : Neume) : CongruentTerminal n X ↔ CongruentAbsorb n X # :=
  terminal_congruence_third_criterion n X # mask_concatenation