import Neume.congruent.Shadow
open Neumatic
variable {Neume : Type} [Neumatic Neume]

/-- 算子不同余律 -/
theorem operator_incongruence (n : Nat) (require : n > 0) : ¬ ((# : Neume) ≡_n <>) := fun if_congruence => (by
  have shadow : Shadow (# : Neume) <> := (congruence_shadow n # <> require if_congruence).left.left
  have eq : (# : Neume) 丨 <> = <> := bypass_law <>
  rw [shadow_equivalence] at shadow
  rw [shadow] at eq
  exact absurd eq operator_distinctness
)
