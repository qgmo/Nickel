import Neume.repeat.RepeatNode
open Neumatic
variable {Neume : Type} [Neumatic Neume]

/-- 无终节点 -/
noncomputable def EndlessNode (X : StillNeume Neume) (unskippable : Unskippable X) : StillNeume Neume := <: X :>#

/-- 无终方程 -/
theorem endless_equation (X : StillNeume Neume) (unskippable : Unskippable X) : <: X :># = X * <: X :># :=(by
  have eq : <: X :># = X * < <: X :># 丨 #> := repeat_node_concatenation X unskippable #
  rw [or_mask] at eq
  exact eq
)