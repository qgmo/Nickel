import Neume.Operators
open Neumatic
variable {Neume : Type} [Neumatic Neume]

namespace Neume.Operator.Commutativity

/-- 连接不可交换 -/
theorem concatenation_not_commutative : ¬ (∀ X Y : Neume, X * Y = Y * X) := fun if_commutative => by
  have eq : $ * # = # * $ := if_commutative $ #
  rw [closing_law, mask_concatenation] at eq
  exact closing_not_mask eq

/-- 或不可交换 -/
theorem or_not_commutative : ¬ (∀ X Y : Neume, X 丨 Y = Y 丨 X) := fun if_commutative => by
  have eq : $ 丨 <> = <> 丨 $ := if_commutative $ <>
  rw [closing_catch_all, skip_catch_all] at eq
  exact closing_not_skip eq

end Neume.Operator.Commutativity