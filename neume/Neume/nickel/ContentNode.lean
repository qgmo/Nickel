import Neume.repeat.StillNeume
open Neumatic
variable {Neume : Type} [Neumatic Neume]

-- 实词节点，实词节点是经过节点的一种，另一种是休止节点（_），两者的区别在于是否推进游标
-- Lean 形式化过程以及整个令谱不管游标推进，所以分不开休止节点和实词节点，这是解析层面的事情

/-- 字面量 ，一种实词节点-/
class Literal (Neume : Type) [Neumatic Neume] where
  literal : String -> Neume
  literal_unskippable : ∀ word : String ,Unskippable (literal word)
  literal_pure_passing : ∀ word : String, PurePassingNode (literal word)

export Literal (literal literal_unskippable literal_pure_passing)

/-- 息谱的字面量就是原来字面量的常息谱 -/
def StillLiteral [Literal Neume] (word : String) : StillNeume Neume := ConstantStill (literal word) --经过节点还没和息谱有关，所以这里是省的写法

/-- 息谱的字面量不可跳过 -/
theorem still_literal_unskippable [Literal Neume] (word : String) : Unskippable (StillLiteral word : StillNeume Neume) :=
  (constant_still_unskippable_criterion (literal word)).mpr (literal_unskippable word)