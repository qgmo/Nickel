/-
 Copyright 2026 QGMoe

 This program and the accompanying materials are made available under the
 terms of the Eclipse Public License 2.0 which is available at
 https://www.eclipse.org/legal/epl-2.0/

 This Source Code may also be made available under the following
 Secondary Licenses when the conditions for such availability set forth
 in the Eclipse Public License, v. 2.0 are satisfied: GNU General Public
 License, version 2 or any later version.

 SPDX-License-Identifier: EPL-2.0 OR GPL-2.0-or-later

 版权所有 2026 QGMoe

 本程序及随附材料根据Eclipse公共许可证第2.0版的条款提供，该许可证见
 https://www.eclipse.org/legal/epl-2.0/

 当满足Eclipse公共许可证2.0版规定的次级许可证可用条件时，源代码也可以根据以下
 次级许可证提供：GNU通用公共许可证第2版或其任何后续版本。

 次级许可证声明的中文译文来自开放原子开源基金会，非官方译文，如有疑议请以英文原文为准
-/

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