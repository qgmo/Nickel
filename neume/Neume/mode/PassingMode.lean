/-
Copyright 2027 QGMoe

This program and the accompanying materials are made available under the
terms of the Eclipse Public License 2.0 which is available at
https://www.eclipse.org/legal/epl-2.0/

This Source Code may also be made available under the following
Secondary Licenses when the conditions for such availability set forth
in the Eclipse Public License, v. 2.0 are satisfied: GNU General Public
License, version 2 or any later version.

SPDX-License-Identifier: EPL-2.0 OR GPL-2.0-or-later

版权所有 2027 QGMoe

本程序及随附材料根据Eclipse公共许可证第2.0版的条款提供，该许可证见
https://www.eclipse.org/legal/epl-2.0/

当满足Eclipse公共许可证2.0版规定的次级许可证可用条件时，源代码也可以根据以下
次级许可证提供：GNU通用公共许可证第2版或其任何后续版本。

次级许可证声明的中文译文来自开放原子开源基金会，非官方译文，如有疑议请以英文原文为准
-/

import Neume.mode.NeumeMode
import Neume.PassingNode
open Neumatic
open Neume.Operator.Duality
variable {Neume : Type} [Neumatic Neume]

/-- 经过节点本调判定律 -/
theorem passing_proper_mode_criterion (a : Neume) (passing : PassingNode a) :
Grounded a ↔ NeumeMode.ordinary.proper a ∨ NeumeMode.catch_all.proper a := (by
  rw [passing_grounded_criterion a passing]
  have no_terminal : ¬ Terminal a := passing.right.left
  have can_to : Unskippable a -> NeumeMode.ordinary.proper a ∨ NeumeMode.catch_all.proper a := fun unskip => match Classical.em (CatchAll a) with
    |Or.inl catch_all => Or.inr (And.intro catch_all (And.intro unskip no_terminal))
    |Or.inr no_catch => Or.inl (And.intro no_catch no_terminal)
  have can_back : NeumeMode.ordinary.proper a ∨ NeumeMode.catch_all.proper a -> Unskippable a:= fun or => match or with
    |Or.inl ord => no_catch_all_unskippable a ord.left
    |Or.inr catch_all => catch_all.right.left
  exact Iff.intro can_to can_back
)