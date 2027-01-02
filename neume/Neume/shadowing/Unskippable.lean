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


import Neume.Node
open Neumatic
variable {Neume : Type} [Neumatic Neume]

/-- 不可跳过或律 -/
theorem unskippable_or (X Y: Neume) (x_unskip : Unskippable X) (y_unskip : Unskippable Y) : Unskippable (X 丨 Y) := (by
  unfold Unskippable
  rw [shadow_equivalence]
  unfold AdjacentShadow
  rw[(distributivity_criterion X).mpr x_unskip, (or_associativity (X# 丨 Y#) X Y).symm, or_associativity (X#) (Y#) X, x_unskip]
  unfold Unskippable at y_unskip
  rw [shadow_equivalence] at y_unskip
  rw [or_associativity ,y_unskip]
)

/-- 不可跳过连接律 -/
theorem unskippable_concatenation (X Y: Neume) : Unskippable X ∨ Unskippable Y -> Unskippable (X * Y) := fun or =>(by
  unfold Unskippable
  rw [concatenation_associativity]
  exact match or with
    |Or.inr y_unskip => shadowing X (Y#) Y y_unskip
    |Or.inl x_unskip => unskippable_shadowing X (Y#) Y x_unskip
  )

/-- 不可跳过兜底判定律 -/
theorem unskippable_catch_all_criterion (X Y : Neume) (unskippable : Unskippable X) : CatchAll (X * Y) ↔ CatchAll X := (
  have can_to :CatchAll (X * Y) -> CatchAll X := fun catch_all_xy => ((concatenation_catch_all_criterion X Y).mp catch_all_xy).left
  have can_back : CatchAll X -> CatchAll (X*Y) := fun catch_all_x => (by
    unfold Unskippable at unskippable
    rw [shadow_equivalence] at unskippable
    have catch_all_xm : CatchAll (X#) := (catch_all_third_criterion (X#) X catch_all_x).mpr unskippable
    have catch_all_r : CatchAll (X# 丨 Y) := catch_all_or (X#) Y (Or.inl catch_all_xm)
    exact (concatenation_catch_all_criterion X Y).mpr (And.intro catch_all_x catch_all_r)
  )
  Iff.intro can_to can_back
)