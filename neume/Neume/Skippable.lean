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

import Neume.shadowing.Shadowing
open Neumatic
variable {Neume : Type} [Neumatic Neume]

-- 可跳过规则

--- 可跳过与或

/-- 可跳过兜底律 -/
theorem skippable_catch_all (X : Neume) : CatchAll [X]? := by
  intro Y
  unfold AdjacentShadow
  rw [or_associativity, skip_catch_all]

/-- 可跳过兜底律（非不可跳过版本） -/
theorem not_unskippable_catch_all (X : Neume) : ¬ Unskippable X -> CatchAll X := fun un_skippable =>
  match Classical.em (CatchAll X) with
  |Or.inl catch_all => catch_all
  |Or.inr no_catch_all => absurd (no_catch_all_unskippable X no_catch_all) un_skippable

/-- 可跳过或律 -/
theorem skippable_or (X Y: Neume): X 丨 [Y]? = [X 丨 Y]? := by rw[or_associativity X Y <>]

--- 可跳过与连接

/-- 可跳过连接律 -/
theorem skippable_concatenation (X Y: Neume) : [X]? * Y = X * Y 丨 Y :=
  match Classical.em (CatchAll X) with
  | Or.inr no_catch_all => by rw [neume_distributivity X <> Y no_catch_all, skip_concatenation]
  | Or.inl catch_all => (by
    rw [catch_all]
    have yShadow : Y ≽ # := (by
      rw [shadow_equivalence]
      exact or_mask Y
    )
    have xyShadow : X * Y 丨 # 丨 X * # = X * Y 丨 # := shadowing X Y # yShadow #
    rw [bypass_law, or_mask] at xyShadow
    have xShadow : X * # 丨 <X 丨 <>> * Y = X * # 丨 Y := skippable_law X Y
    rw [catch_all] at xShadow
    have finalShadow : X * Y 丨 X * # 丨 X * Y = X * Y 丨 X * # 丨 Y := by rw [xShadow]
    rw [(or_associativity (X * Y) (X * #) (X * Y)).symm, xyShadow] at finalShadow
    rw [(or_associativity (X * Y) (X * #) Y).symm, xyShadow] at finalShadow
    rw [or_idempotence] at finalShadow
    exact finalShadow
  )

/-- 可跳过失效判定律 -/
theorem skippable_failure_criterion (X Y: Neume) : [X]? * Y = X * Y ↔ X ≽ Y := (by
  have can_noskip : [X]? * Y = X * Y -> X ≽ Y := fun eq =>(by
    rw[shadow_equivalence]
    unfold AdjacentShadow
    rw[skippable_concatenation] at eq
    have eq2 : X 丨 X * Y = X := adjacent_shadow X Y
    rw [eq2.symm, or_associativity, eq]
  )
  have can_eq : X ≽ Y -> [X]? * Y = X * Y := fun shadow => match Classical.em (CatchAll X) with
  |Or.inl catch_all => by rw[catch_all]
  |Or.inr no_catch_all => (by
    have shadowX : X * Y ≽ X * <> := no_catch_all_shadowing X Y <> no_catch_all
    rw [skip_law] at shadowX
    have shadowY : X * Y ≽ Y := shadow_transitivity (X * Y) X Y shadowX shadow
    rw [shadow_equivalence] at shadowY
    rw [skippable_concatenation, shadowY]
  )
  exact Iff.intro can_noskip can_eq
)

/-- 屏蔽等价律 -/
theorem mask_equivalence (X : Neume) : [X]?# = X# := by rw[skippable_concatenation, or_mask]