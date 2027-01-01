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

import Neume.Skippable
open Neumatic
variable {Neume : Type} [Neumatic Neume]

/-- 兜底第一判定律 -/
theorem catch_all_first_criterion (X : Neume) : CatchAll X ↔ [X] = X := by
  -- 正推
  have can_be_optional: CatchAll X -> [X] = X := fun (catch_all : CatchAll X) => by rw [catch_all]
  -- 反推
  have can_catch_all: [X] = X -> CatchAll X := fun (eq : [X] = X) => (by
    intro Y
    unfold AdjacentShadow
    rw [eq.symm, or_associativity, closing_catch_all]
  )
  exact Iff.intro can_be_optional can_catch_all

/-- 兜底第三判定律 -/
theorem catch_all_third_criterion (X Y: Neume) (y_catch_all : CatchAll Y) : CatchAll X ↔ AdjacentShadow X Y := by
  -- 证推
  have can_override_y : CatchAll X -> AdjacentShadow X Y := fun x_catch_all : CatchAll X =>(by
    unfold AdjacentShadow
    rw [x_catch_all]
  )
  -- 反推
  have can_be_catch_app : AdjacentShadow X Y -> CatchAll X := fun shadow : AdjacentShadow X Y =>(by
    intro Z
    unfold AdjacentShadow
    rw [shadow.symm, or_associativity, y_catch_all]
  )
  exact Iff.intro can_override_y can_be_catch_app

/-- 兜底第二判定律 -/
theorem catch_all_second_criterion (X: Neume) : CatchAll X ↔ [X]? = X := catch_all_third_criterion X <> skip_catch_all

/-- 前缀兜底律 -/
theorem prefix_catch_all (X Y: Neume) (catch_all : CatchAll (X * Y)): CatchAll X := by
  intro Z
  unfold AdjacentShadow
  have eq : X = X 丨 X * Y := (adjacent_shadow X Y).symm
  rw [eq, or_associativity, catch_all]

/-- 兜底连接律 -/
theorem catch_all_concatenation (X Y: Neume) (x_catch_all : CatchAll X) (y_catch_all : CatchAll Y): CatchAll (X * Y) := by
  intro Z
  unfold AdjacentShadow
  have eq : X * Y = X * Y 丨 Y := (by
    have known : [X]? * Y = X * Y 丨 Y := skippable_concatenation X Y
    rw [x_catch_all] at known
    exact known
  )
  rw [eq, or_associativity, y_catch_all]

/-- 兜底或律 -/
theorem catch_all_or (X Y: Neume) : CatchAll X ∨ CatchAll Y -> CatchAll (X 丨 Y) := fun or => by match or with
  |Or.inl x_catch => (
    rw [x_catch]
    exact x_catch
  )
  |Or.inr y_catch => (
    intro Z
    unfold AdjacentShadow
    rw [or_associativity]
    rw [y_catch]
  )

/-- 兜底律 -/
theorem catch_all_law (X Y : Neume) : [X * Y]? = [X * Y] -> CatchAll X := fun eq =>
  match Classical.em (CatchAll (X * Y)) with
  |Or.inl catch_all => prefix_catch_all X Y catch_all
  |Or.inr no_catch_all => (by
    have eq2 : <X * Y 丨 <>># = <X * Y 丨 $># := by rw [eq]
    have one : CatchAll (<X * Y>#) := (by
      rw [catch_all_first_criterion]
      rw [neume_distributivity (X*Y) <> # no_catch_all, neume_distributivity (X*Y) ($) # no_catch_all, skip_concatenation, or_mask, closing_law] at eq2
      exact eq2.symm
    )
    have two : CatchAll <X * Y> := prefix_catch_all (X*Y) # one
    exact prefix_catch_all X Y two
  )

/-- 连接兜底判定律 -/
theorem concatenation_catch_all_criterion (X Y : Neume) : CatchAll (X * Y) ↔ CatchAll X ∧ CatchAll (X# 丨 Y) :=(by
  have can_process : CatchAll (X * Y) -> CatchAll X ∧ CatchAll (X# 丨 Y) := fun catch_all => (by
    have catch_all_x : CatchAll X := prefix_catch_all X Y catch_all
    have eq : X# 丨 Y = X# 丨 X * Y := (by
      have skip : X# 丨 [X]? * Y = X# 丨 Y := skippable_law X Y
      rw [catch_all_x] at skip
      exact skip.symm
    )
    rw [eq]
    have rest : CatchAll (X# 丨 X * Y) := (by
      intro Z
      unfold AdjacentShadow
      rw [or_associativity, catch_all]
    )
    exact And.intro catch_all_x rest
   )
  have can_catch_all : CatchAll X ∧ CatchAll (X# 丨 Y) -> CatchAll (X * Y) := fun and => (by
    have first : X * Y ≽ X# := shadowing X Y # ((shadow_equivalence Y #).mpr (or_mask Y))
    rw [shadow_equivalence] at first
    have second : [X]? * Y = X * Y 丨 Y := skippable_concatenation X Y
    rw [and.left] at second
    rw [catch_all_third_criterion (X * Y) (X # 丨 Y) and.right]
    unfold AdjacentShadow
    rw [(or_associativity (X * Y) (X#) Y).symm, first, second.symm]
  )
  exact Iff.intro can_process can_catch_all
)