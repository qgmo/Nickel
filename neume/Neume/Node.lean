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
import Neume.CatchAll
open Neumatic
variable {Neume : Type} [Neumatic Neume]

/-- 兜底分配率 -/
theorem catch_all_distributivity (X Y Z : Neume) (z_catch_all : CatchAll Z) : <X 丨 Y> * Z = X * Z 丨 Y * Z :=
  match Classical.em (CatchAll X) with
  | Or.inr no_catch_all => neume_distributivity X Y Z no_catch_all
  | Or.inl catch_all =>(by
    rw [catch_all]
    have eq : X * Z = X * Z 丨 Z := (by
      have known : [X]? * Z = X * Z 丨 Z := skippable_concatenation X Z
      rw [catch_all] at known
      exact known
    )
    rw [eq, or_associativity, z_catch_all]
  )

/-- 分配判定律 -/
theorem distributivity_criterion (X: Neume): (∀ Y Z : Neume, <X 丨 Y> * Z = X * Z 丨 Y * Z) ↔ Unskippable X := by
  match Classical.em (CatchAll X) with
  |Or.inl catch_all =>
    have can_shadow : (∀ Y Z : Neume, <X 丨 Y> * Z = X * Z 丨 Y * Z) -> Shadow (X#) X := fun known => (by
      rw [shadow_equivalence]
      unfold AdjacentShadow
      have eq1 : <X 丨 $> * # = X * # 丨 $ # := known $ #
      rw [closing_law, catch_all] at eq1
      rw [eq1, or_associativity, closing_catch_all]
    )
    have can_eq : Shadow (X#) X -> (∀ Y Z : Neume, <X 丨 Y> * Z = X * Z 丨 Y * Z) := fun shadowX =>(by
      intro Y Z
      have catch_all_x : CatchAll (X#) := (by
        rw [catch_all_third_criterion (X#) (X) catch_all, (shadow_equivalence (X#) X).symm]
        exact shadowX
      )
      have catch_all_xz : CatchAll (X * Z) := (by
        rw [catch_all_third_criterion (X*Z) (X#) catch_all_x, (shadow_equivalence (X*Z) (X#)).symm]
        have s : AdjacentShadow Z # := or_mask Z
        rw [(shadow_equivalence Z #).symm] at s
        exact shadowing X Z # s
      )
      rw [catch_all_xz, catch_all]
    )
    exact Iff.intro can_shadow can_eq
  |Or.inr no_catch_all =>
    have can_shadow : (∀ Y Z : Neume, <X 丨 Y> * Z = X * Z 丨 Y * Z) -> Shadow (X#) X := fun _ => (by
      have s : Shadow (X#) (X * <>) := no_catch_all_shadowing X # <> no_catch_all
      rw [skip_law] at s
      exact s
    )
    have can_eq : Shadow (X#) X -> (∀ Y Z : Neume, <X 丨 Y> * Z = X * Z 丨 Y * Z) := fun _ => fun Y Z => neume_distributivity X Y Z no_catch_all
    exact Iff.intro can_shadow can_eq

-- 截止节点

/-- 截止节点分配律 -/
theorem cutoff_distributivity (Y Z: Neume) : <! 丨 Y> * Z = ! 丨 Y * Z := by
  match Classical.em (CatchAll (! : Neume)) with
  | Or.inl catch_all => rw[catch_all Y, catch_all (Y*Z), cutoff_law]
  | Or.inr no_catch_all => rw[neume_distributivity (!) Y Z no_catch_all, cutoff_law]