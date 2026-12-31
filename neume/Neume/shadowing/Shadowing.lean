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

import Neume.Operators
open Neumatic
variable {Neume : Type} [Neumatic Neume]

/-- 令谱遮蔽律 -/
theorem neume_shadowing (X Z : Neume) : Shadow X (X * Z) := by
  have shadow : Shadow <> Z := fun Y => by rw [skip_catch_all, skip_catch_all]
  have we_need : Shadow (X * <>) (X * Z) := shadowing X <> Z shadow
  rw [skip_law] at we_need
  exact we_need

/-- 重复遮蔽律 -/
theorem duplicate_shadowing (X: Neume) : Shadow X X := by
  intro Y
  have h : X 丨 Y 丨 X * <> = X 丨 Y := neume_shadowing X <> Y
  rw [skip_law] at h
  exact h

/-- 幂等律 -/
theorem or_idempotence (X :Neume) : AdjacentShadow X X := by
  have h : X 丨 # 丨 X * <> = X 丨 # := neume_shadowing X <> #
  rw [bypass_law, skip_law, or_mask] at h
  exact h

/-- 遮蔽等价律 -/
theorem shadow_equivalence (X Z : Neume) : Shadow X Z ↔ AdjacentShadow X Z := by
  -- 先证明充分方向
  have can_be_adjacent : Shadow X Z -> AdjacentShadow X Z := fun (shadow : Shadow X Z) => (by
    have h : X 丨 # 丨 Z = X 丨 # := shadow #
    rw [bypass_law, or_mask] at h
    exact h
  )
  -- 再证明必要方向
  have can_be_shadow : AdjacentShadow X Z -> Shadow X Z := fun (adjacent : AdjacentShadow X Z) => (by
    intro Y
    have eq1 : X 丨 Y 丨 Z = <X 丨 Z> 丨 Y 丨 Z := by rw [adjacent]
    have eq2 : <X 丨 Z> 丨 Y 丨 Z = X 丨 Z 丨 Y := by rw [or_associativity, duplicate_shadowing]
    have eq3 : X 丨 Z 丨 Y = X 丨 Y := by rw [(or_associativity X Z Y).symm, adjacent]
    rw [eq1, eq2, eq3]
  )
  exact Iff.intro can_be_adjacent can_be_shadow

/-- 遮蔽传递律 -/
theorem shadow_transitivity (X Y Z: Neume) (shadowY : Shadow X Y) (shadowZ : Shadow Y Z) : Shadow X Z := by
   rw [shadow_equivalence]
   unfold AdjacentShadow
   rw [shadow_equivalence] at shadowY
   have eq : X 丨 Y 丨 Z = X 丨 Z := by rw [(or_associativity X Y Z).symm,shadowY]
   rw [shadow_equivalence] at shadowZ
   rw [eq.symm, shadowZ, shadowY]

/-- 邻遮蔽律 -/
theorem adjacent_shadow (X Z : Neume) : AdjacentShadow X (X * Z) := by
  have h : X 丨 # 丨 X * Z = X 丨 # := neume_shadowing X Z #
  rw [bypass_law, or_mask] at h
  exact h

-- 不可跳过与遮蔽

/-- 不兜底就不可跳过 -/
theorem no_catch_all_unskippable (X: Neume) (no_catch_all : ¬ CatchAll X): Unskippable X := by
  -- X# 遮蔽 X * $
  have shadow1 : Shadow (X#) (X * $) := (by
    rw [shadow_equivalence]
    have eq : <X 丨 X * $> * # = X * # 丨 X * $ * # := neume_distributivity X (X * $) # no_catch_all
    rw [adjacent_shadow X $, concatenation_associativity, closing_law] at eq
    exact eq.symm
  )
  -- X * $ 遮蔽 X
  have shadow2 : Shadow (X * $) X := (by
    have h1 : AdjacentShadow ($ : Neume) <> := closing_catch_all <>
    rw [(shadow_equivalence ($) <>).symm] at h1
    have h2 : Shadow (X * $) (X * <>) := shadowing X ($) <> h1
    rw [skip_law] at h2
    exact h2
  )
  exact shadow_transitivity (X#) (X * $) X shadow1 shadow2

/-- 不可跳过遮蔽律 -/
theorem unskippable_shadowing (X Y Z: Neume) (unskippable : Unskippable X) : Shadow (X * Y) (X * Z) := by
  -- X * Y 遮蔽 X#
  have shadow : Shadow (X * Y) (X#) := (by
    have s : AdjacentShadow Y # := or_mask Y
    rw [(shadow_equivalence Y #).symm] at s
    exact shadowing X Y # s
  )
  -- X * Y 遮蔽 X
  have middle : Shadow (X * Y) X := shadow_transitivity (X * Y) (X#) X shadow unskippable
  exact shadow_transitivity (X * Y) X (X * Z) middle (neume_shadowing X Z)

/-- 不兜底遮蔽律 -/
theorem no_catch_all_shadowing (X Y Z: Neume) (no_catch_all : ¬ CatchAll X): Shadow (X * Y) (X * Z) :=
  unskippable_shadowing X Y Z (no_catch_all_unskippable X no_catch_all)