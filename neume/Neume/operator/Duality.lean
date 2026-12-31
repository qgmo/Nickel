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

namespace Neume.Operator.Duality

theorem mask_only_shadow_mask (X : Neume) : Shadow # X -> X = # := fun shadow : Shadow # X => by
  rw [shadow_equivalence] at shadow
  unfold AdjacentShadow at shadow
  rw [bypass_law] at shadow
  exact shadow

theorem unskip_mask_is_mask_or_skip (X : Neume) : X# = # ↔ X = # ∨ X = <> := by
  have can_or : X# = # -> X = # ∨ X = <> := fun eq => (by
    match Classical.em (CatchAll X) with
    |Or.inl catch_all =>(
      have one : X# 丨 [X]? * <> = X# 丨 <> := skippable_law X <>
      rw [catch_all, skip_law, eq, bypass_law, bypass_law] at one
      exact Or.inr one
    )
    |Or.inr no_catch_all =>(
      have shadow : Unskippable X := no_catch_all_unskippable X no_catch_all
      unfold Unskippable at shadow
      rw [eq, shadow_equivalence] at shadow
      unfold AdjacentShadow at shadow
      rw [bypass_law] at shadow
      exact Or.inl shadow
    )
  )
  have can_eq : X = # ∨ X = <> -> X# = # := fun or => match or with
    |Or.inl eql => by rw [eql, mask_concatenation]
    |Or.inr eqr => by rw [eqr, skip_concatenation]
  exact Iff.intro can_or can_eq

/-- 或屏蔽判定律 -/
theorem or_mask_criterion (X Y : Neume) : X 丨 Y = # ↔ X = # ∧ Y = # := by
  have can_or : X 丨 Y = # -> X = # ∧ Y = # := fun eq =>(by
    have x : X = # :=(by
      have eq1 : X 丨 Y 丨 X = X 丨 Y := by rw [duplicate_shadowing]
      rw [(or_associativity X Y X).symm, eq] at eq1
      have shadowX : AdjacentShadow # X := eq1
      rw [(shadow_equivalence # X).symm] at shadowX
      exact mask_only_shadow_mask X shadowX
    )
    rw [x, bypass_law] at eq
    exact And.intro x eq
  )
  have can_eq : X = # ∧ Y = # -> X 丨 Y = # := fun a => by rw [a.left, a.right, bypass_law]
  exact Iff.intro can_or can_eq

/-- 连接屏蔽判定律 -/
theorem concatenation_mask_criterion (X Y : Neume) : X * Y = # ↔ X = # ∨ (X = <> ∧ Y = #) := by
  have can_to : X * Y = # -> X = # ∨ (X = <> ∧ Y = #) := fun eq => (by
    have shadow : AdjacentShadow Y # := or_mask Y
    rw [(shadow_equivalence Y #).symm] at shadow
    have shadow2 : Shadow (X * Y) (X#) := shadowing X Y # shadow
    rw [shadow_equivalence] at shadow2
    unfold AdjacentShadow at shadow2
    rw [eq, bypass_law] at shadow2
    match (unskip_mask_is_mask_or_skip X).mp shadow2 with
    |Or.inl x => exact Or.inl x
    |Or.inr x => (
      rw [x, skip_concatenation] at eq
      exact Or.inr (And.intro x eq)
    )
  )
  have can_back : X = # ∨ (X = <> ∧ Y = #) -> X * Y = # := fun or => match or with
  |Or.inl eq1 => by rw [eq1, mask_concatenation]
  |Or.inr a => by rw [a.left, a.right, skip_concatenation]
  exact Iff.intro can_to can_back

/-- 或忽略判定律 -/
theorem or_skip_criterion (X Y : Neume) : X 丨 Y = <> ↔ X = <> ∨ (X = # ∧ Y = <>) := by
  have can_to : X 丨 Y = <> -> X = <> ∨ (X = # ∧ Y = <>) := fun eq => match Classical.em (CatchAll X) with
    |Or.inl catch_all =>(by
      rw [catch_all] at eq
      exact Or.inl eq
    )
    |Or.inr no_catch_all =>(by
      have shadow: Shadow # X := (by
        rw [shadow_equivalence]
        unfold AdjacentShadow
        have one : <X 丨 Y> * # = X * # 丨 Y * # := neume_distributivity X Y # no_catch_all
        rw [eq, skip_concatenation] at one
        have both : X# = # ∧ Y# = # := (or_mask_criterion (X#) (Y#)).mp one.symm
        have s : Unskippable X := no_catch_all_unskippable X no_catch_all
        unfold Unskippable at s
        rw [shadow_equivalence] at s
        rw [both.left.symm, s]
      )
      have x : X = # := mask_only_shadow_mask X shadow
      rw [x, bypass_law] at eq
      exact Or.inr (And.intro x eq)
    )
  have can_back : X = <> ∨ (X = # ∧ Y = <>) -> X 丨 Y = <> := fun or => match or with
    |Or.inl eq1 => by rw [eq1, skip_catch_all]
    |Or.inr a => by rw [a.left, a.right, bypass_law]
  exact Iff.intro can_to can_back

/-- 连接忽略判定律 -/
theorem concatenation_skip_criterion (X Y:Neume) : X * Y = <> ↔ X = <> ∧ Y = <> := by
  have can_to : X * Y = <> -> X = <> ∧ Y = <> := fun eq => (by
    have eq1 : X * Y * # = <> * # := by rw[eq]
    rw [skip_concatenation, concatenation_associativity] at eq1
    have res1 : X = # ∨ (X = <> ∧ Y# = #) := (concatenation_mask_criterion X (Y#)).mp eq1
    match res1 with
    |Or.inl x => (
      rw [x, mask_concatenation] at eq --Impossible!
      exact absurd eq operator_distinctness
    )
    |Or.inr a => (
      rw [a.left, skip_concatenation] at eq
      exact And.intro a.left eq
    )
  )
  have can_from : X = <> ∧ Y = <> -> X * Y = <> := fun a => by rw [a.left, a.right, skip_law]
  exact Iff.intro can_to can_from

end Neume.Operator.Duality