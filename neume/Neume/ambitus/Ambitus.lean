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

import Neume.shadowing.Unskippable
import Neume.shadowing.MutualShadow
open Neumatic
variable {Neume : Type} [Neumatic Neume]

/-- 认领 -/
def Claimer (Input : Type) := Input -> Prop

/-- A 认领输入 i -/
instance {Input : Type} : Membership Input (Claimer Input) := ⟨fun A => (fun i => A i)⟩

instance {Input : Type} : Union (Claimer Input) := ⟨fun A B => (fun i => A i ∨ B i)⟩
instance {Input : Type} : Inter (Claimer Input) := ⟨fun A B => (fun i => A i ∧ B i)⟩
instance {Input : Type} : HasSubset (Claimer Input) := ⟨fun A B => ∀ i : Input, A i -> B i⟩

/-- 音域 -/
structure Ambitus (Neume : Type) [Neumatic Neume] (Input : Type) where
  /-- X 的音域 -/
  of : Neume -> Claimer Input
  /-- 或的音域 -/
  or : ∀ X Y : Neume, of (X 丨 Y) = of X ∪ of Y
  /-- 音域包含遮蔽 -/
  subset_shadow : ∀ X Y : Neume, of Y ⊆ of X -> X ≽ Y

variable {Input : Type}

/-- 音域遮蔽判定律 -/
theorem ambitus_shadow_criterion (ambitus : Ambitus Neume Input) (X Y : Neume): X ≽ Y ↔ ambitus.of Y ⊆ ambitus.of X :=
  have can_to : X ≽ Y -> ambitus.of Y ⊆ ambitus.of X := fun shadow => (by
    rw [shadow_equivalence] at shadow
    unfold AdjacentShadow at shadow
    have union : ambitus.of (X 丨 Y) = ambitus.of X ∪ ambitus.of Y := ambitus.or X Y
    rw [shadow] at union
    rw [union]
    exact fun _ claimed => Or.inr claimed
  )
  Iff.intro can_to (ambitus.subset_shadow X Y)

/-- 互遮蔽音域律 -/
theorem mutual_shadow_ambitus (ambitus : Ambitus Neume Input) (X Y : Neume) : X ∼ Y ↔ ambitus.of X = ambitus.of Y := (
  have can_to : X ∼ Y -> ambitus.of X = ambitus.of Y := fun shaodw => (
    have y_in_x : ambitus.of Y ⊆ ambitus.of X := (ambitus_shadow_criterion ambitus X Y).mp shaodw.left
    have x_in_y : ambitus.of X ⊆ ambitus.of Y := (ambitus_shadow_criterion ambitus Y X).mp shaodw.right
    funext (fun i => propext (Iff.intro (x_in_y i) (y_in_x i)))
  )
  have can_back : ambitus.of X = ambitus.of Y -> X ∼ Y := fun eq => (
    have x_shadow : X ≽ Y := (ambitus_shadow_criterion ambitus X Y).mpr (by
      rw [eq]
      exact fun _ claimed => claimed
    )
    have y_shadow : Y ≽ X := (ambitus_shadow_criterion ambitus Y X).mpr (by
      rw [eq]
      exact fun _ claimed => claimed
    )
    And.intro x_shadow y_shadow
  )
  Iff.intro can_to can_back
)

/-- 不可跳过音域律 -/
theorem unskippable_ambitus (ambitus : Ambitus Neume Input) (X Y : Neume) (unskip_x : Unskippable X) : ambitus.of (X * Y) = ambitus.of X := by
  have shadow : X * Y ≽ X * <> := unskippable_shadowing X Y <> unskip_x
  rw [skip_law] at shadow
  have m : X * Y ∼ X := And.intro shadow (neume_shadowing X Y)
  exact (mutual_shadow_ambitus ambitus (X * Y) X).mp m

/-- 可跳过音域律 -/
theorem skippable_ambitus (ambitus : Ambitus Neume Input) (X Y : Neume) (catch_all_x : CatchAll X) :
ambitus.of (X * Y) = ambitus.of (X#) ∪ ambitus.of Y := by
  have skip : X# 丨 X * Y = X# 丨 Y := (by
    have known : X# 丨 [X]? * Y = X# 丨 Y := skippable_law X Y
    rw [catch_all_x] at known
    exact known
  )
  have shadow_mask : AdjacentShadow (X * Y) (X#) := (shadow_equivalence (X * Y) (X#)).mp
    (shadowing X Y # ((shadow_equivalence Y #).mpr (or_mask Y)))
  have left : X * Y ≽ X# 丨 X * Y := (by
    rw [shadow_equivalence]
    unfold AdjacentShadow
    rw [(or_associativity (X * Y) (X#) (X * Y)).symm, shadow_mask, or_idempotence]
  )
  have right : X# 丨 X * Y ≽ X * Y := (by
    rw [shadow_equivalence]
    unfold AdjacentShadow
    rw [or_associativity, or_idempotence]
  )
  have same : ambitus.of (X * Y) = ambitus.of (X# 丨 X * Y) := (mutual_shadow_ambitus ambitus (X * Y) (X# 丨 X * Y)).mp (And.intro left right)
  rw [same, skip]
  exact ambitus.or (X#) Y