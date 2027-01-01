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

/-- 吸收传递律 -/
theorem absorb_transitivity (X Y Z: Neume) (absorbY : Absorb X Y) (absorbZ : Absorb Y Z) : Absorb X Z := by
  unfold Absorb
  have eq : X * Y * Z = X * Z := by rw[absorbY]
  rw [eq.symm, concatenation_associativity, absorbZ, absorbY]

/-- 终止第一判定律 -/
theorem terminal_first_criterion (X : Neume) : Terminal X ↔ Absorb X $ := by
  -- 正推
  have can_override: Terminal X -> X * $ = X := fun (terminal : Terminal X) => by rw [terminal]
  -- 反推
  have can_terminal: X * $ = X -> Terminal X := fun (eq : X * $ = X) => (by
    intro Y
    rw [eq.symm, concatenation_associativity ,closing_law]
  )
  exact Iff.intro can_override can_terminal

/-- 终止第三判定律 -/
theorem terminal_third_criterion (X Y: Neume) (y_terminal : Terminal Y) : Terminal X ↔ Absorb X Y := by
  -- 证推
  have can_override_y : Terminal X -> Absorb X Y := fun terminal : Terminal X =>(by
    unfold Absorb
    rw [terminal]
  )
  -- 反推
  have can_terminal : Absorb X Y -> Terminal X := fun absorb : Absorb X Y =>(by
    intro Z
    rw [absorb.symm, concatenation_associativity, y_terminal]
  )
  exact Iff.intro can_override_y can_terminal

/-- 终止第二判定律 -/
theorem terminal_second_criterion (X: Neume) : Terminal X ↔ Absorb X # := terminal_third_criterion X # mask_concatenation

/-- 前项终止律-/
theorem former_terminal (X Y: Neume) : Terminal (X 丨 Y) -> Terminal X := fun terminal : Terminal (X 丨 Y) =>
  terminal_law X Y (by rw [terminal, terminal])

/-- 终止或律 -/
theorem terminal_or (X Y: Neume) (terminal_x : Terminal X) (terminal_y : Terminal Y): Terminal <X 丨 Y> := by
  intro Z
  match Classical.em (CatchAll X) with
  |Or.inr no_catch_all => rw [neume_distributivity X Y Z no_catch_all, terminal_x, terminal_y]
  |Or.inl catch_all => rw [catch_all, terminal_x]

/-- 终止连接律 -/
theorem terminal_concatenation (X Y: Neume) : Terminal X ∨ Terminal Y -> Terminal (X * Y) := fun or => by match or with
  |Or.inl x_terminal =>(
    rw [x_terminal]
    exact x_terminal
  )
  |Or.inr y_terminal =>(
    intro Z
    rw [concatenation_associativity ,y_terminal]
  )

/-- 或终止判定律 -/
theorem or_terminal_criterion (X Y : Neume) : Terminal <X 丨 Y> ↔ Terminal X ∧ X 丨 Y = X 丨 Y# := by
  -- 正推
  have can_process : Terminal <X 丨 Y> → Terminal X ∧ X 丨 Y = X 丨 Y# := fun terminal =>(by
    have terminalX : Terminal X := former_terminal X Y terminal
    have same : X 丨 Y = X 丨 Y# := (by match Classical.em (CatchAll X) with
      |Or.inl catch_all => rw[catch_all, catch_all]
      |Or.inr no_catch_all => (
        have eq: X 丨 Y = <X 丨 Y># := by rw [terminal]
        rw [eq, neume_distributivity X Y # no_catch_all, terminalX]
      )
    )
    exact And.intro terminalX same
  )
  -- 反推
  have can_terminal : Terminal X ∧ X 丨 Y = X 丨 Y# → Terminal <X 丨 Y> := fun and =>(by
    have terminalY : Terminal (Y#) := (by
      intro Z
      rw [concatenation_associativity, mask_concatenation]
    )
    have terminal : Terminal (X 丨 Y#) := terminal_or X (Y#) and.left terminalY
    rw [and.right]
    exact terminal
  )
  exact Iff.intro can_process can_terminal

/-- 终止不可跳过律 -/
theorem terminal_unskippable (X : Neume) (terminal : Terminal X) : Unskippable X := (by
  unfold Unskippable
  rw [terminal]
  exact duplicate_shadowing X
)