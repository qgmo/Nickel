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

import Neume.Terminal
import Neume.shadowing.Unskippable
open Neumatic
variable {Neume : Type} [Neumatic Neume]

/-- 有源（Grounded），也就是一个谱有来历，当谱有来历的时候，才能判定经过节点是不可跳过的，
实际世界大多数是这样的，但加成公理收益很低，所以单独作为定义 -/
inductive Grounded : Neume -> Prop
  /-- 不可跳过相当于零件 -/
  |unskippable (X : Neume) : Unskippable X -> Grounded X
  /-- 忽略算子是唯一可以变成可跳过的零件 -/
  |skip : Grounded <>
  /-- 连接 -/
  |concatenation (X Y : Neume) : Grounded X -> Grounded Y -> Grounded (X * Y)
  /-- 或 -/
  |or (X Y : Neume) : Grounded X -> Grounded Y -> Grounded (X 丨 Y)

/-- 有源判定律 -/
theorem grounded_criterion (Z : Neume) : Grounded Z ↔ Unskippable Z ∨ ∃ X : Neume, Unskippable X ∧ Z = [X]? := (
  let rec can_to (M : Neume) (grounded : Grounded M) : Unskippable M ∨ ∃ X : Neume, Unskippable X ∧ M = [X]? := match grounded with
    |.unskippable M unskip_m => Or.inl unskip_m
    |.skip => Or.inr ⟨#, (
      have mask_unskippable : Unskippable (# : Neume) := terminal_unskippable # mask_concatenation
      have eq : <> = [#]? := (bypass_law <>).symm
      And.intro mask_unskippable eq
    )⟩
    |.concatenation X Y groundX groundY => match can_to X groundX, can_to Y groundY with
      |Or.inl unskipX, _ => Or.inl (unskippable_concatenation X Y (Or.inl unskipX))
      |_, Or.inl unskipY => Or.inl (unskippable_concatenation X Y (Or.inr unskipY))
      |Or.inr ⟨A, knownA⟩, Or.inr ⟨B, knownB⟩ => (by
        have known : [A]? * Y = A * Y 丨 Y := skippable_concatenation A Y
        have leq : [A]? * Y = X * Y := by rw [knownA.right.symm]
        rw [leq] at known
        have req : A * Y 丨 Y = [A * Y 丨 B]? := by rw [knownB.right, or_associativity]
        rw [req] at known
        have unskip : Unskippable (A * Y 丨 B) := unskippable_or (A * Y) B (unskippable_concatenation A Y (Or.inl knownA.left)) knownB.left
        exact Or.inr ⟨A * Y 丨 B, And.intro unskip known⟩
      )
    |.or X Y groundX groundY => match can_to X groundX, can_to Y groundY with
      |Or.inr ⟨A, knownA⟩, _ => (
        have eq : X 丨 Y = [A]? := (by
          rw [knownA.right]
          exact skippable_catch_all A Y
        )
        Or.inr ⟨A, And.intro knownA.left eq⟩
      )
      |Or.inl unskipX, Or.inl unskipY => Or.inl (unskippable_or X Y unskipX unskipY)
      |Or.inl unskipX, Or.inr ⟨B, knownB⟩ => (by
        have eq : X 丨 [B]? = [X 丨 B]? := skippable_or X B
        have leq : X 丨 [B]? = X 丨 Y := by rw[knownB.right]
        rw [leq] at eq
        have unskip : Unskippable (X 丨 B) := unskippable_or X B unskipX knownB.left
        exact Or.inr ⟨X 丨 B, And.intro unskip eq⟩
      )
  have can_back : Unskippable Z ∨ (∃ X : Neume, Unskippable X ∧ Z = [X]?) -> Grounded Z := fun or => match or with
    |Or.inl unskip => Grounded.unskippable Z unskip
    |Or.inr ⟨X, knwonX⟩ => (by
      rw [knwonX.right]
      exact Grounded.or X <> (Grounded.unskippable X knwonX.left) Grounded.skip
    )
  Iff.intro (can_to Z) can_back
)