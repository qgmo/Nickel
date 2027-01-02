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


import Neume.Grounded
import Neume.operator.Duality
open Neumatic
open Neume.Operator.Duality
variable {Neume : Type} [Neumatic Neume]

-- 经过节点

/-- 经过节点连接律 -/
theorem passing_concatenation (X Y : Neume) (passing : PassingNode (X * Y)) : PassingNode X ∨ PassingNode Y := by
  have either : X = <> ∨ X = X * Y := passing.right.right.left X Y rfl
  match either with
  |Or.inl empty =>(
    rw [empty, skip_concatenation] at passing
    exact Or.inr passing
  )
  |Or.inr content =>(
    rw [content.symm] at passing
    exact Or.inl passing
  )

/-- 经过节点或律 -/
theorem passing_or (X Y : Neume) (passing : PassingNode (X 丨 Y)) : PassingNode X ∨ PassingNode Y := by
  have either : X = # ∨ X = X 丨 Y := passing.right.right.right X Y rfl
  match either with
  |Or.inl empty =>(
    rw [empty, bypass_law] at passing
    exact Or.inr passing
  )
  |Or.inr content =>(
    rw [content.symm] at passing
    exact Or.inl passing
  )

/-- 经过节点判定律 -/
theorem passing_node_criterion (a : Neume) : PassingNode a ↔
  a ≠ <> ∧
  ¬ Terminal a ∧
  (∀ X Y : Neume, a = X * Y -> X = <> ∨ X = a) ∧
  (∀ X Y : Neume, a = X 丨 Y -> X = a ∨ Y = a) := by
  have can_to : PassingNode a -> a ≠ <> ∧ ¬ Terminal a ∧ (∀ X Y : Neume, a = X * Y -> X = <> ∨ X = a) ∧
  (∀ X Y : Neume, a = X 丨 Y -> X = a ∨ Y = a) := fun passing => (by
    have res : ∀ X Y : Neume , a = X 丨 Y -> X = a ∨ Y = a := fun X Y eq => (by
      have known : X = # ∨ X = a := passing.right.right.right X Y eq
      match known with
      |Or.inl x => (
        rw [x, bypass_law] at eq
        exact Or.inr eq.symm
      )
      |Or.inr x => exact Or.inl x
    )
    exact And.intro passing.left (And.intro passing.right.left (And.intro passing.right.right.left res))
  )
  have can_back : a ≠ <> ∧ ¬ Terminal a ∧ (∀ X Y : Neume, a = X * Y -> X = <> ∨ X = a) ∧ (∀ X Y : Neume, a = X 丨 Y -> X = a ∨ Y = a)
  -> PassingNode a := fun known => (by
    have res : ∀ X Y : Neume, a = X 丨 Y -> X = # ∨ X = a := fun X Y eq => (
      match known.right.right.right X Y eq with
      |Or.inl x => Or.inr x
      |Or.inr y =>(
        match Classical.em (X = a) with
        |Or.inl yes => Or.inr yes
        |Or.inr no => (by
          rw [y] at eq
          have shadow : X 丨 X * a = X := adjacent_shadow X a
          have eq2 : a = X 丨 X * a 丨 a := (by
            rw [shadow.symm, or_associativity] at eq
            exact eq
          )
          have either : X = a ∨ X * a 丨 a = a := known.right.right.right X (X * a 丨 a) eq2
          have same : X * a 丨 a = a := match either with
            |Or.inl x => absurd x no
            |Or.inr y => y
          have skippable : [X]? * a = X * a 丨 a := skippable_concatenation X a
          rw [same] at skippable
          have either2 : [X]? = <> ∨ [X]? = a := known.right.right.left [X]? a skippable.symm
          match either2 with
          |Or.inl empty => (
              have what : X = <> ∨ (X = # ∧ <> = <>) := (or_skip_criterion X <>).mp empty
              match what with
              |Or.inl h1 =>(
                rw [h1, skip_catch_all] at eq
                exact absurd eq known.left
              )
              |Or.inr h2 => exact Or.inl h2.left
          )
          |Or.inr isa => (
            have what : X = a ∨ <> = a := known.right.right.right X <> isa.symm
            match what with
            |Or.inl h1 => exact Or.inr h1
            |Or.inr h2 => exact absurd h2.symm known.left
          )
        )
      )
    )
    exact And.intro known.left (And.intro known.right.left (And.intro known.right.right.left res))
  )
  exact Iff.intro can_to can_back

/-- 经过节点有源判定律 -/
theorem passing_grounded_criterion (a : Neume) (passing : PassingNode a) : Grounded a ↔ Unskippable a := (
  have can_to : Grounded a -> Unskippable a := fun grounded => match (grounded_criterion a).mp grounded with
    |Or.inl unskip => unskip
    |Or.inr ⟨X, knownX⟩ => match passing.right.right.right X <> knownX.right with
      |Or.inl is_mask => (
        have is_skip : a = <> := by rw [knownX.right, is_mask, bypass_law]
        absurd is_skip passing.left
      )
      |Or.inr is_a => (by
        rw [is_a.symm]
        exact knownX.left
      )
  Iff.intro can_to (Grounded.unskippable a)
)

-- 纯经过节点

/-- 纯经过节点连接律 -/
theorem pure_passing_concatenation (X Y : Neume) (passing : PurePassingNode (X * Y)) : PurePassingNode X ∨ PurePassingNode Y := by
  have either : X = <> ∨ Y = <> := passing.right.left X Y rfl
  match either with
    |Or.inl emptyx =>(
      rw [emptyx, skip_concatenation] at passing
      exact Or.inr passing
    )
    |Or.inr emptyy =>(
      rw [emptyy, skip_law] at passing
      exact Or.inl passing
    )

/-- 纯经过节点或律 -/
theorem pure_passing_or (X Y : Neume) (passing : PurePassingNode (X 丨 Y)) : PurePassingNode X ∨ PurePassingNode Y := by
  have either : X = (X 丨 Y) ∨ Y = (X 丨 Y) := passing.right.right X Y rfl
  match either with
  |Or.inl eqX =>(
    rw [eqX.symm] at passing
    exact Or.inl passing
  )
  |Or.inr eqY =>(
    rw [eqY.symm] at passing
    exact Or.inr passing
  )

/-- 纯经过节点是经过节点 -/
theorem pure_passing_is_passing (a : Neume) (pure : PurePassingNode a) : PassingNode a :=
  have cant_be_terminal : ¬ Terminal a := fun if_terminal => (by
    match pure.right.left a # (if_terminal #).symm with
    |Or.inl aempty => exact pure.left aempty
    |Or.inr bempty => exact operator_distinctness bempty
  )
  have concat : ∀ X Y : Neume, a = X * Y -> X = <> ∨ X = a := fun X Y eq =>(
    match pure.right.left X Y eq with
    |Or.inl xempty => Or.inl xempty
    |Or.inr yempty => (by
      rw [yempty, skip_law] at eq
      exact Or.inr eq.symm
    )
  )
  (passing_node_criterion a).mpr (And.intro pure.left (And.intro cant_be_terminal (And.intro concat pure.right.right)))

/-- 纯经过节点判定律 -/
theorem pure_passing_node_criterion (a : Neume) :
PurePassingNode a ↔ PassingNode a ∧ ∀ Y : Neume, Absorb a Y -> Y = <> :=
  have can_to : PurePassingNode a -> PassingNode a ∧ ∀ Y : Neume, Absorb a Y -> Y = <> := fun pure =>(
    have is_passing : PassingNode a := pure_passing_is_passing a pure
    have absorb : ∀ Y : Neume, Absorb a Y -> Y = <> := fun Y absorb => (pure.right.left a Y absorb.symm).resolve_left pure.left
    And.intro is_passing absorb
  )
  have can_back : (PassingNode a ∧ ∀ Y : Neume, Absorb a Y -> Y = <>) -> PurePassingNode a := fun known =>(
    have requirement : ∀ X Y : Neume, a = X * Y -> X = <> ∨ Y = <> := fun X Y eq =>(
      match known.left.right.right.left X Y eq with
      |Or.inl xempty => Or.inl xempty
      |Or.inr xisa =>(by
        rw [xisa] at eq
        exact Or.inr (known.right Y eq.symm)
      )
    )
    have or : ∀ X Y : Neume, a = X 丨 Y -> X = a ∨ Y = a := ((passing_node_criterion a).mp known.left).right.right.right
    And.intro known.left.left (And.intro requirement or)
  )
  Iff.intro can_to can_back
