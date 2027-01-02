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

import Neume.repeat.RepeatNeume
import Neume.repeat.StillFlatten
import Neume.CatchAll
import Neume.Terminal
import Neume.ambitus.Ambitus
open Neumatic
variable {Neume : Type} [Neumatic Neume]

/-- 反复节点 -/
noncomputable def RepeatNode (X : StillNeume Neume) (unskippable : Unskippable X) : StillNeume Neume :=
  StillFlatten (RepeatStill X unskippable)

set_option quotPrecheck false in
notation:lead ":" X:51 ":" => RepeatNode X (by first | assumption | exact (constant_still_unskippable_criterion _).mpr (by assumption))

/-- 反复节点方程 -/
theorem repeat_node_equation (X : StillNeume Neume) (unskippable : Unskippable X) : <: X :> = X * [: X :]? := (by
  let R := RepeatStill X unskippable
  have known : R = ConstantStill X * [R]? := repeat_still_equation X unskippable
  have eq1 : StillFlatten (ConstantStill X * [R]?) = StillFlatten (ConstantStill X) * StillFlatten ([R]?) :=
    still_flatten_concatenation (ConstantStill X) ([R]?)
  have eq2 : StillFlatten ([R]?) = StillFlatten (R) 丨 StillFlatten (<>) := still_flatten_or R (<>)
  have eq3 : StillFlatten (ConstantStill X) = X := constant_still_flattening X
  have eq4 : StillFlatten (<> : StillNeume (StillNeume Neume)) = <> := constant_still_flattening <>
  rw [eq2, eq3, eq4] at eq1
  have flat : StillFlatten R = StillFlatten (ConstantStill X * [R]?) := congrArg StillFlatten known
  rw [eq1] at flat
  exact flat
)

/-- 反复节点唯一律 -/
theorem repeat_node_uniqueness (X : StillNeume Neume) (unskippable : Unskippable X) (A : StillNeume Neume) :
A = X * [A]? -> A = <: X :> := fun eq => by
  let R := RepeatStill X unskippable
  have upEq : ConstantStill A = ConstantStill (X * [A]?) := congrArg ConstantStill eq
  have eq1 : ConstantStill (X * [A]?) = ConstantStill X * ConstantStill [A]? := rfl
  have eq2 : ConstantStill [A]? = [ConstantStill A]? := rfl
  rw [eq1, eq2] at upEq
  have known : ConstantStill A = R := repeat_still_uniqueness X unskippable (ConstantStill A) upEq
  have eq3 : StillFlatten (ConstantStill A) = A := constant_still_flattening A
  have final : StillFlatten (ConstantStill A) = StillFlatten R := congrArg StillFlatten known
  rw [eq3] at final
  exact final

/-- 常息谱反复律 -/
theorem constant_still_repeat (X : Neume) (unskippable : Unskippable X) : <: ConstantStill X :> = RepeatStill X unskippable := (by
  let R := RepeatStill X unskippable
  have known1 : R = ConstantStill X * [R]? := repeat_still_equation X unskippable
  have known2 : R = <: ConstantStill X :> :=
    repeat_node_uniqueness (ConstantStill X) ((constant_still_unskippable_criterion X).mpr unskippable) R known1
  exact known2.symm
)

/-- 反复节点兜底判定律 -/
theorem repeat_node_catch_all_criterion (X : StillNeume Neume) (unskippable : Unskippable X) : CatchAll <: X :> ↔ CatchAll X := (by
  have known : CatchAll (X * [: X :]?) ↔ CatchAll X ∧ CatchAll (X# 丨 [: X :]?) := concatenation_catch_all_criterion X [: X :]?
  have catch_all_y : CatchAll [: X :]? := skippable_catch_all <: X :>
  have eq : <: X :> = X * [: X :]? := repeat_node_equation X unskippable
  rw [eq.symm] at known
  have catch_all_rest : CatchAll (X# 丨 [: X :]?) := (by
    intro Y
    unfold AdjacentShadow
    rw [or_associativity, catch_all_y]
  )
  have can_to : CatchAll <: X :> -> CatchAll X := fun catch_all => (known.mp catch_all).left
  have can_from : CatchAll X -> CatchAll <: X :> := fun catch_all => known.mpr (And.intro catch_all catch_all_rest)
  exact Iff.intro can_to can_from
)

/-- 反复节点不可跳过律 -/
theorem repeat_node_unskippable (X : StillNeume Neume) (unskippable : Unskippable X) : Unskippable <: X :> := (by
  let R := : X :
  have unskippable_x : Unskippable X := (by
    have eq : X * # 丨 X = X * # := (shadow_equivalence (X#) X).mp unskippable
    unfold Unskippable
    rw [shadow_equivalence]
    exact eq
  )
  have shadow : X * <[R]? * #> ≽ X * [R]? := unskippable_shadowing X ([R]?#) [R]? unskippable_x
  rw [(concatenation_associativity X [R]? #).symm] at shadow
  rw [repeat_node_equation X unskippable]
  exact shadow
)

/-- 反复节点终止律 -/
theorem repeat_node_terminal (X : StillNeume Neume) (unskippable : Unskippable X) (terminal : Terminal X) : <: X :> = X := (by
  let R := : X :
  have terminal_x : Terminal X := (by
    have eq : X * $ = X := terminal ($)
    rw [terminal_first_criterion]
    exact eq
  )
  have eq : R = X * [R]? := repeat_node_equation X unskippable
  rw [terminal_x ([R]?)] at eq
  exact eq
)

/-- 反复节点连接律 -/
theorem repeat_node_concatenation (X : StillNeume Neume) (unskippabe : Unskippable X) (Y : StillNeume Neume) :
<: X :> * Y = X * <: X : * Y 丨 Y> := (by
  let R := : X :
  have eq : R = X * [R]? := repeat_node_equation X unskippabe
  have trans : R * Y = X * [R]? * Y := congrArg (fun Z : StillNeume Neume => Z * Y) eq
  rw [concatenation_associativity, skippable_concatenation] at trans
  exact trans
)

/-- 反复节点幂律 -/
theorem repeat_node_power (X : StillNeume Neume) (unskippable : Unskippable X) (n : Nat) : [X]? ^ n * [: X :]? = [: X :]? :=
match n with
  |0 => skip_concatenation [: X :]?
  |k + 1 => (by
    have one : [X]? * [: X :]? = [: X :]? := (by
      have eq : X * [: X :]? = <: X :> := (repeat_node_equation X unskippable).symm
      rw [skippable_concatenation, eq, (or_associativity <: X :> <: X :> <>).symm, or_idempotence]
    )
    have known : [X]? ^ k * [: X :]? = [: X :]? := repeat_node_power X unskippable k
    show [X]? * [X]? ^ k * [: X :]? = [: X :]?
    rw [concatenation_associativity, known]
    exact one
  )

/-- 反复节点幂等律 -/
theorem repeat_node_idempotence (X : StillNeume Neume) (unskippable : Unskippable X) : [: X :]? * [: X :]? = [: X :]? :=(by
  let L := [: X :]?
  let M := X * <L * L>
  have eq : <: X :> = X * L := repeat_node_equation X unskippable
  have split : L * L = M 丨 L := (by
    have first : L * L = <: X :> * L 丨 L := skippable_concatenation <: X :> L
    have next : <: X :> * L = X * L * L := congrArg (fun Z : StillNeume Neume => Z * L) eq
    rw [next, concatenation_associativity] at first
    exact first
  )
  -- M 遮蔽 x * L
  have short : L * L = [M]? := (by
    have unskippable_x : Unskippable X := (by
      have eq : X * # 丨 X = X * # := (shadow_equivalence (X#) X).mp unskippable
      unfold Unskippable
      rw [shadow_equivalence]
      exact eq
    )
    have shadow : AdjacentShadow M (X * L) := (shadow_equivalence M (X * L)).mp (unskippable_shadowing X (L * L) L unskippable_x)
    have open_L : L = [X * L]? := congrArg (fun Z : StillNeume Neume => [Z]?) eq
    have put_open : M 丨 L = M 丨 X * L 丨 <> := congrArg (fun Z : StillNeume Neume => M 丨 Z) open_L
    rw [(or_associativity M (X * L) <>).symm, shadow, split.symm] at put_open
    exact put_open
  )
  -- M 就满足反复节点方程
  have solution : M = X * [M]? := congrArg (fun Z : StillNeume Neume => X * Z) short
  have same : M = <: X :> := repeat_node_uniqueness X unskippable M solution
  rw [same] at short
  exact short
)

/-- 反复节点吸收律 -/
theorem repeat_node_absorb (X : StillNeume Neume) (unskippable : Unskippable X) : Absorb <: X :> [: X :]? := (by
  let L := [: X :]?
  have eq : <: X :> = X * L := repeat_node_equation X unskippable
  have front : <: X :> * L = X * L * L := congrArg (fun Z : StillNeume Neume => Z * L) eq
  rw [concatenation_associativity, repeat_node_idempotence, eq.symm] at front
  exact front
)

variable {Input : Type}

/-- 反复节点音域律 -/
theorem repeat_node_ambitus (ambitus : Ambitus (StillNeume Neume) Input) (X : StillNeume Neume) (unskip: Unskippable X) :
ambitus.of <: X :> = ambitus.of X := (by
  rw [repeat_node_equation X unskip]
  exact unskippable_ambitus ambitus X [: X :]? unskip
)