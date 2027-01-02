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

import Neume.repeat.Unfold
import Neume.repeat.EndlessNode
open Neumatic
variable {Neume : Type} [Neumatic Neume]

/-- 回旋节点 -/
noncomputable def RondoNode (F : UnfoldFunction Neume) (progressive : Progressive F) : StillNeume Neume
:= Quotient.mk' (ProgressiveUnfoldSequence F progressive)

set_option quotPrecheck false in
notation:lead ":" F:51 ":" => RondoNode F (by assumption)

/-- 回旋节点内同余律 -/
theorem rondo_node_inner_congruence (n : Nat) (F : UnfoldFunction Neume) (progressoive : Progressive F) : <: F :> ⊜_n *^n F (#) := (by
  let R := ProgressiveUnfoldSequence F progressoive
  let S := (RepresentativeSequence (*^n F (#)))
  rw [inner_congruent_criterion n <: F :> (*^n F (#)) R S rfl (representative_sequence_law (*^n F (#)))]
  exact Congruent.reflexivity n (S.neume n)
)

/-- 回旋节点方程 -/
theorem rondo_node_equation (F : UnfoldFunction Neume) (progressive : Progressive F) : <: F :> = F <: F :> := (
  let R := <: F :>
  have mod : ∀ n : Nat , R ⊜_n F R := fun n : Nat => (
    let Middle := *^(n + 1) F (#)
    have known : R ⊜_n *^n F (#) := rondo_node_inner_congruence n F progressive
    have left : R ⊜_(n + 1) Middle := rondo_node_inner_congruence (n + 1) F progressive
    have right : F R ⊜_(n + 1) Middle := progressive n R (*^n F (#)) known
    let Rl := RepresentativeSequence R
    let Rm := RepresentativeSequence Middle
    let Rr := RepresentativeSequence (F R)
    have both : R ⊜_(n + 1) F R := Congruent.transitivity (n + 1) (Rl.neume (n + 1)) (Rm.neume (n + 1)) (Rr.neume (n + 1)) left
      (Congruent.symmetry (n + 1) (Rr.neume (n + 1)) (Rm.neume (n + 1)) right)
    inner_congruent_order_reduction n (n + 1) R (F R) (Nat.le_add_right n 1) both
  )
  (inner_congruent_equality R (F R) ).mp mod
)

/-- 回旋节点唯一律 -/
theorem rondo_node_uniqueness (F : UnfoldFunction Neume) (progressive : Progressive F) (A B : StillNeume Neume)
(eqA : A = F A) (eqB : B = F B) : A = B := (
  let rec mod : ∀ n : Nat, A ⊜_n B := fun n : Nat => match n with
    |0 => Congruent.zero ((RepresentativeSequence A).neume 0) ((RepresentativeSequence B).neume 0)
    |k + 1 => (by
      have known : A ⊜_k B := mod k
      have trans : F A ⊜_(k + 1) F B := progressive k A B known
      rw [eqA.symm, eqB.symm] at trans
      exact trans
    )
  (inner_congruent_equality A B).mp mod
)

/-- 反复节点递进律 -/
theorem repeat_node_progressive (X : StillNeume Neume) (unskip : Unskippable X) : Progressive (fun R => X * [R]?) := fun n A B mod => (
  have skip: <> ⊜_n (<> : StillNeume Neume) := Congruent.reflexivity n ((RepresentativeSequence (<> : StillNeume Neume)).neume n)
  have inside : [A]? ⊜_n [B]? := inner_congruent_or n A B <> <> mod skip
  inner_congruent_deeper n X [A]? [B]? unskip inside
)

/-- 反复节点回旋律 -/
theorem repeat_node_rondo (X : StillNeume Neume) (unskip : Unskippable X) :
<: X :> = RondoNode (fun R => X * [R]?) (repeat_node_progressive X unskip) := (
  let F : UnfoldFunction Neume := fun R => X * [R]?
  have progressive : Progressive F := repeat_node_progressive X unskip
  rondo_node_uniqueness F progressive <: X :> <: F :> (repeat_node_equation X unskip) (rondo_node_equation F progressive)
)

/-- 无终节点递进律 -/
theorem endless_node_progressive (X : StillNeume Neume) (unskip : Unskippable X) : Progressive (fun R => X * R) := fun n A B mod =>
  inner_congruent_deeper n X A B unskip mod

/-- 无终节点回旋律 -/
theorem endless_node_rondo (X : StillNeume Neume) (unskip : Unskippable X) :
<: X :># = RondoNode (fun R => X * R) (endless_node_progressive X unskip) := (
  let F : UnfoldFunction Neume := fun R => X * R
  have progressive : Progressive F := endless_node_progressive X unskip
  rondo_node_uniqueness F progressive (<: X :>#) <: F :> (endless_equation X unskip) (rondo_node_equation F progressive)
)

variable {Input : Type}

/-- 回旋节点音域律 -/
theorem rondo_node_ambitus (ambitus : Ambitus (StillNeume Neume) Input) (F : UnfoldFunction Neume) (progressive : Progressive F) :
ambitus.of <: F :> = ambitus.of (F #) := by
  have mod0 : <: F :> ⊜_0 # := Congruent.zero ((RepresentativeSequence <: F :>).neume 0) ((RepresentativeSequence (#)).neume 0)
  have mod : F <: F :> ⊜_1 F # := progressive 0 <: F :> # mod0
  rw [(rondo_node_equation F progressive).symm] at mod
  exact (mutual_shadow_ambitus ambitus <: F :> (F #)).mp (inner_congruent_shadow 1 <: F :> (F #) Nat.one_pos mod)