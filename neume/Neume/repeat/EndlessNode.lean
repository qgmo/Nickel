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

import Neume.repeat.RepeatNode
open Neumatic
variable {Neume : Type} [Neumatic Neume]

/-- 无终节点 -/
noncomputable def EndlessNode (X : StillNeume Neume) (unskippable : Unskippable X) : StillNeume Neume := <: X :>#

/-- 无终方程 -/
theorem endless_equation (X : StillNeume Neume) (unskippable : Unskippable X) : <: X :># = X * <: X :># :=(by
  have eq : <: X :># = X * < <: X :># 丨 #> := repeat_node_concatenation X unskippable #
  rw [or_mask] at eq
  exact eq
)

/-- 无终唯一律 -/
theorem endless_uniqueness (C S T : SteadySequence Neume) (unskippable : Unskippable (C.neume 1))
(loopS : S ≡ C * S) (loopT : T ≡ C * T) : S ≡ T := fun n : Nat => match n with
  |0 => Congruent.zero (S.neume 0) (T.neume 0)
  |k + 1=> (
    have known : S.neume k ≡_k T.neume k := endless_uniqueness C S T unskippable loopS loopT k
    let n : Nat := k + 1
    let Cn := C.neume n
    let Sn := S.neume n
    let Tn := T.neume n
    have eq : Sn ≡_k Tn := (
      have stepS : S.neume k ≡_k Sn := S.steady k
      have middle : Sn ≡_k T.neume k := Congruent.transitivity k Sn (S.neume k) (T.neume k)
        (Congruent.symmetry k (S.neume k) Sn stepS) known
      Congruent.transitivity k Sn (T.neume k) Tn middle (T.steady k)
    )
    have unskip_n : Unskippable (Cn) := (steady_unskippable C k).mp unskippable
    have trans : Cn * Sn ≡_n Cn * Tn := Congruent.deeper k Cn Sn Tn unskip_n eq
    have middle : Sn ≡_n Cn * Tn := Congruent.transitivity n Sn (Cn * Sn) (Cn * Tn) (loopS n) trans
    Congruent.transitivity n Sn (Cn * Tn) Tn middle (Congruent.symmetry n Tn (Cn * Tn) (loopT n))
  )

/-- 无终节点唯一律 -/
theorem endless_node_uniqueness (A X Y : StillNeume Neume) (unskippable : Unskippable A) (loopX : X = A * X) (loopY : Y = A * Y)
: X = Y := by
  let ⟨C, eqA⟩ := Quotient.exists_rep A
  let ⟨S, eqX⟩ := Quotient.exists_rep X
  let ⟨T, eqY⟩ := Quotient.exists_rep Y
  rw [eqA.symm] at unskippable
  have unskip_c : Unskippable (C.neume 1) := (still_unskippable_criterion C).mp unskippable
  have eqS: S ≡ C * S := (by
    rw [eqX.symm, eqA.symm] at loopX
    exact Quotient.exact loopX
  )
  have eqT: T ≡ C * T := (by
    rw [eqY.symm, eqA.symm] at loopY
    exact Quotient.exact loopY
  )
  have mod : S ≡ T := endless_uniqueness C S T unskip_c eqS eqT
  rw [eqX.symm, eqY.symm]
  exact Quotient.sound mod

/-- 无终节点判定律 -/
theorem endless_node_criterion (X A : StillNeume Neume) (unskippable : Unskippable X) : A = <: X :># ↔ X * A = A :=
  have can_to : A = <: X :># -> X * A = A := fun eq => (by
    have trans : X * A = X * <: X :># := by rw [eq]
    rw [trans]
    rw [endless_equation] at eq
    exact eq.symm
  )
  have can_back : X * A = A -> A = <: X :># := fun eq => (
    let R := <: X :>#
    have loop : R = X * R := endless_equation X unskippable
    endless_node_uniqueness X A R unskippable eq.symm loop
  )
  Iff.intro can_to can_back

/-- 无终节点终止律 -/
theorem endless_node_terminal (X : StillNeume Neume) (unskip : Unskippable X) : Terminal (<: X :>#) := by
  intro Y
  rw [concatenation_associativity, mask_concatenation]

/-- 反复节点无终律 -/
theorem repeat_node_endless (X : StillNeume Neume) (unskip : Unskippable X) : <: X :> * X = <: X :># := by
  let R := <: X :>
  have eq : R * X = X * <R * X 丨 X> := repeat_node_concatenation X unskip X
  have shadow : Shadow (X * <R * X 丨 X>) (X * <>) := unskippable_shadowing X <R * X 丨 X> <> unskip
  rw [skip_law, shadow_equivalence, eq.symm] at shadow
  rw [shadow] at eq
  rw [endless_node_criterion]
  exact eq.symm


