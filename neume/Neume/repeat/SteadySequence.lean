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

import Neume.congruent.Shadow
open Neumatic
variable {Neume : Type} [Neumatic Neume]

/-- 渐稳谱列 -/
structure SteadySequence (Neume : Type) [Neumatic Neume] where
  /-- 第 n 份谱 -/
  neume : Nat -> Neume
  /-- 第 n 份谱定下来，则后面每一份的前 n 份谱一定不变 -/
  steady : ∀ n : Nat, neume n ≡_n neume (n + 1)

/-- 谱列连接 -/
instance : Mul (SteadySequence Neume) := { mul := fun S T => {
  neume := fun n : Nat => S.neume n * T.neume n
  steady := fun n : Nat => Congruent.concatenation n (S.neume n) (S.neume (n + 1)) (T.neume n) (T.neume (n + 1))
    (S.steady n) (T.steady n)
}}

/-- 谱列或 -/
instance : OrOp (SteadySequence Neume) := { or := fun S T => {
  neume := fun n : Nat => S.neume n 丨 T.neume n
  steady := fun n : Nat => Congruent.or n (S.neume n) (S.neume (n + 1)) (T.neume n) (T.neume (n + 1)) (S.steady n) (T.steady n)
}}

/-- 谱列同余 -/
def SequenceCongruent (S T : SteadySequence Neume) : Prop := ∀ n : Nat, S.neume n ≡_n T.neume n

notation:50 S:51 " ≡ " T:51 => SequenceCongruent S T -- 谱列同余 S ≡ T

/-- 谱列同余自反律 -/
theorem sequence_reflexivity (S : SteadySequence Neume) : S ≡ S := fun n => Congruent.reflexivity n (S.neume n)

/-- 谱列同余对称律 -/
theorem sequence_symmetry (S T : SteadySequence Neume) (same : S ≡ T) : T ≡ S := fun n => Congruent.symmetry n (S.neume n) (T.neume n) (same n)

/-- 谱列同余传递律 -/
theorem sequence_transitivity (S T U : SteadySequence Neume) (eqA : S ≡ T) (eqB : T ≡ U) : S ≡ U := fun n =>
  Congruent.transitivity n (S.neume n) (T.neume n) (U.neume n) (eqA n) (eqB n)

/-- 常谱列 类似 常数列 -/
def ConstantSequence (X : Neume) : SteadySequence Neume := {
  neume  := fun _ => X
  steady := fun n => Congruent.reflexivity n X
}

/-- 渐稳律 -/
theorem steady_law (S : SteadySequence Neume) (n k : Nat) : S.neume n ≡_n S.neume (n + k) :=
  match k with
  |0 => Congruent.reflexivity n (S.neume n)
  |j + 1 =>(by
    have known : S.neume n ≡_n S.neume (n + j) := steady_law S n j
    have next : S.neume (n + j) ≡_(n + j) S.neume (n + (j + 1)) := S.steady (n + j)
    have less : n ≤ n + j := Nat.le_add_right n j
    have down_next : S.neume (n + j) ≡_n S.neume (n + (j + 1)) :=
      congruence_order_reduction n (n + j) (S.neume (n+j)) (S.neume (n + (j + 1))) less next
    exact Congruent.transitivity n (S.neume n) (S.neume (n + j)) (S.neume (n + (j + 1))) known down_next
  )

/-- 渐稳遮蔽律 -/
theorem steady_shadow (S : SteadySequence Neume) (k : Nat) : MutualShadow (S.neume 1) (S.neume (k + 1)) :=(by
  have mod : S.neume 1 ≡_1 S.neume (1 + k) := steady_law S 1 k
  rw [Nat.add_comm] at mod
  have big : 1 > 0 := Nat.one_pos
  exact (congruence_shadow 1 (S.neume 1) (S.neume (k + 1)) big mod).left
)

/-- 渐稳兜底律 -/
theorem steady_catch_all (S : SteadySequence Neume) (k : Nat) : CatchAll (S.neume 1) ↔ CatchAll (S.neume (k + 1)) :=
  have shadow : MutualShadow (S.neume 1) (S.neume (k + 1)) := steady_shadow S k
  have can_to : CatchAll (S.neume 1) -> CatchAll (S.neume (k + 1)) := fun catch_all_1 =>(by
    have s1 : Shadow (S.neume (k + 1)) (S.neume 1) := shadow.right
    rw [shadow_equivalence] at s1
    exact (catch_all_third_criterion (S.neume (k + 1)) (S.neume 1) catch_all_1).mpr s1
  )
  have can_from : CatchAll (S.neume (k + 1)) -> CatchAll (S.neume 1) := fun catch_all_k =>(by
    have sk : Shadow (S.neume 1) (S.neume (k+1)) := shadow.left
    rw [shadow_equivalence] at sk
    exact (catch_all_third_criterion (S.neume 1) (S.neume (k + 1)) catch_all_k).mpr sk
  )
  Iff.intro can_to can_from

/-- 渐稳不可跳过律 -/
theorem steady_unskippable (S : SteadySequence Neume) (k : Nat) : Unskippable (S.neume 1) ↔ Unskippable (S.neume (k + 1)) := by
  have mod : S.neume 1 ≡_1 S.neume (1 + k) := steady_law S 1 k
  rw [Nat.add_comm] at mod
  have can_to : Unskippable (S.neume 1) -> Unskippable (S.neume (k + 1)) := fun unskip_1 =>
    congruence_unskippable 1 (S.neume 1) (S.neume (k + 1)) Nat.one_pos mod unskip_1
  have can_back : Unskippable (S.neume (k + 1)) -> Unskippable (S.neume 1) := fun unskip_k =>
    congruence_unskippable 1 (S.neume (k + 1)) (S.neume 1) Nat.one_pos (Congruent.symmetry 1 (S.neume 1) (S.neume (k + 1)) mod) unskip_k
  exact Iff.intro can_to can_back