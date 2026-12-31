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

import Neume.repeat.InnerCongruent
open Neumatic
variable {Neume : Type} [Neumatic Neume]

/-- 展开函数 -/
abbrev UnfoldFunction (Neume : Type) [Neumatic Neume] := StillNeume Neume -> StillNeume Neume

/-- 展开 -/
def Unfold (n : Nat) (F : UnfoldFunction Neume) : UnfoldFunction Neume := match n with
  |0 => fun R => R
  |k + 1 => fun R => F (Unfold k F R)

notation:max "*^" n:max F:max => Unfold n F

/-- 递进 -/
def Progressive (F : UnfoldFunction Neume) : Prop := ∀ (n : Nat) (A B : StillNeume Neume), A ⊜_n B -> F A ⊜_(n + 1) F B

/-- 展开复合律 -/
theorem unfold_composition (m n : Nat) (F : UnfoldFunction Neume) (A : StillNeume Neume) : *^m F (*^n F A) = *^(m + n) F A := match m with
  |0 => (by
    rw [Nat.zero_add]
    exact rfl
  )
  |k + 1 => (by
    have known : *^k F (*^n F A) = *^(k + n) F A := unfold_composition k n F A
    rw [Nat.add_assoc, Nat.add_comm 1 n]
    show F (*^k F (*^n F A)) = F (*^(k + n) F A)
    rw [known]
  )

/-- 展开乘方律 -/
theorem unfold_multiply (m n : Nat) (F : UnfoldFunction Neume) (A : StillNeume Neume) : *^m *^ n F A = *^(m * n) F A := match m with
  |0 => (by
    rw [Nat.zero_mul]
    exact rfl
  )
  |k + 1 => (by
    have known : *^k *^n F A = *^(k * n) F A := unfold_multiply k n F A
    rw [Nat.succ_mul, Nat.add_comm (k * n) n]
    rw [(unfold_composition n (k * n) F A).symm]
    show *^n F (*^k *^n F A ) = *^n F (*^(k * n) F A)
    rw [known]
  )

/-- 递进展开内同余律 -/
theorem progressive_unfold_inner_congruence (n : Nat) (F : UnfoldFunction Neume) (progressive : Progressive F) (A B : StillNeume Neume)
: *^n F A ⊜_n *^n F B := match n with
  |0=> Congruent.zero ((RepresentativeSequence A).neume 0) ((RepresentativeSequence B).neume 0)
  |k + 1 => (
    have known : *^k F A ⊜_k *^k F B := progressive_unfold_inner_congruence k F progressive A B
    progressive k (*^k F A ) (*^k F B) known
  )

/-- 递进展开谱列 -/
noncomputable def ProgressiveUnfoldSequence (F : UnfoldFunction Neume) (progressive : Progressive F) : SteadySequence Neume := {
  neume := fun n : Nat => (RepresentativeSequence (*^n F (#))).neume n
  steady := fun n : Nat => (
    let Ra := RepresentativeSequence (*^n F (#))
    let Rb := RepresentativeSequence (*^(n + 1) F (#))
    have mod : *^n F (#) ⊜_n *^(n + 1) F (#) := (by
      have known : *^n F (#) ⊜_n *^n F (*^1 F (#)) := progressive_unfold_inner_congruence n F progressive (#) (*^1 F (#))
      rw [unfold_composition] at known
      exact known
    )
    Congruent.transitivity n (Ra.neume n) (Rb.neume n) (Rb.neume (n + 1)) mod (Rb.steady n)
  )
}