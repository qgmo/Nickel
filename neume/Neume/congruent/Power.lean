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

import Neume.congruent.Congruent
import Neume.Power
open Neumatic
variable {Neume : Type} [Neumatic Neume]

/-- 谱幂同余律 -/
theorem power_congruence (X Y: Neume) (n k : Nat) (mod : X ≡_n Y) : X ^ k ≡_n Y ^ k :=
  match k with
  |0 => Congruent.reflexivity n <>
  |j + 1 => (by
    rw [(neume_power_concatenation X j 1).symm, (neume_power_concatenation Y j 1).symm, neume_power_one, neume_power_one]
    exact Congruent.concatenation n (X^j) (Y^j) X Y (power_congruence X Y n j mod) mod
  )

/-- 谱幂加深律 -/
theorem power_deeper (X A B : Neume) (m n : Nat) (unskippable : Unskippable X) (mod : A ≡_m B)
: X ^ n * A ≡_(m + n) X ^ n * B :=
  match n with
  |0 =>(by
    rw [neume_power_zero, skip_concatenation, skip_concatenation, Nat.add_zero]
    exact mod
  )
  |k + 1 =>(by
    rw [Nat.add_comm k 1, (neume_power_concatenation X 1 k).symm, neume_power_one, concatenation_associativity X (X ^ k) A,
    concatenation_associativity X (X ^ k) B, Nat.add_comm 1 k, (Nat.add_assoc m k 1).symm]
    exact Congruent.deeper (m + k) X (X ^ k * A) (X ^ k * B) unskippable (power_deeper X A B m k unskippable mod)
  )

/-- 谱幂渐稳律 -/
theorem power_steady (X : Neume) (n : Nat) (unskippable : Unskippable X): [X]? ^ n ≡_n [X]? ^ (n + 1) := match n with
  |0 => Congruent.zero ([X]? ^ 0) ([X]? ^ 1)
  |k + 1 =>(by
    have known : [X]? ^ k ≡_k [X]? ^ (k + 1) := power_steady X k unskippable
    have inside : X * [X]? ^ k ≡_(k + 1) X * [X]? ^ (k + 1) := Congruent.deeper k X ([X]? ^ k) ([X]? ^ (k + 1)) unskippable known
    rw [skippable_power X k, skippable_power X (k + 1)] -- [X * [X]? ^k]? ≡ [X * [X]? ^ (k + 1)]?
    exact skippable_congruence (k + 1) (X * [X]? ^ k) (X * [X]? ^ (k + 1)) inside
  )