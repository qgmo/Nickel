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

import Neume.repeat.SteadySequence
import Neume.congruent.Power
import Neume.repeat.StillNeume
open Neumatic
variable {Neume : Type} [Neumatic Neume]

/-- 反复谱列 -/
def RepeatSequence (X : Neume) (unskippable : Unskippable X) : SteadySequence Neume := {
  neume := fun n : Nat => match n with
    |0 => #
    |k + 1 => X * [X]? ^ k
  steady := fun n : Nat => match n with
    |0 => Congruent.zero # (X * [X]? ^ 0)
    |k + 1 => Congruent.deeper k X ([X]? ^ k) ([X]? ^ (k + 1)) unskippable (power_steady X k unskippable)
}

/-- 反复方程 -/
theorem repeat_equation (X : Neume) (unskippable : Unskippable X) :
RepeatSequence X unskippable ≡ ConstantSequence X * <RepeatSequence X unskippable 丨 ConstantSequence <>> := fun n : Nat =>(by
  let R := RepeatSequence X unskippable
  have next : X * [R.neume n]? = R.neume (n + 1) := match n with
    |0 => (by
      have left : X * [(# : Neume)]? = X := by rw [bypass_law, skip_law]
      have right : X * [X]? ^ 0 = X := by rw[neume_power_zero, skip_law]
      show X * [#]? = X * [X]? ^ 0
      rw [left, right]
    )
    |k + 1 => (by
      have eq : [X]? ^ (k+1) = [X * [X]? ^ k]? := skippable_power X k
      show X * [X * [X]? ^ k]? = X * [X]? ^ (k + 1)
      exact congrArg (fun Y : Neume => X * Y) eq.symm
    )
  have steady : R.neume n ≡_n R.neume (n + 1) := R.steady n
  rw [next.symm] at steady
  exact steady
)

/-- 反复唯一律 -/
theorem repeat_uniqueness (X : Neume) (unskippable : Unskippable X) (S : SteadySequence Neume) :
S ≡ ConstantSequence X * <S 丨 ConstantSequence <>> -> S ≡ RepeatSequence X unskippable := fun eq n =>(match n with
  |0 => Congruent.zero (S.neume 0) #
  |k + 1 => (by
    let n : Nat := k + 1
    let R := RepeatSequence X unskippable
    let Sk := S.neume k
    let Rk := R.neume k
    let Sn := S.neume n
    let Rn := R.neume n
    -- S 和 R 的第 n 份 k 阶同余
    have step : Sn ≡_k Rn :=(
      have known : Sk ≡_k Rk := repeat_uniqueness X unskippable S eq k
      have stepS : Sn ≡_k Sk := Congruent.symmetry k Sk Sn (S.steady k)
      have stepR : Rk ≡_k Rn := R.steady k
      have stepMiddle : Sn ≡_k Rk := Congruent.transitivity k Sn Sk Rk stepS known
      Congruent.transitivity k Sn Rk Rn stepMiddle stepR
    )
    -- X * [Sn]? ≡_n X * [Rn]?
    have next : X * [Sn]? ≡_n X * [Rn]? :=(
      have middle : [Sn]? ≡_k [Rn]? := skippable_congruence k Sn Rn step
      Congruent.deeper k X [Sn]? [Rn]? unskippable middle
    )
    -- 显然 S 和 R 都满足方程
    have eqS : Sn ≡_n X * [Sn]? := eq n
    have eqR : X * [Rn]? ≡_n Rn := Congruent.symmetry n Rn (X * [Rn]?) (repeat_equation X unskippable n)
    have final : Sn ≡_n Rn :=(
      have eq1 : Sn ≡_n X * [Rn]? := Congruent.transitivity n Sn (X * [Sn]?) (X * [Rn]?) eqS next
      Congruent.transitivity n Sn (X * [Rn]?) Rn eq1 eqR
    )
    exact final
  )
)

/-- 反复息谱 -/
def RepeatStill (X : Neume) (unskippable : Unskippable X) : StillNeume Neume := Quotient.mk' (RepeatSequence X unskippable)

/-- 反复息谱方程 -/
theorem repeat_still_equation (X : Neume) (unskippable : Unskippable X) :
RepeatStill X unskippable = ConstantStill X * [RepeatStill X unskippable]? := Quotient.sound (repeat_equation X unskippable)

/-- 反复息谱唯一律 -/
theorem repeat_still_uniqueness (X : Neume) (unskippable : Unskippable X) (A : StillNeume Neume) :
A = ConstantStill X * [A]? -> A = RepeatStill X unskippable :=
  Quotient.inductionOn A (fun S eq =>(
    have mod : S ≡ ConstantSequence X * <S 丨 ConstantSequence <>> := Quotient.exact eq
    Quotient.sound (repeat_uniqueness X unskippable S mod)
  ))