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

/-- 谱同余，简称同余，X ≡_n Y 称 X 与 Y n 阶同余 -/
inductive Congruent : Nat -> Neume -> Neume -> Prop
  /-- 零阶同余，一定存在，最基本定义 -/
  |zero (X Y : Neume) : Congruent 0 X Y
  /-- 自反性 -/
  |reflexivity (n : Nat) (X : Neume) : Congruent n X X
  /-- 对称性 -/
  |symmetry (n : Nat) (X Y : Neume) : Congruent n X Y -> Congruent n Y X
  /-- 传递性 -/
  |transitivity (n : Nat) (X Y Z : Neume) : Congruent n X Y -> Congruent n Y Z -> Congruent n X Z
  /-- 或 -/
  |or (n : Nat) (X1 Y1 X2 Y2 : Neume) : Congruent n X1 Y1 -> Congruent n X2 Y2 -> Congruent n (X1 丨 X2) (Y1 丨 Y2)
  /-- 连接 -/
  |concatenation (n : Nat) (X1 Y1 X2 Y2 : Neume) : Congruent n X1 Y1 -> Congruent n X2 Y2 -> Congruent n (X1 * X2) (Y1 * Y2)
  /-- 加深 -/
  |deeper (n : Nat) (X Y1 Y2 : Neume) : Unskippable X -> Congruent n Y1 Y2 -> Congruent (n + 1) (X * Y1) (X * Y2)
  /-- 同余版终止律 -/
  |terminal (n : Nat) (X Y : Neume) : Congruent n (<X 丨 Y> * #) (<X 丨 Y> * $) -> Congruent n (X * $) X

notation:50 X:51 " ≡_" n:max Y:51 => Congruent n X Y

/-- 同余降阶律 -/
theorem congruence_order_reduction (m n: Nat) (X Y : Neume) (less : m ≤ n) (congruent : X ≡_n Y) : X ≡_m Y :=
  match congruent with
  |Congruent.zero X Y => (by
    have eq : m = 0 := Nat.le_zero.mp less
    rw [eq]
    exact Congruent.zero X Y
  )
  |Congruent.reflexivity n X => Congruent.reflexivity m X
  |Congruent.symmetry n Y X known => Congruent.symmetry m Y X (congruence_order_reduction m n Y X less known)
  |Congruent.transitivity n X M Y knownXM knownMY =>
  Congruent.transitivity m X M Y (congruence_order_reduction m n X M less knownXM) (congruence_order_reduction m n M Y less knownMY)
  |Congruent.or n X1 Y1 X2 Y2 knownX1Y1 knownX2Y2 =>
  Congruent.or m X1 Y1 X2 Y2 (congruence_order_reduction m n X1 Y1 less knownX1Y1) (congruence_order_reduction m n X2 Y2 less knownX2Y2)
  |Congruent.concatenation n X1 Y1 X2 Y2 knownX1Y1 knownX2Y2 =>
  Congruent.concatenation m X1 Y1 X2 Y2 (congruence_order_reduction m n X1 Y1 less knownX1Y1) (congruence_order_reduction m n X2 Y2 less knownX2Y2)
  |Congruent.terminal n M N known =>
  Congruent.terminal m M N (congruence_order_reduction m n (<M 丨 N> * #) (<M 丨 N> * $) less known)
  |Congruent.deeper k M N1 N2 unskippable knownN1N2 => match m with
    |0 => Congruent.zero (M * N1) (M * N2)
    |j + 1 => (by --将前面的降到 m-1
      have lessK : j ≤ k := Nat.le_of_lt_succ less
      have c : N1 ≡_j N2 := congruence_order_reduction j k N1 N2 lessK knownN1N2
      exact Congruent.deeper j M N1 N2 unskippable c
    )

/-- 可跳过同余律 -/
theorem skippable_congruence (n : Nat) (X Y : Neume) (mod : X ≡_n Y) : [X]? ≡_n [Y]? :=
  Congruent.or n X Y <> <> mod (Congruent.reflexivity n <>)

/-- 可选同余律 -/
theorem optional_congruence (n : Nat) (X Y : Neume) (mod : X ≡_n Y) : [X] ≡_n [Y] :=
  Congruent.or n X Y ($) ($) mod (Congruent.reflexivity n $)

/-- 去跳过化同余律 -/
theorem unskip_congruence (n : Nat) (X Y : Neume) (mod : X ≡_n Y) : X# ≡_n Y# :=
  Congruent.concatenation n X Y # # mod (Congruent.reflexivity n #)

-- 同余终止

/-- 同余吸收 -/
def CongruentAbsorb (n : Nat) (X Y : Neume) : Prop := X * Y ≡_n X -- X 关于 Y n 阶吸收

/-- 同余终止 -/
def CongruentTerminal (n : Nat) (X : Neume) : Prop := ∀ Y : Neume, X * Y ≡_n X -- X n 阶终止