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

infixr:55 "丨" => OrOp.or
notation "<" X:51 ">" => X

-- 连接操作性质

/-- 吸收 -/
def Absorb {Neume : Type} [Mul Neume] (X Y: Neume) : Prop := X * Y = X

/-- 终止 -/
def Terminal {Neume : Type} [Mul Neume] (X: Neume) : Prop := ∀ Y : Neume, X * Y = X

-- 或操作性质

/-- 遮蔽 -/
def Shadow {Neume : Type} [OrOp Neume] (X Z: Neume) : Prop := ∀ Y : Neume, X 丨 Y 丨 Z = X 丨 Y

notation:50 X:51 " ≽ " Y:51 => Shadow X Y -- X 遮蔽 Y

/-- 邻遮蔽 -/
def AdjacentShadow {Neume : Type} [OrOp Neume] (X Y: Neume) : Prop := X 丨 Y = X

/-- 兜底 -/
def CatchAll {Neume : Type} [OrOp Neume] (X : Neume) : Prop := ∀ Y : Neume , AdjacentShadow X Y

public class Neumatic (Neume : Type) extends Mul Neume, OrOp Neume where
  /-- 忽略算子 -/
  skip : Neume
  /-- 屏蔽算子 -/
  mask : Neume
  /-- 收尾节点 -/
  closing : Neume
  /-- 截止节点 -/
  cutoff : Neume
  -- 经过节点见下

  -- 十一条公理
  /-- 算子不等律 -/
  operator_distinctness: mask ≠ skip
  -- 连接操作
  /-- 连接结合律 -/
  concatenation_associativity: ∀ X Y Z : Neume, <X * Y> * Z = X * <Y * Z>
  /-- 忽略律 -/
  skip_law: ∀ X : Neume, Absorb X skip
  /-- 收尾律 -/
  closing_law: Terminal closing
  /-- 截止律 -/
  cutoff_law: Terminal cutoff
  -- 或操作
  /-- 或结合律 -/
  or_associativity: ∀ X Y Z : Neume, <X 丨 Y> 丨 Z = X 丨 <Y 丨 Z>
  /-- 略过律 -/
  bypass_law: ∀ X : Neume, mask 丨 X = X
  -- 相互操作
  /-- 终止律 -/
  terminal_law: ∀ X Y : Neume , <X 丨 Y> * mask = <X 丨 Y> * closing -> Terminal X
  /-- 令谱分配律 -/
  neume_distributivity: ∀ X Y Z : Neume, (¬ CatchAll X) ->  <X 丨 Y> * Z = X * Z 丨 Y * Z
  /-- 跳过律 -/
  skippable_law: ∀ X Y : Neume, X * mask 丨 <X 丨 skip> * Y = X * mask 丨 Y
  /-- 遮蔽律 -/
  shadowing: ∀ X Y Z : Neume, Y ≽ Z ->X * Y ≽ X * Z

notation "<>" => Neumatic.skip
notation "#" => Neumatic.mask
notation "$" => Neumatic.closing
notation "!" => Neumatic.cutoff
notation "[" X "]" "?" => X 丨 <>
notation (priority := high) "[" X "]" => X 丨 $ --会和列表冲突
notation:lead X:max "#" => X * # -- 去跳过化操作

/-- 不可跳过 -/
def Unskippable {Neume : Type} [Neumatic Neume] (X : Neume) : Prop := (X#) ≽ X

/-- 经过节点 类似质数，前面不可再分（后面可能吞掉可跳过或可选节点）-/
def PassingNode {Neume : Type} [Neumatic Neume] (a : Neume) : Prop :=
  a ≠ <> ∧
  ¬ Terminal a ∧
  (∀ X Y : Neume, a = X * Y -> X = <> ∨ X = a) ∧
  (∀ X Y : Neume, a = X 丨 Y -> X = # ∨ X = a)

/-- 纯经过节点 经过节点的子集 -/
def PurePassingNode {Neume : Type} [Neumatic Neume] (a : Neume) : Prop :=
  a ≠ <> ∧
  (∀ X Y : Neume, a = X * Y -> X = <> ∨ Y = <>) ∧
  (∀ X Y : Neume, a = X 丨 Y -> X = a ∨ Y = a)