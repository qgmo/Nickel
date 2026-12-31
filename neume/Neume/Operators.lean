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

import Neume.Core
open Neumatic
variable {Neume : Type} [Neumatic Neume]

-- 连接操作基本算子性质证明

/-- 屏蔽算子后面部分不可达 -/
theorem mask_concatenation : Terminal (# : Neume) := by
  have eq: <# 丨 $> * # = <# 丨 $> * ($ : Neume) := by rw[bypass_law, closing_law, closing_law]
  exact terminal_law (# : Neume) ($) eq

/-- 忽略算子在前面也被忽略 -/
theorem skip_concatenation (X :Neume) : <> * X = X := by
  have skippable : # * # 丨 [#]? * X = # * # 丨 X := skippable_law # X
  rw [bypass_law, mask_concatenation, bypass_law, bypass_law] at skippable
  exact skippable

-- 或操作基本算子性质证明

/-- 忽略兜底律　-/
theorem skip_catch_all : CatchAll (<> : Neume) :=
  match Classical.em (CatchAll (<> : Neume)) with
  |Or.inl catch_all => catch_all
  |Or.inr no_catch_all => (by
    have close_twice : <> * # 丨 <<> 丨 <>> * $ = <> * # 丨 ($ : Neume) := skippable_law <> $ -- 幂等律
    rw [neume_distributivity <> <> $ no_catch_all, skip_concatenation, skip_concatenation, bypass_law, bypass_law] at close_twice
    have left : <<> 丨 $> * # = ($ : Neume) := by rw[neume_distributivity <> ($) # no_catch_all, skip_concatenation, bypass_law, closing_law]
    have right : <<> 丨 $> * $ = ($ : Neume) := by rw[neume_distributivity <> ($) ($) no_catch_all, closing_law, skip_concatenation, close_twice]
    have eq : <<> 丨 $> * # = <<> 丨 $> * ($ : Neume) := by rw[left, right]
    have terminal : Terminal (<> : Neume) := terminal_law <> ($) eq
    have what : <> * # = <> := terminal #
    rw [skip_concatenation] at what
    exact absurd what operator_distinctness
  )

/-- 屏蔽算子在后面也被忽略　-/
theorem or_mask (X :Neume) : AdjacentShadow X # := by
  have shadow : Shadow <> (<> : Neume) := fun Y => by rw[skip_catch_all, skip_catch_all]
  have ignored : # * <> 丨 X 丨 # * <> = # * <> 丨 X := shadowing # <> <> shadow X
  rw [skip_law, bypass_law, bypass_law] at ignored
  exact ignored

/-- 收尾兜底律 -/
theorem closing_catch_all : CatchAll ($ : Neume) := (
  match Classical.em (CatchAll ($ : Neume)) with
  |Or.inl catch_all => catch_all
  |Or.inr no_catch_all =>(by --类似反证法
    intro X
    unfold AdjacentShadow
    have same : $ 丨 $ = ($ : Neume) :=(by --需要幂等律，这里证一下，不然在 Shadowing 里
      have shadow : Shadow <> (<> : Neume) := fun Y => by rw[skip_catch_all, skip_catch_all]
      have h1 : Shadow ($ * <>) ($ * <>) := shadowing ($) <> <> shadow
      rw [skip_law] at h1
      unfold Shadow at h1
      have h2 : $ 丨 # 丨 $ = $ 丨 #:= h1 #
      rw [bypass_law, or_mask] at h2
      exact h2
    )
    have eq1 : [$]?# = ($ : Neume) := by rw [neume_distributivity ($) <> # no_catch_all, skip_concatenation, or_mask, closing_law]
    have eq2 : [$]? * $ = ($ : Neume) := by rw [neume_distributivity ($) <> ($) no_catch_all, skip_concatenation, closing_law, same]
    have eq3 : <[$]? 丨 #># = <[$]? 丨 #> * ($ : Neume) := by rw[or_mask, eq1, eq2]
    have terminal : Terminal [($ : Neume)]? := terminal_law ([$]?) # eq3
    have eq4 : [($ : Neume)]? = $ := by rw [ (terminal #).symm , eq1 ]
    rw [eq4.symm, or_associativity, skip_catch_all] -- [$]? = $ 表示 $ 兜底
  )
)

-- 不等性

--- 兜底性质

/-- 屏蔽算子不兜底 -/
theorem mask_not_catch_all : ¬ CatchAll (# : Neume) := fun if_catch_all => by
  have eq : # 丨 <> = (# : Neume) := if_catch_all <>
  rw [bypass_law] at eq
  exact operator_distinctness eq.symm

/-- 兜底令谱不是屏蔽算子 -/
theorem catch_all_not_mask (X : Neume) : CatchAll X -> X ≠ # := fun catch_all if_eq => by
  rw [if_eq] at catch_all
  exact mask_not_catch_all catch_all

/-- 收尾节点不等于屏蔽算子 -/
theorem closing_not_mask : ($ : Neume) ≠ # := catch_all_not_mask ($ : Neume) closing_catch_all

--- 终止性质

/-- 忽略算子不终止 -/
theorem skip_not_terminal : ¬ Terminal (<> : Neume) := fun if_terminal => by
  have eq : <> * # = (<> : Neume) := if_terminal #
  rw [skip_concatenation] at eq
  exact operator_distinctness eq

/-- 终止令谱不是忽略算子 -/
theorem terminal_not_skip (X : Neume) : Terminal X -> X ≠ <> := fun terminal if_eq => by
  rw [if_eq] at terminal
  exact skip_not_terminal terminal

/-- 收尾节点不等于忽略算子 -/
theorem closing_not_skip : ($ : Neume) ≠ <> := terminal_not_skip ($ : Neume) closing_law

/-- 截止节点不等于忽略算子 -/
theorem cutoff_not_skip : (! : Neume) ≠ <> := terminal_not_skip (! : Neume) cutoff_law




