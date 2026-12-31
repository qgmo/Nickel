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

import Neume.Node
open Neumatic
variable {Neume : Type} [Neumatic Neume]

-- 可选规则

--- 可选与或

/-- 可选兜底律 -/
theorem optional_catch_all (X : Neume) : CatchAll [X] := by
  intro Y
  unfold AdjacentShadow
  rw [or_associativity, closing_catch_all]

/-- 可选或律 -/
theorem optional_or (X Y: Neume): X 丨 [Y] = [X 丨 Y] := by rw[or_associativity X Y $]

--- 可选与连接

/-- 可选连接律 -/
theorem optional_concatenation (X Y: Neume) (h : ¬ CatchAll X) : [X * Y] = [X] * Y := by
  rw [neume_distributivity X $ Y h, closing_law]

/-- 可选展平律 -/
theorem optional_flattening (X Y: Neume): [X * [Y]] = [X] * [Y] := by
  rw [catch_all_distributivity X $ [Y] (optional_catch_all Y), closing_law]

-- 嵌套定律

theorem optional_in_optional (X : Neume) : [[X]] = [X] := optional_catch_all X $

theorem optional_in_skippable (X : Neume) : [[X]]? = [X] := optional_catch_all X <>

theorem skippable_in_optional (X : Neume) : [[X]?] = [X]? := skippable_catch_all X $

theorem skippable_in_skippable (X : Neume) : [[X]?]? = [X]? := skippable_catch_all X <>

/-- 收尾等价律 -/
theorem closing_equivalence (X : Neume) : [X]? * $ = [X] * $ := by
  rw [catch_all_distributivity X <> $ closing_catch_all, catch_all_distributivity X $ $ closing_catch_all, skip_concatenation, closing_law]