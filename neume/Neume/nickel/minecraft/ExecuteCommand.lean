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

import Neume.nickel.ContentNode
import Neume.repeat.RondoNode
open Neumatic
variable {Neume : Type} [Neumatic Neume]
variable [Literal Neume]

/-- execute 命令的展开函数 -/
def ExecuteUnfold (modifiers conditions commands : StillNeume Neume) : UnfoldFunction Neume := fun R =>
  modifiers * R 丨 conditions * [R] 丨 StillLiteral "run" * <commands 丨 StillLiteral "execute" * R>

/-- execute 的展开函数是递进的 -/
theorem execute_is_progressive (modifiers conditions commands : StillNeume Neume)
(unskip_modifiers: Unskippable modifiers) (unskip_conditions : Unskippable conditions) :
Progressive (ExecuteUnfold modifiers conditions commands) := fun n A B mod => (
  let run : StillNeume Neume := StillLiteral "run"
  let execute : StillNeume Neume := StillLiteral "execute"
  have reflex (X : StillNeume Neume) : X ⊜_n X := Congruent.reflexivity n ((RepresentativeSequence X).neume n)

  -- 修饰子命令后面必须继续
  have first : modifiers * A ⊜_(n + 1) modifiers * B := inner_congruent_deeper n modifiers A B unskip_modifiers mod
  -- 条件子命令可以继续，也可以执行
  have optional : [A] ⊜_n [B] := inner_congruent_or n A B $ $ mod (reflex $)
  have second : conditions * [A] ⊜_(n + 1) conditions * [B] := inner_congruent_deeper n conditions [A] [B] unskip_conditions optional
  -- run 可以回去，且里面又有 execute
  have again : execute * A ⊜_n execute * B := inner_congruent_concatenation n execute execute A B (reflex execute) mod
  let rootA := commands 丨 execute * A
  let rootB := commands 丨 execute * B
  have root : rootA ⊜_n rootB := inner_congruent_or n commands commands (execute * A) (execute * B) (reflex commands) again
  have third : run * rootA ⊜_(n + 1) run * rootB := inner_congruent_deeper n run rootA rootB (still_literal_unskippable "run") root

  -- 三个选项并起来
  have middle : conditions * [A] 丨 run * rootA ⊜_(n + 1) conditions * [B] 丨 run * rootB :=
    inner_congruent_or (n + 1) (conditions * [A]) (conditions * [B]) (run * rootA) (run * rootB) second third
  inner_congruent_or (n + 1) (modifiers * A) (modifiers * B) _ _ first middle
)

/-- execute 命令方程 -/
theorem execute_equation (modifiers conditions commands : StillNeume Neume)
(progressive : Progressive (ExecuteUnfold modifiers conditions commands)):
  let R := <: ExecuteUnfold modifiers conditions commands :>
  R = modifiers * R 丨 conditions * [R] 丨 StillLiteral "run" * <commands 丨 StillLiteral "execute" * R> :=
  rondo_node_equation (ExecuteUnfold modifiers conditions commands) progressive