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
open Neumatic
variable {Neume : Type} [Neumatic Neume]

/-- 同余终止第三判定律 -/
theorem terminal_congruence_third_criterion (n : Nat) (X Y : Neume) (y_terminal : Terminal Y):
CongruentTerminal n X ↔ CongruentAbsorb n X Y :=
  have can_to : CongruentTerminal n X -> CongruentAbsorb n X Y := fun known => known Y
  have can_back : CongruentAbsorb n X Y -> CongruentTerminal n X := fun mod => (by
    intro Z
    have eq1 : X * Y * Z ≡_n X * Z := Congruent.concatenation n (X * Y) X Z Z mod (Congruent.reflexivity n Z)
    rw [concatenation_associativity, y_terminal] at eq1
    have eq2 : X * Z ≡_n X * Y := Congruent.symmetry n (X * Y) (X * Z) eq1
    exact Congruent.transitivity n (X * Z) (X * Y) X eq2 mod
  )
  Iff.intro can_to can_back

/-- 同余终止第一判定律 -/
theorem terminal_congruence_first_criterion (n : Nat) (X : Neume) : CongruentTerminal n X ↔ CongruentAbsorb n X $ :=
  terminal_congruence_third_criterion n X ($) closing_law

/-- 同余终止第二判定律 -/
theorem terminal_congruence_second_criterion (n : Nat) (X : Neume) : CongruentTerminal n X ↔ CongruentAbsorb n X # :=
  terminal_congruence_third_criterion n X # mask_concatenation