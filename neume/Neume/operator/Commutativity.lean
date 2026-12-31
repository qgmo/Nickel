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

import Neume.Operators
open Neumatic
variable {Neume : Type} [Neumatic Neume]

namespace Neume.Operator.Commutativity

/-- 连接不可交换 -/
theorem concatenation_not_commutative : ¬ (∀ X Y : Neume, X * Y = Y * X) := fun if_commutative => by
  have eq : $ * # = # * $ := if_commutative $ #
  rw [closing_law, mask_concatenation] at eq
  exact closing_not_mask eq

/-- 或不可交换 -/
theorem or_not_commutative : ¬ (∀ X Y : Neume, X 丨 Y = Y 丨 X) := fun if_commutative => by
  have eq : $ 丨 <> = <> 丨 $ := if_commutative $ <>
  rw [closing_catch_all, skip_catch_all] at eq
  exact closing_not_skip eq

end Neume.Operator.Commutativity