/-
Copyright 2027 QGMoe
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

版权所有 2027 QGMoe
根据Apache许可证第2.0版（“本许可证”）许可；
除非符合本许可证的规定，否则你不得使用此文件。
你可以在此获取本许可证的副本：

http://www.apache.org/licenses/LICENSE-2.0

除非所适用法律要求或经书面同意，在本许可证下分发的软件是“按原样”分发的，
没有任何形式的担保或条件，不论明示或默示。
请查阅本许可证了解有关本许可证下许可和限制的具体要求。
中文译文来自开放原子开源基金会，非官方译文，如有疑议请以英文原文为准
-/

import Neume.Node
open Neumatic
variable {Neume : Type} [Neumatic Neume]

/-- 不可跳过或律 -/
theorem unskippable_or (X Y: Neume) (x_unskip : Unskippable X) (y_unskip : Unskippable Y) : Unskippable (X 丨 Y) := (by
  unfold Unskippable
  rw [shadow_equivalence]
  unfold AdjacentShadow
  rw[(distributivity_criterion X).mpr x_unskip, (or_associativity (X# 丨 Y#) X Y).symm, or_associativity (X#) (Y#) X, x_unskip]
  unfold Unskippable at y_unskip
  rw [shadow_equivalence] at y_unskip
  rw [or_associativity ,y_unskip]
)

/-- 不可跳过连接律 -/
theorem unskippable_concatenation (X Y: Neume) : Unskippable X ∨ Unskippable Y -> Unskippable (X * Y) := fun or =>(by
  unfold Unskippable
  rw [concatenation_associativity]
  exact match or with
    |Or.inr y_unskip => shadowing X (Y#) Y y_unskip
    |Or.inl x_unskip => unskippable_shadowing X (Y#) Y x_unskip
  )

/-- 不可跳过兜底判定律 -/
theorem unskippable_catch_all_criterion (X Y : Neume) (unskippable : Unskippable X) : CatchAll (X * Y) ↔ CatchAll X := (
  have can_to :CatchAll (X * Y) -> CatchAll X := fun catch_all_xy => ((concatenation_catch_all_criterion X Y).mp catch_all_xy).left
  have can_back : CatchAll X -> CatchAll (X*Y) := fun catch_all_x => (by
    unfold Unskippable at unskippable
    rw [shadow_equivalence] at unskippable
    have catch_all_xm : CatchAll (X#) := (catch_all_third_criterion (X#) X catch_all_x).mpr unskippable
    have catch_all_r : CatchAll (X# 丨 Y) := catch_all_or (X#) Y (Or.inl catch_all_xm)
    exact (concatenation_catch_all_criterion X Y).mpr (And.intro catch_all_x catch_all_r)
  )
  Iff.intro can_to can_back
)