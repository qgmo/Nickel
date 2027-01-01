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

import Neume.shadowing.Unskippable
import Neume.Terminal
open Neumatic
variable {Neume : Type} [Neumatic Neume]

/-- 调式 -/
inductive NeumeMode
  |ordinary
  |skippable
  |catch_all
  |terminal
  |closing

def NeumeMode.is_skippable : NeumeMode -> Bool := fun m => match m with
  |.skippable => true
  |_ => false

def NeumeMode.is_catch_all : NeumeMode -> Bool := fun m => match m with
  |.skippable => true
  |.catch_all => true
  |.closing => true
  |_ => false

def NeumeMode.is_terminal : NeumeMode -> Bool := fun m => match m with
  |.terminal => true
  |.closing => true
  |_ => false

/-- 合调，X 至少满足的东西。需要注意，对于终止和兜底属性，合调下如果“满足”则是必然满足，“否”才是不一定满足。
对于可跳过属性则是反过来，“不可跳过”一定满足，但“可跳过”则是不保证满足 -/
def InMode (X : Neume) (mode : NeumeMode) : Prop := match mode with
  |.ordinary => Unskippable X
  |.skippable => CatchAll X
  |.catch_all => CatchAll X ∧ Unskippable X
  |.terminal => Terminal X
  |.closing => CatchAll X ∧ Terminal X

def NeumeMode.in (X : Neume) (mode : NeumeMode) : Prop := InMode X mode

/-- 本掉，X 恰好满足的调式 -/
def ProperMode (X : Neume) (mode : NeumeMode) : Prop := match mode with
  |.ordinary => ¬ CatchAll X ∧ ¬ Terminal X
  |.skippable => ¬ Unskippable X
  |.catch_all => CatchAll X ∧ Unskippable X ∧ ¬ Terminal X
  |.terminal => ¬ CatchAll X ∧ Terminal X
  |.closing => CatchAll X ∧ Terminal X

def NeumeMode.proper (X : Neume) (mode : NeumeMode) : Prop := ProperMode X mode

/-- 调式连接 -/
def NeumeMode.concatenation (l r : NeumeMode) : NeumeMode := match l, r with
  |.skippable, _ => r --可跳过要看右边
  |.ordinary, .terminal => .terminal
  |.ordinary, .closing => .terminal --连接会丢失右边的兜底和可跳过信息
  |.catch_all, .terminal => .closing
  |.catch_all, .closing => .closing
  |_, _ => l

/-- 调式或 -/
def NeumeMode.or (l r : NeumeMode) : NeumeMode := match l, r with
  |.ordinary, .terminal => .ordinary
  |.ordinary, .closing => .catch_all --或会丢失右边的终止信息
  |.ordinary, _ => r
  |.terminal, _ => r --左边的终止信息也会丢失，如果右边不终止的话
  |_, _ => l

instance : Mul NeumeMode := ⟨NeumeMode.concatenation⟩
instance : OrOp NeumeMode := ⟨NeumeMode.or⟩

/-- 本调合调律 -/
theorem proper_in_mode (X : Neume) (mode : NeumeMode) : mode.proper X -> mode.in X := fun prop => match mode, prop with
  |.ordinary, ⟨no_catch_all, _⟩ => no_catch_all_unskippable X no_catch_all
  |.skippable, un_unskip => not_unskippable_catch_all X un_unskip
  |.catch_all, ⟨catch_all, right⟩ => And.intro catch_all right.left
  |.terminal, ⟨_, terminal⟩ => terminal
  |.closing, a => a

/-- 合调或律 -/
theorem in_mode_or (X Y : Neume) (m n : NeumeMode) (XinM : m.in X) (YinN : n.in Y): (m 丨 n).in (X 丨 Y) := match m with
  -- 左边兜底
  |.skippable => match XinM with |x_catch => catch_all_or X Y (Or.inl x_catch)
  |.catch_all  => match XinM with |⟨x_catch, x_unskip⟩ =>(by
    rw [x_catch]
    exact XinM
  )
  |.closing  => match XinM with |⟨x_catch, x_terminal⟩ =>(by
    rw [x_catch]
    exact XinM
  )
  -- 左边普通，需要分五种情况
  |.ordinary => match XinM with |x_unskip => (match n with
    |.ordinary => match YinN with |y_unskip => unskippable_or X Y x_unskip y_unskip
    |.skippable => match YinN with |y_catch_all => catch_all_or X Y (Or.inr y_catch_all)
    |.catch_all => match YinN with |⟨y_catch, y_unskip⟩ => And.intro (catch_all_or X Y (Or.inr y_catch)) (unskippable_or X Y x_unskip y_unskip)
    |.terminal => match YinN with |y_terminal => unskippable_or X Y x_unskip (terminal_unskippable Y y_terminal)
    |.closing => match YinN with |⟨y_catch, y_terminal⟩ => (And.intro (catch_all_or X Y (Or.inr y_catch))
      (unskippable_or X Y x_unskip (terminal_unskippable Y y_terminal)))
  )
  -- 左边终止，需要分五种情况
  |.terminal => match XinM with |x_terminal =>(
    have x_unskip : Unskippable X := terminal_unskippable X x_terminal
    match n with
      |.ordinary => match YinN with |y_unskip => unskippable_or X Y x_unskip y_unskip
      |.skippable => match YinN with |y_catch_all => catch_all_or X Y (Or.inr y_catch_all)
      |.catch_all => match YinN with |⟨y_catch, y_unskip⟩ => And.intro (catch_all_or X Y (Or.inr y_catch)) (unskippable_or X Y x_unskip y_unskip)
      |.terminal => match YinN with |y_terminal => terminal_or X Y x_terminal y_terminal
      |.closing => match YinN with |⟨y_catch, y_terminal⟩ => And.intro (catch_all_or X Y (Or.inr y_catch)) (terminal_or X Y x_terminal y_terminal)
  )

/-- 合调连接律 -/
theorem in_mode_concatenation (X Y : Neume) (m n : NeumeMode) (XinM : m.in X) (YinN : n.in Y): (m * n).in (X * Y) := match m with
  -- 左边终止
  |.terminal => match XinM with |x_terminal => (by
    rw [x_terminal]
    exact x_terminal
  )
  |.closing => match XinM with |⟨x_catch_all, x_terminal⟩ => (by
    rw [x_terminal]
    exact XinM
  )
  -- 左边可跳过，看右边
  |.skippable => match XinM with |x_catch_all => match n with
    |.ordinary => match YinN with |y_unskip => unskippable_concatenation X Y (Or.inr y_unskip)
    |.skippable => match YinN with |y_catch_all => catch_all_concatenation X Y x_catch_all y_catch_all
    |.catch_all => match YinN with |⟨y_catch_all, y_unskip⟩ => (And.intro (catch_all_concatenation X Y x_catch_all y_catch_all)
      (unskippable_concatenation X Y (Or.inr y_unskip)))
    |.terminal => match YinN with |y_terminal => terminal_concatenation X Y (Or.inr y_terminal)
    |.closing => match YinN with |⟨y_catch_all, y_termianl⟩ => (And.intro (catch_all_concatenation X Y x_catch_all y_catch_all)
      (terminal_concatenation X Y (Or.inr y_termianl)))
  -- 左边普通
  |.ordinary => match XinM with |x_unskip => match n with
    |.terminal => match YinN with |y_terminal => terminal_concatenation X Y (Or.inr y_terminal)
    |.closing => match YinN with |⟨_, y_terminal⟩ => terminal_concatenation X Y (Or.inr y_terminal)
    |.ordinary |.skippable |.catch_all => unskippable_concatenation X Y (Or.inl x_unskip)
  -- 左边兜底
  |.catch_all => match XinM with |⟨x_catch_all, x_unskip⟩ => match n with
    |.terminal => match YinN with |y_terminal => (And.intro ((unskippable_catch_all_criterion X Y x_unskip).mpr x_catch_all)
      (terminal_concatenation X Y (Or.inr y_terminal)))
    |.closing => match YinN with |⟨_, y_terminal⟩ => (And.intro ((unskippable_catch_all_criterion X Y x_unskip).mpr x_catch_all)
      (terminal_concatenation X Y (Or.inr y_terminal)))
    |.ordinary |.skippable |.catch_all => (And.intro ((unskippable_catch_all_criterion X Y x_unskip).mpr x_catch_all)
      (unskippable_concatenation X Y (Or.inl x_unskip)))

/-- 本调唯一律 -/
theorem proper_mode_uniqueness (X : Neume) (m n : NeumeMode) (XinM : m.proper X) (XinN : n.proper X): m = n := match m, n with
  |.ordinary, .ordinary |.skippable, .skippable |.catch_all, .catch_all |.terminal, .terminal |.closing, .closing => rfl
  |.ordinary, .skippable => match XinM with |⟨no_catch, _⟩ => match XinN with |skip => absurd (no_catch_all_unskippable X no_catch) skip
  |.skippable, .ordinary => match XinN with |⟨no_catch, _⟩ => match XinM with |skip => absurd (no_catch_all_unskippable X no_catch) skip
  |.skippable, .terminal |.skippable, .closing => match XinM with |skip => match XinN with |⟨_, ter⟩ => absurd (terminal_unskippable X ter) skip
  |.terminal, .skippable |.closing, .skippable => match XinN with |skip => match XinM with |⟨_, ter⟩ => absurd (terminal_unskippable X ter) skip

/-- 本调存在律 -/
theorem proper_mode_existence : ∀ X : Neume, ∃ mode : NeumeMode, mode.proper X := fun X =>
  match Classical.em (CatchAll X), Classical.em (Terminal X) with
  |Or.inl catch_all, Or.inl terminal => ⟨.closing, And.intro catch_all terminal⟩
  |Or.inr no_catch_all, Or.inl terminal => ⟨.terminal, And.intro no_catch_all terminal⟩
  |Or.inl catch_all, Or.inr no_terminal => match Classical.em (Unskippable X) with
    |Or.inl unskip => ⟨.catch_all, And.intro catch_all (And.intro unskip no_terminal)⟩
    |Or.inr skip => ⟨.skippable, skip⟩
  |Or.inr no_catch_all, Or.inr no_terminal => ⟨.ordinary, And.intro no_catch_all no_terminal⟩

/-- 或走调律 -/
theorem or_off_key (A : Neume) (AinOrdinary : NeumeMode.ordinary.proper A) :
  ¬ (∀ (X Y : Neume) (m n : NeumeMode) (_ : m.proper X) (_: n.proper Y) , (m 丨 n).proper (X 丨 Y)) := fun always => (by
  have no_catch_all : ¬ CatchAll (A#) := fun if_catch => AinOrdinary.left (prefix_catch_all A (#) if_catch)
  have terminal : Terminal (A#) := terminal_concatenation A (#) (Or.inr mask_concatenation)
  have unskip : Unskippable A := no_catch_all_unskippable A AinOrdinary.left
  unfold Unskippable at unskip
  rw [shadow_equivalence] at unskip
  unfold AdjacentShadow at unskip
  have ordinary : NeumeMode.ordinary.proper (A# 丨 A) := always (A#) A .terminal .ordinary (And.intro no_catch_all terminal) AinOrdinary
  rw [unskip] at ordinary
  exact absurd terminal ordinary.right
)

/-- 连接走调律 -/
theorem concatenation_off_key (A : Neume) (AinOrdinary : NeumeMode.ordinary.proper A):
  ¬ (∀ (X Y : Neume) (m n : NeumeMode) (_ : m.proper X) (_: n.proper Y) , (m * n).proper (X * Y)) := fun always => (by
  have no_catch_all : ¬ CatchAll (A#) := fun if_catch => AinOrdinary.left (prefix_catch_all A (#) if_catch)
  have terminal : Terminal (A#) := terminal_concatenation A (#) (Or.inr mask_concatenation)
  have skippable : ¬ Unskippable [A#]? := fun if_unskip => (by
    unfold Unskippable at if_unskip
    rw [shadow_equivalence] at if_unskip
    unfold AdjacentShadow at if_unskip
    rw [neume_distributivity (A#) <> # no_catch_all, concatenation_associativity, mask_concatenation, skip_concatenation,
    or_mask, (or_associativity (A#) (A#) <>).symm, or_idempotence] at if_unskip
    have catch_all : CatchAll (A#) := (catch_all_second_criterion (A#)).mpr if_unskip
    exact no_catch_all catch_all
  )
  have eq : [A#]? * A = A# := (by
    rw [neume_distributivity (A#) (<>) A no_catch_all, concatenation_associativity, skip_concatenation, mask_concatenation]
    have shadow : A * (# * A) ≽ A * <> := no_catch_all_shadowing A (# * A) <> AinOrdinary.left
    rw[shadow_equivalence, mask_concatenation, skip_law] at shadow
    unfold AdjacentShadow at shadow
    rw [shadow]
  )
  have ordinary : NeumeMode.ordinary.proper ([A#]? * A) := always [A#]? A .skippable .ordinary skippable AinOrdinary
  rw [eq] at ordinary
  exact absurd terminal ordinary.right
)