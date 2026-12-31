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

import Neume.Optional
open Neumatic
variable {Neume : Type} [Neumatic Neume]

def Neumatic.power (X : Neume) : Nat -> Neume := fun n : Nat => match n with
  | 0 => <>
  | k + 1 => X * power X k

instance : Pow Neume Nat := ⟨power⟩

theorem neume_power_zero (X : Neume) : X ^ 0 = <> := @rfl Neume <>

theorem neume_power_one (X : Neume) : X ^ 1 = X := by exact (skip_law X)

/-- 同底谱幂连接律 -/
theorem neume_power_concatenation (X : Neume) (m n : Nat) : X ^ m * X ^ n = X ^ (m + n) :=
  match m with
  | 0 => (by
    rw [neume_power_zero X, skip_concatenation]
    simp
  )
  | k + 1 => (by
    have eq : X ^ (k + 1) = X ^ k * X ^ 1 := by rw [neume_power_concatenation X k 1]
    rw [eq, concatenation_associativity]
    have eq2 : X ^ 1 * X ^ n = X ^ (1 + n) := (by
      rw [neume_power_one X, Nat.add_comm]
      exact @rfl Neume (X ^ (n + 1))
    )
    rw [eq2]
    rw [neume_power_concatenation, Nat.add_assoc]
  )

/-- 忽略幂律 -/
theorem skip_power (n : Nat) : <> ^ n = (<> : Neume) :=
  match n with
  | 0 => neume_power_zero <>
  | k + 1 => by rw[(neume_power_concatenation <> k 1).symm, neume_power_one <>, skip_law, skip_power]

/-- 吸收幂律 -/
theorem absorb_power (X : Neume) (absorb : Absorb X X) (n : Nat) (require : n > 0) : X ^ n = X :=
  match n with
  | 1 => neume_power_one X
  | k + 2 =>(by
    have eq : X ^ (k + 2) = X * X ^ (k + 1) := rfl
    rw [eq, absorb_power X absorb (k + 1) (Nat.succ_pos k), absorb]
  )

/-- 终止幂律 -/
theorem terminal_power (X : Neume) (terminal : Terminal X) (n : Nat) (require : n > 0) : X ^ n = X
:= absorb_power X (terminal X) n require

/-- 谱幂乘方律 -/
theorem neume_power_multiply (X : Neume) (m n: Nat) : (X ^ m) ^ n = X ^ (m * n) :=
  match n with
  | 0 => (by
    rw [neume_power_zero (X ^ m)]
    simp
    rw [neume_power_zero]
  )
  | k + 1 =>(by
    rw [Nat.mul_succ, (neume_power_concatenation X (m * k) m).symm, (neume_power_concatenation (X^m) k 1).symm,
    neume_power_one, neume_power_multiply]
  )

/-- 兜底幂律-/
theorem catch_all_power (X : Neume) (catch_all : CatchAll X) (n : Nat) : CatchAll (X^n) := match n with
  | 0 => skip_catch_all
  | k + 1 =>(by
    rw [(neume_power_concatenation X k 1).symm, neume_power_one]
    exact catch_all_concatenation (X^k) X (catch_all_power X catch_all k) catch_all
  )

/-- 谱幂遮蔽律 -/
theorem power_shadowing (X : Neume) (m n: Nat) (not_zero: n>0) : Shadow (X^m) (X^n) := by
  rw [shadow_equivalence]
  unfold AdjacentShadow
  exact match Classical.em (CatchAll X) with
  | Or.inl catch_all => catch_all_power X catch_all m (X^n)
  | Or.inr no_catch_all => match m with
    | 0 => by rw [neume_power_zero, skip_catch_all]
    | k + 1 => match n with
      | s + 1 => (by
        rw[(Nat.add_comm k 1), (Nat.add_comm s 1), (neume_power_concatenation X 1 k).symm,
        (neume_power_concatenation X 1 s).symm, neume_power_one]
        have shadow : Shadow (X * X ^ k) (X * X ^ s) := no_catch_all_shadowing X (X ^ k) (X ^ s) no_catch_all
        rw [shadow_equivalence] at shadow
        exact shadow
      )

/-- 谱幂遮蔽判定律 -/
theorem power_shadow_criterion (X Y : Neume) (m n : Nat) (m_require : m > 0) (n_require : n > 0)
: Shadow (X ^ m) (Y ^ n) ↔ Shadow X Y :=
  -- 幂遮蔽自己的底
  have shadow_base : ∀ Z : Neume, ∀ k : Nat, Shadow (Z ^ k) Z := fun Z k => (by
    have s : Shadow (Z ^ k) (Z ^ 1) := power_shadowing Z k 1 (Nat.succ_pos 0)
    rw [neume_power_one] at s
    exact s
  )
  -- 底遮蔽自己的幂
  have shadow_it_power : ∀ Z : Neume, ∀ k : Nat, k > 0 -> Shadow Z (Z ^ k) := fun Z k require => (by
    have s : Shadow (Z ^ 1) (Z ^ k) := power_shadowing Z 1 k require
    rw [neume_power_one] at s
    exact s
  )
  have can_to : Shadow (X ^ m) (Y ^ n) -> Shadow X Y := fun shadow =>(
    have middle : Shadow X (Y ^ n) := shadow_transitivity X (X ^ m) (Y ^ n) (shadow_it_power X m m_require) shadow
    shadow_transitivity X (Y ^ n) Y middle (shadow_base Y n)
  )
  have can_from : Shadow X Y -> Shadow (X ^ m) (Y ^ n) := fun shadow =>(
    have middle : Shadow X (Y ^ n) := shadow_transitivity X Y (Y ^ n) shadow (shadow_it_power Y n n_require)
    shadow_transitivity (X ^ m) X (Y ^ n) (shadow_base X m) middle
  )
  Iff.intro can_to can_from

/-- 可跳过幂律 -/
theorem skippable_power (X: Neume) (n : Nat) : [X]? ^ (n + 1) = [X * [X]? ^ n]? :=
  match Classical.em (CatchAll X) with
  |Or.inl catch_all => (by
    rw [catch_all, catch_all_concatenation X (X^n) catch_all (catch_all_power X catch_all n)]
    have eq: X * X ^ n = X ^ 1 * X ^ n := by rw[neume_power_one]
    rw [eq, neume_power_concatenation, Nat.add_comm]
  )
  |Or.inr no_catch_all =>(by
    rw [Nat.add_comm,(neume_power_concatenation (X 丨 <>) 1 n).symm, neume_power_one,
      neume_distributivity X <> ([X]? ^ n) no_catch_all, skip_concatenation]
    exact match n with
    | 0 => by rw [neume_power_zero]
    | k + 1 => (by
      have shadow : Shadow (X * [X]? ^ (k + 1)) (X * [X]? ^ k) := no_catch_all_shadowing X ([X]? ^ (k + 1)) ([X]? ^ k) no_catch_all
      rw [shadow_equivalence] at shadow
      have replace_tail (A : Neume) : A 丨 [X]? ^ (k + 1) = A 丨 X * [X]? ^ k 丨 <> := by rw [skippable_power X k]
      rw [replace_tail, ← or_associativity, shadow]
    )
  )

/-- 可选幂律 -/
theorem optional_power (X: Neume) (n : Nat) : [X] ^ (n + 1) = [X * [X] ^ n] := by
  have eq : [X] ^ (n + 1) = [X] * [X] ^ n := rfl
  have catch_all : CatchAll ([X] ^ n) := catch_all_power [X] (optional_catch_all X) n
  rw [eq, catch_all_distributivity X $ ([X]^n) catch_all, closing_law]

/-- 收尾等价幂律 -/
theorem closing_equivalence_power (X : Neume) (n : Nat) : [X]? ^ n * $ = [X] ^ n * $ :=
  match n with
  |0 => rfl
  |k + 1 => (by
    have move :∀ Z : Neume, [X * Z] * $ = [X * <Z * $>] := (by
      intro Z
      rw [catch_all_distributivity (X * Z) ($) ($) closing_catch_all, closing_law, concatenation_associativity]
    )
    have known : [X]? ^ k * $ = [X] ^ k * $ := closing_equivalence_power X k

    rw [skippable_power, closing_equivalence, move, known] --变化左边
    rw [optional_power, move] --变化右边
  )

/-- 屏蔽等价幂律 -/
theorem mask_equivalence_power (X : Neume) (n : Nat) : [X]? ^ n * # = X ^ n * # :=
  match n with
  |0 => rfl
  |k + 1 => (by
    have known : [X]? ^ k * # = X ^ k * # := mask_equivalence_power X k
    have eq : X ^ (k + 1) = X * X ^ k := rfl
    rw [skippable_power, mask_equivalence, concatenation_associativity, known] --左边
    rw [eq, concatenation_associativity] --右边
  )