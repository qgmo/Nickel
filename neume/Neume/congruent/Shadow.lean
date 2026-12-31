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
import Neume.shadowing.MutualShadow
open Neumatic
variable {Neume : Type} [Neumatic Neume]

/-- 同余遮蔽律 -/ --显然，但没想到证明如此复杂
theorem congruence_shadow (n : Nat) (X Y : Neume) (require : n > 0) (mod : X ≡_n Y) : MutualShadow X Y ∧ MutualShadow (X#) (Y#) :=
  match mod with
  |Congruent.zero X Y => absurd require (Nat.lt_irrefl 0)
  |Congruent.reflexivity n X => And.intro (mutual_shadow_reflexivity X) (mutual_shadow_reflexivity (X#))
  |Congruent.symmetry n Y X known =>(
    have h : MutualShadow Y X ∧ MutualShadow (Y#) (X#) := congruence_shadow n Y X require known
    And.intro h.left.symm h.right.symm
  )
  |Congruent.transitivity n X M Y knownXM knownMY => (
    have shadowXM : MutualShadow X M ∧ MutualShadow (X#) (M#) := congruence_shadow n X M require knownXM
    have shadowMY : MutualShadow M Y ∧ MutualShadow (M#) (Y#) := congruence_shadow n M Y require knownMY
    And.intro (mutual_shadow_transitivity X M Y shadowXM.left shadowMY.left)
    (mutual_shadow_transitivity (X#) (M#) (Y#) shadowXM.right shadowMY.right)
  )
  |Congruent.or n M1 N1 M2 N2 knownM1N1 knownM2N2 => (
    have shadowM1N1 : MutualShadow M1 N1 ∧ MutualShadow (M1#) (N1#) := congruence_shadow n M1 N1 require knownM1N1
    have shadowM2N2 : MutualShadow M2 N2 ∧ MutualShadow (M2#) (N2#) := congruence_shadow n M2 N2 require knownM2N2
    have left : MutualShadow (M1 丨 M2) (N1 丨 N2) := mutual_shadow_or M1 N1 M2 N2 shadowM1N1.left shadowM2N2.left
    have right : MutualShadow (<M1 丨 M2>#) (<N1 丨 N2>#) := (
      match (Classical.em (CatchAll M1)) with
      |Or.inr no_catch_all => (by
        have n_not_catch_all : ¬ CatchAll N1 := fun if_catch_all => (by
          have can_catch_all : AdjacentShadow M1 N1 -> CatchAll M1 := (catch_all_third_criterion M1 N1 if_catch_all).mpr
          rw [(shadow_equivalence M1 N1).symm] at can_catch_all
          exact absurd (can_catch_all shadowM1N1.left.left) no_catch_all
        )
        rw [neume_distributivity M1 M2 # no_catch_all, neume_distributivity N1 N2 # n_not_catch_all]
        exact mutual_shadow_or (M1#) (N1#) (M2#) (N2#) shadowM1N1.right shadowM2N2.right
      )
      |Or.inl catch_all => (by
        have n_shadow_m : Shadow N1 M1 := shadowM1N1.left.right
        rw [shadow_equivalence] at n_shadow_m
        have n_catch_all : CatchAll N1 := (catch_all_third_criterion N1 M1 catch_all).mpr n_shadow_m
        rw [catch_all, n_catch_all]
        exact shadowM1N1.right
      )
    )
    And.intro left right
  )
  |Congruent.deeper k M N1 N2 unskippable knownN1N2 =>(by
    have left : MutualShadow (M * N1) (M * N2) :=
      And.intro (unskippable_shadowing M N1 N2 unskippable) (unskippable_shadowing M N2 N1 unskippable)
    have right : MutualShadow (M * N1#) (M * N2#) :=
      And.intro (unskippable_shadowing M (N1#) (N2#) unskippable) (unskippable_shadowing M (N2#) (N1#) unskippable)
    rw [concatenation_associativity, concatenation_associativity]
    exact And.intro left right
  )
  |Congruent.terminal n M N known =>(
    have left : MutualShadow (M * $) M :=(
      have l : Shadow (M * $) M := (by
        have as : AdjacentShadow ($ : Neume) <> := closing_catch_all <>
        rw [(shadow_equivalence ($) <>).symm] at as
        have s : Shadow (M * $) (M * <>) := shadowing M ($) <> as
        rw [skip_law] at s
        exact s
      )
      have r : Shadow M (M * $) := neume_shadowing M ($)
      And.intro l r
    )
    have right : MutualShadow (M * $ * #) (M#) := (by
      rw [concatenation_associativity, closing_law]
      have l : Shadow (M * $) (M#) :=(by
        have as : AdjacentShadow ($ : Neume) # := closing_catch_all #
        rw [(shadow_equivalence ($) #).symm] at as
        exact shadowing M ($) # as
      )
      have r : Shadow (M#) (M * $) :=(by
        match Classical.em (CatchAll M) with
        |Or.inl catch_all =>(
          have s : MutualShadow ((M 丨 N)#) ((M 丨 N) * $) ∧ MutualShadow ((M 丨 N)# * #) ((M 丨 N) * $ * #) :=
            congruence_shadow n ((M 丨 N)#) ((M 丨 N) * $) require known
          rw [concatenation_associativity, mask_concatenation, concatenation_associativity, closing_law] at s
          rw [catch_all] at s
          exact s.left.left
        )
        |Or.inr no_catch_all => exact no_catch_all_shadowing M # ($) no_catch_all
        )
      exact And.intro l r
      )
    And.intro left right
  )
  |Congruent.concatenation n M1 N1 M2 N2 knownM1N1 knownM2N2 => (
    have shadowM1N1 : MutualShadow M1 N1 ∧ MutualShadow (M1#) (N1#) := congruence_shadow n M1 N1 require knownM1N1
    have shadowM2N2 : MutualShadow M2 N2 ∧ MutualShadow (M2#) (N2#) := congruence_shadow n M2 N2 require knownM2N2
    have left : MutualShadow (M1 * M2) (N1 * N2) := mutual_shadow_concatenation M1 N1 M2 N2 shadowM1N1.left shadowM1N1.right shadowM2N2.left
    have right : MutualShadow (M1 * M2 * #) (N1 * N2 * #) :=(by
      rw [concatenation_associativity, concatenation_associativity]
      exact mutual_shadow_concatenation M1 N1 (M2#) (N2#) shadowM1N1.left shadowM1N1.right shadowM2N2.right
    )
    And.intro left right
  )

/-- 同余不可跳过律 -/
theorem congruence_unskippable (n : Nat) (X : Neume) (Y : Neume) (require : n > 0) (mod : X ≡_n Y) (unskippable : Unskippable X) :
Unskippable Y := (
  have shadow : MutualShadow X Y ∧ MutualShadow (X#) (Y#) := congruence_shadow n X Y require mod
  have YtoX : Shadow (Y#) X := shadow_transitivity (Y#) (X#) X shadow.right.right unskippable
  shadow_transitivity (Y#) X Y YtoX shadow.left.left
)
