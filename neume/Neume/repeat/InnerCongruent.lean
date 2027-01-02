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

import Neume.repeat.StillNeume
open Neumatic
variable {Neume : Type} [Neumatic Neume]

/-- 内同余 -/
def InnerCongruent (n : Nat) (A B: StillNeume Neume) : Prop :=
  (RepresentativeSequence A).neume n ≡_n (RepresentativeSequence B).neume n

notation:50 A:51 " ⊜_" n:max B:51 => InnerCongruent n A B -- A ⊜_n B A 与 B n阶内同余

/-- 内同余判定律 -/
theorem inner_congruent_criterion (n : Nat) (A B : StillNeume Neume) (S T : SteadySequence Neume)
(eqA : A = Quotient.mk' S) (eqB : B = Quotient.mk' T): A ⊜_n B ↔ S.neume n ≡_n T.neume n := (
  let Ra := RepresentativeSequence A
  let Rb := RepresentativeSequence B
  have eq1 : A = Quotient.mk' Ra := representative_sequence_law A
  have eq2 : B = Quotient.mk' Rb := representative_sequence_law B
  have eqS : S ≡ Ra := (by
    rw [eqA] at eq1
    exact Quotient.exact eq1
  )
  have eqT : T ≡ Rb := (by
    rw [eqB] at eq2
    exact Quotient.exact eq2
  )
  have can_to : A ⊜_n B -> S.neume n ≡_n T.neume n := fun eq => (
    have middle : S.neume n ≡_n Rb.neume n := Congruent.transitivity n (S.neume n) (Ra.neume n) (Rb.neume n) (eqS n) eq
    Congruent.transitivity n (S.neume n) (Rb.neume n) (T.neume n) middle (Congruent.symmetry n (T.neume n) (Rb.neume n) (eqT n))
  )
  have can_back : S.neume n ≡_n T.neume n -> A ⊜_n B := fun eq => (
    have middle : Ra.neume n ≡_n T.neume n := Congruent.transitivity n (Ra.neume n) (S.neume n) (T.neume n)
      (Congruent.symmetry n (S.neume n) (Ra.neume n) (eqS n)) eq
    Congruent.transitivity n (Ra.neume n) (T.neume n) (Rb.neume n) middle (eqT n)
  )
  Iff.intro can_to can_back
)

/-- 内同余相等律 -/
theorem inner_congruent_equality (A B : StillNeume Neume) : (∀ n : Nat , A ⊜_n B) ↔ A = B := (
  let Ra := RepresentativeSequence A
  let Rb := RepresentativeSequence B
  have eqA : A = Quotient.mk' Ra := representative_sequence_law A
  have eqB : B = Quotient.mk' Rb := representative_sequence_law B
  have can_to : (∀ n : Nat, A ⊜_n B) -> A = B := fun mod => (by
    have eq : Ra ≡ Rb := fun n : Nat => mod n
    rw [eqA, eqB]
    exact Quotient.sound eq
  )
  have can_back : A = B -> (∀ n : Nat, A ⊜_n B) := fun eq n => (by
    rw [eq]
    exact Congruent.reflexivity n (Rb.neume n)
  )
  Iff.intro can_to can_back
)

/-- 内同余连接律 -/
theorem inner_congruent_concatenation (n : Nat) (X1 Y1 X2 Y2 : StillNeume Neume) (mod1 : X1 ⊜_n Y1) (mod2 : X2 ⊜_n Y2)
: X1 * X2 ⊜_n Y1 * Y2 := (by
  let Rx1 := RepresentativeSequence X1
  let Rx2 := RepresentativeSequence X2
  let Ry1 := RepresentativeSequence Y1
  let Ry2 := RepresentativeSequence Y2
  have eqX : X1 * X2 = Quotient.mk' (Rx1 * Rx2) := (by
    rw [representative_sequence_law X1, representative_sequence_law X2]
    exact rfl
  )
  have eqY : Y1 * Y2 = Quotient.mk' (Ry1 * Ry2) := (by
    rw [representative_sequence_law Y1, representative_sequence_law Y2]
    exact rfl
  )
  have known : (Rx1 * Rx2).neume n ≡_n (Ry1 * Ry2).neume n :=
    Congruent.concatenation n (Rx1.neume n) (Ry1.neume n) (Rx2.neume n) (Ry2.neume n) mod1 mod2
  rw [inner_congruent_criterion n (X1 * X2) (Y1 * Y2) (Rx1 * Rx2) (Ry1 * Ry2) eqX eqY]
  exact known
)

/-- 内同余或律 -/
theorem inner_congruent_or (n : Nat) (X1 Y1 X2 Y2 : StillNeume Neume) (mod1 : X1 ⊜_n Y1) (mod2 : X2 ⊜_n Y2)
: X1 丨 X2 ⊜_n Y1 丨 Y2 := (by
  let Rx1 := RepresentativeSequence X1
  let Rx2 := RepresentativeSequence X2
  let Ry1 := RepresentativeSequence Y1
  let Ry2 := RepresentativeSequence Y2
  have eqX : X1 丨 X2 = Quotient.mk' (Rx1 丨 Rx2) := (by
    rw [representative_sequence_law X1, representative_sequence_law X2]
    exact rfl
  )
  have eqY : Y1 丨 Y2 = Quotient.mk' (Ry1 丨 Ry2) := (by
    rw [representative_sequence_law Y1, representative_sequence_law Y2]
    exact rfl
  )
  have known : (Rx1 丨 Rx2).neume n ≡_n (Ry1 丨 Ry2).neume n :=
    Congruent.or n (Rx1.neume n) (Ry1.neume n) (Rx2.neume n) (Ry2.neume n) mod1 mod2
  rw [inner_congruent_criterion n (X1 丨 X2) (Y1 丨 Y2) (Rx1 丨 Rx2) (Ry1 丨 Ry2) eqX eqY]
  exact known
)


/-- 内同余加深律 -/
theorem inner_congruent_deeper (n : Nat) (X A B: StillNeume Neume) (unskip : Unskippable X) (mod : A ⊜_n B)
: X * A ⊜_(n + 1) X * B := (by
  let Rx := RepresentativeSequence X
  let Ra := RepresentativeSequence A
  let Rb := RepresentativeSequence B
  have eqA : X * A = Quotient.mk' (Rx * Ra) := (by
    rw [representative_sequence_law X, representative_sequence_law A]
    exact rfl
  )
  have eqB : X * B = Quotient.mk' (Rx * Rb) := (by
    rw [representative_sequence_law X, representative_sequence_law B]
    exact rfl
  )
  have unskippable : Unskippable (Rx.neume (n + 1)) := (by
    rw [representative_sequence_law X] at unskip
    have known : Unskippable (Rx.neume 1) := (still_unskippable_criterion Rx).mp unskip
    exact (steady_unskippable Rx n).mp known
  )

  have step : Ra.neume (n + 1) ≡_n Rb.neume (n + 1) := (
    have middle : Ra.neume (n + 1) ≡_n Rb.neume n := Congruent.transitivity n (Ra.neume (n + 1)) (Ra.neume n) (Rb.neume n)
      (Congruent.symmetry n (Ra.neume n) (Ra.neume (n + 1)) (Ra.steady n)) mod
    Congruent.transitivity n (Ra.neume (n + 1)) (Rb.neume n) (Rb.neume (n + 1)) middle (Rb.steady n)
  )
  have known : (Rx * Ra).neume (n+1) ≡_(n + 1) (Rx * Rb).neume (n + 1) :=
    Congruent.deeper n (Rx.neume (n + 1)) (Ra.neume (n + 1)) (Rb.neume (n + 1)) unskippable step
  rw [inner_congruent_criterion (n + 1) (X * A) (X * B) (Rx * Ra) (Rx * Rb) eqA eqB]
  exact known
)

/-- 内同余降阶律 -/
theorem inner_congruent_order_reduction (m n : Nat) (A B: StillNeume Neume) (less : m ≤ n) (mod : A ⊜_n B) : A ⊜_m B := (by
  let Ra := RepresentativeSequence A
  let Rb := RepresentativeSequence B
  have ⟨k, eq⟩ := Nat.exists_eq_add_of_le less
  have low : Ra.neume n ≡_m Rb.neume n := congruence_order_reduction m n (Ra.neume n) (Rb.neume n) less mod
  rw [eq] at low
  have middle : Ra.neume m ≡_m Rb.neume (m + k) := Congruent.transitivity m (Ra.neume m) (Ra.neume (m + k)) (Rb.neume (m + k))
    (steady_law Ra m k) low
  exact Congruent.transitivity m (Ra.neume m) (Rb.neume (m + k)) (Rb.neume m) middle
    (Congruent.symmetry m (Rb.neume m) (Rb.neume (m + k)) (steady_law Rb m k))
)

/-- 内同余遮蔽律 -/
theorem inner_congruent_shadow (n : Nat) (A B : StillNeume Neume) (require : n > 0) (mod : A ⊜_n B) : A ∼ B :=
  have emm : ∀ P Q : StillNeume Neume, P ⊜_1 Q -> P ≽ Q := fun P Q modPQ => (by
    let S := RepresentativeSequence P
    let T := RepresentativeSequence Q
    have first : S.neume 1 ∼ T.neume 1 := (congruence_shadow 1 (S.neume 1) (T.neume 1) Nat.one_pos modPQ).left
    have eq : S 丨 T ≡ S := fun m : Nat => match m with
      |0 => Congruent.zero (S.neume 0 丨 T.neume 0) (S.neume 0)
      |k + 1 => (by
        have s_shadow : S.neume (k + 1) ≽ S.neume 1 := (steady_shadow S k).right
        have t_shadow : T.neume 1 ≽ T.neume (k + 1) := (steady_shadow T k).left
        have middle : S.neume (k + 1) ≽ T.neume 1 := shadow_transitivity (S.neume (k + 1)) (S.neume 1) (T.neume 1) s_shadow first.left
        have shadow : S.neume (k + 1) ≽ T.neume (k + 1) := shadow_transitivity (S.neume (k + 1)) (T.neume 1) (T.neume (k + 1)) middle t_shadow
        rw [shadow_equivalence] at shadow
        show S.neume (k + 1) 丨 T.neume (k + 1) ≡_(k + 1) S.neume (k + 1)
        rw [shadow]
        exact Congruent.reflexivity (k + 1) (S.neume (k + 1))
      )
    rw [shadow_equivalence, representative_sequence_law P, representative_sequence_law Q]
    exact Quotient.sound eq
  )
  have mod1 : A ⊜_1 B := inner_congruent_order_reduction 1 n A B require mod
  have back1 : B ⊜_1 A := Congruent.symmetry 1 ((RepresentativeSequence A).neume 1) ((RepresentativeSequence B).neume 1) mod1
  And.intro (emm A B mod1) (emm B A back1)
