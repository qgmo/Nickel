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

import Neume.repeat.SteadySequence
import Neume.congruent.Operators
import Neume.congruent.Terminal
open Neumatic
variable {Neume : Type} [Neumatic Neume]

/-- 渐稳谱列在谱列同余意义上等价 -/
instance : Setoid (SteadySequence Neume) :={
  r:= SequenceCongruent
  iseqv := {
    refl := fun S => sequence_reflexivity S
    symm := fun {S T} => sequence_symmetry S T
    trans := fun {S T U} => sequence_transitivity S T U
  }
}

/-- 息谱 -/
def StillNeume (Neume : Type) [Neumatic Neume]: Type :=  Quotient (inferInstance : Setoid (SteadySequence Neume))

/-- 常息谱 -/
def ConstantStill (X : Neume): StillNeume Neume := Quotient.mk' (ConstantSequence X)

/-- 代表谱列 -/
noncomputable def RepresentativeSequence (X : StillNeume Neume): SteadySequence Neume := Classical.choose (Quotient.exists_rep X)

/--　代表谱列律 -/
theorem representative_sequence_law (X : StillNeume Neume) : X = Quotient.mk' (RepresentativeSequence X) :=
  (Classical.choose_spec (Quotient.exists_rep X)).symm

/-- 息谱连接 -/
instance : Mul (StillNeume Neume) := {
  mul:= fun A B => Quotient.liftOn₂ A B (fun S T => Quotient.mk' (S * T)) (fun S1 T1 S2 T2 eq1 eq2 =>(
    have eq : S1 * T1 ≡ S2 * T2 := fun n : Nat =>
      Congruent.concatenation n (S1.neume n) (S2.neume n) (T1.neume n) (T2.neume n) (eq1 n) (eq2 n)
    Quotient.sound eq
  ))
}

/-- 息谱或 -/
instance : OrOp (StillNeume Neume) := {
  or:= fun A B => Quotient.liftOn₂ A B (fun S T => Quotient.mk' (S 丨 T)) (fun S1 T1 S2 T2 eq1 eq2 =>(
    have eq : S1 丨 T1 ≡ S2 丨 T2 := fun n : Nat =>
      Congruent.or n (S1.neume n) (S2.neume n) (T1.neume n) (T2.neume n) (eq1 n) (eq2 n)
    Quotient.sound eq
  ))
}

/-- 息谱兜底判定律 -/
theorem still_catch_all_criterion (S : SteadySequence Neume) :
CatchAll (Neume := StillNeume Neume) (Quotient.mk' S) ↔ CatchAll (S.neume 1) :=
  have can_to : CatchAll (Neume := StillNeume Neume) (Quotient.mk' S) -> CatchAll (S.neume 1) := fun catch_all Y =>(by
    have mod : S 丨 ConstantSequence Y ≡ S := Quotient.exact (catch_all (ConstantStill Y))
    have mod1 : S.neume 1 丨 Y ≡_1 S.neume 1 := mod 1
    have shadow : Shadow (S.neume 1) (S.neume 1 丨 Y) := (congruence_shadow 1 (S.neume 1 丨 Y) (S.neume 1) Nat.one_pos mod1).left.right
    rw [shadow_equivalence] at shadow
    unfold AdjacentShadow at shadow
    rw [(or_associativity (S.neume 1) (S.neume 1) Y).symm, or_idempotence] at shadow
    exact shadow
  )
  have can_from : CatchAll (S.neume 1) -> CatchAll (Neume := StillNeume Neume) (Quotient.mk' S) := fun catch_all A =>(
    Quotient.inductionOn A (fun T =>(
      have mod : S 丨 T ≡ S := fun n : Nat => match n with
        |0 => Congruent.zero (S.neume 0 丨 T.neume 0) (S.neume 0)
        |k + 1 =>(by
          have catch_all_k : CatchAll (S.neume (k + 1)) := (steady_catch_all S k).mp catch_all
          have eq : S.neume (k + 1) 丨 T.neume (k + 1) = S.neume (k + 1) := catch_all_k (T.neume (k + 1))
          show S.neume (k + 1) 丨 T.neume (k + 1) ≡_(k + 1) S.neume (k + 1)
          rw [eq]
          exact Congruent.reflexivity (k + 1) (S.neume (k + 1))
        )
      Quotient.sound mod
    ))
  )
  Iff.intro can_to can_from

-- 息谱的公理

/-- 息谱算子不等律 -/
theorem still_operator_distinctness : ConstantStill (# : Neume) ≠ ConstantStill <> := fun if_eq =>
  have mod : (ConstantSequence (# : Neume)) ≡ (ConstantSequence <>) := Quotient.exact if_eq
  have eq : (# : Neume) ≡_1 <> := mod 1
  absurd eq (operator_incongruence 1 Nat.one_pos)

/-- 息谱连接结合律 -/
theorem still_concatenation_associativity (A B C: StillNeume Neume) : <A * B> * C = A * <B * C> :=
  Quotient.inductionOn₃ A B C (fun S T U => (
    have eq : <S * T> * U ≡ S * <T * U> := fun n : Nat => (by
      show <S.neume n * T.neume n> * U.neume n ≡_n S.neume n * <T.neume n * U.neume n>
      rw [concatenation_associativity]
      exact Congruent.reflexivity n (S.neume n * <T.neume n * U.neume n>)
    )
    Quotient.sound eq
  ))

/-- 息谱忽略律 -/
theorem still_skip_law (A : StillNeume Neume) : Absorb A (ConstantStill <>) :=
  Quotient.inductionOn A (fun S => (
    have eq : S * (ConstantSequence <>) ≡ S := fun n : Nat => (by
      show S.neume n * <> ≡_n S.neume n
      rw [skip_law]
      exact Congruent.reflexivity n (S.neume n)
    )
    Quotient.sound eq
  ))

/-- 息谱收尾律 -/
theorem still_closing_law : Terminal (ConstantStill ($ : Neume)) := by
  intro X
  exact Quotient.inductionOn X (fun S => (
    have eq : (ConstantSequence $) * S ≡ (ConstantSequence $) := fun n : Nat =>(by
      show $ * S.neume n ≡_n $
      rw [closing_law]
      exact Congruent.reflexivity n $
    )
    Quotient.sound eq
  ))

/-- 息谱截止律 -/
theorem still_cutoff_law : Terminal (ConstantStill (! : Neume)) := by
  intro X
  exact Quotient.inductionOn X (fun S => (
    have eq : (ConstantSequence !) * S ≡ (ConstantSequence !) := fun n : Nat =>(by
      show ! * S.neume n ≡_n ! ;
      rw [cutoff_law]
      exact Congruent.reflexivity n !
    )
    Quotient.sound eq
  ))

/-- 息谱或结合律 -/
theorem still_or_associativity (X Y Z : StillNeume Neume) : <X 丨 Y> 丨 Z = X 丨 <Y 丨 Z> :=
  Quotient.inductionOn₃ X Y Z (fun S T U => (
    have eq : <S 丨 T> 丨 U ≡ S 丨 <T 丨 U> := fun n : Nat => (by
      show <S.neume n 丨 T.neume n> 丨 U.neume n ≡_n S.neume n 丨 <T.neume n 丨 U.neume n>
      rw [or_associativity]
      exact Congruent.reflexivity n (S.neume n 丨 <T.neume n 丨 U.neume n>)
    )
    Quotient.sound eq
  ))

/-- 息谱略过律 -/
theorem still_bypass_law : ∀ X : StillNeume Neume, (ConstantStill (# : Neume)) 丨 X = X := by
  intro X
  exact Quotient.inductionOn X (fun S => (
    have eq : (ConstantSequence (#)) 丨 S ≡ S := fun n : Nat => (by
      show # 丨 S.neume n ≡_n S.neume n
      rw [bypass_law]
      exact Congruent.reflexivity n (S.neume n)
    )
    Quotient.sound eq
  ))

/-- 息谱终止律 -/
theorem still_terminal_law (X Y : StillNeume Neume) : <X 丨 Y> * (ConstantStill (#)) = <X 丨 Y> * (ConstantStill ($)) -> Terminal X :=
  Quotient.inductionOn₂ X Y (fun S T eq A => Quotient.inductionOn A (fun U =>(
    have mod : S * U ≡ S := fun n : Nat =>(
      have same : <S 丨 T> * ConstantSequence (#) ≡ <S 丨 T> * ConstantSequence ($) := Quotient.exact eq
      have same_n : <S.neume n 丨 T.neume n> * # ≡_n <S.neume n 丨 T.neume n> * $ := same n
      have absorb : CongruentAbsorb n (S.neume n) $ := Congruent.terminal n (S.neume n) (T.neume n) same_n
      have terminal : CongruentTerminal n (S.neume n) := (terminal_congruence_first_criterion n (S.neume n)).mpr absorb
      terminal (U.neume n)
    )
    Quotient.sound mod
  )))

/-- 息谱分配率 -/
theorem still_neume_distributivity (X Y Z: StillNeume Neume) : ¬ CatchAll X -> <X 丨 Y> * Z =   X * Z 丨 Y * Z :=
  Quotient.inductionOn₃ X Y Z (fun S T U no_catch_all =>(
    have mod : <S 丨 T> * U ≡ S * U 丨 T * U := fun n : Nat => match n with
      |0 => Congruent.zero (<S.neume 0 丨 T.neume 0> * U.neume 0) (S.neume 0 * U.neume 0 丨 T.neume 0 * U.neume 0)
      |k + 1 => (by
        have no_catch_all_k : ¬ CatchAll (S.neume (k + 1)) := fun if_catch_all =>(
          have catch_all_1 : CatchAll (S.neume 1) := (steady_catch_all S k).mpr if_catch_all
          no_catch_all ((still_catch_all_criterion S).mpr catch_all_1)
        )
        show <S.neume (k + 1) 丨 T.neume (k + 1)> * U.neume (k + 1) ≡_(k + 1) S.neume (k + 1) * U.neume (k + 1) 丨 T.neume (k + 1) * U.neume (k + 1)
        rw [neume_distributivity (S.neume (k + 1)) (T.neume (k + 1)) (U.neume (k + 1)) no_catch_all_k]
        exact Congruent.reflexivity (k + 1) (S.neume (k + 1) * U.neume (k + 1) 丨 T.neume (k + 1) * U.neume (k + 1))
      )
    Quotient.sound mod
  ))

/-- 息谱跳过律 -/
theorem still_skippable_law (X Y : StillNeume Neume) :
X * (ConstantStill (# : Neume)) 丨 <X 丨 (ConstantStill <>)> * Y = X * (ConstantStill (#)) 丨 Y :=
  Quotient.inductionOn₂ X Y (fun S T => (
    have eq : S * (ConstantSequence (#)) 丨 <S 丨 (ConstantSequence <>)> * T ≡ S * (ConstantSequence (#)) 丨 T := fun n : Nat => (by
      show S.neume n * # 丨 <S.neume n 丨 <>> * T.neume n ≡_n S.neume n * # 丨 T.neume n
      rw [skippable_law]
      exact Congruent.reflexivity n (S.neume n * # 丨 T.neume n)
    )
  Quotient.sound eq
  ))

/-- 息谱遮蔽律 -/
theorem still_shadowing (X Y Z : StillNeume Neume) : Shadow Y Z -> Shadow (X * Y) (X * Z) :=
  Quotient.inductionOn₃ X Y Z (fun S T U shadowYZ A=> Quotient.inductionOn A (fun W =>(
    have mod : S * T 丨 W 丨 S * U ≡ S * T 丨 W := fun n : Nat =>(by
      let s := S.neume n
      let t := T.neume n
      let u := U.neume n
      let w := W.neume n
      have known : t 丨 u ≡_n t := (by
        have eq : T 丨 ConstantSequence (#) 丨 U ≡ T 丨 ConstantSequence (#) := Quotient.exact (shadowYZ (ConstantStill (#)))
        have mod_n : t 丨 # 丨 u ≡_n t 丨 # := eq n
        rw [bypass_law, or_mask] at mod_n
        exact mod_n
      )
      show s * t 丨 w  丨 s * u ≡_n s * t 丨 w
      have magic (r : Neume) : s * t 丨 r ≡_n s * <t 丨 u> 丨 r :=(
        have eq : s * <t 丨 u> ≡_n s * t := Congruent.concatenation n s s (t 丨 u) t (Congruent.reflexivity n s) known
        have eq2 : s * <t 丨 u> 丨 r ≡_n s * t 丨 r := Congruent.or n (s * <t 丨 u>) (s * t) r r eq (Congruent.reflexivity n r)
        Congruent.symmetry n (s * <t 丨 u> 丨 r) (s * t 丨 r) eq2
      )
      have middle: s * <t 丨 u> 丨 w 丨 s * u = s * <t 丨 u> 丨 w := (
        have cover : Shadow (t 丨 u) u := (by
          rw [shadow_equivalence]
          unfold AdjacentShadow
          rw [or_associativity, or_idempotence]
        )
        shadowing s <t 丨 u> u cover w
      )
      have front : s * t 丨 w 丨 s * u ≡_n s * <t 丨 u> 丨 w 丨 s * u := magic (w 丨 s * u)
      rw [middle] at front
      have final : s * <t 丨 u> 丨 w ≡_n s * t 丨 w := Congruent.symmetry n (s * t 丨 w) (s * <t 丨 u> 丨 w) (magic w)
      exact Congruent.transitivity n (s * t 丨 w 丨 s * u) (s * <t 丨 u> 丨 w) (s * t 丨 w) front final
    )
    Quotient.sound mod
  )))

-- 息谱是令谱

instance : Neumatic (StillNeume Neume) := {
  skip := ConstantStill <>
  mask := ConstantStill #
  closing := ConstantStill ($)
  cutoff := ConstantStill (!)
  operator_distinctness := still_operator_distinctness
  concatenation_associativity := still_concatenation_associativity
  skip_law := still_skip_law
  closing_law := still_closing_law
  cutoff_law := still_cutoff_law
  or_associativity := still_or_associativity
  bypass_law := still_bypass_law
  terminal_law := still_terminal_law
  neume_distributivity := still_neume_distributivity
  skippable_law := still_skippable_law
  shadowing := still_shadowing
}

/-- 息谱不可跳过判定律 -/
theorem still_unskippable_criterion (S : SteadySequence Neume) :
Unskippable (Neume := StillNeume Neume) (Quotient.mk' S) ↔ Unskippable (S.neume 1) := (by
  let A : StillNeume Neume := Quotient.mk' S
  show Shadow (A#) A ↔ Unskippable (S.neume 1)
  rw [shadow_equivalence (A#) A]
  have can_to : AdjacentShadow (A#) A -> Unskippable (S.neume 1) := fun shadowA => (
    have mod : S * ConstantSequence (#) 丨 S ≡ S * ConstantSequence (#) := Quotient.exact shadowA
    let s := S.neume 1
    have mod1 : s# 丨 s ≡_1 s# := mod 1
    have shadow : Shadow (s#) (s# 丨 s) := (congruence_shadow 1 (s# 丨 s) (s#) Nat.one_pos mod1).left.right
    have shadowSelf : Shadow (s# 丨 s) s := (by
      rw [shadow_equivalence]
      unfold AdjacentShadow
      rw [or_associativity, or_idempotence]
    )
    shadow_transitivity (s#) (s# 丨 s) s shadow shadowSelf
  )
  have can_back : Unskippable (S.neume 1) -> AdjacentShadow (A#) A := fun unskip_1 => (
    have eq : S * (ConstantSequence (#)) 丨 S ≡ S * (ConstantSequence (#)) := fun n : Nat => match n with
      |0=> Congruent.zero (S.neume 0 * # 丨 S.neume 0) (S.neume 0 * #)
      |k + 1=>(by
        let Sn := S.neume (k + 1)
        have unskip_k : Unskippable Sn := (steady_unskippable S k).mp unskip_1
        show Sn# 丨 Sn ≡_(k + 1) Sn#
        unfold Unskippable at unskip_k
        rw [shadow_equivalence] at unskip_k
        rw [unskip_k]
        exact Congruent.reflexivity (k + 1) (Sn#)
      )
    Quotient.sound eq
  )
  exact Iff.intro can_to can_back
)

/-- 常息谱不可跳过判定律 -/
theorem constant_still_unskippable_criterion (X : Neume) : Unskippable (ConstantStill X) ↔ Unskippable X :=
  still_unskippable_criterion (ConstantSequence X)

/-- 息谱同余律 -/
theorem still_congruence (n : Nat) (A B : StillNeume Neume) (mod : A ≡_n B) (S T : SteadySequence Neume)
(eqS : A = Quotient.mk' S) (eqT : B = Quotient.mk' T) : S.neume n ≡_n T.neume n :=
  match mod with
  |Congruent.zero A B => Congruent.zero (S.neume 0) (T.neume 0)
  |Congruent.reflexivity n A => (
    have eq : Quotient.mk' S = Quotient.mk' T := (by
      rw [eqS] at eqT
      exact eqT
    )
    have same : S ≡ T := Quotient.exact eq
    same n
  )
  |Congruent.symmetry n B A modBA => Congruent.symmetry n (T.neume n) (S.neume n) (still_congruence n B A modBA T S eqT eqS)
  |Congruent.transitivity n A M B knownAM knownMB =>(
    have exist : ∃ U : SteadySequence Neume, Quotient.mk' U = M := Quotient.exists_rep M
    match exist with
    |Exists.intro U eqU => (
      have mod1 : S.neume n ≡_n U.neume n := still_congruence n A M knownAM S U eqS eqU.symm
      have mod2 : U.neume n ≡_n T.neume n := still_congruence n M B knownMB U T eqU.symm eqT
      Congruent.transitivity n (S.neume n) (U.neume n) (T.neume n) mod1 mod2
    )
  )
  |Congruent.or n A1 B1 A2 B2 known1 known2 =>(
    have ⟨S1, eqS1⟩ := Quotient.exists_rep A1
    have ⟨T1, eqT1⟩ := Quotient.exists_rep B1
    have ⟨S2, eqS2⟩ := Quotient.exists_rep A2
    have ⟨T2, eqT2⟩ := Quotient.exists_rep B2
    have left : S1 丨 S2 ≡ S:= (by
      rw [eqS1.symm, eqS2.symm] at eqS
      exact Quotient.exact eqS
    )
    have right : T1 丨 T2 ≡ T := (by
      rw [eqT1.symm, eqT2.symm] at eqT
      exact Quotient.exact eqT
    )
    have modS : S1.neume n 丨 S2.neume n ≡_n S.neume n := left n
    have modT : T1.neume n 丨 T2.neume n ≡_n T.neume n := right n
    have middle : S1.neume n 丨 S2.neume n ≡_n T1.neume n 丨 T2.neume n :=
      Congruent.or n (S1.neume n) (T1.neume n) (S2.neume n) (T2.neume n)
      (still_congruence n A1 B1 known1 S1 T1 eqS1.symm eqT1.symm) (still_congruence n A2 B2 known2 S2 T2 eqS2.symm eqT2.symm)
    have trans : S.neume n ≡_n T1.neume n 丨 T2.neume n :=
      Congruent.transitivity n (S.neume n) (S1.neume n 丨 S2.neume n) (T1.neume n 丨 T2.neume n)
      (Congruent.symmetry n (S1.neume n 丨 S2.neume n) (S.neume n) modS) middle
    Congruent.transitivity n (S.neume n) (T1.neume n 丨 T2.neume n) (T.neume n) trans modT
  )
  |Congruent.concatenation n A1 B1 A2 B2 known1 known2 =>(
    have ⟨S1, eqS1⟩ := Quotient.exists_rep A1
    have ⟨T1, eqT1⟩ := Quotient.exists_rep B1
    have ⟨S2, eqS2⟩ := Quotient.exists_rep A2
    have ⟨T2, eqT2⟩ := Quotient.exists_rep B2
    have left : S1 * S2 ≡ S:= (by
      rw [eqS1.symm, eqS2.symm] at eqS
      exact Quotient.exact eqS
    )
    have right : T1 * T2 ≡ T := (by
      rw [eqT1.symm, eqT2.symm] at eqT
      exact Quotient.exact eqT
    )
    have modS : S1.neume n * S2.neume n ≡_n S.neume n := left n
    have modT : T1.neume n * T2.neume n ≡_n T.neume n := right n
    have middle : S1.neume n * S2.neume n ≡_n T1.neume n * T2.neume n :=
      Congruent.concatenation n (S1.neume n) (T1.neume n) (S2.neume n) (T2.neume n)
      (still_congruence n A1 B1 known1 S1 T1 eqS1.symm eqT1.symm) (still_congruence n A2 B2 known2 S2 T2 eqS2.symm eqT2.symm)
    have trans : S.neume n ≡_n T1.neume n * T2.neume n :=
      Congruent.transitivity n (S.neume n) (S1.neume n * S2.neume n) (T1.neume n * T2.neume n)
      (Congruent.symmetry n (S1.neume n * S2.neume n) (S.neume n) modS) middle
    Congruent.transitivity n (S.neume n) (T1.neume n * T2.neume n) (T.neume n) trans modT
  )
  |Congruent.deeper k X Ar Br unskipX knownABr =>(by
    have ⟨Sr, eqSr⟩ := Quotient.exists_rep Ar
    have ⟨Tr, eqTr⟩ := Quotient.exists_rep Br
    have ⟨U, eqU⟩ := Quotient.exists_rep X
    have known : Sr.neume k ≡_k Tr.neume k := still_congruence k Ar Br knownABr Sr Tr eqSr.symm eqTr.symm
    have left : U * Sr ≡ S := (by
      rw [eqSr.symm, eqU.symm] at eqS
      exact Quotient.exact eqS
    )
    have right : U * Tr ≡ T := (by
      rw [eqTr.symm ,eqU.symm] at eqT
      exact Quotient.exact eqT
    )
    have step : Sr.neume (k + 1) ≡_k Tr.neume (k + 1) := (
      have l : Sr.neume (k + 1) ≡_k Tr.neume k := Congruent.transitivity k (Sr.neume (k + 1)) (Sr.neume k) (Tr.neume k)
        (Congruent.symmetry k (Sr.neume k) (Sr.neume (k + 1)) (Sr.steady k)) known
      Congruent.transitivity k (Sr.neume (k + 1)) (Tr.neume k) (Tr.neume (k + 1)) l (Tr.steady k)
    )
    have modS : U.neume (k + 1) * Sr.neume (k + 1) ≡_(k + 1) S.neume (k + 1) := left (k + 1)
    have modT : U.neume (k + 1) * Tr.neume (k + 1) ≡_(k + 1) T.neume (k + 1) := right (k + 1)
    rw [eqU.symm] at unskipX
    have unskip : Unskippable (U.neume (k + 1)) := (steady_unskippable U k).mp ((still_unskippable_criterion U).mp unskipX)
    have deeper : U.neume (k + 1) * Sr.neume (k + 1) ≡_(k + 1) U.neume (k + 1) * Tr.neume (k + 1) :=
      Congruent.deeper k (U.neume (k + 1)) (Sr.neume (k + 1)) (Tr.neume (k + 1)) unskip step
    have trans : S.neume (k + 1) ≡_(k + 1) U.neume (k + 1) * Tr.neume (k + 1) :=
      Congruent.transitivity (k + 1) (S.neume (k + 1)) (U.neume (k + 1) * Sr.neume (k + 1)) (U.neume (k + 1) * Tr.neume (k + 1))
      (Congruent.symmetry (k + 1) (U.neume (k + 1) * Sr.neume (k + 1)) (S.neume (k + 1)) modS) deeper
    exact Congruent.transitivity (k + 1) (S.neume (k + 1)) (U.neume (k + 1) * Tr.neume (k + 1)) (T.neume (k + 1)) trans modT
  )
  |Congruent.terminal n Ar X knownAX => (
    have ⟨Sr, eqSr⟩ := Quotient.exists_rep Ar
    have ⟨U, eqU⟩ := Quotient.exists_rep X
    have left : Sr * ConstantSequence ($) ≡ S := (by
      rw [eqSr.symm] at eqS
      exact Quotient.exact eqS
    )
    have rignt : Sr ≡ T := (by
      rw [eqSr.symm] at eqT
      exact Quotient.exact eqT
    )
    have modS : Sr.neume n * $ ≡_n S.neume n := left n
    have modT : Sr.neume n ≡_n T.neume n := rignt n

    let L : SteadySequence Neume := (<Sr 丨 U> * ConstantSequence (#))
    have eqL : <Ar 丨 X># = Quotient.mk' L := (by
      rw [eqSr.symm, eqU.symm]
      exact rfl
    )
    let R : SteadySequence Neume := (<Sr 丨 U> * ConstantSequence $)
    have eqR : <Ar 丨 X> * $ = Quotient.mk' R := (by
      rw [eqSr.symm, eqU.symm]
      exact rfl
    )
    have known : <Sr.neume n 丨 U.neume n ># ≡_n <Sr.neume n 丨 U.neume n> * $ :=
      still_congruence n (<Ar 丨 X>#) (<Ar 丨 X> * $) knownAX L R eqL eqR
    have got : Sr.neume n * $ ≡_n Sr.neume n := Congruent.terminal n (Sr.neume n) (U.neume n) known
    have trans : S.neume n ≡_n Sr.neume n := Congruent.transitivity n (S.neume n) (Sr.neume n * $) (Sr.neume n)
      (Congruent.symmetry n (Sr.neume n * $) (S.neume n) modS) got
    Congruent.transitivity n (S.neume n) (Sr.neume n) (T.neume n) trans modT
  )
