import Neume.Skippable
import Neume.CatchAll
open Neumatic
variable {Neume : Type} [Neumatic Neume]

/-- 兜底分配率 -/
theorem catch_all_distributivity (X Y Z : Neume) (z_catch_all : CatchAll Z) : <X 丨 Y> * Z = X * Z 丨 Y * Z :=
  match Classical.em (CatchAll X) with
  | Or.inr no_catch_all => neume_distributivity X Y Z no_catch_all
  | Or.inl catch_all =>(by
    rw [catch_all]
    have eq : X * Z = X * Z 丨 Z := (by
      have known : [X]? * Z = X * Z 丨 Z := skippable_concatenation X Z
      rw [catch_all] at known
      exact known
    )
    rw [eq, or_associativity, z_catch_all]
  )

/-- 分配判定律 -/
theorem distributivity_criterion (X: Neume): (∀ Y Z : Neume, <X 丨 Y> * Z = X * Z 丨 Y * Z) ↔ Shadow (X#) X := by
  match Classical.em (CatchAll X) with
  |Or.inl catch_all =>
    have can_shadow : (∀ Y Z : Neume, <X 丨 Y> * Z = X * Z 丨 Y * Z) -> Shadow (X#) X := fun known => (by
      rw [shadow_equivalence]
      unfold AdjacentShadow
      have eq1 : <X 丨 $> * # = X * # 丨 $ # := known $ #
      rw [closing_law, catch_all] at eq1
      rw [eq1, or_associativity, closing_catch_all]
    )
    have can_eq : Shadow (X#) X -> (∀ Y Z : Neume, <X 丨 Y> * Z = X * Z 丨 Y * Z) := fun shadowX =>(by
      intro Y Z
      have catch_all_x : CatchAll (X#) := (by
        rw [catch_all_third_criterion (X#) (X) catch_all, (shadow_equivalence (X#) X).symm]
        exact shadowX
      )
      have catch_all_xz : CatchAll (X * Z) := (by
        rw [catch_all_third_criterion (X*Z) (X#) catch_all_x, (shadow_equivalence (X*Z) (X#)).symm]
        have s : AdjacentShadow Z # := or_mask Z
        rw [(shadow_equivalence Z #).symm] at s
        exact shadowing X Z # (Or.inr s)
      )
      rw [catch_all_xz, catch_all]
    )
    exact Iff.intro can_shadow can_eq
  |Or.inr no_catch_all =>
    have can_shadow : (∀ Y Z : Neume, <X 丨 Y> * Z = X * Z 丨 Y * Z) -> Shadow (X#) X := fun _ => (by
      have s : Shadow (X#) (X * <>) := shadowing X # <> (Or.inl no_catch_all)
      rw [skip_law] at s
      exact s
    )
    have can_eq : Shadow (X#) X -> (∀ Y Z : Neume, <X 丨 Y> * Z = X * Z 丨 Y * Z) := fun _ => fun Y Z => neume_distributivity X Y Z no_catch_all
    exact Iff.intro can_shadow can_eq

-- 截止节点

/-- 截止节点分配律 -/
theorem cutoff_distributivity (Y Z: Neume) : <! 丨 Y> * Z = ! 丨 Y * Z := by
  match Classical.em (CatchAll (! : Neume)) with
  | Or.inl catch_all => rw[catch_all Y, catch_all (Y*Z), cutoff_law]
  | Or.inr no_catch_all => rw[neume_distributivity (!) Y Z no_catch_all, cutoff_law]