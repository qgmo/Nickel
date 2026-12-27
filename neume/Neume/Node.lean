import Neume.Skippable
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

-- 截止节点

/-- 截止节点分配律 -/
theorem cutoff_distributivity (Y Z: Neume) : <! 丨 Y> * Z = ! 丨 Y * Z := by
  match Classical.em (CatchAll (! : Neume)) with
  | Or.inl catch_all => rw[catch_all Y, catch_all (Y*Z), cutoff_law]
  | Or.inr no_catch_all => rw[neume_distributivity (!) Y Z no_catch_all, cutoff_law]