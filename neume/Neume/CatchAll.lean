import Neume.Skippable
open Neumatic
variable {Neume : Type} [Neumatic Neume]

/-- 兜底第一判定律 -/
theorem catch_all_first_criterion (X : Neume) : CatchAll X ↔ [X] = X := by
  -- 正推
  have can_be_optional: CatchAll X -> [X] = X := fun (catch_all : CatchAll X) => by rw [catch_all]
  -- 反推
  have can_catch_all: [X] = X -> CatchAll X := fun (eq : [X] = X) => (by
    intro Y
    unfold AdjacentShadow
    rw [eq.symm, or_associativity, catch_all_law]
  )
  exact Iff.intro can_be_optional can_catch_all

/-- 兜底第三判定律 -/
theorem catch_all_third_criterion (X Y: Neume) (y_catch_all : CatchAll Y) : CatchAll X ↔ AdjacentShadow X Y := by
  -- 证推
  have can_override_y : CatchAll X -> AdjacentShadow X Y := fun x_catch_all : CatchAll X =>(by
    unfold AdjacentShadow
    rw [x_catch_all]
  )
  -- 反推
  have can_be_catch_app : AdjacentShadow X Y -> CatchAll X := fun shadow : AdjacentShadow X Y =>(by
    intro Z
    unfold AdjacentShadow
    rw [shadow.symm, or_associativity, y_catch_all]
  )
  exact Iff.intro can_override_y can_be_catch_app

/-- 兜底第二判定律 -/
theorem catch_all_second_criterion (X: Neume) : CatchAll X ↔ [X]? = X := catch_all_third_criterion X <> skip_catch_all

/-- 前缀兜底律 -/
theorem prefix_catch_all (X Y: Neume) (catch_all : CatchAll (X * Y)): CatchAll X := by
  intro Z
  unfold AdjacentShadow
  have eq : X = X 丨 X * Y := (adjacent_absorption X Y).symm
  rw [eq, or_associativity, catch_all]

/-- 兜底连接律 -/
theorem catch_all_concatenation (X Y: Neume) (x_catch_all : CatchAll X) (y_catch_all : CatchAll Y): CatchAll (X * Y) := by
  intro Z
  unfold AdjacentShadow
  have eq : X * Y = X * Y 丨 Y := (by
    have known : [X]? * Y = X * Y 丨 Y := skippable_concatenation X Y
    rw [x_catch_all] at known
    exact known
  )
  rw [eq, or_associativity, y_catch_all]