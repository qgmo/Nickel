import Neume.Node
open Neumatic
variable {Neume : Type} [Neumatic Neume]

-- 可选规则

--- 可选与或

/-- 可选兜底律 -/
theorem optional_catch_all (X : Neume) : CatchAll [X] := by
  intro Y
  unfold AdjacentShadow
  rw [or_associativity, catch_all_law]

/-- 可选或律 -/
theorem optional_or (X Y: Neume): X 丨 [Y] = [X 丨 Y] := by rw[or_associativity X Y $]

--- 可选与连接

/-- 可选连接律 -/
theorem optional_concatenation (X Y: Neume) (h : ¬ CatchAll X) : [X * Y] = [X] * Y := by
  rw [neume_distributivity X $ Y h, closing_law]

/-- 可选展平律 -/
theorem optional_flattening (X Y: Neume): [X * [Y]] = [X] * [Y] := by
  rw [catch_all_distributivity X $ [Y] (optional_catch_all Y), closing_law]

-- 嵌套定律

theorem optional_in_optional (X : Neume) : [[X]] = [X] := optional_catch_all X $

theorem optional_in_skippable (X : Neume) : [[X]]? = [X] := optional_catch_all X <>

theorem skippable_in_optional (X : Neume) : [[X]?] = [X]? := skippable_catch_all X $

theorem skippable_in_skippable (X : Neume) : [[X]?]? = [X]? := skippable_catch_all X <>

/-- 收尾等价律 -/
theorem closing_equivalence (X : Neume) : [X]? * $ = [X] * $ := by
  rw [catch_all_distributivity X <> $ catch_all_law, catch_all_distributivity X $ $ catch_all_law, skip_concatenation, closing_law]