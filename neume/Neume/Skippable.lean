import Neume.shadowing.Shadowing
open Neumatic
variable {Neume : Type} [Neumatic Neume]

-- 可跳过规则

--- 可跳过与或

/-- 可跳过兜底律 -/
theorem skippable_catch_all (X : Neume) : CatchAll [X]? := by
  intro Y
  unfold AdjacentShadow
  rw [or_associativity, skip_catch_all]

/-- 可跳过或律 -/
theorem skippable_or (X Y: Neume): X 丨 [Y]? = [X 丨 Y]? := by rw[or_associativity X Y <>]

--- 可跳过与连接

/-- 可跳过连接律 -/
theorem skippable_concatenation (X Y: Neume) : [X]? * Y = X * Y 丨 Y :=
  match Classical.em (CatchAll X) with
  | Or.inr no_catch_all => by rw [neume_distributivity X <> Y no_catch_all, skip_concatenation]
  | Or.inl catch_all => (by
    rw [catch_all]
    have yShadow : Shadow Y # := (by
      rw [shadow_equivalence]
      exact or_mask Y
    )
    have xyShadow : X * Y 丨 # 丨 X * # = X * Y 丨 # := shadowing X Y # yShadow #
    rw [bypass_law, or_mask] at xyShadow
    have xShadow : X * # 丨 <X 丨 <>> * Y = X * # 丨 Y := skippable_law X Y
    rw [catch_all] at xShadow
    have finalShadow : X * Y 丨 X * # 丨 X * Y = X * Y 丨 X * # 丨 Y := by rw [xShadow]
    rw [(or_associativity (X * Y) (X * #) (X * Y)).symm, xyShadow] at finalShadow
    rw [(or_associativity (X * Y) (X * #) Y).symm, xyShadow] at finalShadow
    rw [or_idempotence] at finalShadow
    exact finalShadow
  )

/-- 可跳过失效判定律 -/
theorem skippable_failure_criterion (X Y: Neume) : [X]? * Y = X * Y ↔ Shadow X Y := (by
  have can_noskip : [X]? * Y = X * Y -> Shadow X Y := fun eq =>(by
    rw[shadow_equivalence]
    unfold AdjacentShadow
    rw[skippable_concatenation] at eq
    have eq2 : X 丨 X * Y = X := adjacent_shadow X Y
    rw [eq2.symm, or_associativity, eq]
  )
  have can_eq : Shadow X Y -> [X]? * Y = X * Y := fun shadow => match Classical.em (CatchAll X) with
  |Or.inl catch_all => by rw[catch_all]
  |Or.inr no_catch_all => (by
    have shadowX : Shadow (X * Y) (X * <>) := no_catch_all_shadowing X Y <> no_catch_all
    rw [skip_law] at shadowX
    have shadowY : Shadow (X * Y) Y := shadow_transitivity (X * Y) X Y shadowX shadow
    rw [shadow_equivalence] at shadowY
    rw [skippable_concatenation, shadowY]
  )
  exact Iff.intro can_noskip can_eq
)

/-- 屏蔽等价律 -/
theorem mask_equivalence (X : Neume) : [X]?# = X# := by rw[skippable_concatenation, or_mask]