import Neume.Operators
open Neumatic
variable {Neume : Type} [Neumatic Neume]

/-- 重复遮蔽律 -/
theorem duplicate_shadowing (X Y: Neume) : X 丨 Y 丨 X = X 丨 Y := by
  have h : X 丨 Y 丨 X * <> = X 丨 Y := neume_shadowing X <> Y
  rw [skip_law] at h
  exact h

/-- 幂等律 -/
theorem or_idempotence (X :Neume) : AdjacentShadow X X := by
  have h : X 丨 # 丨 X * <> = X 丨 # := neume_shadowing X <> #
  rw [bypass_law, skip_law, or_mask] at h
  exact h

/-- 遮蔽等价律 -/
theorem shadow_equivalence (X Z : Neume) : Shadow X Z ↔ AdjacentShadow X Z := by
  -- 先证明充分方向
  have can_be_adjacent : Shadow X Z -> AdjacentShadow X Z := fun (shadow : Shadow X Z) => (by
    have h : X 丨 # 丨 Z = X 丨 # := shadow #
    rw [bypass_law, or_mask] at h
    exact h
  )
  -- 再证明必要方向
  have can_be_shadow : AdjacentShadow X Z -> Shadow X Z := fun (adjacent : AdjacentShadow X Z) => (by
    intro Y
    have eq1 : X 丨 Y 丨 Z = <X 丨 Z> 丨 Y 丨 Z := by rw [adjacent]
    have eq2 : <X 丨 Z> 丨 Y 丨 Z = X 丨 Z 丨 Y := by rw [or_associativity, duplicate_shadowing]
    have eq3 : X 丨 Z 丨 Y = X 丨 Y := by rw [(or_associativity X Z Y).symm, adjacent]
    rw [eq1, eq2, eq3]
  )
  exact Iff.intro can_be_adjacent can_be_shadow

/-- 遮蔽传递律 -/
theorem shadow_transitivity (X Y Z: Neume) (shadowY : Shadow X Y) (shadowZ : Shadow Y Z) : Shadow X Z := by
   rw [shadow_equivalence]
   unfold AdjacentShadow
   rw [shadow_equivalence] at shadowY
   have eq : X 丨 Y 丨 Z = X 丨 Z := by rw [(or_associativity X Y Z).symm,shadowY]
   rw [shadow_equivalence] at shadowZ
   rw [eq.symm, shadowZ, shadowY]

/-- 邻遮蔽律 -/
theorem adjacent_shadow (X Z : Neume) : AdjacentShadow X (X * Z) := by
  have h : X 丨 # 丨 X * Z = X 丨 # := neume_shadowing X Z #
  rw [bypass_law, or_mask] at h
  exact h