import Neume.Core
open Neumatic
variable {Neume : Type} [Neumatic Neume]

-- 连接操作基本算子性质证明

/-- 屏蔽算子后面部分不可达 -/
theorem mask_concatenation : Terminal (# : Neume) := by
  intro X
  have shadowX : # 丨 # 丨 # * X = # 丨 # := neume_shadowing # X #
  rw [bypass_law, bypass_law, bypass_law] at shadowX
  exact shadowX

/-- 忽略算子在前面也被忽略 -/
theorem skip_concatenation (X :Neume) : <> * X = X := by
  have skippable : # * # 丨 [#]? * X = # * # 丨 X := skippable_law # X
  rw [bypass_law, mask_concatenation, bypass_law, bypass_law] at skippable
  exact skippable

-- 或操作基本算子性质证明

/-- 屏蔽算子在后面也被忽略　-/

theorem or_mask (X :Neume) : AdjacentShadow X # := by
  have ignored : # 丨 X 丨 # * <> = # 丨 X := neume_shadowing # <> X-- 这里　<> 是随便选的
  rw [bypass_law, mask_concatenation, bypass_law] at ignored
  exact ignored

/-- 忽略算子能起到兜底作用　-/

theorem skip_catch_all : CatchAll (<> : Neume) := by
  intro X
  have h : <> 丨 # 丨 <> * X = <> 丨 # := neume_shadowing <> X #
  rw [bypass_law, skip_concatenation, or_mask] at h
  exact h
