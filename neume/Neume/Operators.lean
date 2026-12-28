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

/-- 忽略兜底律　-/
theorem skip_catch_all : CatchAll (<> : Neume) := by
  intro X
  have h : <> 丨 # 丨 <> * X = <> 丨 # := neume_shadowing <> X #
  rw [bypass_law, skip_concatenation, or_mask] at h
  exact h

/-- 收尾兜底律 -/
theorem closing_catch_all : CatchAll ($ : Neume) := (
  match Classical.em (CatchAll ($ : Neume)) with
  |Or.inl catch_all => catch_all
  |Or.inr no_catch_all =>(by --类似反证法
    intro X
    unfold AdjacentShadow
    have same : $ 丨 $ = ($ : Neume) :=(by --需要幂等律，这里证一下，不然在 Shadowing 里
      have h : $ 丨 # 丨 $ * <> = $ 丨 # := neume_shadowing ($ : Neume) <> #
      rw [bypass_law, skip_law, or_mask] at h
      exact h
    )
    have eq1 : [$]?# = ($ : Neume) := by rw [neume_distributivity ($) <> # no_catch_all, skip_concatenation, or_mask, closing_law]
    have eq2 : [$]? * $ = ($ : Neume) := by rw [neume_distributivity ($) <> ($) no_catch_all, skip_concatenation, closing_law, same]
    have eq3 : <[$]? 丨 #># = <[$]? 丨 #> * ($ : Neume) := by rw[or_mask, eq1, eq2]
    have terminal : Terminal [($ : Neume)]? := terminal_law ([$]?) # eq3
    have eq4 : [($ : Neume)]? = $ := by rw [ (terminal #).symm , eq1 ]
    rw [eq4.symm, or_associativity, skip_catch_all] -- [$]? = $ 表示 $ 兜底
  )
)

-- 不等性

/-- 收尾节点不等于忽略算子 -/
theorem closing_not_skip : ($ : Neume) ≠ <> := fun ifeq : $ = <> => by
  have eq : ($ : Neume) * # = $ := by rw [closing_law]
  rw [ifeq, skip_concatenation] at eq
  exact operator_distinctness eq

/-- 收尾节点不等于屏蔽算子 -/
theorem closing_not_mask : ($ : Neume) ≠ # := fun ifeq : $ = # => by
  have eq : ($ : Neume) 丨 <> = $ := by rw [closing_catch_all]
  rw [ifeq, bypass_law] at eq
  exact operator_distinctness eq.symm

/-- 屏蔽节点不等于忽略算子 -/
theorem cutoff_not_skip : (! : Neume) ≠ <> := fun ifeq : ! = <> => by
  have eq : (! : Neume) * # = ! := by rw [cutoff_law]
  rw [ifeq, skip_concatenation] at eq
  exact operator_distinctness eq