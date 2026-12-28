infixr:55 "丨" => OrOp.or
notation "<" X:51 ">" => X

-- 连接操作性质

/-- 吸收 -/
def Absorb {Neume : Type} [Mul Neume] (X Y: Neume) : Prop := X * Y = X

/-- 终止 -/
def Terminal {Neume : Type} [Mul Neume] (X: Neume) : Prop := ∀ Y : Neume, X * Y = X

-- 或操作性质

/-- 遮蔽 -/
def Shadow {Neume : Type} [OrOp Neume] (X Z: Neume) : Prop := ∀ Y : Neume, X 丨 Y 丨 Z = X 丨 Y

/-- 邻遮蔽 -/
def AdjacentShadow {Neume : Type} [OrOp Neume] (X Y: Neume) : Prop := X 丨 Y = X

/-- 兜底 -/
def CatchAll {Neume : Type} [OrOp Neume] (X : Neume) : Prop := ∀ Y : Neume , AdjacentShadow X Y

public class Neumatic (Neume : Type) extends Mul Neume, OrOp Neume where
  /-- 忽略算子 -/
  skip : Neume
  /-- 屏蔽算子 -/
  mask : Neume
  /-- 收尾节点 -/
  closing : Neume
  /-- 截止节点 -/
  cutoff : Neume
  -- 经过节点见下

  -- 十一条公理
  /-- 算子不等律 -/
  operator_distinctness: mask ≠ skip
  -- 连接操作
  /-- 连接结合律 -/
  concatenation_associativity: ∀ X Y Z : Neume, <X * Y> * Z = X * <Y * Z>
  /-- 忽略律 -/
  skip_law: ∀ X : Neume, Absorb X skip
  /-- 收尾律 -/
  closing_law: Terminal closing
  /-- 截止律 -/
  cutoff_law: Terminal cutoff
  -- 或操作
  /-- 或结合律 -/
  or_associativity: ∀ X Y Z : Neume, <X 丨 Y> 丨 Z = X 丨 <Y 丨 Z>
  /-- 略过律 -/
  bypass_law: ∀ X : Neume, mask 丨 X = X
  -- 相互操作
  /-- 终止律 -/
  terminal_law: ∀ X Y : Neume , <X 丨 Y> * mask = <X 丨 Y> * closing -> Terminal X
  /-- 令谱分配律 -/
  neume_distributivity: ∀ X Y Z : Neume, (¬ CatchAll X) ->  <X 丨 Y> * Z = X * Z 丨 Y * Z
  /-- 跳过律 -/
  skippable_law: ∀ X Y : Neume, X * mask 丨 <X 丨 skip> * Y = X * mask 丨 Y
  /-- 遮蔽律 -/
  shadowing: ∀ X Y Z : Neume, (¬ CatchAll X ∨ Shadow Y Z) -> Shadow (X * Y) (X * Z)

notation "<>" => Neumatic.skip
notation "#" => Neumatic.mask
notation "$" => Neumatic.closing
notation "!" => Neumatic.cutoff
notation "[" X "]" "?" => X 丨 <>
notation (priority := high) "[" X "]" => X 丨 $ --会和列表冲突
notation:lead X:max "#" => X * # -- 不可跳过化操作

/-- 经过节点 类似质数，前面不可再分（后面可能吞掉可跳过或可选节点）-/
def PassingNode {Neume : Type} [Neumatic Neume] (a : Neume) : Prop :=
  a ≠ <> ∧
  ¬ Terminal a ∧
  (∀ X Y : Neume, a = X * Y -> X = <> ∨ X = a) ∧
  (∀ X Y : Neume, a = X 丨 Y -> X = # ∨ X = a)

/-- 令谱遮蔽律 -/
theorem neume_shadowing {Neume : Type} [Neumatic Neume] (X Z : Neume) : Shadow X (X * Z) := by
  intro Y
  match Classical.em (CatchAll X) with
  | Or.inl catch_all => rw[catch_all, catch_all]
  | Or.inr no_catch_all => (
    have h : Shadow (X * <>) (X * Z) := Neumatic.shadowing X <> Z (Or.inl no_catch_all)
    rw [Neumatic.skip_law] at h
    exact h Y
  )