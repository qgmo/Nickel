import Neume.repeat.SteadySequence
import Neume.congruent.Power
import Neume.repeat.StillNeume
import Neume.Terminal
open Neumatic
variable {Neume : Type} [Neumatic Neume]

/-- 反复谱列 -/
def RepeatSequence (X : Neume) (unskippable : Unskippable X) : SteadySequence Neume := {
  neume := fun n : Nat => match n with
    |0 => #
    |k + 1 => X * [X]? ^ k
  steady := fun n : Nat => match n with
    |0 => Congruent.zero # (X * [X]? ^ 0)
    |k + 1 => Congruent.deeper k X ([X]? ^ k) ([X]? ^ (k + 1)) unskippable (power_steady X k unskippable)
}

/-- 反复方程 -/
theorem repeat_equation (X : Neume) (unskippable : Unskippable X) :
RepeatSequence X unskippable ≡ ConstantSequence X * <RepeatSequence X unskippable 丨 ConstantSequence <>> := fun n : Nat =>(by
  let R := RepeatSequence X unskippable
  have next : X * [R.neume n]? = R.neume (n + 1) := match n with
    |0 => (by
      have left : X * [(# : Neume)]? = X := by rw [bypass_law, skip_law]
      have right : X * [X]? ^ 0 = X := by rw[neume_power_zero, skip_law]
      show X * [#]? = X * [X]? ^ 0
      rw [left, right]
    )
    |k + 1 => (by
      have eq : [X]? ^ (k+1) = [X * [X]? ^ k]? := skippable_power X k
      show X * [X * [X]? ^ k]? = X * [X]? ^ (k + 1)
      exact congrArg (fun Y : Neume => X * Y) eq.symm
    )
  have steady : R.neume n ≡_n R.neume (n + 1) := R.steady n
  rw [next.symm] at steady
  exact steady
)

/-- 反复唯一律 -/
theorem repeat_uniqueness (X : Neume) (unskippable : Unskippable X) (S : SteadySequence Neume) :
S ≡ ConstantSequence X * <S 丨 ConstantSequence <>> -> S ≡ RepeatSequence X unskippable := fun eq n =>(match n with
  |0 => Congruent.zero (S.neume 0) #
  |k + 1 => (by
    let n : Nat := k + 1
    let R := RepeatSequence X unskippable
    let Sk := S.neume k
    let Rk := R.neume k
    let Sn := S.neume n
    let Rn := R.neume n
    -- S 和 R 的第 n 份 k 阶同余
    have step : Sn ≡_k Rn :=(
      have known : Sk ≡_k Rk := repeat_uniqueness X unskippable S eq k
      have stepS : Sn ≡_k Sk := Congruent.symmetry k Sk Sn (S.steady k)
      have stepR : Rk ≡_k Rn := R.steady k
      have stepMiddle : Sn ≡_k Rk := Congruent.transitivity k Sn Sk Rk stepS known
      Congruent.transitivity k Sn Rk Rn stepMiddle stepR
    )
    -- X * [Sn]? ≡_n X * [Rn]?
    have next : X * [Sn]? ≡_n X * [Rn]? :=(
      have middle : [Sn]? ≡_k [Rn]? := skippable_congruence k Sn Rn step
      Congruent.deeper k X [Sn]? [Rn]? unskippable middle
    )
    -- 显然 S 和 R 都满足方程
    have eqS : Sn ≡_n X * [Sn]? := eq n
    have eqR : X * [Rn]? ≡_n Rn := Congruent.symmetry n Rn (X * [Rn]?) (repeat_equation X unskippable n)
    have final : Sn ≡_n Rn :=(
      have eq1 : Sn ≡_n X * [Rn]? := Congruent.transitivity n Sn (X * [Sn]?) (X * [Rn]?) eqS next
      Congruent.transitivity n Sn (X * [Rn]?) Rn eq1 eqR
    )
    exact final
  )
)

/-- 反复节点 -/
def RepeatNode (X : Neume) (unskippable : Unskippable X) : StillNeume Neume := Quotient.mk' (RepeatSequence X unskippable)

notation:lead ":" X:51 ":" => RepeatNode X (by assumption)

/-- 反复节点方程 -/
theorem repeat_node_equation (X : Neume) (unskippable : Unskippable X) : <: X :> = ConstantStill X * [: X :]? :=
  Quotient.sound (repeat_equation X unskippable)

/-- 反复节点唯一律 -/
theorem repeat_node_uniqueness (X : Neume) (unskippable : Unskippable X) (A : StillNeume Neume) :
A = ConstantStill X * [A]? -> A = <: X :> :=
  Quotient.inductionOn A (fun S eq =>(
    have mod : S ≡ ConstantSequence X * <S 丨 ConstantSequence <>> := Quotient.exact eq
    Quotient.sound (repeat_uniqueness X unskippable S mod)
  ))

/-- 反复节点兜底判定律 -/
theorem repeat_node_catch_all_criterion (X : Neume) (unskippable : Unskippable X) : CatchAll <: X :> ↔ CatchAll X := (by
  let R := RepeatSequence X unskippable
  have criterion : CatchAll <: X :> ↔ CatchAll (R.neume 1) := still_catch_all_criterion R
  have first : R.neume 1 = X := (by
    show X * [X]? ^ 0 = X
    rw [neume_power_zero, skip_law]
  )
  rw [first] at criterion
  exact criterion
)

/-- 反复节点不可跳过律 -/
theorem repeat_node_unskippable (X : Neume) (unskippable : Unskippable X) : Unskippable <: X :> := (by
  let x := ConstantStill X
  let R := : X :
  have unskippable_x : Unskippable x := (by
    have eq : X * # 丨 X = X * # := (shadow_equivalence (X#) X).mp unskippable
    unfold Unskippable
    rw [shadow_equivalence]
    exact congrArg ConstantStill eq
  )
  have shadow : Shadow (x * <[R]? * #>) (x * [R]?) := unskippable_shadowing x ([R]?#) [R]? unskippable_x
  rw [(concatenation_associativity x [R]? #).symm] at shadow
  rw [repeat_node_equation X unskippable]
  exact shadow
)

/-- 反复节点终止律 -/
theorem repeat_node_terminal (X : Neume) (unskippable : Unskippable X) (terminal : Terminal X) : <: X :> = ConstantStill X := (by
  let x := ConstantStill X
  let R := : X :
  have terminal_x : Terminal x := (by
    have eq : X * $ = X := terminal ($)
    rw [terminal_first_criterion]
    exact congrArg ConstantStill eq
  )
  have eq : R = x * [R]? := repeat_node_equation X unskippable
  rw [terminal_x ([R]?)] at eq
  exact eq
)

/-- 反复节点连接律 -/
theorem repeat_node_concatenation (X : Neume) (unskippabe : Unskippable X) (Y : StillNeume Neume) :
<: X :> * Y = ConstantStill X * <: X : * Y 丨 Y> := (by
  let x := ConstantStill X
  let R := : X :
  have eq : R = x * [R]? := repeat_node_equation X unskippabe
  have trans : R * Y = x * [R]? * Y := congrArg (fun Z : StillNeume Neume => Z * Y) eq
  rw [concatenation_associativity, skippable_concatenation] at trans
  exact trans
)

/-- 反复节点幂律 -/
theorem repeat_node_power (X : Neume) (unskippable : Unskippable X) (n : Nat) :
[ConstantStill X]? ^ n * [: X :]? = [: X :]? := match n with
  |0 => skip_concatenation [: X :]?
  |k + 1 => (by
    let x := ConstantStill X
    have one : [x]? * [: X :]? = [: X :]? := (by
      have eq : x * [: X :]? = <: X :> := (repeat_node_equation X unskippable).symm
      rw [skippable_concatenation, eq, (or_associativity <: X :> <: X :> <>).symm, or_idempotence]
    )
    have known : [x]? ^ k * [: X :]? = [: X :]? := repeat_node_power X unskippable k
    show [x]? * [x]? ^ k * [: X :]? = [: X :]?
    rw [concatenation_associativity, known]
    exact one
  )

/-- 反复节点幂等律 -/
theorem repeat_node_idempotence (X : Neume) (unskippable : Unskippable X) : [: X :]? * [: X :]? = [: X :]? :=(by
  let x := ConstantStill X
  let L := [: X :]?
  let M := x * <L * L>
  have eq : <: X :> = x * L := repeat_node_equation X unskippable
  have split : L * L = M 丨 L := (by
    have first : L * L = <: X :> * L 丨 L := skippable_concatenation <: X :> L
    have next : <: X :> * L = x * L * L := congrArg (fun Z : StillNeume Neume => Z * L) eq
    rw [next, concatenation_associativity] at first
    exact first
  )
  -- M 遮蔽 x * L
  have short : L * L = [M]? := (by
    have unskippable_x : Unskippable x := (by
      have eq : X * # 丨 X = X * # := (shadow_equivalence (X#) X).mp unskippable
      unfold Unskippable
      rw [shadow_equivalence]
      exact congrArg ConstantStill eq
    )
    have shadow : AdjacentShadow M (x * L) := (shadow_equivalence M (x * L)).mp (unskippable_shadowing x (L * L) L unskippable_x)
    have open_L : L = [x * L]? := congrArg (fun Z : StillNeume Neume => [Z]?) eq
    have put_open : M 丨 L = M 丨 x * L 丨 <> := congrArg (fun Z : StillNeume Neume => M 丨 Z) open_L
    rw [(or_associativity M (x * L) <>).symm, shadow, split.symm] at put_open
    exact put_open
  )
  -- M 就满足反复节点方程
  have solution : M = x * [M]? := congrArg (fun Z : StillNeume Neume => x * Z) short
  have same : M = <: X :> := repeat_node_uniqueness X unskippable M solution
  rw [same] at short
  exact short
)

/-- 反复节点吸收律 -/
theorem repeat_node_absorb (X : Neume) (unskippable : Unskippable X) : Absorb <: X :> [: X :]? := (by
  let x := ConstantStill X
  let L := [: X :]?
  have eq : <: X :> = x * L := repeat_node_equation X unskippable
  have front : <: X :> * L = x * L * L := congrArg (fun Z : StillNeume Neume => Z * L) eq
  rw [concatenation_associativity, repeat_node_idempotence, eq.symm] at front
  exact front
)