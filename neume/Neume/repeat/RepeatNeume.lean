import Neume.repeat.SteadySequence
import Neume.congruent.Power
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