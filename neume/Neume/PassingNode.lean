import Neume.Skippable
import Neume.operator.Duality
open Neumatic
open Neume.Operator.Duality
variable {Neume : Type} [Neumatic Neume]

theorem passing_concatenation (X Y : Neume) (passing : PassingNode (X * Y)) : PassingNode X ∨ PassingNode Y := by
  have either : X = <> ∨ X = X * Y := passing.right.right.left X Y rfl
  match either with
  |Or.inl empty =>(
    rw [empty, skip_concatenation] at passing
    exact Or.inr passing
  )
  |Or.inr content =>(
    rw [content.symm] at passing
    exact Or.inl passing
  )

theorem passing_or (X Y : Neume) (passing : PassingNode (X 丨 Y)) : PassingNode X ∨ PassingNode Y := by
  have either : X = # ∨ X = X 丨 Y := passing.right.right.right X Y rfl
  match either with
  |Or.inl empty =>(
    rw [empty, bypass_law] at passing
    exact Or.inr passing
  )
  |Or.inr content =>(
    rw [content.symm] at passing
    exact Or.inl passing
  )

/-- 经过节点判定律 -/
theorem passing_node_criterion (a : Neume) : PassingNode a ↔
  a ≠ <> ∧
  ¬ Terminal a ∧
  (∀ X Y : Neume, a = X * Y -> X = <> ∨ X = a) ∧
  (∀ X Y : Neume, a = X 丨 Y -> X = a ∨ Y = a) := by
  have can_to : PassingNode a -> a ≠ <> ∧ ¬ Terminal a ∧ (∀ X Y : Neume, a = X * Y -> X = <> ∨ X = a) ∧
  (∀ X Y : Neume, a = X 丨 Y -> X = a ∨ Y = a) := fun passing => (by
    have res : ∀ X Y : Neume , a = X 丨 Y -> X = a ∨ Y = a := fun X Y eq => (by
      have known : X = # ∨ X = a := passing.right.right.right X Y eq
      match known with
      |Or.inl x => (
        rw [x, bypass_law] at eq
        exact Or.inr eq.symm
      )
      |Or.inr x => exact Or.inl x
    )
    exact And.intro passing.left (And.intro passing.right.left (And.intro passing.right.right.left res))
  )
  have can_back : a ≠ <> ∧ ¬ Terminal a ∧ (∀ X Y : Neume, a = X * Y -> X = <> ∨ X = a) ∧ (∀ X Y : Neume, a = X 丨 Y -> X = a ∨ Y = a)
  -> PassingNode a := fun known => (by
    have res : ∀ X Y : Neume, a = X 丨 Y -> X = # ∨ X = a := fun X Y eq => (
      match known.right.right.right X Y eq with
      |Or.inl x => Or.inr x
      |Or.inr y =>(
        match Classical.em (X = a) with
        |Or.inl yes => Or.inr yes
        |Or.inr no => (by
          rw [y] at eq
          have shadow : X 丨 X * a = X := adjacent_shadow X a
          have eq2 : a = X 丨 X * a 丨 a := (by
            rw [shadow.symm, or_associativity] at eq
            exact eq
          )
          have either : X = a ∨ X * a 丨 a = a := known.right.right.right X (X * a 丨 a) eq2
          have same : X * a 丨 a = a := match either with
            |Or.inl x => absurd x no
            |Or.inr y => y
          have skippable : [X]? * a = X * a 丨 a := skippable_concatenation X a
          rw [same] at skippable
          have either2 : [X]? = <> ∨ [X]? = a := known.right.right.left [X]? a skippable.symm
          match either2 with
          |Or.inl empty => (
              have what : X = <> ∨ (X = # ∧ <> = <>) := (or_skip_criterion X <>).mp empty
              match what with
              |Or.inl h1 =>(
                rw [h1, skip_catch_all] at eq
                exact absurd eq known.left
              )
              |Or.inr h2 => exact Or.inl h2.left
          )
          |Or.inr isa => (
            have what : X = a ∨ <> = a := known.right.right.right X <> isa.symm
            match what with
            |Or.inl h1 => exact Or.inr h1
            |Or.inr h2 => exact absurd h2.symm known.left
          )
        )
      )
    )
    exact And.intro known.left (And.intro known.right.left (And.intro known.right.right.left res))
  )
  exact Iff.intro can_to can_back

