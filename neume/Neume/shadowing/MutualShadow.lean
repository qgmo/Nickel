import Neume.CatchAll
open Neumatic
variable {Neume : Type} [Neumatic Neume]

/-- 互遮蔽 -/
def MutualShadow (X Y : Neume) : Prop := Shadow X Y ∧ Shadow Y X

/-- 互遮蔽自反律 -/
theorem mutual_shadow_reflexivity (X : Neume) : MutualShadow X X :=
  have s : Shadow X X := duplicate_shadowing X
  And.intro s s

/-- 互遮蔽传递律 -/
theorem mutual_shadow_transitivity (X Y Z : Neume) (shadowXY : MutualShadow X Y) (shadowYZ : MutualShadow Y Z) : MutualShadow X Z :=
  have to : Shadow X Z := shadow_transitivity X Y Z shadowXY.left shadowYZ.left
  have back : Shadow Z X := shadow_transitivity Z Y X shadowYZ.right shadowXY.right
  And.intro to back

/-- 互遮蔽或律 -/
theorem mutual_shadow_or (X Y M N: Neume) (shadowXY : MutualShadow X Y) (shadowMN : MutualShadow M N) : MutualShadow (X 丨 M) (Y 丨 N) :=
  have l : Shadow (X 丨 M) (Y 丨 N) := (by
    rw [shadow_equivalence]
    unfold AdjacentShadow
    rw [or_associativity, (or_associativity M Y N).symm, (or_associativity X <M 丨 Y> N).symm, shadowXY.left]
    have s : Shadow M N := shadowMN.left
    rw [shadow_equivalence] at s
    rw [or_associativity, s]
    )
  have r : Shadow (Y 丨 N) (X 丨 M) := (by
    rw [shadow_equivalence]
    unfold AdjacentShadow
    rw [or_associativity, (or_associativity N X M).symm, (or_associativity Y <N 丨 X> M).symm, shadowXY.right]
    have s : Shadow N M := shadowMN.right
    rw [shadow_equivalence] at s
    rw [or_associativity, s]
  )
  And.intro l r

/-- 互遮蔽连接律 -/
theorem mutual_shadow_concatenation (X Y M N: Neume) (shadowXY : MutualShadow X Y) (unskipXY : MutualShadow (X#) (Y#))
(shadowMN : MutualShadow M N) : MutualShadow (X * M) (Y * N) :=(
  have inner (A1 B1 A2 B2 : Neume) (shadow1 : MutualShadow A1 B1) (unskip1 : MutualShadow (A1#) (B1#)) (shadow2 : MutualShadow A2 B2)
  : Shadow (A1 * A2) (B1 * B2) :=(by
    match Classical.em (CatchAll A1) with
    |Or.inr no_catch_all =>(
      have s1 : Shadow (A1 * A2) (A1 * <>) := no_catch_all_shadowing A1 A2 <> no_catch_all
      rw [skip_law] at s1
      have s2 : Shadow (A1 * A2) B1 := shadow_transitivity (A1 * A2) A1 B1 s1 shadow1.left
      have s3 : Shadow B1 (B1 * B2) := neume_shadowing B1 B2
      exact shadow_transitivity (A1 * A2) B1 (B1 * B2) s2 s3
    )
    |Or.inl catch_all =>(
      have b_catch_all : CatchAll B1 := (catch_all_third_criterion B1 A1 catch_all).mpr ((shadow_equivalence B1 A1).mp shadow1.right)
      have blockB1 : Shadow (A1 * A2) (B1#) := (by
        have s1 : AdjacentShadow A2 # := or_mask A2
        rw [(shadow_equivalence A2 #).symm] at s1
        have s2 : Shadow (A1 * A2) (A1#) := shadowing A1 A2 # s1
        exact shadow_transitivity (A1 * A2) (A1#) (B1#) s2 unskip1.left
      )
      have blockB2 : Shadow (A1 * A2) (B2) := (by
        have skip : [A1]? * A2 = A1 * A2 丨 A2 := skippable_concatenation A1 A2
        rw [catch_all] at skip
        have s1 : AdjacentShadow (A1 * A2) A2 := skip.symm
        rw [(shadow_equivalence (A1 * A2) A2).symm] at s1
        exact shadow_transitivity (A1 * A2) A2 B2 s1 shadow2.left
      )
      have skip : B1# 丨 [B1]? * B2 = B1# 丨 B2 := skippable_law B1 B2
      rw [b_catch_all] at skip
      rw [shadow_equivalence] at blockB1 blockB2
      rw [shadow_equivalence]
      unfold AdjacentShadow at blockB1 blockB2
      unfold AdjacentShadow
      have final : <A1 * A2 丨 B1#> 丨 B1 * B2 = A1 * A2 :=(by
        rw [or_associativity, skip, (or_associativity (A1 * A2) (B1#) B2).symm, blockB1, blockB2]
      )
      rw [blockB1] at final
      exact final
    )
  )
  And.intro (inner X Y M N shadowXY unskipXY shadowMN) (inner Y X N M shadowXY.symm unskipXY.symm shadowMN.symm)
)