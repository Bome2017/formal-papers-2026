module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ma\l{}gorzata Nowak-K\k{e}pczyk, "Stack
   Constructions and Equality Cases for Laffey's Bound for Maximal Commutative Matrix Algebras",
   arXiv:2605.01387 (v4), https://arxiv.org/abs/2605.01387v4. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2605_01387/README.md.
-/

public import Papers.arxiv_2605_01387.OuterEnvelope
public import Papers.arxiv_2605_01387.NearlyBalancedSector
public import Papers.arxiv_2605_01387.SmallEqualityBricks
public import Papers.arxiv_2605_01387.BalancedSystem

import Mathlib.Tactic.FinCases

/-!
# Attainment Intervals and Infinite Attainment Families for Laffey's Bound

Formalizes Sections 6.1 and 6.2 of Ma\l{}gorzata
Nowak-K\k{e}pczyk's preprint *Stack Constructions and Equality Cases for Laffey's Bound for
Maximal Commutative Matrix Algebras* (`arXiv:2605.01387v4`,
`Stack_simplified.tex`, lines 2439--2746):

1. **Attainment predicate**: `AttainsLaffeyProfile K n` and the bridge lemma
   `attainsLaffeyProfile_of_isRealizableParamType` transferring realizations of `(a, b, c; d)` with
   `a + b + c = n` and `1 + a * c + d = Subalgebra.laffeyProfile n` to `M_n(K)`.
2. **Intervals of attainment**: realization of `L_3(n)` over
   every field `K` (and hence in particular in characteristic zero) for `14 ≤ n ≤ 22`, `n = 23`,
   `24 ≤ n ≤ 52`, and `93 ≤ n ≤ 114` (`thm_attainment_intervals`).
3. **Infinite attainment families**: exact `laffeyProfile n` evaluation and realization over
   every field `K` for all five infinite families `B_{k,k}^{\star k}`, `B_{k,k}^{\star (k+1)}`,
   `B_{k,k}^{\star (k+2)}`, `B_{k,k+1}^{\star (k+1)}`, and `B_{k,k+1}^{\star (k+2)}` (`k ≥ 2`)
   via standard stacks and floor-tie comparisons (`thm_infinite_attainment`).

All proofs use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2605_01387

/-! ### 1. Attainment Predicate and Parameter-Type Bridge -/

section AttainmentPredicate

/-- The numerical Laffey profile `L_3(n)` is attained over `K` if there exists a local maximal
commutative subalgebra `A ≤ M_n(K)` with cube-zero Jacobson radical (`nilpotencyDegree A = 3`)
and dimension `Module.finrank K A = Subalgebra.laffeyProfile n`. -/
def AttainsLaffeyProfile (K : Type*) [Field K] (n : ℕ) : Prop :=
  ∃ A : Subalgebra K (Matrix (Fin n) (Fin n) K),
    Subalgebra.IsMaximalCommutative A ∧
      IsLocalRing A ∧
      Subalgebra.nilpotencyDegree A = 3 ∧
      Module.finrank K A = Subalgebra.laffeyProfile n

/-- Definitional equation for `AttainsLaffeyProfile`. -/
theorem attainsLaffeyProfile_def (K : Type*) [Field K] (n : ℕ) :
    AttainsLaffeyProfile K n =
      (∃ A : Subalgebra K (Matrix (Fin n) (Fin n) K),
        Subalgebra.IsMaximalCommutative A ∧
          IsLocalRing A ∧
          Subalgebra.nilpotencyDegree A = 3 ∧
          Module.finrank K A = Subalgebra.laffeyProfile n) := by
  rfl

/-- Unfolding characterization of `AttainsLaffeyProfile`. -/
@[simp, grind =]
theorem attainsLaffeyProfile_iff (K : Type*) [Field K] (n : ℕ) :
    AttainsLaffeyProfile K n ↔
      ∃ A : Subalgebra K (Matrix (Fin n) (Fin n) K),
        Subalgebra.IsMaximalCommutative A ∧
          IsLocalRing A ∧
          Subalgebra.nilpotencyDegree A = 3 ∧
          Module.finrank K A = Subalgebra.laffeyProfile n := by
  rfl

/-- Bridge from a realizable parameter type `(a, b, c; d)` with `a + b + c = n` and
`1 + a * c + d = Subalgebra.laffeyProfile n` to `AttainsLaffeyProfile K n`. -/
theorem attainsLaffeyProfile_of_isRealizableParamType {K : Type*} [Field K] {a b c d n : ℕ}
    (hsum : a + b + c = n) (hreal : IsRealizableParamType K a b c d)
    (hmin : 1 + a * c + d = Subalgebra.laffeyProfile n) :
    AttainsLaffeyProfile K n := by
  subst hsum
  obtain ⟨A, hA⟩ := (isRealizableParamType_iff K a b c d).mp hreal
  obtain ⟨hmax, hloc, _, hdeg, _, hdim⟩ := (isCubeZeroThreeLayer_iff a b c d A).mp hA
  exact ⟨A, hmax, hloc, hdeg, hdim.trans hmin⟩

/-- Combined bridge yielding both the parameter-type realization witness and
`AttainsLaffeyProfile K n`. -/
theorem attainsLaffeyProfile_and_param_of_isRealizableParamType {K : Type*} [Field K]
    {a b c d n : ℕ} (hsum : a + b + c = n) (hreal : IsRealizableParamType K a b c d)
    (hmin : 1 + a * c + d = Subalgebra.laffeyProfile n) :
    (∃ a' b' c' d' : ℕ, a' + b' + c' = n ∧ IsRealizableParamType K a' b' c' d' ∧
        1 + a' * c' + d' = Subalgebra.laffeyProfile n) ∧
      AttainsLaffeyProfile K n :=
  ⟨⟨a, b, c, d, hsum, hreal, hmin⟩,
    attainsLaffeyProfile_of_isRealizableParamType hsum hreal hmin⟩

end AttainmentPredicate

private lemma floor_eq_of_eq_int_of_sub_in_unit {x y : ℚ} {m : ℤ}
    (hx : x = m) (hpos : 0 < y - x) (hlt : y - x < 1) :
    ⌊y⌋ = ⌊x⌋ := by
  have hfx : ⌊x⌋ = m := by rw [hx, Int.floor_intCast]
  have hfy : ⌊y⌋ = m := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  exact hfy.trans hfx.symm

/-! ### 2. Intervals of Attainment -/

section AttainmentIntervals

/-- For `14 ≤ n ≤ 22`, the outer signature `(2, n - 4, 2)` attains `laffeyProfile n`
(directly on `14..19` via the balanced envelope and via a floor tie with `(2, 3)` on `20..22`). -/
theorem laffeyProfile_fourteen_to_twentyTwo {n : ℕ} (h14 : 14 ≤ n) (h22 : n ≤ 22) :
    Subalgebra.laffeyProfile n = Subalgebra.laffeyExpr 2 (n - 4) 2 := by
  by_cases h19 : n ≤ 19
  · have hmax := (gammaOuter_balanced_max (k := 2) (n := n) le_rfl (by omega) h19).2.2
    simpa [show n - 2 * 2 = n - 4 by omega] using hmax
  · have h23 := (gammaOuter_nearlyBalanced_max (k := 2) (n := n) le_rfl (by omega)
      (by omega)).2.2
    have h23' : Subalgebra.laffeyExpr 2 (n - 2 - 3) 3 = Subalgebra.laffeyProfile n := by
      rw [show n - 2 - 3 = n - (2 * 2 + 1) by omega, h23]
    have hn_lo : (20 : ℚ) ≤ n := by exact_mod_cast (by omega : 20 ≤ n)
    have hn_hi : (n : ℚ) ≤ 22 := by exact_mod_cast h22
    have h22_val : gammaOuter 2 2 n = ((n : ℚ) - 9) / 5 := by
      rw [gammaOuter_def, betaRatio_def]; norm_num; ring
    have h23_val : gammaOuter 2 3 n = 2 * ((n : ℚ) - 12) / 7 := by
      rw [gammaOuter_def, betaRatio_def]; norm_num; ring
    have hf1 : ⌊gammaOuter 2 2 n⌋ = 2 :=
      Int.floor_eq_iff.mpr ⟨by rw [h22_val]; linarith, by rw [h22_val]; linarith⟩
    have hf2 : ⌊gammaOuter 2 3 n⌋ = 2 :=
      Int.floor_eq_iff.mpr ⟨by rw [h23_val]; linarith, by rw [h23_val]; linarith⟩
    have hprof := laffeyExpr_eq_laffeyProfile_of_floor_eq (by decide) (by decide) (by omega)
      (by decide) (by decide) (by omega) (hf1.trans hf2.symm) h23'
    rw [← hprof, show n - 2 - 2 = n - 4 by omega]

private lemma isRealizableParamType_two_fourteen_to_twentyTwo (K : Type*) [Field K] {n : ℕ}
    (h14 : 14 ≤ n) (h22 : n ≤ 22) :
    IsRealizableParamType K 2 (n - 4) 2 ((4 * (n - 4) + 4) / 5) := by
  set b := n - 4
  have hb10 : 10 ≤ b := by omega
  have hq : 1 ≤ b / 5 := by omega
  have hbase := isRealizableParamType_standardBrick_stack K (a := 2) (c := 2) (q := b / 5)
    (by decide) (by decide) hq
  have hext := middle_extension hbase (b % 5)
  have hb_eq : b / 5 * (2 * 2 + 1) + b % 5 = b := by omega
  have hd_eq : b / 5 * (2 + 2) + b % 5 = (4 * b + 4) / 5 := by omega
  rwa [hb_eq, hd_eq] at hext

/-- Attainment of `L_3(n)` for `14 ≤ n ≤ 22` over every field `K`. -/
theorem attainsLaffeyProfile_fourteen_to_twentyTwo (K : Type*) [Field K] {n : ℕ}
    (h14 : 14 ≤ n) (h22 : n ≤ 22) : AttainsLaffeyProfile K n := by
  refine attainsLaffeyProfile_of_isRealizableParamType (a := 2) (b := n - 4) (c := 2)
    (d := (4 * (n - 4) + 4) / 5) (by omega)
    (isRealizableParamType_two_fourteen_to_twentyTwo K h14 h22) ?_
  rw [laffeyProfile_fourteen_to_twentyTwo h14 h22, Subalgebra.laffeyExpr_def]
  omega

/-- At `n = 23`, `laffeyProfile 23 = 20`, attained by `(2, 18, 3; 13)`. -/
theorem laffeyProfile_twentyThree : Subalgebra.laffeyProfile 23 = 20 := by
  have hmax := (gammaOuter_nearlyBalanced_max (k := 2) (n := 23) le_rfl
    (by decide) (by decide)).2.2
  rw [hmax, Subalgebra.laffeyExpr_def]

private lemma isRealizableParamType_2_18_3_13 (K : Type*) [Field K] :
    IsRealizableParamType K 2 18 3 13 := by
  have hB23 := isRealizableParamType_standardBrick K (a := 2) (c := 3) (by decide) (by decide)
  have hF := isRealizableParamType_brickF K
  simpa using (hB23.pow_stack (q := 2) (by decide)).stack hF

/-- Attainment of `L_3(23) = 20` via `B_{2,3}^{\star 2} \star F` of type `(2, 18, 3; 13)`
over every field `K`. -/
theorem attainsLaffeyProfile_twentyThree (K : Type*) [Field K] : AttainsLaffeyProfile K 23 := by
  refine attainsLaffeyProfile_of_isRealizableParamType (a := 2) (b := 18) (c := 3) (d := 13)
    (by decide) (isRealizableParamType_2_18_3_13 K) ?_
  rw [laffeyProfile_twentyThree]

/-- For `24 ≤ n ≤ 52`, the outer signature `(3, n - 6, 3)` attains `laffeyProfile n`
(via floor ties with `(2, 3)` on `24..25`, directly on `26..46`, and via floor ties with `(3, 4)`
on `47..52`). -/
theorem laffeyProfile_twentyFour_to_fiftyTwo {n : ℕ} (h24 : 24 ≤ n) (h52 : n ≤ 52) :
    Subalgebra.laffeyProfile n = Subalgebra.laffeyExpr 3 (n - 6) 3 := by
  by_cases h25 : n ≤ 25
  · have h23 := (gammaOuter_nearlyBalanced_max (k := 2) (n := n) le_rfl (by omega)
      (by omega)).2.2
    have h23' : Subalgebra.laffeyExpr 2 (n - 2 - 3) 3 = Subalgebra.laffeyProfile n := by
      rw [show n - 2 - 3 = n - (2 * 2 + 1) by omega, h23]
    have hn_lo : (24 : ℚ) ≤ n := by exact_mod_cast h24
    have hn_hi : (n : ℚ) ≤ 25 := by exact_mod_cast h25
    have h33_val : gammaOuter 3 3 n = 2 * ((n : ℚ) - 16) / 5 := by
      rw [gammaOuter_def, betaRatio_def]; norm_num; ring
    have h23_val : gammaOuter 2 3 n = 2 * ((n : ℚ) - 12) / 7 := by
      rw [gammaOuter_def, betaRatio_def]; norm_num; ring
    have hf1 : ⌊gammaOuter 3 3 n⌋ = 3 :=
      Int.floor_eq_iff.mpr ⟨by rw [h33_val]; linarith, by rw [h33_val]; linarith⟩
    have hf2 : ⌊gammaOuter 2 3 n⌋ = 3 :=
      Int.floor_eq_iff.mpr ⟨by rw [h23_val]; linarith, by rw [h23_val]; linarith⟩
    have hprof := laffeyExpr_eq_laffeyProfile_of_floor_eq (by decide) (by decide) (by omega)
      (by decide) (by decide) (by omega) (hf1.trans hf2.symm) h23'
    rw [← hprof, show n - 3 - 3 = n - 6 by omega]
  · by_cases h46 : n ≤ 46
    · have hmax := (gammaOuter_balanced_max (k := 3) (n := n) (by decide) (by omega) h46).2.2
      simpa [show n - 2 * 3 = n - 6 by omega] using hmax
    · have h34 := (gammaOuter_nearlyBalanced_max (k := 3) (n := n) (by decide) (by omega)
        (by omega)).2.2
      have h34' : Subalgebra.laffeyExpr 3 (n - 3 - 4) 4 = Subalgebra.laffeyProfile n := by
        rw [show n - 3 - 4 = n - (2 * 3 + 1) by omega, h34]
      have h33_val : gammaOuter 3 3 n = 2 * ((n : ℚ) - 16) / 5 := by
        rw [gammaOuter_def, betaRatio_def]; norm_num; ring
      have h34_val : gammaOuter 3 4 n = 6 * ((n : ℚ) - 20) / 13 := by
        rw [gammaOuter_def, betaRatio_def]; norm_num; ring
      have hfl : ⌊gammaOuter 3 3 n⌋ = ⌊gammaOuter 3 4 n⌋ := by
        by_cases h48 : n ≤ 48
        · have hn_lo : (47 : ℚ) ≤ n := by exact_mod_cast (by omega : 47 ≤ n)
          have hn_hi : (n : ℚ) ≤ 48 := by exact_mod_cast h48
          have hf1 : ⌊gammaOuter 3 3 n⌋ = 12 :=
            Int.floor_eq_iff.mpr ⟨by rw [h33_val]; linarith, by rw [h33_val]; linarith⟩
          have hf2 : ⌊gammaOuter 3 4 n⌋ = 12 :=
            Int.floor_eq_iff.mpr ⟨by rw [h34_val]; linarith, by rw [h34_val]; linarith⟩
          exact hf1.trans hf2.symm
        · by_cases h50 : n ≤ 50
          · have hn_lo : (49 : ℚ) ≤ n := by exact_mod_cast (by omega : 49 ≤ n)
            have hn_hi : (n : ℚ) ≤ 50 := by exact_mod_cast h50
            have hf1 : ⌊gammaOuter 3 3 n⌋ = 13 :=
              Int.floor_eq_iff.mpr ⟨by rw [h33_val]; linarith, by rw [h33_val]; linarith⟩
            have hf2 : ⌊gammaOuter 3 4 n⌋ = 13 :=
              Int.floor_eq_iff.mpr ⟨by rw [h34_val]; linarith, by rw [h34_val]; linarith⟩
            exact hf1.trans hf2.symm
          · have hn_lo : (51 : ℚ) ≤ n := by exact_mod_cast (by omega : 51 ≤ n)
            have hn_hi : (n : ℚ) ≤ 52 := by exact_mod_cast h52
            have hf1 : ⌊gammaOuter 3 3 n⌋ = 14 :=
              Int.floor_eq_iff.mpr ⟨by rw [h33_val]; linarith, by rw [h33_val]; linarith⟩
            have hf2 : ⌊gammaOuter 3 4 n⌋ = 14 :=
              Int.floor_eq_iff.mpr ⟨by rw [h34_val]; linarith, by rw [h34_val]; linarith⟩
            exact hf1.trans hf2.symm
      have hprof := laffeyExpr_eq_laffeyProfile_of_floor_eq (by decide) (by decide) (by omega)
        (by decide) (by decide) (by omega) hfl h34'
      rw [← hprof, show n - 3 - 3 = n - 6 by omega]

private lemma isRealizableParamType_three_sector_18_to_46 (K : Type*) [Field K] {b : ℕ}
    (hb18 : 18 ≤ b) (hb46 : b ≤ 46) :
    IsRealizableParamType K 3 b 3 ((3 * b + 4) / 5) := by
  have hC4 := isRealizableParamType_brickC4 K
  have hC5 := isRealizableParamType_3_5_3_3 K
  have hC8 := isRealizableParamType_brickC8 K
  have hmod : b % 5 = 0 ∨ b % 5 = 1 ∨ b % 5 = 2 ∨ b % 5 = 3 ∨ b % 5 = 4 := by omega
  rcases hmod with hr | hr | hr | hr | hr
  · have hq : 1 ≤ b / 5 := by omega
    have hb_eq : (b / 5) * 5 = b := by omega
    have hd_eq : (b / 5) * 3 = (3 * b + 4) / 5 := by omega
    have h := hC5.pow_stack hq
    rwa [hb_eq, hd_eq] at h
  · have hq : 1 ≤ b / 5 - 3 := by omega
    have hb_eq : 2 * 8 + (b / 5 - 3) * 5 = b := by omega
    have hd_eq : 2 * 5 + (b / 5 - 3) * 3 = (3 * b + 4) / 5 := by omega
    have h := (hC8.pow_stack (by decide : 1 ≤ 2)).stack (hC5.pow_stack hq)
    rwa [hb_eq, hd_eq] at h
  · have hq : 1 ≤ b / 5 - 2 := by omega
    have hb_eq : 4 + 8 + (b / 5 - 2) * 5 = b := by omega
    have hd_eq : 3 + 5 + (b / 5 - 2) * 3 = (3 * b + 4) / 5 := by omega
    have h := (hC4.stack hC8).stack (hC5.pow_stack hq)
    rwa [hb_eq, hd_eq] at h
  · have hq : 1 ≤ b / 5 - 1 := by omega
    have hb_eq : 8 + (b / 5 - 1) * 5 = b := by omega
    have hd_eq : 5 + (b / 5 - 1) * 3 = (3 * b + 4) / 5 := by omega
    have h := hC8.stack (hC5.pow_stack hq)
    rwa [hb_eq, hd_eq] at h
  · have hq : 1 ≤ b / 5 := by omega
    have hb_eq : 4 + (b / 5) * 5 = b := by omega
    have hd_eq : 3 + (b / 5) * 3 = (3 * b + 4) / 5 := by omega
    have h := hC4.stack (hC5.pow_stack hq)
    rwa [hb_eq, hd_eq] at h

/-- Attainment of `L_3(n)` for `24 ≤ n ≤ 52` over every field `K`. -/
theorem attainsLaffeyProfile_twentyFour_to_fiftyTwo (K : Type*) [Field K] {n : ℕ}
    (h24 : 24 ≤ n) (h52 : n ≤ 52) : AttainsLaffeyProfile K n := by
  refine attainsLaffeyProfile_of_isRealizableParamType (a := 3) (b := n - 6) (c := 3)
    (d := (3 * (n - 6) + 4) / 5) (by omega)
    (isRealizableParamType_three_sector_18_to_46 K (by omega) (by omega)) ?_
  rw [laffeyProfile_twentyFour_to_fiftyTwo h24 h52, Subalgebra.laffeyExpr_def]
  omega

/-- For `93 ≤ n ≤ 114`, `laffeyProfile n = 21 + ⌈3(n - 9)/7⌉` via the `(4, 5)`-sector. -/
theorem laffeyProfile_ninetyThree_to_oneHundredFourteen {n : ℕ} (h93 : 93 ≤ n) (h114 : n ≤ 114) :
    Subalgebra.laffeyProfile n = 21 + Nat.ceil ((3 * ((n - 9 : ℕ) : ℚ)) / 7) := by
  have hmax := (gammaOuter_nearlyBalanced_max (k := 4) (n := n) (by decide) h93 h114).2.2
  rw [hmax, show n - (2 * 4 + 1) = n - 9 by omega, laffeyExpr_45_eq]

/-- Attainment of `L_3(n)` for `93 ≤ n ≤ 114` over every field `K` via `thm_45_complete_ray`. -/
theorem attainsLaffeyProfile_ninetyThree_to_oneHundredFourteen (K : Type*) [Field K] {n : ℕ}
    (h93 : 93 ≤ n) (h114 : n ≤ 114) : AttainsLaffeyProfile K n := by
  have hray := thm_45_complete_ray K (b := n - 9) (by omega)
  refine attainsLaffeyProfile_of_isRealizableParamType (a := 4) (b := n - 9) (c := 5)
    (d := Nat.ceil ((3 * ((n - 9 : ℕ) : ℚ)) / 7)) (by omega) hray.2.1 ?_
  rw [laffeyProfile_ninetyThree_to_oneHundredFourteen h93 h114]

/-- Combined parameter-type realization and attainment of `L_3(n)` on the intervals
`14 ≤ n ≤ 52` and `93 ≤ n ≤ 114` over every field `K`. -/
theorem thm_attainment_intervals_and_param (K : Type*) [Field K] {n : ℕ}
    (h : (14 ≤ n ∧ n ≤ 52) ∨ (93 ≤ n ∧ n ≤ 114)) :
    (∃ a b c d : ℕ, a + b + c = n ∧ IsRealizableParamType K a b c d ∧
        1 + a * c + d = Subalgebra.laffeyProfile n) ∧
      AttainsLaffeyProfile K n := by
  rcases h with ⟨h14, h52⟩ | ⟨h93, h114⟩
  · by_cases h22 : n ≤ 22
    · refine attainsLaffeyProfile_and_param_of_isRealizableParamType (a := 2) (b := n - 4)
        (c := 2) (d := (4 * (n - 4) + 4) / 5) (by omega)
        (isRealizableParamType_two_fourteen_to_twentyTwo K h14 h22) ?_
      rw [laffeyProfile_fourteen_to_twentyTwo h14 h22, Subalgebra.laffeyExpr_def]
      omega
    · by_cases h23 : n = 23
      · subst h23
        exact attainsLaffeyProfile_and_param_of_isRealizableParamType (a := 2) (b := 18) (c := 3)
          (d := 13) (by decide) (isRealizableParamType_2_18_3_13 K)
            (by rw [laffeyProfile_twentyThree])
      · refine attainsLaffeyProfile_and_param_of_isRealizableParamType (a := 3) (b := n - 6)
          (c := 3) (d := (3 * (n - 6) + 4) / 5) (by omega)
          (isRealizableParamType_three_sector_18_to_46 K (by omega) (by omega)) ?_
        rw [laffeyProfile_twentyFour_to_fiftyTwo (by omega) h52, Subalgebra.laffeyExpr_def]
        omega
  · have hray := thm_45_complete_ray K (b := n - 9) (by omega)
    refine attainsLaffeyProfile_and_param_of_isRealizableParamType (a := 4) (b := n - 9) (c := 5)
      (d := Nat.ceil ((3 * ((n - 9 : ℕ) : ℚ)) / 7)) (by omega) hray.2.1 ?_
    rw [laffeyProfile_ninetyThree_to_oneHundredFourteen h93 h114]

/-- **Theorem.**
Over every field `K` (and in particular over fields of characteristic zero), the numerical Laffey
profile `L_3(n)` is attained for every `14 ≤ n ≤ 52` and for every `93 ≤ n ≤ 114`. -/
theorem thm_attainment_intervals (K : Type*) [Field K] {n : ℕ}
    (h : (14 ≤ n ∧ n ≤ 52) ∨ (93 ≤ n ∧ n ≤ 114)) :
    AttainsLaffeyProfile K n :=
  (thm_attainment_intervals_and_param K h).2

end AttainmentIntervals

/-! ### 3. Infinite Attainment Families -/

section InfiniteAttainmentFamilies

private lemma standardBrickStack_attains (K : Type*) [Field K] {a c q n : ℕ}
    (ha : 1 ≤ a) (hc : 1 ≤ c) (hq : 1 ≤ q)
    (hsum : a + q * (a * c + 1) + c = n)
    (hprof : Subalgebra.laffeyProfile n = Subalgebra.laffeyExpr a (q * (a * c + 1)) c) :
    AttainsLaffeyProfile K n ∧ Subalgebra.laffeyProfile n = 1 + a * c + q * (a + c) := by
  have hreal := isRealizableParamType_standardBrick_stack K ha hc hq
  have hval : Subalgebra.laffeyProfile n = 1 + a * c + q * (a + c) := by
    rw [hprof, laffeyExpr_standardBrick_stack]
  exact ⟨attainsLaffeyProfile_of_isRealizableParamType hsum hreal hval.symm, hval⟩

private lemma infinite_row1 (K : Type*) [Field K] {k : ℕ} (hk : 2 ≤ k) :
    AttainsLaffeyProfile K (k ^ 3 + 3 * k) ∧
      Subalgebra.laffeyProfile (k ^ 3 + 3 * k) = 3 * k ^ 2 + 1 := by
  have hlo : k ^ 3 - k ^ 2 + 3 * k - 1 ≤ k ^ 3 + 3 * k := by
    have hk2 : k ^ 2 ≤ k ^ 3 := by nlinarith
    omega
  have hmax := (gammaOuter_balanced_max (k := k) (n := k ^ 3 + 3 * k) hk hlo (by omega)).2.2
  have hsub : k ^ 3 + 3 * k - 2 * k = k * (k * k + 1) := by
    have hadd : k ^ 3 + 3 * k = k * (k * k + 1) + 2 * k := by ring
    omega
  rw [hsub] at hmax
  obtain ⟨hatt, hval⟩ := standardBrickStack_attains K (a := k) (c := k) (q := k)
    (by omega) (by omega) (by omega) (by ring) hmax
  exact ⟨hatt, by rw [hval]; ring⟩

private lemma infinite_row2 (K : Type*) [Field K] {k : ℕ} (hk : 2 ≤ k) :
    AttainsLaffeyProfile K (k ^ 3 + k ^ 2 + 3 * k + 1) ∧
      Subalgebra.laffeyProfile (k ^ 3 + k ^ 2 + 3 * k + 1) = 3 * k ^ 2 + 2 * k + 1 := by
  have hlo : k ^ 3 - k ^ 2 + 3 * k - 1 ≤ k ^ 3 + k ^ 2 + 3 * k + 1 := by
    have hk2 : k ^ 2 ≤ k ^ 3 := by nlinarith
    omega
  have hmax := (gammaOuter_balanced_max (k := k) (n := k ^ 3 + k ^ 2 + 3 * k + 1)
    hk hlo le_rfl).2.2
  have hsub : k ^ 3 + k ^ 2 + 3 * k + 1 - 2 * k = (k + 1) * (k * k + 1) := by
    have hadd : k ^ 3 + k ^ 2 + 3 * k + 1 = (k + 1) * (k * k + 1) + 2 * k := by ring
    omega
  rw [hsub] at hmax
  obtain ⟨hatt, hval⟩ := standardBrickStack_attains K (a := k) (c := k) (q := k + 1)
    (by omega) (by omega) (by omega) (by ring) hmax
  exact ⟨hatt, by rw [hval]; ring⟩

private lemma infinite_row3 (K : Type*) [Field K] {k : ℕ} (hk : 2 ≤ k) :
    AttainsLaffeyProfile K (k ^ 3 + 2 * k ^ 2 + 3 * k + 2) ∧
      Subalgebra.laffeyProfile (k ^ 3 + 2 * k ^ 2 + 3 * k + 2) = 3 * k ^ 2 + 4 * k + 1 := by
  set n := k ^ 3 + 2 * k ^ 2 + 3 * k + 2
  have hlo : k ^ 3 + k ^ 2 + 3 * k + 1 ≤ n := by omega
  have hhi : n ≤ k ^ 3 + 2 * k ^ 2 + 4 * k + 2 := by omega
  have hnear := (gammaOuter_nearlyBalanced_max (k := k) (n := n) hk hlo hhi).2.2
  have hnear' : Subalgebra.laffeyExpr k (n - k - (k + 1)) (k + 1) = Subalgebra.laffeyProfile n := by
    rw [show n - k - (k + 1) = n - (2 * k + 1) by omega, hnear]
  have hk_q : (2 : ℚ) ≤ k := by exact_mod_cast hk
  have hden : (k : ℚ) ^ 2 + 1 ≠ 0 := by positivity
  have hkk : gammaOuter k k n = (((((k : ℤ) - 1) ^ 2 * (k + 1) : ℤ) : ℚ)) := by
    rw [gammaOuter_def, betaRatio_def]
    have hn_q : (n : ℚ) = (k : ℚ) ^ 3 + 2 * k ^ 2 + 3 * k + 2 := by push_cast [n]; ring
    rw [hn_q]; push_cast; field_simp; ring
  have hdiff : gammaOuter k (k + 1) n - gammaOuter k k n =
      ((k : ℚ) ^ 2 - 1) / ((k : ℚ) ^ 2 + k + 1) := by
    rw [gammaOuter_balanced_near_diff]
    have hn_q : (n : ℚ) = (k : ℚ) ^ 3 + 2 * k ^ 2 + 3 * k + 2 := by push_cast [n]; ring
    rw [hn_q]
    have hden' : (k : ℚ) ^ 2 + k + 1 ≠ 0 := by positivity
    field_simp; ring
  have hpos : 0 < gammaOuter k (k + 1) n - gammaOuter k k n := by
    rw [hdiff]
    have hnum : (0 : ℚ) < (k : ℚ) ^ 2 - 1 := by nlinarith
    positivity
  have hlt : gammaOuter k (k + 1) n - gammaOuter k k n < 1 := by
    rw [hdiff, div_lt_one (by positivity)]
    linarith
  have hfl := floor_eq_of_eq_int_of_sub_in_unit hkk hpos hlt
  have h2k : k + k < n := by dsimp [n]; nlinarith
  have h2k1 : k + (k + 1) < n := by dsimp [n]; nlinarith
  have hprof := (laffeyExpr_eq_laffeyProfile_of_floor_eq (by omega) (by omega) h2k
    (by omega) (by omega) h2k1 hfl.symm hnear').symm
  have hsub : n - k - k = (k + 2) * (k * k + 1) := by
    have hadd : n = (k + 2) * (k * k + 1) + k + k := by dsimp [n]; ring
    omega
  rw [hsub] at hprof
  obtain ⟨hatt, hval⟩ := standardBrickStack_attains K (a := k) (c := k) (q := k + 2)
    (by omega) (by omega) (by omega) (by dsimp [n]; ring) hprof
  exact ⟨hatt, by rw [hval]; ring⟩

private lemma infinite_row4 (K : Type*) [Field K] {k : ℕ} (hk : 2 ≤ k) :
    AttainsLaffeyProfile K (k ^ 3 + 2 * k ^ 2 + 4 * k + 2) ∧
      Subalgebra.laffeyProfile (k ^ 3 + 2 * k ^ 2 + 4 * k + 2) = 3 * k ^ 2 + 4 * k + 2 := by
  have hlo : k ^ 3 + k ^ 2 + 3 * k + 1 ≤ k ^ 3 + 2 * k ^ 2 + 4 * k + 2 := by omega
  have hmax := (gammaOuter_nearlyBalanced_max (k := k) (n := k ^ 3 + 2 * k ^ 2 + 4 * k + 2)
    hk hlo le_rfl).2.2
  have hsub : k ^ 3 + 2 * k ^ 2 + 4 * k + 2 - (2 * k + 1) = (k + 1) * (k * (k + 1) + 1) := by
    have hadd : k ^ 3 + 2 * k ^ 2 + 4 * k + 2 = (k + 1) * (k * (k + 1) + 1) + (2 * k + 1) := by
      ring
    omega
  rw [hsub] at hmax
  obtain ⟨hatt, hval⟩ := standardBrickStack_attains K (a := k) (c := k + 1) (q := k + 1)
    (by omega) (by omega) (by omega) (by ring) hmax
  exact ⟨hatt, by rw [hval]; ring⟩

private lemma infinite_row5 (K : Type*) [Field K] {k : ℕ} (hk : 2 ≤ k) :
    AttainsLaffeyProfile K (k ^ 3 + 3 * k ^ 2 + 5 * k + 3) ∧
      Subalgebra.laffeyProfile (k ^ 3 + 3 * k ^ 2 + 5 * k + 3) = 3 * k ^ 2 + 6 * k + 3 := by
  set n := k ^ 3 + 3 * k ^ 2 + 5 * k + 3
  have hlo : (k + 1) ^ 3 - (k + 1) ^ 2 + 3 * (k + 1) - 1 ≤ n := by
    have hsplit : (k + 1) ^ 3 = (k + 1) ^ 2 + (k ^ 3 + 2 * k ^ 2 + k) := by ring
    dsimp [n]; omega
  have hhi : n ≤ (k + 1) ^ 3 + (k + 1) ^ 2 + 3 * (k + 1) + 1 := by
    have hexp : (k + 1) ^ 3 + (k + 1) ^ 2 + 3 * (k + 1) + 1 =
        k ^ 3 + 4 * k ^ 2 + 8 * k + 6 := by ring
    dsimp [n]; omega
  have hbal := (gammaOuter_balanced_max (k := k + 1) (n := n) (by omega) hlo hhi).2.2
  have hbal' : Subalgebra.laffeyExpr (k + 1) (n - (k + 1) - (k + 1)) (k + 1) =
      Subalgebra.laffeyProfile n := by
    rw [show n - (k + 1) - (k + 1) = n - 2 * (k + 1) by omega, hbal]
  have hk_q : (2 : ℚ) ≤ k := by exact_mod_cast hk
  have hkk1 : gammaOuter k (k + 1) n = (((((k : ℤ) - 1) * k * (k + 1) : ℤ) : ℚ)) := by
    rw [gammaOuter_def, betaRatio_def]
    have hn_q : (n : ℚ) = (k : ℚ) ^ 3 + 3 * k ^ 2 + 5 * k + 3 := by push_cast [n]; ring
    have hden : (k : ℚ) * (k + 1) + 1 ≠ 0 := by positivity
    rw [hn_q]; push_cast; field_simp; ring
  have hdiff : gammaOuter (k + 1) (k + 1) n - gammaOuter k (k + 1) n =
      (k : ℚ) * (k + 2) / ((k : ℚ) ^ 2 + 2 * k + 2) := by
    rw [gammaOuter_near_next_diff]
    have hn_q : (n : ℚ) = (k : ℚ) ^ 3 + 3 * k ^ 2 + 5 * k + 3 := by push_cast [n]; ring
    have hden1 : (k : ℚ) ^ 2 + k + 1 ≠ 0 := by positivity
    have hden2 : (k : ℚ) ^ 2 + 2 * k + 2 ≠ 0 := by positivity
    rw [hn_q]; field_simp; ring
  have hpos : 0 < gammaOuter (k + 1) (k + 1) n - gammaOuter k (k + 1) n := by
    rw [hdiff]; positivity
  have hlt : gammaOuter (k + 1) (k + 1) n - gammaOuter k (k + 1) n < 1 := by
    rw [hdiff, div_lt_one (by positivity)]
    linarith
  have hfl := floor_eq_of_eq_int_of_sub_in_unit hkk1 hpos hlt
  have hsum1 : k + (k + 1) < n := by dsimp [n]; nlinarith
  have hsum2 : (k + 1) + (k + 1) < n := by dsimp [n]; nlinarith
  have hprof := (laffeyExpr_eq_laffeyProfile_of_floor_eq (by omega) (by omega) hsum1
    (by omega) (by omega) hsum2 hfl.symm hbal').symm
  have hsub : n - k - (k + 1) = (k + 2) * (k * (k + 1) + 1) := by
    have hadd : n = (k + 2) * (k * (k + 1) + 1) + k + (k + 1) := by dsimp [n]; ring
    omega
  rw [hsub] at hprof
  obtain ⟨hatt, hval⟩ := standardBrickStack_attains K (a := k) (c := k + 1) (q := k + 2)
    (by omega) (by omega) (by omega) (by dsimp [n]; ring) hprof
  exact ⟨hatt, by rw [hval]; ring⟩

/-- **Theorem.**
For every integer `k ≥ 2` and every field `K`, the numerical Laffey profile `L_3(n)` is attained
by standard stacks at all five infinite matrix-dimension families:
1. `B_{k,k}^{\star k}` at `n = k^3 + 3k` with `L_3(n) = 3k^2 + 1`,
2. `B_{k,k}^{\star (k+1)}` at `n = k^3 + k^2 + 3k + 1` with `L_3(n) = 3k^2 + 2k + 1`,
3. `B_{k,k}^{\star (k+2)}` at `n = k^3 + 2k^2 + 3k + 2` with `L_3(n) = 3k^2 + 4k + 1`,
4. `B_{k,k+1}^{\star (k+1)}` at `n = k^3 + 2k^2 + 4k + 2` with `L_3(n) = 3k^2 + 4k + 2`,
5. `B_{k,k+1}^{\star (k+2)}` at `n = k^3 + 3k^2 + 5k + 3` with `L_3(n) = 3k^2 + 6k + 3`. -/
theorem thm_infinite_attainment (K : Type*) [Field K] {k : ℕ} (hk : 2 ≤ k) :
    (AttainsLaffeyProfile K (k ^ 3 + 3 * k) ∧
      Subalgebra.laffeyProfile (k ^ 3 + 3 * k) = 3 * k ^ 2 + 1) ∧
    (AttainsLaffeyProfile K (k ^ 3 + k ^ 2 + 3 * k + 1) ∧
      Subalgebra.laffeyProfile (k ^ 3 + k ^ 2 + 3 * k + 1) = 3 * k ^ 2 + 2 * k + 1) ∧
    (AttainsLaffeyProfile K (k ^ 3 + 2 * k ^ 2 + 3 * k + 2) ∧
      Subalgebra.laffeyProfile (k ^ 3 + 2 * k ^ 2 + 3 * k + 2) = 3 * k ^ 2 + 4 * k + 1) ∧
    (AttainsLaffeyProfile K (k ^ 3 + 2 * k ^ 2 + 4 * k + 2) ∧
      Subalgebra.laffeyProfile (k ^ 3 + 2 * k ^ 2 + 4 * k + 2) = 3 * k ^ 2 + 4 * k + 2) ∧
    (AttainsLaffeyProfile K (k ^ 3 + 3 * k ^ 2 + 5 * k + 3) ∧
      Subalgebra.laffeyProfile (k ^ 3 + 3 * k ^ 2 + 5 * k + 3) = 3 * k ^ 2 + 6 * k + 3) :=
  ⟨infinite_row1 K hk, infinite_row2 K hk, infinite_row3 K hk,
    infinite_row4 K hk, infinite_row5 K hk⟩

end InfiniteAttainmentFamilies

end Papers.arxiv_2605_01387

end
