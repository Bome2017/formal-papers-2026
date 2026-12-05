module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Coester, Alex Turoczy,
   "Primal-Dual Online Algorithms for the Parking Permit Problem", arXiv:2607.08262,
   https://arxiv.org/abs/2607.08262. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_08262.DeterministicAlg
public import Papers.arxiv_2607_08262.LaminarLowerBound
public import Papers.arxiv_2607_08262.LaminarReduction
public import Papers.arxiv_2607_08262.Rounding

import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fractional and Randomized Lower Bounds for the Parking Permit Problem

This module completes the formalization of Lemma 7 (`lem:randomizedlowerbound`) and Theorem 3
(`thm:randLB`) from Coester and Turoczy's *Primal-Dual Online Algorithms for the Parking Permit
Problem* (`arXiv:2607.08262`), combining the laminar reduction (`LaminarReduction.lean`), the
inductive laminar lower bound (`LaminarLowerBound.lean`), the asymptotic analysis of `S_K`
(`Recurrence.lean`), and the expectation reduction `randToFracAlg` from randomized to fractional
online algorithms. It also provides concrete non-degenerate intended-domain witnesses confirming
joint non-vacuity of the main definitions and competitiveness predicates.

## Main definitions

* `Papers.arxiv_2607_08262.randToFracAlg`: canonical expectation reduction converting any
  `ρ`-competitive randomized online algorithm `RandOnlineAlg spec` into an online fractional
  algorithm `FracOnlineAlg spec` that is `ρ`-competitive against `optInt`.

## Main results

* `Papers.arxiv_2607_08262.not_isFracCompetitiveAgainstInt_of_lt_lowerBoundSeq` and
  `Papers.arxiv_2607_08262.not_isFracCompetitive_of_lt_lowerBoundSeq`: Lemma 7
  (`lem:randomizedlowerbound`), showing no online fractional algorithm is `R`-competitive for
  `R < lowerBoundSeq K`.
* `Papers.arxiv_2607_08262.not_isRandCompetitive_of_lt_lowerBoundSeq` and
  `Papers.arxiv_2607_08262.randomized_lower_bound_theorem`: Theorem 3 (`thm:randLB`), showing
  every randomized online algorithm for `K`-permit PPP has competitive ratio at least
  `S_K = ln K + ln ln K + o(1)`.
-/

public section

namespace Papers.arxiv_2607_08262

open scoped BigOperators ENNReal
open Filter Topology

/-! ### Part 1: Randomized-to-Fractional Expectation Reduction -/

/-- Expected fractional purchase mass `𝔼[x_{k,t}] ∈ ℝ≥0∞` of permit `k` on day `t` under a
randomized online algorithm `alg` on input `σ`. -/
private noncomputable def expMass {K : ℕ} {spec : PermitSpec K} (alg : RandOnlineAlg spec)
    (σ : List Bool) (t : Fin σ.length) (k : Fin K) : ℝ≥0∞ :=
  ∑' x, alg.dist σ x * ((x t k : ℕ) : ℝ≥0∞)

private theorem pmf_tsum_map_lb {α β : Type*} (p : PMF α) (f : α → β) (g : β → ℝ≥0∞) :
    ∑' b, (PMF.map f p) b * g b = ∑' a, p a * g (f a) := by
  classical
  have h1 : ∀ b, (PMF.map f p) b * g b = ∑' a, if b = f a then p a * g b else 0 := by
    intro b
    rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun a => ?_
    split_ifs <;> simp
  simp_rw [h1]
  rw [tsum_comm]
  refine tsum_congr fun a => ?_
  rw [tsum_eq_single (f a)]
  · simp
  · intro b hb; simp [hb]

private theorem sum_tsum_ennreal {ι α : Type*} (s : Finset ι) (f : ι → α → ℝ≥0∞) :
    (∑ i ∈ s, ∑' a, f i a) = ∑' a, ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, ih, ← tsum_add]
    refine tsum_congr fun a => ?_
    rw [Finset.sum_insert hi]

private theorem expMass_eq_prefix {K : ℕ} {spec : PermitSpec K} (alg : RandOnlineAlg spec)
    (σ₁ σ₂ : List Bool) (t : Fin σ₁.length) (k : Fin K) :
    expMass alg σ₁ t k = expMass alg (σ₁ ++ σ₂) ⟨t.val, by rw [List.length_append]; omega⟩ k := by
  unfold expMass
  rw [← alg.online σ₁ σ₂]
  rw [pmf_tsum_map_lb (alg.dist (σ₁ ++ σ₂)) (restrictSchedule σ₁ σ₂)
    (fun y => ((y t k : ℕ) : ℝ≥0∞))]
  simp only [restrictSchedule_apply]

private theorem cost_mul_expMass_le {K : ℕ} {spec : PermitSpec K} (alg : RandOnlineAlg spec)
    (σ : List Bool) (t : Fin σ.length) (k : Fin K) :
    ENNReal.ofReal (spec.cost k) * expMass alg σ t k ≤ alg.expectedCost σ := by
  unfold expMass
  rw [RandOnlineAlg.expectedCost_eq, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun x => ?_
  have hmul : ENNReal.ofReal (spec.cost k) * (alg.dist σ x * ((x t k : ℕ) : ℝ≥0∞)) =
      alg.dist σ x * (ENNReal.ofReal (spec.cost k) * ((x t k : ℕ) : ℝ≥0∞)) := by ring
  rw [hmul]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  have hcast : ((x t k : ℕ) : ℝ≥0∞) = ENNReal.ofReal (x t k : ℝ) := by
    simp [ENNReal.ofReal_natCast]
  rw [hcast, ← ENNReal.ofReal_mul (le_of_lt (spec.cost_pos k))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integralCost_eq]
  have h1 : spec.cost k * (x t k : ℝ) ≤ ∑ j : Fin K, spec.cost j * (x t j : ℝ) :=
    Finset.single_le_sum (fun j _ => mul_nonneg (le_of_lt (spec.cost_pos j)) (Nat.cast_nonneg _))
      (Finset.mem_univ k)
  have h2 : (∑ j : Fin K, spec.cost j * (x t j : ℝ)) ≤
      ∑ s : Fin σ.length, ∑ j : Fin K, spec.cost j * (x s j : ℝ) :=
    Finset.single_le_sum
      (fun s _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (le_of_lt (spec.cost_pos j)) (Nat.cast_nonneg _))
      (Finset.mem_univ t)
  exact le_trans h1 h2

private theorem expMass_ne_top {K : ℕ} {spec : PermitSpec K} (alg : RandOnlineAlg spec)
    {ρ : ℝ} (hcomp : alg.IsCompetitive ρ) (σ : List Bool) (t : Fin σ.length) (k : Fin K) :
    expMass alg σ t k ≠ ⊤ := by
  have h1 := cost_mul_expMass_le alg σ t k
  have h2 := (RandOnlineAlg.isCompetitive_iff alg ρ).mp hcomp σ
  have hlt : ENNReal.ofReal (spec.cost k) * expMass alg σ t k < ⊤ :=
    lt_of_le_of_lt (le_trans h1 h2) ENNReal.ofReal_lt_top
  intro htop
  rw [htop] at hlt
  have hc0 : ENNReal.ofReal (spec.cost k) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]
    linarith [spec.cost_pos k]
  rw [ENNReal.mul_top hc0] at hlt
  exact lt_irrefl ⊤ hlt

/-- Canonical expectation reduction converting any `ρ`-competitive randomized online algorithm into
an online fractional algorithm with `x_{k,t} = 𝔼[X_{k,t}]`. -/
noncomputable def randToFracAlg {K : ℕ} {spec : PermitSpec K} (alg : RandOnlineAlg spec)
    {ρ : ℝ} (hcomp : alg.IsCompetitive ρ) : FracOnlineAlg spec where
  sol σ t k := (expMass alg σ t k).toReal
  feasible σ := by
    rw [isFracFeasible_iff]
    refine ⟨fun t k => ENNReal.toReal_nonneg, fun t => ?_⟩
    cases ht : σ[t]
    · rw [rainVal_false]
      exact dayCoverage_nonneg spec (fun _ _ => ENNReal.toReal_nonneg) t
    · rw [rainVal_true, dayCoverage_eq]
      let E : ℝ≥0∞ := ∑ k : Fin K, ∑ s : Fin σ.length,
        if covers spec k s.val t.val then expMass alg σ s k else 0
      have hterm_ne : ∀ (k : Fin K) (s : Fin σ.length),
          (if covers spec k s.val t.val then expMass alg σ s k else 0) ≠ ⊤ := fun k s => by
        split_ifs
        · exact expMass_ne_top alg hcomp σ s k
        · exact ENNReal.zero_ne_top
      have hinner_ne : ∀ k : Fin K,
          (∑ s : Fin σ.length,
            if covers spec k s.val t.val then expMass alg σ s k else 0) ≠ ⊤ :=
        fun k => ENNReal.sum_ne_top.mpr fun s _ => hterm_ne k s
      have hE_ne : E ≠ ⊤ := ENNReal.sum_ne_top.mpr fun k _ => hinner_ne k
      have hE_toReal : E.toReal =
          ∑ k : Fin K, permitCoverage spec (fun s j => (expMass alg σ s j).toReal) k t := by
        dsimp only [E]
        rw [ENNReal.toReal_sum (fun k _ => hinner_ne k)]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [permitCoverage_eq, ENNReal.toReal_sum (fun s _ => hterm_ne k s)]
        refine Finset.sum_congr rfl fun s _ => ?_
        split_ifs
        · rfl
        · simp
      have h1_le_E : (1 : ℝ≥0∞) ≤ E := by
        have hE_eq : E = ∑' x, alg.dist σ x *
            (∑ k : Fin K, ∑ s : Fin σ.length,
              if covers spec k s.val t.val then ((x s k : ℕ) : ℝ≥0∞) else 0) := by
          dsimp only [E, expMass]
          have h1 : ∀ k : Fin K,
              (∑ s : Fin σ.length, if covers spec k s.val t.val then
                ∑' x, alg.dist σ x * ((x s k : ℕ) : ℝ≥0∞) else 0) =
              ∑' x, ∑ s : Fin σ.length, if covers spec k s.val t.val then
                alg.dist σ x * ((x s k : ℕ) : ℝ≥0∞) else 0 := by
            intro k
            rw [← sum_tsum_ennreal]
            refine Finset.sum_congr rfl fun s _ => ?_
            split_ifs
            · rfl
            · simp
          simp_rw [h1]
          rw [sum_tsum_ennreal]
          refine tsum_congr fun x => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          split_ifs <;> simp
        rw [hE_eq, ← (alg.dist σ).tsum_coe]
        refine tsum_le_tsum fun x => ?_
        by_cases hx0 : alg.dist σ x = 0
        · simp [hx0]
        · have hx_supp : x ∈ (alg.dist σ).support := (PMF.mem_support_iff _ _).mpr hx0
          have hx_feas := (isIntegralFeasible_iff spec σ x).mp (alg.feasible σ x hx_supp) t ht
          rcases hx_feas with ⟨k₀, s₀, hcov₀, hpos₀⟩
          have h1_le_inner : (1 : ℝ≥0∞) ≤
              ∑ k : Fin K, ∑ s : Fin σ.length,
                if covers spec k s.val t.val then ((x s k : ℕ) : ℝ≥0∞) else 0 := by
            have ha : (1 : ℝ≥0∞) ≤ ((x s₀ k₀ : ℕ) : ℝ≥0∞) := by exact_mod_cast hpos₀
            have hb : ((x s₀ k₀ : ℕ) : ℝ≥0∞) ≤
                ∑ s : Fin σ.length,
                  if covers spec k₀ s.val t.val then ((x s k₀ : ℕ) : ℝ≥0∞) else 0 := by
              have hle := Finset.single_le_sum
                (f := fun s : Fin σ.length =>
                  if covers spec k₀ s.val t.val then ((x s k₀ : ℕ) : ℝ≥0∞) else 0)
                (fun _ _ => zero_le) (Finset.mem_univ s₀)
              simpa [hcov₀] using hle
            have hc := Finset.single_le_sum
              (f := fun k : Fin K =>
                ∑ s : Fin σ.length, if covers spec k s.val t.val then ((x s k : ℕ) : ℝ≥0∞) else 0)
              (fun _ _ => zero_le) (Finset.mem_univ k₀)
            exact le_trans ha (le_trans hb hc)
          calc alg.dist σ x = alg.dist σ x * 1 := (mul_one _).symm
            _ ≤ _ := mul_le_mul_of_nonneg_left h1_le_inner zero_le
      rw [← hE_toReal]
      have hmono := ENNReal.toReal_mono hE_ne h1_le_E
      simpa using hmono
  monotone σ₁ σ₂ t k :=
    le_of_eq (congr_arg ENNReal.toReal (expMass_eq_prefix alg σ₁ σ₂ t k))

/-- Exact cost identity: the fractional cost of `randToFracAlg` equals `𝔼[alg(σ)]`. -/
theorem randToFracAlg_cost_eq {K : ℕ} {spec : PermitSpec K} (alg : RandOnlineAlg spec)
    {ρ : ℝ} (hcomp : alg.IsCompetitive ρ) (σ : List Bool) :
    ENNReal.ofReal ((randToFracAlg alg hcomp).cost σ) = alg.expectedCost σ := by
  rw [FracOnlineAlg.cost_eq, fracCost_eq, RandOnlineAlg.expectedCost_eq]
  have h1 : ENNReal.ofReal (∑ t : Fin σ.length, ∑ k : Fin K,
        spec.cost k * (expMass alg σ t k).toReal) =
      ∑ t : Fin σ.length, ∑ k : Fin K,
        ENNReal.ofReal (spec.cost k) * expMass alg σ t k := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun t _ => Finset.sum_nonneg fun k _ =>
      mul_nonneg (le_of_lt (spec.cost_pos k)) ENNReal.toReal_nonneg)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _ =>
      mul_nonneg (le_of_lt (spec.cost_pos k)) ENNReal.toReal_nonneg)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ENNReal.ofReal_mul (le_of_lt (spec.cost_pos k)),
      ENNReal.ofReal_toReal (expMass_ne_top alg hcomp σ t k)]
  dsimp only [randToFracAlg]
  rw [h1]
  unfold expMass
  simp_rw [← ENNReal.tsum_mul_left, sum_tsum_ennreal]
  refine tsum_congr fun x => ?_
  have hcost_x : ENNReal.ofReal (integralCost spec x) =
      ∑ t : Fin σ.length, ∑ k : Fin K, ENNReal.ofReal (spec.cost k) * ((x t k : ℕ) : ℝ≥0∞) := by
    rw [integralCost_eq, ENNReal.ofReal_sum_of_nonneg (fun t _ => Finset.sum_nonneg fun k _ =>
      mul_nonneg (le_of_lt (spec.cost_pos k)) (Nat.cast_nonneg _))]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _ =>
      mul_nonneg (le_of_lt (spec.cost_pos k)) (Nat.cast_nonneg _))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ENNReal.ofReal_mul (le_of_lt (spec.cost_pos k)), ENNReal.ofReal_natCast]
  rw [hcost_x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- Every `ρ`-competitive randomized online algorithm induces a `ρ`-competitive fractional online
algorithm against `optInt` (for `K ≥ 1`, `ρ ≥ 0`). -/
theorem randToFracAlg_isCompetitiveAgainstInt {K : ℕ} (hK : 0 < K) {spec : PermitSpec K}
    (alg : RandOnlineAlg spec) {ρ : ℝ} (hρ : 0 ≤ ρ) (hcomp : alg.IsCompetitive ρ) :
    (randToFracAlg alg hcomp).IsCompetitiveAgainstInt ρ := by
  rw [FracOnlineAlg.isCompetitiveAgainstInt_iff]
  intro σ
  have h1 := (RandOnlineAlg.isCompetitive_iff alg ρ).mp hcomp σ
  rw [← randToFracAlg_cost_eq alg hcomp σ] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hρ (optInt_nonneg hK spec σ))).mp h1

/-- Randomized competitiveness implies fractional competitiveness against `optInt`. -/
theorem isFracCompetitiveAgainstInt_of_isRandCompetitive {K : ℕ} (hK : 0 < K) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (h : IsRandCompetitive K ρ) : IsFracCompetitiveAgainstInt K ρ := by
  rw [isRandCompetitive_iff] at h
  rw [isFracCompetitiveAgainstInt_iff]
  intro spec
  rcases h spec with ⟨alg, halg⟩
  exact ⟨randToFracAlg alg halg, randToFracAlg_isCompetitiveAgainstInt hK alg hρ halg⟩

/-! ### Part 2: Lemma 7 (`lem:randomizedlowerbound`) and Theorem 3 (`thm:randLB`) -/

/-- Lemma 7 (`lem:randomizedlowerbound`, stronger form against `optInt`): for every `K ≥ 1` and
every `R < lowerBoundSeq K`, no fractional online algorithm is `R`-competitive against `optInt`. -/
theorem not_isFracCompetitiveAgainstInt_of_lt_lowerBoundSeq {K : ℕ} (hK : 1 ≤ K) {R : ℝ}
    (hR : R < lowerBoundSeq K) : ¬ IsFracCompetitiveAgainstInt K R := by
  intro hcomp
  have hRpos_nn : 0 ≤ max R 0 := le_max_right R 0
  have hRpos_lt : max R 0 < lowerBoundSeq K :=
    max_lt hR (lt_of_lt_of_le one_pos (one_le_lowerBoundSeq hK))
  have hcomp_pos : IsFracCompetitiveAgainstInt K (max R 0) := by
    rw [isFracCompetitiveAgainstInt_iff] at hcomp ⊢
    intro spec
    rcases hcomp spec with ⟨alg, halg⟩
    refine ⟨alg, (FracOnlineAlg.isCompetitiveAgainstInt_iff alg _).mpr fun σ =>
      le_trans ((FracOnlineAlg.isCompetitiveAgainstInt_iff alg R).mp halg σ) ?_⟩
    exact mul_le_mul_of_nonneg_right (le_max_left R 0) (optInt_nonneg (by omega) spec σ)
  have hlam := isLaminarFracCompetitiveAgainstInt_of_isFracCompetitiveAgainstInt hRpos_nn hcomp_pos
  rw [isLaminarFracCompetitiveAgainstInt_iff] at hlam
  obtain ⟨spec, _, _, _, hbad⟩ := not_isLaminarFracCompetitiveAgainstInt_of_lt hK hRpos_lt
  rcases hlam spec with ⟨alg, halg⟩
  rcases hbad alg with ⟨σ, _, _, hgt⟩
  exact not_le_of_gt hgt ((LaminarFracOnlineAlg.isCompetitiveAgainstInt_iff alg _).mp halg σ)

/-- Lemma 7 (`lem:randomizedlowerbound`): for every `K ≥ 1` and every `R < lowerBoundSeq K`, no
online fractional algorithm for `K`-permit PPP is `R`-competitive. -/
theorem not_isFracCompetitive_of_lt_lowerBoundSeq {K : ℕ} (hK : 1 ≤ K) {R : ℝ}
    (hR : R < lowerBoundSeq K) : ¬ IsFracCompetitive K R := by
  intro hcomp
  have hRpos_nn : 0 ≤ max R 0 := le_max_right R 0
  have hRpos_lt : max R 0 < lowerBoundSeq K :=
    max_lt hR (lt_of_lt_of_le one_pos (one_le_lowerBoundSeq hK))
  have hcomp_pos : IsFracCompetitive K (max R 0) := by
    rw [isFracCompetitive_iff] at hcomp ⊢
    intro spec
    rcases hcomp spec with ⟨alg, halg⟩
    refine ⟨alg, (FracOnlineAlg.isCompetitive_iff alg _).mpr fun σ =>
      le_trans ((FracOnlineAlg.isCompetitive_iff alg R).mp halg σ) ?_⟩
    exact mul_le_mul_of_nonneg_right (le_max_left R 0) (optFrac_nonneg (by omega) spec σ)
  have hagainst : IsFracCompetitiveAgainstInt K (max R 0) := by
    rw [isFracCompetitive_iff] at hcomp_pos
    rw [isFracCompetitiveAgainstInt_iff]
    intro spec
    rcases hcomp_pos spec with ⟨alg, halg⟩
    exact ⟨alg, halg.againstInt (by omega) hRpos_nn⟩
  exact not_isFracCompetitiveAgainstInt_of_lt_lowerBoundSeq hK hRpos_lt hagainst

/-- Positive phrasing of Lemma 7 (`lem:randomizedlowerbound`): every `ρ`-competitive online
fractional algorithm for `K`-permit PPP (`K ≥ 1`) satisfies `S_K ≤ ρ`. -/
theorem lowerBoundSeq_le_of_isFracCompetitive {K : ℕ} (hK : 1 ≤ K) {ρ : ℝ}
    (h : IsFracCompetitive K ρ) : lowerBoundSeq K ≤ ρ :=
  le_of_not_gt fun hlt => not_isFracCompetitive_of_lt_lowerBoundSeq hK hlt h

/-- Theorem 3 (`thm:randLB`, refutation form): for every `K ≥ 1` and every `R < lowerBoundSeq K`,
no randomized online algorithm for `K`-permit PPP is `R`-competitive. -/
theorem not_isRandCompetitive_of_lt_lowerBoundSeq {K : ℕ} (hK : 1 ≤ K) {R : ℝ}
    (hR : R < lowerBoundSeq K) : ¬ IsRandCompetitive K R := by
  intro hcomp
  have hRpos_nn : 0 ≤ max R 0 := le_max_right R 0
  have hRpos_lt : max R 0 < lowerBoundSeq K :=
    max_lt hR (lt_of_lt_of_le one_pos (one_le_lowerBoundSeq hK))
  have hcomp_pos : IsRandCompetitive K (max R 0) := by
    rw [isRandCompetitive_iff] at hcomp ⊢
    intro spec
    rcases hcomp spec with ⟨alg, halg⟩
    refine ⟨alg, (RandOnlineAlg.isCompetitive_iff alg _).mpr fun σ =>
      le_trans ((RandOnlineAlg.isCompetitive_iff alg R).mp halg σ) ?_⟩
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left R 0) (optInt_nonneg (by omega) spec σ))
  exact not_isFracCompetitiveAgainstInt_of_lt_lowerBoundSeq hK hRpos_lt
    (isFracCompetitiveAgainstInt_of_isRandCompetitive (by omega) hRpos_nn hcomp_pos)

/-- Theorem 3 (`thm:randLB`, lower-bound inequality): every `ρ`-competitive randomized online
algorithm for `K`-permit PPP (`K ≥ 1`) satisfies `S_K ≤ ρ`. -/
theorem lowerBoundSeq_le_of_isRandCompetitive {K : ℕ} (hK : 1 ≤ K) {ρ : ℝ}
    (h : IsRandCompetitive K ρ) : lowerBoundSeq K ≤ ρ :=
  le_of_not_gt fun hlt => not_isRandCompetitive_of_lt_lowerBoundSeq hK hlt h

/-- Theorem 3 (`thm:randLB`, complete statement): for every `K ≥ 1`, any randomized online
algorithm for the `K`-permit Parking Permit Problem has competitive ratio at least `S_K`, where
`S_1 = 1`, `S_{K+1} = S_K + S_K / (exp(S_K) - 1)`, and `S_K = ln K + ln ln K + o(1)` as `K → ∞`. -/
theorem randomized_lower_bound_theorem :
    lowerBoundSeq 1 = 1 ∧
    (∀ K : ℕ, 1 ≤ K →
      lowerBoundSeq (K + 1) =
        lowerBoundSeq K + lowerBoundSeq K / (Real.exp (lowerBoundSeq K) - 1)) ∧
    Tendsto (fun K : ℕ => lowerBoundSeq K - (Real.log (K : ℝ) + Real.log (Real.log (K : ℝ))))
      atTop (𝓝 0) ∧
    (∀ K : ℕ, 1 ≤ K → ∀ ρ : ℝ, IsRandCompetitive K ρ → lowerBoundSeq K ≤ ρ) :=
  ⟨lowerBoundSeq_one, fun _ hK => lowerBoundSeq_succ hK, tendsto_lowerBoundSeq_sub,
    fun _ hK _ h => lowerBoundSeq_le_of_isRandCompetitive hK h⟩

/-! ### Part 3: Concrete Non-Degenerate Intended-Domain Witnesses -/

/-- Concrete non-degenerate `2`-permit laminar catalog (`D = (1, 4)`, `C = (1, 3)`):
strictly increasing durations and costs on a non-subsingleton index set `Fin 2`. -/
private def exampleLaminarSpec2 : LaminarPermitSpec 2 where
  duration k := if k.val = 0 then 1 else 4
  cost k := if k.val = 0 then 1 else 3
  duration_pos k := by fin_cases k <;> norm_num
  cost_pos k := by fin_cases k <;> norm_num
  dvd_succ k hk := by
    have hk0 : k.val = 0 := by omega
    simp [hk0]

/-- Joint non-vacuity witness: on the concrete non-degenerate `2`-permit catalog (`D = (1, 4)`,
`C = (1, 3)`) and multi-day rain sequence `[true, false, true, true, false, true]`, all three
online algorithm classes (`DetOnlineAlg`, `FracOnlineAlg`, `RandOnlineAlg`) are jointly inhabited
with non-trivial strictly positive optimum and finite competitive ratios. -/
example :
    ∃ (spec : LaminarPermitSpec 2) (σ : List Bool),
      spec.duration ⟨0, by omega⟩ < spec.duration ⟨1, by omega⟩ ∧
      spec.cost ⟨0, by omega⟩ < spec.cost ⟨1, by omega⟩ ∧
      1 ≤ optFrac spec.toPermitSpec σ ∧
      optInt spec.toPermitSpec σ ≤ 4 ∧
      (detPrimalDualAlg (by omega : 1 ≤ 2) spec.toPermitSpec).IsCompetitive 2 ∧
      (fracPrimalDualAlg (by omega : 2 ≤ 2) spec.toPermitSpec).IsCompetitive
        (fracCompetitiveBound 2) ∧
      (randPrimalDualAlg (by omega : 2 ≤ 2) spec.toPermitSpec).IsCompetitive
        (fracCompetitiveBound 2) := by
  refine ⟨exampleLaminarSpec2, [true, false, true, true, false, true],
    by norm_num [exampleLaminarSpec2], by norm_num [exampleLaminarSpec2], ?_, ?_,
    detPrimalDualAlg_isCompetitive (by omega) exampleLaminarSpec2.toPermitSpec,
    fracPrimalDualAlg_isCompetitive (by omega) exampleLaminarSpec2.toPermitSpec,
    randPrimalDualAlg_isCompetitive (by omega) exampleLaminarSpec2.toPermitSpec⟩
  · exact le_optFrac_of_rainy (by omega) exampleLaminarSpec2.toPermitSpec
      (σ := [true, false, true, true, false, true]) (t₀ := ⟨0, by simp⟩) rfl (c := 1)
      (fun k => by fin_cases k <;> norm_num [exampleLaminarSpec2])
  · let σ : List Bool := [true, false, true, true, false, true]
    let x : Fin σ.length → Fin 2 → ℕ := fun t k =>
      if t.val = 0 ∧ k.val = 1 then 1
      else if t.val = 5 ∧ k.val = 0 then 1
      else 0
    have hfeas : IsIntegralFeasible exampleLaminarSpec2.toPermitSpec σ x := by
      rw [isIntegralFeasible_iff]
      intro t ht
      fin_cases t
      · exact ⟨⟨1, by omega⟩, ⟨0, by simp [σ]⟩, by simp [covers_iff, exampleLaminarSpec2],
          by simp [x]⟩
      · simp [σ] at ht
      · exact ⟨⟨1, by omega⟩, ⟨0, by simp [σ]⟩, by simp [covers_iff, exampleLaminarSpec2],
          by simp [x]⟩
      · exact ⟨⟨1, by omega⟩, ⟨0, by simp [σ]⟩, by simp [covers_iff, exampleLaminarSpec2],
          by simp [x]⟩
      · simp [σ] at ht
      · exact ⟨⟨0, by omega⟩, ⟨5, by simp [σ]⟩, by simp [covers_iff, exampleLaminarSpec2],
          by simp [x]⟩
    have hcost : integralCost exampleLaminarSpec2.toPermitSpec x = 4 := by
      rw [integralCost_eq]
      simp [σ, Fin.sum_univ_six, Fin.sum_univ_two, exampleLaminarSpec2, x]
      norm_num
    rw [← hcost]
    exact optInt_le_of_feasible exampleLaminarSpec2.toPermitSpec hfeas

end Papers.arxiv_2607_08262
