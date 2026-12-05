module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Eichelsbacher, "Stein Solution
   Factors via Mills Ratios: Affine Birth Rates and Symmetric Potential Distributions",
   arXiv:2609.25380 (v1), https://arxiv.org/abs/2609.25380. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25380.BinomialStructure

/-!
# Binomial Stein Solution Factors, Röllin Comparison, and Ehm Increment Bounds

Formalization under standard Lean axioms of the coarse and refined binomial Stein solution factors,
comparison with Röllin's factor, odd-trial correction vanishing at `p = 1 / 2`, and Ehm's binomial
first-increment bounds from Peter Eichelsbacher, *Stein Solution Factors via Mills Ratios: Affine
Birth Rates and Symmetric Potential Distributions* (`arXiv:2609.25380v1`), re-exporting
`Papers.«arxiv-2609.25380».BinomialStructure`.

## Main declarations

* `Papers.«arxiv-2609.25380».binomialRefinedCorrection`,
  `Papers.«arxiv-2609.25380».binomialSteinFactor_le_refined`,
  `Papers.«arxiv-2609.25380».binomialSteinFactor_le_coarse`,
  `Papers.«arxiv-2609.25380».binomial_coarse_le_rollin`,
  `Papers.«arxiv-2609.25380».binomialRefinedCorrection_half_of_odd`: refined lattice correction,
  refined and coarse binomial solution factors, comparison with Röllin's constant (`eq:Rollin`),
  and vanishing of the correction at `p = 1 / 2` for odd `n ≥ 2`.
* `Papers.«arxiv-2609.25380».binomial_increment_eq`,
  `Papers.«arxiv-2609.25380».binomial_increment_le`,
  `Papers.«arxiv-2609.25380».binomial_uniform_increment_le`,
  `Papers.«arxiv-2609.25380».binomial_increment_sup_le`: exact pointwise first-increment supremum,
  pointwise and uniform Ehm binomial increment bounds, and global increment supremum bound.

## Source correspondence

Formalizes Corollary `cor:binomial` (`\label{eq:bin-coarse}`, `\label{eq:bin-kappa}`,
`\label{eq:bin-refined}`) and its surrounding remarks (including `\label{eq:Rollin}`) in Section 5
(`\label{sec:binomial}`), together with the binomial specialization of Remark `rem:three-increments`
in `MillsBirthDeath_Symmetric.tex`.

-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped unitInterval

namespace Papers.arxiv_2609_25380

/-! ### 4. Coarse and Refined Binomial Solution Factors and First-Increment Bounds -/

section SolutionFactorsAndIncrements

/-- Refined lattice correction `κ_{n,p}^{Bin}` for `n ≥ 2` and `p ∈ (0, 1)`. -/
def binomialRefinedCorrection (n : ℕ) (p : ℝ) : ℝ :=
  sInf ((fun k : ℕ ↦
      ((k : ℝ) - ((n : ℝ) + 1) * min p (1 - p)) ^ 2 +
        (min p (1 - p) * max p (1 - p) * (((n : ℝ) + 1) - 2 * (k : ℝ)) /
          (max p (1 - p) * (k : ℝ) + min p (1 - p) * ((n : ℝ) - (k : ℝ) + 1))) ^ 2) ''
    {k : ℕ | 1 ≤ k ∧ k ≤ n - 1})

/-- Definitional equation for `binomialRefinedCorrection`. -/
theorem binomialRefinedCorrection_def (n : ℕ) (p : ℝ) :
    binomialRefinedCorrection n p =
      sInf ((fun k : ℕ ↦
          ((k : ℝ) - ((n : ℝ) + 1) * min p (1 - p)) ^ 2 +
            (min p (1 - p) * max p (1 - p) * (((n : ℝ) + 1) - 2 * (k : ℝ)) /
              (max p (1 - p) * (k : ℝ) + min p (1 - p) * ((n : ℝ) - (k : ℝ) + 1))) ^ 2) ''
        {k : ℕ | 1 ≤ k ∧ k ≤ n - 1}) := rfl

/-- Pointwise evaluation of `binomialRefinedCorrection n p`. -/
@[simp, grind =] theorem binomialRefinedCorrection_apply (n : ℕ) (p : ℝ) :
    binomialRefinedCorrection n p =
      sInf ((fun k : ℕ ↦
          ((k : ℝ) - ((n : ℝ) + 1) * min p (1 - p)) ^ 2 +
            (min p (1 - p) * max p (1 - p) * (((n : ℝ) + 1) - 2 * (k : ℝ)) /
              (max p (1 - p) * (k : ℝ) + min p (1 - p) * ((n : ℝ) - (k : ℝ) + 1))) ^ 2) ''
        {k : ℕ | 1 ≤ k ∧ k ≤ n - 1}) := rfl

private lemma binomialRefinedCorrection_nonneg (n : ℕ) (p : ℝ) :
    0 ≤ binomialRefinedCorrection n p := by
  rw [binomialRefinedCorrection_apply]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨_, -, rfl⟩
  positivity

private lemma binomialRefinedCorrection_le {n k : ℕ} (p : ℝ) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    binomialRefinedCorrection n p ≤
      ((k : ℝ) - ((n : ℝ) + 1) * min p (1 - p)) ^ 2 +
        (min p (1 - p) * max p (1 - p) * (((n : ℝ) + 1) - 2 * (k : ℝ)) /
          (max p (1 - p) * (k : ℝ) + min p (1 - p) * ((n : ℝ) - (k : ℝ) + 1))) ^ 2 := by
  rw [binomialRefinedCorrection_apply]
  refine csInf_le ⟨0, ?_⟩ ⟨k, ⟨hk1, hkn⟩, rfl⟩
  rintro _ ⟨j, -, rfl⟩; positivity

private lemma binomialRefinedCorrection_one_sub (n : ℕ) (p : ℝ) :
    binomialRefinedCorrection n (1 - p) = binomialRefinedCorrection n p := by
  simp only [binomialRefinedCorrection_apply, sub_sub_cancel, min_comm, max_comm]

private lemma binomialSteinFactor_symm (n : ℕ) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    binomialSteinFactor n p = binomialSteinFactor n (unitInterval.symm p) := by
  set q : unitInterval := unitInterval.symm p
  have hq0 : 0 < (q : ℝ) := by rw [unitInterval.coe_symm_eq]; exact sub_pos.mpr hp1
  have hq1 : (q : ℝ) < 1 := by rw [unitInterval.coe_symm_eq]; exact sub_lt_self 1 hp0
  rw [binomialSteinFactor_eq_iSup_envelope n hp0 hp1,
    binomialSteinFactor_eq_iSup_envelope n hq0 hq1]
  congr 1; ext x
  simp only [Set.mem_image, Set.mem_univ, true_and]
  constructor
  · rintro ⟨⟨k, hk1, hkn⟩, rfl⟩
    exact ⟨⟨n - k + 1, by omega, by omega⟩, (binomialEnvelope_symm hp0 hp1 hk1 hkn).symm⟩
  · rintro ⟨⟨k, hk1, hkn⟩, rfl⟩
    refine ⟨⟨n - k + 1, by omega, by omega⟩, ?_⟩
    have hsymm := binomialEnvelope_symm hq0 hq1 hk1 hkn
    rw [unitInterval.symm_symm] at hsymm
    exact hsymm.symm

private lemma binomialSteinFactor_le_refined_of_le {n : ℕ} (hn : 2 ≤ n) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hpq : (p : ℝ) ≤ 1 - (p : ℝ)) :
    binomialSteinFactor n p ≤
      1 / √(2 * ((n : ℝ) + 1) * (p : ℝ) * (1 - (p : ℝ)) +
        binomialRefinedCorrection n (p : ℝ)) := by
  have hp1 : (p : ℝ) < 1 := by linarith
  have := binomialBirthDeathDetailedBalance n hp0 hp1
  let s : ℝ := (p : ℝ)
  let t : ℝ := 1 - (p : ℝ)
  have hs_pos : 0 < s := hp0
  have ht_pos : 0 < t := sub_pos.mpr hp1
  obtain ⟨k, hk1, hkn1, hmax_k⟩ := exists_interior_max_binomialEnvelope hn hp0 hpq
  have hkn : k ≤ n := by omega
  have hfactor_eq : binomialSteinFactor n p = binomialEnvelope n p k := by
    rw [binomialSteinFactor_eq_iSup_envelope n hp0 hp1]
    have hne : ((fun j : {j : ℕ // 1 ≤ j ∧ j ≤ n} ↦
        binomialEnvelope n p j.1) '' Set.univ).Nonempty :=
      ⟨binomialEnvelope n p k, ⟨⟨k, hk1, hkn⟩, Set.mem_univ _, rfl⟩⟩
    refine le_antisymm (csSup_le hne fun _ ⟨⟨j, hj1, _⟩, _, hj⟩ ↦ hj ▸ hmax_k j hj1) ?_
    exact le_csSup ⟨binomialEnvelope n p k, fun _ ⟨⟨j, hj1, _⟩, _, hj⟩ ↦ hj ▸ hmax_k j hj1⟩
      ⟨⟨k, hk1, hkn⟩, Set.mem_univ _, rfl⟩
  let c₀ : ℝ := s / t
  let a : ℝ := c₀ * (n : ℝ)
  let ρ : ℝ := -c₀
  have hc₀_pos : 0 < c₀ := div_pos hs_pos ht_pos
  have ha_pos : 0 < a := mul_pos hc₀_pos (Nat.cast_pos.mpr (by omega))
  have hρ1 : ρ < 1 := by dsimp only [ρ]; linarith
  have haρ : ρ ≤ a := by linarith
  have hb : ∀ j : ℕ, binomialWeights n p (j + 1) ≠ 0 →
      binomialUnitBirth n p j = a + ρ * (j : ℝ) := by
    intro j hj1
    have hj_le : j ≤ n := by have := (binomialWeights_ne_zero_iff hp0 hp1).mp hj1; omega
    rw [binomialUnitBirth_of_le p hj_le]
    dsimp only [a, ρ, c₀, s, t]; ring
  have hbk : 0 < binomialUnitBirth n p k := by
    rw [binomialUnitBirth_of_le p hkn]
    have hlt : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr (by omega)
    exact mul_pos hc₀_pos (by linarith)
  have hsucc : birthDeathEnvelope (binomialWeights n p) (k + 1) ≤
      birthDeathEnvelope (binomialWeights n p) k := by
    have h1 := hmax_k (k + 1) (by omega)
    rw [binomialEnvelope_apply, binomialEnvelope_apply] at h1
    exact (div_le_div_iff_of_pos_right ht_pos).mp h1
  have hpred : 2 ≤ k → birthDeathEnvelope (binomialWeights n p) (k - 1) ≤
      birthDeathEnvelope (binomialWeights n p) k := by
    intro hk2
    have h1 := hmax_k (k - 1) (by omega)
    rw [binomialEnvelope_apply, binomialEnvelope_apply] at h1
    exact (div_le_div_iff_of_pos_right ht_pos).mp h1
  have href := birthDeathEnvelope_le_refined_affine_of_local_max
    (b := binomialUnitBirth n p) ha_pos hρ1 haρ hb hk1
    (binomialWeights_pos hp0 hp1 hkn).ne' hbk hsucc hpred
  set U : ℝ :=
    2 * (a - ρ) + ((1 - ρ) * (k : ℝ) - (a - ρ)) ^ 2 +
      ((a - ρ + 2 * ρ * (k : ℝ)) / (a - ρ + (1 + ρ) * (k : ℝ))) ^ 2
  have hden1_pos : 0 < t * (k : ℝ) + s * ((n : ℝ) - (k : ℝ) + 1) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hle : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn
    positivity
  have hden2_eq : a - ρ + (1 + ρ) * (k : ℝ) =
      (t * (k : ℝ) + s * ((n : ℝ) - (k : ℝ) + 1)) / t := by
    dsimp only [a, ρ, c₀]
    field_simp [ht_pos.ne']
    ring
  have ht2U :
      t ^ 2 * U =
        2 * ((n : ℝ) + 1) * s * t + ((k : ℝ) - ((n : ℝ) + 1) * s) ^ 2 +
          (s * t * (((n : ℝ) + 1) - 2 * (k : ℝ)) /
            (t * (k : ℝ) + s * ((n : ℝ) - (k : ℝ) + 1))) ^ 2 := by
    have ht_ne : t ≠ 0 := ht_pos.ne'
    have h1_ne : t * (k : ℝ) + s * ((n : ℝ) - (k : ℝ) + 1) ≠ 0 := hden1_pos.ne'
    have hts : t = 1 - s := rfl
    dsimp only [U]
    rw [hden2_eq]
    dsimp only [a, ρ, c₀]
    field_simp
    rw [hts]
    ring
  have hkap_le := binomialRefinedCorrection_le (n := n) (p : ℝ) hk1 hkn1
  rw [min_eq_left hpq, max_eq_right hpq] at hkap_le
  set V : ℝ := 2 * ((n : ℝ) + 1) * s * t + binomialRefinedCorrection n (p : ℝ)
  have hV_le : V ≤ t ^ 2 * U := by dsimp only [V]; linarith
  have hV_pos : 0 < V := by
    have hkap_nn : 0 ≤ binomialRefinedCorrection n (p : ℝ) :=
      binomialRefinedCorrection_nonneg n (p : ℝ)
    dsimp only [V]; positivity
  have hsqrt_le : √V ≤ t * √U := by
    calc
      √V ≤ √(t ^ 2 * U) := Real.sqrt_le_sqrt hV_le
      _ = √(t ^ 2) * √U := Real.sqrt_mul (sq_nonneg t) U
      _ = t * √U := by rw [Real.sqrt_sq ht_pos.le]
  rw [hfactor_eq, binomialEnvelope_apply]
  calc
    birthDeathEnvelope (binomialWeights n p) k / t
      ≤ (1 / √U) / t := div_le_div_of_nonneg_right href.2 ht_pos.le
    _ = 1 / (t * √U) := by rw [div_div, mul_comm]
    _ ≤ 1 / √V := one_div_le_one_div_of_le (Real.sqrt_pos.mpr hV_pos) hsqrt_le

/-- Refined binomial Stein solution factor bound for `n ≥ 2` and `p ∈ (0, 1)`:
`binomialSteinFactor n p ≤ min 1 (1 / √(2 * (n + 1) * p * (1 - p) + κ_{n,p}^{Bin}))`. -/
theorem binomialSteinFactor_le_refined {n : ℕ} (hn : 2 ≤ n) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    binomialSteinFactor n p ≤
      min 1 (1 / √(2 * ((n : ℝ) + 1) * (p : ℝ) * (1 - (p : ℝ)) +
        binomialRefinedCorrection n (p : ℝ))) := by
  refine le_min (binomialSteinFactor_le_one (by omega) hp0 hp1) ?_
  by_cases hpq : (p : ℝ) ≤ 1 - (p : ℝ)
  · exact binomialSteinFactor_le_refined_of_le hn hp0 hpq
  · rw [not_le] at hpq
    set q : unitInterval := unitInterval.symm p
    have hq0 : 0 < (q : ℝ) := by rw [unitInterval.coe_symm_eq]; exact sub_pos.mpr hp1
    have hqp : (q : ℝ) ≤ 1 - (q : ℝ) := by
      rw [unitInterval.coe_symm_eq, sub_sub_cancel]; exact hpq.le
    have hsymm := binomialSteinFactor_le_refined_of_le hn hq0 hqp
    have hprod :
        2 * ((n : ℝ) + 1) * (q : ℝ) * (1 - (q : ℝ)) =
          2 * ((n : ℝ) + 1) * (p : ℝ) * (1 - (p : ℝ)) := by
      rw [unitInterval.coe_symm_eq, sub_sub_cancel]; ring
    have hkap : binomialRefinedCorrection n (q : ℝ) = binomialRefinedCorrection n (p : ℝ) := by
      rw [unitInterval.coe_symm_eq]; exact binomialRefinedCorrection_one_sub n (p : ℝ)
    rw [← binomialSteinFactor_symm n hp0 hp1, hprod, hkap] at hsymm
    exact hsymm

/-- Coarse binomial Stein solution factor bound for `n ≥ 1` and `p ∈ (0, 1)`:
`binomialSteinFactor n p ≤ min 1 (1 / √(2 * (n + 1) * p * (1 - p)))`. -/
theorem binomialSteinFactor_le_coarse {n : ℕ} (hn : 1 ≤ n) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    binomialSteinFactor n p ≤
      min 1 (1 / √(2 * ((n : ℝ) + 1) * (p : ℝ) * (1 - (p : ℝ)))) := by
  refine le_min (binomialSteinFactor_le_one hn hp0 hp1) ?_
  have hq_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [binomialSteinFactor_one_eq hp0 hp1]
    have hprod_pos : 0 < 2 * (((1 : ℕ) : ℝ) + 1) * (p : ℝ) * (1 - (p : ℝ)) := by positivity
    have hprod_le : 2 * (((1 : ℕ) : ℝ) + 1) * (p : ℝ) * (1 - (p : ℝ)) ≤ 1 := by
      have hsq : 0 ≤ (2 * (p : ℝ) - 1) ^ 2 := sq_nonneg _
      norm_num; linarith
    have hsqrt_le : √(2 * (((1 : ℕ) : ℝ) + 1) * (p : ℝ) * (1 - (p : ℝ))) ≤ 1 := by
      calc
        √(2 * (((1 : ℕ) : ℝ) + 1) * (p : ℝ) * (1 - (p : ℝ))) ≤ √1 := Real.sqrt_le_sqrt hprod_le
        _ = 1 := Real.sqrt_one
    exact one_le_one_div (Real.sqrt_pos.mpr hprod_pos) hsqrt_le
  · have href := (le_min_iff.mp (binomialSteinFactor_le_refined hn2 hp0 hp1)).2
    have hbase_pos : 0 < 2 * ((n : ℝ) + 1) * (p : ℝ) * (1 - (p : ℝ)) := by positivity
    have hsqrt_le :
        √(2 * ((n : ℝ) + 1) * (p : ℝ) * (1 - (p : ℝ))) ≤
          √(2 * ((n : ℝ) + 1) * (p : ℝ) * (1 - (p : ℝ)) +
            binomialRefinedCorrection n (p : ℝ)) :=
      Real.sqrt_le_sqrt (le_add_of_nonneg_right (binomialRefinedCorrection_nonneg n (p : ℝ)))
    exact href.trans (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hbase_pos) hsqrt_le)

/-- Comparison with Röllin's classical binomial Stein factor bound (`eq:Rollin`):
for `n ≥ 1` and `p ∈ (0, 1)`,
`min 1 (1 / √(2 * (n + 1) * p * (1 - p))) ≤ min 1 (1 / √(n * p * (1 - p)))`,
with strict inequality whenever `1 < 2 * (n + 1) * p * (1 - p)`. -/
theorem binomial_coarse_le_rollin {n : ℕ} (hn : 1 ≤ n) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    min 1 (1 / √(2 * ((n : ℝ) + 1) * (p : ℝ) * (1 - (p : ℝ)))) ≤
        min 1 (1 / √((n : ℝ) * (p : ℝ) * (1 - (p : ℝ)))) ∧
      (1 < 2 * ((n : ℝ) + 1) * (p : ℝ) * (1 - (p : ℝ)) →
        min 1 (1 / √(2 * ((n : ℝ) + 1) * (p : ℝ) * (1 - (p : ℝ)))) <
          min 1 (1 / √((n : ℝ) * (p : ℝ) * (1 - (p : ℝ))))) := by
  have hq_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hr1_pos : 0 < (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by positivity
  have hr_lt : (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) <
      2 * ((n : ℝ) + 1) * (p : ℝ) * (1 - (p : ℝ)) := by
    have hpq_pos : 0 < (p : ℝ) * (1 - (p : ℝ)) := mul_pos hp0 hq_pos
    nlinarith
  have hs_lt : √((n : ℝ) * (p : ℝ) * (1 - (p : ℝ))) <
      √(2 * ((n : ℝ) + 1) * (p : ℝ) * (1 - (p : ℝ))) :=
    Real.sqrt_lt_sqrt hr1_pos.le hr_lt
  have hinv_lt : 1 / √(2 * ((n : ℝ) + 1) * (p : ℝ) * (1 - (p : ℝ))) <
      1 / √((n : ℝ) * (p : ℝ) * (1 - (p : ℝ))) :=
    one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr hr1_pos) hs_lt
  refine ⟨min_le_min le_rfl hinv_lt.le, fun hgt ↦ ?_⟩
  have hlt1 : 1 / √(2 * ((n : ℝ) + 1) * (p : ℝ) * (1 - (p : ℝ))) < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr (zero_lt_one.trans hgt))]
    exact Real.lt_sqrt_of_sq_lt (by simpa using hgt)
  rw [min_eq_right hlt1.le]
  exact lt_min hlt1 hinv_lt

/-- When `n ≥ 2`, `n` is odd, and `p = 1 / 2`, the refined binomial correction vanishes:
`binomialRefinedCorrection n (1 / 2) = 0`. -/
theorem binomialRefinedCorrection_half_of_odd {n : ℕ} (hn2 : 2 ≤ n) (hn : Odd n) :
    binomialRefinedCorrection n (1 / 2) = 0 := by
  obtain ⟨m, rfl⟩ := hn
  have hm1 : 1 ≤ m := by omega
  let k : ℕ := m + 1
  have hle := binomialRefinedCorrection_le (n := 2 * m + 1) (1 / 2 : ℝ)
    (by omega : 1 ≤ k) (by omega : k ≤ (2 * m + 1) - 1)
  have hzero :
      ((k : ℝ) - (((2 * m + 1 : ℕ) : ℝ) + 1) * min (1 / 2 : ℝ) (1 - 1 / 2)) ^ 2 +
        (min (1 / 2 : ℝ) (1 - 1 / 2) * max (1 / 2 : ℝ) (1 - 1 / 2) *
            ((((2 * m + 1 : ℕ) : ℝ) + 1) - 2 * (k : ℝ)) /
          (max (1 / 2 : ℝ) (1 - 1 / 2) * (k : ℝ) +
            min (1 / 2 : ℝ) (1 - 1 / 2) *
              (((2 * m + 1 : ℕ) : ℝ) - (k : ℝ) + 1))) ^ 2 = 0 := by
    dsimp only [k]; push_cast; norm_num; ring
  rw [hzero] at hle
  exact le_antisymm hle (binomialRefinedCorrection_nonneg (2 * m + 1) (1 / 2))

private lemma binomial_brownXia_c4 (n : ℕ) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∀ j : ℕ, binomialWeights n p (j + 1) ≠ 0 →
      binomialUnitBirth n p (j + 1) - binomialUnitBirth n p j ≤ 1 := by
  intro j hj1
  have hj1_le : j + 1 ≤ n := (binomialWeights_ne_zero_iff hp0 hp1).mp hj1
  rw [binomialUnitBirth_of_le p hj1_le, binomialUnitBirth_of_le p (by omega)]
  have hc_nn : 0 ≤ (p : ℝ) / (1 - (p : ℝ)) := div_nonneg hp0.le (sub_pos.mpr hp1).le
  have hdiff :
      ((p : ℝ) / (1 - (p : ℝ))) * ((n : ℝ) - ((j + 1 : ℕ) : ℝ)) -
        ((p : ℝ) / (1 - (p : ℝ))) * ((n : ℝ) - (j : ℝ)) =
        -((p : ℝ) / (1 - (p : ℝ))) := by push_cast; ring
  linarith

private lemma abs_binomialSteinSetSol_succ_sub_le {n k : ℕ} (hn : 2 ≤ n) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) (A : Set ℕ) :
    |binomialSteinSetSol n p A (k + 1) - binomialSteinSetSol n p A k| ≤
      discreteLowerTail (binomialWeights n p) k / ((1 - (p : ℝ)) * (k : ℝ)) +
        discreteUpperTail (binomialWeights n p) (k + 1) / ((p : ℝ) * ((n : ℝ) - (k : ℝ))) := by
  have := binomialBirthDeathDetailedBalance n hp0 hp1
  have hq_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have hq_ne : 1 - (p : ℝ) ≠ 0 := hq_pos.ne'
  have hinv_nn : 0 ≤ (1 - (p : ℝ))⁻¹ := inv_nonneg.mpr hq_pos.le
  have hk1_le : k + 1 ≤ n := (Nat.le_sub_iff_add_le (Nat.one_le_of_lt hn)).mp hkn
  have hpi_k1 : binomialWeights n p (k + 1) ≠ 0 := (binomialWeights_pos hp0 hp1 hk1_le).ne'
  have hbx := brownXia_of_birth_diff_le_one
    (b := binomialUnitBirth n p) (binomial_brownXia_c4 n hp0 hp1) hk1 hpi_k1
  have hbd := abs_birthDeathSteinSol_succ_sub_le
    (b := binomialUnitBirth n p) hk1 hpi_k1 hbx.1 hbx.2 (indicator_mem_Icc_zero_one A)
  rw [binomialSteinSetSol_apply, binomialSteinSetSol_apply, ← mul_sub, abs_mul,
    abs_of_nonneg hinv_nn]
  calc
    (1 - (p : ℝ))⁻¹ *
        |birthDeathSteinSetSol (binomialWeights n p) A (k + 1) -
          birthDeathSteinSetSol (binomialWeights n p) A k|
      ≤ (1 - (p : ℝ))⁻¹ *
          (discreteLowerTail (binomialWeights n p) k / (k : ℝ) +
            discreteUpperTail (binomialWeights n p) (k + 1) / binomialUnitBirth n p k) :=
        mul_le_mul_of_nonneg_left hbd hinv_nn
    _ = discreteLowerTail (binomialWeights n p) k / ((1 - (p : ℝ)) * (k : ℝ)) +
          discreteUpperTail (binomialWeights n p) (k + 1) / ((p : ℝ) * ((n : ℝ) - (k : ℝ))) := by
        rw [binomialUnitBirth_of_le p (Nat.le_of_succ_le hk1_le)]
        field_simp

/-- Exact pointwise first-increment supremum for the standard binomial Stein solution at
interior states `1 ≤ k ≤ n - 1` when `n ≥ 2` and `p ∈ (0, 1)`. -/
theorem binomial_increment_eq {n k : ℕ} (hn : 2 ≤ n) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    sSup ((fun A ↦ |binomialSteinSetSol n p A (k + 1) - binomialSteinSetSol n p A k|) ''
        Set.univ) =
      discreteLowerTail (binomialWeights n p) k / ((1 - (p : ℝ)) * (k : ℝ)) +
        discreteUpperTail (binomialWeights n p) (k + 1) / ((p : ℝ) * ((n : ℝ) - (k : ℝ))) := by
  have := binomialBirthDeathDetailedBalance n hp0 hp1
  have hq_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have hq_ne : 1 - (p : ℝ) ≠ 0 := hq_pos.ne'
  have hinv_nn : 0 ≤ (1 - (p : ℝ))⁻¹ := inv_nonneg.mpr hq_pos.le
  have hk1_le : k + 1 ≤ n := (Nat.le_sub_iff_add_le (Nat.one_le_of_lt hn)).mp hkn
  have hpi_k1 : binomialWeights n p (k + 1) ≠ 0 := (binomialWeights_pos hp0 hp1 hk1_le).ne'
  have hbx := brownXia_of_birth_diff_le_one
    (b := binomialUnitBirth n p) (binomial_brownXia_c4 n hp0 hp1) hk1 hpi_k1
  have hinc := brownXia_increment_eq (b := binomialUnitBirth n p) hk1 hpi_k1 hbx.1 hbx.2
  have habs :
      (fun A : Set ℕ ↦ |binomialSteinSetSol n p A (k + 1) - binomialSteinSetSol n p A k|) =
        fun A : Set ℕ ↦
          (1 - (p : ℝ))⁻¹ *
            |birthDeathSteinSetSol (binomialWeights n p) A (k + 1) -
              birthDeathSteinSetSol (binomialWeights n p) A k| := by
    ext A; rw [binomialSteinSetSol_apply, binomialSteinSetSol_apply, ← mul_sub, abs_mul,
      abs_of_nonneg hinv_nn]
  have hbdd :
      BddAbove ((fun A : Set ℕ ↦
        |birthDeathSteinSetSol (binomialWeights n p) A (k + 1) -
          birthDeathSteinSetSol (binomialWeights n p) A k|) '' Set.univ) := by
    refine ⟨discreteLowerTail (binomialWeights n p) k / (k : ℝ) +
      discreteUpperTail (binomialWeights n p) (k + 1) / binomialUnitBirth n p k, ?_⟩
    rintro _ ⟨A, -, rfl⟩
    exact abs_birthDeathSteinSol_succ_sub_le
      (b := binomialUnitBirth n p) hk1 hpi_k1 hbx.1 hbx.2 (indicator_mem_Icc_zero_one A)
  rw [habs, sSup_const_mul_univ (1 - (p : ℝ))⁻¹ hinv_nn _ hbdd, hinc,
    binomialUnitBirth_of_le p (Nat.le_of_succ_le hk1_le)]
  field_simp

/-- Ehm's classical binomial first-increment bound at interior states `1 ≤ k ≤ n - 1`:
`sSup ((fun A ↦ |Δ f_A(k)|) '' Set.univ) ≤ (1 - p^(n+1) - (1 - p)^(n+1)) / ((n + 1) * p * (1 - p))`.
-/
theorem binomial_increment_le {n k : ℕ} (hn : 2 ≤ n) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    sSup ((fun A ↦ |binomialSteinSetSol n p A (k + 1) - binomialSteinSetSol n p A k|) ''
        Set.univ) ≤
      (1 - (p : ℝ) ^ (n + 1) - (1 - (p : ℝ)) ^ (n + 1)) /
        (((n : ℝ) + 1) * (p : ℝ) * (1 - (p : ℝ))) := by
  have := binomialBirthDeathDetailedBalance n hp0 hp1
  have hk1_le : k + 1 ≤ n := (Nat.le_sub_iff_add_le (Nat.one_le_of_lt hn)).mp hkn
  rw [binomial_increment_eq hn hp0 hp1 hk1 hkn]
  let p₀ : ℝ := (p : ℝ)
  let q : ℝ := 1 - (p : ℝ)
  have hp_pos : 0 < p₀ := hp0
  have hq_pos : 0 < q := sub_pos.mpr hp1
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let g : ℕ → ℝ := fun m ↦ ((n + 1).choose m : ℝ) * p₀ ^ m * q ^ ((n + 1) - m)
  have hterm_low :
      discreteLowerTail (binomialWeights n p) k / (q * (k : ℝ)) ≤
        (∑ m ∈ Finset.Ico 1 (k + 1), g m) / (((n : ℝ) + 1) * p₀ * q) := by
    rw [discreteLowerTail_apply, Finset.sum_div, Finset.sum_div]
    have hshift :
        ∑ m ∈ Finset.Ico 1 (k + 1), g m / (((n : ℝ) + 1) * p₀ * q) =
          ∑ j ∈ Finset.range k, g (j + 1) / (((n : ℝ) + 1) * p₀ * q) := by
      rw [Finset.sum_Ico_eq_sum_range]
      simp only [add_tsub_cancel_right]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [add_comm 1 j]
    rw [hshift]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_lt : j < k := Finset.mem_range.mp hj
    have hchoose := choose_succ_mul_real n j
    have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hj1_le_k : (j : ℝ) + 1 ≤ (k : ℝ) := by
      have hcast : ((j + 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hj_lt
      push_cast at hcast; exact hcast
    have hcoeff_le :
        (n.choose j : ℝ) / (k : ℝ) ≤ ((n + 1).choose (j + 1) : ℝ) / ((n : ℝ) + 1) := by
      calc
        (n.choose j : ℝ) / (k : ℝ) ≤ (n.choose j : ℝ) / ((j : ℝ) + 1) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) hj1_pos hj1_le_k
        _ = ((n + 1).choose (j + 1) : ℝ) / ((n : ℝ) + 1) := by
          rw [div_eq_div_iff hj1_pos.ne' hn1_pos.ne']; linarith
    have hmul_le := mul_le_mul_of_nonneg_right hcoeff_le
      (show 0 ≤ p₀ ^ j * q ^ (n - j) / q by positivity)
    have hlhs :
        binomialWeights n p j / (q * (k : ℝ)) =
          ((n.choose j : ℝ) / (k : ℝ)) * (p₀ ^ j * q ^ (n - j) / q) := by
      rw [binomialWeights_eq_choose]; dsimp only [p₀, q]; field_simp
    have hrhs :
        g (j + 1) / (((n : ℝ) + 1) * p₀ * q) =
          (((n + 1).choose (j + 1) : ℝ) / ((n : ℝ) + 1)) * (p₀ ^ j * q ^ (n - j) / q) := by
      dsimp only [g]; rw [Nat.add_sub_add_right, pow_succ p₀ j]; field_simp
    rwa [hlhs, hrhs]
  have hQ_eq :
      discreteUpperTail (binomialWeights n p) (k + 1) =
        ∑ j ∈ Finset.Ico (k + 1) (n + 1), binomialWeights n p j := by
    have h1 := @discreteLowerTail_add_discreteUpperTail
      (binomialWeights n p) (binomialUnitBirth n p) _ (k + 1)
    have h2 :
        discreteLowerTail (binomialWeights n p) (k + 1) +
          ∑ j ∈ Finset.Ico (k + 1) (n + 1), binomialWeights n p j = 1 := by
      rw [discreteLowerTail_apply,
        Finset.sum_range_add_sum_Ico (binomialWeights n p) (Nat.le_succ_of_le hk1_le)]
      exact sum_range_binomialWeights n p
    linarith
  have hterm_upp :
      discreteUpperTail (binomialWeights n p) (k + 1) / (p₀ * ((n : ℝ) - (k : ℝ))) ≤
        (∑ j ∈ Finset.Ico (k + 1) (n + 1), g j) / (((n : ℝ) + 1) * p₀ * q) := by
    rw [hQ_eq, Finset.sum_div, Finset.sum_div]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rcases Finset.mem_Ico.mp hj with ⟨hk1_le_j, hj_lt_n1⟩
    have hj_le_n : j ≤ n := Nat.le_of_lt_succ hj_lt_n1
    have hchoose : ((n : ℝ) + 1) * (n.choose j : ℝ) =
        (((n : ℝ) + 1) - (j : ℝ)) * ((n + 1).choose j : ℝ) := by
      have hsymm1 : (n + 1).choose j = (n + 1).choose ((n - j) + 1) := by
        rw [← Nat.choose_symm (by omega : j ≤ n + 1), show n + 1 - j = (n - j) + 1 by omega]
      have hsymm2 : n.choose j = n.choose (n - j) := (Nat.choose_symm hj_le_n).symm
      have h := choose_succ_mul_real n (n - j)
      rw [← hsymm1, ← hsymm2] at h
      push_cast [hj_le_n] at h
      linarith
    have hnj1_pos : (0 : ℝ) < ((n : ℝ) + 1) - (j : ℝ) := by
      have hle : (j : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hj_le_n; linarith
    have hnk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := by
      have hlt : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr (by omega); linarith
    have hnj1_le_nk : ((n : ℝ) + 1) - (j : ℝ) ≤ (n : ℝ) - (k : ℝ) := by
      have hcast : ((k + 1 : ℕ) : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hk1_le_j
      push_cast at hcast; linarith
    have hcoeff_le :
        (n.choose j : ℝ) / ((n : ℝ) - (k : ℝ)) ≤ ((n + 1).choose j : ℝ) / ((n : ℝ) + 1) := by
      calc
        (n.choose j : ℝ) / ((n : ℝ) - (k : ℝ)) ≤
            (n.choose j : ℝ) / (((n : ℝ) + 1) - (j : ℝ)) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) hnj1_pos hnj1_le_nk
        _ = ((n + 1).choose j : ℝ) / ((n : ℝ) + 1) := by
          rw [div_eq_div_iff hnj1_pos.ne' hn1_pos.ne']; linarith
    have hmul_le := mul_le_mul_of_nonneg_right hcoeff_le
      (show 0 ≤ p₀ ^ j * q ^ (n - j) / p₀ by positivity)
    have hlhs :
        binomialWeights n p j / (p₀ * ((n : ℝ) - (k : ℝ))) =
          ((n.choose j : ℝ) / ((n : ℝ) - (k : ℝ))) * (p₀ ^ j * q ^ (n - j) / p₀) := by
      rw [binomialWeights_eq_choose]; dsimp only [p₀, q]; field_simp
    have hrhs :
        g j / (((n : ℝ) + 1) * p₀ * q) =
          (((n + 1).choose j : ℝ) / ((n : ℝ) + 1)) * (p₀ ^ j * q ^ (n - j) / p₀) := by
      dsimp only [g]; rw [show (n + 1) - j = (n - j) + 1 by omega, pow_succ q (n - j)]; field_simp
    rwa [hlhs, hrhs]
  have hsum_Ico :
      (∑ m ∈ Finset.Ico 1 (k + 1), g m) + (∑ m ∈ Finset.Ico (k + 1) (n + 1), g m) =
        1 - p₀ ^ (n + 1) - q ^ (n + 1) := by
    have hconsec :=
      Finset.sum_Ico_consecutive g (by omega : 1 ≤ k + 1) (by omega : k + 1 ≤ n + 1)
    have hfull : ∑ m ∈ Finset.range (n + 2), g m = 1 := by
      have hpow : ∑ m ∈ Finset.range (n + 2), g m = (p₀ + q) ^ (n + 1) := by
        rw [add_pow]; exact Finset.sum_congr rfl fun m _ ↦ by dsimp only [g]; ring
      rw [hpow, show p₀ + q = 1 by dsimp only [p₀, q]; ring, one_pow]
    have hsplit_full :
        ∑ m ∈ Finset.range (n + 2), g m =
          g 0 + (∑ m ∈ Finset.Ico 1 (n + 1), g m) + g (n + 1) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      have hshift : ∑ m ∈ Finset.range n, g (m + 1) = ∑ m ∈ Finset.Ico 1 (n + 1), g m := by
        rw [Finset.sum_Ico_eq_sum_range]
        simp only [add_tsub_cancel_right]
        exact Finset.sum_congr rfl fun m _ ↦ by rw [add_comm 1 m]
      rw [hshift]; ring
    have hg0 : g 0 = q ^ (n + 1) := by dsimp only [g]; simp
    have hgn1 : g (n + 1) = p₀ ^ (n + 1) := by dsimp only [g]; simp
    rw [hconsec]; linarith
  calc
    discreteLowerTail (binomialWeights n p) k / (q * (k : ℝ)) +
        discreteUpperTail (binomialWeights n p) (k + 1) / (p₀ * ((n : ℝ) - (k : ℝ)))
      ≤ (∑ m ∈ Finset.Ico 1 (k + 1), g m) / (((n : ℝ) + 1) * p₀ * q) +
          (∑ m ∈ Finset.Ico (k + 1) (n + 1), g m) / (((n : ℝ) + 1) * p₀ * q) :=
        add_le_add hterm_low hterm_upp
    _ = ((∑ m ∈ Finset.Ico 1 (k + 1), g m) + (∑ m ∈ Finset.Ico (k + 1) (n + 1), g m)) /
          (((n : ℝ) + 1) * p₀ * q) := (add_div _ _ _).symm
    _ = (1 - p₀ ^ (n + 1) - q ^ (n + 1)) / (((n : ℝ) + 1) * p₀ * q) := by rw [hsum_Ico]

private lemma one_sub_pow_div_le_ehm {n : ℕ} (hn : 1 ≤ n) {p₀ q : ℝ}
    (hp : 0 < p₀) (hq : 0 < q) (hpq : p₀ + q = 1) :
    (1 - q ^ n) / ((n : ℝ) * p₀) ≤
      (1 - p₀ ^ (n + 1) - q ^ (n + 1)) / (((n : ℝ) + 1) * p₀ * q) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [div_le_div_iff₀ (mul_pos hn_pos hp) (by positivity)]
  have h1q : 1 - q ^ n = p₀ * ∑ j ∈ Finset.range n, q ^ j := by
    have hgeom := geom_sum₂_mul q 1 n
    simp only [one_pow, mul_one] at hgeom
    rw [show q - 1 = -p₀ by linarith] at hgeom
    linarith
  have h1p : 1 - p₀ ^ n = q * ∑ j ∈ Finset.range n, p₀ ^ j := by
    have hgeom := geom_sum₂_mul p₀ 1 n
    simp only [one_pow, mul_one] at hgeom
    rw [show p₀ - 1 = -q by linarith] at hgeom
    linarith
  have hsum_q : ∑ j ∈ Finset.range n, q ^ j ≤ (n : ℝ) := by
    calc
      ∑ j ∈ Finset.range n, q ^ j ≤ ∑ _j ∈ Finset.range n, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ pow_le_one₀ hq.le (by linarith)
      _ = (n : ℝ) := by simp
  have hsum_p : (1 : ℝ) ≤ ∑ j ∈ Finset.range n, p₀ ^ j := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    rw [Finset.sum_range_succ', pow_zero]
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.range m) ↦ pow_nonneg hp.le (j + 1)]
  have h1 : 1 - p₀ ^ (n + 1) - q ^ (n + 1) = p₀ * (1 - p₀ ^ n) + q * (1 - q ^ n) := by
    calc
      1 - p₀ ^ (n + 1) - q ^ (n + 1)
        = (p₀ + q) - p₀ ^ (n + 1) - q ^ (n + 1) := by rw [hpq]
      _ = p₀ * (1 - p₀ ^ n) + q * (1 - q ^ n) := by ring
  have hinner : 0 ≤ (n : ℝ) * p₀ * (1 - p₀ ^ n) - q * (1 - q ^ n) := by
    rw [h1p, h1q]
    have hfac :
        (n : ℝ) * p₀ * (q * ∑ j ∈ Finset.range n, p₀ ^ j) -
          q * (p₀ * ∑ j ∈ Finset.range n, q ^ j) =
          p₀ * q * ((n : ℝ) * (∑ j ∈ Finset.range n, p₀ ^ j) - ∑ j ∈ Finset.range n, q ^ j) := by
      ring
    rw [hfac]
    exact mul_nonneg (mul_nonneg hp.le hq.le) (by nlinarith)
  have hpos_prod : 0 ≤ p₀ * ((n : ℝ) * p₀ * (1 - p₀ ^ n) - q * (1 - q ^ n)) :=
    mul_nonneg hp.le hinner
  have hdiff_id :
      (1 - p₀ ^ (n + 1) - q ^ (n + 1)) * ((n : ℝ) * p₀) -
        (1 - q ^ n) * (((n : ℝ) + 1) * p₀ * q) =
        p₀ * ((n : ℝ) * p₀ * (1 - p₀ ^ n) - q * (1 - q ^ n)) := by
    rw [h1]; ring
  linarith

private lemma binomialSteinSetSol_eq_zero_of_lt {n k : ℕ} (p : unitInterval)
    (hk0 : 1 ≤ k) (hnk : n < k) (A : Set ℕ) :
    binomialSteinSetSol n p A k = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk0)
  have hpi0 : binomialWeights n p (m + 1) = 0 := binomialWeights_eq_zero_of_lt p hnk
  rw [binomialSteinSetSol_apply, birthDeathSteinSetSol_apply, birthDeathSteinSol_succ,
    discreteUpperMills_apply, discreteLowerMills_apply, hpi0]
  simp

/-- Uniform Ehm binomial first-increment bound across all `n ≥ 1`, `p ∈ (0, 1)`, `A : Set ℕ`,
and `k : ℕ`:
`|binomialSteinSetSol n p A (k + 1) - binomialSteinSetSol n p A k| ≤
(1 - p^(n + 1) - (1 - p)^(n + 1)) / ((n + 1) * p * (1 - p))`. -/
theorem binomial_uniform_increment_le {n : ℕ} (hn : 1 ≤ n) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (A : Set ℕ) (k : ℕ) :
    |binomialSteinSetSol n p A (k + 1) - binomialSteinSetSol n p A k| ≤
      (1 - (p : ℝ) ^ (n + 1) - (1 - (p : ℝ)) ^ (n + 1)) /
        (((n : ℝ) + 1) * (p : ℝ) * (1 - (p : ℝ))) := by
  have := binomialBirthDeathDetailedBalance n hp0 hp1
  have hq_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have hinv_nn : 0 ≤ (1 - (p : ℝ))⁻¹ := inv_nonneg.mpr hq_pos.le
  have habs_le_env :
      ∀ B : Set ℕ, ∀ m : ℕ, |binomialSteinSetSol n p B m| ≤ binomialEnvelope n p m := by
    intro B m
    rw [binomialSteinSetSol_apply, abs_mul, abs_of_nonneg hinv_nn, binomialEnvelope_apply,
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left
      (abs_birthDeathSteinSol_le_envelope (b := binomialUnitBirth n p)
        (indicator_mem_Icc_zero_one B) m) hinv_nn
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · have hzero : binomialSteinSetSol n p A 0 = 0 := by
      rw [binomialSteinSetSol_apply, birthDeathSteinSetSol_zero, mul_zero]
    rw [hzero, sub_zero]
    exact (habs_le_env A 1).trans
      ((binomialEnvelope_one_eq hn hp0 hp1).symm ▸ one_sub_pow_div_le_ehm hn hp0 hq_pos (by ring))
  · by_cases hkn1 : k ≤ n - 1
    · have hn2 : 2 ≤ n := by omega
      have hinc := binomial_increment_le hn2 hp0 hp1 hk1 hkn1
      have hbdd : BddAbove ((fun B : Set ℕ ↦
          |binomialSteinSetSol n p B (k + 1) - binomialSteinSetSol n p B k|) '' Set.univ) := by
        refine ⟨discreteLowerTail (binomialWeights n p) k / ((1 - (p : ℝ)) * (k : ℝ)) +
          discreteUpperTail (binomialWeights n p) (k + 1) / ((p : ℝ) * ((n : ℝ) - (k : ℝ))), ?_⟩
        rintro _ ⟨B, -, rfl⟩
        exact abs_binomialSteinSetSol_succ_sub_le hn2 hp0 hp1 hk1 hkn1 B
      exact (le_csSup hbdd ⟨A, Set.mem_univ _, rfl⟩).trans hinc
    · have hnk : n ≤ k := by omega
      have hsucc_zero : binomialSteinSetSol n p A (k + 1) = 0 :=
        binomialSteinSetSol_eq_zero_of_lt p (by omega) (by omega) A
      rcases eq_or_lt_of_le hnk with rfl | hn_lt
      · have hq1 : (unitInterval.symm p : ℝ) < 1 := by
          rw [unitInterval.coe_symm_eq]; exact sub_lt_self 1 hp0
        have hk_env : binomialEnvelope n p n = (1 - (p : ℝ) ^ n) / ((n : ℝ) * (1 - (p : ℝ))) := by
          rw [binomialEnvelope_symm hp0 hp1 hn le_rfl, Nat.sub_self, zero_add,
            binomialEnvelope_one_eq hn hq_pos hq1, unitInterval.coe_symm_eq, sub_sub_cancel]
        rw [hsucc_zero, zero_sub, abs_neg]
        have hehm := one_sub_pow_div_le_ehm hn hq_pos hp0 (by ring)
        have hrhs_eq :
            (1 - (1 - (p : ℝ)) ^ (n + 1) - (p : ℝ) ^ (n + 1)) /
                (((n : ℝ) + 1) * (1 - (p : ℝ)) * (p : ℝ)) =
              (1 - (p : ℝ) ^ (n + 1) - (1 - (p : ℝ)) ^ (n + 1)) /
                (((n : ℝ) + 1) * (p : ℝ) * (1 - (p : ℝ))) := by ring
        exact (habs_le_env A n).trans (hk_env ▸ hehm.trans_eq hrhs_eq)
      · have hk_zero : binomialSteinSetSol n p A k = 0 :=
          binomialSteinSetSol_eq_zero_of_lt p hk1 hn_lt A
        rw [hsucc_zero, hk_zero, sub_zero, abs_zero]
        have henv_nn : 0 ≤ (1 - (1 - (p : ℝ)) ^ n) / ((n : ℝ) * (p : ℝ)) := by
          rw [← binomialEnvelope_one_eq hn hp0 hp1, binomialEnvelope_apply]
          exact div_nonneg (birthDeathEnvelope_nonneg (b := binomialUnitBirth n p) 1) hq_pos.le
        exact henv_nn.trans (one_sub_pow_div_le_ehm hn hp0 hq_pos (by ring))

/-- Global Ehm binomial first-increment supremum bound (`rem:three-increments`):
`sSup_A sSup_k |f_A(k + 1) - f_A(k)| ≤
(1 - p^(n + 1) - (1 - p)^(n + 1)) / ((n + 1) * p * (1 - p))`. -/
theorem binomial_increment_sup_le {n : ℕ} (hn : 1 ≤ n) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    sSup (Set.range fun A : Set ℕ ↦ sSup (Set.range fun k : ℕ ↦
        |binomialSteinSetSol n p A (k + 1) - binomialSteinSetSol n p A k|)) ≤
      (1 - (p : ℝ) ^ (n + 1) - (1 - (p : ℝ)) ^ (n + 1)) /
        (((n : ℝ) + 1) * (p : ℝ) * (1 - (p : ℝ))) := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨A, rfl⟩
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨k, rfl⟩
  exact binomial_uniform_increment_le hn hp0 hp1 A k

end SolutionFactorsAndIncrements

end Papers.arxiv_2609_25380
