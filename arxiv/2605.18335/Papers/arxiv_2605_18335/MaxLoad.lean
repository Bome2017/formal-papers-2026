module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nader H. Bshouty, "A Note on Second-Order
   Expected Maximum-Load Bounds for Binary Linear Hashing", arXiv:2605.18335,
   https://arxiv.org/abs/2605.18335. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_18335.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2605_18335.FiniteFieldCounting
import Papers.arxiv_2605_18335.Potential

/-!
# Base-Optimized Maximum-Load Tail and Second-Order Expectation Bounds

This module formalizes Sections 3.2–3.4 and Section 5 of Nader H. Bshouty,
*A Note on Second-Order Expected Maximum-Load Bounds for Binary Linear Hashing*
(`arXiv:2605.18335`):

- **Proposition 15 (`prop:general-surjective`)**: `surjective_maxLoad_tail_general` — base-optimized
  tail bound for uniformly random surjective linear maps `H : 𝔽₂^U → 𝔽₂^ℓ` on `m` keys and
  `n = 2^ℓ` bins.
- **Proposition 8 (`prop:surjective`)**: `surjective_maxLoad_tail` — the balanced (`m = 2^ℓ`)
  surjective tail bound.
- **Theorem 16 (`thm:general-tail`)**: `maxLoad_tail_general` — general maximum-load tail bound
  for uniformly random linear maps `h : 𝔽₂^u → 𝔽₂^ℓ` via coordinate embedding and rank deficiency.
- **Theorem 10 (`thm:main`)**: `maxLoad_tail` and `maxLoad_tail_log2` — the balanced
  base-optimized maximum-load tail bound in both `ℓ`-form and `n = 2^ℓ` base-2 logarithm form.
- **Corollary 17 (`cor:general-comparison`)**: `existsUnique_pos_indepScale` and
  `maxLoad_tail_indepScale` — existence/uniqueness of the fully independent scale `t = t(m, n)`
  solving `t ln(t / (e λ)) = ln n` and the matching tail comparison.
- **Corollary 11 (`cor:expectation`)**: `expected_maxLoad_second_order` and
  `expected_maxLoad_second_order_log2` — the second-order expectation bound
  `𝔼[M(S, h)] ≤ (1 + (1 + o(1)) ln ln ℓ / ln ℓ) (ℓ / log₂ ℓ)`.
- **Corollary 18 (`cor:general-expectation`)**: `expected_maxLoad_sparse_quantitative` and
  `expected_maxLoad_sparse` — the `(1 + o(1)) t` expectation bound in the sparse large-load regime
  `t / λ → ∞`.
-/

public section

namespace Papers.arxiv_2605_18335

open scoped BigOperators ENNReal MeasureTheory

/-! ### Proposition 15: Surjective tail bound for `m` keys and `n = 2^ℓ` bins -/

private lemma uniformSurjectiveLinearMap_toOuterMeasure_eq_inter_surj {U ℓ : ℕ} (hℓU : ℓ ≤ U)
    (E : Set ((Fin U → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2))) :
    ((uniformSurjectiveLinearMap U ℓ hℓU).toOuterMeasure E).toReal =
      ((uniformSurjectiveLinearMap U ℓ hℓU).toOuterMeasure
        (E ∩ {H | Function.Surjective H})).toReal := by
  classical
  have _ : Finite ((Fin U → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2)) :=
    Finite.of_equiv (Matrix (Fin ℓ) (Fin U) (ZMod 2)) Matrix.toLin'.toEquiv
  let _ : Fintype ((Fin U → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2)) := Fintype.ofFinite _
  let Sset : Set ((Fin U → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2)) := {H | Function.Surjective H}
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
    Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  refine Finset.sum_congr rfl fun H _ ↦ ?_
  by_cases hE : H ∈ E <;> by_cases hS : Function.Surjective H
  · have hES : H ∈ E ∩ Sset := ⟨hE, hS⟩
    simp [hE, hES, Sset]
  · have hES : H ∉ E ∩ Sset := fun h ↦ hS h.2
    have hzero : uniformSurjectiveLinearMap U ℓ hℓU H = 0 := by
      rw [uniformSurjectiveLinearMap_eq_filter, PMF.filter_apply]
      have hnot : H ∉ Sset := hS
      simp [Sset, hnot]
    simp [hE, hES, hzero, Sset]
  · have hES : H ∉ E ∩ Sset := fun h ↦ hE h.1
    simp [hE, hES, Sset]
  · have hES : H ∉ E ∩ Sset := fun h ↦ hE h.1
    simp [hE, hES, Sset]

private lemma surjective_maxLoad_tail_general_explicit {U ℓ m : ℕ} (hℓU : ℓ ≤ U)
    (S : Finset (Fin U → ZMod 2)) (hcard : S.card = m) {T : ℝ} (hT : 0 < T)
    (hcond : 4 * Real.exp 1 * ((m : ℝ) / (2 : ℝ) ^ ℓ) * ((2 : ℝ) ^ ℓ) ^ (1 / T) ≤ T) :
    ((uniformSurjectiveLinearMap U ℓ hℓU).toOuterMeasure
        {H | T ≤ (maxLoad S H : ℝ)}).toReal ≤
      48 * Real.exp 1 ^ 2 *
        (((m : ℝ) / (2 : ℝ) ^ ℓ) * ((2 : ℝ) ^ ℓ) ^ (1 / T) / T) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hS : S = ∅ := Finset.card_eq_zero.mp hcard
    have hempty : ({H : (Fin U → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2) |
        T ≤ (maxLoad S H : ℝ)}) = ∅ := by
      ext H
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, hS, maxLoad_empty,
        Nat.cast_zero]
      exact hT
    rw [hempty]
    simp
  set k : ℕ := U - ℓ
  have hkU : k ≤ U := Nat.sub_le U ℓ
  set n : ℝ := (2 : ℝ) ^ ℓ
  have hn_pos : 0 < n := by positivity
  have hn_ge1 : 1 ≤ n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  set lam : ℝ := (m : ℝ) / n
  have hlam_pos : 0 < lam := div_pos (Nat.cast_pos.mpr hm_pos) hn_pos
  set b : ℝ := Real.exp 1 * n ^ (1 / T)
  have hnpow_ge1 : 1 ≤ n ^ (1 / T) := Real.one_le_rpow hn_ge1 (by positivity)
  have hb_gt1 : 1 < b := by
    have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    nlinarith
  set τ : ℝ := 1 + T / (2 : ℝ) ^ k
  set x₀ : ℝ := 1 + (m : ℝ) / (2 : ℝ) ^ U * (b - 1)
  have hx₀_gt1 : 1 < x₀ := by
    have hpos : 0 < (m : ℝ) / (2 : ℝ) ^ U * (b - 1) := by
      refine mul_pos (div_pos (Nat.cast_pos.mpr hm_pos) (by positivity)) (by linarith)
    linarith
  have hpowU : (2 : ℝ) ^ U = n * (2 : ℝ) ^ k := by
    simp only [n, k]
    rw [← pow_add, Nat.add_sub_cancel' hℓU]
  have hx₀_sub_le : x₀ - 1 ≤ lam * b / (2 : ℝ) ^ k := by
    have h1 : x₀ - 1 = lam * (b - 1) / (2 : ℝ) ^ k := by
      simp only [x₀, lam, hpowU]
      field_simp [hn_pos.ne', (by positivity : (2 : ℝ) ^ k ≠ 0)]
      ring
    rw [h1]
    have h2 : lam * (b - 1) ≤ lam * b := by nlinarith
    exact div_le_div_of_nonneg_right h2 (by positivity)
  have hτ_cond : 1 + 4 * (x₀ - 1) ≤ τ := by
    have h4 : 4 * (x₀ - 1) ≤ 4 * (lam * b / (2 : ℝ) ^ k) := by linarith
    have h4' : 4 * (lam * b / (2 : ℝ) ^ k) =
        4 * Real.exp 1 * lam * n ^ (1 / T) / (2 : ℝ) ^ k := by
      simp only [b]
      ring
    have hle : 4 * Real.exp 1 * lam * n ^ (1 / T) / (2 : ℝ) ^ k ≤ T / (2 : ℝ) ^ k :=
      div_le_div_of_nonneg_right hcond (by positivity)
    linarith
  have hτ_pow_le : τ ^ (2 ^ k) ≤ Real.exp T := by
    have h1 : τ ≤ Real.exp (T / (2 : ℝ) ^ k) := by
      simpa [τ, add_comm] using Real.add_one_le_exp (T / (2 : ℝ) ^ k)
    have hτ_nonneg : 0 ≤ τ := by
      have : 0 < T / (2 : ℝ) ^ k := by positivity
      linarith
    calc τ ^ (2 ^ k)
        ≤ (Real.exp (T / (2 : ℝ) ^ k)) ^ (2 ^ k) := pow_le_pow_left₀ hτ_nonneg h1 (2 ^ k)
      _ = Real.exp ((2 ^ k : ℕ) * (T / (2 : ℝ) ^ k)) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp T := by
          congr 1
          rw [Nat.cast_pow, Nat.cast_ofNat]
          field_simp [(by positivity : (2 : ℝ) ^ k ≠ 0)]
  have hbT_div : b ^ T / n = Real.exp T := by
    have hbT : b ^ T = Real.exp T * n := by
      simp only [b]
      rw [Real.mul_rpow (Real.exp_pos 1).le (Real.rpow_nonneg hn_pos.le _),
        Real.exp_one_rpow, ← Real.rpow_mul hn_pos.le, one_div_mul_cancel hT.ne', Real.rpow_one]
    rw [hbT, mul_div_cancel_right₀ _ hn_pos.ne']
  -- Step 1: pass from surjective linear maps to uniform flags via kernel distribution
  let E_H : Set ((Fin U → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2)) := {H | T ≤ (maxLoad S H : ℝ)}
  let E_W : Set (Submodule (ZMod 2) (Fin U → ZMod 2)) :=
    {W | τ ^ (2 ^ k) ≤ subspacePotential S b W}
  have hsub_pre : E_H ∩ {H | Function.Surjective H} ⊆ LinearMap.ker ⁻¹' E_W := by
    intro H ⟨hT_le, hH_surj⟩
    obtain ⟨y, hy⟩ := (real_le_maxLoad_iff S H T).mp hT_le
    have hheavy := heavy_bin_potential S hb_gt1 H hH_surj y hy
    rw [hbT_div] at hheavy
    exact hτ_pow_le.trans hheavy
  have hprob_le_flag :
      ((uniformSurjectiveLinearMap U ℓ hℓU).toOuterMeasure E_H).toReal ≤
        ((uniformFlag U k hkU).toMeasure).real
          {V : SubspaceFlag U k | τ ^ (2 ^ k) ≤ potential S b (Fin.last k) V} := by
    rw [uniformSurjectiveLinearMap_toOuterMeasure_eq_inter_surj hℓU E_H]
    have hmono :
        ((uniformSurjectiveLinearMap U ℓ hℓU).toOuterMeasure
          (E_H ∩ {H | Function.Surjective H})).toReal ≤
        ((uniformSurjectiveLinearMap U ℓ hℓU).toOuterMeasure (LinearMap.ker ⁻¹' E_W)).toReal :=
      (ENNReal.toReal_le_toReal
        (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)).mpr
        ((uniformSurjectiveLinearMap U ℓ hℓU).toOuterMeasure.mono hsub_pre)
    have hmap1 :
        (uniformSurjectiveLinearMap U ℓ hℓU).toOuterMeasure (LinearMap.ker ⁻¹' E_W) =
          ((uniformSurjectiveLinearMap U ℓ hℓU).map LinearMap.ker).toOuterMeasure E_W :=
      (PMF.toOuterMeasure_map_apply (p := uniformSurjectiveLinearMap U ℓ hℓU)
        LinearMap.ker E_W).symm
    have hlaw := uniformSurjectiveLinearMap_map_ker_eq_uniformFlag_map_last hℓU
    have hmap2 :
        ((uniformFlag U k hkU).map (fun V ↦ V.subspace (Fin.last k))).toOuterMeasure E_W =
          (uniformFlag U k hkU).toOuterMeasure
            ((fun V : SubspaceFlag U k ↦ V.subspace (Fin.last k)) ⁻¹' E_W) :=
      PMF.toOuterMeasure_map_apply (p := uniformFlag U k hkU)
        (fun V : SubspaceFlag U k ↦ V.subspace (Fin.last k)) E_W
    have hpre_eq :
        ((fun V : SubspaceFlag U k ↦ V.subspace (Fin.last k)) ⁻¹' E_W) =
          {V : SubspaceFlag U k | τ ^ (2 ^ k) ≤ potential S b (Fin.last k) V} := by
      ext V
      simp [E_W, potential_eq]
    have hmeas_eq :
        ((uniformFlag U k hkU).toMeasure).real
            {V : SubspaceFlag U k | τ ^ (2 ^ k) ≤ potential S b (Fin.last k) V} =
          ((uniformFlag U k hkU).toOuterMeasure
            {V : SubspaceFlag U k | τ ^ (2 ^ k) ≤ potential S b (Fin.last k) V}).toReal := by
      rw [MeasureTheory.measureReal_def,
        PMF.toMeasure_apply_eq_toOuterMeasure_apply (uniformFlag U k hkU) MeasurableSet.of_discrete]
    rw [hmeas_eq, ← hpre_eq, ← hmap2, ← hlaw, ← hmap1]
    exact hmono
  -- Step 2: apply Lemma 6 (`quadratic_potential_tail`) on `uniformFlag`
  have htail := quadratic_potential_tail (μ := (uniformFlag U k hkU).toMeasure)
    (X := fun j ↦ potential S b j) (x₀ := x₀) (τ := τ)
    hx₀_gt1
    (fun V ↦ by rw [potential_zero_eq, hcard])
    (fun j _ _ ↦ MeasurableSet.of_discrete)
    (fun j ↦ MeasureTheory.Integrable.of_finite)
    (fun i V ↦ potential_evolution_growth S hb_gt1 i V)
    (fun i ↦ potential_evolution_condExp hkU S b i)
    hτ_cond
  -- Step 3: simplify `48 ((x₀ - 1) / (τ - 1))²`
  have hratio_le : (x₀ - 1) / (τ - 1) ≤ Real.exp 1 * lam * n ^ (1 / T) / T := by
    have hτsub : τ - 1 = T / (2 : ℝ) ^ k := by simp [τ]
    rw [hτsub]
    calc (x₀ - 1) / (T / (2 : ℝ) ^ k)
        ≤ (lam * b / (2 : ℝ) ^ k) / (T / (2 : ℝ) ^ k) :=
          div_le_div_of_nonneg_right hx₀_sub_le (by positivity)
      _ = Real.exp 1 * lam * n ^ (1 / T) / T := by
          simp only [b]
          field_simp [(by positivity : (2 : ℝ) ^ k ≠ 0), hT.ne']
  have hratio_nonneg : 0 ≤ (x₀ - 1) / (τ - 1) := by
    have hτsub : 0 < τ - 1 := by
      have : 0 < T / (2 : ℝ) ^ k := by positivity
      linarith
    exact div_nonneg (by linarith) hτsub.le
  have hsq_le : ((x₀ - 1) / (τ - 1)) ^ 2 ≤ (Real.exp 1 * lam * n ^ (1 / T) / T) ^ 2 :=
    sq_le_sq' (by linarith) hratio_le
  calc ((uniformSurjectiveLinearMap U ℓ hℓU).toOuterMeasure E_H).toReal
      ≤ ((uniformFlag U k hkU).toMeasure).real
          {V : SubspaceFlag U k | τ ^ (2 ^ k) ≤ potential S b (Fin.last k) V} := hprob_le_flag
    _ ≤ 48 * ((x₀ - 1) / (τ - 1)) ^ 2 := htail
    _ ≤ 48 * (Real.exp 1 * lam * n ^ (1 / T) / T) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_le (by norm_num)
    _ = 48 * Real.exp 1 ^ 2 * (lam * n ^ (1 / T) / T) ^ 2 := by ring

/-- **Proposition 15 (`prop:general-surjective`)**: Surjective tail bound for `m` keys and
`n = 2^ℓ` bins. There exist absolute constants `C₀, D₀ > 0` such that for any `U ≥ ℓ`,
any `S ⊆ 𝔽₂^U` of size `m`, and any `T > 0` satisfying `T ≥ D₀ λ n^{1/T}` (with `λ = m / 2^ℓ`),
`Pr_H[M(S, H) ≥ T] ≤ C₀ (λ n^{1/T} / T)²` for a uniformly random surjective linear map
`H : 𝔽₂^U → 𝔽₂^ℓ`. -/
theorem surjective_maxLoad_tail_general :
    ∃ C₀ D₀ : ℝ, 0 < C₀ ∧ 0 < D₀ ∧
      ∀ {U ℓ m : ℕ} (hℓU : ℓ ≤ U) (S : Finset (Fin U → ZMod 2)) (_hcard : S.card = m)
        {T : ℝ} (_hT : 0 < T),
        D₀ * ((m : ℝ) / (2 : ℝ) ^ ℓ) * ((2 : ℝ) ^ ℓ) ^ (1 / T) ≤ T →
          ((uniformSurjectiveLinearMap U ℓ hℓU).toOuterMeasure
              {H | T ≤ (maxLoad S H : ℝ)}).toReal ≤
            C₀ * (((m : ℝ) / (2 : ℝ) ^ ℓ) * ((2 : ℝ) ^ ℓ) ^ (1 / T) / T) ^ 2 :=
  ⟨48 * Real.exp 1 ^ 2, 4 * Real.exp 1, by positivity, by positivity,
    fun {_ _ _} hℓU S hcard {_} hT hcond ↦
      surjective_maxLoad_tail_general_explicit hℓU S hcard hT hcond⟩

/-! ### Proposition 8: Surjective base-optimized tail (balanced case `m = 2^ℓ`) -/

private lemma balanced_rpow_identity {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {R : ℝ} (hR : 1 < R) :
    let T : ℝ := R * ((ℓ : ℝ) / Real.logb 2 (ℓ : ℝ))
    0 < T ∧
    ((2 : ℝ) ^ ℓ) ^ (1 / T) = (ℓ : ℝ) ^ (1 / R) ∧
    ((ℓ : ℝ) ^ (1 / R) / T) ^ 2 =
      (Real.log (ℓ : ℝ)) ^ 2 / ((Real.log 2) ^ 2 * (R ^ 2 * (ℓ : ℝ) ^ (2 - 2 / R))) := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hℓ_gt1 : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 1 < ℓ)
  have hlogℓ_pos : 0 < Real.log (ℓ : ℝ) := Real.log_pos hℓ_gt1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogb_eq : Real.logb 2 (ℓ : ℝ) = Real.log (ℓ : ℝ) / Real.log 2 := rfl
  have hlogb_pos : 0 < Real.logb 2 (ℓ : ℝ) := by
    rw [hlogb_eq]
    exact div_pos hlogℓ_pos hlog2_pos
  have hR_pos : 0 < R := by linarith
  intro T
  have hT_pos : 0 < T := mul_pos hR_pos (div_pos hℓ_pos hlogb_pos)
  have hT_eq : T = R * (ℓ : ℝ) * Real.log 2 / Real.log (ℓ : ℝ) := by
    simp only [T, hlogb_eq]
    field_simp [hlog2_pos.ne', hlogℓ_pos.ne']
  have hpow_eq : ((2 : ℝ) ^ ℓ) ^ (1 / T) = (ℓ : ℝ) ^ (1 / R) := by
    rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ ℓ),
      Real.rpow_def_of_pos hℓ_pos, Real.log_pow]
    congr 1
    rw [hT_eq]
    field_simp [hR_pos.ne', hℓ_pos.ne', hlog2_pos.ne', hlogℓ_pos.ne']
  have hsq_eq : ((ℓ : ℝ) ^ (1 / R) / T) ^ 2 =
      (Real.log (ℓ : ℝ)) ^ 2 / ((Real.log 2) ^ 2 * (R ^ 2 * (ℓ : ℝ) ^ (2 - 2 / R))) := by
    have hrpow_div : ((ℓ : ℝ) ^ (1 / R) / (ℓ : ℝ)) ^ 2 = ((ℓ : ℝ) ^ (2 - 2 / R))⁻¹ := by
      have h1 : (ℓ : ℝ) ^ (1 / R) / (ℓ : ℝ) = (ℓ : ℝ) ^ (1 / R - 1) := by
        conv_lhs => rhs; rw [← Real.rpow_one (ℓ : ℝ)]
        exact (Real.rpow_sub hℓ_pos (1 / R) 1).symm
      rw [h1, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hℓ_pos.le, ← Real.rpow_neg hℓ_pos.le]
      congr 1
      push_cast
      ring
    calc ((ℓ : ℝ) ^ (1 / R) / T) ^ 2
        = ((Real.log (ℓ : ℝ)) / (Real.log 2 * R)) ^ 2 * ((ℓ : ℝ) ^ (1 / R) / (ℓ : ℝ)) ^ 2 := by
          rw [hT_eq]
          field_simp [hR_pos.ne', hℓ_pos.ne', hlog2_pos.ne', hlogℓ_pos.ne']
      _ = ((Real.log (ℓ : ℝ)) / (Real.log 2 * R)) ^ 2 * ((ℓ : ℝ) ^ (2 - 2 / R))⁻¹ := by
          rw [hrpow_div]
      _ = (Real.log (ℓ : ℝ)) ^ 2 / ((Real.log 2) ^ 2 * (R ^ 2 * (ℓ : ℝ) ^ (2 - 2 / R))) := by
          have hrpos : 0 < (ℓ : ℝ) ^ (2 - 2 / R) := Real.rpow_pos_of_pos hℓ_pos _
          field_simp [hlog2_pos.ne', hR_pos.ne', hrpos.ne']
  exact ⟨hT_pos, hpow_eq, hsq_eq⟩

private lemma balanced_cond_equiv {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {R c : ℝ} (hR : 1 < R) :
    c / Real.log 2 * Real.log (ℓ : ℝ) ≤ R * (ℓ : ℝ) ^ (1 - 1 / R) ↔
      c * (ℓ : ℝ) ^ (1 / R) ≤ R * ((ℓ : ℝ) / Real.logb 2 (ℓ : ℝ)) := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hℓ_gt1 : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 1 < ℓ)
  have hlogℓ_pos : 0 < Real.log (ℓ : ℝ) := Real.log_pos hℓ_gt1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrpow_pos : 0 < (ℓ : ℝ) ^ (1 / R) := Real.rpow_pos_of_pos hℓ_pos _
  have hsplit : (ℓ : ℝ) ^ (1 - 1 / R) * (ℓ : ℝ) ^ (1 / R) = (ℓ : ℝ) := by
    rw [← Real.rpow_add hℓ_pos, sub_add_cancel, Real.rpow_one]
  have hT_eq : R * ((ℓ : ℝ) / Real.logb 2 (ℓ : ℝ)) =
      R * (ℓ : ℝ) * Real.log 2 / Real.log (ℓ : ℝ) := by
    rw [Real.logb]
    field_simp [hlog2_pos.ne', hlogℓ_pos.ne']
  rw [hT_eq, le_div_iff₀ hlogℓ_pos]
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (mul_pos hlog2_pos hrpow_pos).le
    have hlhs : c / Real.log 2 * Real.log (ℓ : ℝ) * (Real.log 2 * (ℓ : ℝ) ^ (1 / R)) =
        c * (ℓ : ℝ) ^ (1 / R) * Real.log (ℓ : ℝ) := by
      field_simp [hlog2_pos.ne']
    have hrhs : R * (ℓ : ℝ) ^ (1 - 1 / R) * (Real.log 2 * (ℓ : ℝ) ^ (1 / R)) =
        R * (ℓ : ℝ) * Real.log 2 := by
      calc R * (ℓ : ℝ) ^ (1 - 1 / R) * (Real.log 2 * (ℓ : ℝ) ^ (1 / R))
          = R * ((ℓ : ℝ) ^ (1 - 1 / R) * (ℓ : ℝ) ^ (1 / R)) * Real.log 2 := by ring
        _ = R * (ℓ : ℝ) * Real.log 2 := by rw [hsplit]
    linarith
  · intro h
    have h1 : c / Real.log 2 * Real.log (ℓ : ℝ) * (Real.log 2 * (ℓ : ℝ) ^ (1 / R)) ≤
        R * (ℓ : ℝ) ^ (1 - 1 / R) * (Real.log 2 * (ℓ : ℝ) ^ (1 / R)) := by
      have hlhs : c / Real.log 2 * Real.log (ℓ : ℝ) * (Real.log 2 * (ℓ : ℝ) ^ (1 / R)) =
          c * (ℓ : ℝ) ^ (1 / R) * Real.log (ℓ : ℝ) := by
        field_simp [hlog2_pos.ne']
      have hrhs : R * (ℓ : ℝ) ^ (1 - 1 / R) * (Real.log 2 * (ℓ : ℝ) ^ (1 / R)) =
          R * (ℓ : ℝ) * Real.log 2 := by
        calc R * (ℓ : ℝ) ^ (1 - 1 / R) * (Real.log 2 * (ℓ : ℝ) ^ (1 / R))
            = R * ((ℓ : ℝ) ^ (1 - 1 / R) * (ℓ : ℝ) ^ (1 / R)) * Real.log 2 := by ring
          _ = R * (ℓ : ℝ) * Real.log 2 := by rw [hsplit]
      linarith
    exact le_of_mul_le_mul_right h1 (mul_pos hlog2_pos hrpow_pos)

/-- **Proposition 8 (`prop:surjective`)**: Surjective base-optimized tail bound in the balanced
case `|S| = 2^ℓ`. There exist absolute constants `C₀, D₀ > 0` and `ℓ₀` such that for all `ℓ ≥ ℓ₀`,
`U ≥ ℓ`, `S ⊆ 𝔽₂^U` of size `2^ℓ`, and `R > 1` with `R ℓ^{1 - 1/R} ≥ D₀ ln ℓ`,
`Pr_H[M(S, H) ≥ R ℓ / log₂ ℓ] ≤ C₀ (ln ℓ)² / (R² ℓ^{2 - 2/R})`. -/
theorem surjective_maxLoad_tail :
    ∃ C₀ D₀ : ℝ, ∃ ℓ₀ : ℕ, 0 < C₀ ∧ 0 < D₀ ∧
      ∀ {U ℓ : ℕ} (hℓU : ℓ ≤ U) (_hℓ : ℓ₀ ≤ ℓ) (S : Finset (Fin U → ZMod 2))
        (_hcard : S.card = 2 ^ ℓ) {R : ℝ} (_hR : 1 < R),
        D₀ * Real.log (ℓ : ℝ) ≤ R * (ℓ : ℝ) ^ (1 - 1 / R) →
          ((uniformSurjectiveLinearMap U ℓ hℓU).toOuterMeasure
              {H | R * ((ℓ : ℝ) / Real.logb 2 (ℓ : ℝ)) ≤ (maxLoad S H : ℝ)}).toReal ≤
            C₀ * (Real.log (ℓ : ℝ)) ^ 2 / (R ^ 2 * (ℓ : ℝ) ^ (2 - 2 / R)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨48 * (Real.exp 1 / Real.log 2) ^ 2, 4 * Real.exp 1 / Real.log 2, 2,
    by positivity, by positivity, ?_⟩
  intro U ℓ hℓU hℓ S hcard R hR hcond
  obtain ⟨hT_pos, hpow_eq, hsq_eq⟩ := balanced_rpow_identity hℓ hR
  have hlam : (((2 ^ ℓ : ℕ) : ℝ) / (2 : ℝ) ^ ℓ) = 1 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity)]
  have hcond' : 4 * Real.exp 1 * (((2 ^ ℓ : ℕ) : ℝ) / (2 : ℝ) ^ ℓ) *
      ((2 : ℝ) ^ ℓ) ^ (1 / (R * ((ℓ : ℝ) / Real.logb 2 (ℓ : ℝ)))) ≤
      R * ((ℓ : ℝ) / Real.logb 2 (ℓ : ℝ)) := by
    rw [hlam, mul_one, hpow_eq]
    exact (balanced_cond_equiv hℓ hR).mp hcond
  have hgen := surjective_maxLoad_tail_general_explicit hℓU S hcard hT_pos hcond'
  rw [hlam, one_mul, hpow_eq, hsq_eq] at hgen
  refine hgen.trans_eq ?_
  have hrpos : 0 < (ℓ : ℝ) ^ (2 - 2 / R) := Real.rpow_pos_of_pos (by positivity) _
  have hR_pos : 0 < R := by linarith
  field_simp [hlog2_pos.ne', hR_pos.ne', hrpos.ne']

/-! ### Theorem 16: General tail bound for random linear maps (`m` keys, `n = 2^ℓ` bins) -/

private lemma maxLoad_tail_general_explicit {u ℓ m : ℕ} (S : Finset (Fin u → ZMod 2))
    (hcard : S.card = m) {T : ℝ} (hT : 0 < T)
    (hcond : 4 * Real.exp 1 * ((m : ℝ) / (2 : ℝ) ^ ℓ) * ((2 : ℝ) ^ ℓ) ^ (1 / T) ≤ T) :
    ((uniformLinearMap u ℓ).toOuterMeasure {h | T ≤ (maxLoad S h : ℝ)}).toReal ≤
      96 * Real.exp 1 ^ 2 *
        (((m : ℝ) / (2 : ℝ) ^ ℓ) * ((2 : ℝ) ^ ℓ) ^ (1 / T) / T) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hS : S = ∅ := Finset.card_eq_zero.mp hcard
    have hempty : ({h : (Fin u → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2) |
        T ≤ (maxLoad S h : ℝ)}) = ∅ := by
      ext h
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, hS, maxLoad_empty,
        Nat.cast_zero]
      exact hT
    rw [hempty]
    simp
  set pT : ℝ := 48 * Real.exp 1 ^ 2 *
    (((m : ℝ) / (2 : ℝ) ^ ℓ) * ((2 : ℝ) ^ ℓ) ^ (1 / T) / T) ^ 2
  have hpT_pos : 0 < pT := by
    have hrpos : 0 < ((2 : ℝ) ^ ℓ) ^ (1 / T) := Real.rpow_pos_of_pos (by positivity) _
    have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    positivity
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hpT_pos (by norm_num : (1 / 2 : ℝ) < 1)
  set U : ℕ := max u (ℓ + k)
  have huU : u ≤ U := le_max_left _ _
  have hℓU : ℓ ≤ U := (Nat.le_add_right ℓ k).trans (le_max_right _ _)
  have h2_le : (2 : ℝ) ^ ((ℓ : ℤ) - (U : ℤ)) ≤ pT := by
    have hle : (ℓ : ℤ) - (U : ℤ) ≤ -(k : ℤ) := by
      have : ℓ + k ≤ U := le_max_right _ _
      omega
    calc (2 : ℝ) ^ ((ℓ : ℤ) - (U : ℤ))
        ≤ (2 : ℝ) ^ (-(k : ℤ)) := zpow_le_zpow_right₀ (by norm_num) hle
      _ = (1 / 2 : ℝ) ^ k := by rw [zpow_neg, zpow_natCast, one_div, inv_pow]
      _ ≤ pT := hk.le
  let S' : Finset (Fin U → ZMod 2) := S.image (coordEmbed u U)
  have hS'_card : S'.card = m := by
    rw [Finset.card_image_of_injective S (coordEmbed_injective huU), hcard]
  have hlaw := uniformLinearMap_map_comp_injective (ℓ := ℓ) (coordEmbed u U)
    (coordEmbed_injective huU)
  have hprob_eq :
      ((uniformLinearMap u ℓ).toOuterMeasure {h | T ≤ (maxLoad S h : ℝ)}).toReal =
        ((uniformLinearMap U ℓ).toOuterMeasure {H | T ≤ (maxLoad S' H : ℝ)}).toReal := by
    rw [← hlaw, PMF.toOuterMeasure_map_apply]
    congr 2
    ext H
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, S',
      maxLoad_image_comp S (coordEmbed u U) (coordEmbed_injective huU) H]
  rw [hprob_eq]
  have hsplit := uniformLinearMap_toOuterMeasure_le_nonSurj_add_surj hℓU
    {H | T ≤ (maxLoad S' H : ℝ)}
  have hnonSurj :
      ((uniformLinearMap U ℓ).toOuterMeasure {H | ¬ Function.Surjective H}).toReal ≤ pT :=
    (prob_not_surjective_le U ℓ).trans h2_le
  have hsurj :
      ((uniformSurjectiveLinearMap U ℓ hℓU).toOuterMeasure
        {H | T ≤ (maxLoad S' H : ℝ)}).toReal ≤ pT :=
    surjective_maxLoad_tail_general_explicit hℓU S' hS'_card hT hcond
  have h2pT : pT + pT = 96 * Real.exp 1 ^ 2 *
      (((m : ℝ) / (2 : ℝ) ^ ℓ) * ((2 : ℝ) ^ ℓ) ^ (1 / T) / T) ^ 2 := by
    simp only [pT]
    ring
  linarith

/-- **Theorem 16 (`thm:general-tail`)**: Tail bound for `m` keys and `n = 2^ℓ` bins under a
uniformly random linear map `h : 𝔽₂^u → 𝔽₂^ℓ`. There exist absolute constants `C, D > 0` such that
for every `T > 0` with `T ≥ D λ n^{1/T}` (`λ = m / 2^ℓ`),
`Pr_h[M(S, h) ≥ T] ≤ C (λ n^{1/T} / T)²`. -/
theorem maxLoad_tail_general :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
      ∀ {u ℓ m : ℕ} (S : Finset (Fin u → ZMod 2)) (_hcard : S.card = m) {T : ℝ} (_hT : 0 < T),
        D * ((m : ℝ) / (2 : ℝ) ^ ℓ) * ((2 : ℝ) ^ ℓ) ^ (1 / T) ≤ T →
          ((uniformLinearMap u ℓ).toOuterMeasure {h | T ≤ (maxLoad S h : ℝ)}).toReal ≤
            C * (((m : ℝ) / (2 : ℝ) ^ ℓ) * ((2 : ℝ) ^ ℓ) ^ (1 / T) / T) ^ 2 :=
  ⟨96 * Real.exp 1 ^ 2, 4 * Real.exp 1, by positivity, by positivity,
    fun {_ _ _} S hcard {_} hT hcond ↦ maxLoad_tail_general_explicit S hcard hT hcond⟩

/-! ### Theorem 10: Base-optimized maximum-load tail (balanced case `|S| = 2^ℓ`) -/

private lemma maxLoad_tail_explicit {u ℓ : ℕ} (hℓ : 2 ≤ ℓ) (S : Finset (Fin u → ZMod 2))
    (hcard : S.card = 2 ^ ℓ) {R : ℝ} (hR : 1 < R)
    (hcond : 4 * Real.exp 1 / Real.log 2 * Real.log (ℓ : ℝ) ≤ R * (ℓ : ℝ) ^ (1 - 1 / R)) :
    ((uniformLinearMap u ℓ).toOuterMeasure
        {h | R * ((ℓ : ℝ) / Real.logb 2 (ℓ : ℝ)) ≤ (maxLoad S h : ℝ)}).toReal ≤
      96 * (Real.exp 1 / Real.log 2) ^ 2 *
        (Real.log (ℓ : ℝ)) ^ 2 / (R ^ 2 * (ℓ : ℝ) ^ (2 - 2 / R)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨hT_pos, hpow_eq, hsq_eq⟩ := balanced_rpow_identity hℓ hR
  have hlam : (((2 ^ ℓ : ℕ) : ℝ) / (2 : ℝ) ^ ℓ) = 1 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity)]
  have hcond' : 4 * Real.exp 1 * (((2 ^ ℓ : ℕ) : ℝ) / (2 : ℝ) ^ ℓ) *
      ((2 : ℝ) ^ ℓ) ^ (1 / (R * ((ℓ : ℝ) / Real.logb 2 (ℓ : ℝ)))) ≤
      R * ((ℓ : ℝ) / Real.logb 2 (ℓ : ℝ)) := by
    rw [hlam, mul_one, hpow_eq]
    exact (balanced_cond_equiv hℓ hR).mp hcond
  have hgen := maxLoad_tail_general_explicit S hcard hT_pos hcond'
  rw [hlam, one_mul, hpow_eq, hsq_eq] at hgen
  refine hgen.trans_eq ?_
  have hrpos : 0 < (ℓ : ℝ) ^ (2 - 2 / R) := Real.rpow_pos_of_pos (by positivity) _
  have hR_pos : 0 < R := by linarith
  field_simp [hlog2_pos.ne', hR_pos.ne', hrpos.ne']

/-- **Theorem 10 (`thm:main`, `ℓ`-form)**: Base-optimized maximum-load tail bound for a uniformly
random linear map `h : 𝔽₂^u → 𝔽₂^ℓ` on a set `S` of size `2^ℓ`. -/
theorem maxLoad_tail :
    ∃ C D : ℝ, ∃ ℓ₀ : ℕ, 0 < C ∧ 0 < D ∧
      ∀ {u ℓ : ℕ} (_hℓ : ℓ₀ ≤ ℓ) (S : Finset (Fin u → ZMod 2)) (_hcard : S.card = 2 ^ ℓ)
        {R : ℝ} (_hR : 1 < R),
        D * Real.log (ℓ : ℝ) ≤ R * (ℓ : ℝ) ^ (1 - 1 / R) →
          ((uniformLinearMap u ℓ).toOuterMeasure
              {h | R * ((ℓ : ℝ) / Real.logb 2 (ℓ : ℝ)) ≤ (maxLoad S h : ℝ)}).toReal ≤
            C * (Real.log (ℓ : ℝ)) ^ 2 / (R ^ 2 * (ℓ : ℝ) ^ (2 - 2 / R)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact ⟨96 * (Real.exp 1 / Real.log 2) ^ 2, 4 * Real.exp 1 / Real.log 2, 2,
    by positivity, by positivity,
    fun {_ _} hℓ S hcard {_} hR hcond ↦ maxLoad_tail_explicit hℓ S hcard hR hcond⟩

/-- **Theorem 10 (`thm:main`, equivalent `n = 2^ℓ` base-2 logarithm form)**: For `n = 2^ℓ`,
`Pr_h[M(S, h) ≥ R log₂ n / log₂ log₂ n] ≤ C (log₂ log₂ n)² / (R² (log₂ n)^{2 - 2/R})` whenever
`R (log₂ n)^{1 - 1/R} ≥ D log₂ log₂ n`. -/
theorem maxLoad_tail_log2 :
    ∃ C D : ℝ, ∃ ℓ₀ : ℕ, 0 < C ∧ 0 < D ∧
      ∀ {u ℓ : ℕ} (_hℓ : ℓ₀ ≤ ℓ) (S : Finset (Fin u → ZMod 2)) (_hcard : S.card = 2 ^ ℓ)
        {R : ℝ} (_hR : 1 < R),
        D * Real.logb 2 (Real.logb 2 ((2 ^ ℓ : ℕ) : ℝ)) ≤
            R * (Real.logb 2 ((2 ^ ℓ : ℕ) : ℝ)) ^ (1 - 1 / R) →
          ((uniformLinearMap u ℓ).toOuterMeasure
              {h | R * (Real.logb 2 ((2 ^ ℓ : ℕ) : ℝ) /
                Real.logb 2 (Real.logb 2 ((2 ^ ℓ : ℕ) : ℝ))) ≤ (maxLoad S h : ℝ)}).toReal ≤
            C * (Real.logb 2 (Real.logb 2 ((2 ^ ℓ : ℕ) : ℝ))) ^ 2 /
              (R ^ 2 * (Real.logb 2 ((2 ^ ℓ : ℕ) : ℝ)) ^ (2 - 2 / R)) := by
  refine ⟨96 * Real.exp 1 ^ 2, 4 * Real.exp 1, 2, by positivity, by positivity, ?_⟩
  intro u ℓ hℓ S hcard R hR hcond
  have hlogn : Real.logb 2 ((2 ^ ℓ : ℕ) : ℝ) = (ℓ : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_two_pow]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hloglog : Real.logb 2 (ℓ : ℝ) = Real.log (ℓ : ℝ) / Real.log 2 := rfl
  rw [hlogn] at hcond ⊢
  have hcond' : 4 * Real.exp 1 / Real.log 2 * Real.log (ℓ : ℝ) ≤ R * (ℓ : ℝ) ^ (1 - 1 / R) := by
    rw [hloglog] at hcond
    linarith [show 4 * Real.exp 1 * (Real.log (ℓ : ℝ) / Real.log 2) =
      4 * Real.exp 1 / Real.log 2 * Real.log (ℓ : ℝ) by ring]
  have hmain := maxLoad_tail_explicit hℓ S hcard hR hcond'
  refine hmain.trans_eq ?_
  rw [hloglog]
  have hrpos : 0 < (ℓ : ℝ) ^ (2 - 2 / R) := Real.rpow_pos_of_pos (by positivity) _
  have hR_pos : 0 < R := by linarith
  field_simp [hlog2_pos.ne', hR_pos.ne', hrpos.ne']

/-! ### Corollary 17: Fully independent scale `t(m, n)` and tail comparison -/

/-- Existence and uniqueness of the fully independent large-load scale `t > 0` solving
`t ln(t / (e λ)) = ln(2^ℓ)` for any `m ≥ 1` and `ℓ : ℕ` (with `λ = m / 2^ℓ`). -/
theorem existsUnique_pos_indepScale {m ℓ : ℕ} (hm : 0 < m) :
    ∃! t : ℝ, 0 < t ∧
      t * Real.log (t / (Real.exp 1 * ((m : ℝ) / (2 : ℝ) ^ ℓ))) = Real.log ((2 : ℝ) ^ ℓ) := by
  set n : ℝ := (2 : ℝ) ^ ℓ
  have hn_ge1 : 1 ≤ n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hlogn_nonneg : 0 ≤ Real.log n := Real.log_nonneg hn_ge1
  set lam : ℝ := (m : ℝ) / n
  have hlam_pos : 0 < lam := div_pos (Nat.cast_pos.mpr hm) (by positivity)
  set a : ℝ := Real.exp 1 * lam
  have ha_pos : 0 < a := mul_pos (Real.exp_pos 1) hlam_pos
  let g : ℝ → ℝ := fun t ↦ t * Real.log (t / a)
  have hg_strictMono : StrictMonoOn g (Set.Ici a) := by
    intro t₁ ht₁ t₂ ht₂ hlt
    have ht₁_pos : 0 < t₁ := ha_pos.trans_le ht₁
    have ht₂_pos : 0 < t₂ := ht₁_pos.trans hlt
    have h1 : 1 ≤ t₁ / a := (one_le_div ha_pos).mpr ht₁
    have hlog1 : 0 ≤ Real.log (t₁ / a) := Real.log_nonneg h1
    have hlog_lt : Real.log (t₁ / a) < Real.log (t₂ / a) :=
      Real.log_lt_log (div_pos ht₁_pos ha_pos) (div_lt_div_of_pos_right hlt ha_pos)
    have hmul1 : t₁ * Real.log (t₁ / a) ≤ t₂ * Real.log (t₁ / a) :=
      mul_le_mul_of_nonneg_right hlt.le hlog1
    have hmul2 : t₂ * Real.log (t₁ / a) < t₂ * Real.log (t₂ / a) :=
      mul_lt_mul_of_pos_left hlog_lt ht₂_pos
    exact hmul1.trans_lt hmul2
  have hg_neg : ∀ {t : ℝ}, 0 < t → t < a → g t < 0 := by
    intro t ht hta
    have hlt1 : t / a < 1 := (div_lt_one ha_pos).mpr hta
    have hlog_neg : Real.log (t / a) < 0 := Real.log_neg (div_pos ht ha_pos) hlt1
    exact mul_neg_of_pos_of_neg ht hlog_neg
  set M : ℝ := max (Real.exp 1 * a) (Real.log n + 1)
  have haM : a ≤ M := by
    have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    exact (le_mul_of_one_le_left ha_pos.le he1).trans (le_max_left _ _)
  have hg_a : g a = 0 := by
    simp [g, div_self ha_pos.ne']
  have hg_M : Real.log n ≤ g M := by
    have hM1 : Real.exp 1 * a ≤ M := le_max_left _ _
    have hM2 : Real.log n + 1 ≤ M := le_max_right _ _
    have hdiv_ge : Real.exp 1 ≤ M / a := (le_div_iff₀ ha_pos).mpr hM1
    have hlog_ge : 1 ≤ Real.log (M / a) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (M / a) := Real.log_le_log (Real.exp_pos 1) hdiv_ge
    have hM_nonneg : 0 ≤ M := ha_pos.le.trans haM
    calc Real.log n ≤ M := by linarith
      _ = M * 1 := (mul_one M).symm
      _ ≤ M * Real.log (M / a) := mul_le_mul_of_nonneg_left hlog_ge hM_nonneg
  have hcont : ContinuousOn g (Set.Icc a M) := by
    refine continuousOn_id.mul (Real.continuousOn_log.comp (continuousOn_id.div_const a) ?_)
    intro t ht
    have ht_pos : 0 < t := ha_pos.trans_le ht.1
    exact (div_pos ht_pos ha_pos).ne'
  have hmem : Real.log n ∈ Set.Icc (g a) (g M) := ⟨hg_a.symm ▸ hlogn_nonneg, hg_M⟩
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc haM hcont hmem
  refine ⟨t₀, ⟨ha_pos.trans_le ht₀_mem.1, ht₀_eq⟩, ?_⟩
  intro t ⟨ht_pos, ht_eq⟩
  have ht_ge_a : a ≤ t := by
    by_contra hlt
    push Not at hlt
    have := hg_neg ht_pos hlt
    linarith
  exact hg_strictMono.injOn ht_ge_a ht₀_mem.1 (ht_eq.trans ht₀_eq.symm)

private lemma maxLoad_tail_indepScale_explicit {u ℓ m : ℕ} (hm : 0 < m)
    (S : Finset (Fin u → ZMod 2)) (hcard : S.card = m) {t R : ℝ} (ht : 0 < t)
    (hscale : t * Real.log (t / (Real.exp 1 * ((m : ℝ) / (2 : ℝ) ^ ℓ))) =
      Real.log ((2 : ℝ) ^ ℓ))
    (hR : 1 < R)
    (hcond : 4 * Real.exp 1 ≤ R * (t / ((m : ℝ) / (2 : ℝ) ^ ℓ)) ^ (1 - 1 / R)) :
    ((uniformLinearMap u ℓ).toOuterMeasure {h | R * t ≤ (maxLoad S h : ℝ)}).toReal ≤
      96 * Real.exp 1 ^ 2 / R ^ 2 * (((m : ℝ) / (2 : ℝ) ^ ℓ) / t) ^ (2 - 2 / R) := by
  set n : ℝ := (2 : ℝ) ^ ℓ
  have hn_pos : 0 < n := by positivity
  set lam : ℝ := (m : ℝ) / n
  have hlam_pos : 0 < lam := div_pos (Nat.cast_pos.mpr hm) hn_pos
  have hR_pos : 0 < R := by linarith
  have hT_pos : 0 < R * t := mul_pos hR_pos ht
  have hratio_pos : 0 < t / (Real.exp 1 * lam) := div_pos ht (mul_pos (Real.exp_pos 1) hlam_pos)
  have hpow_eq : n ^ (1 / (R * t)) = (t / (Real.exp 1 * lam)) ^ (1 / R) := by
    rw [Real.rpow_def_of_pos hn_pos, Real.rpow_def_of_pos hratio_pos]
    congr 1
    rw [← hscale]
    field_simp [hR_pos.ne', ht.ne']
  have hpow_le : n ^ (1 / (R * t)) ≤ (t / lam) ^ (1 / R) := by
    rw [hpow_eq]
    have hle : t / (Real.exp 1 * lam) ≤ t / lam := by
      have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      have hmul : lam ≤ Real.exp 1 * lam := le_mul_of_one_le_left hlam_pos.le he1
      exact div_le_div_of_nonneg_left ht.le hlam_pos hmul
    exact Real.rpow_le_rpow hratio_pos.le hle (by positivity)
  have hcond_T : 4 * Real.exp 1 * lam * n ^ (1 / (R * t)) ≤ R * t := by
    have hsplit : (t / lam) ^ (1 - 1 / R) * (t / lam) ^ (1 / R) = t / lam := by
      rw [← Real.rpow_add (div_pos ht hlam_pos), sub_add_cancel, Real.rpow_one]
    have hmul_cond : 4 * Real.exp 1 * (t / lam) ^ (1 / R) ≤ R * (t / lam) := by
      have h1 := mul_le_mul_of_nonneg_right hcond
        (Real.rpow_nonneg (div_pos ht hlam_pos).le (1 / R))
      calc 4 * Real.exp 1 * (t / lam) ^ (1 / R)
          ≤ R * (t / lam) ^ (1 - 1 / R) * (t / lam) ^ (1 / R) := h1
        _ = R * ((t / lam) ^ (1 - 1 / R) * (t / lam) ^ (1 / R)) := by ring
        _ = R * (t / lam) := by rw [hsplit]
    have hstep : 4 * Real.exp 1 * lam * (t / lam) ^ (1 / R) ≤ R * t := by
      have h1 := mul_le_mul_of_nonneg_right hmul_cond hlam_pos.le
      have hrhs : R * (t / lam) * lam = R * t := by field_simp [hlam_pos.ne']
      linarith
    calc 4 * Real.exp 1 * lam * n ^ (1 / (R * t))
        ≤ 4 * Real.exp 1 * lam * (t / lam) ^ (1 / R) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ ≤ R * t := hstep
  have hgen := maxLoad_tail_general_explicit S hcard hT_pos hcond_T
  have hratio_le : lam * n ^ (1 / (R * t)) / (R * t) ≤
      (1 / R) * (lam / t) ^ (1 - 1 / R) := by
    have h1 : lam * n ^ (1 / (R * t)) / (R * t) ≤
        lam * (t / lam) ^ (1 / R) / (R * t) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hlam_pos.le) hT_pos.le
    refine h1.trans_eq ?_
    have hinv : (t / lam) ^ (1 / R) = (lam / t) ^ (-(1 / R)) := by
      rw [Real.rpow_neg (div_pos hlam_pos ht).le, ← Real.inv_rpow (div_pos hlam_pos ht).le,
        inv_div]
    have hcombine : (lam / t) * (lam / t) ^ (-(1 / R)) = (lam / t) ^ (1 - 1 / R) := by
      conv_lhs => lhs; rw [← Real.rpow_one (lam / t)]
      rw [← Real.rpow_add (div_pos hlam_pos ht), sub_eq_add_neg]
    calc lam * (t / lam) ^ (1 / R) / (R * t)
        = (1 / R) * ((lam / t) * (t / lam) ^ (1 / R)) := by field_simp [hR_pos.ne', ht.ne']
      _ = (1 / R) * ((lam / t) * (lam / t) ^ (-(1 / R))) := by rw [hinv]
      _ = (1 / R) * (lam / t) ^ (1 - 1 / R) := by rw [hcombine]
  have hsq_le : (lam * n ^ (1 / (R * t)) / (R * t)) ^ 2 ≤
      (1 / R ^ 2) * (lam / t) ^ (2 - 2 / R) := by
    have hnonneg : 0 ≤ lam * n ^ (1 / (R * t)) / (R * t) := by
      have : 0 ≤ n ^ (1 / (R * t)) := Real.rpow_nonneg hn_pos.le _
      positivity
    have hsq := sq_le_sq' (by linarith) hratio_le
    refine hsq.trans_eq ?_
    rw [mul_pow, div_pow, one_pow, ← Real.rpow_natCast ((lam / t) ^ (1 - 1 / R)) 2,
      ← Real.rpow_mul (div_pos hlam_pos ht).le]
    congr 2
    push_cast
    ring
  calc ((uniformLinearMap u ℓ).toOuterMeasure {h | R * t ≤ (maxLoad S h : ℝ)}).toReal
      ≤ 96 * Real.exp 1 ^ 2 * (lam * n ^ (1 / (R * t)) / (R * t)) ^ 2 := hgen
    _ ≤ 96 * Real.exp 1 ^ 2 * ((1 / R ^ 2) * (lam / t) ^ (2 - 2 / R)) :=
        mul_le_mul_of_nonneg_left hsq_le (by positivity)
    _ = 96 * Real.exp 1 ^ 2 / R ^ 2 * (lam / t) ^ (2 - 2 / R) := by ring

/-- **Corollary 17 (`cor:general-comparison`)**: Comparison with the fully independent scale
`t = t(m, n)` defined by `t ln(t / (e λ)) = ln(2^ℓ)` (`λ = m / 2^ℓ`). There exist absolute
constants `C, D > 0` such that for every `R > 1` satisfying `R (t / λ)^{1 - 1/R} ≥ D`,
`Pr_h[M(S, h) ≥ R t] ≤ (C / R²) (λ / t)^{2 - 2/R}`. -/
theorem maxLoad_tail_indepScale :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
      ∀ {u ℓ m : ℕ} (_hm : 0 < m) (S : Finset (Fin u → ZMod 2)) (_hcard : S.card = m)
        {t R : ℝ} (_ht : 0 < t)
        (_hscale : t * Real.log (t / (Real.exp 1 * ((m : ℝ) / (2 : ℝ) ^ ℓ))) =
          Real.log ((2 : ℝ) ^ ℓ))
        (_hR : 1 < R),
        D ≤ R * (t / ((m : ℝ) / (2 : ℝ) ^ ℓ)) ^ (1 - 1 / R) →
          ((uniformLinearMap u ℓ).toOuterMeasure {h | R * t ≤ (maxLoad S h : ℝ)}).toReal ≤
            C / R ^ 2 * (((m : ℝ) / (2 : ℝ) ^ ℓ) / t) ^ (2 - 2 / R) :=
  ⟨96 * Real.exp 1 ^ 2, 4 * Real.exp 1, by positivity, by positivity,
    fun {_ _ _} hm S hcard {_ _} ht hscale hR hcond ↦
      maxLoad_tail_indepScale_explicit hm S hcard ht hscale hR hcond⟩

/-! ### Tail-integral expectation helper -/

private lemma expect_le_split_integral {α : Type*} [Fintype α] (p : PMF α) (X : α → ℕ)
    {B : ℕ} (hB : ∀ h, X h ≤ B) {A M : ℝ} (hAM : A ≤ M) (hBM : (B : ℝ) ≤ M)
    {f : ℝ → ℝ} (hf_int : IntervalIntegrable f MeasureTheory.volume A M)
    (hf_bound : ∀ t ∈ Set.Icc A M, (p.toOuterMeasure {h | t ≤ (X h : ℝ)}).toReal ≤ f t) :
    ∑ h : α, (p h).toReal * (X h : ℝ) ≤ A + ∫ t in A..M, f t := by
  classical
  let ind : α → ℝ → ℝ := fun h ↦ (Set.Iic (X h : ℝ)).indicator (fun _ ↦ (1 : ℝ))
  have hind_props : ∀ h : α,
      IntervalIntegrable (ind h) MeasureTheory.volume A M ∧
      (X h : ℝ) ≤ A + ∫ t in A..M, ind h t := by
    intro h
    set c : ℝ := max A (X h : ℝ)
    have hAc : A ≤ c := le_max_left _ _
    have hcM : c ≤ M := max_le hAM ((Nat.cast_le.mpr (hB h)).trans hBM)
    have h1_ae : Set.EqOn (ind h) (fun _ ↦ (1 : ℝ)) (Set.Ioc A c) := by
      intro t ht
      have htx : t ≤ (X h : ℝ) := by
        have hlt : A < c := ht.1.trans_le ht.2
        have hcx : c = (X h : ℝ) := max_eq_right_of_lt (by
          by_contra hle
          push Not at hle
          have : c = A := max_eq_left hle
          linarith)
        exact hcx ▸ ht.2
      simp [ind, Set.indicator_of_mem (Set.mem_Iic.mpr htx)]
    have h2_ae : Set.EqOn (ind h) (fun _ ↦ (0 : ℝ)) (Set.Ioc c M) := by
      intro t ht
      have hnot : t ∉ Set.Iic (X h : ℝ) := fun hm ↦
        not_le.mpr ((le_max_right A (X h : ℝ)).trans_lt ht.1) (Set.mem_Iic.mp hm)
      simp [ind, Set.indicator_of_notMem hnot]
    have hint1 : IntervalIntegrable (ind h) MeasureTheory.volume A c :=
      (intervalIntegrable_const (c := (1 : ℝ))).congr
        (by
          intro t ht
          rw [Set.uIoc_of_le hAc] at ht
          exact (h1_ae ht).symm)
    have hint2 : IntervalIntegrable (ind h) MeasureTheory.volume c M :=
      (intervalIntegrable_const (c := (0 : ℝ))).congr
        (by
          intro t ht
          rw [Set.uIoc_of_le hcM] at ht
          exact (h2_ae ht).symm)
    have hint : IntervalIntegrable (ind h) MeasureTheory.volume A M := hint1.trans hint2
    have hval1 : ∫ t in A..c, ind h t = c - A := by
      have heq : ∫ t in A..c, ind h t = ∫ _t in A..c, (1 : ℝ) :=
        intervalIntegral.integral_congr_ae
          (Filter.Eventually.of_forall fun t ht ↦ h1_ae (by rwa [Set.uIoc_of_le hAc] at ht))
      rw [heq, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    have hval2 : ∫ t in c..M, ind h t = 0 := by
      have heq : ∫ t in c..M, ind h t = ∫ _t in c..M, (0 : ℝ) :=
        intervalIntegral.integral_congr_ae
          (Filter.Eventually.of_forall fun t ht ↦ h2_ae (by rwa [Set.uIoc_of_le hcM] at ht))
      rw [heq, intervalIntegral.integral_zero]
    have hval : ∫ t in A..M, ind h t = c - A := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hval1, hval2, add_zero]
    refine ⟨hint, ?_⟩
    rw [hval]
    have hle : (X h : ℝ) ≤ c := le_max_right A (X h : ℝ)
    linarith
  have hsum_p : ∑ h : α, (p h).toReal = 1 := by
    have h := p.tsum_coe
    rw [tsum_fintype] at h
    have hne : ∀ h ∈ (Finset.univ : Finset α), p h ≠ ⊤ := fun h _ ↦ p.apply_ne_top h
    rw [← ENNReal.toReal_sum hne, h, ENNReal.toReal_one]
  have hfinset_int : ∀ s : Finset α,
      IntervalIntegrable (fun t ↦ ∑ h ∈ s, (p h).toReal * ind h t) MeasureTheory.volume A M ∧
      ∑ h ∈ s, (p h).toReal * ∫ t in A..M, ind h t =
        ∫ t in A..M, (∑ h ∈ s, (p h).toReal * ind h t) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp [intervalIntegrable_const, intervalIntegral.integral_zero]
    | @insert a t ha ih =>
      have ha_int : IntervalIntegrable (fun x ↦ (p a).toReal * ind a x) MeasureTheory.volume A M :=
        (hind_props a).1.const_mul (p a).toReal
      refine ⟨?_, ?_⟩
      · simpa [Finset.sum_insert ha] using ha_int.add ih.1
      · simp_rw [Finset.sum_insert ha]
        rw [intervalIntegral.integral_add ha_int ih.1, intervalIntegral.integral_const_mul, ih.2]
  have hstep1 : ∑ h : α, (p h).toReal * (X h : ℝ) ≤
      A + ∫ t in A..M, (∑ h : α, (p h).toReal * ind h t) := by
    have hle_each : ∑ h : α, (p h).toReal * (X h : ℝ) ≤
        ∑ h : α, ((p h).toReal * A + (p h).toReal * ∫ t in A..M, ind h t) := by
      refine Finset.sum_le_sum fun h _ ↦ ?_
      have := mul_le_mul_of_nonneg_left (hind_props h).2 (ENNReal.toReal_nonneg (a := p h))
      linarith
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum_p, one_mul] at hle_each
    rw [(hfinset_int Finset.univ).2] at hle_each
    exact hle_each
  have hsum_int : IntervalIntegrable (fun t ↦ ∑ h : α, (p h).toReal * ind h t)
      MeasureTheory.volume A M := (hfinset_int Finset.univ).1
  have hptwise : ∀ t ∈ Set.Icc A M, ∑ h : α, (p h).toReal * ind h t ≤ f t := by
    intro t ht
    have hsum_eq : ∑ h : α, (p h).toReal * ind h t =
        (p.toOuterMeasure {h | t ≤ (X h : ℝ)}).toReal := by
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      by_cases hle : t ≤ (X h : ℝ)
      · have hmem : h ∈ {h | t ≤ (X h : ℝ)} := hle
        simp [ind, Set.indicator_of_mem (Set.mem_Iic.mpr hle), hmem]
      · have hmem : h ∉ {h | t ≤ (X h : ℝ)} := hle
        have hnot : t ∉ Set.Iic (X h : ℝ) := fun hm ↦ hle (Set.mem_Iic.mp hm)
        simp [ind, Set.indicator_of_notMem hnot, hmem]
    rw [hsum_eq]
    exact hf_bound t ht
  have hint_le : ∫ t in A..M, (∑ h : α, (p h).toReal * ind h t) ≤ ∫ t in A..M, f t :=
    intervalIntegral.integral_mono_on hAM hsum_int hf_int hptwise
  linarith

private lemma tail_exp_integral_le {C L a R₀ M : ℝ} (hC : 0 ≤ C) (hL : 0 < L) (ha : 0 < a)
    (hR₀ : 0 < R₀) (hAM : R₀ * L ≤ M) :
    ∫ t in (R₀ * L)..M,
        C * a ^ 2 / ((t / L) ^ 2 * Real.exp (2 * (1 - L / t) * a)) ≤
      C * L * a / 2 * Real.exp (-2 * (1 - 1 / R₀) * a) := by
  let G : ℝ → ℝ := fun t ↦ -(C * L * a / 2 * Real.exp (-2 * (1 - L / t) * a))
  have hderiv : ∀ t ∈ Set.uIcc (R₀ * L) M,
      HasDerivAt G (C * a ^ 2 / ((t / L) ^ 2 * Real.exp (2 * (1 - L / t) * a))) t := by
    intro t ht
    rw [Set.uIcc_of_le hAM] at ht
    have ht_pos : 0 < t := (mul_pos hR₀ hL).trans_le ht.1
    have hinv : HasDerivAt (fun x : ℝ ↦ L / x) (-(L / t ^ 2)) t := by
      have h := (hasDerivAt_inv ht_pos.ne').const_mul L
      convert h using 1
      · ext x; rw [div_eq_mul_inv]
      · ring
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - L / x) (L / t ^ 2) t := by
      simpa using hinv.const_sub (1 : ℝ)
    have hexp_arg : HasDerivAt (fun x : ℝ ↦ -2 * (1 - L / x) * a)
        (-2 * (L / t ^ 2) * a) t :=
      (hsub.const_mul (-2)).mul_const a
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-2 * (1 - L / x) * a))
        (Real.exp (-2 * (1 - L / t) * a) * (-2 * (L / t ^ 2) * a)) t :=
      hexp_arg.exp
    have hG : HasDerivAt G
        (-(C * L * a / 2 * (Real.exp (-2 * (1 - L / t) * a) * (-2 * (L / t ^ 2) * a)))) t :=
      (hexp.const_mul (C * L * a / 2)).neg
    refine hG.congr_deriv ?_
    have hexp_neg : Real.exp (-2 * (1 - L / t) * a) = (Real.exp (2 * (1 - L / t) * a))⁻¹ := by
      rw [← Real.exp_neg]
      congr 1
      ring
    rw [hexp_neg]
    have hexp_ne : Real.exp (2 * (1 - L / t) * a) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [ht_pos.ne', hL.ne', hexp_ne]
  have hcont : ContinuousOn
      (fun t ↦ C * a ^ 2 / ((t / L) ^ 2 * Real.exp (2 * (1 - L / t) * a)))
      (Set.uIcc (R₀ * L) M) := by
    rw [Set.uIcc_of_le hAM]
    have hdiv_cont : ContinuousOn (fun t : ℝ ↦ L / t) (Set.Icc (R₀ * L) M) :=
      continuousOn_const.div continuousOn_id fun t ht ↦ ((mul_pos hR₀ hL).trans_le ht.1).ne'
    refine continuousOn_const.div ?_ ?_
    · refine ((continuousOn_id.div_const L).pow 2).mul ?_
      refine Real.continuous_exp.comp_continuousOn ?_
      exact ((continuousOn_const.sub hdiv_cont).const_mul 2).mul continuousOn_const
    · intro t ht
      have ht_pos : 0 < t := (mul_pos hR₀ hL).trans_le ht.1
      have hpos : 0 < (t / L) ^ 2 * Real.exp (2 * (1 - L / t) * a) := by positivity
      exact hpos.ne'
  have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [hint_eq]
  have hG_M_le : G M ≤ 0 := by
    simp only [G]
    have : 0 ≤ C * L * a / 2 * Real.exp (-2 * (1 - L / M) * a) := by positivity
    linarith
  have hG_R0 : -G (R₀ * L) = C * L * a / 2 * Real.exp (-2 * (1 - 1 / R₀) * a) := by
    simp only [G, neg_neg]
    have hdiv : L / (R₀ * L) = 1 / R₀ := by field_simp [hL.ne', hR₀.ne']
    rw [hdiv]
  linarith

/-! ### Corollary 11: Second-order expectation bound in the balanced case -/

/-- **Corollary 11 (`cor:expectation`, `ℓ`-form)**: For a uniformly random linear map
`h : 𝔽₂^u → 𝔽₂^ℓ` and any `S ⊆ 𝔽₂^u` of size `2^ℓ`,
`𝔼[M(S, h)] ≤ (1 + (1 + ε ℓ) ln ln ℓ / ln ℓ) (ℓ / log₂ ℓ)` for an explicit sequence `ε ℓ → 0`. -/
theorem expected_maxLoad_second_order :
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ᶠ ℓ in Filter.atTop, ∀ {u : ℕ} (S : Finset (Fin u → ZMod 2)), S.card = 2 ^ ℓ →
        ∑' h, (uniformLinearMap u ℓ h).toReal * (maxLoad S h : ℝ) ≤
          (1 + (1 + ε ℓ) * (Real.log (Real.log (ℓ : ℝ)) / Real.log (ℓ : ℝ))) *
            ((ℓ : ℝ) / Real.logb 2 (ℓ : ℝ)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C : ℝ := 96 * (Real.exp 1 / Real.log 2) ^ 2
  set D : ℝ := 4 * Real.exp 1 / Real.log 2
  have hC_pos : 0 < C := by positivity
  have hD_pos : 0 < D := by positivity
  set F : ℝ := max 1 (Real.log D + 1)
  have hF_pos : 0 < F := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hD_le_exp : D ≤ Real.exp (F - 1) := by
    have h1 : Real.log D ≤ F - 1 := by
      have : Real.log D + 1 ≤ F := le_max_right _ _
      linarith
    calc D = Real.exp (Real.log D) := (Real.exp_log hD_pos).symm
      _ ≤ Real.exp (F - 1) := Real.exp_le_exp.mpr h1
  set K : ℝ := F + C / (2 * D ^ 2)
  refine ⟨fun ℓ ↦ K / Real.log (Real.log (ℓ : ℝ)), ?_, ?_⟩
  · have hll : Filter.Tendsto (fun ℓ : ℕ ↦ Real.log (Real.log (ℓ : ℝ)))
        Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    exact tendsto_const_nhds.div_atTop hll
  have hlog_atTop : Filter.Tendsto (fun ℓ : ℕ ↦ Real.log (ℓ : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev_log : ∀ᶠ ℓ : ℕ in Filter.atTop,
      max (Real.exp 1) (max (64 ^ 2 : ℝ) (4 * F ^ 2)) ≤ Real.log (ℓ : ℝ) :=
    hlog_atTop.eventually_ge_atTop _
  filter_upwards [Filter.eventually_ge_atTop (2 : ℕ), hev_log] with ℓ hℓ hlog_ge
  intro u S hcard
  classical
  have _ : Finite ((Fin u → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2)) :=
    Finite.of_equiv (Matrix (Fin ℓ) (Fin u) (ZMod 2)) Matrix.toLin'.toEquiv
  let _ : Fintype ((Fin u → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2)) := Fintype.ofFinite _
  rw [tsum_fintype]
  set y : ℝ := Real.log (ℓ : ℝ)
  have hy_ge_e : Real.exp 1 ≤ y := (le_max_left _ _).trans hlog_ge
  have hy_ge_64sq : (64 ^ 2 : ℝ) ≤ y :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hlog_ge
  have hy_ge_4Fsq : 4 * F ^ 2 ≤ y :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hlog_ge
  have hy_pos : 0 < y := (Real.exp_pos 1).trans_le hy_ge_e
  have hlogy_ge1 : 1 ≤ Real.log y := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log y := Real.log_le_log (Real.exp_pos 1) hy_ge_e
  have hlogy_pos : 0 < Real.log y := lt_of_lt_of_le zero_lt_one hlogy_ge1
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hlogb_pos : 0 < Real.logb 2 (ℓ : ℝ) := by
    rw [Real.logb]
    exact div_pos hy_pos hlog2_pos
  set L : ℝ := (ℓ : ℝ) / Real.logb 2 (ℓ : ℝ)
  have hL_pos : 0 < L := div_pos hℓ_pos hlogb_pos
  set R₀ : ℝ := 1 + (Real.log y + F) / y
  have hR₀_gt1 : 1 < R₀ := by
    have : 0 < (Real.log y + F) / y := div_pos (by linarith) hy_pos
    linarith
  have hR₀_pos : 0 < R₀ := by linarith
  -- Bound `(ln y + F)² ≤ y`
  have hlogy_le : Real.log y ≤ 4 * y ^ (1 / 4 : ℝ) := by
    have h1 : Real.log (y ^ (1 / 4 : ℝ)) ≤ y ^ (1 / 4 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy_pos _)
    rw [Real.log_rpow hy_pos] at h1
    linarith
  have hsq_le_y : (Real.log y + F) ^ 2 ≤ y := by
    have h1 : (Real.log y) ^ 2 ≤ 16 * y ^ (1 / 2 : ℝ) := by
      have hsq : (Real.log y) ^ 2 ≤ (4 * y ^ (1 / 4 : ℝ)) ^ 2 :=
        sq_le_sq' (by linarith [Real.rpow_nonneg hy_pos.le (1 / 4 : ℝ)]) hlogy_le
      refine hsq.trans_eq ?_
      rw [mul_pow, ← Real.rpow_natCast (y ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hy_pos.le]
      norm_num
    have hsqrt_ge : (64 : ℝ) ≤ y ^ (1 / 2 : ℝ) := by
      have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 64 ^ 2) hy_ge_64sq
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have h64 : ((64 : ℝ) ^ 2) ^ (1 / 2 : ℝ) = 64 := by
        rw [← Real.rpow_natCast (64 : ℝ) 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 64)]
        norm_num
      linarith
    have hsqrt_sq : (y ^ (1 / 2 : ℝ)) ^ 2 = y := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hy_pos.le]
      norm_num
    have h32 : 32 * y ^ (1 / 2 : ℝ) ≤ (1 / 2) * y := by
      have : 64 * y ^ (1 / 2 : ℝ) ≤ (y ^ (1 / 2 : ℝ)) ^ 2 := by nlinarith
      linarith
    have hab : (Real.log y + F) ^ 2 ≤ 2 * (Real.log y) ^ 2 + 2 * F ^ 2 := by
      nlinarith [sq_nonneg (Real.log y - F)]
    linarith
  have hexp_arg_ge : Real.log y + F - 1 ≤ (1 - 1 / R₀) * y := by
    have hid : (1 - 1 / R₀) * y = (Real.log y + F) - (Real.log y + F) ^ 2 / (R₀ * y) := by
      simp only [R₀]
      have hden : 1 + (Real.log y + F) / y ≠ 0 := by linarith
      field_simp [hden, hy_pos.ne']
      ring
    have hfrac_le1 : (Real.log y + F) ^ 2 / (R₀ * y) ≤ 1 := by
      rw [div_le_one (mul_pos hR₀_pos hy_pos)]
      nlinarith
    linarith
  have hℓ_pow_ge : D * y ≤ (ℓ : ℝ) ^ (1 - 1 / R₀) := by
    rw [Real.rpow_def_of_pos hℓ_pos, mul_comm (Real.log (ℓ : ℝ))]
    calc D * y ≤ Real.exp (F - 1) * y := mul_le_mul_of_nonneg_right hD_le_exp hy_pos.le
      _ = Real.exp (Real.log y + F - 1) := by
          rw [show Real.log y + F - 1 = Real.log y + (F - 1) by ring, Real.exp_add,
            Real.exp_log hy_pos, mul_comm]
      _ ≤ Real.exp ((1 - 1 / R₀) * y) := Real.exp_le_exp.mpr hexp_arg_ge
  -- Apply tail-integral bound on `[R₀ * L, M]`
  set M : ℝ := max (R₀ * L) ((S.card : ℕ) : ℝ)
  have hAM : R₀ * L ≤ M := le_max_left _ _
  have hBM : (S.card : ℝ) ≤ M := le_max_right _ _
  let f : ℝ → ℝ := fun t ↦ C * y ^ 2 / ((t / L) ^ 2 * Real.exp (2 * (1 - L / t) * y))
  have hf_cont : ContinuousOn f (Set.uIcc (R₀ * L) M) := by
    rw [Set.uIcc_of_le hAM]
    have hdiv_cont : ContinuousOn (fun t : ℝ ↦ L / t) (Set.Icc (R₀ * L) M) :=
      continuousOn_const.div continuousOn_id fun t ht ↦ ((mul_pos hR₀_pos hL_pos).trans_le ht.1).ne'
    refine continuousOn_const.div ?_ ?_
    · refine ((continuousOn_id.div_const L).pow 2).mul ?_
      refine Real.continuous_exp.comp_continuousOn ?_
      exact ((continuousOn_const.sub hdiv_cont).const_mul 2).mul continuousOn_const
    · intro t ht
      have ht_pos : 0 < t := (mul_pos hR₀_pos hL_pos).trans_le ht.1
      have hpos : 0 < (t / L) ^ 2 * Real.exp (2 * (1 - L / t) * y) := by positivity
      exact hpos.ne'
  have hf_bound : ∀ t ∈ Set.Icc (R₀ * L) M,
      ((uniformLinearMap u ℓ).toOuterMeasure {h | t ≤ (maxLoad S h : ℝ)}).toReal ≤ f t := by
    intro t ht
    have ht_pos : 0 < t := (mul_pos hR₀_pos hL_pos).trans_le ht.1
    set R : ℝ := t / L
    have hR_ge : R₀ ≤ R := (le_div_iff₀ hL_pos).mpr ht.1
    have hR_gt1 : 1 < R := hR₀_gt1.trans_le hR_ge
    have hR_pos : 0 < R := by linarith
    have hRL : R * L = t := div_mul_cancel₀ t hL_pos.ne'
    have hcond_R : D * y ≤ R * (ℓ : ℝ) ^ (1 - 1 / R) := by
      have hexp_mono : 1 - 1 / R₀ ≤ 1 - 1 / R := by
        have : 1 / R ≤ 1 / R₀ := one_div_le_one_div_of_le hR₀_pos hR_ge
        linarith
      have hpow_mono : (ℓ : ℝ) ^ (1 - 1 / R₀) ≤ (ℓ : ℝ) ^ (1 - 1 / R) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ ℓ)) hexp_mono
      have h1 : D * y ≤ (ℓ : ℝ) ^ (1 - 1 / R) := hℓ_pow_ge.trans hpow_mono
      have h2 : (ℓ : ℝ) ^ (1 - 1 / R) ≤ R * (ℓ : ℝ) ^ (1 - 1 / R) :=
        le_mul_of_one_le_left (Real.rpow_nonneg hℓ_pos.le _) hR_gt1.le
      exact h1.trans h2
    have htail := maxLoad_tail_explicit hℓ S hcard hR_gt1 hcond_R
    have hpow_exp : (ℓ : ℝ) ^ (2 - 2 / R) = Real.exp (2 * (1 - L / t) * y) := by
      rw [Real.rpow_def_of_pos hℓ_pos]
      congr 1
      have hdiv : L / t = 1 / R := by
        simp only [R]
        field_simp [hL_pos.ne', ht_pos.ne']
      rw [hdiv]
      ring
    have hRL' : R * ((ℓ : ℝ) / Real.logb 2 (ℓ : ℝ)) = t := hRL
    rw [hRL', hpow_exp] at htail
    exact htail
  have hexp_le := expect_le_split_integral (uniformLinearMap u ℓ) (maxLoad S)
    (maxLoad_le_card S) hAM hBM hf_cont.intervalIntegrable hf_bound
  have hint_le := tail_exp_integral_le hC_pos.le hL_pos hy_pos hR₀_pos hAM
  have htail_val_le : C * L * y / 2 * Real.exp (-2 * (1 - 1 / R₀) * y) ≤
      L * (C / (2 * D ^ 2) / y) := by
    have hexp_le' : Real.exp (-2 * (1 - 1 / R₀) * y) ≤ ((D * y) ^ 2)⁻¹ := by
      have h1 : -2 * (1 - 1 / R₀) * y ≤ -((2 : ℕ) * Real.log (D * y)) := by
        have hlogDy : Real.log (D * y) ≤ (1 - 1 / R₀) * y := by
          have := Real.log_le_log (mul_pos hD_pos hy_pos) hℓ_pow_ge
          rwa [Real.log_rpow hℓ_pos] at this
        push_cast
        linarith
      calc Real.exp (-2 * (1 - 1 / R₀) * y)
          ≤ Real.exp (-((2 : ℕ) * Real.log (D * y))) := Real.exp_le_exp.mpr h1
        _ = (Real.exp ((2 : ℕ) * Real.log (D * y)))⁻¹ := Real.exp_neg _
        _ = ((Real.exp (Real.log (D * y))) ^ 2)⁻¹ := by rw [Real.exp_nat_mul]
        _ = ((D * y) ^ 2)⁻¹ := by rw [Real.exp_log (mul_pos hD_pos hy_pos)]
    calc C * L * y / 2 * Real.exp (-2 * (1 - 1 / R₀) * y)
        ≤ C * L * y / 2 * ((D * y) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left hexp_le' (by positivity)
      _ = L * (C / (2 * D ^ 2) / y) := by
          field_simp [hD_pos.ne', hy_pos.ne']
  have hcombine : R₀ * L + L * (C / (2 * D ^ 2) / y) =
      (1 + (1 + K / Real.log y) * (Real.log y / y)) * L := by
    simp only [R₀, K]
    field_simp [hy_pos.ne', hlogy_pos.ne']
    ring
  linarith

/-- **Corollary 11 (`cor:expectation`, equivalent `n = 2^ℓ` base-2 logarithm form)**:
`𝔼[M(S, h)] ≤ (1 + (1 + δ ℓ) (log₂ log₂ log₂ n / log₂ log₂ n)) (log₂ n / log₂ log₂ n)` with
`δ ℓ → 0` as `ℓ → ∞` (`n = 2^ℓ`). -/
theorem expected_maxLoad_second_order_log2 :
    ∃ δ : ℕ → ℝ, Filter.Tendsto δ Filter.atTop (nhds 0) ∧
      ∀ᶠ ℓ in Filter.atTop, ∀ {u : ℕ} (S : Finset (Fin u → ZMod 2)), S.card = 2 ^ ℓ →
        ∑' h, (uniformLinearMap u ℓ h).toReal * (maxLoad S h : ℝ) ≤
          (1 + (1 + δ ℓ) *
              (Real.logb 2 (Real.logb 2 (Real.logb 2 ((2 ^ ℓ : ℕ) : ℝ))) /
                Real.logb 2 (Real.logb 2 ((2 ^ ℓ : ℕ) : ℝ)))) *
            (Real.logb 2 ((2 ^ ℓ : ℕ) : ℝ) /
              Real.logb 2 (Real.logb 2 ((2 ^ ℓ : ℕ) : ℝ))) := by
  obtain ⟨ε, hε_tendsto, hev⟩ := expected_maxLoad_second_order
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- Compare `(1 + ε ℓ) * (ln ln ℓ / ln ℓ)` with `(1 + δ ℓ) * (log₂ log₂ ℓ / log₂ ℓ)`
  let δ : ℕ → ℝ := fun ℓ ↦
    (1 + ε ℓ) * (1 + Real.log (Real.log 2) / Real.log (Real.logb 2 (ℓ : ℝ))) - 1
  have hδ_tendsto : Filter.Tendsto δ Filter.atTop (nhds 0) := by
    have hlogb_atTop : Filter.Tendsto (fun ℓ : ℕ ↦ Real.logb 2 (ℓ : ℝ))
        Filter.atTop Filter.atTop := by
      have h : (fun ℓ : ℕ ↦ Real.logb 2 (ℓ : ℝ)) =
          fun ℓ : ℕ ↦ Real.log (ℓ : ℝ) / Real.log 2 := by
        ext ℓ; rfl
      rw [h]
      exact (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const hlog2_pos
    have hlog_logb_atTop :
        Filter.Tendsto (fun ℓ : ℕ ↦ Real.log (Real.logb 2 (ℓ : ℝ))) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp hlogb_atTop
    have hquot : Filter.Tendsto
        (fun ℓ : ℕ ↦ Real.log (Real.log 2) / Real.log (Real.logb 2 (ℓ : ℝ)))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hlog_logb_atTop
    have h1 : Filter.Tendsto (fun ℓ : ℕ ↦ 1 + ε ℓ) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add hε_tendsto
    have h2 : Filter.Tendsto
        (fun ℓ : ℕ ↦ 1 + Real.log (Real.log 2) / Real.log (Real.logb 2 (ℓ : ℝ)))
        Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add hquot
    have h3 := (h1.mul h2).sub (tendsto_const_nhds (x := (1 : ℝ)))
    simpa [δ] using h3
  refine ⟨δ, hδ_tendsto, ?_⟩
  have hlog_atTop : Filter.Tendsto (fun ℓ : ℕ ↦ Real.log (ℓ : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev_big : ∀ᶠ ℓ : ℕ in Filter.atTop, Real.exp 1 * Real.log 2 < Real.log (ℓ : ℝ) :=
    hlog_atTop.eventually_gt_atTop _
  filter_upwards [hev, Filter.eventually_ge_atTop (2 : ℕ), hev_big] with ℓ hℓ_bound hℓ hbig
  intro u S hcard
  have hlogn : Real.logb 2 ((2 ^ ℓ : ℕ) : ℝ) = (ℓ : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_two_pow]
  rw [hlogn]
  have hlogℓ_pos : 0 < Real.log (ℓ : ℝ) := (mul_pos (Real.exp_pos 1) hlog2_pos).trans hbig
  have hlogb_eq : Real.logb 2 (ℓ : ℝ) = Real.log (ℓ : ℝ) / Real.log 2 := rfl
  have hlogb_gt_e : Real.exp 1 < Real.logb 2 (ℓ : ℝ) := by
    rw [hlogb_eq, lt_div_iff₀ hlog2_pos]
    exact hbig
  have hlogb_pos : 0 < Real.logb 2 (ℓ : ℝ) := (Real.exp_pos 1).trans hlogb_gt_e
  have hlog_logb_pos : 0 < Real.log (Real.logb 2 (ℓ : ℝ)) :=
    Real.log_pos ((Real.one_lt_exp_iff.mpr zero_lt_one).trans hlogb_gt_e)
  have hlog_logℓ_eq : Real.log (Real.log (ℓ : ℝ)) =
      Real.log (Real.logb 2 (ℓ : ℝ)) + Real.log (Real.log 2) := by
    have hmul : Real.log (ℓ : ℝ) = Real.logb 2 (ℓ : ℝ) * Real.log 2 := by
      rw [hlogb_eq, div_mul_cancel₀ _ hlog2_pos.ne']
    rw [hmul, Real.log_mul hlogb_pos.ne' hlog2_pos.ne']
  have hratio_eq :
      (1 + ε ℓ) * (Real.log (Real.log (ℓ : ℝ)) / Real.log (ℓ : ℝ)) =
        (1 + δ ℓ) * (Real.logb 2 (Real.logb 2 (ℓ : ℝ)) / Real.logb 2 (ℓ : ℝ)) := by
    have hlogb2 : Real.logb 2 (Real.logb 2 (ℓ : ℝ)) =
        Real.log (Real.logb 2 (ℓ : ℝ)) / Real.log 2 := rfl
    rw [hlogb2]
    simp only [δ, hlog_logℓ_eq, hlogb_eq]
    have hlog_logb_ne : Real.log (Real.log (ℓ : ℝ) / Real.log 2) ≠ 0 := by
      rw [← hlogb_eq]; exact hlog_logb_pos.ne'
    field_simp [hlog2_pos.ne', hlogℓ_pos.ne', hlog_logb_ne]
    ring
  rw [← hratio_eq]
  exact hℓ_bound S hcard

/-! ### Corollary 18: Expectation in the sparse large-load regime (`t / λ → ∞`) -/

/-- Quantitative uniform form of **Corollary 18 (`cor:general-expectation`)**: there exist
absolute constants `ρ₀ > 1` and `K > 0` such that whenever `m ≥ 1`, `S ⊆ 𝔽₂^u` has size `m`,
`t > 0` satisfies `t ln(t / (e λ)) = ln(2^ℓ)` (`λ = m / 2^ℓ`), and `t / λ ≥ ρ₀`,
`𝔼[M(S, h)] ≤ (1 + K / ln(t / λ)) t`. -/
theorem expected_maxLoad_sparse_quantitative :
    ∃ ρ₀ K : ℝ, 1 < ρ₀ ∧ 0 < K ∧
      ∀ {u ℓ m : ℕ} (_hm : 0 < m) (S : Finset (Fin u → ZMod 2)) (_hcard : S.card = m)
        {t : ℝ} (_ht : 0 < t)
        (_hscale : t * Real.log (t / (Real.exp 1 * ((m : ℝ) / (2 : ℝ) ^ ℓ))) =
          Real.log ((2 : ℝ) ^ ℓ)),
        ρ₀ ≤ t / ((m : ℝ) / (2 : ℝ) ^ ℓ) →
          ∑' h, (uniformLinearMap u ℓ h).toReal * (maxLoad S h : ℝ) ≤
            (1 + K / Real.log (t / ((m : ℝ) / (2 : ℝ) ^ ℓ))) * t := by
  set C : ℝ := 96 * Real.exp 1 ^ 2
  set D : ℝ := 4 * Real.exp 1
  have hC_pos : 0 < C := by positivity
  have hD_pos : 0 < D := by positivity
  set F : ℝ := max 1 (2 * Real.log D)
  have hF_pos : 0 < F := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hD_le_exp : D ≤ Real.exp (F / 2) := by
    have h1 : Real.log D ≤ F / 2 := by
      have : 2 * Real.log D ≤ F := le_max_right _ _
      linarith
    calc D = Real.exp (Real.log D) := (Real.exp_log hD_pos).symm
      _ ≤ Real.exp (F / 2) := Real.exp_le_exp.mpr h1
  refine ⟨Real.exp F, F + C / 2, Real.one_lt_exp_iff.mpr hF_pos, by positivity, ?_⟩
  intro u ℓ m hm S hcard t ht hscale hρ_ge
  classical
  have _ : Finite ((Fin u → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2)) :=
    Finite.of_equiv (Matrix (Fin ℓ) (Fin u) (ZMod 2)) Matrix.toLin'.toEquiv
  let _ : Fintype ((Fin u → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2)) := Fintype.ofFinite _
  rw [tsum_fintype]
  set lam : ℝ := (m : ℝ) / (2 : ℝ) ^ ℓ
  have hlam_pos : 0 < lam := div_pos (Nat.cast_pos.mpr hm) (by positivity)
  set ρ : ℝ := t / lam
  have hρ_gt1 : 1 < ρ := (Real.one_lt_exp_iff.mpr hF_pos).trans_le hρ_ge
  have hρ_pos : 0 < ρ := by linarith
  have hlogρ_ge : F ≤ Real.log ρ := by
    calc F = Real.log (Real.exp F) := (Real.log_exp F).symm
      _ ≤ Real.log ρ := Real.log_le_log (Real.exp_pos F) hρ_ge
  have hlogρ_pos : 0 < Real.log ρ := hF_pos.trans_le hlogρ_ge
  set R₀ : ℝ := 1 + F / Real.log ρ
  have hR₀_gt1 : 1 < R₀ := by
    have : 0 < F / Real.log ρ := div_pos hF_pos hlogρ_pos
    linarith
  have hR₀_le2 : R₀ ≤ 2 := by
    have : F / Real.log ρ ≤ 1 := (div_le_one hlogρ_pos).mpr hlogρ_ge
    linarith
  have hR₀_pos : 0 < R₀ := by linarith
  have hexp_ge : F / 2 ≤ (1 - 1 / R₀) * Real.log ρ := by
    have hid : (1 - 1 / R₀) * Real.log ρ = F / R₀ := by
      simp only [R₀]
      have hden : 1 + F / Real.log ρ ≠ 0 := by linarith
      field_simp [hden, hlogρ_pos.ne']
      ring
    rw [hid]
    exact div_le_div_of_nonneg_left hF_pos.le hR₀_pos hR₀_le2
  have hρ_pow_ge : D ≤ ρ ^ (1 - 1 / R₀) := by
    rw [Real.rpow_def_of_pos hρ_pos, mul_comm]
    exact hD_le_exp.trans (Real.exp_le_exp.mpr hexp_ge)
  -- Apply tail-integral bound on `[R₀ * t, M]`
  set M : ℝ := max (R₀ * t) ((S.card : ℕ) : ℝ)
  have hAM : R₀ * t ≤ M := le_max_left _ _
  have hBM : (S.card : ℝ) ≤ M := le_max_right _ _
  let f : ℝ → ℝ := fun s ↦
    (C / (Real.log ρ) ^ 2) * (Real.log ρ) ^ 2 /
      ((s / t) ^ 2 * Real.exp (2 * (1 - t / s) * Real.log ρ))
  have hf_cont : ContinuousOn f (Set.uIcc (R₀ * t) M) := by
    rw [Set.uIcc_of_le hAM]
    have hdiv_cont : ContinuousOn (fun s : ℝ ↦ t / s) (Set.Icc (R₀ * t) M) :=
      continuousOn_const.div continuousOn_id fun s hs ↦ ((mul_pos hR₀_pos ht).trans_le hs.1).ne'
    refine continuousOn_const.div ?_ ?_
    · refine ((continuousOn_id.div_const t).pow 2).mul ?_
      refine Real.continuous_exp.comp_continuousOn ?_
      exact ((continuousOn_const.sub hdiv_cont).const_mul 2).mul continuousOn_const
    · intro s hs
      have hs_pos : 0 < s := (mul_pos hR₀_pos ht).trans_le hs.1
      have hpos : 0 < (s / t) ^ 2 * Real.exp (2 * (1 - t / s) * Real.log ρ) := by positivity
      exact hpos.ne'
  have hf_bound : ∀ s ∈ Set.Icc (R₀ * t) M,
      ((uniformLinearMap u ℓ).toOuterMeasure {h | s ≤ (maxLoad S h : ℝ)}).toReal ≤ f s := by
    intro s hs
    have hs_pos : 0 < s := (mul_pos hR₀_pos ht).trans_le hs.1
    set R : ℝ := s / t
    have hR_ge : R₀ ≤ R := (le_div_iff₀ ht).mpr hs.1
    have hR_gt1 : 1 < R := hR₀_gt1.trans_le hR_ge
    have hR_pos : 0 < R := by linarith
    have hRt : R * t = s := div_mul_cancel₀ s ht.ne'
    have hcond_R : D ≤ R * ρ ^ (1 - 1 / R) := by
      have hexp_mono : 1 - 1 / R₀ ≤ 1 - 1 / R := by
        have : 1 / R ≤ 1 / R₀ := one_div_le_one_div_of_le hR₀_pos hR_ge
        linarith
      have hpow_mono : ρ ^ (1 - 1 / R₀) ≤ ρ ^ (1 - 1 / R) :=
        Real.rpow_le_rpow_of_exponent_le hρ_gt1.le hexp_mono
      exact (hρ_pow_ge.trans hpow_mono).trans
        (le_mul_of_one_le_left (Real.rpow_nonneg hρ_pos.le _) hR_gt1.le)
    have htail := maxLoad_tail_indepScale_explicit hm S hcard ht hscale hR_gt1 hcond_R
    have hpow_eq : (lam / t) ^ (2 - 2 / R) = (Real.exp (2 * (1 - t / s) * Real.log ρ))⁻¹ := by
      have hlam_div : lam / t = ρ⁻¹ := by simp [ρ]
      rw [hlam_div, Real.inv_rpow hρ_pos.le, Real.rpow_def_of_pos hρ_pos]
      congr 2
      have hdiv : t / s = 1 / R := by
        simp only [R]
        field_simp [ht.ne', hs_pos.ne']
      rw [hdiv]
      ring
    have hrhs_eq : C / R ^ 2 * (lam / t) ^ (2 - 2 / R) = f s := by
      rw [hpow_eq]
      simp only [f, R]
      have hexp_ne : Real.exp (2 * (1 - t / s) * Real.log ρ) ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hlogρ_pos.ne', hR_pos.ne', ht.ne', hexp_ne]
    rw [← hrhs_eq]
    simpa [hRt, C] using htail
  have hexp_le := expect_le_split_integral (uniformLinearMap u ℓ) (maxLoad S)
    (maxLoad_le_card S) hAM hBM hf_cont.intervalIntegrable hf_bound
  have hint_le := tail_exp_integral_le
    (C := C / (Real.log ρ) ^ 2) (L := t) (a := Real.log ρ) (R₀ := R₀) (M := M)
    (by positivity) ht hlogρ_pos hR₀_pos hAM
  have htail_val_le :
      C / (Real.log ρ) ^ 2 * t * Real.log ρ / 2 * Real.exp (-2 * (1 - 1 / R₀) * Real.log ρ) ≤
        C / 2 / Real.log ρ * t := by
    have hexp_le1 : Real.exp (-2 * (1 - 1 / R₀) * Real.log ρ) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have h1 : 0 ≤ 1 - 1 / R₀ := by
        have : 1 / R₀ ≤ 1 := (div_le_one hR₀_pos).mpr hR₀_gt1.le
        linarith
      nlinarith
    calc C / (Real.log ρ) ^ 2 * t * Real.log ρ / 2 * Real.exp (-2 * (1 - 1 / R₀) * Real.log ρ)
        ≤ C / (Real.log ρ) ^ 2 * t * Real.log ρ / 2 * 1 :=
          mul_le_mul_of_nonneg_left hexp_le1 (by positivity)
      _ = C / 2 / Real.log ρ * t := by field_simp [hlogρ_pos.ne']
  have hcombine : R₀ * t + C / 2 / Real.log ρ * t =
      (1 + (F + C / 2) / Real.log ρ) * t := by
    simp only [R₀]
    field_simp [hlogρ_pos.ne']
    ring
  linarith

/-- **Corollary 18 (`cor:general-expectation`)**: In the sparse large-load regime `t / λ → ∞`
(where `t_k` solves `t_k ln(t_k / (e λ_k)) = ln(2^{ℓ_k})` with `λ_k = |S_k| / 2^{ℓ_k}`),
`𝔼[M(S_k, h)] ≤ (1 + o(1)) t_k`. -/
theorem expected_maxLoad_sparse {u ℓ : ℕ → ℕ}
    (S : ∀ k, Finset (Fin (u k) → ZMod 2)) (hpos : ∀ k, 0 < (S k).card)
    (t : ℕ → ℝ) (ht : ∀ k, 0 < t k)
    (hscale : ∀ k, t k * Real.log (t k / (Real.exp 1 * (((S k).card : ℝ) / (2 : ℝ) ^ (ℓ k)))) =
      Real.log ((2 : ℝ) ^ (ℓ k)))
    (hsparse : Filter.Tendsto (fun k ↦ t k / (((S k).card : ℝ) / (2 : ℝ) ^ (ℓ k)))
      Filter.atTop Filter.atTop) :
    ∃ δ : ℕ → ℝ, Filter.Tendsto δ Filter.atTop (nhds 0) ∧
      ∀ᶠ k in Filter.atTop,
        ∑' h, (uniformLinearMap (u k) (ℓ k) h).toReal * (maxLoad (S k) h : ℝ) ≤
          (1 + δ k) * t k := by
  obtain ⟨ρ₀, K, _, _, hquant⟩ := expected_maxLoad_sparse_quantitative
  refine ⟨fun k ↦ K / Real.log (t k / (((S k).card : ℝ) / (2 : ℝ) ^ (ℓ k))), ?_, ?_⟩
  · exact tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hsparse)
  · filter_upwards [hsparse.eventually_ge_atTop ρ₀] with k hk
    exact hquant (hpos k) (S k) rfl (ht k) (hscale k) hk

/-! ### Joint-hypothesis non-vacuity witnesses -/

/-- Non-vacuity witness for `SubspaceFlag` and `potential_evolution_growth`/`condExp` on a
non-degenerate 3-dimensional space (`U = 3, k = 2`) with a 4-element key set. -/
theorem witness_potential_nonvacuous :
    ∃ (S : Finset (Fin 3 → ZMod 2)) (V : SubspaceFlag 3 2),
      S.card = 4 ∧
      (0 : Fin 3 → ZMod 2) ∉ S ∧
      2 * (potential S 2 (0 : Fin 2).castSucc V - 1) ≤
        potential S 2 (0 : Fin 2).succ V - 1 := by
  classical
  let S : Finset (Fin 3 → ZMod 2) :=
    Finset.univ.filter fun x : Fin 3 → ZMod 2 ↦ x 0 = 1
  have hS_card : S.card = 4 := by decide
  have hS_zero : (0 : Fin 3 → ZMod 2) ∉ S := by decide
  obtain ⟨V⟩ := nonempty_subspaceFlag (U := 3) (k := 2) (by omega)
  exact ⟨S, V, hS_card, hS_zero,
    potential_evolution_growth S (by norm_num : (1 : ℝ) < 2) (0 : Fin 2) V⟩

/-- Non-vacuity witness showing that the hypotheses of `maxLoad_tail` and `maxLoad_tail_indepScale`
are jointly satisfiable on a non-degenerate key set (`u = 3, ℓ = 2, |S| = 4`). -/
theorem witness_maxLoad_nonvacuous :
    ∃ (S : Finset (Fin 3 → ZMod 2)) (t : ℝ),
      S.card = 2 ^ 2 ∧
      (0 : Fin 3 → ZMod 2) ∉ S ∧
      0 < t ∧
      t * Real.log (t / (Real.exp 1 * ((4 : ℝ) / (2 : ℝ) ^ 2))) = Real.log ((2 : ℝ) ^ 2) := by
  classical
  let S : Finset (Fin 3 → ZMod 2) :=
    Finset.univ.filter fun x : Fin 3 → ZMod 2 ↦ x 0 = 1
  have hS_card : S.card = 2 ^ 2 := by decide
  have hS_zero : (0 : Fin 3 → ZMod 2) ∉ S := by decide
  obtain ⟨t, ⟨ht, hscale⟩, _⟩ := existsUnique_pos_indepScale (m := 4) (ℓ := 2) (by norm_num)
  exact ⟨S, t, hS_card, hS_zero, ht, hscale⟩

end Papers.arxiv_2605_18335
