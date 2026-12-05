module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zemer Kosloff, Dalibor Volny, "Strong
   invariance principles in deterministic systems", arXiv:2610.22073v1,
   https://arxiv.org/abs/2610.22073v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2610_22073.MainEstimates

import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Distributional, Moment, and Approximation Asymptotics for `Z_j` (Theorem 2.5 & Corollary 2.6)

Formalizes the second half of Section 2.1 of `arXiv:2610.22073`:

- `indepZ_integral_sq`, `integral_sq_indepZ_pos`, `tendsto_integral_sq_indepZ`: exact formula,
  strict positivity for `j ≥ 4`, and convergence `E[Z_j²] → σ²`.
- `tendstoInDistribution_indepZ` (**Proposition 2.8**, part 2 / **Theorem 2.5(a)**):
  `Z_j` converges in distribution to `N(0, σ²)`.
- `bddAbove_sixth_moment_indepZ` (**Proposition 2.8**, part 3 / **Theorem 2.5(b)**):
  `sup_{j : ℕ} E[Z_j⁶] ≤ C σ⁶`.
- `sum_norm_indepZ_sub_sigma_sq_le` (**Lemma 2.10** / **Theorem 2.5(c)**):
  `∑_{j=4}^n (‖Z_j‖₂ - σ)² ≲ n / (log₂ n · log₂ log₂ n)`.
- `thm_main` (**Theorem 2.5**, `\label{thm: main}`), `erratum_thm_main_unscaled_Snf_counterexample`,
  and `ae_tendsto_birkhoffSum_sub_sum_indepZ` (**Corollary 2.6**).

## Main declarations

- `Papers.«arxiv-2610.22073».indepZ_integral_sq`
- `Papers.«arxiv-2610.22073».integral_sq_indepZ_pos`
- `Papers.«arxiv-2610.22073».tendsto_integral_sq_indepZ`
- `Papers.«arxiv-2610.22073».tendstoInDistribution_indepZ`
- `Papers.«arxiv-2610.22073».bddAbove_sixth_moment_indepZ`
- `Papers.«arxiv-2610.22073».sum_norm_indepZ_sub_sigma_sq_le`
- `Papers.«arxiv-2610.22073».thm_main`
- `Papers.«arxiv-2610.22073».erratum_thm_main_unscaled_Snf_counterexample`
- `Papers.«arxiv-2610.22073».ae_tendsto_birkhoffSum_sub_sum_indepZ`

## Source correspondence

`Strong_invariance_principle-2.tex` (`arXiv:2610.22073`):
- Section 2.1 Proposition 2.8, second & third claims (lines 304, 485–505):
  `tendstoInDistribution_indepZ`, `bddAbove_sixth_moment_indepZ`.
- Section 2.1 Lemma 2.10 (lines 507–525): `sum_norm_indepZ_sub_sigma_sq_le`.
- Section 2.1 Theorem 2.5 & Corollary 2.6 (lines 251–275): `thm_main`,
  `ae_tendsto_birkhoffSum_sub_sum_indepZ`.

## Formalization notes

See `Papers/arxiv-2610.22073/README.md` (`## Formalization Notes`): Theorem 2.5(d) holds for
`birkhoffSum (specialFunRaw fam T) T n = σ · birkhoffSum (specialFun fam T) T n`
due to the `1 / σ` normalization factor in line 201.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2610_22073

section MiddleScale

variable {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X}

/-- Active scale window `{k ∈ [2, kUpperBound j] | p_k ≤ j ≤ d_k}` for `Z_j`. -/
noncomputable def kWindow (j : ℕ) : Finset ℕ :=
  (Finset.Icc 2 (kUpperBound j)).filter (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k)

lemma kWindow_def (j : ℕ) :
    kWindow j = (Finset.Icc 2 (kUpperBound j)).filter (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k) := rfl

/-- Exact finite Rademacher representation of `Z_j` (equation `\eqref{eq: Z_j ...}`, line 491). -/
lemma indepZ_eq_rademacher_finset (fam : KosloffVolnyRademacherFamily T μ) (T : X → X) (j : ℕ) :
    ∃ (s : Finset (Σ _ : ℕ, ℕ)) (w : (Σ _ : ℕ, ℕ) → ℝ),
      (∀ p ∈ s, p.2 ≤ 2 * dSeq p.1 + pSeq p.1) ∧
      (∑ p ∈ s, w p ^ 2 = 2 * ∑ k ∈ kWindow j, aSeq k ^ 2) ∧
      (∀ x, indepZ fam T j x = ∑ p ∈ s, w p * fam.hBar p.1 (T^[p.2] x)) ∧
      (∀ t : ℝ, ∏ p ∈ s, (Real.cos (w p * t) : ℂ) =
        ∏ k ∈ kWindow j, (Real.cos (aSeq k * t) : ℂ) ^ 2) := by
  let sBase := (kWindow j) ×ˢ ({false, true} : Finset Bool)
  let φ : ℕ × Bool → Σ _ : ℕ, ℕ := fun q ↦ ⟨q.1, if q.2 then j + dSeq q.1 else j⟩
  have hφ_inj : Set.InjOn φ sBase := by
    intro q₁ hq₁ q₂ hq₂ heq
    simp only [Finset.mem_coe, sBase, Finset.mem_product, kWindow, Finset.mem_filter,
      Finset.mem_Icc] at hq₁ hq₂
    have hk_eq : q₁.1 = q₂.1 := congrArg (fun p : Σ _ : ℕ, ℕ ↦ p.1) heq
    have ht_eq : (if q₁.2 then j + dSeq q₁.1 else j) =
        (if q₂.2 then j + dSeq q₂.1 else j) :=
      congrArg (fun p : Σ _ : ℕ, ℕ ↦ p.2) heq
    have hd_pos : 0 < dSeq q₁.1 := dSeq_pos q₁.1
    rcases q₁ with ⟨k₁, b₁⟩
    rcases q₂ with ⟨k₂, b₂⟩
    dsimp only at hk_eq ht_eq
    subst hk_eq
    cases b₁ <;> cases b₂ <;> simp only [ite_true, Bool.false_eq_true, ite_false] at ht_eq
    · rfl
    · dsimp only at hq₁ hq₂ hd_pos; omega
    · dsimp only at hq₁ hq₂ hd_pos; omega
    · rfl
  let wBase : ℕ × Bool → ℝ := fun q ↦ if q.2 then -aSeq q.1 else aSeq q.1
  let w : (Σ _ : ℕ, ℕ) → ℝ := fun p ↦ ∑ q ∈ sBase.filter (fun q ↦ φ q = p), wBase q
  refine ⟨sBase.image φ, w, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
    simp only [sBase, Finset.mem_product, kWindow, Finset.mem_filter, Finset.mem_Icc] at hq
    dsimp [φ]
    split_ifs <;> omega
  · rw [Finset.sum_image hφ_inj]
    have hw_sq : ∀ q ∈ sBase, w (φ q) ^ 2 = wBase q ^ 2 := by
      intro q hq
      have hfilt : sBase.filter (fun q' ↦ φ q' = φ q) = {q} := by
        ext q'
        constructor
        · intro h
          rw [Finset.mem_filter] at h
          rw [Finset.mem_singleton]
          exact hφ_inj (Finset.mem_coe.mpr h.1) (Finset.mem_coe.mpr hq) h.2
        · intro h
          rw [Finset.mem_singleton] at h
          subst h
          exact Finset.mem_filter.mpr ⟨hq, rfl⟩
      simp [w, hfilt]
    rw [Finset.sum_congr rfl hw_sq]
    dsimp [sBase]
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Finset.sum_insert (by decide : false ∉ ({true} : Finset Bool)),
      Finset.sum_singleton, wBase, ite_true, Bool.false_eq_true, ite_false, neg_sq]
    ring
  · intro x
    have hfib : ∑ p ∈ sBase.image φ, w p * fam.hBar p.1 (T^[p.2] x) =
        ∑ p ∈ sBase.image φ,
          ∑ q ∈ sBase.filter (fun q ↦ φ q = p), wBase q * fam.hBar (φ q).1 (T^[(φ q).2] x) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp [w]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      rw [(Finset.mem_filter.mp hq).2]
    rw [hfib, Finset.sum_fiberwise_of_maps_to (fun q hq ↦ Finset.mem_image_of_mem φ hq)
      (fun q ↦ wBase q * fam.hBar (φ q).1 (T^[(φ q).2] x)), indepZ_eq_sum_aSeq]
    dsimp [sBase, kWindow]
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Finset.sum_insert (by decide : false ∉ ({true} : Finset Bool)),
      Finset.sum_singleton, wBase, φ, ite_true, Bool.false_eq_true, ite_false]
    ring
  · intro t
    rw [Finset.prod_image hφ_inj]
    have hw_cos : ∀ q ∈ sBase, (Real.cos (w (φ q) * t) : ℂ) = (Real.cos (wBase q * t) : ℂ) := by
      intro q hq
      have hfilt : sBase.filter (fun q' ↦ φ q' = φ q) = {q} := by
        ext q'
        constructor
        · intro h
          rw [Finset.mem_filter] at h
          rw [Finset.mem_singleton]
          exact hφ_inj (Finset.mem_coe.mpr h.1) (Finset.mem_coe.mpr hq) h.2
        · intro h
          rw [Finset.mem_singleton] at h
          subst h
          exact Finset.mem_filter.mpr ⟨hq, rfl⟩
      simp [w, hfilt]
    rw [Finset.prod_congr rfl hw_cos]
    dsimp [sBase]
    rw [Finset.prod_product]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp only [Finset.prod_insert (by decide : false ∉ ({true} : Finset Bool)),
      Finset.prod_singleton, wBase, ite_true, Bool.false_eq_true, ite_false, neg_mul, Real.cos_neg]
    ring

/-- Exact second moment `E[Z_j²] = 2 ∑_{k ∈ kWindow j} a_k²`. -/
theorem indepZ_integral_sq [IsProbabilityMeasure μ]
    (fam : KosloffVolnyRademacherFamily T μ) (hT : MeasurePreserving T μ μ) (j : ℕ) :
    ∫ x, (indepZ fam T j x) ^ 2 ∂μ = 2 * ∑ k ∈ kWindow j, aSeq k ^ 2 := by
  obtain ⟨s, w, hs_bnd, hw_sq, hZ_eq, _⟩ := indepZ_eq_rademacher_finset fam T j
  simp_rw [hZ_eq]
  rw [rademacher_finset_integral_sq fam hT s hs_bnd w, hw_sq]

/-- Strict positivity `0 < E[Z_j²]` for every `j ≥ 4` (witnessed by `k = ⌈log₂ j⌉ ∈ kWindow j`). -/
theorem integral_sq_indepZ_pos [IsProbabilityMeasure μ]
    (fam : KosloffVolnyRademacherFamily T μ) (hT : MeasurePreserving T μ μ)
    {j : ℕ} (hj : 4 ≤ j) :
    0 < ∫ x, (indepZ fam T j x) ^ 2 ∂μ := by
  rw [indepZ_integral_sq fam hT j]
  have hj_real : (4 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hlj2 : 2 ≤ log2 j := by rw [← log2_four]; exact log2_le_log2 (by norm_num) hj_real
  let k₀ : ℕ := Nat.ceil (log2 j)
  have hk₀_ge2 : 2 ≤ k₀ := by
    rw [← Nat.ceil_natCast (R := ℝ) 2]
    exact Nat.ceil_mono (by norm_num; linarith)
  have hlj_le_k₀ : log2 j ≤ (k₀ : ℝ) := Nat.le_ceil (log2 j)
  have hk₀_lt : (k₀ : ℝ) < log2 j + 1 := Nat.ceil_lt_add_one (by linarith)
  have hjd : j ≤ dSeq k₀ := (j_le_dSeq_iff (by omega)).mpr hlj_le_k₀
  have hpj : pSeq k₀ ≤ j := by
    rw [pSeq_le_iff]
    have hlj_lt : log2 j < log2 ((j : ℝ) + 1) := log2_lt_log2 (by linarith) (by linarith)
    nlinarith
  have hk₀_mem : k₀ ∈ kWindow j := by
    simp only [kWindow, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hk₀_ge2, k_le_kUpperBound_of_pSeq_le hpj⟩, hpj, hjd⟩
  have ha_pos : 0 < aSeq k₀ := aSeq_pos hk₀_ge2
  have hle : aSeq k₀ ^ 2 ≤ ∑ k ∈ kWindow j, aSeq k ^ 2 :=
    Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) hk₀_mem
  have : 0 < aSeq k₀ ^ 2 := sq_pos_of_pos ha_pos
  linarith

private lemma indepZ_charFun
    (fam : KosloffVolnyRademacherFamily T μ) (hT : MeasurePreserving T μ μ) (j : ℕ) (t : ℝ) :
    charFun (μ.map (indepZ fam T j)) t =
      ∏ k ∈ kWindow j, (Real.cos (aSeq k * t) : ℂ) ^ 2 := by
  obtain ⟨s, w, hs_bnd, _, hZ_eq, hcos_prod⟩ := indepZ_eq_rademacher_finset fam T j
  have hmeas_Z : Measurable (indepZ fam T j) := measurable_indepZ fam hT.measurable j
  rw [charFun_apply_real, integral_map hmeas_Z.aemeasurable (by fun_prop)]
  have hexp_eq : ∀ x, Complex.exp ((t : ℂ) * (indepZ fam T j x : ℂ) * Complex.I) =
      Complex.exp (Complex.I * ((∑ p ∈ s, w p * fam.hBar p.1 (T^[p.2] x)) * t : ℝ)) := by
    intro x
    rw [← hZ_eq x]
    congr 1
    push_cast
    ring
  simp_rw [hexp_eq]
  rw [rademacher_finset_integral_cexp_mul fam hT s hs_bnd w t, hcos_prod t]

private lemma cos_bounds_of_abs_le_half {u : ℝ} (hu : |u| ≤ 1 / 2) :
    0 < Real.cos u ∧
    Real.exp (-u ^ 2 / 2 - u ^ 4) ≤ Real.cos u ∧
    Real.cos u ≤ Real.exp (-u ^ 2 / 2 + u ^ 4 / 16) := by
  have hcos_poly : ∀ y : ℝ, 0 ≤ y → y ≤ 1 →
      1 - y ^ 2 / 2 - y ^ 4 * (5 / 96) ≤ Real.cos y ∧
      Real.cos y ≤ 1 - y ^ 2 / 2 + y ^ 4 * (5 / 96) := by
    intro y hy0 hy1
    have h0 := Real.cos_bound (abs_le.mpr ⟨by linarith, by linarith⟩)
    rw [abs_of_nonneg hy0, abs_le] at h0
    constructor <;> linarith
  have hcos_u : 1 - u ^ 2 / 2 - u ^ 4 * (5 / 96) ≤ Real.cos u ∧
      Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 * (5 / 96) := by
    have h := hcos_poly |u| (abs_nonneg u) (by linarith)
    rw [Real.cos_abs, sq_abs] at h
    have habs4 : |u| ^ 4 = u ^ 4 := by
      calc |u| ^ 4 = (|u| ^ 2) ^ 2 := by ring
        _ = (u ^ 2) ^ 2 := by rw [sq_abs]
        _ = u ^ 4 := by ring
    rwa [habs4] at h
  have hu_sq : u ^ 2 ≤ 1 / 4 := by
    nlinarith [sq_abs u, abs_nonneg u]
  have hu4_le : u ^ 4 ≤ 1 / 16 := by
    have : (u ^ 2) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith [sq_nonneg u]
    linarith [show (u ^ 2) ^ 2 = u ^ 4 by ring]
  have h1_sub_pos : 0 < 1 - u ^ 2 / 2 - u ^ 4 * (5 / 96) := by
    have : 0 ≤ u ^ 4 := by positivity
    linarith
  refine ⟨by linarith, ?_, ?_⟩
  · have hexp_ge : 1 + u ^ 2 / 2 + u ^ 4 ≤ Real.exp (u ^ 2 / 2 + u ^ 4) := by
      linarith [Real.add_one_le_exp (u ^ 2 / 2 + u ^ 4)]
    have hprod : 1 ≤ (1 - u ^ 2 / 2 - u ^ 4 * (5 / 96)) * Real.exp (u ^ 2 / 2 + u ^ 4) := by
      have hpoly : 1 ≤ (1 - u ^ 2 / 2 - u ^ 4 * (5 / 96)) * (1 + u ^ 2 / 2 + u ^ 4) := by
        have h1 : (1 - u ^ 2 / 2 - u ^ 4 * (5 / 96)) * (1 + u ^ 2 / 2 + u ^ 4) =
            1 + u ^ 4 * (67 / 96 - u ^ 2 * (101 / 192) - u ^ 4 * (5 / 96)) := by ring
        rw [h1]
        have : 0 ≤ u ^ 4 := by positivity
        nlinarith
      exact hpoly.trans (mul_le_mul_of_nonneg_left hexp_ge h1_sub_pos.le)
    have hneg : Real.exp (-u ^ 2 / 2 - u ^ 4) = (Real.exp (u ^ 2 / 2 + u ^ 4))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hneg]
    have hexp_pos : 0 < Real.exp (u ^ 2 / 2 + u ^ 4) := Real.exp_pos _
    calc (Real.exp (u ^ 2 / 2 + u ^ 4))⁻¹
        ≤ ((1 - u ^ 2 / 2 - u ^ 4 * (5 / 96)) * Real.exp (u ^ 2 / 2 + u ^ 4)) *
            (Real.exp (u ^ 2 / 2 + u ^ 4))⁻¹ :=
          le_mul_of_one_le_left (by positivity) hprod
      _ = 1 - u ^ 2 / 2 - u ^ 4 * (5 / 96) := by field_simp [hexp_pos.ne']
      _ ≤ Real.cos u := hcos_u.1
  · have hlin : 1 - u ^ 2 / 2 + u ^ 4 * (5 / 96) ≤ 1 - u ^ 2 / 2 + u ^ 4 / 16 := by
      have : 0 ≤ u ^ 4 := by positivity
      linarith
    exact (hcos_u.2.trans hlin).trans
      (by linarith [Real.add_one_le_exp (-u ^ 2 / 2 + u ^ 4 / 16)])

private lemma kWindow_eq_filter_two_mul {j : ℕ} (hj16 : 16 ≤ j) :
    kWindow j = (Finset.Icc 2 (2 * j)).filter (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k) := by
  ext k
  simp only [kWindow, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hk2, _⟩, hpj, hjd⟩
    have hk_le : k ≤ 2 * j := by
      by_cases hj256 : 256 ≤ j
      · exact (k_le_add_one_of_pSeq_le hj256 hpj).trans (by omega)
      · by_cases hj32 : 32 ≤ j
        · have hp255 : pSeq k ≤ 255 := by omega
          have hlt := pSeq_le_iff.mp hp255
          have h256 : ((255 : ℕ) : ℝ) + 1 = 256 := by norm_num
          rw [h256] at hlt
          have hlog256 : log2 256 = 8 := by
            have : (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) := by norm_num
            rw [this, log2_pow]; norm_num
          rw [hlog256] at hlt
          have hk_real : (k : ℝ) ≤ (64 : ℕ) := by push_cast; linarith
          have : k ≤ 64 := by exact_mod_cast hk_real
          omega
        · have hp31 : pSeq k ≤ 31 := by omega
          have hlt := pSeq_le_iff.mp hp31
          have h32 : ((31 : ℕ) : ℝ) + 1 = 32 := by norm_num
          rw [h32] at hlt
          have hlog32 : log2 32 = 5 := by
            have : (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) := by norm_num
            rw [this, log2_pow]; norm_num
          rw [hlog32] at hlt
          have hk_real : (k : ℝ) ≤ (25 : ℕ) := by push_cast; linarith
          have : k ≤ 25 := by exact_mod_cast hk_real
          have hj16' : 16 ≤ j := hj16
          omega
    exact ⟨⟨hk2, hk_le⟩, hpj, hjd⟩
  · rintro ⟨⟨hk2, _⟩, hpj, hjd⟩
    exact ⟨⟨hk2, k_le_kUpperBound_of_pSeq_le hpj⟩, hpj, hjd⟩

/-- Variance convergence `lim_{j → ∞} E[Z_j²] = σ²` (Section 3, line 571). -/
theorem tendsto_integral_sq_indepZ [IsProbabilityMeasure μ]
    (fam : KosloffVolnyRademacherFamily T μ) (hT : MeasurePreserving T μ μ) :
    Tendsto (fun j : ℕ ↦ ∫ x, (indepZ fam T j x) ^ 2 ∂μ) atTop (nhds sigmaSq) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := sum_aSeq_sq_sub_half_sigmaSq_abs_le
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlog_lim : Tendsto (fun j : ℕ ↦ log2 j) atTop atTop := by
    rw [tendsto_atTop]
    intro B
    refine (eventually_ge_atTop (Nat.ceil ((2 : ℝ) ^ max B 1) + 1)).mono fun j hj ↦ ?_
    have hpow_le : (2 : ℝ) ^ max B 1 ≤ (j : ℝ) := by
      calc (2 : ℝ) ^ max B 1 ≤ (Nat.ceil ((2 : ℝ) ^ max B 1) : ℝ) := Nat.le_ceil _
        _ ≤ (j : ℝ) := by exact_mod_cast (by omega : Nat.ceil ((2 : ℝ) ^ max B 1) ≤ j)
    have h1 := log2_le_log2 (Real.rpow_pos_of_pos (by norm_num) _) hpow_le
    rw [log2_rpow] at h1
    exact (le_max_left B 1).trans h1
  have hprod_lim : Tendsto (fun j : ℕ ↦ log2 j * log2 (log2 j)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hlog_lim
    filter_upwards [eventually_ge_atTop 16] with j hj16
    have hj_real : (16 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj16
    have hlj : 4 ≤ log2 j := by rw [← log2_sixteen]; exact log2_le_log2 (by norm_num) hj_real
    have hllj : 2 ≤ log2 (log2 j) := by rw [← log2_four]; exact log2_le_log2 (by norm_num) hlj
    nlinarith
  have hdom : Tendsto (fun j : ℕ ↦ 2 * C₀ / (log2 j * log2 (log2 j))) atTop (nhds 0) := by
    simpa using tendsto_const_nhds.div_atTop hprod_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 16] with j hj16
  rw [Real.norm_eq_abs, indepZ_integral_sq fam hT j, kWindow_eq_filter_two_mul hj16]
  have h1 : |2 * ∑ k ∈ (Finset.Icc 2 (2 * j)).filter (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k),
        aSeq k ^ 2 - sigmaSq| =
      2 * |∑ k ∈ (Finset.Icc 2 (2 * j)).filter (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k),
        aSeq k ^ 2 - sigmaSq / 2| := by
    have : 2 * ∑ k ∈ (Finset.Icc 2 (2 * j)).filter (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k),
          aSeq k ^ 2 - sigmaSq =
        2 * (∑ k ∈ (Finset.Icc 2 (2 * j)).filter (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k),
          aSeq k ^ 2 - sigmaSq / 2) := by ring
    rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [h1, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hC₀ j hj16) (by norm_num)

/-- **Proposition 2.8 (part 2) / Theorem 2.5(a)** (`\label{prop: middle}`, lines 304, 485–499):
`Z_j` converges in distribution to `N(0, σ²)` as `j → ∞`. -/
theorem tendstoInDistribution_indepZ [IsProbabilityMeasure μ]
    (fam : KosloffVolnyRademacherFamily T μ) (hT : MeasurePreserving T μ μ) :
    TendstoInDistribution (indepZ fam T) atTop (id : ℝ → ℝ) (fun _ ↦ μ)
      (gaussianReal 0 (Real.toNNReal sigmaSq)) := by
  rw [tendstoInDistribution_iff_tendsto_charFun
    (fun j ↦ (measurable_indepZ fam hT.measurable j).aemeasurable) aemeasurable_id]
  intro t
  rw [Measure.map_id, charFun_gaussianReal, Real.coe_toNNReal sigmaSq sigmaSq_pos.le]
  simp only [Complex.ofReal_zero]
  by_cases ht0 : t = 0
  · subst ht0
    simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, Complex.ofReal_zero]
    have h1 : (fun j : ℕ ↦ charFun (μ.map (indepZ fam T j)) 0) = fun _ ↦ 1 := by
      ext j; simp [indepZ_charFun fam hT j 0]
    rw [h1]
    simp
  · obtain ⟨C₀, hC₀_pos, hC₀⟩ := sum_aSeq_sq_sub_half_sigmaSq_abs_le
    let S : ℕ → ℝ := fun j ↦ ∑ k ∈ kWindow j, aSeq k ^ 2
    have hS_lim : Tendsto S atTop (nhds (sigmaSq / 2)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hlog_lim : Tendsto (fun j : ℕ ↦ log2 j) atTop atTop := by
        rw [tendsto_atTop]
        intro B
        refine (eventually_ge_atTop (Nat.ceil ((2 : ℝ) ^ max B 1) + 1)).mono fun j hj ↦ ?_
        have hpow_le : (2 : ℝ) ^ max B 1 ≤ (j : ℝ) := by
          calc (2 : ℝ) ^ max B 1 ≤ (Nat.ceil ((2 : ℝ) ^ max B 1) : ℝ) := Nat.le_ceil _
            _ ≤ (j : ℝ) := by exact_mod_cast (by omega : Nat.ceil ((2 : ℝ) ^ max B 1) ≤ j)
        have h1 := log2_le_log2 (Real.rpow_pos_of_pos (by norm_num) _) hpow_le
        rw [log2_rpow] at h1
        exact (le_max_left B 1).trans h1
      have hprod_lim : Tendsto (fun j : ℕ ↦ log2 j * log2 (log2 j)) atTop atTop := by
        refine tendsto_atTop_mono' atTop ?_ hlog_lim
        filter_upwards [eventually_ge_atTop 16] with j hj16
        have hj_real : (16 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj16
        have hlj : 4 ≤ log2 j := by rw [← log2_sixteen]; exact log2_le_log2 (by norm_num) hj_real
        have hllj : 2 ≤ log2 (log2 j) := by rw [← log2_four]; exact log2_le_log2 (by norm_num) hlj
        nlinarith
      have hdom : Tendsto (fun j : ℕ ↦ C₀ / (log2 j * log2 (log2 j))) atTop (nhds 0) :=
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ C₀) atTop (nhds C₀)).div_atTop hprod_lim
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      filter_upwards [eventually_ge_atTop 16] with j hj16
      rw [Real.norm_eq_abs]
      dsimp [S]
      rw [kWindow_eq_filter_two_mul hj16]
      exact hC₀ j hj16
    have ha_sup_lim : Tendsto (fun j : ℕ ↦ 1 / log2 j) atTop (nhds 0) := by
      have hlog_lim : Tendsto (fun j : ℕ ↦ log2 j) atTop atTop := by
        rw [tendsto_atTop]
        intro B
        refine (eventually_ge_atTop (Nat.ceil ((2 : ℝ) ^ max B 1) + 1)).mono fun j hj ↦ ?_
        have hpow_le : (2 : ℝ) ^ max B 1 ≤ (j : ℝ) := by
          calc (2 : ℝ) ^ max B 1 ≤ (Nat.ceil ((2 : ℝ) ^ max B 1) : ℝ) := Nat.le_ceil _
            _ ≤ (j : ℝ) := by exact_mod_cast (by omega : Nat.ceil ((2 : ℝ) ^ max B 1) ≤ j)
        have h1 := log2_le_log2 (Real.rpow_pos_of_pos (by norm_num) _) hpow_le
        rw [log2_rpow] at h1
        exact (le_max_left B 1).trans h1
      have h1 : Tendsto (fun j : ℕ ↦ (1 : ℝ) / log2 j) atTop (nhds 0) :=
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (nhds 1)).div_atTop hlog_lim
      exact h1
    let P : ℕ → ℝ := fun j ↦ ∏ k ∈ kWindow j, Real.cos (aSeq k * t) ^ 2
    have hP_lim : Tendsto P atTop (nhds (Real.exp (-(sigmaSq * t ^ 2 / 2)))) := by
      let lo : ℕ → ℝ := fun j ↦ Real.exp (-t ^ 2 * S j - 2 * t ^ 4 * ((1 / log2 j) * S j))
      let hi : ℕ → ℝ := fun j ↦ Real.exp (-t ^ 2 * S j + (t ^ 4 / 8) * ((1 / log2 j) * S j))
      have hlo_lim : Tendsto lo atTop (nhds (Real.exp (-(sigmaSq * t ^ 2 / 2)))) := by
        have harg : Tendsto (fun j ↦ -t ^ 2 * S j - 2 * t ^ 4 * ((1 / log2 j) * S j))
            atTop (nhds (-(sigmaSq * t ^ 2 / 2))) := by
          have h1 := (hS_lim.const_mul (-t ^ 2)).sub
            ((ha_sup_lim.mul hS_lim).const_mul (2 * t ^ 4))
          convert h1 using 2; ring
        exact Real.continuous_exp.continuousAt.tendsto.comp harg
      have hhi_lim : Tendsto hi atTop (nhds (Real.exp (-(sigmaSq * t ^ 2 / 2)))) := by
        have harg : Tendsto (fun j ↦ -t ^ 2 * S j + (t ^ 4 / 8) * ((1 / log2 j) * S j))
            atTop (nhds (-(sigmaSq * t ^ 2 / 2))) := by
          have h1 := (hS_lim.const_mul (-t ^ 2)).add
            ((ha_sup_lim.mul hS_lim).const_mul (t ^ 4 / 8))
          convert h1 using 2; ring
        exact Real.continuous_exp.continuousAt.tendsto.comp harg
      have hev_small : ∀ᶠ j : ℕ in atTop, 1 / log2 j ≤ 1 / (4 * t ^ 2) :=
        ha_sup_lim.eventually (eventually_le_nhds (by positivity))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
      · filter_upwards [eventually_ge_atTop 16, hev_small] with j hj16 hsmall
        have hj_real : (16 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj16
        have hlj : 4 ≤ log2 j := by rw [← log2_sixteen]; exact log2_le_log2 (by norm_num) hj_real
        have hterm : ∀ k ∈ kWindow j,
            Real.exp (-t ^ 2 * aSeq k ^ 2 - 2 * t ^ 4 * aSeq k ^ 4) ≤
              Real.cos (aSeq k * t) ^ 2 := by
          intro k hk
          simp only [kWindow, Finset.mem_filter, Finset.mem_Icc] at hk
          have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1.1
          have hlk1 : 1 ≤ log2 k := by rw [← log2_two]; exact log2_le_log2 (by norm_num) hk2
          have hk_ge_lj : log2 j ≤ (k : ℝ) := (j_le_dSeq_iff (by omega)).mp hk.2.2
          have ha_sq_le : aSeq k ^ 2 ≤ 1 / log2 j := by
            rw [aSeq_sq hk.1.1]
            exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by nlinarith)
          have hu_abs : |aSeq k * t| ≤ 1 / 2 := by
            have hsq_u : (aSeq k * t) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
              calc (aSeq k * t) ^ 2 = aSeq k ^ 2 * t ^ 2 := by ring
                _ ≤ (1 / log2 j) * t ^ 2 := mul_le_mul_of_nonneg_right ha_sq_le (sq_nonneg t)
                _ ≤ (1 / (4 * t ^ 2)) * t ^ 2 :=
                    mul_le_mul_of_nonneg_right hsmall (sq_nonneg t)
                _ = (1 / 2 : ℝ) ^ 2 := by field_simp [ht0]; ring
            have h1 : |aSeq k * t| ≤ |(1 / 2 : ℝ)| :=
              sq_le_sq.mp (by simpa [sq_abs] using hsq_u)
            rwa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
          have hcb := cos_bounds_of_abs_le_half hu_abs
          calc Real.exp (-t ^ 2 * aSeq k ^ 2 - 2 * t ^ 4 * aSeq k ^ 4)
              = (Real.exp (-(aSeq k * t) ^ 2 / 2 - (aSeq k * t) ^ 4)) ^ 2 := by
                rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
            _ ≤ Real.cos (aSeq k * t) ^ 2 := by gcongr; exact hcb.2.1
        calc lo j ≤ Real.exp (∑ k ∈ kWindow j, (-t ^ 2 * aSeq k ^ 2 - 2 * t ^ 4 * aSeq k ^ 4)) := by
              dsimp [lo, S]
              apply Real.exp_le_exp.mpr
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
              have ha4 : ∑ k ∈ kWindow j, aSeq k ^ 4 ≤
                  (1 / log2 j) * ∑ k ∈ kWindow j, aSeq k ^ 2 := by
                rw [Finset.mul_sum]
                refine Finset.sum_le_sum fun k hk ↦ ?_
                simp only [kWindow, Finset.mem_filter, Finset.mem_Icc] at hk
                have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1.1
                have hlk1 : 1 ≤ log2 k := by rw [← log2_two]; exact log2_le_log2 (by norm_num) hk2
                have hk_ge_lj : log2 j ≤ (k : ℝ) := (j_le_dSeq_iff (by omega)).mp hk.2.2
                have ha_sq_le : aSeq k ^ 2 ≤ 1 / log2 j := by
                  rw [aSeq_sq hk.1.1]
                  exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by nlinarith)
                calc aSeq k ^ 4 = aSeq k ^ 2 * aSeq k ^ 2 := by ring
                  _ ≤ (1 / log2 j) * aSeq k ^ 2 :=
                      mul_le_mul_of_nonneg_right ha_sq_le (sq_nonneg _)
              set S1 := ∑ k ∈ kWindow j, aSeq k ^ 2
              set S2 := ∑ k ∈ kWindow j, aSeq k ^ 4
              have hmul4 : (2 * t ^ 4) * S2 ≤ (2 * t ^ 4) * ((1 / log2 j) * S1) :=
                mul_le_mul_of_nonneg_left ha4 (by positivity)
              exact sub_le_sub_left hmul4 _
          _ = ∏ k ∈ kWindow j, Real.exp (-t ^ 2 * aSeq k ^ 2 - 2 * t ^ 4 * aSeq k ^ 4) :=
              Real.exp_sum _ _
          _ ≤ P j := by
              dsimp [P]
              gcongr with k hk
              exact hterm k hk
      · filter_upwards [eventually_ge_atTop 16, hev_small] with j hj16 hsmall
        have hj_real : (16 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj16
        have hlj : 4 ≤ log2 j := by rw [← log2_sixteen]; exact log2_le_log2 (by norm_num) hj_real
        have hterm : ∀ k ∈ kWindow j,
            Real.cos (aSeq k * t) ^ 2 ≤
              Real.exp (-t ^ 2 * aSeq k ^ 2 + (t ^ 4 / 8) * aSeq k ^ 4) := by
          intro k hk
          simp only [kWindow, Finset.mem_filter, Finset.mem_Icc] at hk
          have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1.1
          have hlk1 : 1 ≤ log2 k := by rw [← log2_two]; exact log2_le_log2 (by norm_num) hk2
          have hk_ge_lj : log2 j ≤ (k : ℝ) := (j_le_dSeq_iff (by omega)).mp hk.2.2
          have ha_sq_le : aSeq k ^ 2 ≤ 1 / log2 j := by
            rw [aSeq_sq hk.1.1]
            exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by nlinarith)
          have hu_abs : |aSeq k * t| ≤ 1 / 2 := by
            have hsq_u : (aSeq k * t) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
              calc (aSeq k * t) ^ 2 = aSeq k ^ 2 * t ^ 2 := by ring
                _ ≤ (1 / log2 j) * t ^ 2 := mul_le_mul_of_nonneg_right ha_sq_le (sq_nonneg t)
                _ ≤ (1 / (4 * t ^ 2)) * t ^ 2 :=
                    mul_le_mul_of_nonneg_right hsmall (sq_nonneg t)
                _ = (1 / 2 : ℝ) ^ 2 := by field_simp [ht0]; ring
            have h1 : |aSeq k * t| ≤ |(1 / 2 : ℝ)| :=
              sq_le_sq.mp (by simpa [sq_abs] using hsq_u)
            rwa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
          have hcb := cos_bounds_of_abs_le_half hu_abs
          calc Real.cos (aSeq k * t) ^ 2
              ≤ (Real.exp (-(aSeq k * t) ^ 2 / 2 + (aSeq k * t) ^ 4 / 16)) ^ 2 :=
                pow_le_pow_left₀ hcb.1.le hcb.2.2 2
            _ = Real.exp (-t ^ 2 * aSeq k ^ 2 + (t ^ 4 / 8) * aSeq k ^ 4) := by
                rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        calc P j ≤ ∏ k ∈ kWindow j, Real.exp (-t ^ 2 * aSeq k ^ 2 + (t ^ 4 / 8) * aSeq k ^ 4) := by
              dsimp [P]
              gcongr with k hk
              exact hterm k hk
          _ = Real.exp (∑ k ∈ kWindow j, (-t ^ 2 * aSeq k ^ 2 + (t ^ 4 / 8) * aSeq k ^ 4)) :=
              (Real.exp_sum _ _).symm
          _ ≤ hi j := by
              apply Real.exp_le_exp.mpr
              dsimp [hi, S]
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
              have ha4 : ∑ k ∈ kWindow j, aSeq k ^ 4 ≤
                  (1 / log2 j) * ∑ k ∈ kWindow j, aSeq k ^ 2 := by
                rw [Finset.mul_sum]
                refine Finset.sum_le_sum fun k hk ↦ ?_
                simp only [kWindow, Finset.mem_filter, Finset.mem_Icc] at hk
                have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1.1
                have hlk1 : 1 ≤ log2 k := by rw [← log2_two]; exact log2_le_log2 (by norm_num) hk2
                have hk_ge_lj : log2 j ≤ (k : ℝ) := (j_le_dSeq_iff (by omega)).mp hk.2.2
                have ha_sq_le : aSeq k ^ 2 ≤ 1 / log2 j := by
                  rw [aSeq_sq hk.1.1]
                  exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by nlinarith)
                calc aSeq k ^ 4 = aSeq k ^ 2 * aSeq k ^ 2 := by ring
                  _ ≤ (1 / log2 j) * aSeq k ^ 2 :=
                      mul_le_mul_of_nonneg_right ha_sq_le (sq_nonneg _)
              set S1 := ∑ k ∈ kWindow j, aSeq k ^ 2
              set S2 := ∑ k ∈ kWindow j, aSeq k ^ 4
              have ht4_nn : 0 ≤ t ^ 4 / 12 := by positivity
              nlinarith
    have hchar_eq : (fun j : ℕ ↦ charFun (μ.map (indepZ fam T j)) t) =
        fun j : ℕ ↦ (P j : ℂ) := by
      ext j
      rw [indepZ_charFun fam hT j t]
      dsimp [P]
      push_cast
      rfl
    have hlimC : Tendsto (fun j : ℕ ↦ (P j : ℂ)) atTop
        (nhds ((Real.exp (-(sigmaSq * t ^ 2 / 2)) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp hP_lim
    rw [hchar_eq]
    convert hlimC using 2
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring

/-- **Proposition 2.8 (part 3) / Theorem 2.5(b)** (`\label{prop: middle}`, lines 304, 499–505):
there exists a universal constant `C > 0` such that `sup_{j : ℕ} E[Z_j⁶] ≤ C σ⁶`. -/
theorem bddAbove_sixth_moment_indepZ [IsProbabilityMeasure μ]
    (fam : KosloffVolnyRademacherFamily T μ) (hT : MeasurePreserving T μ μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, ∫ x, (indepZ fam T j x) ^ 6 ∂μ ≤ C * sigma ^ 6 := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := sum_aSeq_sq_sub_half_sigmaSq_abs_le
  let M : ℝ := max (sigmaSq / 2 + C₀)
    (∑ k ∈ Finset.Icc 2 (kUpperBound 16), aSeq k ^ 2)
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity [sigmaSq_pos]) (le_max_left _ _)
  refine ⟨15 * (2 * M) ^ 3 / sigma ^ 6, by positivity [sigma_pos], fun j ↦ ?_⟩
  obtain ⟨s, w, hs_bnd, hw_sq, hZ_eq, _⟩ := indepZ_eq_rademacher_finset fam T j
  have hS_le : ∑ k ∈ kWindow j, aSeq k ^ 2 ≤ M := by
    by_cases hj16 : 16 ≤ j
    · rw [kWindow_eq_filter_two_mul hj16]
      have hb := (abs_le.mp (hC₀ j hj16)).2
      have hj_real : (16 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj16
      have hlj : 4 ≤ log2 j := by rw [← log2_sixteen]; exact log2_le_log2 (by norm_num) hj_real
      have hllj : 2 ≤ log2 (log2 j) := by rw [← log2_four]; exact log2_le_log2 (by norm_num) hlj
      have hdiv : C₀ / (log2 j * log2 (log2 j)) ≤ C₀ := div_le_self hC₀_pos.le (by nlinarith)
      linarith [le_max_left (sigmaSq / 2 + C₀)
        (∑ k ∈ Finset.Icc 2 (kUpperBound 16), aSeq k ^ 2)]
    · push Not at hj16
      have hsub : kWindow j ⊆ Finset.Icc 2 (kUpperBound 16) := by
        intro k hk
        simp only [kWindow, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
        have hku : kUpperBound j ≤ kUpperBound 16 := by
          rw [kUpperBound_def, kUpperBound_def]
          have : (j + 1) ^ 2 ≤ (16 + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          omega
        exact ⟨hk.1.1, hk.1.2.trans hku⟩
      calc ∑ k ∈ kWindow j, aSeq k ^ 2
          ≤ ∑ k ∈ Finset.Icc 2 (kUpperBound 16), aSeq k ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ sq_nonneg _)
        _ ≤ M := le_max_right _ _
  simp_rw [hZ_eq]
  calc ∫ x, (∑ p ∈ s, w p * fam.hBar p.1 (T^[p.2] x)) ^ 6 ∂μ
      ≤ 15 * (∑ p ∈ s, w p ^ 2) ^ 3 :=
        rademacher_finset_sixth_moment_le fam hT s hs_bnd w
    _ = 15 * (2 * ∑ k ∈ kWindow j, aSeq k ^ 2) ^ 3 := by rw [hw_sq]
    _ ≤ 15 * (2 * M) ^ 3 := by
        have hnn : 0 ≤ 2 * ∑ k ∈ kWindow j, aSeq k ^ 2 :=
          mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        gcongr
    _ = (15 * (2 * M) ^ 3 / sigma ^ 6) * sigma ^ 6 := by
        field_simp [sigma_pos.ne']

end MiddleScale

/-! ### 4. Lemma 2.11, Theorem 2.5, Erratum Counterexample, and Corollary 2.6 -/

section MainTheorem

variable {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X}

/-- **Lemma 2.11** (`\label{lem: estimate of Z vs V}`, Section 2.1, lines 507–525):
`∑_{j=4}^n (‖Z_j‖₂ - σ)² ≲ n / (log₂ n · log₂ log₂ n)`. -/
theorem sum_norm_indepZ_sub_sigma_sq_le [IsProbabilityMeasure μ]
    (fam : KosloffVolnyRademacherFamily T μ) (hT : MeasurePreserving T μ μ) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧ ∀ n : ℕ, N₀ ≤ n →
      ∑ j ∈ Finset.Icc 4 n,
        (Real.sqrt (∫ x, (indepZ fam T j x) ^ 2 ∂μ) - sigma) ^ 2 ≤
          C * (n : ℝ) / (log2 n * log2 (log2 n)) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := sum_aSeq_sq_sub_half_sigmaSq_abs_le
  refine ⟨12 * max 30 (2 * C₀) + 32 * C₀ + 8 * C₀, 65536, by positivity, fun n hn ↦ ?_⟩
  have hn_real : (65536 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog2_base : log2 65536 = 16 := by
    have : (65536 : ℝ) = (2 : ℝ) ^ (16 : ℕ) := by norm_num
    rw [this, log2_pow]; norm_num
  have hlogn : 16 ≤ log2 n := by rw [← hlog2_base]; exact log2_le_log2 (by norm_num) hn_real
  have hloglogn : 4 ≤ log2 (log2 n) := by
    rw [← log2_sixteen]; exact log2_le_log2 (by norm_num) hlogn
  have hlogn_le_n : log2 n ≤ (n : ℝ) := by
    have h1 : log2 n ≤ (2 : ℝ) ^ log2 n := by
      set x : ℝ := log2 n
      set y : ℝ := x * Real.log 2
      have hy : 0 ≤ y := mul_nonneg (by linarith) log_two_pos.le
      have hsum := Real.sum_le_exp_of_nonneg hy 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial_zero,
        Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one,
        div_one, zero_add] at hsum
      have hcomm : Real.log 2 * x = y := mul_comm _ _
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2) x, hcomm]
      have hmul : 2 * x ≤ 3 * y := by dsimp [y]; nlinarith [two_thirds_lt_log_two]
      have hsq : 4 * x ^ 2 ≤ 9 * y ^ 2 := by nlinarith
      nlinarith [sq_nonneg (2 * x - 3)]
    rwa [two_rpow_log2 (by linarith)] at h1
  have hll_le_l : log2 (log2 n) ≤ log2 n := by
    have h1 : log2 (log2 n) ≤ (2 : ℝ) ^ log2 (log2 n) := by
      set x : ℝ := log2 (log2 n)
      set y : ℝ := x * Real.log 2
      have hy : 0 ≤ y := mul_nonneg (by linarith) log_two_pos.le
      have hsum := Real.sum_le_exp_of_nonneg hy 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial_zero,
        Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one,
        div_one, zero_add] at hsum
      have hcomm : Real.log 2 * x = y := mul_comm _ _
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2) x, hcomm]
      have hmul : 2 * x ≤ 3 * y := by dsimp [y]; nlinarith [two_thirds_lt_log_two]
      have hsq : 4 * x ^ 2 ≤ 9 * y ^ 2 := by nlinarith
      nlinarith [sq_nonneg (2 * x - 3)]
    rwa [two_rpow_log2 (by linarith)] at h1
  have hterm_abs : ∀ j : ℕ,
      (Real.sqrt (∫ x, (indepZ fam T j x) ^ 2 ∂μ) - sigma) ^ 2 ≤
        |∫ x, (indepZ fam T j x) ^ 2 ∂μ - sigmaSq| := by
    intro j
    set v : ℝ := ∫ x, (indepZ fam T j x) ^ 2 ∂μ
    have hv_nn : 0 ≤ v := integral_nonneg fun x ↦ sq_nonneg _
    have hdiff_eq : (Real.sqrt v + sigma) * (Real.sqrt v - sigma) = v - sigmaSq := by
      rw [← sq_sub_sq, Real.sq_sqrt hv_nn, sigma_sq]
    have habs_le : |Real.sqrt v - sigma| ≤ Real.sqrt v + sigma := by
      rw [abs_le]
      constructor <;> linarith [Real.sqrt_nonneg v, sigma_pos]
    have hvs_pos : 0 < Real.sqrt v + sigma := by linarith [Real.sqrt_nonneg v, sigma_pos]
    calc (Real.sqrt v - sigma) ^ 2 = |Real.sqrt v - sigma| * |Real.sqrt v - sigma| := by
          rw [← sq_abs, sq]
      _ ≤ (Real.sqrt v + sigma) * |Real.sqrt v - sigma| :=
          mul_le_mul_of_nonneg_right habs_le (abs_nonneg _)
      _ = |(Real.sqrt v + sigma) * (Real.sqrt v - sigma)| := by
          rw [abs_mul, abs_of_pos hvs_pos]
      _ = |v - sigmaSq| := by rw [hdiff_eq]
  have hvar_bound_16 : ∀ j : ℕ, 16 ≤ j →
      |∫ x, (indepZ fam T j x) ^ 2 ∂μ - sigmaSq| ≤ 2 * C₀ / (log2 j * log2 (log2 j)) := by
    intro j hj16
    rw [indepZ_integral_sq fam hT j, kWindow_eq_filter_two_mul hj16]
    have h1 : |2 * ∑ k ∈ (Finset.Icc 2 (2 * j)).filter (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k),
          aSeq k ^ 2 - sigmaSq| =
        2 * |∑ k ∈ (Finset.Icc 2 (2 * j)).filter (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k),
          aSeq k ^ 2 - sigmaSq / 2| := by
      have : 2 * ∑ k ∈ (Finset.Icc 2 (2 * j)).filter (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k),
            aSeq k ^ 2 - sigmaSq =
          2 * (∑ k ∈ (Finset.Icc 2 (2 * j)).filter (fun k ↦ pSeq k ≤ j ∧ j ≤ dSeq k),
            aSeq k ^ 2 - sigmaSq / 2) := by ring
      rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [h1, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hC₀ j hj16) (by norm_num)
  have hvar_bound_4 : ∀ j ∈ Finset.Icc 4 15,
      |∫ x, (indepZ fam T j x) ^ 2 ∂μ - sigmaSq| ≤ 30 := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [indepZ_integral_sq fam hT j]
    have hsub : kWindow j ⊆ Finset.Icc 2 16 := by
      intro k hk
      simp only [kWindow, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      refine ⟨hk.1.1, ?_⟩
      have hp15 : pSeq k ≤ 15 := by omega
      have hlt := pSeq_le_iff.mp hp15
      have h15_1 : ((15 : ℕ) : ℝ) + 1 = 16 := by norm_num
      rw [h15_1, log2_sixteen] at hlt
      have : (k : ℝ) < 16 := by nlinarith
      exact_mod_cast this.le
    have hsum_le15 : ∑ k ∈ kWindow j, aSeq k ^ 2 ≤ 15 := by
      calc ∑ k ∈ kWindow j, aSeq k ^ 2
          ≤ ∑ k ∈ Finset.Icc 2 16, aSeq k ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ sq_nonneg _)
        _ ≤ ∑ _ ∈ Finset.Icc 2 16, (1 : ℝ) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            rw [Finset.mem_Icc] at hk
            have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
            have hlk1 : 1 ≤ log2 k := by rw [← log2_two]; exact log2_le_log2 (by norm_num) hk2
            rw [aSeq_sq hk.1]
            exact div_le_one_of_le₀ (by nlinarith) (by positivity)
        _ = 15 := by simp [Nat.card_Icc]
    have hsum_nn : 0 ≤ ∑ k ∈ kWindow j, aSeq k ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsig_lt : sigmaSq < 2 := by
      rw [sigmaSq_def]
      nlinarith [log_two_pos, log_two_lt_one]
    rw [abs_le]
    constructor <;> linarith [sigmaSq_pos]
  let M : ℕ := Nat.floor (Real.sqrt n)
  have hM_ge256 : 256 ≤ M := by
    rw [Nat.le_floor_iff (Real.sqrt_nonneg _)]
    have h256_eq : (256 : ℝ) = Real.sqrt 65536 := by
      rw [show (65536 : ℝ) = (256 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    push_cast
    rw [h256_eq]; exact Real.sqrt_le_sqrt hn_real
  have hM_le_sqrt : (M : ℝ) ≤ Real.sqrt n := Nat.floor_le (Real.sqrt_nonneg _)
  have hM_lt_n : M < n := by
    have hsqrt_lt : Real.sqrt n < (n : ℝ) :=
      (Real.sqrt_lt' (by positivity)).mpr (by nlinarith)
    have : (M : ℝ) < (n : ℝ) := lt_of_le_of_lt hM_le_sqrt hsqrt_lt
    exact_mod_cast this
  have hsplit : Finset.Icc 4 n =
      (Finset.Icc 4 15 ∪ Finset.Icc 16 M) ∪ Finset.Icc (M + 1) n := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  let C_mid : ℝ := max 30 (2 * C₀)
  have hC_mid_pos : 0 < C_mid := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hS1 : ∑ j ∈ Finset.Icc 4 15,
      (Real.sqrt (∫ x, (indepZ fam T j x) ^ 2 ∂μ) - sigma) ^ 2 ≤
      (12 * C_mid) * (n : ℝ) / (log2 n * log2 (log2 n)) := by
    have h1 : ∑ j ∈ Finset.Icc 4 15,
        (Real.sqrt (∫ x, (indepZ fam T j x) ^ 2 ∂μ) - sigma) ^ 2 ≤ 12 * C_mid := by
      calc ∑ j ∈ Finset.Icc 4 15,
              (Real.sqrt (∫ x, (indepZ fam T j x) ^ 2 ∂μ) - sigma) ^ 2
          ≤ ∑ _ ∈ Finset.Icc 4 15, C_mid :=
            Finset.sum_le_sum fun j hj ↦
              (hterm_abs j).trans ((hvar_bound_4 j hj).trans (le_max_left _ _))
        _ = 12 * C_mid := by simp [Nat.card_Icc]
    have hprod_le_n : log2 n * log2 (log2 n) ≤ (n : ℝ) := by
      have hlj_sqrt : log2 n ≤ Real.sqrt n := by
        have hq : log2 n ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
          have h4 : log2 ((n : ℝ) ^ ((1 : ℝ) / 4)) = log2 n / 4 := by
            rw [log2_rpow_base (by linarith)]; ring
          have hpos14 : 0 < (n : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos (by linarith) _
          have hself : (n : ℝ) ^ ((1 : ℝ) / 4) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 4)) := by
            set x : ℝ := (n : ℝ) ^ ((1 : ℝ) / 4)
            set y : ℝ := x * Real.log 2
            have hy : 0 ≤ y := mul_nonneg hpos14.le log_two_pos.le
            have hsum := Real.sum_le_exp_of_nonneg hy 3
            simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
              Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
              Nat.cast_ofNat, pow_zero, pow_one, div_one, zero_add] at hsum
            have hcomm : Real.log 2 * x = y := mul_comm _ _
            rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2) x, hcomm]
            have hmul : 2 * x ≤ 3 * y := by dsimp [y]; nlinarith [two_thirds_lt_log_two]
            have hsq : 4 * x ^ 2 ≤ 9 * y ^ 2 := by nlinarith
            nlinarith [sq_nonneg (2 * x - 3)]
          have hlog := log2_le_log2 hpos14 hself
          rw [log2_rpow, h4] at hlog
          linarith
        have hq4 : (4 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
          have h4_4 : ((4 : ℝ) ^ (4 : ℕ)) = 256 := by norm_num
          calc (4 : ℝ) = ((4 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
            _ ≤ (n : ℝ) ^ ((1 : ℝ) / 4) :=
                Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
        calc log2 n ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 4) := hq
          _ ≤ (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) := by gcongr
          _ = ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ (2 : ℕ) := by ring
          _ = Real.sqrt n := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
              congr 1; norm_num
      calc log2 n * log2 (log2 n) ≤ Real.sqrt n * Real.sqrt n :=
            mul_le_mul hlj_sqrt (hll_le_l.trans hlj_sqrt) (by linarith) (Real.sqrt_nonneg _)
        _ = (n : ℝ) := Real.mul_self_sqrt (by linarith)
    calc ∑ j ∈ Finset.Icc 4 15,
            (Real.sqrt (∫ x, (indepZ fam T j x) ^ 2 ∂μ) - sigma) ^ 2
        ≤ 12 * C_mid := h1
      _ ≤ (12 * C_mid) * ((n : ℝ) / (log2 n * log2 (log2 n))) :=
          le_mul_of_one_le_right (by positivity) ((one_le_div (by positivity)).mpr hprod_le_n)
      _ = (12 * C_mid) * (n : ℝ) / (log2 n * log2 (log2 n)) := by ring
  have hS2 : ∑ j ∈ Finset.Icc 16 M,
      (Real.sqrt (∫ x, (indepZ fam T j x) ^ 2 ∂μ) - sigma) ^ 2 ≤
      (32 * C₀) * (n : ℝ) / (log2 n * log2 (log2 n)) := by
    have hitem2 : ∀ j ∈ Finset.Icc 16 M,
        (Real.sqrt (∫ x, (indepZ fam T j x) ^ 2 ∂μ) - sigma) ^ 2 ≤ 2 * C₀ := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      have hj_real : (16 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
      have hlj : 4 ≤ log2 j := by rw [← log2_sixteen]; exact log2_le_log2 (by norm_num) hj_real
      have hllj : 2 ≤ log2 (log2 j) := by rw [← log2_four]; exact log2_le_log2 (by norm_num) hlj
      exact (hterm_abs j).trans ((hvar_bound_16 j hj.1).trans
        (div_le_self (by positivity) (by nlinarith)))
    have hM_bnd : (M : ℝ) * (2 * C₀) ≤ (32 * C₀) * (n : ℝ) / (log2 n * log2 (log2 n)) := by
      have hprod_le_sqrt : log2 n * log2 (log2 n) ≤ 16 * Real.sqrt n := by
        have hq : log2 n ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
          have h4 : log2 ((n : ℝ) ^ ((1 : ℝ) / 4)) = log2 n / 4 := by
            rw [log2_rpow_base (by linarith)]; ring
          have hpos14 : 0 < (n : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos (by linarith) _
          have hself : (n : ℝ) ^ ((1 : ℝ) / 4) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 4)) := by
            set x : ℝ := (n : ℝ) ^ ((1 : ℝ) / 4)
            set y : ℝ := x * Real.log 2
            have hy : 0 ≤ y := mul_nonneg hpos14.le log_two_pos.le
            have hsum := Real.sum_le_exp_of_nonneg hy 3
            simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
              Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
              Nat.cast_ofNat, pow_zero, pow_one, div_one, zero_add] at hsum
            have hcomm : Real.log 2 * x = y := mul_comm _ _
            rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2) x, hcomm]
            have hmul : 2 * x ≤ 3 * y := by dsimp [y]; nlinarith [two_thirds_lt_log_two]
            have hsq : 4 * x ^ 2 ≤ 9 * y ^ 2 := by nlinarith
            nlinarith [sq_nonneg (2 * x - 3)]
          have hlog := log2_le_log2 hpos14 hself
          rw [log2_rpow, h4] at hlog
          linarith
        calc log2 n * log2 (log2 n) ≤ log2 n * log2 n :=
              mul_le_mul_of_nonneg_left hll_le_l (by linarith)
          _ ≤ (4 * (n : ℝ) ^ ((1 : ℝ) / 4)) * (4 * (n : ℝ) ^ ((1 : ℝ) / 4)) := by gcongr
          _ = 16 * (((n : ℝ) ^ ((1 : ℝ) / 4)) ^ (2 : ℕ)) := by ring
          _ = 16 * Real.sqrt n := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
              congr 1; norm_num
      have h1 : (M : ℝ) * (log2 n * log2 (log2 n)) ≤ 16 * (n : ℝ) := by
        calc (M : ℝ) * (log2 n * log2 (log2 n))
            ≤ Real.sqrt n * (16 * Real.sqrt n) :=
              mul_le_mul hM_le_sqrt hprod_le_sqrt (by positivity) (Real.sqrt_nonneg _)
          _ = 16 * (Real.sqrt n * Real.sqrt n) := by ring
          _ = 16 * (n : ℝ) := by rw [Real.mul_self_sqrt (by linarith)]
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    calc ∑ j ∈ Finset.Icc 16 M,
            (Real.sqrt (∫ x, (indepZ fam T j x) ^ 2 ∂μ) - sigma) ^ 2
        ≤ ∑ _ ∈ Finset.Icc 16 M, 2 * C₀ := Finset.sum_le_sum hitem2
      _ = ((Finset.Icc 16 M).card : ℝ) * (2 * C₀) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M : ℝ) * (2 * C₀) := by
          have hcard_le : ((Finset.Icc 16 M).card : ℝ) ≤ (M : ℝ) := by
            simp only [Nat.card_Icc]; exact_mod_cast (show M + 1 - 16 ≤ M by omega)
          gcongr
      _ ≤ (32 * C₀) * (n : ℝ) / (log2 n * log2 (log2 n)) := hM_bnd
  have hS3 : ∑ j ∈ Finset.Icc (M + 1) n,
      (Real.sqrt (∫ x, (indepZ fam T j x) ^ 2 ∂μ) - sigma) ^ 2 ≤
      (8 * C₀) * (n : ℝ) / (log2 n * log2 (log2 n)) := by
    have hitem3 : ∀ j ∈ Finset.Icc (M + 1) n,
        (Real.sqrt (∫ x, (indepZ fam T j x) ^ 2 ∂μ) - sigma) ^ 2 ≤
          8 * C₀ / (log2 n * log2 (log2 n)) := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      have hj16 : 16 ≤ j := by omega
      have hsqrt_lt_j : Real.sqrt n < (j : ℝ) := by
        have hlt : Real.sqrt n < (M : ℝ) + 1 := Nat.lt_floor_add_one _
        have hj_ge : (M : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hj.1
        linarith
      have hlj_ge : log2 n / 2 ≤ log2 j := by
        have h1 : log2 (Real.sqrt n) ≤ log2 j :=
          log2_le_log2 (Real.sqrt_pos.mpr (by linarith)) hsqrt_lt_j.le
        have h2 : log2 (Real.sqrt n) = log2 n / 2 := by
          rw [Real.sqrt_eq_rpow, log2_rpow_base (by linarith)]; ring
        linarith
      have hllj_ge : log2 (log2 n) / 2 ≤ log2 (log2 j) := by
        calc log2 (log2 n) / 2 ≤ log2 (log2 n) - 1 := by linarith
          _ = log2 (log2 n / 2) := by rw [log2_div (by linarith) (by norm_num), log2_two]
          _ ≤ log2 (log2 j) := log2_le_log2 (by linarith) hlj_ge
      calc (Real.sqrt (∫ x, (indepZ fam T j x) ^ 2 ∂μ) - sigma) ^ 2
          ≤ |∫ x, (indepZ fam T j x) ^ 2 ∂μ - sigmaSq| := hterm_abs j
        _ ≤ 2 * C₀ / (log2 j * log2 (log2 j)) := hvar_bound_16 j hj16
        _ ≤ 2 * C₀ / ((log2 n / 2) * (log2 (log2 n) / 2)) := by
            refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
            exact mul_le_mul hlj_ge hllj_ge (by linarith) (by linarith)
        _ = 8 * C₀ / (log2 n * log2 (log2 n)) := by
            field_simp [(by linarith : log2 n ≠ 0), (by linarith : log2 (log2 n) ≠ 0)]; ring
    calc ∑ j ∈ Finset.Icc (M + 1) n,
            (Real.sqrt (∫ x, (indepZ fam T j x) ^ 2 ∂μ) - sigma) ^ 2
        ≤ ∑ _ ∈ Finset.Icc (M + 1) n, 8 * C₀ / (log2 n * log2 (log2 n)) := Finset.sum_le_sum hitem3
      _ = ((Finset.Icc (M + 1) n).card : ℝ) * (8 * C₀ / (log2 n * log2 (log2 n))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (8 * C₀ / (log2 n * log2 (log2 n))) := by
          have hcard_le : ((Finset.Icc (M + 1) n).card : ℝ) ≤ (n : ℝ) := by
            simp only [Nat.card_Icc]; exact_mod_cast (show n + 1 - (M + 1) ≤ n by omega)
          gcongr
      _ = (8 * C₀) * (n : ℝ) / (log2 n * log2 (log2 n)) := by ring
  rw [hsplit,
    Finset.sum_union (Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
      simp only [Finset.mem_Icc, Finset.mem_union] at hj1 hj2; omega),
    Finset.sum_union (Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
      simp only [Finset.mem_Icc] at hj1 hj2; omega)]
  have hcomb : (12 * C_mid) * (n : ℝ) / (log2 n * log2 (log2 n)) +
      (32 * C₀) * (n : ℝ) / (log2 n * log2 (log2 n)) +
      (8 * C₀) * (n : ℝ) / (log2 n * log2 (log2 n)) =
      (12 * max 30 (2 * C₀) + 32 * C₀ + 8 * C₀) * (n : ℝ) / (log2 n * log2 (log2 n)) := by
    dsimp [C_mid]; ring
  linarith [hS1, hS2, hS3, hcomb]

/-- **Theorem 2.5** (`\label{thm: main}`, Section 2.1, lines 251–266):
combining distributional convergence `Z_j ⇒ N(0, σ²)`, uniform sixth-moment bound,
Lemma 2.11 variance-rate bound, and super-polynomial tail approximation
`μ(|S_n(F_raw) - ∑_{j=1}^n Z_j| > √n · b_n) = o(n⁻²)`. -/
theorem thm_main [IsProbabilityMeasure μ]
    (fam : KosloffVolnyRademacherFamily T μ) (hT : MeasurePreserving T μ μ) :
    TendstoInDistribution (indepZ fam T) atTop (id : ℝ → ℝ) (fun _ ↦ μ)
      (gaussianReal 0 (Real.toNNReal sigmaSq)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, ∫ x, (indepZ fam T j x) ^ 6 ∂μ ≤ C * sigma ^ 6) ∧
    (∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧ ∀ n : ℕ, N₀ ≤ n →
      ∑ j ∈ Finset.Icc 1 n,
        (Real.sqrt (∫ x, (indepZ fam T j x) ^ 2 ∂μ) - sigma) ^ 2 ≤
          C * (n : ℝ) / (log2 n * log2 (log2 n))) ∧
    (∀ {b : ℕ → ℝ}, (∀ᶠ n in atTop, 0 < b n) →
      Tendsto (fun n : ℕ ↦ b n * Real.sqrt (log2 (log2 n) / lg3 n)) atTop atTop →
      Tendsto (fun n : ℕ ↦
        (n : ℝ) ^ 2 *
          (μ {x | Real.sqrt n * b n <
            |birkhoffSum (specialFunRaw fam T) T n x -
              ∑ j ∈ Finset.Icc 1 n, indepZ fam T j x|}).toReal)
        atTop (nhds 0)) := by
  refine ⟨tendstoInDistribution_indepZ fam hT, bddAbove_sixth_moment_indepZ fam hT, ?_, ?_⟩
  · obtain ⟨C₁, N₁, hC₁_pos, hC₁⟩ := sum_norm_indepZ_sub_sigma_sq_le fam hT
    let B₀ : ℝ := ∑ j ∈ Finset.Icc 1 3,
      (Real.sqrt (∫ x, (indepZ fam T j x) ^ 2 ∂μ) - sigma) ^ 2
    have hB₀_nn : 0 ≤ B₀ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    refine ⟨C₁ + B₀, max N₁ 256, by positivity, fun n hn ↦ ?_⟩
    have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
    have hn256 : 256 ≤ n := (le_max_right _ _).trans hn
    have hn_real : (256 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn256
    have hlogn : 4 ≤ log2 n := by
      rw [← log2_sixteen]; exact log2_le_log2 (by norm_num) (by linarith)
    have hloglogn : 2 ≤ log2 (log2 n) := by rw [← log2_four]; exact log2_le_log2 (by norm_num) hlogn
    have hsplit : Finset.Icc 1 n = Finset.Icc 1 3 ∪ Finset.Icc 4 n := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hprod_le_n : log2 n * log2 (log2 n) ≤ (n : ℝ) := by
      have hlj_sqrt : log2 n ≤ Real.sqrt n := by
        have hq : log2 n ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
          have h4 : log2 ((n : ℝ) ^ ((1 : ℝ) / 4)) = log2 n / 4 := by
            rw [log2_rpow_base (by linarith)]; ring
          have hpos14 : 0 < (n : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos (by linarith) _
          have hself : (n : ℝ) ^ ((1 : ℝ) / 4) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 4)) := by
            set x : ℝ := (n : ℝ) ^ ((1 : ℝ) / 4)
            set y : ℝ := x * Real.log 2
            have hy : 0 ≤ y := mul_nonneg hpos14.le log_two_pos.le
            have hsum := Real.sum_le_exp_of_nonneg hy 3
            simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
              Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
              Nat.cast_ofNat, pow_zero, pow_one, div_one, zero_add] at hsum
            have hcomm : Real.log 2 * x = y := mul_comm _ _
            rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2) x, hcomm]
            have hmul : 2 * x ≤ 3 * y := by dsimp [y]; nlinarith [two_thirds_lt_log_two]
            have hsq : 4 * x ^ 2 ≤ 9 * y ^ 2 := by nlinarith
            nlinarith [sq_nonneg (2 * x - 3)]
          have hlog := log2_le_log2 hpos14 hself
          rw [log2_rpow, h4] at hlog
          linarith
        have hq4 : (4 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
          have h256_le : ((4 : ℝ) ^ (4 : ℕ)) ≤ (n : ℝ) := by norm_num; linarith
          calc (4 : ℝ) = ((4 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
            _ ≤ (n : ℝ) ^ ((1 : ℝ) / 4) :=
                Real.rpow_le_rpow (by norm_num) h256_le (by norm_num)
        calc log2 n ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 4) := hq
          _ ≤ (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) := by gcongr
          _ = ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ (2 : ℕ) := by ring
          _ = Real.sqrt n := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
              congr 1; norm_num
      have hll_le_l : log2 (log2 n) ≤ log2 n := by
        have h1 : log2 (log2 n) ≤ (2 : ℝ) ^ log2 (log2 n) := by
          set x : ℝ := log2 (log2 n)
          set y : ℝ := x * Real.log 2
          have hy : 0 ≤ y := mul_nonneg (by linarith) log_two_pos.le
          have hsum := Real.sum_le_exp_of_nonneg hy 3
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial_zero,
            Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one,
            div_one, zero_add] at hsum
          have hcomm : Real.log 2 * x = y := mul_comm _ _
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2) x, hcomm]
          have hmul : 2 * x ≤ 3 * y := by dsimp [y]; nlinarith [two_thirds_lt_log_two]
          have hsq : 4 * x ^ 2 ≤ 9 * y ^ 2 := by nlinarith
          nlinarith [sq_nonneg (2 * x - 3)]
        rwa [two_rpow_log2 (by linarith)] at h1
      calc log2 n * log2 (log2 n) ≤ Real.sqrt n * Real.sqrt n :=
            mul_le_mul hlj_sqrt (hll_le_l.trans hlj_sqrt) (by linarith) (Real.sqrt_nonneg _)
        _ = (n : ℝ) := Real.mul_self_sqrt (by linarith)
    have hB₀_le : B₀ ≤ B₀ * (n : ℝ) / (log2 n * log2 (log2 n)) := by
      calc B₀ ≤ B₀ * ((n : ℝ) / (log2 n * log2 (log2 n))) :=
            le_mul_of_one_le_right hB₀_nn ((one_le_div (by positivity)).mpr hprod_le_n)
        _ = B₀ * (n : ℝ) / (log2 n * log2 (log2 n)) := by ring
    rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
      simp only [Finset.mem_Icc] at hj1 hj2; omega)]
    have hcomb : B₀ * (n : ℝ) / (log2 n * log2 (log2 n)) +
        C₁ * (n : ℝ) / (log2 n * log2 (log2 n)) =
        (C₁ + B₀) * (n : ℝ) / (log2 n * log2 (log2 n)) := by ring
    linarith [hB₀_le, hC₁ n hn1, hcomb]
  · intro b hb_pos hb_lim
    have hb_lim₁ : Tendsto (fun n : ℕ ↦ b n * Real.sqrt (log2 (log2 n))) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ hb_lim
      filter_upwards [hb_pos, eventually_ge_atTop 16] with n hbn hn16
      have hn_real : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
      have hlogn : 4 ≤ log2 n := by rw [← log2_sixteen]; exact log2_le_log2 (by norm_num) hn_real
      have hloglogn : 2 ≤ log2 (log2 n) := by
        rw [← log2_four]; exact log2_le_log2 (by norm_num) hlogn
      have hlg3n : 1 ≤ lg3 n := by
        rw [← lg3_sixteen]
        exact lg3_monotoneOn (mem_Ici.mpr (by norm_num)) (mem_Ici.mpr (by linarith)) (by linarith)
      have hsqrt_ge : 1 ≤ Real.sqrt (lg3 n) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hlg3n
      have hdiv : Real.sqrt (log2 (log2 n) / lg3 n) ≤ Real.sqrt (log2 (log2 n)) := by
        rw [Real.sqrt_div (by linarith)]
        exact div_le_self (Real.sqrt_nonneg _) hsqrt_ge
      exact mul_le_mul_of_nonneg_left hdiv hbn.le
    have h1 := prop_small_and_large fam hT hb_pos hb_lim₁
    have h2 := prop_middle_tail fam hT hb_pos hb_lim
    have hsum_lim : Tendsto (fun n : ℕ ↦
        (n : ℝ) ^ 2 *
          (μ {x | (Real.sqrt n * b n) / 2 ≤ |partI fam T n x + partIII fam T n x|}).toReal +
        (n : ℝ) ^ 2 *
          (μ {x | (Real.sqrt n * b n) / 2 <
            |partII fam T n x - ∑ j ∈ Finset.Icc 1 n, indepZ fam T j x|}).toReal)
        atTop (nhds 0) := by
      simpa using h1.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
      (Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hae := birkhoffSum_specialFunRaw_eq_split fam hT n
    have hsub_ae : {x | Real.sqrt n * b n <
          |birkhoffSum (specialFunRaw fam T) T n x -
            ∑ j ∈ Finset.Icc 1 n, indepZ fam T j x|} ≤ᵐ[μ]
        {x | (Real.sqrt n * b n) / 2 ≤ |partI fam T n x + partIII fam T n x|} ∪
        {x | (Real.sqrt n * b n) / 2 <
          |partII fam T n x - ∑ j ∈ Finset.Icc 1 n, indepZ fam T j x|} := by
      filter_upwards [hae] with x hx hgt
      rw [hx] at hgt
      rw [mem_union, mem_ofPred_eq, mem_ofPred_eq]
      by_contra hnot
      push Not at hnot
      have heq_split : partI fam T n x + partII fam T n x + partIII fam T n x -
          ∑ j ∈ Finset.Icc 1 n, indepZ fam T j x =
        (partI fam T n x + partIII fam T n x) +
          (partII fam T n x - ∑ j ∈ Finset.Icc 1 n, indepZ fam T j x) := by ring
      rw [heq_split] at hgt
      have htri := abs_add_le (partI fam T n x + partIII fam T n x)
        (partII fam T n x - ∑ j ∈ Finset.Icc 1 n, indepZ fam T j x)
      linarith [hnot.1, hnot.2]
    have hfin1 : μ {x | (Real.sqrt n * b n) / 2 ≤ |partI fam T n x + partIII fam T n x|} ≠ ∞ :=
      measure_ne_top μ _
    have hfin2 : μ {x | (Real.sqrt n * b n) / 2 <
        |partII fam T n x - ∑ j ∈ Finset.Icc 1 n, indepZ fam T j x|} ≠ ∞ :=
      measure_ne_top μ _
    have hm_le : (μ {x | Real.sqrt n * b n <
          |birkhoffSum (specialFunRaw fam T) T n x -
            ∑ j ∈ Finset.Icc 1 n, indepZ fam T j x|}).toReal ≤
        (μ {x | (Real.sqrt n * b n) / 2 ≤ |partI fam T n x + partIII fam T n x|}).toReal +
        (μ {x | (Real.sqrt n * b n) / 2 <
          |partII fam T n x - ∑ j ∈ Finset.Icc 1 n, indepZ fam T j x|}).toReal := by
      have hunion := (measure_mono_ae hsub_ae).trans (measure_union_le _ _)
      calc (μ {x | Real.sqrt n * b n <
              |birkhoffSum (specialFunRaw fam T) T n x -
                ∑ j ∈ Finset.Icc 1 n, indepZ fam T j x|}).toReal
          ≤ (μ {x | (Real.sqrt n * b n) / 2 ≤ |partI fam T n x + partIII fam T n x|} +
              μ {x | (Real.sqrt n * b n) / 2 <
                |partII fam T n x - ∑ j ∈ Finset.Icc 1 n, indepZ fam T j x|}).toReal :=
            ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) hunion
        _ = _ := ENNReal.toReal_add hfin1 hfin2
    calc (n : ℝ) ^ 2 *
          (μ {x | Real.sqrt n * b n <
            |birkhoffSum (specialFunRaw fam T) T n x -
              ∑ j ∈ Finset.Icc 1 n, indepZ fam T j x|}).toReal
        ≤ (n : ℝ) ^ 2 *
          ((μ {x | (Real.sqrt n * b n) / 2 ≤ |partI fam T n x + partIII fam T n x|}).toReal +
           (μ {x | (Real.sqrt n * b n) / 2 <
             |partII fam T n x - ∑ j ∈ Finset.Icc 1 n, indepZ fam T j x|}).toReal) :=
          mul_le_mul_of_nonneg_left hm_le (sq_nonneg _)
      _ = _ := by ring

end MainTheorem

end Papers.arxiv_2610_22073
