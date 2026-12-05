module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen Fu, Jiange Li, "Central limit theorem
   in Rényi divergence for lattice random variables", arXiv:2608.16144,
   https://arxiv.org/abs/2608.16144. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_16144/README.md.
-/

public import Mathlib.Probability.Moments.Basic
public import Papers.arxiv_2608_16144.Basic
public import Papers.arxiv_2608_16144.DivergenceBridges

import Mathlib.Probability.Independence.InfinitePi
import Papers.arxiv_2608_16144.EnhancedSubGaussian
import Papers.arxiv_2608_16144.GaussianMoments
import Papers.arxiv_2608_16144.SubGaussian
import Papers.arxiv_2608_16144.TailEstimates

/-!
# Eventual Rényi Summability and Tilted-MGF Lattice Bounds

Formalizes the eventual summability of $A_{n,\alpha}$ (`eq:I_1+I_2+I_3` summability step) and
tilted-MGF lattice moment bounds used in Section 8.1 (`ssec:sufficiency`) of Zhen Fu and Jiange Li,
*"Central limit theorem in Rényi divergence for lattice random variables"* (`arXiv:2608.16144`),
verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_16144.exp_and_pos_of_renyiDiv_lt_top`: global exponential integrability of
  `μ` and strict positivity of `renyiSumA` at `n₀` from `D_α(S_{n₀} ‖ Z_{n₀}) < ∞`.
* `Papers.arxiv_2608_16144.ratio_rpow_le_of_sumMass_le`: pointwise Rényi-ratio bound from a
  sub-Gaussian probability mass upper bound.
* `Papers.arxiv_2608_16144.summable_and_tsum_tilted_mgf_pow_le`: lattice integrability and linear
  `O(n)` series bound for high powers of the tilted MGF ratio `ψ(x_{n,k} / (β √n))`.
* `Papers.arxiv_2608_16144.eventually_summable_and_renyiDiv_lt_top_of_subGaussian`: eventual
  summability of the lattice Rényi series and finiteness of `D_α(S_n ‖ Z_n)` under strict
  `β`-sub-Gaussianity.

## Source correspondence

* Section 8.1 (`ssec:sufficiency`, lines 1821--1875) of
  `Renyi_CLT.tex` (`arXiv:2608.16144`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real
open scoped ENNReal

namespace Papers.arxiv_2608_16144

/-- From finite `D_α(S_{n₀} ‖ Z_{n₀})`, deduce global exponential integrability of `μ` and strict
positivity of `renyiSumA P X a h n₀ α`. -/
theorem exp_and_pos_of_renyiDiv_lt_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α a h : ℝ} (hα : 1 < α) {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ) (hlat : IsLatticeLaw μ a h)
    (h_div : renyiDiv (ENNReal.ofReal α) (normalizedSumLaw P X n₀)
      (quantizedGaussianMeasure a h n₀) < ⊤) :
    (∀ t : ℝ, Integrable (fun x : ℝ ↦ Real.exp (t * x)) μ) ∧
      0 < renyiSumA P X a h n₀ α := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have : IsProbabilityMeasure (normalizedSumLaw P X n₀) :=
    isProbabilityMeasure_normalizedSumLaw hX n₀
  have hlat_n₀ := isLatticeLaw_normalizedSumLaw hX h_law hlat hn₀
  have hint_P := integrable_exp_mul_of_renyiDiv_lt_top hα hn₀ h_indep hX h_law hlat h_div
  have hint : ∀ t : ℝ, Integrable (fun x : ℝ ↦ Real.exp (t * x)) μ := fun t ↦ by
    rw [← h_law 0]
    exact (integrable_map_measure (by fun_prop : Continuous fun x : ℝ ↦
      Real.exp (t * x)).aestronglyMeasurable (hX 0)).mpr (hint_P t)
  have hs := (renyiDiv_lt_top_iff_summable hlat.pos_span hn₀ hlat_n₀ hα).mp h_div
  exact ⟨hint, latticeRenyiSumA_pos_of_summable hlat.pos_span hn₀ hlat_n₀ hα hs⟩

/-- Pointwise Rényi-ratio upper bound `p ^ α / q_{n,k} ^ (α - 1)` from a quadratic-exponential
bound `p ≤ B * exp (-x_{n,k}^2 / (2 * β)) * W`. -/
theorem ratio_rpow_le_of_sumMass_le {α β a h B W : ℝ} (hα : 1 < α)
    (hβ : β = α / (α - 1)) (hh : 0 < h) {n : ℕ} (hn : 1 ≤ n) {k : ℤ} {p : ℝ}
    (hp_nn : 0 ≤ p) (hB : 0 ≤ B) (hW : 0 ≤ W)
    (hp_le : p ≤ B * Real.exp (-(latticePoint a h n k) ^ 2 / (2 * β)) * W) :
    p ^ α / (quantizedGaussianWeight a h n k) ^ (α - 1) ≤
      B ^ α * (Real.sqrt (2 * Real.pi) / latticeSpanN h n) ^ (α - 1) * W ^ α := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hα1_pos : 0 < α - 1 := sub_pos.mpr hα
  have hδ_pos : 0 < latticeSpanN h n := latticeSpanN_pos hh hn
  have h2pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  let x : ℝ := latticePoint a h n k
  have hexp_eq : -(x ^ 2 / (2 * β)) * α = -(x ^ 2 / 2) * (α - 1) := by
    rw [hβ]; field_simp [hα_pos.ne', hα1_pos.ne']
  have hp_pow : p ^ α ≤ B ^ α * Real.exp (-(x ^ 2 / 2) * (α - 1)) * W ^ α := by
    calc p ^ α ≤ (B * Real.exp (-x ^ 2 / (2 * β)) * W) ^ α :=
          Real.rpow_le_rpow hp_nn hp_le hα_pos.le
      _ = B ^ α * (Real.exp (-x ^ 2 / (2 * β))) ^ α * W ^ α := by
          rw [Real.mul_rpow (mul_nonneg hB (Real.exp_pos _).le) hW,
            Real.mul_rpow hB (Real.exp_pos _).le]
      _ = B ^ α * Real.exp (-(x ^ 2 / 2) * (α - 1)) * W ^ α := by
          rw [← Real.exp_mul, neg_div, hexp_eq]
  have hq_pow : (quantizedGaussianWeight a h n k) ^ (α - 1) =
      (latticeSpanN h n / Real.sqrt (2 * Real.pi)) ^ (α - 1) *
        Real.exp (-(x ^ 2 / 2) * (α - 1)) := by
    rw [quantizedGaussianWeight_def, stdGaussianPDF_eq, ← mul_assoc, ← div_eq_mul_inv,
      Real.mul_rpow (div_nonneg hδ_pos.le h2pi_pos.le) (Real.exp_pos _).le, ← Real.exp_mul]
  have hq_pos : 0 < (quantizedGaussianWeight a h n k) ^ (α - 1) :=
    Real.rpow_pos_of_pos (quantizedGaussianWeight_pos hh hn k) _
  calc p ^ α / (quantizedGaussianWeight a h n k) ^ (α - 1)
      ≤ (B ^ α * Real.exp (-(x ^ 2 / 2) * (α - 1)) * W ^ α) /
          ((latticeSpanN h n / Real.sqrt (2 * Real.pi)) ^ (α - 1) *
            Real.exp (-(x ^ 2 / 2) * (α - 1))) := by
        rw [← hq_pow]; exact div_le_div_of_nonneg_right hp_pow hq_pos.le
    _ = B ^ α * W ^ α / (latticeSpanN h n / Real.sqrt (2 * Real.pi)) ^ (α - 1) := by
        field_simp [(Real.exp_pos (-(x ^ 2 / 2) * (α - 1))).ne',
          (Real.rpow_pos_of_pos (div_pos hδ_pos h2pi_pos) (α - 1)).ne']
    _ = B ^ α * (Real.sqrt (2 * Real.pi) / latticeSpanN h n) ^ (α - 1) * W ^ α := by
        rw [div_eq_mul_inv, ← Real.inv_rpow (div_nonneg hδ_pos.le h2pi_pos.le), inv_div]; ring

private lemma mgf_iid_pow_eq_normalizedSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ) {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    (mgf (X 0) P t) ^ n = mgf (normalizedSum X n) P (t * Real.sqrt n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hprod : ∏ i ∈ Finset.range n, mgf (X i) P t = (mgf (X 0) P t) ^ n := by
    rw [Finset.prod_congr rfl fun i _ ↦
        congrFun (mgf_congr_identDistrib ⟨hX i, hX 0, by rw [h_law i, h_law 0]⟩) t,
      Finset.prod_const, Finset.card_range]
  rw [← hprod, ← h_indep.mgf_sum₀ hX (Finset.range n)]
  simp only [mgf, Finset.sum_apply, normalizedSum_def]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ by field_simp [(Real.sqrt_pos.mpr hn_pos).ne'])

/-- Summability and linear `O(n)` bound for the `(Nat.ceil α * n₀)`-th power of the tilted MGF
ratio evaluated along the scaled lattice `x_{n,k} / (β √n)`. -/
theorem summable_and_tsum_tilted_mgf_pow_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α β a h : ℝ} (hα : 1 < α) (hβ : β = α / (α - 1)) {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ) (hlat : IsLatticeLaw μ a h)
    (h_div : renyiDiv (ENNReal.ofReal α) (normalizedSumLaw P X n₀)
      (quantizedGaussianMeasure a h n₀) < ⊤) :
    let ℓ : ℕ := Nat.ceil α
    ∃ C_int > 0, ∀ {n : ℕ}, 1 ≤ n →
      Summable (fun k : ℤ ↦
        (mgf id μ (latticePoint a h n k / (β * Real.sqrt n)) *
          Real.exp (-β * (latticePoint a h n k / (β * Real.sqrt n)) ^ 2 / 2)) ^ (ℓ * n₀)) ∧
      (∑' k : ℤ,
        (mgf id μ (latticePoint a h n k / (β * Real.sqrt n)) *
          Real.exp (-β * (latticePoint a h n k / (β * Real.sqrt n)) ^ 2 / 2)) ^ (ℓ * n₀)) ≤
        C_int * (n : ℝ) := by
  intro ℓ
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have : IsProbabilityMeasure μ :=
    h_law 0 ▸ (Measure.isProbabilityMeasure_map_iff (hX 0)).mpr inferInstance
  let ν : Measure ℝ := normalizedSumLaw P X n₀
  have : IsProbabilityMeasure ν := isProbabilityMeasure_normalizedSumLaw hX n₀
  have hh : 0 < h := hlat.pos_span
  have hβ_pos : 0 < β := by rw [hβ]; exact div_pos (zero_lt_one.trans hα) (sub_pos.mpr hα)
  have hαℓ : α ≤ (ℓ : ℝ) := Nat.le_ceil α
  have hℓ1 : 1 ≤ ℓ := by
    have : (1 : ℝ) < (ℓ : ℝ) := hα.trans_le hαℓ
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (ℓ : ℝ))
  let N : ℕ := ℓ * n₀
  have hN1 : 1 ≤ N := Nat.mul_pos hℓ1 hn₀
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ1
  let P' : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ ν)
  let Y : ℕ → (ℕ → ℝ) → ℝ := fun m ω' ↦ ω' m
  have hY_indep : iIndepFun Y P' := iIndepFun_infinitePi (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  have hY_meas : ∀ m, AEMeasurable (Y m) P' := fun m ↦ (measurable_pi_apply m).aemeasurable
  have hY_law : ∀ m, P'.map (Y m) = ν := fun m ↦ Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν) m
  have hcrit := prop_subGaussian_critical hα hβ hh hn₀
    (isLatticeLaw_normalizedSumLaw hX h_law hlat hn₀) h_div hY_indep hY_meas hY_law hℓ1 hαℓ
  let s : ℝ := Real.sqrt ((N : ℝ) * β)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (mul_pos hN_pos hβ_pos)
  let H : ℝ := s * h / β
  have hH_pos : 0 < H := by positivity
  let M_exp : ℝ := (∫ ω', Real.exp ((normalizedSum Y ℓ ω') ^ 2 / (2 * β)) ∂P') + 1
  have hM_nn : 0 ≤ ∫ ω', Real.exp ((normalizedSum Y ℓ ω') ^ 2 / (2 * β)) ∂P' :=
    integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hM_pos : 0 < M_exp := by dsimp only [M_exp]; linarith
  let C_int : ℝ := Real.sqrt (2 * Real.pi) * (β / (s * h)) * subGaussianMGFConst H * M_exp
  have hC_int_pos : 0 < C_int := mul_pos (mul_pos (mul_pos
    (Real.sqrt_pos.mpr (by positivity)) (by positivity)) (subGaussianMGFConst_pos hH_pos)) hM_pos
  refine ⟨C_int, hC_int_pos, fun {n} hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hY_sum_meas : AEMeasurable (normalizedSum Y ℓ) P' := by
    rw [show normalizedSum Y ℓ = fun ω' ↦ (∑ m ∈ Finset.range ℓ, Y m ω') / Real.sqrt ℓ from
      funext (normalizedSum_def Y ℓ)]
    exact (Finset.aemeasurable_fun_sum _ fun m _ ↦ hY_meas m).div_const _
  have hmgf_pow : ∀ t : ℝ,
      (mgf id μ t * Real.exp (-β * t ^ 2 / 2)) ^ N =
        ∫ ω', Real.exp (t * Real.sqrt N * normalizedSum Y ℓ ω' -
          (N : ℝ) * β * t ^ 2 / 2) ∂P' := fun t ↦ by
    have hX0 : mgf id μ t = mgf (X 0) P t := by rw [← h_law 0, mgf_id_map (hX 0)]
    have hSn_meas : AEMeasurable (normalizedSum X n₀) P := by
      rw [show normalizedSum X n₀ = fun ω ↦ (∑ i ∈ Finset.range n₀, X i ω) / Real.sqrt n₀ from
        funext (normalizedSum_def X n₀)]
      exact (Finset.aemeasurable_fun_sum _ fun i _ ↦ hX i).div_const _
    have hSn0 : (mgf (X 0) P t) ^ n₀ = mgf (Y 0) P' (t * Real.sqrt n₀) := by
      rw [mgf_iid_pow_eq_normalizedSum h_indep hX h_law hn₀ t, ← mgf_id_map hSn_meas,
        ← normalizedSumLaw_def, show normalizedSumLaw P X n₀ = ν from rfl, ← hY_law 0,
        mgf_id_map (hY_meas 0)]
    have hYℓ : (mgf (Y 0) P' (t * Real.sqrt n₀)) ^ ℓ =
        mgf (normalizedSum Y ℓ) P' (t * Real.sqrt N) := by
      rw [mgf_iid_pow_eq_normalizedSum hY_indep hY_meas hY_law hℓ1 (t * Real.sqrt n₀),
        show (t * Real.sqrt n₀) * Real.sqrt ℓ = t * Real.sqrt N by
          dsimp only [N]; rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg ℓ)]; ring]
    rw [hX0, mul_pow, show N = n₀ * ℓ by dsimp only [N]; ring, pow_mul, hSn0, hYℓ,
      show n₀ * ℓ = N by dsimp only [N]; ring, ← Real.exp_nat_mul, mgf, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun ω' ↦ ?_)
    dsimp only; rw [← Real.exp_add]; congr 1; ring
  let tk : ℤ → ℝ := fun k ↦ latticePoint a h n k / (β * Real.sqrt n)
  let fk : ℤ → (ℕ → ℝ) → ℝ := fun k ω' ↦
    Real.exp (tk k * Real.sqrt N * normalizedSum Y ℓ ω' - (N : ℝ) * β * tk k ^ 2 / 2)
  have hfk_int : ∀ k : ℤ, Integrable (fk k) P' := fun k ↦ by
    have hmeas : AEStronglyMeasurable (fk k) P' :=
      ((hY_sum_meas.const_mul (tk k * Real.sqrt N)).sub_const _).exp.aestronglyMeasurable
    refine Integrable.mono' (hcrit.1.const_mul 1) hmeas (ae_of_all _ fun ω' ↦ ?_)
    dsimp only [fk]
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
    refine Real.exp_le_exp.mpr ?_
    have hsq : 0 ≤ (normalizedSum Y ℓ ω' - β * Real.sqrt N * tk k) ^ 2 / (2 * β) :=
      div_nonneg (sq_nonneg _) (by positivity)
    have hNsq : (N : ℝ) = (Real.sqrt N) ^ 2 := (Real.sq_sqrt hN_pos.le).symm
    have hsq_id : (normalizedSum Y ℓ ω') ^ 2 / (2 * β) -
        (tk k * Real.sqrt N * normalizedSum Y ℓ ω' - (N : ℝ) * β * tk k ^ 2 / 2) =
        (normalizedSum Y ℓ ω' - β * Real.sqrt N * tk k) ^ 2 / (2 * β) := by
      have : (normalizedSum Y ℓ ω' - β * Real.sqrt N * tk k) ^ 2 / (2 * β) =
          (normalizedSum Y ℓ ω') ^ 2 / (2 * β) -
            (tk k * Real.sqrt N * normalizedSum Y ℓ ω' - (Real.sqrt N) ^ 2 * β * tk k ^ 2 / 2) := by
        field_simp [hβ_pos.ne']; ring
      rw [this, ← hNsq]
    linarith [hsq, hsq_id]
  let a1 : ℝ := s * a / β
  let h1 : ℝ := s * h / (β * (n : ℝ))
  have hh1_pos : 0 < h1 := by positivity
  have hh1_le : h1 ≤ H := by
    dsimp only [h1, H]
    refine div_le_div_of_nonneg_left (mul_pos hs_pos hh).le hβ_pos ?_
    exact le_mul_of_one_le_right hβ_pos.le (by exact_mod_cast hn)
  have hC1_le : 1 + 2 * Real.exp (-2 * Real.pi ^ 2 * (1 : ℕ) / h1 ^ 2) /
      (1 - Real.exp (-2 * Real.pi ^ 2 * (1 : ℕ) / h1 ^ 2)) ≤ subGaussianMGFConst H := by
    let r₁ : ℝ := Real.exp (-2 * Real.pi ^ 2 / h1 ^ 2)
    let r₂ : ℝ := Real.exp (-2 * Real.pi ^ 2 / H ^ 2)
    have hr₂_lt : r₂ < 1 := Real.exp_lt_one_iff.mpr (by
      rw [show -2 * Real.pi ^ 2 / H ^ 2 = -(2 * Real.pi ^ 2 / H ^ 2) by ring]
      exact neg_lt_zero.mpr (by positivity))
    have hr_le : r₁ ≤ r₂ := Real.exp_le_exp.mpr (by
      have hsq_le : h1 ^ 2 ≤ H ^ 2 := pow_le_pow_left₀ hh1_pos.le hh1_le 2
      rw [show -2 * Real.pi ^ 2 / h1 ^ 2 = -(2 * Real.pi ^ 2 / h1 ^ 2) by ring,
        show -2 * Real.pi ^ 2 / H ^ 2 = -(2 * Real.pi ^ 2 / H ^ 2) by ring, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (by positivity) (pow_pos hh1_pos 2) hsq_le)
    rw [Nat.cast_one, mul_one, subGaussianMGFConst_def]
    change 1 + 2 * r₁ / (1 - r₁) ≤ 1 + 2 * r₂ / (1 - r₂)
    have hdiv : 2 * r₁ / (1 - r₁) ≤ 2 * r₂ / (1 - r₂) :=
      (div_le_div_iff₀ (sub_pos.mpr (hr_le.trans_lt hr₂_lt)) (sub_pos.mpr hr₂_lt)).mpr
        (by nlinarith)
    linarith
  have hpt_id : ∀ (ω' : ℕ → ℝ) (k : ℤ),
      fk k ω' = Real.exp ((normalizedSum Y ℓ ω') ^ 2 / (2 * β)) * Real.sqrt (2 * Real.pi) *
        stdGaussianPDF (latticePoint a1 h1 1 k - s * normalizedSum Y ℓ ω' / (β * Real.sqrt N)) := by
    intro ω' k
    have hlat1 : latticePoint a1 h1 1 k = s * tk k := by
      rw [latticePoint_one]; dsimp only [a1, h1, tk]; rw [latticePoint_def]
      field_simp [hβ_pos.ne', hn_pos.ne', hsqn_pos.ne']
      rw [Real.sq_sqrt hn_pos.le]; ring
    rw [hlat1, stdGaussianPDF_eq, mul_assoc (Real.exp ((normalizedSum Y ℓ ω') ^ 2 / (2 * β))),
      ← mul_assoc (Real.sqrt (2 * Real.pi)),
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi)).ne',
      one_mul, ← Real.exp_add]
    dsimp only [fk]; congr 1
    have hs2 : s ^ 2 = (N : ℝ) * β := Real.sq_sqrt (by positivity)
    have hsqN_ne : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
    have h1 : (normalizedSum Y ℓ ω') ^ 2 / (2 * β) +
        -((s * tk k - s * normalizedSum Y ℓ ω' / (β * Real.sqrt N)) ^ 2 / 2) =
        (normalizedSum Y ℓ ω') ^ 2 / (2 * β) -
          s ^ 2 * (tk k - normalizedSum Y ℓ ω' / (β * Real.sqrt N)) ^ 2 / 2 := by ring
    rw [h1, hs2]
    symm
    have hsqN_sq : (Real.sqrt N) ^ 2 = (N : ℝ) := Real.sq_sqrt hN_pos.le
    calc (normalizedSum Y ℓ ω') ^ 2 / (2 * β) -
          (N : ℝ) * β * (tk k - normalizedSum Y ℓ ω' / (β * Real.sqrt N)) ^ 2 / 2
        = (normalizedSum Y ℓ ω') ^ 2 / (2 * β) -
            (N : ℝ) * β * (tk k ^ 2 - 2 * tk k * normalizedSum Y ℓ ω' / (β * Real.sqrt N) +
              (normalizedSum Y ℓ ω') ^ 2 / (β ^ 2 * (Real.sqrt N) ^ 2)) / 2 := by
          congr 2; ring
      _ = (normalizedSum Y ℓ ω') ^ 2 / (2 * β) -
            ((N : ℝ) * β * tk k ^ 2 / 2 -
              (N : ℝ) / Real.sqrt N * tk k * normalizedSum Y ℓ ω' +
              (N : ℝ) / (Real.sqrt N) ^ 2 * (normalizedSum Y ℓ ω') ^ 2 / (2 * β)) := by
          field_simp [hβ_pos.ne', hsqN_ne]
      _ = tk k * Real.sqrt N * normalizedSum Y ℓ ω' - (N : ℝ) * β * tk k ^ 2 / 2 := by
          rw [hsqN_sq, show (N : ℝ) / Real.sqrt N = Real.sqrt N from by
            field_simp [hsqN_ne]; exact hsqN_sq.symm]
          field_simp [hN_pos.ne']
          ring
  have hinner_le : ∀ ω' : ℕ → ℝ,
      (∑' k : ℤ, ENNReal.ofReal (fk k ω')) ≤
        ENNReal.ofReal (Real.sqrt (2 * Real.pi) * (β / (s * h)) * subGaussianMGFConst H * (n : ℝ) *
          Real.exp ((normalizedSum Y ℓ ω') ^ 2 / (2 * β))) := by
    intro ω'
    let b1 : ℝ := s * normalizedSum Y ℓ ω' / (β * Real.sqrt N)
    have hsum_pdf : Summable fun k : ℤ ↦ stdGaussianPDF (latticePoint a1 h1 1 k - b1) := by
      simpa only [pow_one] using
        summable_stdGaussianPDF_pow_sub a1 b1 hh1_pos le_rfl (ℓ := 1) le_rfl
    have hfk_sum : Summable (fun k : ℤ ↦ fk k ω') := by
      simp_rw [hpt_id ω']; exact hsum_pdf.mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ (Real.exp_pos _).le) hfk_sum]
    refine ENNReal.ofReal_le_ofReal ?_
    have htsum_eq : (∑' k : ℤ, fk k ω') =
        Real.exp ((normalizedSum Y ℓ ω') ^ 2 / (2 * β)) * Real.sqrt (2 * Real.pi) *
          ∑' k : ℤ, stdGaussianPDF (latticePoint a1 h1 1 k - b1) := by
      simp_rw [hpt_id ω']; exact tsum_mul_left
    rw [htsum_eq]
    have hpdf_bd := (sum_stdGaussianPDF_sub_le a1 b1 hh1_pos (n := 1) le_rfl).trans hC1_le
    rw [latticeSpanN_one] at hpdf_bd
    have htsum_le : ∑' k : ℤ, stdGaussianPDF (latticePoint a1 h1 1 k - b1) ≤
        h1⁻¹ * subGaussianMGFConst H := by
      rw [inv_mul_eq_div]
      exact (le_div_iff₀' hh1_pos).mpr hpdf_bd
    have hh1_inv : h1⁻¹ = β * (n : ℝ) / (s * h) := by dsimp only [h1]; rw [inv_div]
    calc Real.exp ((normalizedSum Y ℓ ω') ^ 2 / (2 * β)) * Real.sqrt (2 * Real.pi) *
            ∑' k : ℤ, stdGaussianPDF (latticePoint a1 h1 1 k - b1)
        ≤ Real.exp ((normalizedSum Y ℓ ω') ^ 2 / (2 * β)) * Real.sqrt (2 * Real.pi) *
            (h1⁻¹ * subGaussianMGFConst H) :=
          mul_le_mul_of_nonneg_left htsum_le (by positivity)
      _ = _ := by rw [hh1_inv]; ring
  let g_seq : ℤ → ℝ := fun k ↦
    (mgf id μ (tk k) * Real.exp (-β * tk k ^ 2 / 2)) ^ N
  have hg_nn : ∀ k : ℤ, 0 ≤ g_seq k := fun k ↦
    pow_nonneg (mul_nonneg mgf_nonneg (Real.exp_pos _).le) N
  have htsum_enn : (∑' k : ℤ, ENNReal.ofReal (g_seq k)) ≤ ENNReal.ofReal (C_int * (n : ℝ)) := by
    have hterm_eq : ∀ k : ℤ, ENNReal.ofReal (g_seq k) =
        ∫⁻ ω', ENNReal.ofReal (fk k ω') ∂P' := fun k ↦ by
      dsimp only [g_seq]; rw [hmgf_pow (tk k)]
      exact ofReal_integral_eq_lintegral_ofReal (hfk_int k)
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    simp_rw [hterm_eq]
    rw [← lintegral_tsum fun k ↦ (hfk_int k).aemeasurable.ennreal_ofReal]
    have hconst_nn : 0 ≤ Real.sqrt (2 * Real.pi) * (β / (s * h)) *
        subGaussianMGFConst H * (n : ℝ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by positivity))
        (subGaussianMGFConst_pos hH_pos).le) hn_pos.le
    calc ∫⁻ ω', (∑' k : ℤ, ENNReal.ofReal (fk k ω')) ∂P'
        ≤ ∫⁻ ω', ENNReal.ofReal
            (Real.sqrt (2 * Real.pi) * (β / (s * h)) * subGaussianMGFConst H * (n : ℝ) *
              Real.exp ((normalizedSum Y ℓ ω') ^ 2 / (2 * β))) ∂P' :=
          lintegral_mono hinner_le
      _ = ENNReal.ofReal (Real.sqrt (2 * Real.pi) * (β / (s * h)) *
            subGaussianMGFConst H * (n : ℝ) *
              ∫ ω', Real.exp ((normalizedSum Y ℓ ω') ^ 2 / (2 * β)) ∂P') := by
          rw [← ofReal_integral_eq_lintegral_ofReal (hcrit.1.const_mul _)
            (ae_of_all _ fun _ ↦ mul_nonneg hconst_nn (Real.exp_pos _).le), integral_const_mul]
      _ ≤ ENNReal.ofReal (C_int * (n : ℝ)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hM_le : ∫ ω', Real.exp ((normalizedSum Y ℓ ω') ^ 2 / (2 * β)) ∂P' ≤ M_exp := by
            dsimp only [M_exp]; linarith
          calc Real.sqrt (2 * Real.pi) * (β / (s * h)) * subGaussianMGFConst H * (n : ℝ) *
                  ∫ ω', Real.exp ((normalizedSum Y ℓ ω') ^ 2 / (2 * β)) ∂P'
              ≤ Real.sqrt (2 * Real.pi) * (β / (s * h)) * subGaussianMGFConst H * (n : ℝ) *
                  M_exp := mul_le_mul_of_nonneg_left hM_le hconst_nn
            _ = C_int * (n : ℝ) := by dsimp only [C_int]; ring
  have hg_sum : Summable g_seq := by
    have hne : (∑' k : ℤ, ENNReal.ofReal (g_seq k)) ≠ ⊤ :=
      (htsum_enn.trans_lt ENNReal.ofReal_lt_top).ne
    exact (ENNReal.summable_toReal hne).congr fun k ↦ ENNReal.toReal_ofReal (hg_nn k)
  refine ⟨hg_sum, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg hg_nn hg_sum] at htsum_enn
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_int_pos.le hn_pos.le)).mp htsum_enn

/-- Under finite `D_α(S_{n₀} ‖ Z_{n₀})` and strict `β`-sub-Gaussianity, the lattice Rényi series is
eventually summable and `D_α(S_n ‖ Z_n) < ⊤` eventually as `n → ∞`. -/
theorem eventually_summable_and_renyiDiv_lt_top_of_subGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α β a h : ℝ} (hα : 1 < α) (hβ : β = α / (α - 1)) {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P)
    {μ : Measure ℝ} (h_law : ∀ i, P.map (X i) = μ) (hlat : IsLatticeLaw μ a h)
    (h_div : renyiDiv (ENNReal.ofReal α) (normalizedSumLaw P X n₀)
      (quantizedGaussianMeasure a h n₀) < ⊤)
    (h_subG : ∀ t : ℝ, t ≠ 0 → mgf id μ t < Real.exp (β * t ^ 2 / 2)) :
    ∀ᶠ n : ℕ in atTop,
      Summable (fun k : ℤ ↦
        (sumMass P X a h n k) ^ α / (quantizedGaussianWeight a h n k) ^ (α - 1)) ∧
      renyiDiv (ENNReal.ofReal α) (normalizedSumLaw P X n)
        (quantizedGaussianMeasure a h n) < ⊤ := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have : IsProbabilityMeasure μ :=
    h_law 0 ▸ (Measure.isProbabilityMeasure_map_iff (hX 0)).mpr inferInstance
  have hh : 0 < h := hlat.pos_span
  have hα_pos : 0 < α := zero_lt_one.trans hα
  obtain ⟨hint, hA_pos⟩ := exp_and_pos_of_renyiDiv_lt_top hα hn₀ h_indep hX h_law hlat h_div
  obtain ⟨C_int, _, hψ_sum⟩ :=
    summable_and_tsum_tilted_mgf_pow_le hα hβ hn₀ h_indep hX h_law hlat h_div
  let ℓ : ℕ := Nat.ceil α
  let nβ : ℝ := max 2 β * (n₀ : ℝ)
  let C : ℝ := tailModConstant α β h n₀ (renyiSumA P X a h n₀ α)
  have hC_pos : 0 < C := tailModConstant_pos hα hβ hh hn₀ hA_pos
  have hψ_le1 : ∀ t : ℝ, mgf id μ t * Real.exp (-β * t ^ 2 / 2) ≤ 1 := fun t ↦ by
    by_cases ht : t = 0
    · subst ht; simp
    · rw [show Real.exp (-β * t ^ 2 / 2) = (Real.exp (β * t ^ 2 / 2))⁻¹ by
        rw [← Real.exp_neg]; congr 1; ring, ← div_eq_mul_inv]
      exact (div_le_one (Real.exp_pos _)).mpr (h_subG t ht).le
  filter_upwards [eventually_ge_atTop (Nat.ceil (nβ + ((ℓ * n₀ : ℕ) : ℝ) / α) + 1)] with n hn_ge
  have hn_r : nβ + ((ℓ * n₀ : ℕ) : ℝ) / α ≤ (n : ℝ) := by
    have h1 : (Nat.ceil (nβ + ((ℓ * n₀ : ℕ) : ℝ) / α) : ℝ) < (n : ℝ) := by exact_mod_cast hn_ge
    linarith [Nat.le_ceil (nβ + ((ℓ * n₀ : ℕ) : ℝ) / α)]
  have hn_nβ : nβ ≤ (n : ℝ) := by linarith [div_nonneg (Nat.cast_nonneg (ℓ * n₀)) hα_pos.le]
  have hn1 : 1 ≤ n := by
    have hn₀_r : (1 : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast hn₀
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by dsimp only [nβ] at hn_nβ; nlinarith [le_max_left 2 β]
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (n : ℝ))
  have hexp_ge : ((ℓ * n₀ : ℕ) : ℝ) ≤ ((n : ℝ) - nβ) * α := by
    have := (div_le_iff₀ hα_pos).mp (by linarith : ((ℓ * n₀ : ℕ) : ℝ) / α ≤ (n : ℝ) - nβ)
    linarith
  have hdom : Summable fun k : ℤ ↦
      C ^ α * (Real.sqrt (2 * Real.pi) / latticeSpanN h n) ^ (α - 1) *
        (mgf id μ (latticePoint a h n k / (β * Real.sqrt n)) *
          Real.exp (-β * (latticePoint a h n k / (β * Real.sqrt n)) ^ 2 / 2)) ^ (ℓ * n₀) :=
    ((hψ_sum hn1).1).mul_left _
  have hpref_nn : 0 ≤ C ^ α * (Real.sqrt (2 * Real.pi) / latticeSpanN h n) ^ (α - 1) :=
    mul_nonneg (Real.rpow_nonneg hC_pos.le _)
      (Real.rpow_nonneg (div_nonneg (Real.sqrt_nonneg _) (latticeSpanN_pos hh hn1).le) _)
  have hs : Summable fun k : ℤ ↦
      (sumMass P X a h n k) ^ α / (quantizedGaussianWeight a h n k) ^ (α - 1) := by
    refine Summable.of_nonneg_of_le (fun k ↦ div_nonneg (Real.rpow_nonneg measureReal_nonneg _)
      (Real.rpow_pos_of_pos (quantizedGaussianWeight_pos hh hn1 k) _).le) (fun k ↦ ?_) hdom
    let t : ℝ := latticePoint a h n k / (β * Real.sqrt n)
    let ψt : ℝ := mgf id μ t * Real.exp (-β * t ^ 2 / 2)
    have hψ_pos : 0 < ψt := mul_pos (mgf_pos' (NeZero.ne μ) (hint t)) (Real.exp_pos _)
    have hp_le := prop_moderate_large_deviation hα hβ hn₀ h_indep hX h_law hlat h_div hn_nβ k
    have hrat := ratio_rpow_le_of_sumMass_le hα hβ hh hn1 measureReal_nonneg hC_pos.le
      (Real.rpow_nonneg hψ_pos.le _) hp_le
    refine hrat.trans (mul_le_mul_of_nonneg_left ?_ hpref_nn)
    rw [← Real.rpow_mul hψ_pos.le, ← Real.rpow_natCast ψt (ℓ * n₀)]
    exact Real.rpow_le_rpow_of_exponent_ge hψ_pos (hψ_le1 t) hexp_ge
  have : IsProbabilityMeasure (normalizedSumLaw P X n) := isProbabilityMeasure_normalizedSumLaw hX n
  exact ⟨hs, (renyiDiv_lt_top_iff_summable hh hn1
    (isLatticeLaw_normalizedSumLaw hX h_law hlat hn1) hα).mpr hs⟩

end Papers.arxiv_2608_16144
