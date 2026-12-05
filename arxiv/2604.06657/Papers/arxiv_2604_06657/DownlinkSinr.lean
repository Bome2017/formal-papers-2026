module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanxi Zhang, Mingwu Yao, Qinghai Yang, Muyu
   Mei, "Network-Wide PAoI Guarantee in CF-mMIMO Networks with S&C Coexistence: A Unified
   Framework for Spatial Partitioning Toward xURLLC", arXiv:2604.06657 (v1),
   https://arxiv.org/abs/2604.06657. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_06657.ChannelModel
public import Papers.arxiv_2604_06657.ChannelEstimation
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.MixedMoments
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Section VI-A: Conjugate Beamforming, Exact UatF Downlink SINR, and Coverage Probability

Formalization of downlink conjugate beamforming, power normalization (`Eq. (13)`),
the use-and-then-forget (UatF) SINR (`Eq. (14)`), and communication coverage
probability (`Definition 2`, `bare_jrnl.tex:927–964,998–1002`) from `arXiv:2604.06657v1` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Moments of `bfInner` are
derived on `properComplexGaussianMeasure` via `ProperComplex.{Affine,Moments,MixedMoments}`.

## Main declarations

- `bfInner`, `powerNorm`, `powerNorm_eq_closedForm`, `complexVar`, `uatfSinr`.
- `memLp_bfInner`, `integral_bfInner_eq`, `integral_bfInner_self`,
  `integral_normSq_bfInner_ne`, `variance_bfInner_self`, `uatfSinr_eq_closedForm`.
- `commCoverageProb`, `commCoverageProb_nonneg`, `commCoverageProb_le_one`,
  `commCoverageProb_antitone`.
-/

namespace Papers.arxiv_2604_06657

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability

open scoped Matrix ComplexOrder ENNReal

/-! ### Conjugate Beamforming, Power Normalization, and UatF SINR Definitions -/

/-- Conjugate beamforming inner product `Z_{k,i}(ω) = h_k^H C_i h_hat_i`. -/
def bfInner {M K N τ_tr : ℕ} (l : Fin M → Fin K → ℝ)
    (ψ : Fin K → Fin τ_tr → ℂ) (ρ_tr : ℝ) (k i : Fin K)
    (ω : ChannelSampleSpace M K N τ_tr) : ℂ :=
  ∑ m : Fin M, ∑ n : Fin N,
    star (channelVec l m k n ω) * ((precCoeff l ψ ρ_tr m i : ℂ) * lmmseEstimate l ψ ρ_tr m i n ω)

/-- Defining equation for `bfInner`. -/
theorem bfInner_def {M K N τ_tr : ℕ} (l : Fin M → Fin K → ℝ) (ψ : Fin K → Fin τ_tr → ℂ)
    (ρ_tr : ℝ) (k i : Fin K) (ω : ChannelSampleSpace M K N τ_tr) :
    bfInner l ψ ρ_tr k i ω = ∑ m : Fin M, ∑ n : Fin N,
      star (channelVec l m k n ω) *
        ((precCoeff l ψ ρ_tr m i : ℂ) * lmmseEstimate l ψ ρ_tr m i n ω) := (rfl)

/-- Power normalization factor `μ` enforcing unit average transmit power per AP. -/
def powerNorm (M K N τ_tr : ℕ) (l : Fin M → Fin K → ℝ)
    (ψ : Fin K → Fin τ_tr → ℂ) (ρ_tr : ℝ) : ℝ :=
  ((1 / ((M * N : ℕ) : ℝ)) * ∑ i : Fin K, ∫ ω, ∑ m : Fin M, ∑ n : Fin N,
    ‖(precCoeff l ψ ρ_tr m i : ℂ) * lmmseEstimate l ψ ρ_tr m i n ω‖ ^ 2
      ∂channelMeasure M K N τ_tr)⁻¹

/-- Defining equation for `powerNorm`. -/
theorem powerNorm_def (M K N τ_tr : ℕ) (l : Fin M → Fin K → ℝ) (ψ : Fin K → Fin τ_tr → ℂ)
    (ρ_tr : ℝ) :
    powerNorm M K N τ_tr l ψ ρ_tr =
      ((1 / ((M * N : ℕ) : ℝ)) * ∑ i : Fin K, ∫ ω, ∑ m : Fin M, ∑ n : Fin N,
        ‖(precCoeff l ψ ρ_tr m i : ℂ) * lmmseEstimate l ψ ρ_tr m i n ω‖ ^ 2
          ∂channelMeasure M K N τ_tr)⁻¹ := (rfl)

/-- Closed-form evaluation of `powerNorm`: `μ = (1/M ∑_i ∑_m d_{mi} / l_{mi}^2)⁻¹`. -/
theorem powerNorm_eq_closedForm {M K N τ_tr : ℕ} {l : Fin M → Fin K → ℝ}
    {ψ : Fin K → Fin τ_tr → ℂ} {ρ_tr : ℝ} (hN : 1 ≤ N) (hτ : 1 ≤ τ_tr) (hρ : 0 < ρ_tr)
    (hl : ∀ m i, 0 < l m i) (hψ : ∀ i, ∑ t : Fin τ_tr, ‖ψ i t‖ ^ 2 = 1) :
    powerNorm M K N τ_tr l ψ ρ_tr =
      ((1 / (M : ℝ)) *
        ∑ i : Fin K, ∑ m : Fin M, lmmseDenom l ψ ρ_tr m i / (l m i) ^ 2)⁻¹ := by
  rw [powerNorm_def]
  congr 1
  have hint (i : Fin K) (m : Fin M) (n : Fin N) :=
    ((memLp_lmmseEstimate l ψ ρ_tr m i n 2 (by simp)).const_mul
      (precCoeff l ψ ρ_tr m i : ℂ)).norm.integrable_sq
  have hterm (i : Fin K) (m : Fin M) (n : Fin N) :
      ∫ ω, ‖(precCoeff l ψ ρ_tr m i : ℂ) * lmmseEstimate l ψ ρ_tr m i n ω‖ ^ 2
          ∂channelMeasure M K N τ_tr = lmmseDenom l ψ ρ_tr m i / (l m i) ^ 2 := by
    simp_rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, integral_const_mul,
      integral_normSq_lmmseEstimate m i n hτ hρ (fun j ↦ (hl m j).le) (hψ i),
      precCoeff_eq_div, estVar_def]
    field_simp [(lmmseDenom_pos ψ m hτ hρ (fun j ↦ (hl m j).le) i).ne', (hl m i).ne']
  have hsum_i (i : Fin K) :
      (∫ ω, ∑ m : Fin M, ∑ n : Fin N,
          ‖(precCoeff l ψ ρ_tr m i : ℂ) * lmmseEstimate l ψ ρ_tr m i n ω‖ ^ 2
            ∂channelMeasure M K N τ_tr) =
        (N : ℝ) * ∑ m : Fin M, lmmseDenom l ψ ρ_tr m i / (l m i) ^ 2 := by
    rw [integral_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun n _ ↦ hint i m n]
    simp_rw [integral_finsetSum _ fun n _ ↦ hint i _ n, hterm i, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  simp_rw [hsum_i, ← Finset.mul_sum]
  by_cases hM : M = 0
  · subst hM; simp
  · push_cast; field_simp [Nat.cast_ne_zero.mpr hM, (Nat.cast_pos.mpr hN).ne']

/-- Complex variance `Var(Z) = E[‖Z - E[Z]‖^2]`. -/
def complexVar {Ω : Type*} [MeasurableSpace Ω] (Z : Ω → ℂ) (μ : Measure Ω) : ℝ :=
  ∫ ω, ‖Z ω - ∫ ω', Z ω' ∂μ‖ ^ 2 ∂μ

/-- Defining equation for `complexVar`. -/
theorem complexVar_def {Ω : Type*} [MeasurableSpace Ω] (Z : Ω → ℂ) (μ : Measure Ω) :
    complexVar Z μ = ∫ ω, ‖Z ω - ∫ ω', Z ω' ∂μ‖ ^ 2 ∂μ := (rfl)

/-- Use-and-then-forget (UatF) downlink SINR `γ_k` for user `k`. -/
def uatfSinr (M K N τ_tr : ℕ) (l : Fin M → Fin K → ℝ)
    (ψ : Fin K → Fin τ_tr → ℂ) (ρ_tr P : ℝ) (k : Fin K) : ℝ :=
  ‖∫ ω, bfInner l ψ ρ_tr k k ω ∂channelMeasure M K N τ_tr‖ ^ 2 /
    (complexVar (bfInner l ψ ρ_tr k k) (channelMeasure M K N τ_tr) +
      ∑ i ∈ Finset.univ.erase k,
        ∫ ω, ‖bfInner l ψ ρ_tr k i ω‖ ^ 2 ∂channelMeasure M K N τ_tr +
      (powerNorm M K N τ_tr l ψ ρ_tr * P)⁻¹)

/-- Defining equation for `uatfSinr`. -/
theorem uatfSinr_def (M K N τ_tr : ℕ) (l : Fin M → Fin K → ℝ) (ψ : Fin K → Fin τ_tr → ℂ)
    (ρ_tr P : ℝ) (k : Fin K) :
    uatfSinr M K N τ_tr l ψ ρ_tr P k =
      ‖∫ ω, bfInner l ψ ρ_tr k k ω ∂channelMeasure M K N τ_tr‖ ^ 2 /
        (complexVar (bfInner l ψ ρ_tr k k) (channelMeasure M K N τ_tr) +
          ∑ i ∈ Finset.univ.erase k,
            ∫ ω, ‖bfInner l ψ ρ_tr k i ω‖ ^ 2 ∂channelMeasure M K N τ_tr +
          (powerNorm M K N τ_tr l ψ ρ_tr * P)⁻¹) := (rfl)

/-- Every beamforming inner product `bfInner l ψ ρ_tr k i` belongs to `L^2(channelMeasure)`. -/
theorem memLp_bfInner {M K N τ_tr : ℕ} (l : Fin M → Fin K → ℝ)
    (ψ : Fin K → Fin τ_tr → ℂ) (ρ_tr : ℝ) (k i : Fin K) :
    MemLp (bfInner l ψ ρ_tr k i) 2 (channelMeasure M K N τ_tr) := by
  have _ : ENNReal.HolderTriple 4 4 2 :=
    ⟨by rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)]; norm_num [ENNReal.toReal_add]⟩
  rw [show bfInner l ψ ρ_tr k i = fun ω ↦ ∑ m : Fin M, ∑ n : Fin N, star (channelVec l m k n ω) *
      ((precCoeff l ψ ρ_tr m i : ℂ) * lmmseEstimate l ψ ρ_tr m i n ω) from
    funext (bfInner_def l ψ ρ_tr k i)]
  exact memLp_finsetSum _ fun m _ ↦ memLp_finsetSum _ fun n _ ↦
    ((memLp_channelVec l m k n 4 (by simp)).star).fun_mul
      ((memLp_lmmseEstimate l ψ ρ_tr m i n 4 (by simp)).const_mul _)

/-! ### Stacked Linear Extraction Matrix and Block Covariance Identities -/

private def bfStackMat {M K τ_tr : ℕ} (N : ℕ) (l : Fin M → Fin K → ℝ)
    (ψ : Fin K → Fin τ_tr → ℂ) (ρ_tr : ℝ) (k i : Fin K) :
    Matrix ((Fin M × Fin N) ⊕ (Fin M × Fin N)) (ChannelIdx M K N τ_tr) ℂ :=
  Matrix.of (Sum.elim (channelProjMat N τ_tr l k) (precMat N l ψ ρ_tr i * estProjMat N l ψ ρ_tr i))

private lemma bfInner_eq_sum_bfStackMat {M K N τ_tr : ℕ} (l : Fin M → Fin K → ℝ)
    (ψ : Fin K → Fin τ_tr → ℂ) (ρ_tr : ℝ) (k i : Fin K) (ω : ChannelSampleSpace M K N τ_tr) :
    bfInner l ψ ρ_tr k i ω =
      ∑ p : Fin M × Fin N, (bfStackMat N l ψ ρ_tr k i *ᵥ ω) (.inr p) *
        star ((bfStackMat N l ψ ρ_tr k i *ᵥ ω) (.inl p)) := by
  rw [bfInner_def]; symm; rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  have hL : (bfStackMat N l ψ ρ_tr k i *ᵥ ω) (.inl (m, n)) = channelVec l m k n ω := by
    change (channelProjMat N τ_tr l k *ᵥ ω) (m, n) = _
    rw [channelProjMat_mulVec, aggChannelVec_apply]
  have hR : (bfStackMat N l ψ ρ_tr k i *ᵥ ω) (.inr (m, n)) =
      (precCoeff l ψ ρ_tr m i : ℂ) * lmmseEstimate l ψ ρ_tr m i n ω := by
    change ((precMat N l ψ ρ_tr i * estProjMat N l ψ ρ_tr i) *ᵥ ω) (m, n) = _
    rw [← Matrix.mulVec_mulVec, estProjMat_mulVec, precMat_def, Matrix.mulVec_diagonal,
      aggLmmseEstimate_apply]
  rw [hL, hR, mul_comm]

private lemma bfStackMat_mul_conjTranspose_inr_inr {M K τ_tr : ℕ} (N : ℕ)
    {l : Fin M → Fin K → ℝ} (ψ : Fin K → Fin τ_tr → ℂ) {ρ_tr : ℝ} (k i : Fin K)
    (hτ : 1 ≤ τ_tr) (hρ : 0 < ρ_tr) (hl : ∀ m j, 0 < l m j)
    (hψi : ∑ t : Fin τ_tr, ‖ψ i t‖ ^ 2 = 1) (p q : Fin M × Fin N) :
    (bfStackMat N l ψ ρ_tr k i * (bfStackMat N l ψ ρ_tr k i)ᴴ) (.inr p) (.inr q) =
      if p = q then (precCoeff l ψ ρ_tr p.1 i : ℂ) else 0 := by
  have hP_herm : (precMat N l ψ ρ_tr i)ᴴ = precMat N l ψ ρ_tr i := by
    ext a b; by_cases hab : a = b <;> simp [Matrix.conjTranspose_apply, precMat_apply, hab, eq_comm]
  have hBB : (precMat N l ψ ρ_tr i * estProjMat N l ψ ρ_tr i) *
      (precMat N l ψ ρ_tr i * estProjMat N l ψ ρ_tr i)ᴴ = precMat N l ψ ρ_tr i := by
    rw [Matrix.conjTranspose_mul, hP_herm, Matrix.mul_assoc,
      ← Matrix.mul_assoc (estProjMat N l ψ ρ_tr i),
      estProjMat_mul_conjTranspose N ψ hτ hρ (fun m j ↦ (hl m j).le) hψi,
      ← Matrix.mul_assoc, precMat_mul_covEstMat N ψ hτ hρ hl i, Matrix.one_mul]
  change ((precMat N l ψ ρ_tr i * estProjMat N l ψ ρ_tr i) *
    (precMat N l ψ ρ_tr i * estProjMat N l ψ ρ_tr i)ᴴ) p q = _
  rw [hBB, precMat_apply]

private lemma bfStackMat_mul_conjTranspose_inr_inl {M K τ_tr : ℕ} (N : ℕ)
    {l : Fin M → Fin K → ℝ} (ψ : Fin K → Fin τ_tr → ℂ) {ρ_tr : ℝ} (k i : Fin K)
    (hτ : 1 ≤ τ_tr) (hρ : 0 < ρ_tr) (hl : ∀ m j, 0 < l m j) (p q : Fin M × Fin N) :
    (bfStackMat N l ψ ρ_tr k i * (bfStackMat N l ψ ρ_tr k i)ᴴ) (.inr p) (.inl q) =
      if p = q then ((l p.1 k / l p.1 i : ℝ) : ℂ) * pilotInner ψ k i else 0 := by
  change ((precMat N l ψ ρ_tr i * estProjMat N l ψ ρ_tr i) * (channelProjMat N τ_tr l k)ᴴ) p q = _
  rw [Matrix.mul_assoc, precMat_def, Matrix.diagonal_mul, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, channelProjMat_apply, apply_ite star, star_zero,
    Complex.star_def, Complex.conj_ofReal, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, estProjMat_apply, processedProjMat_apply_inl]
  by_cases hpq : p = q
  · subst hpq; simp only [and_self, ↓reduceIte]
    have hsq : (Real.sqrt (l p.1 k) : ℂ) * (Real.sqrt (l p.1 k) : ℂ) = (l p.1 k : ℂ) := by
      norm_cast; exact Real.mul_self_sqrt (hl p.1 k).le
    have hreal : precCoeff l ψ ρ_tr p.1 i * (lmmseScale l ψ ρ_tr p.1 i * l p.1 k) =
        l p.1 k / l p.1 i := by
      rw [precCoeff_eq_div, lmmseScale_def]
      field_simp [(lmmseDenom_pos ψ p.1 hτ hρ (fun j ↦ (hl p.1 j).le) i).ne', (hl p.1 i).ne']
    rw [← hreal]; push_cast; rw [← hsq]; ring
  · simp [hpq, show ¬(q.1 = p.1 ∧ q.2 = p.2) from fun h ↦ hpq (Prod.ext h.1.symm h.2.symm)]

private lemma bfStackMat_mul_conjTranspose_inl_inr {M K τ_tr : ℕ} (N : ℕ)
    {l : Fin M → Fin K → ℝ} (ψ : Fin K → Fin τ_tr → ℂ) {ρ_tr : ℝ} (k i : Fin K)
    (hτ : 1 ≤ τ_tr) (hρ : 0 < ρ_tr) (hl : ∀ m j, 0 < l m j) (p q : Fin M × Fin N) :
    (bfStackMat N l ψ ρ_tr k i * (bfStackMat N l ψ ρ_tr k i)ᴴ) (.inl p) (.inr q) =
      if p = q then ((l p.1 k / l p.1 i : ℝ) : ℂ) * star (pilotInner ψ k i) else 0 := by
  rw [show bfStackMat N l ψ ρ_tr k i * (bfStackMat N l ψ ρ_tr k i)ᴴ =
      (bfStackMat N l ψ ρ_tr k i * (bfStackMat N l ψ ρ_tr k i)ᴴ)ᴴ from by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose],
    Matrix.conjTranspose_apply, bfStackMat_mul_conjTranspose_inr_inl N ψ k i hτ hρ hl q p]
  by_cases hpq : p = q
  · subst hpq; simp [star_mul']
  · simp [hpq, Ne.symm hpq]

private lemma sum_prod_fst_real {M N : ℕ} (f : Fin M → ℝ) :
    (∑ p : Fin M × Fin N, (f p.1 : ℂ)) = (((N : ℝ) * ∑ m : Fin M, f m : ℝ) : ℂ) := by
  rw [Fintype.sum_prod_type]; simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]

/-! ### Exact Moments of `bfInner` via `ProperComplex.MixedMoments` -/

/-- Exact expectation `E[Z_{k,i}] = N (∑_m l_{mk} / l_{mi}) * (ψ_k^H ψ_i)` for any user pair
`(k, i)`. -/
theorem integral_bfInner_eq {M K N τ_tr : ℕ} {l : Fin M → Fin K → ℝ}
    {ψ : Fin K → Fin τ_tr → ℂ} {ρ_tr : ℝ} (k i : Fin K) (hτ : 1 ≤ τ_tr) (hρ : 0 < ρ_tr)
    (hl : ∀ m j, 0 < l m j) :
    ∫ ω, bfInner l ψ ρ_tr k i ω ∂channelMeasure M K N τ_tr =
      ((N : ℝ) * ∑ m : Fin M, l m k / l m i : ℝ) * pilotInner ψ k i := by
  let L := bfStackMat N l ψ ρ_tr k i
  have hC : (L * Lᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose L
  let g : ((Fin M × Fin N) ⊕ (Fin M × Fin N) → ℂ) → ℂ :=
    fun z ↦ ∑ p : Fin M × Fin N, z (.inr p) * star (z (.inl p))
  have hp_int (p : Fin M × Fin N) := by
    simpa only [Pi.zero_apply, sub_zero] using
      integrable_mul_conj_sub_properComplexGaussianMeasure 0 (L * Lᴴ) (.inr p) (.inl p)
  rw [show bfInner l ψ ρ_tr k i = g ∘ (fun ω ↦ L *ᵥ ω) from
      funext (bfInner_eq_sum_bfStackMat l ψ ρ_tr k i),
    (hasLaw_mulVec_channelMeasure L).integral_comp
      (integrable_finsetSum _ fun p _ ↦ hp_int p).aestronglyMeasurable,
    integral_finsetSum _ fun p _ ↦ hp_int p]
  have hterm (p : Fin M × Fin N) :
      ∫ z, z (.inr p) * star (z (.inl p)) ∂properComplexGaussianMeasure 0 (L * Lᴴ) =
        ((l p.1 k / l p.1 i : ℝ) : ℂ) * pilotInner ψ k i := by
    rw [show ∫ z, z (.inr p) * star (z (.inl p)) ∂properComplexGaussianMeasure 0 (L * Lᴴ) =
        (bfStackMat N l ψ ρ_tr k i * (bfStackMat N l ψ ρ_tr k i)ᴴ) (.inr p) (.inl p) from by
      simpa only [Pi.zero_apply, sub_zero] using
        integral_mul_conj_sub_properComplexGaussianMeasure 0 hC (.inr p) (.inl p)]
    simp [bfStackMat_mul_conjTranspose_inr_inl N ψ k i hτ hρ hl p p]
  simp_rw [hterm]
  rw [← Finset.sum_mul, sum_prod_fst_real fun m ↦ l m k / l m i]

/-- Expected desired-signal inner product `E[Z_{k,k}] = M * N`. -/
theorem integral_bfInner_self {M K N τ_tr : ℕ} {l : Fin M → Fin K → ℝ}
    {ψ : Fin K → Fin τ_tr → ℂ} {ρ_tr : ℝ} (k : Fin K) (hτ : 1 ≤ τ_tr) (hρ : 0 < ρ_tr)
    (hl : ∀ m j, 0 < l m j) (hψk : ∑ t : Fin τ_tr, ‖ψ k t‖ ^ 2 = 1) :
    ∫ ω, bfInner l ψ ρ_tr k k ω ∂channelMeasure M K N τ_tr = ((M * N : ℕ) : ℂ) := by
  rw [integral_bfInner_eq k k hτ hρ hl, pilotInner_self hψk, mul_one]
  simp_rw [fun m : Fin M ↦ div_self (hl m k).ne']; simp [mul_comm]

/-- Exact second moment of the beamforming inner product `E[‖Z_{k,i}‖^2]` for any `k, i : Fin K`,
explicitly preserving the `O(N^2)` pilot-contamination cross-term and `O(N)` variance term. -/
theorem integral_normSq_bfInner_ne {M K N τ_tr : ℕ} {l : Fin M → Fin K → ℝ}
    {ψ : Fin K → Fin τ_tr → ℂ} {ρ_tr : ℝ} (k i : Fin K) (hτ : 1 ≤ τ_tr) (hρ : 0 < ρ_tr)
    (hl : ∀ m j, 0 < l m j) (hψi : ∑ t : Fin τ_tr, ‖ψ i t‖ ^ 2 = 1) :
    ∫ ω, ‖bfInner l ψ ρ_tr k i ω‖ ^ 2 ∂channelMeasure M K N τ_tr =
      ‖pilotInner ψ k i‖ ^ 2 * (N : ℝ) ^ 2 * (∑ m : Fin M, l m k / l m i) ^ 2 +
        (N : ℝ) * ∑ m : Fin M, lmmseDenom l ψ ρ_tr m i * l m k / (l m i) ^ 2 := by
  let L := bfStackMat N l ψ ρ_tr k i
  have hC : (L * Lᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose L
  let g : ((Fin M × Fin N) ⊕ (Fin M × Fin N) → ℂ) → ℂ :=
    fun z ↦ ∑ p : Fin M × Fin N, z (.inr p) * star (z (.inl p))
  have h4_int (p q : Fin M × Fin N) :
      Integrable (fun z ↦ z (.inr p) * star (z (.inl p)) * z (.inl q) * star (z (.inr q)))
        (properComplexGaussianMeasure 0 (L * Lᴴ)) := by
    have h := integrable_prod_mul_prod_conj_sub_properComplexGaussianMeasure
      0 (L * Lᴴ) (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 2))
      ![.inr p, .inl q] ![.inl p, .inr q] 0 0
    refine h.congr (ae_of_all _ fun z ↦ ?_)
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply,
      sub_zero]
    ring
  have hnorm_eq (z : (Fin M × Fin N) ⊕ (Fin M × Fin N) → ℂ) : ((‖g z‖ ^ 2 : ℝ) : ℂ) =
      ∑ p : Fin M × Fin N, ∑ q : Fin M × Fin N,
        z (.inr p) * star (z (.inl p)) * z (.inl q) * star (z (.inr q)) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj (g z),
      show (starRingEnd ℂ) (g z) = ∑ q : Fin M × Fin N, z (.inl q) * star (z (.inr q)) from by
        simp [g, mul_comm],
      show g z = ∑ p : Fin M × Fin N, z (.inr p) * star (z (.inl p)) from rfl, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  have hsqC_int : Integrable (fun z ↦ ((‖g z‖ ^ 2 : ℝ) : ℂ))
      (properComplexGaussianMeasure 0 (L * Lᴴ)) := by
    simp_rw [hnorm_eq]
    exact integrable_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ h4_int p q
  have hsq_ae : AEStronglyMeasurable (fun z ↦ ‖g z‖ ^ 2)
      (properComplexGaussianMeasure 0 (L * Lᴴ)) := by
    simpa only [RCLike.re_to_complex, Complex.ofReal_re] using hsqC_int.re.aestronglyMeasurable
  rw [show (fun ω ↦ ‖bfInner l ψ ρ_tr k i ω‖ ^ 2) = (fun z ↦ ‖g z‖ ^ 2) ∘ (fun ω ↦ L *ᵥ ω) from
      funext fun ω ↦ by rw [Function.comp_apply, bfInner_eq_sum_bfStackMat],
    (hasLaw_mulVec_channelMeasure L).integral_comp hsq_ae]
  apply Complex.ofReal_injective
  have hsum1 : (∑ p : Fin M × Fin N, ∑ q : Fin M × Fin N,
        (L * Lᴴ) (.inr p) (.inl p) * (L * Lᴴ) (.inl q) (.inr q)) =
      ((‖pilotInner ψ k i‖ ^ 2 * (N : ℝ) ^ 2 * (∑ m : Fin M, l m k / l m i) ^ 2 : ℝ) : ℂ) := by
    have hp : pilotInner ψ k i * star (pilotInner ψ k i) = ((‖pilotInner ψ k i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hfactor (p q : Fin M × Fin N) :
        (L * Lᴴ) (.inr p) (.inl p) * (L * Lᴴ) (.inl q) (.inr q) =
          ((‖pilotInner ψ k i‖ ^ 2 : ℝ) : ℂ) *
            (((l p.1 k / l p.1 i : ℝ) : ℂ) * ((l q.1 k / l q.1 i : ℝ) : ℂ)) := by
      change (bfStackMat N l ψ ρ_tr k i * (bfStackMat N l ψ ρ_tr k i)ᴴ) (.inr p) (.inl p) *
        (bfStackMat N l ψ ρ_tr k i * (bfStackMat N l ψ ρ_tr k i)ᴴ) (.inl q) (.inr q) = _
      simp only [bfStackMat_mul_conjTranspose_inr_inl N ψ k i hτ hρ hl p p,
        bfStackMat_mul_conjTranspose_inl_inr N ψ k i hτ hρ hl q q, ↓reduceIte]
      rw [← hp]; ring
    simp_rw [hfactor, ← Finset.mul_sum, ← Finset.sum_mul, sum_prod_fst_real fun m ↦ l m k / l m i]
    push_cast; ring
  have hsum2 : (∑ p : Fin M × Fin N, ∑ q : Fin M × Fin N,
        (L * Lᴴ) (.inr p) (.inr q) * (L * Lᴴ) (.inl q) (.inl p)) =
      (((N : ℝ) * ∑ m : Fin M, lmmseDenom l ψ ρ_tr m i * l m k / (l m i) ^ 2 : ℝ) : ℂ) := by
    have hdiag (p : Fin M × Fin N) :
        (∑ q : Fin M × Fin N, (L * Lᴴ) (.inr p) (.inr q) * (L * Lᴴ) (.inl q) (.inl p)) =
          ((lmmseDenom l ψ ρ_tr p.1 i * l p.1 k / (l p.1 i) ^ 2 : ℝ) : ℂ) := by
      have hterm (q : Fin M × Fin N) : (L * Lᴴ) (.inr p) (.inr q) * (L * Lᴴ) (.inl q) (.inl p) =
          if p = q then (precCoeff l ψ ρ_tr p.1 i : ℂ) * (l q.1 k : ℂ) else 0 := by
        change (bfStackMat N l ψ ρ_tr k i * (bfStackMat N l ψ ρ_tr k i)ᴴ) (.inr p) (.inr q) *
          (channelProjMat N τ_tr l k * (channelProjMat N τ_tr l k)ᴴ) q p = _
        rw [bfStackMat_mul_conjTranspose_inr_inr N ψ k i hτ hρ hl hψi p q,
          channelProjMat_mul_conjTranspose N τ_tr k (fun m ↦ (hl m k).le), covChannelMat_apply]
        by_cases hpq : p = q <;> simp [hpq, eq_comm]
      simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, precCoeff_eq_div]
      push_cast; ring
    simp_rw [hdiag, sum_prod_fst_real fun m ↦ lmmseDenom l ψ ρ_tr m i * l m k / (l m i) ^ 2]
  rw [show ((∫ z, ‖g z‖ ^ 2 ∂properComplexGaussianMeasure 0 (L * Lᴴ) : ℝ) : ℂ) =
      ∫ z, ((‖g z‖ ^ 2 : ℝ) : ℂ) ∂properComplexGaussianMeasure 0 (L * Lᴴ) from
      (_root_.integral_ofReal).symm]
  simp_rw [hnorm_eq]
  rw [integral_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ h4_int p q]
  simp_rw [integral_finsetSum _ fun q _ ↦ h4_int _ q]
  have hwick (p q : Fin M × Fin N) :
      ∫ z, z (.inr p) * star (z (.inl p)) * z (.inl q) * star (z (.inr q))
          ∂properComplexGaussianMeasure 0 (L * Lᴴ) =
        (L * Lᴴ) (.inr p) (.inl p) * (L * Lᴴ) (.inl q) (.inr q) +
          (L * Lᴴ) (.inr p) (.inr q) * (L * Lᴴ) (.inl q) (.inl p) := by
    let idx₁ : Fin 2 → (Fin M × Fin N) ⊕ (Fin M × Fin N) := ![.inr p, .inl q]
    let idx₂ : Fin 2 → (Fin M × Fin N) ⊕ (Fin M × Fin N) := ![.inl p, .inr q]
    let m₀ : (Fin M × Fin N) ⊕ (Fin M × Fin N) → ℂ := 0
    have heq : (fun z : (Fin M × Fin N) ⊕ (Fin M × Fin N) → ℂ ↦
        z (.inr p) * star (z (.inl p)) * z (.inl q) * star (z (.inr q))) =
        fun z ↦ (∏ i : Fin 2, (z (idx₁ i) - m₀ (idx₁ i))) *
          ∏ j : Fin 2, star (z (idx₂ j) - m₀ (idx₂ j)) := by
      ext z
      simp only [idx₁, idx₂, m₀, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.zero_apply, sub_zero]
      ring
    rw [heq, integral_prod_mul_prod_conj_sub_properComplexGaussianMeasure_eq_permanent m₀ hC,
      Matrix.permanent_succ_column _ 0, Fin.sum_univ_two, Matrix.permanent_unique,
      Matrix.permanent_unique]
    simp only [idx₁, idx₂, Matrix.submatrix_apply,
      show (0 : Fin 2).succAbove (0 : Fin 1) = 1 from rfl,
      show (1 : Fin 2).succAbove (0 : Fin 1) = 0 from rfl,
      show (default : Fin 1) = 0 from rfl, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  simp_rw [hwick, Finset.sum_add_distrib, hsum1, hsum2, Complex.ofReal_add]

private lemma integral_normSq_sub_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℂ} (hZ_mem : MemLp Z 2 μ) (c : ℂ)
    (hc : ∫ ω, Z ω ∂μ = c) :
    ∫ ω, ‖Z ω - c‖ ^ 2 ∂μ = (∫ ω, ‖Z ω‖ ^ 2 ∂μ) - ‖c‖ ^ 2 := by
  have hZ_int : Integrable Z μ := hZ_mem.integrable one_le_two
  have hZ_sq : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) μ := hZ_mem.norm.integrable_sq
  have hcross_int : Integrable (fun ω ↦ 2 * (Z ω * star c).re) μ :=
    ((hZ_int.mul_const (star c)).re).const_mul 2
  have hexpand (ω : Ω) : ‖Z ω - c‖ ^ 2 = ‖Z ω‖ ^ 2 - 2 * (Z ω * star c).re + ‖c‖ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  have hcc : (c * star c).re = ‖c‖ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im]; ring
  simp_rw [hexpand]
  rw [integral_add (f := fun ω ↦ ‖Z ω‖ ^ 2 - 2 * (Z ω * star c).re) (g := fun _ ↦ ‖c‖ ^ 2)
      (hZ_sq.sub hcross_int) (integrable_const _),
    integral_sub (f := fun ω ↦ ‖Z ω‖ ^ 2) (g := fun ω ↦ 2 * (Z ω * star c).re) hZ_sq hcross_int,
    integral_const_mul,
    show (fun a ↦ (Z a * star c).re) = fun a ↦ Complex.reCLM (Z a * star c) from rfl,
    Complex.reCLM.integral_comp_comm (hZ_int.mul_const (star c)), integral_mul_const, hc]
  simp only [Complex.reCLM_apply, hcc, integral_const, probReal_univ, smul_eq_mul, one_mul]; ring

/-- Exact beamforming uncertainty variance `Var(Z_{k,k}) = N ∑_m d_{mk} / l_{mk}`. -/
theorem variance_bfInner_self {M K N τ_tr : ℕ} {l : Fin M → Fin K → ℝ}
    {ψ : Fin K → Fin τ_tr → ℂ} {ρ_tr : ℝ} (k : Fin K) (hτ : 1 ≤ τ_tr) (hρ : 0 < ρ_tr)
    (hl : ∀ m j, 0 < l m j) (hψk : ∑ t : Fin τ_tr, ‖ψ k t‖ ^ 2 = 1) :
    ∫ ω, ‖bfInner l ψ ρ_tr k k ω - ((M * N : ℕ) : ℂ)‖ ^ 2 ∂channelMeasure M K N τ_tr =
      (N : ℝ) * ∑ m : Fin M, lmmseDenom l ψ ρ_tr m k / l m k := by
  rw [integral_normSq_sub_const (memLp_bfInner l ψ ρ_tr k k) ((M * N : ℕ) : ℂ)
      (integral_bfInner_self k hτ hρ hl hψk),
    integral_normSq_bfInner_ne k k hτ hρ hl hψk, pilotInner_self hψk, norm_one, one_pow, one_mul]
  simp_rw [fun m : Fin M ↦ div_self (hl m k).ne']
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [Complex.norm_natCast, Nat.cast_mul,
    show ∑ m : Fin M, lmmseDenom l ψ ρ_tr m k * l m k / (l m k) ^ 2 =
        ∑ m : Fin M, lmmseDenom l ψ ρ_tr m k / l m k from
      Finset.sum_congr rfl fun m _ ↦ by field_simp [(hl m k).ne']]
  ring

/-- Exact closed-form evaluation of the UatF SINR `γ_k` for any system dimensions `(M, K, N, τ_tr)`
and pilot matrix `ψ`, explicitly preserving the `O(N^2)` pilot-contamination cross-term and the
`(μ * P)⁻¹` noise term. -/
theorem uatfSinr_eq_closedForm {M K N τ_tr : ℕ} {l : Fin M → Fin K → ℝ}
    {ψ : Fin K → Fin τ_tr → ℂ} {ρ_tr P : ℝ} (k : Fin K)
    (hN : 1 ≤ N) (hτ : 1 ≤ τ_tr) (hρ : 0 < ρ_tr) (hl : ∀ m j, 0 < l m j)
    (hψ : ∀ j, ∑ t : Fin τ_tr, ‖ψ j t‖ ^ 2 = 1) :
    uatfSinr M K N τ_tr l ψ ρ_tr P k =
      ((M : ℝ) * (N : ℝ)) ^ 2 /
        ((N : ℝ) * ∑ m : Fin M, lmmseDenom l ψ ρ_tr m k / l m k +
          ∑ i ∈ Finset.univ.erase k,
            (‖pilotInner ψ k i‖ ^ 2 * (N : ℝ) ^ 2 * (∑ m : Fin M, l m k / l m i) ^ 2 +
              (N : ℝ) * ∑ m : Fin M, lmmseDenom l ψ ρ_tr m i * l m k / (l m i) ^ 2) +
          ((1 / (M : ℝ)) *
            ∑ i : Fin K, ∑ m : Fin M, lmmseDenom l ψ ρ_tr m i / (l m i) ^ 2) / P) := by
  rw [uatfSinr_def, complexVar_def, integral_bfInner_self k hτ hρ hl (hψ k),
    variance_bfInner_self k hτ hρ hl (hψ k), powerNorm_eq_closedForm hN hτ hρ hl hψ,
    Finset.sum_congr rfl fun i _ ↦ integral_normSq_bfInner_ne k i hτ hρ hl (hψ i),
    ← Nat.cast_mul, Complex.norm_natCast, Nat.cast_mul, mul_inv_rev, inv_inv, mul_comm P⁻¹,
    ← div_eq_mul_inv]

/-! ### Communication Coverage Probability -/

/-- Communication coverage probability `P_cv^c(γ_th) = P[γ_k > γ_th]`. -/
def commCoverageProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (γ_k : Ω → ℝ) (γ_th : ℝ) : ℝ := P.real {ω | γ_th < γ_k ω}

/-- Defining equation for `commCoverageProb`. -/
theorem commCoverageProb_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (γ_k : Ω → ℝ) (γ_th : ℝ) : commCoverageProb P γ_k γ_th = P.real {ω | γ_th < γ_k ω} := (rfl)

/-- Communication coverage probability is always nonnegative. -/
theorem commCoverageProb_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (γ_k : Ω → ℝ) (γ_th : ℝ) : 0 ≤ commCoverageProb P γ_k γ_th := by
  rw [commCoverageProb_def]; exact measureReal_nonneg

/-- Communication coverage probability never exceeds `1` on a probability space. -/
theorem commCoverageProb_le_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (γ_k : Ω → ℝ) (γ_th : ℝ) : commCoverageProb P γ_k γ_th ≤ 1 := by
  rw [commCoverageProb_def]; exact measureReal_le_one

/-- Communication coverage probability is antitone in the SINR threshold `γ_th`. -/
theorem commCoverageProb_antitone {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (γ_k : Ω → ℝ) {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂) :
    commCoverageProb P γ_k γ₂ ≤ commCoverageProb P γ_k γ₁ := by
  rw [commCoverageProb_def, commCoverageProb_def]
  exact measureReal_mono fun _ h ↦ lt_of_le_of_lt hγ h

end

end

end Papers.arxiv_2604_06657
