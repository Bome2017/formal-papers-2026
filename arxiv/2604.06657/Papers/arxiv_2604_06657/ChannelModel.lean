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

public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Communication Channel Model, Proper Complex Gaussian Sample Space, and LMMSE Matrices

This module formalizes the communication physical-layer channel model (Section II-B) and uplink
pilot training, LMMSE estimation definitions, aggregate projection matrices, and block-diagonal
covariance identities (Section V, `bare_jrnl.tex:893–925`) from `arXiv:2604.06657v1` on the
canonical `TauCeti.Probability.properComplexGaussianMeasure` carrier, using standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2604_06657

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability

open scoped ComplexOrder Matrix

/-! ### Bounded Path-Loss Model (Section II-B) -/

/-- Bounded path-loss model `l(r) = min 1 (r ^ (-α))`. -/
noncomputable def commPathLoss (α r : ℝ) : ℝ := min 1 (r ^ (-α))

theorem commPathLoss_def (α r : ℝ) : commPathLoss α r = min 1 (r ^ (-α)) := (rfl)

/-- Bounded path loss is strictly positive for positive distances. -/
theorem commPathLoss_pos {α r : ℝ} (hr : 0 < r) : 0 < commPathLoss α r := by
  rw [commPathLoss_def]; exact lt_min zero_lt_one (Real.rpow_pos_of_pos hr (-α))

/-- Bounded path loss never exceeds `1`. -/
theorem commPathLoss_le_one (α r : ℝ) : commPathLoss α r ≤ 1 := by
  rw [commPathLoss_def]; exact min_le_left 1 _

/-- Bounded path loss satisfies `0 < commPathLoss α r ≤ 1` for `0 < r`. -/
theorem commPathLoss_pos_and_le_one {α r : ℝ} (hr : 0 < r) :
    0 < commPathLoss α r ∧ commPathLoss α r ≤ 1 := ⟨commPathLoss_pos hr, commPathLoss_le_one α r⟩

/-! ### Proper Complex Gaussian Sample Space -/

/-- Index type for independent standard complex Gaussian channel entries `g_{mk,n}` and uplink
pilot AWGN entries `n_{tr,m,n,t}`. -/
abbrev ChannelIdx (M K N τ_tr : ℕ) : Type :=
  (Fin M × Fin K × Fin N) ⊕ (Fin M × Fin N × Fin τ_tr)

/-- Sample space of independent standard complex Gaussian entries on `ChannelIdx M K N τ_tr`. -/
abbrev ChannelSampleSpace (M K N τ_tr : ℕ) : Type := ChannelIdx M K N τ_tr → ℂ

/-- Proper complex Gaussian probability law `CN(0, I)` on `ChannelSampleSpace M K N τ_tr`. -/
noncomputable def channelMeasure (M K N τ_tr : ℕ) : Measure (ChannelSampleSpace M K N τ_tr) :=
  properComplexGaussianMeasure (0 : ChannelIdx M K N τ_tr → ℂ) 1

theorem channelMeasure_def (M K N τ_tr : ℕ) :
    channelMeasure M K N τ_tr = properComplexGaussianMeasure (0 : ChannelIdx M K N τ_tr → ℂ) 1 :=
  (rfl)

/-- Probability measure instance for `channelMeasure`. -/
instance instIsProbabilityMeasureChannelMeasure (M K N τ_tr : ℕ) :
    IsProbabilityMeasure (channelMeasure M K N τ_tr) := by
  rw [channelMeasure_def]; infer_instance

/-- Small-scale Rayleigh fading entry `g_{mk,n}(ω) ~ CN(0, 1)`. -/
def smallScaleFading {M K N τ_tr : ℕ} (ω : ChannelSampleSpace M K N τ_tr)
    (m : Fin M) (k : Fin K) (n : Fin N) : ℂ := ω (.inl (m, k, n))

theorem smallScaleFading_def {M K N τ_tr : ℕ} :
    (smallScaleFading : ChannelSampleSpace M K N τ_tr → Fin M → Fin K → Fin N → ℂ) =
      fun ω m k n ↦ ω (.inl (m, k, n)) := (rfl)

@[simp]
theorem smallScaleFading_apply {M K N τ_tr : ℕ} (ω : ChannelSampleSpace M K N τ_tr)
    (m : Fin M) (k : Fin K) (n : Fin N) : smallScaleFading ω m k n = ω (.inl (m, k, n)) := (rfl)

/-- Uplink pilot AWGN entry `n_{tr,m,n,t}(ω) ~ CN(0, 1)`. -/
def pilotNoise {M K N τ_tr : ℕ} (ω : ChannelSampleSpace M K N τ_tr)
    (m : Fin M) (n : Fin N) (t : Fin τ_tr) : ℂ := ω (.inr (m, n, t))

theorem pilotNoise_def {M K N τ_tr : ℕ} :
    (pilotNoise : ChannelSampleSpace M K N τ_tr → Fin M → Fin N → Fin τ_tr → ℂ) =
      fun ω m n t ↦ ω (.inr (m, n, t)) := (rfl)

@[simp]
theorem pilotNoise_apply {M K N τ_tr : ℕ} (ω : ChannelSampleSpace M K N τ_tr)
    (m : Fin M) (n : Fin N) (t : Fin τ_tr) : pilotNoise ω m n t = ω (.inr (m, n, t)) := (rfl)

private lemma star_mul_self (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  simpa [Complex.star_def] using Complex.conj_mul' z

/-! ### Section V: Uplink Training and LMMSE Channel Estimation Definitions -/

/-- Pilot inner product `ψ_i^H ψ_k = ∑ t, star (ψ i t) * ψ k t`. -/
def pilotInner {K τ_tr : ℕ} (ψ : Fin K → Fin τ_tr → ℂ) (i k : Fin K) : ℂ :=
  ∑ t : Fin τ_tr, star (ψ i t) * ψ k t

theorem pilotInner_def {K τ_tr : ℕ} (ψ : Fin K → Fin τ_tr → ℂ) (i k : Fin K) :
    pilotInner ψ i k = ∑ t : Fin τ_tr, star (ψ i t) * ψ k t := (rfl)

/-- For a unit-norm pilot sequence, `ψ_k^H ψ_k = 1`. -/
@[simp]
theorem pilotInner_self {K τ_tr : ℕ} {ψ : Fin K → Fin τ_tr → ℂ} {k : Fin K}
    (hk : ∑ t : Fin τ_tr, ‖ψ k t‖ ^ 2 = 1) : pilotInner ψ k k = 1 := by
  rw [pilotInner_def]; simp_rw [star_mul_self]; norm_cast

/-- Conjugate symmetry of `pilotInner`: `star (ψ_i^H ψ_k) = ψ_k^H ψ_i`. -/
theorem star_pilotInner {K τ_tr : ℕ} (ψ : Fin K → Fin τ_tr → ℂ) (i k : Fin K) :
    star (pilotInner ψ i k) = pilotInner ψ k i := by
  simp only [pilotInner_def, star_sum]; exact Finset.sum_congr rfl fun t _ ↦ by simp [mul_comm]

/-- Channel coefficient `h_{mk,n} = √(l_{mk}) g_{mk,n}`. -/
noncomputable def channelVec {M K N τ_tr : ℕ} (l : Fin M → Fin K → ℝ) (m : Fin M) (k : Fin K)
    (n : Fin N) (ω : ChannelSampleSpace M K N τ_tr) : ℂ :=
  (Real.sqrt (l m k) : ℂ) * smallScaleFading ω m k n

theorem channelVec_def {M K N τ_tr : ℕ} (l : Fin M → Fin K → ℝ) (m : Fin M) (k : Fin K)
    (n : Fin N) (ω : ChannelSampleSpace M K N τ_tr) :
    channelVec l m k n ω = (Real.sqrt (l m k) : ℂ) * smallScaleFading ω m k n := (rfl)

/-- Projected uplink training observation `y_tilde_{mk,n}`. -/
noncomputable def processedSignal {M K N τ_tr : ℕ} (l : Fin M → Fin K → ℝ)
    (ψ : Fin K → Fin τ_tr → ℂ) (ρ_tr : ℝ) (m : Fin M) (k : Fin K) (n : Fin N)
    (ω : ChannelSampleSpace M K N τ_tr) : ℂ :=
  (∑ i : Fin K, channelVec l m i n ω * pilotInner ψ i k) +
    ((((τ_tr : ℝ) * ρ_tr) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      ∑ t : Fin τ_tr, pilotNoise ω m n t * ψ k t

theorem processedSignal_def {M K N τ_tr : ℕ} (l : Fin M → Fin K → ℝ)
    (ψ : Fin K → Fin τ_tr → ℂ) (ρ_tr : ℝ) (m : Fin M) (k : Fin K) (n : Fin N)
    (ω : ChannelSampleSpace M K N τ_tr) :
    processedSignal l ψ ρ_tr m k n ω =
      (∑ i : Fin K, channelVec l m i n ω * pilotInner ψ i k) +
        ((((τ_tr : ℝ) * ρ_tr) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ∑ t : Fin τ_tr, pilotNoise ω m n t * ψ k t := (rfl)

/-- LMMSE denominator `d_{mk} = ∑ i, l_{mi} ‖ψ_i^H ψ_k‖^2 + (τ_tr ρ_tr)⁻¹`. -/
noncomputable def lmmseDenom {M K τ_tr : ℕ} (l : Fin M → Fin K → ℝ)
    (ψ : Fin K → Fin τ_tr → ℂ) (ρ_tr : ℝ) (m : Fin M) (k : Fin K) : ℝ :=
  (∑ i : Fin K, l m i * ‖pilotInner ψ i k‖ ^ 2) + ((τ_tr : ℝ) * ρ_tr)⁻¹

theorem lmmseDenom_def {M K τ_tr : ℕ} (l : Fin M → Fin K → ℝ) (ψ : Fin K → Fin τ_tr → ℂ)
    (ρ_tr : ℝ) (m : Fin M) (k : Fin K) :
    lmmseDenom l ψ ρ_tr m k =
      (∑ i : Fin K, l m i * ‖pilotInner ψ i k‖ ^ 2) + ((τ_tr : ℝ) * ρ_tr)⁻¹ := (rfl)

/-- Positivity of `lmmseDenom` under `1 ≤ τ_tr`, `0 < ρ_tr`, and `0 ≤ l m i`. -/
theorem lmmseDenom_pos {M K τ_tr : ℕ} {l : Fin M → Fin K → ℝ}
    (ψ : Fin K → Fin τ_tr → ℂ) {ρ_tr : ℝ} (m : Fin M) (hτ : 1 ≤ τ_tr) (hρ : 0 < ρ_tr)
    (hl : ∀ i, 0 ≤ l m i) (k : Fin K) : 0 < lmmseDenom l ψ ρ_tr m k := by
  rw [lmmseDenom_def]
  exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hl i) (sq_nonneg _))
    (inv_pos.mpr (mul_pos (Nat.cast_pos.mpr hτ) hρ))

/-- LMMSE scaling coefficient `κ_{mk} = l_{mk} / d_{mk}` (Section V, `bare_jrnl.tex:907–909`). -/
noncomputable def lmmseScale {M K τ_tr : ℕ} (l : Fin M → Fin K → ℝ)
    (ψ : Fin K → Fin τ_tr → ℂ) (ρ_tr : ℝ) (m : Fin M) (k : Fin K) : ℝ :=
  l m k / lmmseDenom l ψ ρ_tr m k

theorem lmmseScale_def {M K τ_tr : ℕ} (l : Fin M → Fin K → ℝ) (ψ : Fin K → Fin τ_tr → ℂ)
    (ρ_tr : ℝ) (m : Fin M) (k : Fin K) :
    lmmseScale l ψ ρ_tr m k = l m k / lmmseDenom l ψ ρ_tr m k := (rfl)

/-- LMMSE channel estimate `h_hat_{mk,n} = κ_{mk} y_tilde_{mk,n}` (Section V,
`bare_jrnl.tex:907`). -/
noncomputable def lmmseEstimate {M K N τ_tr : ℕ} (l : Fin M → Fin K → ℝ)
    (ψ : Fin K → Fin τ_tr → ℂ) (ρ_tr : ℝ) (m : Fin M) (k : Fin K) (n : Fin N)
    (ω : ChannelSampleSpace M K N τ_tr) : ℂ :=
  (lmmseScale l ψ ρ_tr m k : ℂ) * processedSignal l ψ ρ_tr m k n ω

theorem lmmseEstimate_def {M K N τ_tr : ℕ} (l : Fin M → Fin K → ℝ) (ψ : Fin K → Fin τ_tr → ℂ)
    (ρ_tr : ℝ) (m : Fin M) (k : Fin K) (n : Fin N) (ω : ChannelSampleSpace M K N τ_tr) :
    lmmseEstimate l ψ ρ_tr m k n ω =
      (lmmseScale l ψ ρ_tr m k : ℂ) * processedSignal l ψ ρ_tr m k n ω := (rfl)

/-- LMMSE estimation error `e_tilde_{mk,n} = h_{mk,n} - h_hat_{mk,n}`. -/
noncomputable def estError {M K N τ_tr : ℕ} (l : Fin M → Fin K → ℝ)
    (ψ : Fin K → Fin τ_tr → ℂ) (ρ_tr : ℝ) (m : Fin M) (k : Fin K) (n : Fin N)
    (ω : ChannelSampleSpace M K N τ_tr) : ℂ :=
  channelVec l m k n ω - lmmseEstimate l ψ ρ_tr m k n ω

theorem estError_def {M K N τ_tr : ℕ} (l : Fin M → Fin K → ℝ) (ψ : Fin K → Fin τ_tr → ℂ)
    (ρ_tr : ℝ) (m : Fin M) (k : Fin K) (n : Fin N) (ω : ChannelSampleSpace M K N τ_tr) :
    estError l ψ ρ_tr m k n ω = channelVec l m k n ω - lmmseEstimate l ψ ρ_tr m k n ω := (rfl)

/-- Channel estimate variance `σ_{mk}^2 = l_{mk}^2 / d_{mk}` (Section V, `bare_jrnl.tex:913`). -/
noncomputable def estVar {M K τ_tr : ℕ} (l : Fin M → Fin K → ℝ)
    (ψ : Fin K → Fin τ_tr → ℂ) (ρ_tr : ℝ) (m : Fin M) (k : Fin K) : ℝ :=
  (l m k) ^ 2 / lmmseDenom l ψ ρ_tr m k

theorem estVar_def {M K τ_tr : ℕ} (l : Fin M → Fin K → ℝ) (ψ : Fin K → Fin τ_tr → ℂ)
    (ρ_tr : ℝ) (m : Fin M) (k : Fin K) :
    estVar l ψ ρ_tr m k = (l m k) ^ 2 / lmmseDenom l ψ ρ_tr m k := (rfl)

/-- Nonnegativity of `estVar` when `0 ≤ l m i`, `1 ≤ τ_tr`, and `0 < ρ_tr`. -/
theorem estVar_nonneg {M K τ_tr : ℕ} {l : Fin M → Fin K → ℝ}
    (ψ : Fin K → Fin τ_tr → ℂ) {ρ_tr : ℝ} (m : Fin M) (hτ : 1 ≤ τ_tr) (hρ : 0 < ρ_tr)
    (hl : ∀ i, 0 ≤ l m i) (k : Fin K) : 0 ≤ estVar l ψ ρ_tr m k := by
  rw [estVar_def]; exact div_nonneg (sq_nonneg _) (lmmseDenom_pos ψ m hτ hρ hl k).le

/-- Positivity of `estVar` when `0 < l m i`, `1 ≤ τ_tr`, and `0 < ρ_tr`. -/
theorem estVar_pos {M K τ_tr : ℕ} {l : Fin M → Fin K → ℝ}
    (ψ : Fin K → Fin τ_tr → ℂ) {ρ_tr : ℝ} (m : Fin M) (hτ : 1 ≤ τ_tr) (hρ : 0 < ρ_tr)
    (hl : ∀ i, 0 < l m i) (k : Fin K) : 0 < estVar l ψ ρ_tr m k := by
  rw [estVar_def]
  exact div_pos (sq_pos_of_pos (hl k)) (lmmseDenom_pos ψ m hτ hρ (fun i ↦ (hl i).le) k)

/-- Estimation error variance `σ_tilde_{mk}^2 = l_{mk} - σ_{mk}^2` (Section V, Eq. (12),
`bare_jrnl.tex:914`). -/
noncomputable def errVar {M K τ_tr : ℕ} (l : Fin M → Fin K → ℝ)
    (ψ : Fin K → Fin τ_tr → ℂ) (ρ_tr : ℝ) (m : Fin M) (k : Fin K) : ℝ :=
  l m k - estVar l ψ ρ_tr m k

theorem errVar_def {M K τ_tr : ℕ} (l : Fin M → Fin K → ℝ) (ψ : Fin K → Fin τ_tr → ℂ)
    (ρ_tr : ℝ) (m : Fin M) (k : Fin K) : errVar l ψ ρ_tr m k = l m k - estVar l ψ ρ_tr m k :=
  (rfl)

/-- Nonnegativity of `errVar` for a unit-norm pilot sequence under `1 ≤ τ_tr`, `0 < ρ_tr`, and
`0 ≤ l m i`. -/
theorem errVar_nonneg {M K τ_tr : ℕ} {l : Fin M → Fin K → ℝ}
    (ψ : Fin K → Fin τ_tr → ℂ) {ρ_tr : ℝ} (m : Fin M) (k : Fin K) (hτ : 1 ≤ τ_tr) (hρ : 0 < ρ_tr)
    (hl : ∀ i, 0 ≤ l m i) (hψk : ∑ t : Fin τ_tr, ‖ψ k t‖ ^ 2 = 1) :
    0 ≤ errVar l ψ ρ_tr m k := by
  have hd_pos := lmmseDenom_pos ψ m hτ hρ hl k
  have hle_sum : l m k ≤ ∑ i : Fin K, l m i * ‖pilotInner ψ i k‖ ^ 2 := by
    have hterm : l m k = l m k * ‖pilotInner ψ k k‖ ^ 2 := by
      rw [pilotInner_self hψk, norm_one, one_pow, mul_one]
    rw [hterm]
    exact Finset.single_le_sum (fun i _ ↦ mul_nonneg (hl i) (sq_nonneg ‖pilotInner ψ i k‖))
      (Finset.mem_univ k)
  have hle_denom : l m k ≤ lmmseDenom l ψ ρ_tr m k := by
    rw [lmmseDenom_def]
    exact le_add_of_le_of_nonneg hle_sum (inv_pos.mpr (mul_pos (Nat.cast_pos.mpr hτ) hρ)).le
  rw [errVar_def, sub_nonneg, estVar_def, div_le_iff₀ hd_pos, sq]
  exact mul_le_mul_of_nonneg_left hle_denom (hl k)

/-- Precoding precision weight `c_{mk} = (σ_{mk}^2)⁻¹` (Section V, `bare_jrnl.tex:924`). -/
noncomputable def precCoeff {M K τ_tr : ℕ} (l : Fin M → Fin K → ℝ)
    (ψ : Fin K → Fin τ_tr → ℂ) (ρ_tr : ℝ) (m : Fin M) (k : Fin K) : ℝ :=
  (estVar l ψ ρ_tr m k)⁻¹

theorem precCoeff_def {M K τ_tr : ℕ} (l : Fin M → Fin K → ℝ) (ψ : Fin K → Fin τ_tr → ℂ)
    (ρ_tr : ℝ) (m : Fin M) (k : Fin K) : precCoeff l ψ ρ_tr m k = (estVar l ψ ρ_tr m k)⁻¹ :=
  (rfl)

/-- Closed form `c_{mk} = d_{mk} / l_{mk}^2` (restoring the user index `k` omitted on `d_m` in
Section V, `bare_jrnl.tex:924`). -/
theorem precCoeff_eq_div {M K τ_tr : ℕ} (l : Fin M → Fin K → ℝ) (ψ : Fin K → Fin τ_tr → ℂ)
    (ρ_tr : ℝ) (m : Fin M) (k : Fin K) :
    precCoeff l ψ ρ_tr m k = lmmseDenom l ψ ρ_tr m k / (l m k) ^ 2 := by
  rw [precCoeff_def, estVar_def, inv_div]

/-! ### Aggregate Vectors and Linear Projection Matrices (Section V, `bare_jrnl.tex:917–925`) -/

/-- Aggregated true channel vector `h_k ∈ ℂ^{MN}` across all `M` communication APs. -/
noncomputable def aggChannelVec {M K N τ_tr : ℕ} (l : Fin M → Fin K → ℝ) (k : Fin K)
    (ω : ChannelSampleSpace M K N τ_tr) (p : Fin M × Fin N) : ℂ := channelVec l p.1 k p.2 ω

theorem aggChannelVec_def {M K N τ_tr : ℕ} (l : Fin M → Fin K → ℝ) (k : Fin K)
    (ω : ChannelSampleSpace M K N τ_tr) :
    aggChannelVec l k ω = fun p ↦ channelVec l p.1 k p.2 ω := (rfl)

@[simp]
theorem aggChannelVec_apply {M K N τ_tr : ℕ} (l : Fin M → Fin K → ℝ) (k : Fin K)
    (ω : ChannelSampleSpace M K N τ_tr) (p : Fin M × Fin N) :
    aggChannelVec l k ω p = channelVec l p.1 k p.2 ω := (rfl)

/-- Aggregated LMMSE channel estimate `h_hat_k ∈ ℂ^{MN}` across all `M` communication APs. -/
noncomputable def aggLmmseEstimate {M K N τ_tr : ℕ} (l : Fin M → Fin K → ℝ)
    (ψ : Fin K → Fin τ_tr → ℂ) (ρ_tr : ℝ) (k : Fin K)
    (ω : ChannelSampleSpace M K N τ_tr) (p : Fin M × Fin N) : ℂ :=
  lmmseEstimate l ψ ρ_tr p.1 k p.2 ω

theorem aggLmmseEstimate_def {M K N τ_tr : ℕ} (l : Fin M → Fin K → ℝ)
    (ψ : Fin K → Fin τ_tr → ℂ) (ρ_tr : ℝ) (k : Fin K) (ω : ChannelSampleSpace M K N τ_tr) :
    aggLmmseEstimate l ψ ρ_tr k ω = fun p ↦ lmmseEstimate l ψ ρ_tr p.1 k p.2 ω := (rfl)

@[simp]
theorem aggLmmseEstimate_apply {M K N τ_tr : ℕ} (l : Fin M → Fin K → ℝ)
    (ψ : Fin K → Fin τ_tr → ℂ) (ρ_tr : ℝ) (k : Fin K) (ω : ChannelSampleSpace M K N τ_tr)
    (p : Fin M × Fin N) :
    aggLmmseEstimate l ψ ρ_tr k ω p = lmmseEstimate l ψ ρ_tr p.1 k p.2 ω := (rfl)

/-- Aggregated LMMSE estimation error `e_tilde_k ∈ ℂ^{MN}` across all `M` communication APs. -/
noncomputable def aggEstError {M K N τ_tr : ℕ} (l : Fin M → Fin K → ℝ)
    (ψ : Fin K → Fin τ_tr → ℂ) (ρ_tr : ℝ) (k : Fin K)
    (ω : ChannelSampleSpace M K N τ_tr) (p : Fin M × Fin N) : ℂ := estError l ψ ρ_tr p.1 k p.2 ω

theorem aggEstError_def {M K N τ_tr : ℕ} (l : Fin M → Fin K → ℝ) (ψ : Fin K → Fin τ_tr → ℂ)
    (ρ_tr : ℝ) (k : Fin K) (ω : ChannelSampleSpace M K N τ_tr) :
    aggEstError l ψ ρ_tr k ω = fun p ↦ estError l ψ ρ_tr p.1 k p.2 ω := (rfl)

@[simp]
theorem aggEstError_apply {M K N τ_tr : ℕ} (l : Fin M → Fin K → ℝ) (ψ : Fin K → Fin τ_tr → ℂ)
    (ρ_tr : ℝ) (k : Fin K) (ω : ChannelSampleSpace M K N τ_tr) (p : Fin M × Fin N) :
    aggEstError l ψ ρ_tr k ω p = estError l ψ ρ_tr p.1 k p.2 ω := (rfl)

/-- Linear extraction matrix realizing `aggChannelVec l k ω = channelProjMat *ᵥ ω`. -/
noncomputable def channelProjMat {M K : ℕ} (N τ_tr : ℕ) (l : Fin M → Fin K → ℝ) (k : Fin K) :
    Matrix (Fin M × Fin N) (ChannelIdx M K N τ_tr) ℂ :=
  Matrix.of fun p a ↦ if a = .inl (p.1, k, p.2) then (Real.sqrt (l p.1 k) : ℂ) else 0

theorem channelProjMat_def {M K : ℕ} (N τ_tr : ℕ) (l : Fin M → Fin K → ℝ) (k : Fin K) :
    channelProjMat N τ_tr l k =
      Matrix.of fun p a ↦ if a = .inl (p.1, k, p.2) then (Real.sqrt (l p.1 k) : ℂ) else 0 :=
  (rfl)

@[simp]
theorem channelProjMat_apply {M K : ℕ} (N τ_tr : ℕ) (l : Fin M → Fin K → ℝ) (k : Fin K)
    (p : Fin M × Fin N) (a : ChannelIdx M K N τ_tr) :
    channelProjMat N τ_tr l k p a =
      if a = .inl (p.1, k, p.2) then (Real.sqrt (l p.1 k) : ℂ) else 0 := (rfl)

/-- Linear extraction matrix for the projected training signal `y_tilde_{mk,n}`. -/
noncomputable def processedProjMat {M K τ_tr : ℕ} (N : ℕ) (l : Fin M → Fin K → ℝ)
    (ψ : Fin K → Fin τ_tr → ℂ) (ρ_tr : ℝ) (k : Fin K) :
    Matrix (Fin M × Fin N) (ChannelIdx M K N τ_tr) ℂ :=
  Matrix.of fun p ↦ Sum.elim
    (fun x : Fin M × Fin K × Fin N ↦
      if x.1 = p.1 ∧ x.2.2 = p.2 then (Real.sqrt (l p.1 x.2.1) : ℂ) * pilotInner ψ x.2.1 k else 0)
    (fun x : Fin M × Fin N × Fin τ_tr ↦
      if x.1 = p.1 ∧ x.2.1 = p.2 then
        ((((τ_tr : ℝ) * ρ_tr) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ψ k x.2.2
      else 0)

@[simp]
theorem processedProjMat_apply_inl {M K τ_tr : ℕ} (N : ℕ) (l : Fin M → Fin K → ℝ)
    (ψ : Fin K → Fin τ_tr → ℂ) (ρ_tr : ℝ) (k : Fin K) (p : Fin M × Fin N)
    (x : Fin M × Fin K × Fin N) :
    processedProjMat N l ψ ρ_tr k p (.inl x) =
      if x.1 = p.1 ∧ x.2.2 = p.2 then
        (Real.sqrt (l p.1 x.2.1) : ℂ) * pilotInner ψ x.2.1 k else 0 := (rfl)

@[simp]
theorem processedProjMat_apply_inr {M K τ_tr : ℕ} (N : ℕ) (l : Fin M → Fin K → ℝ)
    (ψ : Fin K → Fin τ_tr → ℂ) (ρ_tr : ℝ) (k : Fin K) (p : Fin M × Fin N)
    (x : Fin M × Fin N × Fin τ_tr) :
    processedProjMat N l ψ ρ_tr k p (.inr x) =
      if x.1 = p.1 ∧ x.2.1 = p.2 then
        ((((τ_tr : ℝ) * ρ_tr) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ψ k x.2.2 else 0 := (rfl)

/-- Linear extraction matrix realizing `aggLmmseEstimate l ψ ρ_tr k ω = estProjMat *ᵥ ω`. -/
noncomputable def estProjMat {M K τ_tr : ℕ} (N : ℕ) (l : Fin M → Fin K → ℝ)
    (ψ : Fin K → Fin τ_tr → ℂ) (ρ_tr : ℝ) (k : Fin K) :
    Matrix (Fin M × Fin N) (ChannelIdx M K N τ_tr) ℂ :=
  Matrix.of fun p a ↦ (lmmseScale l ψ ρ_tr p.1 k : ℂ) * processedProjMat N l ψ ρ_tr k p a

theorem estProjMat_def {M K τ_tr : ℕ} (N : ℕ) (l : Fin M → Fin K → ℝ)
    (ψ : Fin K → Fin τ_tr → ℂ) (ρ_tr : ℝ) (k : Fin K) :
    estProjMat N l ψ ρ_tr k =
      Matrix.of fun p a ↦ (lmmseScale l ψ ρ_tr p.1 k : ℂ) * processedProjMat N l ψ ρ_tr k p a :=
  (rfl)

@[simp]
theorem estProjMat_apply {M K τ_tr : ℕ} (N : ℕ) (l : Fin M → Fin K → ℝ)
    (ψ : Fin K → Fin τ_tr → ℂ) (ρ_tr : ℝ) (k : Fin K) (p : Fin M × Fin N)
    (a : ChannelIdx M K N τ_tr) :
    estProjMat N l ψ ρ_tr k p a =
      (lmmseScale l ψ ρ_tr p.1 k : ℂ) * processedProjMat N l ψ ρ_tr k p a := (rfl)

/-- Linear extraction matrix realizing `aggEstError l ψ ρ_tr k ω = errProjMat *ᵥ ω`. -/
noncomputable def errProjMat {M K τ_tr : ℕ} (N : ℕ) (l : Fin M → Fin K → ℝ)
    (ψ : Fin K → Fin τ_tr → ℂ) (ρ_tr : ℝ) (k : Fin K) :
    Matrix (Fin M × Fin N) (ChannelIdx M K N τ_tr) ℂ :=
  channelProjMat N τ_tr l k - estProjMat N l ψ ρ_tr k

theorem errProjMat_def {M K τ_tr : ℕ} (N : ℕ) (l : Fin M → Fin K → ℝ)
    (ψ : Fin K → Fin τ_tr → ℂ) (ρ_tr : ℝ) (k : Fin K) :
    errProjMat N l ψ ρ_tr k = channelProjMat N τ_tr l k - estProjMat N l ψ ρ_tr k := (rfl)

@[simp]
theorem errProjMat_apply {M K τ_tr : ℕ} (N : ℕ) (l : Fin M → Fin K → ℝ)
    (ψ : Fin K → Fin τ_tr → ℂ) (ρ_tr : ℝ) (k : Fin K) (p : Fin M × Fin N)
    (a : ChannelIdx M K N τ_tr) :
    errProjMat N l ψ ρ_tr k p a =
      channelProjMat N τ_tr l k p a - estProjMat N l ψ ρ_tr k p a := (rfl)

private noncomputable def blockChanMat {M K τ_tr : ℕ} (N : ℕ) (f : Fin M → Fin K → ℂ)
    (g : Fin M → Fin τ_tr → ℂ) : Matrix (Fin M × Fin N) (ChannelIdx M K N τ_tr) ℂ :=
  Matrix.of fun p ↦ Sum.elim
    (fun x : Fin M × Fin K × Fin N ↦ if x.1 = p.1 ∧ x.2.2 = p.2 then f p.1 x.2.1 else 0)
    (fun x : Fin M × Fin N × Fin τ_tr ↦ if x.1 = p.1 ∧ x.2.1 = p.2 then g p.1 x.2.2 else 0)

private lemma sum_inl_pair_eq {M K N : ℕ} (p : Fin M × Fin N) (f : Fin M → Fin K → Fin N → ℂ) :
    (∑ x : Fin M × Fin K × Fin N, if x.1 = p.1 ∧ x.2.2 = p.2 then f x.1 x.2.1 x.2.2 else 0) =
      ∑ i : Fin K, f p.1 i p.2 := by
  rw [Fintype.sum_prod_type]
  have hm (m : Fin M) :
      (∑ x : Fin K × Fin N, if m = p.1 ∧ x.2 = p.2 then f m x.1 x.2 else 0) =
        if m = p.1 then ∑ i : Fin K, f p.1 i p.2 else 0 := by
    split_ifs with hmp
    · subst hmp; rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun i _ ↦ by simp
    · simp [hmp]
  simp [hm]

private lemma sum_inr_pair_eq {M N τ_tr : ℕ} (p : Fin M × Fin N)
    (f : Fin M → Fin N → Fin τ_tr → ℂ) :
    (∑ x : Fin M × Fin N × Fin τ_tr, if x.1 = p.1 ∧ x.2.1 = p.2 then f x.1 x.2.1 x.2.2 else 0) =
      ∑ t : Fin τ_tr, f p.1 p.2 t := by
  rw [Fintype.sum_prod_type]
  have hm (m : Fin M) :
      (∑ x : Fin N × Fin τ_tr, if m = p.1 ∧ x.1 = p.2 then f m x.1 x.2 else 0) =
        if m = p.1 then ∑ t : Fin τ_tr, f p.1 p.2 t else 0 := by
    split_ifs with hmp
    · subst hmp; rw [Fintype.sum_prod_type]
      have hn (n : Fin N) : (∑ t : Fin τ_tr, if n = p.2 then f p.1 n t else 0) =
          if n = p.2 then ∑ t : Fin τ_tr, f p.1 p.2 t else 0 := by
        split_ifs with hnp <;> simp [hnp]
      simp [hn]
    · simp [hmp]
  simp [hm]

private lemma blockChanMat_mulVec {M K N τ_tr : ℕ} (f : Fin M → Fin K → ℂ)
    (g : Fin M → Fin τ_tr → ℂ) (ω : ChannelSampleSpace M K N τ_tr) (p : Fin M × Fin N) :
    (blockChanMat N f g *ᵥ ω) p =
      (∑ i : Fin K, f p.1 i * ω (.inl (p.1, i, p.2))) +
        ∑ t : Fin τ_tr, g p.1 t * ω (.inr (p.1, p.2, t)) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, blockChanMat, Matrix.of_apply,
    Sum.elim_inl, Sum.elim_inr, ite_mul, zero_mul]
  rw [sum_inl_pair_eq p (fun m i n ↦ f p.1 i * ω (.inl (m, i, n))),
    sum_inr_pair_eq p (fun m n t ↦ g p.1 t * ω (.inr (m, n, t)))]

private lemma blockChanMat_mul_conjTranspose {M K τ_tr : ℕ} (N : ℕ)
    (f₁ f₂ : Fin M → Fin K → ℂ) (g₁ g₂ : Fin M → Fin τ_tr → ℂ) :
    blockChanMat N f₁ g₁ * (blockChanMat N f₂ g₂)ᴴ = Matrix.diagonal (fun p : Fin M × Fin N ↦
      (∑ i : Fin K, f₁ p.1 i * star (f₂ p.1 i)) + ∑ t : Fin τ_tr, g₁ p.1 t * star (g₂ p.1 t)) := by
  ext p q
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  simp only [Matrix.conjTranspose_apply, Fintype.sum_sum_type, blockChanMat, Matrix.of_apply,
    Sum.elim_inl, Sum.elim_inr]
  by_cases hpq : p = q
  · subst hpq
    have hite {P : Prop} [Decidable P] (a b : ℂ) :
        (if P then a else 0) * star (if P then b else 0) = if P then a * star b else 0 := by
      split_ifs <;> simp
    simp_rw [hite]
    rw [sum_inl_pair_eq p (fun _ i _ ↦ f₁ p.1 i * star (f₂ p.1 i)),
      sum_inr_pair_eq p (fun _ _ t ↦ g₁ p.1 t * star (g₂ p.1 t)), ite_eq_left_iff.mpr (by simp)]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpq]
    have hL : (∑ x : Fin M × Fin K × Fin N, (if x.1 = p.1 ∧ x.2.2 = p.2 then f₁ p.1 x.2.1 else 0) *
        star (if x.1 = q.1 ∧ x.2.2 = q.2 then f₂ q.1 x.2.1 else 0)) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      split_ifs with h1 h2
      · exfalso; exact hpq (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))
      · simp
      · simp
      · simp
    have hR : (∑ x : Fin M × Fin N × Fin τ_tr,
        (if x.1 = p.1 ∧ x.2.1 = p.2 then g₁ p.1 x.2.2 else 0) *
        star (if x.1 = q.1 ∧ x.2.1 = q.2 then g₂ q.1 x.2.2 else 0)) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      split_ifs with h1 h2
      · exfalso; exact hpq (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))
      · simp
      · simp
      · simp
    rw [hL, hR, add_zero]

/-- Matrix-vector action of `channelProjMat` recovers `aggChannelVec`. -/
@[simp]
theorem channelProjMat_mulVec {M K N τ_tr : ℕ} (l : Fin M → Fin K → ℝ) (k : Fin K)
    (ω : ChannelSampleSpace M K N τ_tr) :
    channelProjMat N τ_tr l k *ᵥ ω = aggChannelVec l k ω := by
  ext p; simp [Matrix.mulVec, dotProduct, ite_mul, channelVec_def, smallScaleFading_apply]

/-- Linear expansion of `channelVec` over `ChannelIdx`. -/
theorem channelVec_eq_sum_idx {M K N τ_tr : ℕ} (l : Fin M → Fin K → ℝ) (m : Fin M) (k : Fin K)
    (n : Fin N) (ω : ChannelSampleSpace M K N τ_tr) :
    channelVec l m k n ω = ∑ a : ChannelIdx M K N τ_tr, channelProjMat N τ_tr l k (m, n) a * ω a :=
  congrFun (channelProjMat_mulVec l k ω).symm (m, n)

/-- Entrywise evaluation of `processedProjMat *ᵥ ω` recovers `processedSignal`. -/
theorem processedProjMat_mulVec_apply {M K N τ_tr : ℕ} (l : Fin M → Fin K → ℝ)
    (ψ : Fin K → Fin τ_tr → ℂ) (ρ_tr : ℝ) (k : Fin K) (ω : ChannelSampleSpace M K N τ_tr)
    (p : Fin M × Fin N) :
    (processedProjMat N l ψ ρ_tr k *ᵥ ω) p = processedSignal l ψ ρ_tr p.1 k p.2 ω := by
  have heq : processedProjMat N l ψ ρ_tr k = blockChanMat N
      (fun m i ↦ (Real.sqrt (l m i) : ℂ) * pilotInner ψ i k)
      (fun _ t ↦ ((((τ_tr : ℝ) * ρ_tr) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ψ k t) := rfl
  rw [heq, blockChanMat_mulVec, processedSignal_def, Finset.mul_sum]
  simp only [channelVec_def, smallScaleFading_apply, pilotNoise_apply]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Linear expansion of `processedSignal` over `ChannelIdx`. -/
theorem processedSignal_eq_sum_idx {M K N τ_tr : ℕ} (l : Fin M → Fin K → ℝ)
    (ψ : Fin K → Fin τ_tr → ℂ) (ρ_tr : ℝ) (m : Fin M) (k : Fin K) (n : Fin N)
    (ω : ChannelSampleSpace M K N τ_tr) :
    processedSignal l ψ ρ_tr m k n ω =
      ∑ a : ChannelIdx M K N τ_tr, processedProjMat N l ψ ρ_tr k (m, n) a * ω a :=
  (processedProjMat_mulVec_apply l ψ ρ_tr k ω (m, n)).symm

/-- Matrix-vector action of `estProjMat` recovers `aggLmmseEstimate`. -/
@[simp]
theorem estProjMat_mulVec {M K N τ_tr : ℕ} (l : Fin M → Fin K → ℝ) (ψ : Fin K → Fin τ_tr → ℂ)
    (ρ_tr : ℝ) (k : Fin K) (ω : ChannelSampleSpace M K N τ_tr) :
    estProjMat N l ψ ρ_tr k *ᵥ ω = aggLmmseEstimate l ψ ρ_tr k ω := by
  ext p
  simp only [Matrix.mulVec, dotProduct, estProjMat_apply, mul_assoc, ← Finset.mul_sum,
    aggLmmseEstimate_apply, lmmseEstimate_def, processedSignal_eq_sum_idx]

/-- Linear expansion of `lmmseEstimate` over `ChannelIdx`. -/
theorem lmmseEstimate_eq_sum_idx {M K N τ_tr : ℕ} (l : Fin M → Fin K → ℝ)
    (ψ : Fin K → Fin τ_tr → ℂ) (ρ_tr : ℝ) (m : Fin M) (k : Fin K) (n : Fin N)
    (ω : ChannelSampleSpace M K N τ_tr) :
    lmmseEstimate l ψ ρ_tr m k n ω =
      ∑ a : ChannelIdx M K N τ_tr, estProjMat N l ψ ρ_tr k (m, n) a * ω a :=
  congrFun (estProjMat_mulVec l ψ ρ_tr k ω).symm (m, n)

/-- Matrix-vector action of `errProjMat` recovers `aggEstError`. -/
@[simp]
theorem errProjMat_mulVec {M K N τ_tr : ℕ} (l : Fin M → Fin K → ℝ) (ψ : Fin K → Fin τ_tr → ℂ)
    (ρ_tr : ℝ) (k : Fin K) (ω : ChannelSampleSpace M K N τ_tr) :
    errProjMat N l ψ ρ_tr k *ᵥ ω = aggEstError l ψ ρ_tr k ω := by
  ext p
  rw [errProjMat_def, Matrix.sub_mulVec, Pi.sub_apply, channelProjMat_mulVec, estProjMat_mulVec]
  simp [estError_def]

/-- Linear expansion of `estError` over `ChannelIdx`. -/
theorem estError_eq_sum_idx {M K N τ_tr : ℕ} (l : Fin M → Fin K → ℝ) (ψ : Fin K → Fin τ_tr → ℂ)
    (ρ_tr : ℝ) (m : Fin M) (k : Fin K) (n : Fin N) (ω : ChannelSampleSpace M K N τ_tr) :
    estError l ψ ρ_tr m k n ω =
      ∑ a : ChannelIdx M K N τ_tr, errProjMat N l ψ ρ_tr k (m, n) a * ω a :=
  congrFun (errProjMat_mulVec l ψ ρ_tr k ω).symm (m, n)

/-! ### Block-Diagonal Covariance and Projection Matrix Identities -/

/-- Block-diagonal true channel covariance matrix `Λ_k = diag(l_{1k} I_N, ..., l_{Mk} I_N)`. -/
noncomputable def covChannelMat {M K : ℕ} (N : ℕ) (l : Fin M → Fin K → ℝ) (k : Fin K) :
    Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ :=
  Matrix.diagonal (fun p ↦ (l p.1 k : ℂ))

theorem covChannelMat_def {M K : ℕ} (N : ℕ) (l : Fin M → Fin K → ℝ) (k : Fin K) :
    covChannelMat N l k = Matrix.diagonal (fun p ↦ (l p.1 k : ℂ)) := (rfl)

@[simp]
theorem covChannelMat_apply {M K : ℕ} (N : ℕ) (l : Fin M → Fin K → ℝ) (k : Fin K)
    (p q : Fin M × Fin N) : covChannelMat N l k p q = if p = q then (l p.1 k : ℂ) else 0 := by
  rw [covChannelMat_def, Matrix.diagonal_apply]

/-- Block-diagonal estimate covariance matrix `Ω_k = diag(σ_{1k}^2 I_N, ..., σ_{Mk}^2 I_N)`. -/
noncomputable def covEstMat {M K τ_tr : ℕ} (N : ℕ) (l : Fin M → Fin K → ℝ)
    (ψ : Fin K → Fin τ_tr → ℂ) (ρ_tr : ℝ) (k : Fin K) :
    Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ :=
  Matrix.diagonal (fun p ↦ (estVar l ψ ρ_tr p.1 k : ℂ))

theorem covEstMat_def {M K τ_tr : ℕ} (N : ℕ) (l : Fin M → Fin K → ℝ)
    (ψ : Fin K → Fin τ_tr → ℂ) (ρ_tr : ℝ) (k : Fin K) :
    covEstMat N l ψ ρ_tr k = Matrix.diagonal (fun p ↦ (estVar l ψ ρ_tr p.1 k : ℂ)) := (rfl)

@[simp]
theorem covEstMat_apply {M K τ_tr : ℕ} (N : ℕ) (l : Fin M → Fin K → ℝ)
    (ψ : Fin K → Fin τ_tr → ℂ) (ρ_tr : ℝ) (k : Fin K) (p q : Fin M × Fin N) :
    covEstMat N l ψ ρ_tr k p q = if p = q then (estVar l ψ ρ_tr p.1 k : ℂ) else 0 := by
  rw [covEstMat_def, Matrix.diagonal_apply]

/-- Auxiliary block-diagonal matrix `D_k = diag(d_{1k} I_N, ..., d_{Mk} I_N)` (restoring the user
subscript `k` omitted in Section V, `bare_jrnl.tex:923`). -/
noncomputable def lmmseDenomMat {M K τ_tr : ℕ} (N : ℕ) (l : Fin M → Fin K → ℝ)
    (ψ : Fin K → Fin τ_tr → ℂ) (ρ_tr : ℝ) (k : Fin K) :
    Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ :=
  Matrix.diagonal (fun p ↦ (lmmseDenom l ψ ρ_tr p.1 k : ℂ))

theorem lmmseDenomMat_def {M K τ_tr : ℕ} (N : ℕ) (l : Fin M → Fin K → ℝ)
    (ψ : Fin K → Fin τ_tr → ℂ) (ρ_tr : ℝ) (k : Fin K) :
    lmmseDenomMat N l ψ ρ_tr k =
      Matrix.diagonal (fun p ↦ (lmmseDenom l ψ ρ_tr p.1 k : ℂ)) := (rfl)

@[simp]
theorem lmmseDenomMat_apply {M K τ_tr : ℕ} (N : ℕ) (l : Fin M → Fin K → ℝ)
    (ψ : Fin K → Fin τ_tr → ℂ) (ρ_tr : ℝ) (k : Fin K) (p q : Fin M × Fin N) :
    lmmseDenomMat N l ψ ρ_tr k p q =
      if p = q then (lmmseDenom l ψ ρ_tr p.1 k : ℂ) else 0 := by
  rw [lmmseDenomMat_def, Matrix.diagonal_apply]

/-- Precoding precision matrix `C_k = diag(c_{1k} I_N, ..., c_{Mk} I_N)`. -/
noncomputable def precMat {M K τ_tr : ℕ} (N : ℕ) (l : Fin M → Fin K → ℝ)
    (ψ : Fin K → Fin τ_tr → ℂ) (ρ_tr : ℝ) (k : Fin K) :
    Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ :=
  Matrix.diagonal (fun p ↦ (precCoeff l ψ ρ_tr p.1 k : ℂ))

theorem precMat_def {M K τ_tr : ℕ} (N : ℕ) (l : Fin M → Fin K → ℝ)
    (ψ : Fin K → Fin τ_tr → ℂ) (ρ_tr : ℝ) (k : Fin K) :
    precMat N l ψ ρ_tr k = Matrix.diagonal (fun p ↦ (precCoeff l ψ ρ_tr p.1 k : ℂ)) := (rfl)

@[simp]
theorem precMat_apply {M K τ_tr : ℕ} (N : ℕ) (l : Fin M → Fin K → ℝ)
    (ψ : Fin K → Fin τ_tr → ℂ) (ρ_tr : ℝ) (k : Fin K) (p q : Fin M × Fin N) :
    precMat N l ψ ρ_tr k p q = if p = q then (precCoeff l ψ ρ_tr p.1 k : ℂ) else 0 := by
  rw [precMat_def, Matrix.diagonal_apply]

/-- Matrix relation `Ω_k = Λ_k^2 * D_k⁻¹` (Section V, `bare_jrnl.tex:923`). -/
theorem covEstMat_eq {M K τ_tr : ℕ} (N : ℕ) {l : Fin M → Fin K → ℝ}
    (ψ : Fin K → Fin τ_tr → ℂ) {ρ_tr : ℝ} (hτ : 1 ≤ τ_tr) (hρ : 0 < ρ_tr)
    (hl : ∀ m i, 0 ≤ l m i) (k : Fin K) :
    covEstMat N l ψ ρ_tr k = covChannelMat N l k ^ 2 * (lmmseDenomMat N l ψ ρ_tr k)⁻¹ := by
  have hinv : (lmmseDenomMat N l ψ ρ_tr k)⁻¹ =
      Matrix.diagonal (fun p ↦ (lmmseDenom l ψ ρ_tr p.1 k : ℂ)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [lmmseDenomMat_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext p
    exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (lmmseDenom_pos ψ p.1 hτ hρ (hl p.1) k).ne')
  rw [covEstMat_def, covChannelMat_def, hinv, sq, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1; ext p; simp only [estVar_def]; push_cast; ring

/-- Precision-covariance inverse identity `C_k * Ω_k = 1` (Section V, `bare_jrnl.tex:923–924`). -/
theorem precMat_mul_covEstMat {M K τ_tr : ℕ} (N : ℕ) {l : Fin M → Fin K → ℝ}
    (ψ : Fin K → Fin τ_tr → ℂ) {ρ_tr : ℝ} (hτ : 1 ≤ τ_tr) (hρ : 0 < ρ_tr)
    (hl : ∀ m i, 0 < l m i) (k : Fin K) :
    precMat N l ψ ρ_tr k * covEstMat N l ψ ρ_tr k = 1 := by
  rw [precMat_def, covEstMat_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext p; rw [precCoeff_def]; push_cast
  exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (estVar_pos ψ p.1 hτ hρ (hl p.1) k).ne')

/-- Matrix relation `C_k = D_k * (Λ_k⁻¹)^2` (Section V, `bare_jrnl.tex:923–924`, following
Eq. (12) at `bare_jrnl.tex:914` and restoring the user subscript `k` on `D_k`). -/
theorem precMat_eq {M K τ_tr : ℕ} (N : ℕ) {l : Fin M → Fin K → ℝ}
    (ψ : Fin K → Fin τ_tr → ℂ) (ρ_tr : ℝ) (hl : ∀ m i, 0 < l m i) (k : Fin K) :
    precMat N l ψ ρ_tr k = lmmseDenomMat N l ψ ρ_tr k * (covChannelMat N l k)⁻¹ ^ 2 := by
  have hinv : (covChannelMat N l k)⁻¹ = Matrix.diagonal (fun p ↦ (l p.1 k : ℂ)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [covChannelMat_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext p; exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hl p.1 k).ne')
  rw [precMat_def, lmmseDenomMat_def, hinv, sq, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1; ext p; simp only [precCoeff_eq_div]; push_cast; ring

/-- Covariance factorization `channelProjMat * channelProjMatᴴ = covChannelMat N l k`. -/
theorem channelProjMat_mul_conjTranspose {M K : ℕ} (N τ_tr : ℕ) {l : Fin M → Fin K → ℝ}
    (k : Fin K) (hl : ∀ m, 0 ≤ l m k) :
    channelProjMat N τ_tr l k * (channelProjMat N τ_tr l k)ᴴ = covChannelMat N l k := by
  ext p q
  rw [Matrix.mul_apply, covChannelMat_apply]
  simp only [Matrix.conjTranspose_apply, channelProjMat_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hpq : p = q
  · subst hpq; simp [← Complex.ofReal_mul, Real.mul_self_sqrt (hl p.1)]
  · have hne : (.inl (p.1, k, p.2) : ChannelIdx M K N τ_tr) ≠ .inl (q.1, k, q.2) := by
      intro h; have h1 := Prod.mk.inj (Sum.inl.inj h)
      exact hpq (Prod.ext h1.1 (Prod.mk.inj h1.2).2)
    simp [hpq, hne]

/-- Covariance factorization `processedProjMat * processedProjMatᴴ = lmmseDenomMat N l ψ ρ_tr k`. -/
theorem processedProjMat_mul_conjTranspose {M K τ_tr : ℕ} (N : ℕ) {l : Fin M → Fin K → ℝ}
    (ψ : Fin K → Fin τ_tr → ℂ) {ρ_tr : ℝ} (hτ : 1 ≤ τ_tr) (hρ : 0 < ρ_tr)
    (hl : ∀ m i, 0 ≤ l m i) {k : Fin K} (hψk : ∑ t : Fin τ_tr, ‖ψ k t‖ ^ 2 = 1) :
    processedProjMat N l ψ ρ_tr k * (processedProjMat N l ψ ρ_tr k)ᴴ =
      lmmseDenomMat N l ψ ρ_tr k := by
  let f : Fin M → Fin K → ℂ := fun m i ↦ (Real.sqrt (l m i) : ℂ) * pilotInner ψ i k
  let g : Fin M → Fin τ_tr → ℂ := fun _ t ↦
    ((((τ_tr : ℝ) * ρ_tr) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ψ k t
  change blockChanMat N f g * (blockChanMat N f g)ᴴ = lmmseDenomMat N l ψ ρ_tr k
  rw [blockChanMat_mul_conjTranspose, lmmseDenomMat_def]
  congr 1; ext p
  have hL : (∑ i : Fin K, f p.1 i * star (f p.1 i)) =
      ((∑ i : Fin K, l p.1 i * ‖pilotInner ψ i k‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm, star_mul_self, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hl p.1 i), Complex.ofReal_mul]
  have hR : (∑ t : Fin τ_tr, g p.1 t * star (g p.1 t)) = ((((τ_tr : ℝ) * ρ_tr)⁻¹ : ℝ) : ℂ) := by
    have hterm (t : Fin τ_tr) : g p.1 t * star (g p.1 t) =
        (((((τ_tr : ℝ) * ρ_tr) ^ (-(1 / 2 : ℝ))) ^ 2 * ‖ψ k t‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, star_mul_self, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp_rw [hterm, ← Complex.ofReal_sum, ← Finset.mul_sum, hψk, mul_one, ← Real.rpow_natCast,
      ← Real.rpow_mul (mul_pos (Nat.cast_pos.mpr hτ) hρ).le,
      show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
  rw [hL, hR, lmmseDenom_def, Complex.ofReal_add]

/-- Covariance factorization `estProjMat * estProjMatᴴ = covEstMat N l ψ ρ_tr k`. -/
theorem estProjMat_mul_conjTranspose {M K τ_tr : ℕ} (N : ℕ) {l : Fin M → Fin K → ℝ}
    (ψ : Fin K → Fin τ_tr → ℂ) {ρ_tr : ℝ} (hτ : 1 ≤ τ_tr) (hρ : 0 < ρ_tr)
    (hl : ∀ m i, 0 ≤ l m i) {k : Fin K} (hψk : ∑ t : Fin τ_tr, ‖ψ k t‖ ^ 2 = 1) :
    estProjMat N l ψ ρ_tr k * (estProjMat N l ψ ρ_tr k)ᴴ = covEstMat N l ψ ρ_tr k := by
  let S : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ :=
    Matrix.diagonal (fun p ↦ (lmmseScale l ψ ρ_tr p.1 k : ℂ))
  have hest : estProjMat N l ψ ρ_tr k = S * processedProjMat N l ψ ρ_tr k := by
    ext p a; simp [S, estProjMat_apply, Matrix.diagonal_mul]
  have hS_herm : Sᴴ = S := by
    ext p q; simp only [S, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hpq : p = q
    · subst hpq; simp
    · simp [hpq, Ne.symm hpq]
  rw [hest, Matrix.conjTranspose_mul, hS_herm, Matrix.mul_assoc,
    ← Matrix.mul_assoc (processedProjMat N l ψ ρ_tr k),
    processedProjMat_mul_conjTranspose N ψ hτ hρ hl hψk]
  ext p q
  simp only [S, lmmseDenomMat_def, covEstMat_def, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply]
  split_ifs
  · have hd := (lmmseDenom_pos ψ p.1 hτ hρ (hl p.1) k).ne'
    simp only [lmmseScale_def, estVar_def]; push_cast; field_simp [hd]
  · rfl

/-- Cross-covariance identity `channelProjMat * estProjMatᴴ = covEstMat N l ψ ρ_tr k`. -/
theorem channelProjMat_mul_estProjMat_conjTranspose {M K τ_tr : ℕ} (N : ℕ)
    {l : Fin M → Fin K → ℝ} (ψ : Fin K → Fin τ_tr → ℂ) (ρ_tr : ℝ) {k : Fin K}
    (hl : ∀ m, 0 ≤ l m k) (hψk : ∑ t : Fin τ_tr, ‖ψ k t‖ ^ 2 = 1) :
    channelProjMat N τ_tr l k * (estProjMat N l ψ ρ_tr k)ᴴ = covEstMat N l ψ ρ_tr k := by
  ext p q
  rw [Matrix.mul_apply, covEstMat_apply]
  simp only [Matrix.conjTranspose_apply, channelProjMat_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, estProjMat_apply, processedProjMat_apply_inl]
  by_cases hpq : p = q
  · subst hpq
    simp only [and_self, ↓reduceIte, pilotInner_self hψk, mul_one, star_mul',
      Complex.star_def, Complex.conj_ofReal, lmmseScale_def, estVar_def]
    push_cast
    have hsq : (Real.sqrt (l p.1 k) : ℂ) * (Real.sqrt (l p.1 k) : ℂ) = (l p.1 k : ℂ) := by
      norm_cast; exact Real.mul_self_sqrt (hl p.1)
    calc (Real.sqrt (l p.1 k) : ℂ) * ((l p.1 k : ℂ) /
          (lmmseDenom l ψ ρ_tr p.1 k : ℂ) * (Real.sqrt (l p.1 k) : ℂ))
        = ((Real.sqrt (l p.1 k) : ℂ) * (Real.sqrt (l p.1 k) : ℂ)) * (l p.1 k : ℂ) /
            (lmmseDenom l ψ ρ_tr p.1 k : ℂ) := by ring
      _ = _ := by rw [hsq]; ring
  · simp [hpq, show ¬(p.1 = q.1 ∧ p.2 = q.2) from fun h ↦ hpq (Prod.ext h.1 h.2)]

private lemma estProjMat_mul_channelProjMat_conjTranspose {M K τ_tr : ℕ} (N : ℕ)
    {l : Fin M → Fin K → ℝ} (ψ : Fin K → Fin τ_tr → ℂ) (ρ_tr : ℝ) {k : Fin K}
    (hl : ∀ m, 0 ≤ l m k) (hψk : ∑ t : Fin τ_tr, ‖ψ k t‖ ^ 2 = 1) :
    estProjMat N l ψ ρ_tr k * (channelProjMat N τ_tr l k)ᴴ = covEstMat N l ψ ρ_tr k := by
  have h := congrArg Matrix.conjTranspose
    (channelProjMat_mul_estProjMat_conjTranspose N ψ ρ_tr hl hψk)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h
  have hc : (covEstMat N l ψ ρ_tr k)ᴴ = covEstMat N l ψ ρ_tr k := by
    ext p q; simp only [Matrix.conjTranspose_apply, covEstMat_apply]
    by_cases hpq : p = q
    · subst hpq; simp
    · simp [hpq, Ne.symm hpq]
  exact h.trans hc

/-- Matrix-form LMMSE orthogonality `estProjMat * errProjMatᴴ = 0`. -/
theorem estProjMat_mul_errProjMat_conjTranspose {M K τ_tr : ℕ} (N : ℕ)
    {l : Fin M → Fin K → ℝ} (ψ : Fin K → Fin τ_tr → ℂ) {ρ_tr : ℝ} (hτ : 1 ≤ τ_tr)
    (hρ : 0 < ρ_tr) (hl : ∀ m i, 0 ≤ l m i) {k : Fin K}
    (hψk : ∑ t : Fin τ_tr, ‖ψ k t‖ ^ 2 = 1) :
    estProjMat N l ψ ρ_tr k * (errProjMat N l ψ ρ_tr k)ᴴ = 0 := by
  rw [errProjMat_def, Matrix.conjTranspose_sub, Matrix.mul_sub,
    estProjMat_mul_channelProjMat_conjTranspose N ψ ρ_tr (fun m ↦ hl m k) hψk,
    estProjMat_mul_conjTranspose N ψ hτ hρ hl hψk, sub_self]

/-- Covariance factorization `errProjMat * errProjMatᴴ = covChannelMat N l k - covEstMat`. -/
theorem errProjMat_mul_conjTranspose {M K τ_tr : ℕ} (N : ℕ) {l : Fin M → Fin K → ℝ}
    (ψ : Fin K → Fin τ_tr → ℂ) {ρ_tr : ℝ} (hτ : 1 ≤ τ_tr) (hρ : 0 < ρ_tr)
    (hl : ∀ m i, 0 ≤ l m i) {k : Fin K} (hψk : ∑ t : Fin τ_tr, ‖ψ k t‖ ^ 2 = 1) :
    errProjMat N l ψ ρ_tr k * (errProjMat N l ψ ρ_tr k)ᴴ =
      covChannelMat N l k - covEstMat N l ψ ρ_tr k := by
  rw [errProjMat_def, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    channelProjMat_mul_conjTranspose N τ_tr k (fun m ↦ hl m k),
    channelProjMat_mul_estProjMat_conjTranspose N ψ ρ_tr (fun m ↦ hl m k) hψk,
    estProjMat_mul_channelProjMat_conjTranspose N ψ ρ_tr (fun m ↦ hl m k) hψk,
    estProjMat_mul_conjTranspose N ψ hτ hρ hl hψk]
  abel

/-- Positive semidefiniteness of `covChannelMat N l k` when `0 ≤ l m k`. -/
theorem covChannelMat_posSemidef {M K : ℕ} (N : ℕ) {l : Fin M → Fin K → ℝ} (k : Fin K)
    (hl : ∀ m, 0 ≤ l m k) : (covChannelMat N l k).PosSemidef := by
  rw [covChannelMat_def]
  exact Matrix.PosSemidef.diagonal fun p ↦ by simp [Complex.le_def, hl p.1]

/-- Positive semidefiniteness of `covEstMat N l ψ ρ_tr k` when `1 ≤ τ_tr`, `0 < ρ_tr`, and
`0 ≤ l m i`. -/
theorem covEstMat_posSemidef {M K τ_tr : ℕ} (N : ℕ) {l : Fin M → Fin K → ℝ}
    (ψ : Fin K → Fin τ_tr → ℂ) {ρ_tr : ℝ} (hτ : 1 ≤ τ_tr) (hρ : 0 < ρ_tr)
    (hl : ∀ m i, 0 ≤ l m i) (k : Fin K) : (covEstMat N l ψ ρ_tr k).PosSemidef := by
  rw [covEstMat_def]
  exact Matrix.PosSemidef.diagonal fun p ↦ by
    simp [Complex.le_def, estVar_nonneg ψ p.1 hτ hρ (hl p.1) k]

/-- Positive semidefiniteness of the estimation error covariance `Λ_k - Ω_k` for unit-norm
pilots under `1 ≤ τ_tr`, `0 < ρ_tr`, and `0 ≤ l m i`. -/
theorem covChannelMat_sub_covEstMat_posSemidef {M K τ_tr : ℕ} (N : ℕ) {l : Fin M → Fin K → ℝ}
    (ψ : Fin K → Fin τ_tr → ℂ) {ρ_tr : ℝ} (hτ : 1 ≤ τ_tr) (hρ : 0 < ρ_tr)
    (hl : ∀ m i, 0 ≤ l m i) {k : Fin K} (hψk : ∑ t : Fin τ_tr, ‖ψ k t‖ ^ 2 = 1) :
    (covChannelMat N l k - covEstMat N l ψ ρ_tr k).PosSemidef := by
  rw [← errProjMat_mul_conjTranspose N ψ hτ hρ hl hψk]
  exact Matrix.posSemidef_self_mul_conjTranspose (errProjMat N l ψ ρ_tr k)

end

end Papers.arxiv_2604_06657
