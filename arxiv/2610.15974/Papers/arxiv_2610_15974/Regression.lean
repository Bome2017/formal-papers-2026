module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Attila Lovas and Marcell Tukora,
"Robust Nonparametric Methods for α-Mixing Sequences via Median-of-Means",
arXiv:2610.15974 (v1), https://arxiv.org/abs/2610.15974. Original paper copyright
(c) 2026 Attila Lovas and Marcell Tukora, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2610_15974.MoMProcess
public import Papers.arxiv_2610_15974.RegressionKernels
public import Papers.arxiv_2610_15974.SingleBlockBounds

/-!
# Non-Asymptotic Concentration and Bias for MoM Nadaraya–Watson Regression

Formalizes Theorem 3.1 (`thm:NW`) and Lemma 3.2 (`lem:NWbias`) of `arXiv:2610.15974v1`:
non-asymptotic uniform concentration of the Median-of-Means Nadaraya–Watson regression estimator
under $\alpha$-mixing and adversarial block corruption, together with its local oscillation bias
bound.

## Main declarations

* `Papers.«arxiv-2610.15974».nwEps1`, `Papers.«arxiv-2610.15974».nwEps2`
* `Papers.«arxiv-2610.15974».measureReal_momNadarayaWatson_sub_gt_le_rio`
* `Papers.«arxiv-2610.15974».abs_nwSmoothedTarget_sub_le`

## Source correspondence

Corresponds to `MoM.tex` (`arXiv:2610.15974v1`), Section 3
(`\label{thm:NW}`, `\label{lem:NWbias}`).

-/

@[expose] public section

open Filter Finset MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_15974

open ProbabilityTheory

section ConcentrationAndBias

/-- Single-block numerator covering-and-truncation deviation bound `ε_1` on a domain `D`. -/
noncomputable def nwEps1 {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (B : ℕ) (D : Set (Fin d → ℝ)) (h K_sup L_Ker : ℝ) (ψ : ℝ → ℝ)
    (Z : ℕ → Ω → (Fin d → ℝ) × ℝ) (μ : Measure Ω) (δ₁ η₁ M : ℝ) : ℝ :=
  ((Metric.coveringNumber η₁.toNNReal D).toNat : ℝ) *
      (16 * M ^ 2 * (1 + 8 * partialMixingSum Z μ B) / ((B : ℝ) * δ₁ ^ 2) +
        8 * (∫ ω, max (0 : ℝ) ((h ^ d)⁻¹ * K_sup * |ψ (Z 1 ω).2| - M) ∂μ) / δ₁) +
    4 * η₁ * L_Ker * (∫ ω, |ψ (Z 1 ω).2| ∂μ) / (h ^ (d + 1) * δ₁)
/-- Definitional equality for `Papers.«arxiv-2610.15974».nwEps1`. -/
lemma nwEps1_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (B : ℕ) (D : Set (Fin d → ℝ)) (h K_sup L_Ker : ℝ) (ψ : ℝ → ℝ)
    (Z : ℕ → Ω → (Fin d → ℝ) × ℝ) (μ : Measure Ω) :
    nwEps1 B D h K_sup L_Ker ψ Z μ = fun δ₁ η₁ M ↦
      ((Metric.coveringNumber η₁.toNNReal D).toNat : ℝ) *
          (16 * M ^ 2 * (1 + 8 * partialMixingSum Z μ B) / ((B : ℝ) * δ₁ ^ 2) +
            8 * (∫ ω, max (0 : ℝ) ((h ^ d)⁻¹ * K_sup * |ψ (Z 1 ω).2| - M) ∂μ) / δ₁) +
        4 * η₁ * L_Ker * (∫ ω, |ψ (Z 1 ω).2| ∂μ) / (h ^ (d + 1) * δ₁) := rfl
@[simp, grind =]
lemma nwEps1_apply {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (B : ℕ) (D : Set (Fin d → ℝ)) (h K_sup L_Ker : ℝ) (ψ : ℝ → ℝ)
    (Z : ℕ → Ω → (Fin d → ℝ) × ℝ) (μ : Measure Ω) (δ₁ η₁ M : ℝ) :
    nwEps1 B D h K_sup L_Ker ψ Z μ δ₁ η₁ M =
      ((Metric.coveringNumber η₁.toNNReal D).toNat : ℝ) *
          (16 * M ^ 2 * (1 + 8 * partialMixingSum Z μ B) / ((B : ℝ) * δ₁ ^ 2) +
            8 * (∫ ω, max (0 : ℝ) ((h ^ d)⁻¹ * K_sup * |ψ (Z 1 ω).2| - M) ∂μ) / δ₁) +
        4 * η₁ * L_Ker * (∫ ω, |ψ (Z 1 ω).2| ∂μ) / (h ^ (d + 1) * δ₁) := rfl

/-- Single-block denominator covering deviation bound `ε_2` on a domain `D`. -/
noncomputable def nwEps2 {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (B : ℕ) (D : Set (Fin d → ℝ)) (h K_sup L_Ker : ℝ)
    (Z : ℕ → Ω → (Fin d → ℝ) × ℝ) (μ : Measure Ω) (δ₂ : ℝ) : ℝ :=
  ((Metric.coveringNumber (δ₂ * h ^ (d + 1) / (8 * L_Ker)).toNNReal D).toNat : ℝ) *
    (4 * K_sup ^ 2 * (1 + 8 * partialMixingSum Z μ B) / ((B : ℝ) * h ^ (2 * d) * δ₂ ^ 2))
/-- Definitional equality for `Papers.«arxiv-2610.15974».nwEps2`. -/
lemma nwEps2_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (B : ℕ) (D : Set (Fin d → ℝ)) (h K_sup L_Ker : ℝ)
    (Z : ℕ → Ω → (Fin d → ℝ) × ℝ) (μ : Measure Ω) :
    nwEps2 B D h K_sup L_Ker Z μ = fun δ₂ ↦
      ((Metric.coveringNumber (δ₂ * h ^ (d + 1) / (8 * L_Ker)).toNNReal D).toNat : ℝ) *
        (4 * K_sup ^ 2 * (1 + 8 * partialMixingSum Z μ B) / ((B : ℝ) * h ^ (2 * d) * δ₂ ^ 2)) := rfl
@[simp, grind =]
lemma nwEps2_apply {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (B : ℕ) (D : Set (Fin d → ℝ)) (h K_sup L_Ker : ℝ)
    (Z : ℕ → Ω → (Fin d → ℝ) × ℝ) (μ : Measure Ω) (δ₂ : ℝ) :
    nwEps2 B D h K_sup L_Ker Z μ δ₂ =
      ((Metric.coveringNumber (δ₂ * h ^ (d + 1) / (8 * L_Ker)).toNNReal D).toNat : ℝ) *
        (4 * K_sup ^ 2 * (1 + 8 * partialMixingSum Z μ B) / ((B : ℝ) * h ^ (2 * d) * δ₂ ^ 2)) := rfl

/-- Lower-boundedness of `nwTargetDenom h Ker Z μ '' D` when `Ker ≥ 0` and `0 ≤ h`. -/
theorem bddBelow_image_nwTargetDenom {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {h : ℝ} (hh : 0 ≤ h) {Ker : (Fin d → ℝ) → ℝ} (hKer : ∀ u, 0 ≤ Ker u)
    (Z : ℕ → Ω → (Fin d → ℝ) × ℝ) (μ : Measure Ω) (D : Set (Fin d → ℝ)) :
    BddBelow (nwTargetDenom h Ker Z μ '' D) :=
  ⟨0, by rintro _ ⟨x, _, rfl⟩; exact integral_nonneg fun ω ↦ rescaledKernel_nonneg hKer hh _⟩

/-- Upper-boundedness of `(fun x ↦ |nwSmoothedTarget h Ker ψ Z μ x|) '' D` when
`0 < sInf (nwTargetDenom h Ker Z μ '' D)`, `D.Nonempty`, `0 ≤ h`, `0 ≤ Ker ≤ K_sup`, and
`ψ(Y_1)` is `μ`-integrable. -/
theorem bddAbove_image_abs_nwSmoothedTarget {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {D : Set (Fin d → ℝ)} (hD_ne : D.Nonempty)
    {h K_sup : ℝ} (hh : 0 ≤ h) {Ker : (Fin d → ℝ) → ℝ}
    (hKer_nn : ∀ u, 0 ≤ Ker u) (hKer_meas : Measurable Ker) (hKer_sup : ∀ u, Ker u ≤ K_sup)
    {ψ : ℝ → ℝ} {Z : ℕ → Ω → (Fin d → ℝ) × ℝ} (hZ1 : Measurable (Z 1))
    {μ : Measure Ω} (hψ_int : Integrable (fun ω ↦ ψ (Z 1 ω).2) μ)
    (hb_pos : 0 < sInf (nwTargetDenom h Ker Z μ '' D)) :
    BddAbove ((fun x ↦ |nwSmoothedTarget h Ker ψ Z μ x|) '' D) := by
  let _ := hD_ne
  set b_h : ℝ := sInf (nwTargetDenom h Ker Z μ '' D)
  have hbdd_below := bddBelow_image_nwTargetDenom hh hKer_nn Z μ D
  refine ⟨((h ^ d)⁻¹ * max 0 K_sup * ∫ ω, |ψ (Z 1 ω).2| ∂μ) / b_h, ?_⟩
  rintro _ ⟨x, hxD, rfl⟩
  have hfx_ge : b_h ≤ nwTargetDenom h Ker Z μ x := csInf_le hbdd_below ⟨x, hxD, rfl⟩
  have hfx_pos : 0 < nwTargetDenom h Ker Z μ x := hb_pos.trans_le hfx_ge
  have hint := integrable_psi_mul_rescaledKernel hh hKer_nn hKer_meas hKer_sup hZ1 hψ_int x
  have hgx_le : |nwTargetNum h Ker ψ Z μ x| ≤
      (h ^ d)⁻¹ * max 0 K_sup * ∫ ω, |ψ (Z 1 ω).2| ∂μ := by
    rw [nwTargetNum_apply]
    have hnorm := norm_integral_le_integral_norm
      (μ := μ) (fun ω ↦ ψ (Z 1 ω).2 * rescaledKernel Ker h (x - (Z 1 ω).1))
    simp only [Real.norm_eq_abs] at hnorm
    refine (hnorm.trans (integral_mono hint.abs (hψ_int.abs.const_mul _) fun ω ↦ ?_)).trans_eq
      (integral_const_mul _ _)
    rw [abs_mul, abs_of_nonneg (rescaledKernel_nonneg hKer_nn hh _), mul_comm]
    exact mul_le_mul_of_nonneg_right
      (rescaledKernel_le (fun u ↦ (hKer_sup u).trans (le_max_right 0 K_sup)) hh _) (abs_nonneg _)
  dsimp only
  rw [nwSmoothedTarget_apply, abs_div, abs_of_pos hfx_pos]
  exact (div_le_div_of_nonneg_right hgx_le hfx_pos.le).trans
    (div_le_div_of_nonneg_left
      (mul_nonneg (mul_nonneg (inv_nonneg.mpr (pow_nonneg hh d)) (le_max_left 0 K_sup))
        (integral_nonneg fun _ ↦ abs_nonneg _)) hb_pos hfx_ge)

private lemma abs_div_sub_div_le {a A b F δ₁ δ₂ : ℝ}
    (ha : |a - A| ≤ δ₁) (hb : |b - F| ≤ δ₂) (hδ₂F : δ₂ < F) :
    |a / b - A / F| ≤ (δ₁ + |A / F| * δ₂) / (F - δ₂) := by
  have hδ₁_nn : 0 ≤ δ₁ := (abs_nonneg _).trans ha
  have hδ₂_nn : 0 ≤ δ₂ := (abs_nonneg _).trans hb
  have hF_pos : 0 < F := hδ₂_nn.trans_lt hδ₂F
  have hb_ge : F - δ₂ ≤ b := by linarith [(abs_le.mp hb).1]
  have hb_pos : 0 < b := (sub_pos.mpr hδ₂F).trans_le hb_ge
  have hid : a / b - A / F = ((a - A) + (A / F) * (F - b)) / b := by
    field_simp [hb_pos.ne', hF_pos.ne']; ring
  have hnum : |(a - A) + (A / F) * (F - b)| ≤ δ₁ + |A / F| * δ₂ :=
    (abs_add_le _ _).trans <| add_le_add ha <| by
      rw [abs_mul, abs_sub_comm F b]; exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  rw [hid, abs_div, abs_of_pos hb_pos]
  exact (div_le_div_of_nonneg_right hnum hb_pos.le).trans
    (div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hδ₂F) hb_ge)

/-- Uniform non-asymptotic Rio concentration bound for the Median-of-Means Nadaraya–Watson
estimator on a nonempty compact domain `D ⊆ (Fin d → ℝ)` under $\alpha$-mixing and adversarial
corruption of at most `n_o` blocks. -/
theorem measureReal_momNadarayaWatson_sub_gt_le_rio
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d K B n_o : ℕ} [NeZero d] [NeZero K] (hB : 1 ≤ B)
    {D : Set (Fin d → ℝ)} (hD_comp : IsCompact D) (hD_ne : D.Nonempty)
    {h K_sup L_Ker : ℝ} (hh : 0 < h) {Ker : (Fin d → ℝ) → ℝ}
    (hKer : IsLipschitzSmoothingKernel Ker K_sup L_Ker)
    {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ)
    {Z Z_corr : ℕ → Ω → (Fin d → ℝ) × ℝ}
    (hψ_int : Integrable (fun ω ↦ ψ (Z 1 ω).2) μ)
    (hZ_meas : ∀ t, Measurable (Z t)) (hZ_id : ∀ t, IdentDistrib (Z t) (Z 0) μ μ)
    (hcorr : IsBlockCorruptedAtMost K B n_o Z Z_corr)
    {δ₁ δ₂ η₁ M : ℝ}
    (hb_pos : 0 < sInf (nwTargetDenom h Ker Z μ '' D))
    (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (hδ₂_lt : δ₂ < sInf (nwTargetDenom h Ker Z μ '' D))
    (hη₁ : 0 < η₁) (hM : 0 ≤ M)
    (hΔ₁ : 0 < 1 / 2 - (n_o : ℝ) / (K : ℝ) - nwEps1 B D h K_sup L_Ker ψ Z μ δ₁ η₁ M)
    (hΔ₂ : 0 < 1 / 2 - (n_o : ℝ) / (K : ℝ) - nwEps2 B D h K_sup L_Ker Z μ δ₂)
    {q : ℕ} (hq1 : 1 < q)
    (hqK : (q : ℝ) ≤ (2 / 7 : ℝ) * (K : ℝ) *
      min (1 / 2 - (n_o : ℝ) / (K : ℝ) - nwEps1 B D h K_sup L_Ker ψ Z μ δ₁ η₁ M)
        (1 / 2 - (n_o : ℝ) / (K : ℝ) - nwEps2 B D h K_sup L_Ker Z μ δ₂)) :
    let b_h : ℝ := sInf (nwTargetDenom h Ker Z μ '' D)
    let M_h : ℝ := sSup ((fun x ↦ |nwSmoothedTarget h Ker ψ Z μ x|) '' D)
    let Δ₁ : ℝ := 1 / 2 - (n_o : ℝ) / (K : ℝ) - nwEps1 B D h K_sup L_Ker ψ Z μ δ₁ η₁ M
    let Δ₂ : ℝ := 1 / 2 - (n_o : ℝ) / (K : ℝ) - nwEps2 B D h K_sup L_Ker Z μ δ₂
    μ.real {ω | ENNReal.ofReal ((δ₁ + M_h * δ₂) / (b_h - δ₂)) <
        ⨆ x ∈ D, ENNReal.ofReal
          |momNadarayaWatson K B h Ker ψ Z_corr x ω - nwSmoothedTarget h Ker ψ Z μ x|} ≤
      rioBound K q Δ₁ (natProcessAlphaMixing Z μ (q * B)) +
        rioBound K q Δ₂ (natProcessAlphaMixing Z μ (q * B)) := by
  intro b_h M_h Δ₁ Δ₂
  have hK_sup_pos : 0 < K_sup := hKer.sup_pos
  have hL_Ker_pos : 0 < L_Ker := hKer.lip_pos
  have hD_tb : TotallyBounded D := hD_comp.totallyBounded
  have hbdd_denom := bddBelow_image_nwTargetDenom hh.le hKer.nonneg Z μ D
  have hbdd_target := bddAbove_image_abs_nwSmoothedTarget hD_ne hh.le hKer.nonneg
    hKer.measurable hKer.le_sup (hZ_meas 1) hψ_int hb_pos
  have hψ0_int : Integrable (fun ω ↦ ψ (Z 0 ω).2) μ :=
    ((hZ_id 1).comp (hψ_meas.comp measurable_snd)).integrable_iff.mp hψ_int
  have hψ_abs_eq : ∫ ω, |ψ (Z 0 ω).2| ∂μ = ∫ ω, |ψ (Z 1 ω).2| ∂μ :=
    ((hZ_id 1).comp (continuous_abs.measurable.comp (hψ_meas.comp measurable_snd))).integral_eq.symm
  let φ₁ (x : Fin d → ℝ) (p : (Fin d → ℝ) × ℝ) : ℝ := ψ p.2 * rescaledKernel Ker h (x - p.1)
  let φ₂ (x : Fin d → ℝ) (p : (Fin d → ℝ) × ℝ) : ℝ := rescaledKernel Ker h (x - p.1)
  let C₁ : Set (((Fin d → ℝ) × ℝ) → ℝ) := φ₁ '' D
  let C₂ : Set (((Fin d → ℝ) × ℝ) → ℝ) := φ₂ '' D
  have hφ₁_meas : ∀ x, Measurable (φ₁ x) := fun x ↦ (hψ_meas.comp measurable_snd).mul
    ((measurable_rescaledKernel hKer.measurable h).comp (measurable_const.sub measurable_fst))
  have hφ₂_meas : ∀ x, Measurable (φ₂ x) := fun x ↦
    (measurable_rescaledKernel hKer.measurable h).comp (measurable_const.sub measurable_fst)
  have hφ₁_int : ∀ x, Integrable (fun ω ↦ φ₁ x (Z 0 ω)) μ := fun x ↦
    integrable_psi_mul_rescaledKernel hh.le hKer.nonneg hKer.measurable hKer.le_sup
      (hZ_meas 0) hψ0_int x
  have hφ₂_bd : ∀ x p, |φ₂ x p| ≤ (h ^ d)⁻¹ * K_sup := fun x p ↦
    (abs_of_nonneg (rescaledKernel_nonneg hKer.nonneg hh.le _)).trans_le
      (rescaledKernel_le hKer.le_sup hh.le _)
  have hφ₂_int : ∀ x, Integrable (fun ω ↦ φ₂ x (Z 0 ω)) μ := fun x ↦
    Integrable.of_bound ((hφ₂_meas x).comp (hZ_meas 0)).aestronglyMeasurable ((h ^ d)⁻¹ * K_sup)
      (Eventually.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hφ₂_bd x (Z 0 ω))
  let Λ₁ (p : (Fin d → ℝ) × ℝ) : ℝ := (L_Ker / h ^ (d + 1)) * |ψ p.2|
  have hΛ₁_meas : Measurable Λ₁ :=
    measurable_const.mul (continuous_abs.measurable.comp (hψ_meas.comp measurable_snd))
  have hΛ₁_nn : ∀ p, 0 ≤ Λ₁ p := fun p ↦ by dsimp [Λ₁]; positivity
  have hΛ₁_int : Integrable (fun ω ↦ Λ₁ (Z 0 ω)) μ := hψ0_int.abs.const_mul _
  have hlip₂ : ∀ x ∈ D, ∀ x' ∈ D, ∀ p, |φ₂ x p - φ₂ x' p| ≤ dist x x' * (L_Ker / h ^ (d + 1)) := by
    intro x _ x' _ p; dsimp only [φ₂]; rw [dist_eq_norm, mul_comm]
    have h1 := abs_rescaledKernel_sub_le hKer.abs_sub_le hh (x - p.1) (x' - p.1)
    rwa [show (x - p.1) - (x' - p.1) = x - x' by abel] at h1
  have hlip₁ : ∀ x ∈ D, ∀ x' ∈ D, ∀ p, |φ₁ x p - φ₁ x' p| ≤ dist x x' * Λ₁ p := by
    intro x hx x' hx' p; dsimp only [φ₁, Λ₁]; rw [← mul_sub, abs_mul, mul_comm |ψ p.2|]
    exact (mul_le_mul_of_nonneg_right (hlip₂ x hx x' hx' p) (abs_nonneg _)).trans_eq (by ring)
  have hS₁ :=
    satisfiesSeparabilityCond_of_lipschitz hD_tb (fun x _ ↦ hφ₁_int x) hΛ₁_nn hΛ₁_int hlip₁
  have hS₂ := satisfiesSeparabilityCond_of_lipschitz hD_tb (fun x _ ↦ hφ₂_int x)
    (fun _ ↦ by positivity) (integrable_const _) hlip₂
  have hblock₁ : ∀ l < K,
      μ.real {ω | ENNReal.ofReal δ₁ ≤ blockSupDiscrepancy B Z μ C₁ l ω} ≤
        nwEps1 B D h K_sup L_Ker ψ Z μ δ₁ η₁ M := fun l _ ↦ by
    have hcov := measureReal_blockSupDiscrepancy_ge_le_coveringNumber hD_tb hB hZ_meas hZ_id
      (fun x _ ↦ hφ₁_int x) hΛ₁_meas hΛ₁_nn hΛ₁_int hlip₁ l hδ₁ hη₁
    have hpt_bd : ∀ x : Fin d → ℝ,
        μ.real {ω | δ₁ / 2 ≤ |centeredBlockMean B Z μ (φ₁ x) l ω|} ≤
          16 * M ^ 2 * (1 + 8 * partialMixingSum Z μ B) / ((B : ℝ) * δ₁ ^ 2) +
            8 * (∫ ω, max (0 : ℝ) ((h ^ d)⁻¹ * K_sup * |ψ (Z 1 ω).2| - M) ∂μ) / δ₁ := fun x ↦ by
      have htrunc := measureReal_centeredBlockMean_trunc_ge_le hZ_meas hZ_id hB (hφ₁_meas x)
        (hφ₁_int x) hM l (half_pos hδ₁)
      let env (p : (Fin d → ℝ) × ℝ) : ℝ := max (0 : ℝ) ((h ^ d)⁻¹ * K_sup * |ψ p.2| - M)
      have henv_meas : Measurable env := measurable_const.max
        ((measurable_const.mul
          (continuous_abs.measurable.comp (hψ_meas.comp measurable_snd))).sub measurable_const)
      have hpos_int : ∫ ω, max (0 : ℝ) (|φ₁ x (Z 0 ω)| - M) ∂μ ≤ ∫ ω, env (Z 1 ω) ∂μ := by
        have henv_eq : ∫ ω, env (Z 0 ω) ∂μ = ∫ ω, env (Z 1 ω) ∂μ :=
          ((hZ_id 1).comp henv_meas).integral_eq.symm
        rw [← henv_eq]
        refine integral_mono
          ((hφ₁_int x).abs.mono' ((measurable_const.max (((continuous_abs.measurable.comp
            (hφ₁_meas x)).comp (hZ_meas 0)).sub measurable_const)).aestronglyMeasurable)
            (Eventually.of_forall fun ω ↦ by
              rw [Real.norm_of_nonneg (le_max_left 0 _)]
              exact max_le (abs_nonneg _) (sub_le_self _ hM)))
          ((hψ0_int.abs.const_mul ((h ^ d)⁻¹ * K_sup)).mono'
            (henv_meas.comp (hZ_meas 0)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
              dsimp only [env]; rw [Real.norm_of_nonneg (le_max_left 0 _)]
              exact max_le (by positivity) (sub_le_self _ hM)))
          fun ω ↦ max_le_max le_rfl (sub_le_sub_right ?_ M)
        dsimp only [φ₁]
        rw [abs_mul, abs_of_nonneg (rescaledKernel_nonneg hKer.nonneg hh.le _), mul_comm]
        exact mul_le_mul_of_nonneg_right (rescaledKernel_le hKer.le_sup hh.le _) (abs_nonneg _)
      refine (htrunc.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpos_int (by norm_num)) (by positivity)))).trans_eq ?_
      dsimp only [env]; field_simp [hδ₁.ne']; ring
    have hsup_le := csSup_le (hD_ne.image _) (by rintro _ ⟨x, _, rfl⟩; exact hpt_bd x)
    have hrem_eq : 4 * η₁ * (∫ ω, Λ₁ (Z 0 ω) ∂μ) / δ₁ =
        4 * η₁ * L_Ker * (∫ ω, |ψ (Z 1 ω).2| ∂μ) / (h ^ (d + 1) * δ₁) := by
      dsimp only [Λ₁]; rw [integral_const_mul, hψ_abs_eq]; field_simp [hh.ne', hδ₁.ne']
    rw [nwEps1_apply]
    exact hcov.trans (add_le_add (mul_le_mul_of_nonneg_left hsup_le (Nat.cast_nonneg _)) hrem_eq.le)
  have hblock₂ : ∀ l < K,
      μ.real {ω | ENNReal.ofReal δ₂ ≤ blockSupDiscrepancy B Z μ C₂ l ω} ≤
        nwEps2 B D h K_sup L_Ker Z μ δ₂ := fun l _ ↦ by
    set η₂ : ℝ := δ₂ * h ^ (d + 1) / (8 * L_Ker)
    have hrem₂ : 4 * (L_Ker / h ^ (d + 1)) * η₂ < δ₂ := by
      have : 4 * (L_Ker / h ^ (d + 1)) * η₂ = δ₂ / 2 := by
        dsimp only [η₂]; field_simp [hh.ne', hL_Ker_pos.ne']; ring
      linarith
    have hcov := measureReal_blockSupDiscrepancy_ge_le_coveringNumber_const hD_tb hB
      (fun x _ ↦ hφ₂_int x) (by positivity) hlip₂ l hδ₂ (by positivity : 0 < η₂) hrem₂
    have hsup_le :
        sSup ((fun x ↦ μ.real {ω | δ₂ / 2 ≤ |centeredBlockMean B Z μ (φ₂ x) l ω|}) '' D) ≤
          4 * K_sup ^ 2 * (1 + 8 * partialMixingSum Z μ B) / ((B : ℝ) * h ^ (2 * d) * δ₂ ^ 2) :=
      csSup_le (hD_ne.image _) <| by
        rintro _ ⟨x, _, rfl⟩
        refine (measureReal_centeredBlockMean_bounded_ge_le hZ_meas hZ_id hB (hφ₂_meas x)
          (hφ₂_bd x) l (half_pos hδ₂)).trans_eq ?_
        field_simp [hh.ne', hδ₂.ne']; rw [← pow_mul, mul_comm d 2]; ring
    rw [nwEps2_apply]
    exact hcov.trans (mul_le_mul_of_nonneg_left hsup_le (Nat.cast_nonneg _))
  let hat_μ (f : ((Fin d → ℝ) × ℝ) → ℝ) (ω : Ω) : ℝ :=
    lowerSampleMedian (fun l : Fin K ↦ corruptedBlockMean B Z Z_corr μ f l.1 ω)
  have hrio₁ := measureReal_iSup_corrupted_median_ge_le_rio (δ := δ₁) hB hZ_meas
    (by rintro _ ⟨x, _, rfl⟩; exact hφ₁_meas x) hS₁ hblock₁ hcorr (hat_μ := hat_μ)
    (fun _ _ _ ↦ isSampleMedian_lowerSampleMedian _) hΔ₁ hq1
    (hqK.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)))
  have hrio₂ := measureReal_iSup_corrupted_median_ge_le_rio (δ := δ₂) hB hZ_meas
    (by rintro _ ⟨x, _, rfl⟩; exact hφ₂_meas x) hS₂ hblock₂ hcorr (hat_μ := hat_μ)
    (fun _ _ _ ↦ isSampleMedian_lowerSampleMedian _) hΔ₂ hq1
    (hqK.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)))
  have hmed_eq₁ : ∀ x ω, hat_μ (φ₁ x) ω = momNWNum K B h Ker ψ Z_corr x ω -
      nwTargetNum h Ker ψ Z μ x := fun x ω ↦ by
    have hcoord : (fun l : Fin K ↦ corruptedBlockMean B Z Z_corr μ (φ₁ x) l.1 ω) =
        fun l : Fin K ↦ nwBlockNum B h Ker ψ Z_corr l.1 x ω - nwTargetNum h Ker ψ Z μ x := by
      ext l; rw [corruptedBlockMean_apply, nwBlockNum_apply,
        nwTargetNum_eq_index_zero hKer.measurable hψ_meas (hZ_id 1) x]
    dsimp only [hat_μ]; rw [hcoord, lowerSampleMedian_sub_const, momNWNum_apply]
  have hmed_eq₂ : ∀ x ω, hat_μ (φ₂ x) ω = momNWDenom K B h Ker Z_corr x ω -
      nwTargetDenom h Ker Z μ x := fun x ω ↦ by
    have hcoord : (fun l : Fin K ↦ corruptedBlockMean B Z Z_corr μ (φ₂ x) l.1 ω) =
        fun l : Fin K ↦ nwBlockDenom B h Ker Z_corr l.1 x ω - nwTargetDenom h Ker Z μ x := by
      ext l; rw [corruptedBlockMean_apply, nwBlockDenom_apply,
        nwTargetDenom_eq_index_zero hKer.measurable (hZ_id 1) x]
    dsimp only [hat_μ]; rw [hcoord, lowerSampleMedian_sub_const, momNWDenom_apply]
  let E₁ : Set Ω := {ω | ENNReal.ofReal δ₁ ≤ ⨆ f ∈ C₁, ENNReal.ofReal |hat_μ f ω|}
  let E₂ : Set Ω := {ω | ENNReal.ofReal δ₂ ≤ ⨆ f ∈ C₂, ENNReal.ofReal |hat_μ f ω|}
  have hincl : {ω | ENNReal.ofReal ((δ₁ + M_h * δ₂) / (b_h - δ₂)) <
      ⨆ x ∈ D, ENNReal.ofReal
        |momNadarayaWatson K B h Ker ψ Z_corr x ω - nwSmoothedTarget h Ker ψ Z μ x|} ⊆
      E₁ ∪ E₂ := by
    intro ω hω; by_contra hnot; rw [Set.mem_union, not_or] at hnot
    refine (iSup₂_le fun x hxD ↦ ENNReal.ofReal_le_ofReal ?_).not_gt hω
    have hx₁ : |momNWNum K B h Ker ψ Z_corr x ω - nwTargetNum h Ker ψ Z μ x| ≤ δ₁ := by
      rw [← hmed_eq₁ x ω]
      have hmem₁ : φ₁ x ∈ C₁ := ⟨x, hxD, rfl⟩
      have hlt₁ : (⨆ f ∈ C₁, ENNReal.ofReal |hat_μ f ω|) < ENNReal.ofReal δ₁ := not_le.mp hnot.1
      have hle₁ : ENNReal.ofReal |hat_μ (φ₁ x) ω| ≤ ⨆ f ∈ C₁, ENNReal.ofReal |hat_μ f ω| :=
        le_iSup₂_of_le (φ₁ x) hmem₁ le_rfl
      exact ((ENNReal.ofReal_lt_ofReal_iff hδ₁).mp (hle₁.trans_lt hlt₁)).le
    have hx₂ : |momNWDenom K B h Ker Z_corr x ω - nwTargetDenom h Ker Z μ x| ≤ δ₂ := by
      rw [← hmed_eq₂ x ω]
      have hmem₂ : φ₂ x ∈ C₂ := ⟨x, hxD, rfl⟩
      have hlt₂ : (⨆ f ∈ C₂, ENNReal.ofReal |hat_μ f ω|) < ENNReal.ofReal δ₂ := not_le.mp hnot.2
      have hle₂ : ENNReal.ofReal |hat_μ (φ₂ x) ω| ≤ ⨆ f ∈ C₂, ENNReal.ofReal |hat_μ f ω| :=
        le_iSup₂_of_le (φ₂ x) hmem₂ le_rfl
      exact ((ENNReal.ofReal_lt_ofReal_iff hδ₂).mp (hle₂.trans_lt hlt₂)).le
    have hfx_ge : b_h ≤ nwTargetDenom h Ker Z μ x := csInf_le hbdd_denom ⟨x, hxD, rfl⟩
    have hmx_le : |nwSmoothedTarget h Ker ψ Z μ x| ≤ M_h := le_csSup hbdd_target ⟨x, hxD, rfl⟩
    have hM_nn : 0 ≤ M_h := (abs_nonneg _).trans hmx_le
    rw [momNadarayaWatson_apply, nwSmoothedTarget_apply]
    refine (abs_div_sub_div_le hx₁ hx₂ (hδ₂_lt.trans_le hfx_ge)).trans ?_
    rw [← nwSmoothedTarget_apply]
    exact (div_le_div_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hmx_le hδ₂.le))
      (sub_pos.mpr (hδ₂_lt.trans_le hfx_ge)).le).trans
      (div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hδ₂_lt) (sub_le_sub_right hfx_ge δ₂))
  exact (measureReal_mono hincl).trans ((measureReal_union_le E₁ E₂).trans (add_le_add hrio₁ hrio₂))

/-- Pointwise bias bound for `nwSmoothedTarget` when `Ker` is supported in `{‖u‖ ≤ 1}`,
`0 < nwTargetDenom`, and `|m u - m x| ≤ ω_m` for `‖u - x‖ ≤ h`. -/
theorem abs_nwSmoothedTarget_sub_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {Ker : (Fin d → ℝ) → ℝ} {K_sup h ω_m : ℝ}
    (hKer_supp : ∀ u, 1 < ‖u‖ → Ker u = 0)
    (hKer_nn : ∀ u, 0 ≤ Ker u) (hKer_meas : Measurable Ker) (hKer_sup : ∀ u, Ker u ≤ K_sup)
    (hh : 0 < h) {ψ : ℝ → ℝ} {Z : ℕ → Ω → (Fin d → ℝ) × ℝ}
    (hZ1 : Measurable (Z 1)) (hψ_int : Integrable (fun ω ↦ ψ (Z 1 ω).2) μ)
    {x : Fin d → ℝ} (hf_pos : 0 < nwTargetDenom h Ker Z μ x)
    {m : (Fin d → ℝ) → ℝ}
    (hm : IsRegressionVersion (fun ω ↦ (Z 1 ω).1) (fun ω ↦ ψ (Z 1 ω).2) μ m)
    (hosc : ∀ u, ‖u - x‖ ≤ h → |m u - m x| ≤ ω_m) :
    |nwSmoothedTarget h Ker ψ Z μ x - m x| ≤ ω_m := by
  obtain ⟨hmw_int, hnum_eq⟩ :=
    nwTargetNum_eq_integral_regression hh.le hKer_nn hKer_meas hKer_sup hZ1 hψ_int hm x
  let w (ω : Ω) : ℝ := rescaledKernel Ker h (x - (Z 1 ω).1)
  have hw_nn : ∀ ω, 0 ≤ w ω := fun ω ↦ rescaledKernel_nonneg hKer_nn hh.le _
  have hw_int : Integrable w μ := Integrable.of_bound
    ((measurable_rescaledKernel hKer_meas h).comp
      (measurable_const.sub (measurable_fst.comp hZ1))).aestronglyMeasurable
    ((h ^ d)⁻¹ * max 0 K_sup) (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (hw_nn ω)]
      exact rescaledKernel_le (fun u ↦ (hKer_sup u).trans (le_max_right 0 K_sup)) hh.le _)
  have hdiff_eq : nwTargetNum h Ker ψ Z μ x - m x * nwTargetDenom h Ker Z μ x =
      ∫ ω, (m ((Z 1 ω).1) - m x) * w ω ∂μ := by
    rw [hnum_eq, nwTargetDenom_apply, ← integral_const_mul,
      ← integral_sub hmw_int (hw_int.const_mul (m x))]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp only [w]; ring)
  have hpt : ∀ ω, |(m ((Z 1 ω).1) - m x) * w ω| ≤ ω_m * w ω := fun ω ↦ by
    rw [abs_mul, abs_of_nonneg (hw_nn ω)]
    by_cases hle : ‖(Z 1 ω).1 - x‖ ≤ h
    · exact mul_le_mul_of_nonneg_right (hosc _ hle) (hw_nn ω)
    · push Not at hle
      have hw0 : w ω = 0 := by
        dsimp only [w]; rw [rescaledKernel_apply, hKer_supp (h⁻¹ • (x - (Z 1 ω).1)), mul_zero]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le), norm_sub_rev]
        exact (one_lt_inv_mul₀ hh).mpr hle
      rw [hw0, mul_zero, mul_zero]
  rw [nwSmoothedTarget_apply, div_sub' hf_pos.ne', abs_div, abs_of_pos hf_pos,
    div_le_iff₀ hf_pos, mul_comm (nwTargetDenom h Ker Z μ x) (m x), hdiff_eq, nwTargetDenom_apply]
  have hnorm := norm_integral_le_integral_norm (μ := μ) (fun ω ↦ (m ((Z 1 ω).1) - m x) * w ω)
  simp only [Real.norm_eq_abs] at hnorm
  have hsub_int : Integrable (fun ω ↦ (m ((Z 1 ω).1) - m x) * w ω) μ :=
    (hmw_int.sub (hw_int.const_mul (m x))).congr
      (ae_of_all _ fun ω ↦ by dsimp only [Pi.sub_apply, w]; ring)
  exact (hnorm.trans (integral_mono hsub_int.abs (hw_int.const_mul ω_m) hpt)).trans_eq
    (integral_const_mul _ _)

end ConcentrationAndBias

end Papers.arxiv_2610_15974
