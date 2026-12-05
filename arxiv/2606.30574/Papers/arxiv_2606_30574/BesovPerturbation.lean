module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sivaraman Balakrishnan, "The Fundamental
   Limits of Valid Transport Map Estimation", arXiv:2606.30574 (v1),
   https://arxiv.org/abs/2606.30574. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_30574.CubeBesovModel
public import Papers.arxiv_2606_30574.CubeSchwartz

import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.SchwartzSpace.LittlewoodPaley
import TauCeti.Analysis.Distribution.TemperedDistribution.Bernstein
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.LittlewoodPaley
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Besov Norm Bounds for Dyadic Perturbations and Assouad Hypercube Averaging

Formalization of the Besov norm bound `‖dyadicPerturb ψ₀ k σ‖_{B^s_{p',q}} ≲ 2^{sk}`
(`norm_toBesovSpaceCLM_dyadic_le`), Lipschitz witness sum (`lipschitzWith_dyadic_sum`), and
Assouad's hypercube averaging lemma (`assouad_hypercube_average`) used in Section 3.2 (Corollary 1)
of Balakrishnan (`arXiv:2606.30574v1`).

## Main declarations
* `Papers.«arxiv-2606.30574».dyadicPerturb`, `dyadicPerturb_def`, `dyadicPerturb_apply`
* `Papers.«arxiv-2606.30574».norm_toBesovSpaceCLM_dyadic_le`
* `Papers.«arxiv-2606.30574».tsupport_dyadicPerturb_subset`
* `Papers.«arxiv-2606.30574».lipschitzWith_dyadic_sum`
* `Papers.«arxiv-2606.30574».assouad_hypercube_average`
-/

public section

noncomputable section

open Filter FourierTransform InformationTheory MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal InnerProductSpace Laplacian LineDeriv NNReal RealInnerProductSpace
open scoped SchwartzMap Topology

namespace Papers.arxiv_2606_30574

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev SR (d : ℕ) := 𝓢(Euc d, ℝ)
private abbrev SC (d : ℕ) := 𝓢(Euc d, ℂ)

section BesovDyadicPerturbation

/-- Dyadic linear combination `∑ a, σ a • u(2^k (x - gridCorner d k a))` supported in
`(0, 1)^d`. -/
def dyadicPerturb {d : ℕ} (u : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (hu : HasCompactSupport (u : EuclideanSpace ℝ (Fin d) → ℝ)) (k : ℕ)
    (σ : (Fin d → Fin (2 ^ k)) → ℝ) : 𝓢(EuclideanSpace ℝ (Fin d), ℝ) :=
  ∑ a : Fin d → Fin (2 ^ k),
    σ a • schwartzRescale u hu (by positivity : (2 : ℝ) ^ k ≠ 0) (gridCorner d k a)

/-- Definitional unfolding of `dyadicPerturb`. -/
theorem dyadicPerturb_def {d : ℕ} (u : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (hu : HasCompactSupport (u : EuclideanSpace ℝ (Fin d) → ℝ)) (k : ℕ)
    (σ : (Fin d → Fin (2 ^ k)) → ℝ) : dyadicPerturb u hu k σ =
      ∑ a : Fin d → Fin (2 ^ k),
        σ a • schwartzRescale u hu (by positivity : (2 : ℝ) ^ k ≠ 0) (gridCorner d k a) := by
  rfl

/-- Pointwise evaluation of `dyadicPerturb`. -/
@[simp]
theorem dyadicPerturb_apply {d : ℕ} (u : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (hu : HasCompactSupport (u : EuclideanSpace ℝ (Fin d) → ℝ)) (k : ℕ)
    (σ : (Fin d → Fin (2 ^ k)) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    dyadicPerturb u hu k σ x =
      ∑ a : Fin d → Fin (2 ^ k), σ a * u ((2 : ℝ) ^ k • (x - gridCorner d k a)) := by
  simp [dyadicPerturb, schwartzRescale_apply]

private theorem toTemperedDistribution_toLp {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : SC d) :
    MeasureTheory.Lp.toTemperedDistribution (f.toLp p (volume : Measure _)) =
      SchwartzMap.toTemperedDistributionCLM _ ℂ volume f := by
  ext g; rw [Lp.toTemperedDistribution_apply]; change _ = ∫ x, g x • f x
  exact integral_congr_ae (by filter_upwards [f.coeFn_toLp p volume] with x hx; rw [hx])

private theorem lp_eq_of_toTemperedDistribution_eq {d : ℕ} {p' : ℝ≥0∞} [Fact (1 ≤ p')]
    {u v : Lp ℂ p' (volume : Measure (Euc d))}
    (h : Lp.toTemperedDistribution u = Lp.toTemperedDistribution v) : u = v :=
  sub_eq_zero.mp <| LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
    simp [Lp.toTemperedDistributionCLM_apply, h]

private theorem iterate_lineDerivOp_sum {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) (N : ℕ) (s : Finset ι) (f : ι → 𝓢(E, ℝ)) :
    (∂_{v})^[N] (∑ i ∈ s, f i) = ∑ i ∈ s, (∂_{v})^[N] (f i) := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [Function.iterate_succ_apply', ih, LineDeriv.lineDerivOp_sum]

private theorem iterate_lineDerivOp_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) (N : ℕ) (c : ℝ) (f : 𝓢(E, ℝ)) : (∂_{v})^[N] (c • f) = c • (∂_{v})^[N] f := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [Function.iterate_succ_apply', ih, LineDerivSMul.lineDerivOp_smul]

private theorem iterate_laplacian_sum {d : ℕ} {ι : Type*} (m : ℕ) (s : Finset ι)
    (f : ι → SR d) : (Δ^[m] (∑ i ∈ s, f i) : SR d) = ∑ i ∈ s, Δ^[m] (f i) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply', ih, ← SchwartzMap.laplacianCLM_eq ℝ, map_sum]

private theorem iterate_laplacian_smul {d : ℕ} (m : ℕ) (c : ℝ) (f : SR d) :
    (Δ^[m] (c • f) : SR d) = c • Δ^[m] f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply', ih, ← SchwartzMap.laplacianCLM_eq ℝ, map_smul]

private theorem toTemperedDistribution_iterate_lineDerivOp {d : ℕ} (v : Euc d) (N : ℕ)
    (f : SC d) : SchwartzMap.toTemperedDistributionCLM _ ℂ volume ((∂_{v})^[N] f) =
      (∂_{v})^[N] (SchwartzMap.toTemperedDistributionCLM _ ℂ volume f) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [Function.iterate_succ_apply']
    rw [← TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq, ih]

private theorem littlewoodPaleyBlock_iterate_lineDerivOp_comm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (φ : ContDiffBump (0 : E)) (j N : ℕ) (v : E) (u : 𝓢'(E, ℂ)) :
    TemperedDistribution.littlewoodPaleyBlock ℂ φ j ((∂_{v})^[N] u) =
      (∂_{v})^[N] (TemperedDistribution.littlewoodPaleyBlock ℂ φ j u) := by
  have hg : Function.HasTemperateGrowth (fun x : E ↦ (inner ℝ x v : ℂ)) := by
    rw [show (fun x : E ↦ (inner ℝ x v : ℂ)) = ⇑(Complex.ofRealCLM.comp (innerSL ℝ v)) by
      ext x; simp [real_inner_comm]]
    exact (Complex.ofRealCLM.comp (innerSL ℝ v)).hasTemperateGrowth
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [Function.iterate_succ_apply', TemperedDistribution.lineDeriv_eq_fourierMultiplierCLM,
      map_smul, TemperedDistribution.littlewoodPaleyBlock_fourierMultiplierCLM_comm φ hg]
    rw [ih]

private theorem iteratedLineDerivOp_const_eq {E V : Type*} [LineDeriv V E E]
    (v : V) (N : ℕ) (u : E) :
    LineDeriv.iteratedLineDerivOp (fun _ : Fin N ↦ v) u = (∂_{v})^[N] u := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [LineDeriv.iteratedLineDerivOp_succ_left, Function.iterate_succ_apply',
      show (Fin.tail fun _ : Fin (N + 1) ↦ v) = fun _ : Fin N ↦ v from rfl, ih]

private theorem fourier_iterate_laplacian_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (m : ℕ) (w : 𝓢(E, ℂ)) (ξ : E) :
    𝓕 (Δ^[m] w) ξ = ((-(2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) ^ m • 𝓕 w ξ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', SchwartzMap.fourier_laplacian_apply, ih, Complex.real_smul,
      smul_eq_mul, smul_eq_mul, ← mul_assoc, ← pow_succ']

private def laplacianInvMultiplier (d k₀ : ℕ) (ξ : Euc d) : ℂ :=
  (((-(2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) ^ k₀)⁻¹

private theorem contDiffOn_laplacianInvMultiplier (d k₀ : ℕ) :
    ContDiffOn ℝ (↑(⊤ : ℕ∞)) (laplacianInvMultiplier d k₀) {0}ᶜ :=
  ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_norm_sq ℝ))).pow
    k₀).contDiffOn.inv fun _ hξ ↦ pow_ne_zero k₀ <| Complex.ofReal_ne_zero.mpr <|
      mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 (mul_ne_zero two_ne_zero Real.pi_ne_zero)))
        (pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ))

private theorem norm_besov_dyadic_low_block_le {d : ℕ} (hd : 1 ≤ d) (φ : ContDiffBump (0 : Euc d))
    (s : ℝ) (p' : ℝ≥0∞) [Fact (1 ≤ p')] (hp' : p' ≠ ⊤) (η : SR d)
    (hη_cpt : HasCompactSupport (η : Euc d → ℝ))
    (hη_supp : tsupport (η : Euc d → ℝ) ⊆ interior (unitCube d)) (k₀ : ℕ) :
    let e₀ : Euc d := PiLp.single 2 ⟨0, hd⟩ 1
    let ψ₀ : SR d := (∂_{e₀})^[2 * k₀] η
    let hψ₀_cpt := hasCompactSupport_iterate_lineDerivOp e₀ η hη_cpt (2 * k₀)
    ∃ C_low : ℝ, 0 ≤ C_low ∧ ∀ (k j : ℕ) (σ : (Fin d → Fin (2 ^ k)) → ℝ), (∀ a, |σ a| ≤ 1) →
      ‖(SchwartzMap.toBesovSpaceCLM ℂ φ s p' 1
          (toComplex (dyadicPerturb ψ₀ hψ₀_cpt k σ))).block j‖ ≤
        C_low * ((2 : ℝ) ^ j / (2 : ℝ) ^ k) ^ (2 * k₀) := by
  intro e₀ ψ₀ hψ₀_cpt
  obtain ⟨C_lp, hC_lp⟩ :=
    TemperedDistribution.exists_littlewoodPaleyBlock_eq_and_norm_le (E := Euc d) (F := ℂ) φ
  let C_lp' := max C_lp 0; have hC_lp' : 0 ≤ C_lp' := le_max_right _ _
  obtain ⟨C_B, hC_B, hBern⟩ :=
    TauCeti.exists_iteratedLineDerivOp_eq_and_norm_le_of_isVanishingOn_fourier
      (E := Euc d) (F := ℂ) (p := p') (q := p') le_rfl
  let C_low : ℝ := C_B ^ (2 * k₀ + 1) * φ.rOut ^ (2 * k₀) * C_lp' * ‖(toComplex η).toLp p' volume‖
  refine ⟨C_low, mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hC_B _)
    (pow_nonneg φ.rOut_pos.le _)) hC_lp') (norm_nonneg _), fun k j σ hσ ↦ ?_⟩
  let r_k : ℝ := (2 : ℝ) ^ k; have hr_k : 0 < r_k := by positivity
  let f_k := dyadicPerturb ψ₀ hψ₀_cpt k σ; let g_k := dyadicPerturb η hη_cpt k σ
  have hfk_eq : f_k = ((r_k ^ (2 * k₀))⁻¹) • (∂_{e₀})^[2 * k₀] g_k := by
    dsimp [f_k, g_k, dyadicPerturb]; rw [iterate_lineDerivOp_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [iterate_lineDerivOp_smul, iterate_lineDerivOp_schwartzRescale η hη_cpt hr_k.ne'
      (gridCorner d k a) e₀ (2 * k₀) hψ₀_cpt, smul_smul, smul_smul,
      mul_right_comm ((r_k ^ (2 * k₀))⁻¹) (σ a), inv_mul_cancel₀ (pow_ne_zero _ hr_k.ne'), one_mul]
  let G_lp : Lp ℂ p' volume := (toComplex g_k).toLp p' volume
  have hG_norm : ‖G_lp‖ ≤ 1 * ‖(toComplex η).toLp p' volume‖ := by
    simpa [G_lp, g_k, dyadicPerturb] using
      norm_toLp_sum_disjoint_schwartzRescale p' hp' η hη_cpt hη_supp σ zero_le_one hσ
  obtain ⟨w_j, hw_j_eq, hw_j_norm⟩ := hC_lp (p := p') j G_lp
  have hw_van := TemperedDistribution.isVanishingOn_fourier_littlewoodPaleyBlock
    φ j (Lp.toTemperedDistribution G_lp)
  rw [hw_j_eq] at hw_van
  obtain ⟨v_j, hv_j_eq, hv_j_norm⟩ :=
    hBern (2 * k₀) (fun _ ↦ e₀) (mul_pos (by positivity) φ.rOut_pos) w_j hw_van
  have hprod_e0 : (∏ _i : Fin (2 * k₀), ‖e₀‖) = 1 := by simp [e₀, PiLp.norm_single]
  rw [hprod_e0, sub_self, mul_zero, add_zero, Real.rpow_natCast, mul_one] at hv_j_norm
  have hblock_eq : (SchwartzMap.toBesovSpaceCLM ℂ φ s p' 1 (toComplex f_k)).block j =
      (((r_k ^ (2 * k₀))⁻¹ : ℝ) : ℂ) • v_j := by
    refine lp_eq_of_toTemperedDistribution_eq ?_
    rw [SchwartzMap.coe_block_toBesovSpaceCLM,
      ← TemperedDistribution.littlewoodPaleyBlock_toTemperedDistributionCLM_eq,
      show toComplex f_k = (((r_k ^ (2 * k₀))⁻¹ : ℝ) : ℂ) • (∂_{e₀})^[2 * k₀] (toComplex g_k) by
        rw [hfk_eq, toComplex_smul, toComplex_iterate_lineDerivOp],
      map_smul, map_smul, toTemperedDistribution_iterate_lineDerivOp,
      littlewoodPaleyBlock_iterate_lineDerivOp_comm, ← toTemperedDistribution_toLp p', hw_j_eq,
      ← iteratedLineDerivOp_const_eq e₀ (2 * k₀), hv_j_eq, Lp.toTemperedDistribution_smul]
  rw [hblock_eq, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hr_k.le _))]
  calc (r_k ^ (2 * k₀))⁻¹ * ‖v_j‖
      ≤ (r_k ^ (2 * k₀))⁻¹ * (C_B ^ (2 * k₀ + 1) * ((2 : ℝ) ^ j * φ.rOut) ^ (2 * k₀) *
          (C_lp' * (1 * ‖(toComplex η).toLp p' volume‖))) :=
        mul_le_mul_of_nonneg_left (hv_j_norm.trans (mul_le_mul_of_nonneg_left
          (hw_j_norm.trans (mul_le_mul (le_max_left _ _) hG_norm (norm_nonneg _) hC_lp'))
          (mul_nonneg (pow_nonneg hC_B _)
            (pow_nonneg (mul_nonneg (by positivity) φ.rOut_pos.le) _))))
          (inv_nonneg.mpr (pow_nonneg hr_k.le _))
    _ = C_low * ((2 : ℝ) ^ j / r_k) ^ (2 * k₀) := by
        dsimp [C_low]; rw [mul_pow, div_pow, div_eq_mul_inv]; ring

private theorem norm_besov_dyadic_high_block_le {d : ℕ} (hd : 1 ≤ d) (φ : ContDiffBump (0 : Euc d))
    (s : ℝ) (p' : ℝ≥0∞) [Fact (1 ≤ p')] (hp' : p' ≠ ⊤) (η : SR d)
    (hη_cpt : HasCompactSupport (η : Euc d → ℝ))
    (hη_supp : tsupport (η : Euc d → ℝ) ⊆ interior (unitCube d))
    (k₀ k m : ℕ) (σ : (Fin d → Fin (2 ^ k)) → ℝ) (hσ : ∀ a, |σ a| ≤ 1) :
    let e₀ : Euc d := PiLp.single 2 ⟨0, hd⟩ 1
    let ψ₀ : SR d := (∂_{e₀})^[2 * k₀] η
    let hψ₀_cpt := hasCompactSupport_iterate_lineDerivOp e₀ η hη_cpt (2 * k₀)
    let σ₁ := φ.littlewoodPaleyPiece (contDiffOn_laplacianInvMultiplier d k₀) (1 : ℤ)
    ‖(SchwartzMap.toBesovSpaceCLM ℂ φ s p' 1
        (toComplex (dyadicPerturb ψ₀ hψ₀_cpt k σ))).block (m + (k + 1))‖ ≤
      (((2 : ℝ) ^ m) ^ (2 * k₀))⁻¹ * (∫ y, ‖FourierTransformInv.fourierInv (σ₁ : _ → ℂ) y‖) *
        ‖(toComplex (Δ^[k₀] ψ₀)).toLp p' volume‖ := by
  intro e₀ ψ₀ hψ₀_cpt σ₁
  let j : ℕ := m + (k + 1); let r_k : ℝ := (2 : ℝ) ^ k; let r_mk : ℝ := (2 : ℝ) ^ (m + k)
  have hr_k : 0 < r_k := by positivity
  have hr_mk : 0 < r_mk := by positivity
  let f_k := dyadicPerturb ψ₀ hψ₀_cpt k σ
  let σ_j := φ.littlewoodPaleyPiece (contDiffOn_laplacianInvMultiplier d k₀) (j : ℤ)
  have hΔ_cpt := hasCompactSupport_iterate_laplacian ψ₀ hψ₀_cpt k₀
  have hΔ_supp : tsupport ((Δ^[k₀] ψ₀ : SR d) : _ → ℝ) ⊆ interior (unitCube d) :=
    (tsupport_iterate_laplacian_subset ψ₀ k₀).trans
      ((tsupport_iterate_lineDerivOp_subset e₀ η (2 * k₀)).trans hη_supp)
  have hlap_fk : Δ^[k₀] f_k = r_k ^ (2 * k₀) • dyadicPerturb (Δ^[k₀] ψ₀) hΔ_cpt k σ := by
    dsimp [f_k, dyadicPerturb]; rw [iterate_laplacian_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [iterate_laplacian_smul, iterate_laplacian_schwartzRescale ψ₀ hψ₀_cpt hr_k.ne'
      (gridCorner d k a) k₀, smul_smul, mul_comm (σ a), ← smul_smul]
  have hmult_eq : SchwartzMap.fourierMultiplierCLM ℂ
      (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) (toComplex f_k) =
      SchwartzMap.fourierMultiplierCLM ℂ (σ_j : _ → ℂ) (toComplex (Δ^[k₀] f_k)) := by
    rw [SchwartzMap.fourierMultiplierCLM_apply, SchwartzMap.fourierMultiplierCLM_apply]; congr 1
    ext ξ; rw [SchwartzMap.smulLeftCLM_apply_apply
        (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley j),
      SchwartzMap.smulLeftCLM_apply_apply σ_j.hasTemperateGrowth]
    have hinhom :=
      congr_fun (ContDiffBump.inhomogeneousLittlewoodPaley_of_ne_zero φ (by omega : j ≠ 0)) ξ
    by_cases hξ : ξ = 0
    · subst hξ
      have hlp0 : φ.littlewoodPaley (j : ℤ) 0 = 0 := φ.littlewoodPaley_eq_zero_of_norm_le
        <| by simpa using mul_nonneg (by positivity) φ.rIn_pos.le
      rw [hinhom, ContDiffBump.littlewoodPaleyPiece_apply, hlp0]; simp
    · have hden_ne : (((-(2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) ^ k₀) ≠ 0 := pow_ne_zero k₀ <|
        Complex.ofReal_ne_zero.mpr <| mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2
          (mul_ne_zero two_ne_zero Real.pi_ne_zero))) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ))
      rw [hinhom, toComplex_iterate_laplacian, fourier_iterate_laplacian_apply,
        ContDiffBump.littlewoodPaleyPiece_apply, Complex.real_smul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul]
      dsimp [laplacianInvMultiplier]
      rw [mul_assoc, ← mul_assoc _ _ (𝓕 (toComplex f_k) ξ), inv_mul_cancel₀ hden_ne, one_mul]
  let Δ_lp : Lp ℂ p' volume := (toComplex (Δ^[k₀] f_k)).toLp p' volume
  have hΔ_lp_norm : ‖Δ_lp‖ ≤ r_k ^ (2 * k₀) * ‖(toComplex (Δ^[k₀] ψ₀)).toLp p' volume‖ := by
    have heq_lp : Δ_lp = ((r_k ^ (2 * k₀) : ℝ) : ℂ) •
        (toComplex (dyadicPerturb (Δ^[k₀] ψ₀) hΔ_cpt k σ)).toLp p' volume := by
      refine lp_eq_of_toTemperedDistribution_eq ?_
      rw [Lp.toTemperedDistribution_smul, toTemperedDistribution_toLp, toTemperedDistribution_toLp,
        hlap_fk, toComplex_smul, map_smul]
    rw [heq_lp, norm_smul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hr_k.le _)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr_k.le _)
    simpa [dyadicPerturb] using
      norm_toLp_sum_disjoint_schwartzRescale p' hp' (Δ^[k₀] ψ₀) hΔ_cpt hΔ_supp σ zero_le_one hσ
  obtain ⟨g_j, hg_j_eq, hg_j_norm⟩ :=
    TemperedDistribution.exists_fourierMultiplierCLM_eq_and_norm_le σ_j Δ_lp
  have hblock_eq_g : (SchwartzMap.toBesovSpaceCLM ℂ φ s p' 1 (toComplex f_k)).block j = g_j := by
    refine lp_eq_of_toTemperedDistribution_eq ?_
    rw [SchwartzMap.coe_block_toBesovSpaceCLM, hmult_eq,
      ← TemperedDistribution.fourierMultiplierCLM_toTemperedDistributionCLM_eq
        σ_j.hasTemperateGrowth, ← toTemperedDistribution_toLp p', hg_j_eq]
  have hσ_scale :
      ∀ ξ, (σ_j : _ → ℂ) ξ = (((r_mk ^ (2 * k₀))⁻¹ : ℝ) : ℂ) • (σ₁ : _ → ℂ) (r_mk⁻¹ • ξ) := by
    intro ξ
    have hlp_sc : φ.littlewoodPaley (j : ℤ) ξ = φ.littlewoodPaley (1 : ℤ) (r_mk⁻¹ • ξ) := by
      rw [← congr_fun (ContDiffBump.inhomogeneousLittlewoodPaley_of_ne_zero φ (by omega : j ≠ 0)) ξ,
        show j = (m + k) + 1 by omega,
        ContDiffBump.inhomogeneousLittlewoodPaley_succ_apply_eq_one_apply φ (m + k) ξ,
        congr_fun (ContDiffBump.inhomogeneousLittlewoodPaley_of_ne_zero φ one_ne_zero) _]; rfl
    have hm_sc : laplacianInvMultiplier d k₀ ξ =
        (((r_mk ^ (2 * k₀))⁻¹ : ℝ) : ℂ) * laplacianInvMultiplier d k₀ (r_mk⁻¹ • ξ) := by
      dsimp [laplacianInvMultiplier]
      have hden : ((-(2 * Real.pi) ^ 2 * ‖r_mk⁻¹ • ξ‖ ^ 2 : ℝ) : ℂ) ^ k₀ =
          (((r_mk ^ (2 * k₀))⁻¹ : ℝ) : ℂ) * ((-(2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) ^ k₀ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr_mk).le, mul_pow, ← Complex.ofReal_pow,
          ← Complex.ofReal_pow, ← Complex.ofReal_mul]; congr 1
        rw [mul_pow, mul_pow, ← pow_mul, mul_comm 2 k₀, inv_pow]; ring
      rw [hden, mul_inv, ← mul_assoc, ← Complex.ofReal_inv, inv_inv, Complex.ofReal_inv,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (pow_ne_zero _ hr_mk.ne')), one_mul]
    simp only [σ_j, σ₁, ContDiffBump.littlewoodPaleyPiece_apply, hlp_sc, Complex.real_smul,
      smul_eq_mul, hm_sc]; ring
  have hint_σ : ∫ y, ‖FourierTransformInv.fourierInv (σ_j : _ → ℂ) y‖ =
      (r_mk ^ (2 * k₀))⁻¹ * ∫ y, ‖FourierTransformInv.fourierInv (σ₁ : _ → ℂ) y‖ := by
    have hinv : ∀ y, FourierTransformInv.fourierInv (σ_j : _ → ℂ) y =
        (((r_mk ^ (2 * k₀))⁻¹ : ℝ) : ℂ) •
          FourierTransformInv.fourierInv (fun ξ ↦ (σ₁ : _ → ℂ) (r_mk⁻¹ • ξ)) y := fun y ↦ by
      rw [Real.fourierInv_eq, Real.fourierInv_eq, ← integral_smul]
      exact integral_congr_ae (ae_of_all _ fun ξ ↦ by dsimp only; rw [hσ_scale ξ, smul_comm])
    simp_rw [hinv, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hr_mk.le _)), integral_const_mul,
      TauCeti.integral_norm_fourierInv_comp_smul (σ₁ : _ → ℂ) (inv_ne_zero hr_mk.ne')]
  have hpow_cancel : (r_mk ^ (2 * k₀))⁻¹ * r_k ^ (2 * k₀) = (((2 : ℝ) ^ m) ^ (2 * k₀))⁻¹ := by
    dsimp [r_mk, r_k]; rw [pow_add, mul_pow, mul_inv, mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ (by positivity)), mul_one]
  rw [hblock_eq_g]
  calc ‖g_j‖ ≤ (∫ y, ‖FourierTransformInv.fourierInv (σ_j : _ → ℂ) y‖) * ‖Δ_lp‖ := hg_j_norm
    _ ≤ ((r_mk ^ (2 * k₀))⁻¹ * ∫ y, ‖FourierTransformInv.fourierInv (σ₁ : _ → ℂ) y‖) *
          (r_k ^ (2 * k₀) * ‖(toComplex (Δ^[k₀] ψ₀)).toLp p' volume‖) := by
        rw [hint_σ]; exact mul_le_mul_of_nonneg_left hΔ_lp_norm (by positivity)
    _ = (((2 : ℝ) ^ m) ^ (2 * k₀))⁻¹ * (∫ y, ‖FourierTransformInv.fourierInv (σ₁ : _ → ℂ) y‖) *
          ‖(toComplex (Δ^[k₀] ψ₀)).toLp p' volume‖ := by rw [← hpow_cancel]; ring

/-- Besov norm growth bound `‖dyadicPerturb ψ₀ k σ‖_{B^s_{p',q}} ≤ C_bes * 2^{s k}` for
coefficients `|σ a| ≤ 1`. -/
theorem norm_toBesovSpaceCLM_dyadic_le {d : ℕ} (hd : 1 ≤ d)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    {s : ℝ} (hs : 0 ≤ s) (p' q : ℝ≥0∞) [Fact (1 ≤ p')] [Fact (1 ≤ q)] (hp' : p' ≠ ⊤)
    (η : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (hη_cpt : HasCompactSupport (η : EuclideanSpace ℝ (Fin d) → ℝ))
    (hη_supp : tsupport (η : EuclideanSpace ℝ (Fin d) → ℝ) ⊆ interior (unitCube d)) :
    let e₀ : EuclideanSpace ℝ (Fin d) := PiLp.single 2 ⟨0, hd⟩ 1
    let k₀ : ℕ := Nat.ceil s + 1
    let ψ₀ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ) := (∂_{e₀})^[2 * k₀] η
    ∃ C_bes : ℝ, 0 ≤ C_bes ∧ ∀ (k : ℕ) (σ : (Fin d → Fin (2 ^ k)) → ℝ), (∀ a, |σ a| ≤ 1) →
      ‖SchwartzMap.toBesovSpaceCLM ℂ φ s p' q (toComplex (dyadicPerturb ψ₀
        (hasCompactSupport_iterate_lineDerivOp e₀ η hη_cpt (2 * k₀)) k σ))‖ ≤
        C_bes * (2 : ℝ) ^ (s * (k : ℝ)) := by
  intro e₀ k₀ ψ₀
  have hψ₀_cpt := hasCompactSupport_iterate_lineDerivOp e₀ η hη_cpt (2 * k₀)
  have hk₀_ge1 : 1 ≤ k₀ := by omega
  have hs_le_k₀ : s ≤ (k₀ : ℝ) := (Nat.le_ceil s).trans (by exact_mod_cast Nat.le_succ _)
  have hk1_r : (1 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk₀_ge1
  let σ₁ := φ.littlewoodPaleyPiece (contDiffOn_laplacianInvMultiplier d k₀) (1 : ℤ)
  let C_high₁ : ℝ := ∫ y, ‖FourierTransformInv.fourierInv (σ₁ : _ → ℂ) y‖
  have hC_high₁ : 0 ≤ C_high₁ := integral_nonneg fun _ ↦ norm_nonneg _
  obtain ⟨C_low, hC_low, hlow⟩ := norm_besov_dyadic_low_block_le hd φ s p' hp' η hη_cpt hη_supp k₀
  let C_high : ℝ := (2 : ℝ) ^ s * C_high₁ * ‖(toComplex (Δ^[k₀] ψ₀)).toLp p' volume‖
  have hC_high : 0 ≤ C_high := by positivity
  refine ⟨2 * C_low + 2 * C_high, by positivity, fun k σ hσ ↦ ?_⟩
  let u := SchwartzMap.toBesovSpaceCLM ℂ φ s p' 1 (toComplex (dyadicPerturb ψ₀ hψ₀_cpt k σ))
  have hu_incl :
      ‖SchwartzMap.toBesovSpaceCLM ℂ φ s p' q
          (toComplex (dyadicPerturb ψ₀ hψ₀_cpt k σ))‖ ≤ ‖u‖ := by
    let uq := TauCeti.BesovSpace.inclusion ℂ φ p' le_rfl (Fact.out : (1 : ℝ≥0∞) ≤ q) u
    have heq : uq = SchwartzMap.toBesovSpaceCLM ℂ φ s p' q
        (toComplex (dyadicPerturb ψ₀ hψ₀_cpt k σ)) :=
      TauCeti.BesovSpace.ext <| by rw [TauCeti.BesovSpace.toDistr_inclusion,
        SchwartzMap.toDistr_toBesovSpaceCLM, SchwartzMap.toDistr_toBesovSpaceCLM]
    rw [← heq]; exact TauCeti.BesovSpace.norm_inclusion_le le_rfl Fact.out u
  have hu_norm : ‖u‖ = ∑' j : ℕ, (2 : ℝ) ^ (s * (j : ℝ)) * ‖u.block j‖ := by
    rw [TauCeti.BesovSpace.norm_eq_tsum_rpow (by norm_num : (1 : ℝ≥0∞) ≠ ⊤)]
    simp [ENNReal.toReal_one]
  have hu_summ : Summable fun j : ℕ ↦ (2 : ℝ) ^ (s * (j : ℝ)) * ‖u.block j‖ := by
    refine ((lp.memℓp u.weightedBlocks).summable
      (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)).congr fun j ↦ ?_
    rw [ENNReal.toReal_one, Real.rpow_one, TauCeti.BesovSpace.weightedBlocks_apply, norm_smul,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg zero_le_two _)]
  have hlow_sum : ∑ j ∈ Finset.range (k + 1), (2 : ℝ) ^ (s * (j : ℝ)) * ‖u.block j‖ ≤
      2 * C_low * (2 : ℝ) ^ (s * (k : ℝ)) := by
    have hterm : ∀ j ∈ Finset.range (k + 1), (2 : ℝ) ^ (s * (j : ℝ)) * ‖u.block j‖ ≤
        C_low * (2 : ℝ) ^ (s * (k : ℝ)) * (2⁻¹ : ℝ) ^ (k - j) := fun j hj ↦ by
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hdiv : (2 : ℝ) ^ j / (2 : ℝ) ^ k = (2⁻¹ : ℝ) ^ (k - j) := by
        rw [show (2 : ℝ) ^ k = (2 : ℝ) ^ j * (2 : ℝ) ^ (k - j) by
          rw [← pow_add, Nat.add_sub_of_le hjk], ← mul_one ((2 : ℝ) ^ j), mul_assoc, one_mul,
          mul_div_mul_left _ _ (by positivity), one_div, inv_pow]
      have hpow : ((2 : ℝ) ^ j / (2 : ℝ) ^ k) ^ (2 * k₀) ≤ (2⁻¹ : ℝ) ^ (k - j) := by
        rw [hdiv, ← pow_mul, mul_comm (k - j)]
        exact pow_le_pow_of_le_one (by positivity) (by norm_num)
          (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) hk₀_ge1))
      have h2s : (2 : ℝ) ^ (s * (j : ℝ)) ≤ (2 : ℝ) ^ (s * (k : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hjk) hs)
      calc (2 : ℝ) ^ (s * (j : ℝ)) * ‖u.block j‖
          ≤ (2 : ℝ) ^ (s * (k : ℝ)) * (C_low * (2⁻¹ : ℝ) ^ (k - j)) := mul_le_mul h2s
              ((hlow k j σ hσ).trans (mul_le_mul_of_nonneg_left hpow hC_low))
              (norm_nonneg _) (by positivity)
        _ = C_low * (2 : ℝ) ^ (s * (k : ℝ)) * (2⁻¹ : ℝ) ^ (k - j) := by ring
    calc ∑ j ∈ Finset.range (k + 1), (2 : ℝ) ^ (s * (j : ℝ)) * ‖u.block j‖
        ≤ ∑ j ∈ Finset.range (k + 1), C_low * (2 : ℝ) ^ (s * (k : ℝ)) * (2⁻¹ : ℝ) ^ (k - j) :=
          Finset.sum_le_sum hterm
      _ = C_low * (2 : ℝ) ^ (s * (k : ℝ)) * ∑ m ∈ Finset.range (k + 1), (2⁻¹ : ℝ) ^ m := by
          rw [← Finset.mul_sum, ← Finset.sum_range_reflect (fun m ↦ (2⁻¹ : ℝ) ^ m) (k + 1)]; rfl
      _ ≤ C_low * (2 : ℝ) ^ (s * (k : ℝ)) * 2 := mul_le_mul_of_nonneg_left
          (((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)).sum_le_tsum
            _ fun _ _ ↦ by positivity).trans_eq (by simpa [one_div] using tsum_geometric_two))
          (by positivity)
      _ = 2 * C_low * (2 : ℝ) ^ (s * (k : ℝ)) := by ring
  have hhigh_sum : ∑' m : ℕ, (2 : ℝ) ^ (s * ((m + (k + 1) : ℕ) : ℝ)) * ‖u.block (m + (k + 1))‖ ≤
      2 * C_high * (2 : ℝ) ^ (s * (k : ℝ)) := by
    have hterm : ∀ m : ℕ, (2 : ℝ) ^ (s * ((m + (k + 1) : ℕ) : ℝ)) * ‖u.block (m + (k + 1))‖ ≤
        C_high * (2 : ℝ) ^ (s * (k : ℝ)) * (2⁻¹ : ℝ) ^ m := fun m ↦ by
      have hblk := norm_besov_dyadic_high_block_le hd φ s p' hp' η hη_cpt hη_supp k₀ k m σ hσ
      have hsm : (2 : ℝ) ^ (s * (m : ℝ)) * (((2 : ℝ) ^ m) ^ (2 * k₀))⁻¹ ≤ (2⁻¹ : ℝ) ^ m := by
        rw [show (((2 : ℝ) ^ m) ^ (2 * k₀))⁻¹ = (2 : ℝ) ^ (-((2 * k₀ : ℕ) : ℝ) * (m : ℝ)) by
            rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
              ← Real.rpow_neg zero_le_two, mul_comm (m : ℝ), neg_mul],
          ← Real.rpow_add zero_lt_two, show (2⁻¹ : ℝ) ^ m = (2 : ℝ) ^ ((-1 : ℝ) * (m : ℝ)) by
            rw [← Real.rpow_natCast, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two,
              neg_one_mul]]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        push_cast; nlinarith [hs_le_k₀, hk1_r, Nat.cast_nonneg (α := ℝ) m]
      have h2sm : (2 : ℝ) ^ (s * ((m + (k + 1) : ℕ) : ℝ)) * (((2 : ℝ) ^ m) ^ (2 * k₀))⁻¹ ≤
          (2 : ℝ) ^ s * (2 : ℝ) ^ (s * (k : ℝ)) * (2⁻¹ : ℝ) ^ m := by
        rw [show (2 : ℝ) ^ (s * ((m + (k + 1) : ℕ) : ℝ)) =
            (2 : ℝ) ^ s * (2 : ℝ) ^ (s * (k : ℝ)) * (2 : ℝ) ^ (s * (m : ℝ)) by
          push_cast; rw [mul_add, mul_add, mul_one, Real.rpow_add zero_lt_two,
            Real.rpow_add zero_lt_two]; ring, mul_assoc]
        exact mul_le_mul_of_nonneg_left hsm (by positivity)
      calc (2 : ℝ) ^ (s * ((m + (k + 1) : ℕ) : ℝ)) * ‖u.block (m + (k + 1))‖
          ≤ (2 : ℝ) ^ (s * ((m + (k + 1) : ℕ) : ℝ)) *
              ((((2 : ℝ) ^ m) ^ (2 * k₀))⁻¹ * C_high₁ * ‖(toComplex (Δ^[k₀] ψ₀)).toLp p' volume‖) :=
            mul_le_mul_of_nonneg_left hblk (by positivity)
        _ ≤ ((2 : ℝ) ^ s * (2 : ℝ) ^ (s * (k : ℝ)) * (2⁻¹ : ℝ) ^ m) * C_high₁ *
              ‖(toComplex (Δ^[k₀] ψ₀)).toLp p' volume‖ := by
            rw [← mul_assoc, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h2sm hC_high₁) (norm_nonneg _)
        _ = C_high * (2 : ℝ) ^ (s * (k : ℝ)) * (2⁻¹ : ℝ) ^ m := by dsimp [C_high]; ring
    have hgs := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)).mul_left
      (C_high * (2 : ℝ) ^ (s * (k : ℝ)))
    calc ∑' m : ℕ, (2 : ℝ) ^ (s * ((m + (k + 1) : ℕ) : ℝ)) * ‖u.block (m + (k + 1))‖
        ≤ ∑' m : ℕ, C_high * (2 : ℝ) ^ (s * (k : ℝ)) * (2⁻¹ : ℝ) ^ m :=
          (hu_summ.comp_injective (add_left_injective (k + 1))).tsum_le_tsum hterm hgs
      _ = 2 * C_high * (2 : ℝ) ^ (s * (k : ℝ)) := by
          rw [tsum_mul_left, show (2⁻¹ : ℝ) = 1 / 2 from (one_div 2).symm, tsum_geometric_two]; ring
  calc ‖SchwartzMap.toBesovSpaceCLM ℂ φ s p' q (toComplex (dyadicPerturb ψ₀ hψ₀_cpt k σ))‖
      ≤ ‖u‖ := hu_incl
    _ = (∑ j ∈ Finset.range (k + 1), (2 : ℝ) ^ (s * (j : ℝ)) * ‖u.block j‖) +
          ∑' m : ℕ, (2 : ℝ) ^ (s * ((m + (k + 1) : ℕ) : ℝ)) * ‖u.block (m + (k + 1))‖ := by
        rw [hu_norm, (hu_summ.sum_add_tsum_nat_add (k + 1)).symm]
    _ ≤ 2 * C_low * (2 : ℝ) ^ (s * (k : ℝ)) + 2 * C_high * (2 : ℝ) ^ (s * (k : ℝ)) :=
        add_le_add hlow_sum hhigh_sum
    _ = (2 * C_low + 2 * C_high) * (2 : ℝ) ^ (s * (k : ℝ)) := by ring

/-- Support of `dyadicPerturb u hu k σ` stays inside the open unit cube `(0, 1)^d`. -/
theorem tsupport_dyadicPerturb_subset {d : ℕ} (u : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (hu : HasCompactSupport (u : EuclideanSpace ℝ (Fin d) → ℝ))
    (hu_supp : tsupport (u : EuclideanSpace ℝ (Fin d) → ℝ) ⊆ interior (unitCube d)) (k : ℕ)
    (σ : (Fin d → Fin (2 ^ k)) → ℝ) :
    tsupport (dyadicPerturb u hu k σ : EuclideanSpace ℝ (Fin d) → ℝ) ⊆ interior (unitCube d) := by
  have hK_closed : IsClosed (⋃ a : Fin d → Fin (2 ^ k),
      (fun y : Euc d ↦ (2 : ℝ) ^ k • (y - gridCorner d k a)) ⁻¹' tsupport (u : _ → ℝ)) :=
    isClosed_iUnion_of_finite fun a ↦ (isClosed_tsupport _).preimage
      ((continuous_id.sub continuous_const).const_smul ((2 : ℝ) ^ k))
  refine (closure_minimal (fun x hx ↦ ?_) hK_closed).trans (iUnion_subset fun a _ hx' ↦
    mem_interior_unitCube_of_smul_sub_mem a (hu_supp hx'))
  by_contra hnot; rw [mem_iUnion] at hnot; push Not at hnot; refine hx ?_
  rw [dyadicPerturb_apply]; exact Finset.sum_eq_zero fun a _ ↦ by
    have h0 : u ((2 : ℝ) ^ k • (x - gridCorner d k a)) = 0 :=
      image_eq_zero_of_notMem_tsupport (hnot a)
    rw [h0, mul_zero]

/-- Any signed dyadic combination `x ↦ (2^k)⁻¹ ∑ τ a * Φ₀(2^k (x - x_a))` with `|τ a| ≤ 1`
is `1`-Lipschitz whenever `Φ₀` is `1`-Lipschitz and supported in `(0, 1)^d`. -/
theorem lipschitzWith_dyadic_sum {d : ℕ} (Φ₀ : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (hΦ₀_supp : tsupport (Φ₀ : EuclideanSpace ℝ (Fin d) → ℝ) ⊆ interior (unitCube d))
    (hΦ₀_lip : LipschitzWith 1 (Φ₀ : EuclideanSpace ℝ (Fin d) → ℝ)) (k : ℕ)
    (τ : (Fin d → Fin (2 ^ k)) → ℝ) (hτ : ∀ a, |τ a| ≤ 1) :
    LipschitzWith 1 fun x : EuclideanSpace ℝ (Fin d) ↦
      ((2 : ℝ) ^ k)⁻¹ * ∑ a, τ a * Φ₀ ((2 : ℝ) ^ k • (x - gridCorner d k a)) := by
  have hr : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  let Φ_τ : Euc d → ℝ :=
    fun x ↦ ((2 : ℝ) ^ k)⁻¹ * ∑ a, τ a * Φ₀ ((2 : ℝ) ^ k • (x - gridCorner d k a))
  have hdiff : Differentiable ℝ Φ_τ := Differentiable.const_mul
    (Differentiable.fun_sum fun a _ ↦ (((Φ₀.smooth 1).differentiable one_ne_zero).comp
      ((differentiable_id.sub_const _).const_smul ((2 : ℝ) ^ k))).const_mul (τ a)) ((2 : ℝ) ^ k)⁻¹
  refine lipschitzWith_of_nnNorm_fderiv_le hdiff fun x ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
  by_cases hex :
      ∃ a₀ : Fin d → Fin (2 ^ k), (2 : ℝ) ^ k • (x - gridCorner d k a₀) ∈ interior (unitCube d)
  · obtain ⟨a₀, ha₀⟩ := hex
    have hV_open : IsOpen {y | (2 : ℝ) ^ k • (y - gridCorner d k a₀) ∈ interior (unitCube d)} :=
      isOpen_interior.preimage ((continuous_id.sub continuous_const).const_smul ((2 : ℝ) ^ k))
    have hEq : Φ_τ =ᶠ[nhds x]
        fun y ↦ ((2 : ℝ) ^ k)⁻¹ * (τ a₀ * Φ₀ ((2 : ℝ) ^ k • (y - gridCorner d k a₀))) := by
      filter_upwards [hV_open.mem_nhds ha₀] with y hy
      dsimp only [Φ_τ]; rw [dyadic_sum_eq_single_of_mem hΦ₀_supp τ y hy]
    have hlin :=
      ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const (gridCorner d k a₀)).const_smul ((2 : ℝ) ^ k)
    change HasFDerivAt (fun y : Euc d ↦ (2 : ℝ) ^ k • (y - gridCorner d k a₀)) _ x at hlin
    have h1 := ((Φ₀.differentiableAt.hasFDerivAt.comp x hlin).const_mul (τ a₀)).const_mul
      ((2 : ℝ) ^ k)⁻¹
    have hder : HasFDerivAt Φ_τ
        (τ a₀ • fderiv ℝ (Φ₀ : _ → ℝ) ((2 : ℝ) ^ k • (x - gridCorner d k a₀))) x := by
      refine hEq.hasFDerivAt_iff.mpr (h1.congr_fderiv ?_); ext v
      simp only [smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul, map_smul]
      field_simp [hr.ne']
    rw [hder.fderiv, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul (hτ a₀) (norm_fderiv_le_of_lipschitz ℝ hΦ₀_lip)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · have hU_open : IsOpen (⋂ a : Fin d → Fin (2 ^ k),
        ((fun y : Euc d ↦ (2 : ℝ) ^ k • (y - gridCorner d k a)) ⁻¹' tsupport (Φ₀ : _ → ℝ))ᶜ) :=
      isOpen_iInter_of_finite fun a ↦ ((isClosed_tsupport _).preimage
        ((continuous_id.sub continuous_const).const_smul ((2 : ℝ) ^ k))).isOpen_compl
    have hxU : x ∈ ⋂ a,
        ((fun y : Euc d ↦ (2 : ℝ) ^ k • (y - gridCorner d k a)) ⁻¹' tsupport (Φ₀ : _ → ℝ))ᶜ :=
      mem_iInter.mpr fun a ha ↦ hex ⟨a, hΦ₀_supp ha⟩
    have hEq : Φ_τ =ᶠ[nhds x] fun _ ↦ 0 := by
      filter_upwards [hU_open.mem_nhds hxU] with y hy; rw [mem_iInter] at hy
      have hsum : ∑ a : Fin d → Fin (2 ^ k),
          τ a * Φ₀ ((2 : ℝ) ^ k • (y - gridCorner d k a)) = 0 :=
        Finset.sum_eq_zero fun a _ ↦ by simp [image_eq_zero_of_notMem_tsupport (hy a)]
      simp [Φ_τ, hsum]
    rw [hEq.fderiv_eq]; simp

/-- Assouad hypercube averaging lemma using Bretagnolle–Huber KL bounds. -/
theorem assouad_hypercube_average {α I : Type*} [MeasurableSpace α] [Fintype I]
    [DecidableEq I] (μ : (I → Bool) → Measure α) (hprob : ∀ σ, IsProbabilityMeasure (μ σ))
    (S : (I → Bool) → I → Set α) (hS_meas : ∀ σ a, MeasurableSet (S σ a))
    (hS_flip : ∀ σ a, S (Function.update σ a (!σ a)) a = (S σ a)ᶜ) {K₀ : ℝ} (hK₀ : 0 ≤ K₀)
    (hkl : ∀ σ a, klDiv (μ (Function.update σ a (!σ a))) (μ σ) ≤ ENNReal.ofReal K₀) :
    ∃ σ₀ : I → Bool,
      (Fintype.card I : ℝ) * (4⁻¹ * Real.exp (-K₀)) ≤ ∑ a : I, (μ σ₀).real (S σ₀ a) := by
  have hpair : ∀ a : I, (Fintype.card (I → Bool) : ℝ) * (4⁻¹ * Real.exp (-K₀)) ≤
      ∑ σ : I → Bool, (μ σ).real (S σ a) := fun a ↦ by
    let flip : (I → Bool) → (I → Bool) := fun σ ↦ Function.update σ a (!σ a)
    have hflip_inv : Function.Involutive flip := fun σ ↦ by
      ext b; by_cases h : b = a <;> simp [flip, h]
    have hsum_flip : ∑ σ : I → Bool, (μ (flip σ)).real (S (flip σ) a) =
        ∑ σ : I → Bool, (μ σ).real (S σ a) :=
      Fintype.sum_bijective flip hflip_inv.bijective _ _ fun _ ↦ rfl
    have hpair_ge : ∀ σ : I → Bool,
        2⁻¹ * Real.exp (-K₀) ≤ (μ σ).real (S σ a) + (μ (flip σ)).real (S (flip σ) a) := fun σ ↦ by
      have := hprob σ; have := hprob (flip σ)
      have hkl_real : (klDiv (μ (flip σ)) (μ σ)).toReal ≤ K₀ :=
        (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hkl σ a)).trans_eq (ENNReal.toReal_ofReal hK₀)
      have hbh := half_mul_exp_neg_toReal_klDiv_le_measureReal_compl_add
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hkl σ a)) (hS_meas σ a)
      rw [hS_flip σ a, add_comm]
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hkl_real))
        (by positivity)).trans hbh
    have h2sum : (Fintype.card (I → Bool) : ℝ) * (2⁻¹ * Real.exp (-K₀)) ≤
        2 * ∑ σ : I → Bool, (μ σ).real (S σ a) :=
      calc (Fintype.card (I → Bool) : ℝ) * (2⁻¹ * Real.exp (-K₀))
          = ∑ _σ : I → Bool, (2⁻¹ * Real.exp (-K₀)) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ σ : I → Bool, ((μ σ).real (S σ a) + (μ (flip σ)).real (S (flip σ) a)) :=
            Finset.sum_le_sum fun σ _ ↦ hpair_ge σ
        _ = 2 * ∑ σ : I → Bool, (μ σ).real (S σ a) := by
            rw [Finset.sum_add_distrib, hsum_flip, two_mul]
    linarith
  have hsum_all : (Fintype.card (I → Bool) : ℝ) *
      ((Fintype.card I : ℝ) * (4⁻¹ * Real.exp (-K₀))) ≤
      ∑ σ : I → Bool, ∑ a : I, (μ σ).real (S σ a) := by
    rw [Finset.sum_comm]
    calc (Fintype.card (I → Bool) : ℝ) * ((Fintype.card I : ℝ) * (4⁻¹ * Real.exp (-K₀)))
        = ∑ _a : I, (Fintype.card (I → Bool) : ℝ) * (4⁻¹ * Real.exp (-K₀)) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ a : I, ∑ σ : I → Bool, (μ σ).real (S σ a) := Finset.sum_le_sum fun a _ ↦ hpair a
  by_contra hnot; push Not at hnot
  have hlt : ∑ σ : I → Bool, ∑ a : I, (μ σ).real (S σ a) <
      (Fintype.card (I → Bool) : ℝ) * ((Fintype.card I : ℝ) * (4⁻¹ * Real.exp (-K₀))) :=
    (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun σ _ ↦ hnot σ).trans_eq
      (by simp [Finset.sum_const, nsmul_eq_mul])
  linarith

end BesovDyadicPerturbation

end Papers.arxiv_2606_30574

end
