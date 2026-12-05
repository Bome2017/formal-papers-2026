module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim N. Demchenko, "Asymptotic properties
   of solutions to the characteristic problem for the ultrahyperbolic equation",
   arXiv:2605.05839, https://arxiv.org/abs/2605.05839. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_05839.CharProblemPairing
public import Papers.arxiv_2605_05839.CharCoordinates
public import Papers.arxiv_2605_05839.ConeGeometryAndPolar

import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Generalized Fourier Transform Supported on the Characteristic Cone

This module constructs the tempered distribution $U_{v_0} \in \mathcal{S}'(\mathbb{R}^{N+2},
\mathbb{C})$ corresponding to the $C(\mathbb{R}, L^2(\mathbb{R}^{N+1}))$ solution
`charProblemSol v₀` via the coordinate change $x_0 = t + s$, $y_0 = t - s$, and proves the
surface-measure representation formula of Section 3:
$\langle \widehat{U_{v_0}}, \varphi \rangle = \int_{\mathcal{C}} (a \varphi)(\xi, \eta)\,
dS_{\xi, \eta}$ for all $v_0 \in \mathcal{S}(\mathbb{R}^{N+1}, \mathbb{C})$ and $\varphi \in
\mathcal{S}(\mathbb{R}^{N+2}, \mathbb{C})$ when $d \ge 1$ and $n \ge 1$.

## Main declarations

- `Papers.arxiv_2605_05839.charSolTemperedDist`: tempered distribution on `Spacetime d n`
  associated with an $L^2(\mathbb{R}^{N+1})$ initial datum `v₀`.
- `Papers.arxiv_2605_05839.coneAmp_integrable_coneMeasure`: `coneMeasure`-integrability of
  `coneAmp v₀ * φ` for Schwartz `v₀` and `φ`.
- `Papers.arxiv_2605_05839.initFreqEquiv`, `Papers.arxiv_2605_05839.coneSliceEquiv`,
  `Papers.arxiv_2605_05839.measurePreserving_coneSliceEquiv`,
  `Papers.arxiv_2605_05839.inner_coneSliceEquiv_lorentz`: coordinate equivalences and
  Fourier-pairing identities linking $(t, s, \overline{x}, \overline{y})$ to cone slices.

## Source correspondence

- `char-asymp-engout.tex` (`arXiv:2605.05839`):
  - Section 3 (`\label{uhat}`, lines 268–326):
    `charSolTemperedDist`, `coneAmp_integrable_coneMeasure`, and cone-slice equivalences.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_05839

open Complex Filter Function InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal FourierTransform LineDeriv NNReal
  RealInnerProductSpace SchwartzMap Topology

/-! ### 1. Tempered distribution `charSolTemperedDist` -/

/-- Time-$t$ characteristic slice restriction on `𝓢(Spacetime d n, ℂ)` composed with the
split-to-characteristic equivalence `charToSpacetimeCLE`. -/
def sliceSpacetimeCLM (d n : ℕ) (t : ℝ) :
    𝓢(Spacetime d n, ℂ) →L[ℂ] 𝓢(InitSpace d n, ℂ) :=
  (sliceCharCLM d n t).comp (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (charToSpacetimeCLE d n))

@[simp]
theorem sliceSpacetimeCLM_apply {d n : ℕ} (t : ℝ) (Ψ : 𝓢(Spacetime d n, ℂ))
    (w : InitSpace d n) :
    sliceSpacetimeCLM d n t Ψ w = Ψ (charToSpacetime (mkChar t w)) := by
  simp [sliceSpacetimeCLM, sliceCharCLM_apply]

private theorem charToSpacetime_mkChar_norm_bound {d n : ℕ} (Ψ : 𝓢(Spacetime d n, ℂ))
    (K : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ (t : ℝ) (w : InitSpace d n),
        ‖Ψ (charToSpacetime (mkChar t w))‖ ≤
          M * ((1 + t ^ 2)⁻¹ * (1 + ‖w‖ ^ 2) ^ (-(K : ℝ)))) := by
  let Φ : 𝓢(CharSpacetime d n, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (charToSpacetimeCLE d n) Ψ
  let M : ℝ := ∑ j ∈ Finset.range (K + 2), ((K + 1).choose j : ℝ) *
    SchwartzMap.seminorm ℂ (2 * j) 0 Φ
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun j _ ↦ by positivity
  refine ⟨M, hM_nn, fun t w ↦ ?_⟩
  have ht_pos : 0 < 1 + t ^ 2 := by positivity
  have hw_pos : 0 < 1 + ‖w‖ ^ 2 := by positivity
  have h1 : (1 + t ^ 2) * (1 + ‖w‖ ^ 2) ^ K ≤ (1 + ‖mkChar t w‖ ^ 2) ^ (K + 1) := by
    have hnorm : ‖mkChar t w‖ ^ 2 = t ^ 2 + ‖w‖ ^ 2 := by
      rw [norm_sq_charSpacetime_eq, charT_mkChar, charSlice_mkChar]
    have ht_le : 1 + t ^ 2 ≤ 1 + ‖mkChar t w‖ ^ 2 := by rw [hnorm]; linarith [sq_nonneg ‖w‖]
    have hw_le : 1 + ‖w‖ ^ 2 ≤ 1 + ‖mkChar t w‖ ^ 2 := by rw [hnorm]; linarith [sq_nonneg t]
    calc (1 + t ^ 2) * (1 + ‖w‖ ^ 2) ^ K
        ≤ (1 + ‖mkChar t w‖ ^ 2) * (1 + ‖mkChar t w‖ ^ 2) ^ K :=
          mul_le_mul ht_le (pow_le_pow_left₀ hw_pos.le hw_le K) (by positivity) (by positivity)
      _ = (1 + ‖mkChar t w‖ ^ 2) ^ (K + 1) := by ring
  have h2 : (1 + ‖mkChar t w‖ ^ 2) ^ (K + 1) * ‖Φ (mkChar t w)‖ ≤ M := by
    calc (1 + ‖mkChar t w‖ ^ 2) ^ (K + 1) * ‖Φ (mkChar t w)‖
        = (‖mkChar t w‖ ^ 2 + 1) ^ (K + 1) * ‖Φ (mkChar t w)‖ := by ring_nf
      _ = ∑ j ∈ Finset.range (K + 2), ((K + 1).choose j : ℝ) *
            (‖mkChar t w‖ ^ (2 * j) * ‖Φ (mkChar t w)‖) := by
          rw [add_pow, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← pow_mul]; simp [one_pow]; ring
      _ ≤ M := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left
            (SchwartzMap.norm_pow_mul_le_seminorm ℂ Φ (2 * j) (mkChar t w))
            (Nat.cast_nonneg _)
  have h3 : (1 + t ^ 2) * (1 + ‖w‖ ^ 2) ^ K * ‖Φ (mkChar t w)‖ ≤ M :=
    (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans h2
  have hΦ : Φ (mkChar t w) = Ψ (charToSpacetime (mkChar t w)) := by
    simp [Φ, charToSpacetimeCLE_apply]
  rw [← hΦ]
  have hinv : ((1 + t ^ 2)⁻¹ * (1 + ‖w‖ ^ 2) ^ (-(K : ℝ))) =
      ((1 + t ^ 2) * (1 + ‖w‖ ^ 2) ^ K)⁻¹ := by
    rw [Real.rpow_neg hw_pos.le, Real.rpow_natCast, mul_inv]
  rw [hinv, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc ‖Φ (mkChar t w)‖ * ((1 + t ^ 2) * (1 + ‖w‖ ^ 2) ^ K)
      = (1 + t ^ 2) * (1 + ‖w‖ ^ 2) ^ K * ‖Φ (mkChar t w)‖ := by ring
    _ ≤ M := h3

private theorem continuous_charSol_pairing_t {d n : ℕ}
    (v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n))) (Ψ : 𝓢(Spacetime d n, ℂ)) :
    Continuous (fun t : ℝ ↦
      ∫ w : InitSpace d n, Ψ (charToSpacetime (mkChar t w)) * charProblemSol v₀ t w) := by
  let Φ : 𝓢(CharSpacetime d n, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (charToSpacetimeCLE d n) Ψ
  let conjOp := Complex.conjCLE.toContinuousLinearMap
  let F : ℝ → ℂ := fun t ↦
    ⟪((sliceCharCLM d n t Φ).postcompCLM conjOp).toLp 2, charProblemSol v₀ t⟫_ℂ
  have hF_eq : (fun t : ℝ ↦
      ∫ w : InitSpace d n, Ψ (charToSpacetime (mkChar t w)) * charProblemSol v₀ t w) = F := by
    ext t
    simp only [F, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [SchwartzMap.coeFn_toLp
      ((sliceCharCLM d n t Φ).postcompCLM conjOp) 2 (μ := volume)] with w hw
    have hw' : (((sliceCharCLM d n t Φ).postcompCLM conjOp).toLp 2
        (volume : Measure (InitSpace d n))) w =
        starRingEnd ℂ (Ψ (charToSpacetime (mkChar t w))) := by
      simpa [Φ, conjOp, sliceCharCLM_apply] using hw
    rw [hw', RCLike.inner_apply, Complex.conj_conj, mul_comm]
  rw [hF_eq]
  have h1 : Continuous (fun t : ℝ ↦ ((sliceCharCLM d n t Φ).postcompCLM conjOp).toLp 2) := by
    let L := SchwartzMap.postcompCLM (𝕜 := ℝ) (E := InitSpace d n) conjOp
    have hsub : (fun t : ℝ ↦ (L (sliceCharCLM d n t Φ)).toLp 2) =
        fun t ↦ (sliceCharCLM d n t (Φ.postcompCLM conjOp)).toLp 2 := by
      refine funext fun t ↦ congrArg
        (fun g : 𝓢(InitSpace d n, ℂ) ↦ g.toLp 2 (volume : Measure (InitSpace d n)))
        (SchwartzMap.ext fun w ↦ ?_)
      simp [L, sliceCharCLM_apply]
    rw [hsub]
    exact continuous_sliceCharCLM_toLp _
  exact h1.inner (continuous_charProblemSol v₀)

private theorem integrable_charSol_pairing_t {d n : ℕ}
    (v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n))) (Ψ : 𝓢(Spacetime d n, ℂ)) :
    Integrable (fun t : ℝ ↦
      ∫ w : InitSpace d n, Ψ (charToSpacetime (mkChar t w)) * charProblemSol v₀ t w) := by
  let K : ℕ := d + n + 2
  obtain ⟨M, hM_nn, hM⟩ := charToSpacetime_mkChar_norm_bound Ψ K
  let b : InitSpace d n → ℝ := fun w ↦ (1 + ‖w‖ ^ 2) ^ (-(K : ℝ))
  have hb_lp : MemLp b 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm (by fun_prop)]
    have hsq : (fun w : InitSpace d n ↦ ‖b w‖ ^ 2) =
        fun w ↦ (1 + ‖w‖ ^ 2) ^ (-(4 * (K : ℝ)) / 2) := by
      ext w
      have hpos : 0 < 1 + ‖w‖ ^ 2 := by positivity
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), ← Real.rpow_natCast,
        ← Real.rpow_mul hpos.le]
      congr 1; ring
    rw [hsq]
    refine integrable_rpow_neg_one_add_norm_sq ?_
    rw [finrank_euclideanSpace, Fintype.card_fin]
    push_cast [K]; linarith
  let bLp : Lp ℝ 2 (volume : Measure (InitSpace d n)) := hb_lp.toLp b
  have hconj_norm (f : 𝓢(InitSpace d n, ℂ)) :
      ‖((f.postcompCLM Complex.conjCLE.toContinuousLinearMap).toLp 2
        (volume : Measure (InitSpace d n)))‖ =
        ‖f.toLp 2 (volume : Measure (InitSpace d n))‖ := by
    have hsq : ∀ u : Lp ℂ 2 (volume : Measure (InitSpace d n)),
        ((‖u‖ : ℂ) ^ 2) = ⟪u, u⟫_ℂ := fun u ↦ (inner_self_eq_norm_sq_to_K u).symm
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.ofReal_inj,
      Complex.ofReal_pow, Complex.ofReal_pow, hsq, hsq _, L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [SchwartzMap.coeFn_toLp
      (f.postcompCLM Complex.conjCLE.toContinuousLinearMap) 2 (μ := volume),
      SchwartzMap.coeFn_toLp f 2 (μ := volume)] with w hw1 hw2
    have hw1' : ((f.postcompCLM Complex.conjCLE.toContinuousLinearMap).toLp 2
        (volume : Measure (InitSpace d n))) w = starRingEnd ℂ (f w) := hw1
    have hw2' : (f.toLp 2 (volume : Measure (InitSpace d n))) w = f w := hw2
    rw [RCLike.inner_apply, RCLike.inner_apply, hw1', hw2', Complex.conj_conj, mul_comm]
  have hb_int : ∀ t : ℝ, ‖∫ w : InitSpace d n,
      Ψ (charToSpacetime (mkChar t w)) * charProblemSol v₀ t w‖ ≤
      M * ‖bLp‖ * ‖v₀‖ * (1 + t ^ 2)⁻¹ := by
    intro t
    let sl : Lp ℂ 2 (volume : Measure (InitSpace d n)) := (sliceSpacetimeCLM d n t Ψ).toLp 2
    have hsl_norm : ‖sl‖ ≤ M * (1 + t ^ 2)⁻¹ * ‖bLp‖ := by
      have hae : ∀ᵐ w ∂(volume : Measure (InitSpace d n)),
          ‖sl w‖ ≤ ‖((M * (1 + t ^ 2)⁻¹) • bLp) w‖ := by
        filter_upwards [SchwartzMap.coeFn_toLp (sliceSpacetimeCLM d n t Ψ) 2 (μ := volume),
          hb_lp.coeFn_toLp, Lp.coeFn_smul (M * (1 + t ^ 2)⁻¹) bLp] with w hw1 hw2 hw3
        have hw1' : sl w = Ψ (charToSpacetime (mkChar t w)) := by
          simpa [sl, sliceSpacetimeCLM_apply] using hw1
        have hw2' : bLp w = b w := hw2
        rw [hw1', hw3, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity), hw2',
          Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
        exact (hM t w).trans_eq (by ring)
      have hle := Lp.norm_le_norm_of_ae_le hae
      rwa [norm_smul, Real.norm_of_nonneg (by positivity)] at hle
    have hint_eq : ∫ w : InitSpace d n,
          Ψ (charToSpacetime (mkChar t w)) * charProblemSol v₀ t w =
        ⟪((sliceSpacetimeCLM d n t Ψ).postcompCLM
          Complex.conjCLE.toContinuousLinearMap).toLp 2, charProblemSol v₀ t⟫_ℂ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [SchwartzMap.coeFn_toLp
        ((sliceSpacetimeCLM d n t Ψ).postcompCLM Complex.conjCLE.toContinuousLinearMap) 2
        (μ := volume)] with w hw
      have hw' : (((sliceSpacetimeCLM d n t Ψ).postcompCLM
          Complex.conjCLE.toContinuousLinearMap).toLp 2
          (volume : Measure (InitSpace d n))) w =
          starRingEnd ℂ (Ψ (charToSpacetime (mkChar t w))) := by
        simpa [sliceSpacetimeCLM_apply] using hw
      rw [hw', RCLike.inner_apply, Complex.conj_conj, mul_comm]
    calc ‖∫ w : InitSpace d n, Ψ (charToSpacetime (mkChar t w)) * charProblemSol v₀ t w‖
        ≤ ‖((sliceSpacetimeCLM d n t Ψ).postcompCLM
            Complex.conjCLE.toContinuousLinearMap).toLp 2 (μ := volume)‖ *
            ‖charProblemSol v₀ t‖ := by
          rw [hint_eq]; exact norm_inner_le_norm _ _
      _ = ‖sl‖ * ‖v₀‖ := by rw [hconj_norm (sliceSpacetimeCLM d n t Ψ), norm_charProblemSol]
      _ ≤ (M * (1 + t ^ 2)⁻¹ * ‖bLp‖) * ‖v₀‖ :=
          mul_le_mul_of_nonneg_right hsl_norm (norm_nonneg _)
      _ = M * ‖bLp‖ * ‖v₀‖ * (1 + t ^ 2)⁻¹ := by ring
  refine (integrable_inv_one_add_sq.const_mul (M * ‖bLp‖ * ‖v₀‖)).mono'
    (continuous_charSol_pairing_t v₀ Ψ).aestronglyMeasurable ?_
  refine Eventually.of_forall fun t ↦ ?_
  exact (hb_int t).trans_eq (by ring)

/-- Tempered distribution $U_{v_0} \in \mathcal{S}'(\mathbb{R}^{N+2}, \mathbb{C})$ representing
the characteristic solution $u(x, y) = v(t, s, \overline{x}, \overline{y})$ via
$\langle U_{v_0}, \Psi \rangle = 2 \int_{\mathbb{R}} \int_{\mathbb{R}^{N+1}}
\Psi(t+s, \overline{x}, t-s, \overline{y}) v(t, s, \overline{x}, \overline{y})\,dw\,dt$. -/
def charSolTemperedDist {d n : ℕ}
    (v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n))) :
    𝓢'(Spacetime d n, ℂ) := by
  let L : 𝓢(Spacetime d n, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun Ψ ↦ 2 * ∫ t : ℝ, ∫ w : InitSpace d n,
        Ψ (charToSpacetime (mkChar t w)) * charProblemSol v₀ t w
      map_add' := fun Ψ₁ Ψ₂ ↦ by
        have h1 : ∀ t : ℝ,
            ∫ w : InitSpace d n,
              (Ψ₁ (charToSpacetime (mkChar t w)) + Ψ₂ (charToSpacetime (mkChar t w))) *
                charProblemSol v₀ t w =
            (∫ w : InitSpace d n, Ψ₁ (charToSpacetime (mkChar t w)) * charProblemSol v₀ t w) +
              (∫ w : InitSpace d n, Ψ₂ (charToSpacetime (mkChar t w)) * charProblemSol v₀ t w) := by
          intro t
          have hi₁ : Integrable (fun w : InitSpace d n ↦
              Ψ₁ (charToSpacetime (mkChar t w)) * charProblemSol v₀ t w) volume := by
            have hmem : MemLp (fun w : InitSpace d n ↦ Ψ₁ (charToSpacetime (mkChar t w))) 2
                volume := ((sliceSpacetimeCLM d n t Ψ₁).memLp 2 volume).ae_eq
              (Eventually.of_forall fun w ↦ sliceSpacetimeCLM_apply t Ψ₁ w)
            exact hmem.integrable_mul (Lp.memLp (charProblemSol v₀ t))
          have hi₂ : Integrable (fun w : InitSpace d n ↦
              Ψ₂ (charToSpacetime (mkChar t w)) * charProblemSol v₀ t w) volume := by
            have hmem : MemLp (fun w : InitSpace d n ↦ Ψ₂ (charToSpacetime (mkChar t w))) 2
                volume := ((sliceSpacetimeCLM d n t Ψ₂).memLp 2 volume).ae_eq
              (Eventually.of_forall fun w ↦ sliceSpacetimeCLM_apply t Ψ₂ w)
            exact hmem.integrable_mul (Lp.memLp (charProblemSol v₀ t))
          simp_rw [add_mul]
          exact integral_add hi₁ hi₂
        simp_rw [add_apply, h1]
        rw [integral_add (integrable_charSol_pairing_t v₀ Ψ₁)
          (integrable_charSol_pairing_t v₀ Ψ₂)]
        ring
      map_smul' := fun c Ψ ↦ by
        have h1 : ∀ t : ℝ,
            ∫ w : InitSpace d n, (c • Ψ (charToSpacetime (mkChar t w))) *
              charProblemSol v₀ t w =
            c * ∫ w : InitSpace d n, Ψ (charToSpacetime (mkChar t w)) *
              charProblemSol v₀ t w := by
          intro t
          simp_rw [smul_eq_mul, mul_assoc, integral_const_mul]
        simp_rw [RingHom.id_apply, smul_apply, h1, integral_const_mul]
        ring }
  have hcont : Continuous L := by
    let K : ℕ := d + n + 2
    let b : InitSpace d n → ℝ := fun w ↦ (1 + ‖w‖ ^ 2) ^ (-(K : ℝ))
    have hb_lp : MemLp b 2 volume := by
      rw [memLp_two_iff_integrable_sq_norm (by fun_prop)]
      have hsq : (fun w : InitSpace d n ↦ ‖b w‖ ^ 2) =
          fun w ↦ (1 + ‖w‖ ^ 2) ^ (-(4 * (K : ℝ)) / 2) := by
        ext w
        have hpos : 0 < 1 + ‖w‖ ^ 2 := by positivity
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), ← Real.rpow_natCast,
          ← Real.rpow_mul hpos.le]
        congr 1; ring
      rw [hsq]
      refine integrable_rpow_neg_one_add_norm_sq ?_
      rw [finrank_euclideanSpace, Fintype.card_fin]
      push_cast [K]; linarith
    let bLp : Lp ℝ 2 (volume : Measure (InitSpace d n)) := hb_lp.toLp b
    let cle : 𝓢(Spacetime d n, ℂ) →L[ℂ] 𝓢(CharSpacetime d n, ℂ) :=
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (charToSpacetimeCLE d n)
    let Mfn : 𝓢(Spacetime d n, ℂ) → ℝ := fun Ψ ↦
      ∑ j ∈ Finset.range (K + 2), ((K + 1).choose j : ℝ) *
        SchwartzMap.seminorm ℂ (2 * j) 0 (cle Ψ)
    have hcont_sem : Continuous Mfn := by
      have hterm : ∀ j : ℕ, Continuous (fun Ψ : 𝓢(Spacetime d n, ℂ) ↦
          ((K + 1).choose j : ℝ) * SchwartzMap.seminorm ℂ (2 * j) 0 (cle Ψ)) := fun j ↦
        continuous_const.mul
          (((schwartz_withSeminorms ℂ (CharSpacetime d n) ℂ).continuous_seminorm
            (2 * j, 0)).comp cle.continuous)
      dsimp only [Mfn]
      refine Finset.induction_on (Finset.range (K + 2))
        (by simp only [Finset.sum_empty]; exact continuous_const) (fun a s ha ih ↦ ?_)
      simp_rw [Finset.sum_insert ha]
      exact (hterm a).add ih
    have hMfn0 : Mfn 0 = 0 := by simp [Mfn]
    refine continuous_of_continuousAt_zero (L.toAddMonoidHom) ?_
    rw [ContinuousAt, map_zero, Metric.tendsto_nhds]
    intro ε hε
    let C₀ : ℝ := 2 * (‖bLp‖ * ‖v₀‖ * Real.pi) + 1
    have hC₀_pos : 0 < C₀ := by positivity
    have hev : ∀ᶠ Ψ in 𝓝 (0 : 𝓢(Spacetime d n, ℂ)), Mfn Ψ < ε / C₀ :=
      (hcont_sem.tendsto 0).eventually (gt_mem_nhds (by rw [hMfn0]; exact div_pos hε hC₀_pos))
    filter_upwards [hev] with Ψ hM_lt
    rw [dist_zero_right]
    let M : ℝ := Mfn Ψ
    have hM_nn : 0 ≤ M := Finset.sum_nonneg fun j _ ↦ by positivity
    have h_pt : ∀ (t : ℝ) (w : InitSpace d n),
        ‖Ψ (charToSpacetime (mkChar t w))‖ ≤ M * ((1 + t ^ 2)⁻¹ * b w) := by
      intro t w
      have ht_pos : 0 < 1 + t ^ 2 := by positivity
      have hw_pos : 0 < 1 + ‖w‖ ^ 2 := by positivity
      have hnorm : ‖mkChar t w‖ ^ 2 = t ^ 2 + ‖w‖ ^ 2 := by
        rw [norm_sq_charSpacetime_eq, charT_mkChar, charSlice_mkChar]
      have h1 : (1 + t ^ 2) * (1 + ‖w‖ ^ 2) ^ K ≤ (1 + ‖mkChar t w‖ ^ 2) ^ (K + 1) := by
        have ht_le : 1 + t ^ 2 ≤ 1 + ‖mkChar t w‖ ^ 2 := by rw [hnorm]; linarith [sq_nonneg ‖w‖]
        have hw_le : 1 + ‖w‖ ^ 2 ≤ 1 + ‖mkChar t w‖ ^ 2 := by rw [hnorm]; linarith [sq_nonneg t]
        calc (1 + t ^ 2) * (1 + ‖w‖ ^ 2) ^ K
            ≤ (1 + ‖mkChar t w‖ ^ 2) * (1 + ‖mkChar t w‖ ^ 2) ^ K :=
              mul_le_mul ht_le (pow_le_pow_left₀ hw_pos.le hw_le K) (by positivity) (by positivity)
          _ = (1 + ‖mkChar t w‖ ^ 2) ^ (K + 1) := by ring
      have h2 : (1 + ‖mkChar t w‖ ^ 2) ^ (K + 1) * ‖cle Ψ (mkChar t w)‖ ≤ M := by
        calc (1 + ‖mkChar t w‖ ^ 2) ^ (K + 1) * ‖cle Ψ (mkChar t w)‖
            = (‖mkChar t w‖ ^ 2 + 1) ^ (K + 1) * ‖cle Ψ (mkChar t w)‖ := by ring_nf
          _ = ∑ j ∈ Finset.range (K + 2), ((K + 1).choose j : ℝ) *
                (‖mkChar t w‖ ^ (2 * j) * ‖cle Ψ (mkChar t w)‖) := by
              rw [add_pow, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [← pow_mul]; simp [one_pow]; ring
          _ ≤ M := Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left
                (SchwartzMap.norm_pow_mul_le_seminorm ℂ (cle Ψ) (2 * j) (mkChar t w))
                (Nat.cast_nonneg _)
      have h3 : (1 + t ^ 2) * (1 + ‖w‖ ^ 2) ^ K * ‖cle Ψ (mkChar t w)‖ ≤ M :=
        (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans h2
      have hinv : ((1 + t ^ 2)⁻¹ * b w) = ((1 + t ^ 2) * (1 + ‖w‖ ^ 2) ^ K)⁻¹ := by
        dsimp [b]; rw [Real.rpow_neg hw_pos.le, Real.rpow_natCast, mul_inv]
      have hcle : cle Ψ (mkChar t w) = Ψ (charToSpacetime (mkChar t w)) := by
        simp [cle, charToSpacetimeCLE_apply]
      rw [← hcle, hinv, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact ((mul_comm _ _).le.trans h3)
    have hb_int_t : ∀ t : ℝ, ‖∫ w : InitSpace d n,
        Ψ (charToSpacetime (mkChar t w)) * charProblemSol v₀ t w‖ ≤
        M * ‖bLp‖ * ‖v₀‖ * (1 + t ^ 2)⁻¹ := by
      intro t
      let sl : Lp ℂ 2 (volume : Measure (InitSpace d n)) := (sliceSpacetimeCLM d n t Ψ).toLp 2
      have hsl_norm : ‖sl‖ ≤ M * (1 + t ^ 2)⁻¹ * ‖bLp‖ := by
        have hae : ∀ᵐ w ∂(volume : Measure (InitSpace d n)),
            ‖sl w‖ ≤ ‖((M * (1 + t ^ 2)⁻¹) • bLp) w‖ := by
          filter_upwards [SchwartzMap.coeFn_toLp (sliceSpacetimeCLM d n t Ψ) 2 (μ := volume),
            hb_lp.coeFn_toLp, Lp.coeFn_smul (M * (1 + t ^ 2)⁻¹) bLp] with w hw1 hw2 hw3
          have hw1' : sl w = Ψ (charToSpacetime (mkChar t w)) := by
            simpa [sl, sliceSpacetimeCLM_apply] using hw1
          have hw2' : bLp w = b w := hw2
          rw [hw1', hw3, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity), hw2',
            Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
          exact (h_pt t w).trans_eq (by ring)
        have hle := Lp.norm_le_norm_of_ae_le hae
        rwa [norm_smul, Real.norm_of_nonneg (by positivity)] at hle
      have hint_eq : ∫ w : InitSpace d n,
            Ψ (charToSpacetime (mkChar t w)) * charProblemSol v₀ t w =
          ⟪((sliceSpacetimeCLM d n t Ψ).postcompCLM
            Complex.conjCLE.toContinuousLinearMap).toLp 2, charProblemSol v₀ t⟫_ℂ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [SchwartzMap.coeFn_toLp
          ((sliceSpacetimeCLM d n t Ψ).postcompCLM Complex.conjCLE.toContinuousLinearMap) 2
          (μ := volume)] with w hw
        have hw' : (((sliceSpacetimeCLM d n t Ψ).postcompCLM
            Complex.conjCLE.toContinuousLinearMap).toLp 2
            (volume : Measure (InitSpace d n))) w =
            starRingEnd ℂ (Ψ (charToSpacetime (mkChar t w))) := by
          simpa [sliceSpacetimeCLM_apply] using hw
        rw [hw', RCLike.inner_apply, Complex.conj_conj, mul_comm]
      have hconj_norm : ‖((sliceSpacetimeCLM d n t Ψ).postcompCLM
          Complex.conjCLE.toContinuousLinearMap).toLp 2 (μ := volume)‖ = ‖sl‖ := by
        have hsq : ∀ u : Lp ℂ 2 (volume : Measure (InitSpace d n)),
            ((‖u‖ : ℂ) ^ 2) = ⟪u, u⟫_ℂ := fun u ↦ (inner_self_eq_norm_sq_to_K u).symm
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.ofReal_inj,
          Complex.ofReal_pow, Complex.ofReal_pow, hsq, hsq sl, L2.inner_def, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [SchwartzMap.coeFn_toLp
          ((sliceSpacetimeCLM d n t Ψ).postcompCLM Complex.conjCLE.toContinuousLinearMap) 2
          (μ := volume), SchwartzMap.coeFn_toLp (sliceSpacetimeCLM d n t Ψ) 2 (μ := volume)]
          with w hw1 hw2
        have h1 : (((sliceSpacetimeCLM d n t Ψ).postcompCLM
            Complex.conjCLE.toContinuousLinearMap).toLp 2
            (volume : Measure (InitSpace d n))) w =
            starRingEnd ℂ (sliceSpacetimeCLM d n t Ψ w) := hw1
        have h2 : sl w = sliceSpacetimeCLM d n t Ψ w := hw2
        rw [RCLike.inner_apply, RCLike.inner_apply, h1, h2, Complex.conj_conj, mul_comm]
      calc ‖∫ w : InitSpace d n, Ψ (charToSpacetime (mkChar t w)) * charProblemSol v₀ t w‖
          ≤ ‖((sliceSpacetimeCLM d n t Ψ).postcompCLM
              Complex.conjCLE.toContinuousLinearMap).toLp 2 (μ := volume)‖ *
              ‖charProblemSol v₀ t‖ := by
            rw [hint_eq]; exact norm_inner_le_norm _ _
        _ = ‖sl‖ * ‖v₀‖ := by rw [hconj_norm, norm_charProblemSol]
        _ ≤ (M * (1 + t ^ 2)⁻¹ * ‖bLp‖) * ‖v₀‖ :=
            mul_le_mul_of_nonneg_right hsl_norm (norm_nonneg _)
        _ = M * ‖bLp‖ * ‖v₀‖ * (1 + t ^ 2)⁻¹ := by ring
    have hL_le : ‖L Ψ‖ ≤ M * C₀ := by
      have hint_le : ‖∫ t : ℝ, ∫ w : InitSpace d n,
            Ψ (charToSpacetime (mkChar t w)) * charProblemSol v₀ t w‖ ≤
          ∫ t : ℝ, M * ‖bLp‖ * ‖v₀‖ * (1 + t ^ 2)⁻¹ := by
        refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (integrable_inv_one_add_sq.const_mul _) (Eventually.of_forall hb_int_t))
      rw [integral_const_mul, integral_univ_inv_one_add_sq] at hint_le
      calc ‖L Ψ‖ = ‖(2 : ℂ)‖ * ‖∫ t : ℝ, ∫ w : InitSpace d n,
              Ψ (charToSpacetime (mkChar t w)) * charProblemSol v₀ t w‖ := norm_mul _ _
        _ = 2 * ‖∫ t : ℝ, ∫ w : InitSpace d n,
              Ψ (charToSpacetime (mkChar t w)) * charProblemSol v₀ t w‖ := by norm_num
        _ ≤ 2 * (M * ‖bLp‖ * ‖v₀‖ * Real.pi) := mul_le_mul_of_nonneg_left hint_le (by norm_num)
        _ = M * (2 * (‖bLp‖ * ‖v₀‖ * Real.pi)) := by ring
        _ ≤ M * C₀ := mul_le_mul_of_nonneg_left (by dsimp [C₀]; linarith) hM_nn
    calc ‖L Ψ‖ ≤ M * C₀ := hL_le
      _ < (ε / C₀) * C₀ := mul_lt_mul_of_pos_right hM_lt hC₀_pos
      _ = ε := div_mul_cancel₀ ε hC₀_pos.ne'
  exact { L with cont := hcont }

@[simp]
theorem charSolTemperedDist_apply {d n : ℕ}
    (v₀ : Lp ℂ 2 (volume : Measure (InitSpace d n))) (Ψ : 𝓢(Spacetime d n, ℂ)) :
    charSolTemperedDist v₀ Ψ =
      2 * ∫ t : ℝ, ∫ w : InitSpace d n,
        Ψ (charToSpacetime (mkChar t w)) * charProblemSol v₀ t w := by
  rfl

/-! ### 2. `coneMeasure`-integrability of `coneAmp v₀ * φ` -/

theorem coneAmp_integrable_coneMeasure {d n : ℕ} (v₀ : 𝓢(InitSpace d n, ℂ))
    (φ : 𝓢(Spacetime d n, ℂ)) :
    Integrable (fun z : Spacetime d n ↦ coneAmp v₀ z * φ z) (coneMeasure d n) := by
  let μSig := ((volume : Measure (SpaceX d)).toSphere).prod
    ((volume : Measure (SpaceY n)).toSphere)
  let w : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal ((1 / 2 : ℝ) * r ^ (d + n - 1))
  let μR := (volume.restrict (Ioi (0 : ℝ))).withDensity w
  let Φ : SigmaManifold d n × ℝ → Spacetime d n := fun q ↦ coneParam q.1.1 q.1.2 q.2
  have hcont_amp : Continuous (fun z : Spacetime d n ↦ coneAmp v₀ z * φ z) := by
    have hups : Continuous (upsilon0 (d := d) (n := n)) := by
      rw [show (upsilon0 (d := d) (n := n)) = fun z ↦
          headCoordCLM d (fstXCLM d n z) + headCoordCLM n (sndYCLM d n z) from
        funext fun z ↦ by simp [upsilon0_def, headCoordCLM_apply, fstXCLM_apply, sndYCLM_apply]]
      exact ((headCoordCLM d).continuous.comp (fstXCLM d n).continuous).add
        ((headCoordCLM n).continuous.comp (sndYCLM d n).continuous)
    have htx : Continuous (fun z : Spacetime d n ↦ tailCoords (fstX z)) := by
      rw [show (fun z : Spacetime d n ↦ tailCoords (fstX z)) =
          fun z ↦ tailCoordsCLM d (fstXCLM d n z) from
        funext fun z ↦ by simp [tailCoordsCLM_apply, fstXCLM_apply]]
      exact (tailCoordsCLM d).continuous.comp (fstXCLM d n).continuous
    have hty : Continuous (fun z : Spacetime d n ↦ tailCoords (sndY z)) := by
      rw [show (fun z : Spacetime d n ↦ tailCoords (sndY z)) =
          fun z ↦ tailCoordsCLM n (sndYCLM d n z) from
        funext fun z ↦ by simp [tailCoordsCLM_apply, sndYCLM_apply]]
      exact (tailCoordsCLM n).continuous.comp (sndYCLM d n).continuous
    have hmk : Continuous (fun z : Spacetime d n ↦
        mkInit (upsilon0 z) (tailCoords (fstX z)) (tailCoords (sndY z))) := by
      have heq : (fun z : Spacetime d n ↦
            mkInit (upsilon0 z) (tailCoords (fstX z)) (tailCoords (sndY z))) =
          fun z ↦ (mkInitLIE d n) (WithLp.toLp 2 (upsilon0 z, WithLp.toLp 2
            (tailCoords (fstX z), tailCoords (sndY z)))) := by
        ext z i; simp [mkInitLIE_apply]
      rw [heq]
      exact (mkInitLIE d n).continuous.comp
        ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (WithLp 2 (BarX d × BarY n))).symm.continuous.comp
          (hups.prodMk ((WithLp.prodContinuousLinearEquiv 2 ℝ (BarX d)
            (BarY n)).symm.continuous.comp (htx.prodMk hty))))
    have hfou : Continuous (fun z : Spacetime d n ↦
        initFourier v₀ (upsilon0 z) (tailCoords (fstX z)) (tailCoords (sndY z))) := by
      have heq : (fun z : Spacetime d n ↦
            initFourier v₀ (upsilon0 z) (tailCoords (fstX z)) (tailCoords (sndY z))) =
          fun z ↦ initFourierSchwartz v₀
            (mkInit (upsilon0 z) (tailCoords (fstX z)) (tailCoords (sndY z))) := by
        ext z; rw [initFourier_eq_initFourierSchwartz]
      rw [heq]
      exact (initFourierSchwartz v₀).continuous.comp hmk
    have hca : Continuous (coneAmp (d := d) (n := n) v₀) := by
      rw [show (coneAmp (d := d) (n := n) v₀) = fun z ↦
          ((2 * Real.pi * |upsilon0 z| : ℝ) : ℂ) *
            initFourier v₀ (upsilon0 z) (tailCoords (fstX z)) (tailCoords (sndY z)) from
        funext (coneAmp_def v₀)]
      exact (Complex.continuous_ofReal.comp (continuous_const.mul hups.abs)).mul hfou
    exact hca.mul φ.continuous
  have hB : ∃ B : ℝ, 0 ≤ B ∧ ∀ z : Spacetime d n, ‖coneAmp v₀ z‖ ≤ B := by
    let B₀ : ℝ := 2 * Real.pi * SchwartzMap.seminorm ℂ 1 0 (initFourierSchwartz v₀)
    refine ⟨max 0 B₀, le_max_left _ _, fun z ↦ ?_⟩
    let w := mkInit (upsilon0 z) (tailCoords (fstX z)) (tailCoords (sndY z))
    have h_eq : coneAmp v₀ z =
        ((2 * Real.pi * |upsilon0 z| : ℝ) : ℂ) * initFourierSchwartz v₀ w := by
      rw [coneAmp_def, initFourier_eq_initFourierSchwartz]
    have hnorm_le : |upsilon0 z| ≤ ‖w‖ := by
      rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), norm_sq_initSpace_eq, initS_mkInit, sq_abs]
      linarith [sq_nonneg ‖initBarX w‖, sq_nonneg ‖initBarY w‖]
    have hsem := SchwartzMap.le_seminorm ℂ 1 0 (initFourierSchwartz v₀) w
    rw [pow_one, norm_iteratedFDeriv_zero] at hsem
    have hmul_le : |upsilon0 z| * ‖initFourierSchwartz v₀ w‖ ≤
        SchwartzMap.seminorm ℂ 1 0 (initFourierSchwartz v₀) :=
      (mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg _)).trans hsem
    calc ‖coneAmp v₀ z‖
        = ‖((2 * Real.pi * |upsilon0 z| : ℝ) : ℂ)‖ * ‖initFourierSchwartz v₀ w‖ := by
          rw [h_eq, norm_mul]
      _ = 2 * Real.pi * |upsilon0 z| * ‖initFourierSchwartz v₀ w‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (by positivity) (abs_nonneg _))]
      _ = 2 * Real.pi * (|upsilon0 z| * ‖initFourierSchwartz v₀ w‖) := by ring
      _ ≤ B₀ := mul_le_mul_of_nonneg_left hmul_le (by positivity)
      _ ≤ max 0 B₀ := le_max_right _ _
  obtain ⟨B, hB_nn, hB_le⟩ := hB
  let K : ℕ := d + n + 2
  have hM : ∃ M : ℝ, 0 ≤ M ∧ ∀ z : Spacetime d n,
      ‖φ z‖ ≤ M * (1 + ‖z‖ ^ 2) ^ (-(K : ℝ)) := by
    let M : ℝ := ∑ j ∈ Finset.range (K + 1), (K.choose j : ℝ) * SchwartzMap.seminorm ℂ (2 * j) 0 φ
    have hM_nn : 0 ≤ M := Finset.sum_nonneg fun j _ ↦ by positivity
    refine ⟨M, hM_nn, fun z ↦ ?_⟩
    have hz_pos : 0 < 1 + ‖z‖ ^ 2 := by positivity
    have hpow : (1 + ‖z‖ ^ 2) ^ K * ‖φ z‖ ≤ M := by
      calc (1 + ‖z‖ ^ 2) ^ K * ‖φ z‖
          = (‖z‖ ^ 2 + 1) ^ K * ‖φ z‖ := by ring_nf
        _ = ∑ j ∈ Finset.range (K + 1), (K.choose j : ℝ) * (‖z‖ ^ (2 * j) * ‖φ z‖) := by
            rw [add_pow, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← pow_mul]; simp [one_pow]; ring
        _ ≤ M := Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (SchwartzMap.norm_pow_mul_le_seminorm ℂ φ (2 * j) z)
              (Nat.cast_nonneg _)
    rw [Real.rpow_neg hz_pos.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact (mul_comm _ _).le.trans hpow
  obtain ⟨M, hM_nn, hM_le⟩ := hM
  let gR : ℝ → ℝ := fun r ↦ B * M * (1 + r ^ 2) ^ (-(K : ℝ))
  have hgR_int : Integrable gR μR := by
    have hw_meas : Measurable w := by fun_prop
    have hw_lt : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), w r < (⊤ : ℝ≥0∞) :=
      Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
    rw [integrable_withDensity_iff hw_meas hw_lt]
    have hdom : Integrable (fun r : ℝ ↦ (1 / 2 * B * M) * (1 + r ^ 2)⁻¹)
        (volume.restrict (Ioi (0 : ℝ))) :=
      (integrable_inv_one_add_sq.const_mul (1 / 2 * B * M)).restrict
    refine hdom.mono' ?_ ?_
    · exact ((continuous_const.mul ((continuous_const.add (continuous_id.pow 2)).rpow_const
        fun r ↦ Or.inl (by positivity : 1 + r ^ 2 ≠ 0))).measurable.mul
        hw_meas.ennreal_toReal).aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine Eventually.of_forall fun r (hr : 0 < r) ↦ ?_
      have hw_nn : 0 ≤ (1 / 2 : ℝ) * r ^ (d + n - 1) := by positivity
      have hw_r : (w r).toReal = (1 / 2 : ℝ) * r ^ (d + n - 1) := ENNReal.toReal_ofReal hw_nn
      have hpos1 : 0 < 1 + r ^ 2 := by positivity
      have hge1 : 1 ≤ 1 + r ^ 2 := le_add_of_nonneg_right (sq_nonneg r)
      have hr_le : r ≤ 1 + r ^ 2 := by nlinarith [sq_nonneg (r - 1 / 2)]
      have hpow_le : r ^ (d + n - 1) ≤ (1 + r ^ 2) ^ (d + n - 1) :=
        pow_le_pow_left₀ hr.le hr_le _
      have hpowK_le : (1 + r ^ 2) ^ (d + n - 1) * (1 + r ^ 2) ^ (-(K : ℝ)) ≤ (1 + r ^ 2)⁻¹ := by
        rw [← Real.rpow_natCast (1 + r ^ 2) (d + n - 1), ← Real.rpow_add hpos1, ← Real.rpow_neg_one]
        refine Real.rpow_le_rpow_of_exponent_le hge1 ?_
        have hle : d + n - 1 + 1 ≤ K := by dsimp [K]; omega
        have hleR : ((d + n - 1 : ℕ) : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hle
        linarith
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hB_nn hM_nn)
        (Real.rpow_nonneg hpos1.le _)) (ENNReal.toReal_nonneg)), hw_r]
      calc B * M * (1 + r ^ 2) ^ (-(K : ℝ)) * ((1 / 2 : ℝ) * r ^ (d + n - 1))
          = (1 / 2 * B * M) * (r ^ (d + n - 1) * (1 + r ^ 2) ^ (-(K : ℝ))) := by ring
        _ ≤ (1 / 2 * B * M) * ((1 + r ^ 2) ^ (d + n - 1) * (1 + r ^ 2) ^ (-(K : ℝ))) := by
            gcongr
        _ ≤ (1 / 2 * B * M) * (1 + r ^ 2)⁻¹ := by gcongr
  have hdom : Integrable (fun q : SigmaManifold d n × ℝ ↦ (1 : ℝ) * gR q.2) (μSig.prod μR) :=
    (integrable_const (1 : ℝ)).mul_prod hgR_int
  have haesm : AEStronglyMeasurable (fun z : Spacetime d n ↦ coneAmp v₀ z * φ z)
      (Measure.map Φ (μSig.prod μR)) := hcont_amp.aestronglyMeasurable
  have hΦ_meas : Measurable Φ := by
    have heq : Φ = fun p : SigmaManifold d n × ℝ ↦ coneParam p.1.1 p.1.2 p.2 := rfl
    have hcont : Continuous Φ := by
      have hx : Continuous (fun p : SigmaManifold d n × ℝ ↦ p.2 • (p.1.1 : SpaceX d)) :=
        continuous_snd.smul (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))
      have hy : Continuous (fun p : SigmaManifold d n × ℝ ↦ p.2 • (p.1.2 : SpaceY n)) :=
        continuous_snd.smul (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
      have hmk : Continuous (fun q : SpaceX d × SpaceY n ↦ mkXY q.1 q.2) := by
        let L : SpaceX d × SpaceY n →ₗ[ℝ] Spacetime d n :=
          { toFun := fun q ↦ mkXY q.1 q.2
            map_add' := fun q₁ q₂ ↦ mkXY_add q₁.1 q₂.1 q₁.2 q₂.2
            map_smul' := fun r q ↦ mkXY_smul r q.1 q.2 }
        exact L.continuous_of_finiteDimensional
      rw [show Φ = (fun q : SpaceX d × SpaceY n ↦ mkXY q.1 q.2) ∘
          (fun p : SigmaManifold d n × ℝ ↦ (p.2 • (p.1.1 : SpaceX d), p.2 • (p.1.2 : SpaceY n)))
          from funext fun p ↦ coneParam_def p.1.1 p.1.2 p.2]
      exact hmk.comp (hx.prodMk hy)
    exact hcont.measurable
  rw [coneMeasure_def]
  change Integrable (fun z : Spacetime d n ↦ coneAmp v₀ z * φ z) (Measure.map Φ (μSig.prod μR))
  rw [integrable_map_measure haesm hΦ_meas.aemeasurable]
  have hnull_r : μR (Ioi (0 : ℝ))ᶜ = 0 := by
    rw [withDensity_apply _ measurableSet_Ioi.compl,
      Measure.restrict_restrict measurableSet_Ioi.compl,
      compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]
  have hae_pos : ∀ᵐ q : SigmaManifold d n × ℝ ∂(μSig.prod μR), 0 < q.2 := by
    rw [ae_iff]
    have hsub : {q : SigmaManifold d n × ℝ | ¬ 0 < q.2} = univ ×ˢ (Ioi (0 : ℝ))ᶜ := by
      ext ⟨_, r⟩; simp
    rw [hsub, Measure.prod_prod, hnull_r, mul_zero]
  refine hdom.mono' (haesm.comp_measurable hΦ_meas) ?_
  filter_upwards [hae_pos] with ⟨⟨ζ, σ⟩, r⟩ hr
  have hsq : ‖coneParam ζ σ r‖ ^ 2 = 2 * r ^ 2 := by
    rw [coneParam_def, norm_sq_mkXY]
    simp only [norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere, mul_one, sq_abs]
    ring
  have hle_norm : 1 + r ^ 2 ≤ 1 + ‖coneParam ζ σ r‖ ^ 2 := by rw [hsq]; linarith [sq_nonneg r]
  have hrpow_le : (1 + ‖coneParam ζ σ r‖ ^ 2) ^ (-(K : ℝ)) ≤ (1 + r ^ 2) ^ (-(K : ℝ)) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
    exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hle_norm (Nat.cast_nonneg K))
  dsimp [Φ, gR]
  rw [one_mul, norm_mul]
  calc ‖coneAmp v₀ (coneParam ζ σ r)‖ * ‖φ (coneParam ζ σ r)‖
      ≤ B * (M * (1 + ‖coneParam ζ σ r‖ ^ 2) ^ (-(K : ℝ))) :=
        mul_le_mul (hB_le _) (hM_le _) (norm_nonneg _) hB_nn
    _ ≤ B * (M * (1 + r ^ 2) ^ (-(K : ℝ))) := by gcongr
    _ = B * M * (1 + r ^ 2) ^ (-(K : ℝ)) := by ring

/-! ### 3. Coordinate equivalences and Fourier pairing -/

/-- Frequency-rescaling linear equivalence on `InitSpace d n` converting the paper's signed
Fourier kernel $e^{-i(s\lambda + \overline{x}\cdot\overline{\xi} - \overline{y}\cdot
\overline{\eta})}$ to Mathlib's `𝓕`. -/
def initFreqEquiv (d n : ℕ) : InitSpace d n ≃L[ℝ] InitSpace d n :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun u ↦ ((2 * Real.pi)⁻¹ : ℝ) • mkInit (initS u) (initBarX u) (-initBarY u)
      invFun := fun u ↦ (2 * Real.pi : ℝ) • mkInit (initS u) (initBarX u) (-initBarY u)
      left_inv := fun u ↦ by
        simp only [← mkInit_smul, initS_mkInit, initBarX_mkInit, initBarY_mkInit, smul_neg,
          neg_neg, smul_smul, ← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul, one_smul,
          mkInit_eta]
      right_inv := fun u ↦ by
        simp only [← mkInit_smul, initS_mkInit, initBarX_mkInit, initBarY_mkInit, smul_neg,
          neg_neg, smul_smul, ← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul, one_smul,
          mkInit_eta]
      map_add' := fun u v ↦ by
        have hneg : -(initBarY u + initBarY v) = -initBarY u + -initBarY v :=
          neg_add (initBarY u) (initBarY v)
        rw [initS_add, initBarX_add, initBarY_add, hneg, mkInit_add, smul_add]
      map_smul' := fun r u ↦ by
        simp only [RingHom.id_apply, initS_smul, initBarX_smul, initBarY_smul, smul_neg,
          ← mkInit_smul, smul_comm r, mul_left_comm] }

theorem initFreqEquiv_apply {d n : ℕ} (u : InitSpace d n) :
    initFreqEquiv d n u =
      ((2 * Real.pi)⁻¹ : ℝ) • mkInit (initS u) (initBarX u) (-initBarY u) := by rfl

theorem initFreqEquiv_symm_apply {d n : ℕ} (u : InitSpace d n) :
    (initFreqEquiv d n).symm u =
      (2 * Real.pi : ℝ) • mkInit (initS u) (initBarX u) (-initBarY u) := by rfl

private def initFlipLIE (d n : ℕ) : InitSpace d n ≃ₗᵢ[ℝ] InitSpace d n where
  toFun u := mkInit (initS u) (initBarX u) (-initBarY u)
  invFun u := mkInit (initS u) (initBarX u) (-initBarY u)
  left_inv u := by simp only [initS_mkInit, initBarX_mkInit, initBarY_mkInit, neg_neg, mkInit_eta]
  right_inv u := by simp only [initS_mkInit, initBarX_mkInit, initBarY_mkInit, neg_neg, mkInit_eta]
  map_add' u v := by
    have hneg : -(initBarY u + initBarY v) = -initBarY u + -initBarY v :=
      neg_add (initBarY u) (initBarY v)
    rw [initS_add, initBarX_add, initBarY_add, hneg, mkInit_add]
  map_smul' r u := by
    simp only [RingHom.id_apply, initS_smul, initBarX_smul, initBarY_smul, smul_neg, ← mkInit_smul]
  norm_map' u := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_initSpace_eq, norm_sq_initSpace_eq]
    simp

theorem integral_initSpace_comp_initFreqEquiv {d n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : InitSpace d n → F) :
    ∫ u : InitSpace d n, f u =
      (((2 * Real.pi)⁻¹ ^ (1 + (d + n)) : ℝ)) • ∫ q : InitSpace d n, f (initFreqEquiv d n q) := by
  have heq : (fun q : InitSpace d n ↦ f (initFreqEquiv d n q)) =
      fun q ↦ (f ∘ initFlipLIE d n) (((2 * Real.pi)⁻¹ : ℝ) • q) := by
    ext q
    simp only [Function.comp_apply, initFreqEquiv_apply, initFlipLIE]
    congr 1
    simp only [LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, AddHom.coe_mk, LinearMap.coe_mk,
      initS_smul, initBarX_smul, initBarY_smul, smul_neg, ← mkInit_smul]
  rw [heq, Measure.integral_comp_smul (volume : Measure (InitSpace d n))
      (f ∘ initFlipLIE d n) ((2 * Real.pi)⁻¹ : ℝ),
    finrank_euclideanSpace, Fintype.card_fin, inv_pow, inv_inv,
    abs_of_nonneg (pow_nonneg Real.two_pi_pos.le _), smul_smul,
    inv_mul_cancel₀ (pow_ne_zero _ Real.two_pi_pos.ne'), one_smul]
  dsimp only [Function.comp_def]
  exact ((initFlipLIE d n).measurePreserving.integral_comp
    (initFlipLIE d n).toHomeomorph.measurableEmbedding f).symm

theorem integral_initSpace_comp_initFreqEquiv_symm {d n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : InitSpace d n → F) :
    ∫ q : InitSpace d n, f q =
      ((2 * Real.pi) ^ (1 + (d + n)) : ℝ) •
        ∫ u : InitSpace d n, f ((initFreqEquiv d n).symm u) := by
  have h := integral_initSpace_comp_initFreqEquiv (d := d) (n := n)
    (fun u ↦ f ((initFreqEquiv d n).symm u))
  simp only [ContinuousLinearEquiv.symm_apply_apply] at h
  rw [h, smul_smul, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ Real.two_pi_pos.ne'), one_smul]

theorem initFourierSchwartz_eq_two_mul_fourier {d n : ℕ} (v₀ : 𝓢(InitSpace d n, ℂ))
    (q : InitSpace d n) :
    initFourierSchwartz v₀ q = 2 * 𝓕 (v₀ : InitSpace d n → ℂ) (initFreqEquiv d n q) := by
  rw [initFourierSchwartz_apply, initFourier_def]
  congr 1
  rw [Real.fourier_eq']
  congr 1 with w
  rw [smul_eq_mul]
  congr 1
  have hinner : ⟪w, initFreqEquiv d n q⟫_ℝ =
      (2 * Real.pi)⁻¹ * (initS w * initS q + ⟪initBarX w, initBarX q⟫_ℝ -
        ⟪initBarY w, initBarY q⟫_ℝ) := by
    have hS : initS (initFreqEquiv d n q) = (2 * Real.pi)⁻¹ * initS q := by
      simp [initFreqEquiv_apply, initS_smul]
    have hX : initBarX (initFreqEquiv d n q) = ((2 * Real.pi)⁻¹ : ℝ) • initBarX q := by
      simp [initFreqEquiv_apply, initBarX_smul]
    have hY : initBarY (initFreqEquiv d n q) = -(((2 * Real.pi)⁻¹ : ℝ) • initBarY q) := by
      simp [initFreqEquiv_apply, initBarY_smul]
    rw [inner_initSpace_eq, hS, hX, hY, inner_neg_right, inner_smul_right, inner_smul_right]
    ring
  congr 1
  rw [hinner]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  push_cast
  field_simp [hpi]

theorem charMultiplier_initFreqEquiv {d n : ℕ} (t : ℝ) {q : InitSpace d n}
    (hq : initS q ≠ 0) :
    charMultiplier t (initFreqEquiv d n q) =
      Complex.exp (Complex.I *
        ((t * (‖initBarY q‖ ^ 2 - ‖initBarX q‖ ^ 2) / initS q : ℝ) : ℂ)) := by
  have hS : initS (initFreqEquiv d n q) = (2 * Real.pi)⁻¹ * initS q := by
    simp [initFreqEquiv_apply, initS_smul]
  have hX : ‖initBarX (initFreqEquiv d n q)‖ = (2 * Real.pi)⁻¹ * ‖initBarX q‖ := by
    simp [initFreqEquiv_apply, initBarX_smul, norm_smul]
  have hY : ‖initBarY (initFreqEquiv d n q)‖ = (2 * Real.pi)⁻¹ * ‖initBarY q‖ := by
    simp [initFreqEquiv_apply, initBarY_smul, norm_smul]
  have hSne : initS (initFreqEquiv d n q) ≠ 0 := by
    rw [hS]; exact mul_ne_zero (inv_ne_zero Real.two_pi_pos.ne') hq
  simp only [charMultiplier_def, hSne, ↓reduceIte]
  simp only [hS, hX, hY]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have halg : 2 * Real.pi * t *
        (((2 * Real.pi)⁻¹ * ‖initBarY q‖) ^ 2 - ((2 * Real.pi)⁻¹ * ‖initBarX q‖) ^ 2) /
        ((2 * Real.pi)⁻¹ * initS q) =
      t * (‖initBarY q‖ ^ 2 - ‖initBarX q‖ ^ 2) / initS q := by
    field_simp [hpi, hq]
  rw [halg]

/-- Linear equivalence $(\mu, (\lambda, \overline{\xi}, \overline{\eta})) \mapsto
((\lambda+\mu)/2, \overline{\xi}, (\lambda-\mu)/2, \overline{\eta})$ adapting spacetime
frequencies to characteristic cone slices. -/
def coneSliceEquiv (d n : ℕ) : (ℝ × InitSpace d n) ≃L[ℝ] Spacetime d n :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p ↦ mkXY (consCoords ((initS p.2 + p.1) / 2) (initBarX p.2))
        (consCoords ((initS p.2 - p.1) / 2) (initBarY p.2))
      invFun := fun z ↦ (headCoord (fstX z) - headCoord (sndY z),
        mkInit (headCoord (fstX z) + headCoord (sndY z))
          (tailCoords (fstX z)) (tailCoords (sndY z)))
      left_inv := fun ⟨μ, q⟩ ↦ by
        have h1 : (initS q + μ) / 2 + (initS q - μ) / 2 = initS q := by ring
        have h2 : (initS q + μ) / 2 - (initS q - μ) / 2 = μ := by ring
        ext : 1 <;> simp [h1, h2]
      right_inv := fun z ↦ by simp
      map_add' := fun ⟨μ₁, q₁⟩ ⟨μ₂, q₂⟩ ↦ by
        have h1 : (initS (q₁ + q₂) + (μ₁ + μ₂)) / 2 =
            (initS q₁ + μ₁) / 2 + (initS q₂ + μ₂) / 2 := by rw [initS_add]; ring
        have h2 : (initS (q₁ + q₂) - (μ₁ + μ₂)) / 2 =
            (initS q₁ - μ₁) / 2 + (initS q₂ - μ₂) / 2 := by rw [initS_add]; ring
        simp only [Prod.fst_add, Prod.snd_add, h1, h2, initBarX_add, initBarY_add,
          consCoords_add, mkXY_add]
      map_smul' := fun r ⟨μ, q⟩ ↦ by
        have h1 : (initS (r • q) + r * μ) / 2 = r * ((initS q + μ) / 2) := by
          rw [initS_smul]; ring
        have h2 : (initS (r • q) - r * μ) / 2 = r * ((initS q - μ) / 2) := by
          rw [initS_smul]; ring
        simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, h1, h2,
          initBarX_smul, initBarY_smul, consCoords_smul, mkXY_smul] }

@[simp]
theorem coneSliceEquiv_apply {d n : ℕ} (μ : ℝ) (q : InitSpace d n) :
    coneSliceEquiv d n (μ, q) =
      mkXY (consCoords ((initS q + μ) / 2) (initBarX q))
        (consCoords ((initS q - μ) / 2) (initBarY q)) := by rfl

theorem upsilon_coneSliceEquiv {d n : ℕ} (μ : ℝ) (q : InitSpace d n) :
    upsilon (coneSliceEquiv d n (μ, q)) = initS q * μ + ‖initBarX q‖ ^ 2 - ‖initBarY q‖ ^ 2 := by
  rw [coneSliceEquiv_apply, upsilon_mkXY, norm_sq_eq_headCoord_add_tailCoords,
    norm_sq_eq_headCoord_add_tailCoords]
  simp only [headCoord_consCoords, tailCoords_consCoords]
  ring

theorem coneAmp_coneSliceEquiv {d n : ℕ} (v₀ : 𝓢(InitSpace d n, ℂ))
    (μ : ℝ) (q : InitSpace d n) :
    coneAmp v₀ (coneSliceEquiv d n (μ, q)) =
      ((2 * Real.pi * |initS q| : ℝ) : ℂ) * initFourierSchwartz v₀ q := by
  have hups : upsilon0 (coneSliceEquiv d n (μ, q)) = initS q := by
    simp only [coneSliceEquiv_apply, upsilon0_mkXY, headCoord_consCoords]; ring
  rw [coneAmp_def, initFourier_eq_initFourierSchwartz, hups]
  simp only [coneSliceEquiv_apply, fstX_mkXY, sndY_mkXY, tailCoords_consCoords, mkInit_eta]

theorem measurePreserving_coneSliceEquiv (d n : ℕ) :
    MeasurePreserving (coneSliceEquiv d n) ((2⁻¹ : ℝ≥0∞) • volume) volume := by
  let swapLIE : WithLp 2 (ℝ × InitSpace d n) ≃ₗᵢ[ℝ] CharSpacetime d n :=
    { toFun := fun p ↦ mkChar (initS p.ofLp.2)
        (mkInit p.ofLp.1 (initBarX p.ofLp.2) (initBarY p.ofLp.2))
      invFun := fun q ↦ WithLp.toLp 2 (charS q, mkInit (charT q) (charBarX q) (charBarY q))
      left_inv := fun p ↦ by
        apply WithLp.ofLp_injective 2
        ext : 1 <;> simp
      right_inv := fun q ↦ by
        simp only [initS_mkInit, initBarX_mkInit, initBarY_mkInit,
          ← charSlice_def, mkChar_charT_charSlice]
      map_add' := fun p₁ p₂ ↦ by
        simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, initS_add, initBarX_add,
          initBarY_add, mkInit_add, mkChar_add]
      map_smul' := fun r p ↦ by
        simp only [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply,
          initS_smul, initBarX_smul, initBarY_smul, mkInit_smul, mkChar_smul]
      norm_map' := fun p ↦ by
        change ‖mkChar (initS p.ofLp.2)
          (mkInit p.ofLp.1 (initBarX p.ofLp.2) (initBarY p.ofLp.2))‖ = ‖p‖
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_charSpacetime_eq,
          WithLp.prod_norm_sq_eq_of_L2, charT_mkChar, charSlice_mkChar, norm_sq_initSpace_eq,
          norm_sq_initSpace_eq]
        simp only [initS_mkInit, initBarX_mkInit, initBarY_mkInit, Real.norm_eq_abs, sq_abs]
        have hp1 : p.fst = p.ofLp.1 := rfl
        have hp2 : p.snd = p.ofLp.2 := rfl
        rw [hp1, hp2]
        ring }
  have hmp_swap : MeasurePreserving (fun p : ℝ × InitSpace d n ↦ swapLIE (WithLp.toLp 2 p))
      volume volume :=
    swapLIE.measurePreserving.comp (WithLp.volume_preserving_toLp (U := ℝ) (V := InitSpace d n))
  let S : (ℝ × ℝ × BarX d × BarY n) → (ℝ × ℝ × BarX d × BarY n) :=
    fun p ↦ (2⁻¹ * p.1, 2⁻¹ * p.2.1, p.2.2)
  have hS_meas : Measurable S := by fun_prop
  have hscale : Measure.map (fun x : ℝ ↦ (2⁻¹ : ℝ) * x) volume = (2 : ℝ≥0∞) • volume := by
    rw [Real.map_volume_mul_left (by norm_num)]
    norm_num
  have hmp_S : MeasurePreserving S ((2⁻¹ : ℝ≥0∞) • volume) ((2 : ℝ≥0∞) • volume) := by
    refine ⟨hS_meas, ?_⟩
    have hp1 : MeasurePreserving (fun x : ℝ ↦ (2⁻¹ : ℝ) * x) volume ((2 : ℝ≥0∞) • volume) :=
      ⟨by fun_prop, hscale⟩
    have hp2 : MeasurePreserving (fun q : ℝ × BarX d × BarY n ↦ ((2⁻¹ : ℝ) * q.1, q.2))
        volume ((2 : ℝ≥0∞) • volume) := by
      refine ⟨by fun_prop, ?_⟩
      exact (hp1.prod (MeasurePreserving.id (volume : Measure (BarX d × BarY n)))).map_eq.trans
        (by rw [Measure.prod_smul_left, ← Measure.volume_eq_prod])
    have hp3 : MeasurePreserving S volume (((2 : ℝ≥0∞) • volume).prod ((2 : ℝ≥0∞) • volume)) :=
      hp1.prod hp2
    rw [Measure.map_smul, hp3.map_eq, Measure.prod_smul_left, Measure.prod_smul_right,
      ← Measure.volume_eq_prod, smul_smul, smul_smul]
    · have h2 : (2⁻¹ : ℝ≥0∞) * 2 * 2 = 2 := by
        rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
      rw [h2]
    · exact hS_meas.aemeasurable
  have hsplit : MeasurePreserving
      (fun q : CharSpacetime d n ↦
        (charT q, initS (charSlice q), initBarX (charSlice q), initBarY (charSlice q)))
      volume volume := by
    have hinit_inv : MeasurePreserving
        (fun w : InitSpace d n ↦ (initS w, initBarX w, initBarY w)) volume volume := by
      have h1 : MeasurePreserving
          (fun p : ℝ × WithLp 2 (BarX d × BarY n) ↦ (p.1, p.2.ofLp)) volume volume :=
        (MeasurePreserving.id (volume : Measure ℝ)).prod
          (WithLp.volume_preserving_ofLp (U := BarX d) (V := BarY n))
      have heq_w : (fun w : InitSpace d n ↦ (initS w, initBarX w, initBarY w)) =
          (fun p : ℝ × WithLp 2 (BarX d × BarY n) ↦ (p.1, p.2.ofLp)) ∘
            WithLp.ofLp ∘ ⇑(mkInitLIE d n).symm := by
        ext w <;> simp [mkInitLIE_symm_apply]
      rw [heq_w]
      exact h1.comp ((WithLp.volume_preserving_ofLp (U := ℝ)
        (V := WithLp 2 (BarX d × BarY n))).comp (mkInitLIE d n).symm.measurePreserving)
    exact ((MeasurePreserving.id (volume : Measure ℝ)).prod hinit_inv).comp
      (measurePreserving_charSplit d n)
  have hmk : MeasurePreserving
      (fun p : ℝ × ℝ × BarX d × BarY n ↦ mkChar p.1 (mkInit p.2.1 p.2.2.1 p.2.2.2))
      volume volume :=
    (measurePreserving_mkChar d n).comp
      ((MeasurePreserving.id (volume : Measure ℝ)).prod (measurePreserving_mkInit d n))
  have hhalf : MeasurePreserving
      (fun q : CharSpacetime d n ↦
        mkChar (2⁻¹ * charT q) (mkInit (2⁻¹ * charS q) (charBarX q) (charBarY q)))
      ((2⁻¹ : ℝ≥0∞) • volume) ((2 : ℝ≥0∞) • volume) := by
    have heq : (fun q : CharSpacetime d n ↦
        mkChar (2⁻¹ * charT q) (mkInit (2⁻¹ * charS q) (charBarX q) (charBarY q))) =
        (fun p : ℝ × ℝ × BarX d × BarY n ↦ mkChar p.1 (mkInit p.2.1 p.2.2.1 p.2.2.2)) ∘
        S ∘
        (fun q : CharSpacetime d n ↦
          (charT q, initS (charSlice q), initBarX (charSlice q), initBarY (charSlice q))) := by
      ext q k
      simp [S, charSlice_def]
    rw [heq]
    have hmk' : MeasurePreserving
        (fun p : ℝ × ℝ × BarX d × BarY n ↦ mkChar p.1 (mkInit p.2.1 p.2.2.1 p.2.2.2))
        ((2 : ℝ≥0∞) • volume) ((2 : ℝ≥0∞) • volume) :=
      ⟨hmk.measurable, by rw [Measure.map_smul, hmk.map_eq]; exact hmk.measurable.aemeasurable⟩
    have hsplit' : MeasurePreserving
        (fun q : CharSpacetime d n ↦
          (charT q, initS (charSlice q), initBarX (charSlice q), initBarY (charSlice q)))
        ((2⁻¹ : ℝ≥0∞) • volume) ((2⁻¹ : ℝ≥0∞) • volume) :=
      ⟨hsplit.measurable,
        by rw [Measure.map_smul, hsplit.map_eq]; exact hsplit.measurable.aemeasurable⟩
    exact hmk'.comp (hmp_S.comp hsplit')
  have hcomp : (coneSliceEquiv d n : ℝ × InitSpace d n → Spacetime d n) =
      charToSpacetime ∘
      (fun q : CharSpacetime d n ↦
        mkChar (2⁻¹ * charT q) (mkInit (2⁻¹ * charS q) (charBarX q) (charBarY q))) ∘
      (fun p : ℝ × InitSpace d n ↦ swapLIE (WithLp.toLp 2 p)) := by
    ext ⟨μ, q⟩ k
    simp [swapLIE, charToSpacetime_def, div_eq_inv_mul]
    ring_nf
  rw [hcomp]
  have hmp_swap' : MeasurePreserving (fun p : ℝ × InitSpace d n ↦ swapLIE (WithLp.toLp 2 p))
      ((2⁻¹ : ℝ≥0∞) • volume) ((2⁻¹ : ℝ≥0∞) • volume) :=
    ⟨hmp_swap.measurable,
      by rw [Measure.map_smul, hmp_swap.map_eq]; exact hmp_swap.measurable.aemeasurable⟩
  exact (measurePreserving_charToSpacetime d n).comp (hhalf.comp hmp_swap')

theorem inner_coneSliceEquiv_lorentz {d n : ℕ}
    (μ : ℝ) (q : InitSpace d n) (t : ℝ) (w : InitSpace d n) :
    ⟪coneSliceEquiv d n (μ, q), lorentzFreqEquiv d n (charToSpacetime (mkChar t w))⟫_ℝ =
      (2 * Real.pi)⁻¹ * (t * μ + 2 * Real.pi * ⟪w, initFreqEquiv d n q⟫_ℝ) := by
  have h1 : ⟪coneSliceEquiv d n (μ, q),
        lorentzFreqEquiv d n (charToSpacetime (mkChar t w))⟫_ℝ =
      (2 * Real.pi)⁻¹ *
        (⟪fstX (coneSliceEquiv d n (μ, q)), fstX (charToSpacetime (mkChar t w))⟫_ℝ -
          ⟪sndY (coneSliceEquiv d n (μ, q)), sndY (charToSpacetime (mkChar t w))⟫_ℝ) := by
    rw [lorentzFreqEquiv_apply, inner_smul_right, inner_spacetime_eq, fstX_mkXY, sndY_mkXY,
      inner_neg_right, sub_eq_add_neg]
  have h2 : ⟪fstX (coneSliceEquiv d n (μ, q)), fstX (charToSpacetime (mkChar t w))⟫_ℝ =
      ((initS q + μ) / 2) * (t + initS w) + ⟪initBarX q, initBarX w⟫_ℝ := by
    rw [inner_eq_headCoord_add_tailCoords]
    simp [coneSliceEquiv_apply, charToSpacetime_def]
  have h3 : ⟪sndY (coneSliceEquiv d n (μ, q)), sndY (charToSpacetime (mkChar t w))⟫_ℝ =
      ((initS q - μ) / 2) * (t - initS w) + ⟪initBarY q, initBarY w⟫_ℝ := by
    rw [inner_eq_headCoord_add_tailCoords]
    simp [coneSliceEquiv_apply, charToSpacetime_def]
  have h4 : 2 * Real.pi * ⟪w, initFreqEquiv d n q⟫_ℝ =
      initS w * initS q + ⟪initBarX w, initBarX q⟫_ℝ - ⟪initBarY w, initBarY q⟫_ℝ := by
    have hS : initS (initFreqEquiv d n q) = (2 * Real.pi)⁻¹ * initS q := by
      simp [initFreqEquiv_apply, initS_smul]
    have hX : initBarX (initFreqEquiv d n q) = ((2 * Real.pi)⁻¹ : ℝ) • initBarX q := by
      simp [initFreqEquiv_apply, initBarX_smul]
    have hY : initBarY (initFreqEquiv d n q) = -(((2 * Real.pi)⁻¹ : ℝ) • initBarY q) := by
      simp [initFreqEquiv_apply, initBarY_smul]
    rw [inner_initSpace_eq, hS, hX, hY, inner_neg_right, inner_smul_right, inner_smul_right]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    ring
  rw [h1, h2, h3, h4, real_inner_comm (initBarX q) (initBarX w),
    real_inner_comm (initBarY q) (initBarY w)]
  ring

end Papers.arxiv_2605_05839

end
