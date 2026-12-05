module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Sharma, "Switching Hamiltonian Monte
   Carlo for sampling from mixture distributions", arXiv:2606.13234 (v1),
   https://arxiv.org/abs/2606.13234v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_13234.Defs
public import Papers.arxiv_2606_13234.FokkerPlanckAdjoints
public import Papers.arxiv_2606_13234.GibbsDecay
public import Papers.arxiv_2606_13234.Integrators
public import Papers.arxiv_2606_13234.SebesTaylorStar

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2606_13234.EKernelMoments
import Papers.arxiv_2606_13234.EKernelRegularity
import Papers.arxiv_2606_13234.ErrorExpansionSB
import Papers.arxiv_2606_13234.RegularityClasses

/-!
# Fourth-Order Adjoint Taylor Stripping for the `E` Substep

Fourth-order adjoint Taylor remainder bound for the refreshment-drift kernel `eKernel` paired
against `IsGibbsPolySmooth` densities and general measurable observables `g ∈ L^∞_V` for
A. Sharma, *Switching Hamiltonian Monte Carlo for sampling from mixture distributions*
(`arXiv:2606.13234v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_13234.statePairing_eKernel_sub_taylorEStar_le`: fourth-order `E`-stage
  adjoint Taylor stripping bound via `C_c^∞` mollification, right-derivative Taylor expansion,
  and `opE_adjoint_of_integrable`.

## Source correspondence

`main.tex` (`arXiv:2606.13234v1`):
* Section 5.2 (lines 1218–1376): `E`-step fourth-order Taylor expansion, adjoint duality,
  compactly-supported smooth approximation, and `L^{1,V}` remainder bounds.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped Topology ENNReal NNReal BigOperators InnerProductSpace RealInnerProductSpace ContDiff
  Gradient

namespace Papers.arxiv_2606_13234

section EStripping

variable {d m : ℕ}

private lemma inner_gradient_fst_eq_fderiv {f : RegimeState d m → ℝ}
    (hf : ∀ i, ContDiff ℝ 1 (fun p : PhaseSpace d ↦ f (p, i))) (p : PhaseSpace d) (i : Fin m) :
    ⟪p.2, gradient (fun y ↦ f ((y, p.2), i)) p.1⟫_ℝ =
      fderiv ℝ (fun q : PhaseSpace d ↦ f (q, i)) p (p.2, 0) :=
  inner_gradient_fst_slice_eq_fderiv ((hf i).differentiable one_ne_zero p) p.2

private lemma measurable_opE_of_contDiff {φ lam : ℝ} {f : RegimeState d m → ℝ}
    (hf : ∀ i, ContDiff ℝ 1 (fun p : PhaseSpace d ↦ f (p, i))) :
    Measurable (opE φ lam f) := by
  refine (measurable_regimeState_iff _).mpr fun j ↦ ?_
  have heq : (fun p : PhaseSpace d ↦ opE φ lam f (p, j)) =
      fun p ↦ fderiv ℝ (fun q ↦ f (q, j)) p (p.2, 0) +
        lam * (opR φ f (p, j) - f (p, j)) := funext fun p ↦ by
    rw [opE_apply, inner_gradient_fst_eq_fderiv hf]
  rw [heq]
  have h1m : Measurable (fun p : PhaseSpace d ↦ fderiv ℝ (fun q ↦ f (q, j)) p (p.2, 0)) :=
    (((hf j).continuous_fderiv one_ne_zero).clm_apply
      (continuous_snd.prodMk continuous_const)).measurable
  have h2m : Measurable (fun p : PhaseSpace d ↦ opR φ f (p, j)) := by
    have hcont : Continuous (fun q : PhaseSpace d × EuclideanSpace ℝ (Fin d) ↦
        f ((q.1.1, Real.cos φ • q.1.2 + Real.sin φ • q.2), j)) :=
      (hf j).continuous.comp (by fun_prop)
    exact hcont.stronglyMeasurable.integral_prod_right.measurable
  exact h1m.add (measurable_const.mul (h2m.sub (hf j).continuous.measurable))

private lemma abs_opE_le_of_bounded {a b c φ lam B C_n : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hdisc : c ^ 2 / 4 < a * b) (hlam : 0 ≤ lam) (hB : 0 ≤ B)
    (hCn : ∀ p : PhaseSpace d, ‖p‖ ≤ C_n * lyapunovW a b c p)
    {f : RegimeState d m → ℝ}
    (hf_cd : ∀ i, ContDiff ℝ 1 (fun p : PhaseSpace d ↦ f (p, i)))
    (hf0 : ∀ p i, |f (p, i)| ≤ B)
    (hf1 : ∀ p i, ‖fderiv ℝ (fun q : PhaseSpace d ↦ f (q, i)) p‖ ≤ B)
    (p : PhaseSpace d) (i : Fin m) :
    |opE φ lam f (p, i)| ≤ (C_n * B + 2 * lam * B) * lyapunovW a b c p := by
  have hdrift : |⟪p.2, gradient (fun y ↦ f ((y, p.2), i)) p.1⟫_ℝ| ≤
      C_n * B * lyapunovW a b c p := by
    rw [inner_gradient_fst_eq_fderiv hf_cd, ← Real.norm_eq_abs]
    calc ‖fderiv ℝ (fun q ↦ f (q, i)) p (p.2, 0)‖
        ≤ ‖fderiv ℝ (fun q ↦ f (q, i)) p‖ * ‖(p.2, (0 : EuclideanSpace ℝ (Fin d)))‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ B * ‖p‖ := by
          refine mul_le_mul (hf1 p i) ?_ (norm_nonneg _) hB
          rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg p.2)]
          exact le_max_right ‖p.1‖ ‖p.2‖
      _ ≤ B * (C_n * lyapunovW a b c p) := mul_le_mul_of_nonneg_left (hCn p) hB
      _ = C_n * B * lyapunovW a b c p := by ring
  have hopR : |opR φ f (p, i)| ≤ B := by
    rw [opR_apply, ← Real.norm_eq_abs]
    calc ‖∫ w, f ((p.1, Real.cos φ • p.2 + Real.sin φ • w), i)
            ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))‖
        ≤ ∫ w, ‖f ((p.1, Real.cos φ • p.2 + Real.sin φ • w), i)‖
            ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := norm_integral_le_integral_norm _
      _ ≤ ∫ _, B ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const B)
            (ae_of_all _ fun w ↦ by dsimp only; rw [Real.norm_eq_abs]; exact hf0 _ i)
      _ = B := by simp [integral_const]
  have hW1 : 1 ≤ lyapunovW a b c p := one_le_lyapunovW ha hb hdisc p
  rw [opE_apply]
  calc |⟪p.2, gradient (fun y ↦ f ((y, p.2), i)) p.1⟫_ℝ + lam * (opR φ f (p, i) - f (p, i))|
      ≤ |⟪p.2, gradient (fun y ↦ f ((y, p.2), i)) p.1⟫_ℝ| +
          |lam * (opR φ f (p, i) - f (p, i))| := abs_add_le _ _
    _ ≤ C_n * B * lyapunovW a b c p + lam * (|opR φ f (p, i)| + |f (p, i)|) := by
        rw [abs_mul, abs_of_nonneg hlam]
        exact add_le_add hdrift (mul_le_mul_of_nonneg_left (abs_sub _ _) hlam)
    _ ≤ (C_n * B + 2 * lam * B) * lyapunovW a b c p := by
        have h2 : lam * (|opR φ f (p, i)| + |f (p, i)|) ≤ 2 * lam * B := by
          nlinarith [hopR, hf0 p i]
        nlinarith [mul_nonneg hlam hB, hW1]

private lemma opE_adjoint_of_bounded_gibbs
    {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    {a b c φ lam B : ℝ} (ha : 0 < a) (hb : 0 < b) (hdisc : c ^ 2 / 4 < a * b)
    (h3 : IsAssumption3 U Q a b c) (hφ0 : 0 < φ) (hφpi : φ ≤ Real.pi / 2)
    (hB : 0 ≤ B) {f η : RegimeState d m → ℝ}
    (hf_cd : ∀ i, ContDiff ℝ 1 (fun p : PhaseSpace d ↦ f (p, i)))
    (hf0 : ∀ p i, |f (p, i)| ≤ B)
    (hf1 : ∀ p i, ‖fderiv ℝ (fun q : PhaseSpace d ↦ f (q, i)) p‖ ≤ B)
    (hη : IsGibbsPolySmooth U Q 1 η) :
    statePairing (opE φ lam f) η = statePairing f (opEStar φ lam η) := by
  have hη_in := hη.inL1V h3 ha hb hdisc
  have hη_cd (i : Fin m) : ContDiff ℝ 1 (fun p : PhaseSpace d ↦ η (p, i)) :=
    hη.contDiff_slice (by omega) h3.contDiff_U i
  have hη_int (i : Fin m) : Integrable (fun p : PhaseSpace d ↦ η (p, i)) volume := by
    refine (inL1V_iff.mp hη_in i).mono' (hη_cd i).continuous.aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    exact le_mul_of_one_le_right (abs_nonneg _) (by linarith [lyapunovQuad_nonneg ha hb hdisc p])
  obtain ⟨C_n, _, hCn⟩ := norm_phase_le_mul_lyapunovW (d := d) ha hb hdisc
  have hfg (i : Fin m) : Integrable (fun p : PhaseSpace d ↦ f (p, i) * η (p, i)) volume := by
    refine ((hη_int i).abs.const_mul B).mono'
      ((hf_cd i).continuous.mul (hη_cd i).continuous).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hf0 p i) (abs_nonneg _)
  have hEf (i : Fin m) : Integrable (fun p : PhaseSpace d ↦
      ⟪p.2, gradient (fun y ↦ f ((y, p.2), i)) p.1⟫_ℝ * η (p, i)) volume := by
    have hcont : Continuous (fun p : PhaseSpace d ↦
        ⟪p.2, gradient (fun y ↦ f ((y, p.2), i)) p.1⟫_ℝ * η (p, i)) := by
      have heq : (fun p : PhaseSpace d ↦
          ⟪p.2, gradient (fun y ↦ f ((y, p.2), i)) p.1⟫_ℝ * η (p, i)) =
          fun p ↦ fderiv ℝ (fun q : PhaseSpace d ↦ f (q, i)) p (p.2, 0) * η (p, i) :=
        funext fun p ↦ by rw [inner_gradient_fst_eq_fderiv hf_cd]
      rw [heq]
      exact (((hf_cd i).continuous_fderiv one_ne_zero).clm_apply
        (continuous_snd.prodMk continuous_const)).mul (hη_cd i).continuous
    refine ((inL1V_iff.mp hη_in i).const_mul (C_n * B)).mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    have hgrad_le : |⟪p.2, gradient (fun y ↦ f ((y, p.2), i)) p.1⟫_ℝ| ≤
        C_n * B * (1 + lyapunovQuad a b c p) := by
      rw [inner_gradient_fst_eq_fderiv hf_cd, ← Real.norm_eq_abs]
      calc ‖fderiv ℝ (fun q ↦ f (q, i)) p (p.2, 0)‖
          ≤ ‖fderiv ℝ (fun q ↦ f (q, i)) p‖ * ‖(p.2, (0 : EuclideanSpace ℝ (Fin d)))‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ B * ‖p‖ := by
            refine mul_le_mul (hf1 p i) ?_ (norm_nonneg _) hB
            rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg p.2)]
            exact le_max_right ‖p.1‖ ‖p.2‖
        _ ≤ B * (C_n * lyapunovW a b c p) := mul_le_mul_of_nonneg_left (hCn p) hB
        _ = C_n * B * (1 + lyapunovQuad a b c p) := by rw [lyapunovW_apply]; ring
    rw [Real.norm_eq_abs, abs_mul]
    calc |⟪p.2, gradient (fun y ↦ f ((y, p.2), i)) p.1⟫_ℝ| * |η (p, i)|
        ≤ (C_n * B * (1 + lyapunovQuad a b c p)) * |η (p, i)| :=
          mul_le_mul_of_nonneg_right hgrad_le (abs_nonneg _)
      _ = C_n * B * (|η (p, i)| * (1 + lyapunovQuad a b c p)) := by ring
  have hEg (i : Fin m) : Integrable (fun p : PhaseSpace d ↦
      f (p, i) * ⟪p.2, gradient (fun y ↦ η ((y, p.2), i)) p.1⟫_ℝ) volume := by
    have hcont : Continuous (fun p : PhaseSpace d ↦
        f (p, i) * ⟪p.2, gradient (fun y ↦ η ((y, p.2), i)) p.1⟫_ℝ) := by
      have heq : (fun p : PhaseSpace d ↦
          f (p, i) * ⟪p.2, gradient (fun y ↦ η ((y, p.2), i)) p.1⟫_ℝ) =
          fun p ↦ f (p, i) * fderiv ℝ (fun q : PhaseSpace d ↦ η (q, i)) p (p.2, 0) :=
        funext fun p ↦ by rw [inner_gradient_fst_eq_fderiv hη_cd]
      rw [heq]
      exact (hf_cd i).continuous.mul
        (((hη_cd i).continuous_fderiv one_ne_zero).clm_apply
          (continuous_snd.prodMk continuous_const))
    have hgrad_int := hη.integrable_grad_x_mul_W (by omega) h3 ha hb hdisc i
    refine (hgrad_int.const_mul (B * C_n)).mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hinner : |⟪p.2, gradient (fun y ↦ η ((y, p.2), i)) p.1⟫_ℝ| ≤
        ‖p.2‖ * ‖gradient (fun y ↦ η ((y, p.2), i)) p.1‖ := abs_real_inner_le_norm _ _
    have hp2 : ‖p.2‖ ≤ C_n * lyapunovW a b c p :=
      (le_max_right ‖p.1‖ ‖p.2‖).trans (hCn p)
    calc |f (p, i)| * |⟪p.2, gradient (fun y ↦ η ((y, p.2), i)) p.1⟫_ℝ|
        ≤ B * (‖p.2‖ * ‖gradient (fun y ↦ η ((y, p.2), i)) p.1‖) :=
          mul_le_mul (hf0 p i) hinner (abs_nonneg _) hB
      _ ≤ B * (C_n * lyapunovW a b c p * ‖gradient (fun y ↦ η ((y, p.2), i)) p.1‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp2 (norm_nonneg _)) hB
      _ = B * C_n * (‖gradient (fun y ↦ η ((y, p.2), i)) p.1‖ * lyapunovW a b c p) := by ring
  exact opE_adjoint_of_integrable hφ0 hφpi lam hf_cd hη_cd hfg hEf hEg
    (integrable_opR_prod_of_bdd_left (fun i ↦ (hf_cd i).continuous.measurable)
      (fun ⟨p, i⟩ ↦ hf0 p i) hη_int)

private lemma continuousOn_opE_eKernel_of_smooth {lam : ℝ} (hlam : 0 ≤ lam) (φ : ℝ)
    {f : RegimeState d m → ℝ}
    (hf_cd : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun p : PhaseSpace d ↦ f (p, i)))
    (hf_supp : ∀ i, HasCompactSupport (fun p : PhaseSpace d ↦ f (p, i)))
    (p : PhaseSpace d) (i : Fin m) :
    ContinuousOn (fun u ↦ opE φ lam (markovStepOp (eKernel lam φ u) f) (p, i)) (Icc 0 1) := by
  have hreg2 : IsSmoothCompactXPoly 2 0 f :=
    (inMixedClass_of_contDiff_hasCompactSupport 2 hf_cd hf_supp).isSmoothCompactXPoly
  have hregE := hreg2.opE φ lam
  obtain ⟨K_e, _, hKe⟩ := abs_eKernelPhase_sub_id_le lam φ
    (isSmoothCompactXPoly_iff_slice.mp hregE i) hlam
  obtain ⟨K_m, _, hKm⟩ := integral_one_add_norm_pow_eKernelPhase_le (d := d) lam φ
    hlam zero_le_one 2
  obtain ⟨hcdE, _, hbdE⟩ := (isSmoothCompactXPoly_def 1 1 (opE φ lam f)).mp hregE
  obtain ⟨CE, _, hCE⟩ := hbdE 0 (Nat.zero_le 1)
  have hEm : ∀ j, Measurable (fun q : PhaseSpace d ↦ opE φ lam f (q, j)) :=
    fun j ↦ (hcdE j).continuous.measurable
  have hEp : ∀ (q : PhaseSpace d) (j : Fin m), |opE φ lam f (q, j)| ≤ CE * (1 + ‖q‖) ^ 1 :=
    fun q j ↦ by simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hCE q j
  refine ContinuousOn.congr (f := fun u ↦ markovStepOp (eKernel lam φ u) (opE φ lam f) (p, i)) ?_
    (fun u hu ↦ (markovStepOp_eKernel_opE_comm hlam φ hu hf_cd hf_supp (p, i)).symm)
  have hstep : ∀ u₁ ∈ Icc (0 : ℝ) 1, ∀ u₂ ∈ Icc (0 : ℝ) 1, u₁ ≤ u₂ →
      |markovStepOp (eKernel lam φ u₂) (opE φ lam f) (p, i) -
        markovStepOp (eKernel lam φ u₁) (opE φ lam f) (p, i)| ≤
        K_e * K_m * (1 + ‖p‖) ^ 2 * (u₂ - u₁) := fun u₁ hu₁ u₂ hu₂ hle ↦ by
    let δ := u₂ - u₁
    have hδ0 : 0 ≤ δ := sub_nonneg.mpr hle
    have hδ1 : δ ≤ 1 := by linarith [hu₁.1, hu₂.2]
    have hc := markovStepOp_eKernel_comp_of_poly (φ := φ) hlam hδ0 hu₁.1 hEm hEp (p, i)
    rw [show δ + u₁ = u₂ by dsimp only [δ]; ring] at hc
    rw [hc, markovStepOp_eKernel_eq_eKernelPhase, markovStepOp_eKernel_eq_eKernelPhase,
      markovStepOp_apply, markovStepOp_apply]
    simp_rw [markovStepOp_eKernel_eq_eKernelPhase]
    obtain ⟨K₁, _, hK₁⟩ := integral_one_add_norm_pow_eKernelPhase_le (d := d) lam φ hlam
      zero_le_one 1
    have hi1 : Integrable (fun q ↦ markovStepOp (eKernelPhase (d := d) lam φ δ)
        (fun v ↦ opE φ lam f (v, i)) q) (eKernelPhase (d := d) lam φ u₁ p) := by
      refine integrable_eKernelPhase_of_poly hu₁.1 p
        ((hEm i).stronglyMeasurable.integral_kernel.measurable)
        (C := |CE| * K₁) (deg := 1) fun q ↦ ?_
      rw [markovStepOp_apply, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hd1 : Integrable (fun v : PhaseSpace d ↦ |CE| * (1 + ‖v‖) ^ 1)
          (eKernelPhase (d := d) lam φ δ q) :=
        integrable_eKernelPhase_of_poly hδ0 q (by fun_prop) (C := |CE|) (deg := 1)
          fun v ↦ by rw [abs_of_nonneg (by positivity)]
      calc ∫ v, ‖opE φ lam f (v, i)‖ ∂eKernelPhase (d := d) lam φ δ q
          ≤ ∫ v, |CE| * (1 + ‖v‖) ^ 1 ∂eKernelPhase (d := d) lam φ δ q :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hd1
              (ae_of_all _ fun v ↦ by
                dsimp only; rw [Real.norm_eq_abs]
                exact (hEp v i).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))
        _ = |CE| * ∫ v, (1 + ‖v‖) ^ 1 ∂eKernelPhase (d := d) lam φ δ q := integral_const_mul _ _
        _ ≤ |CE| * (K₁ * (1 + ‖q‖) ^ 1) :=
            mul_le_mul_of_nonneg_left (hK₁ δ ⟨hδ0, hδ1⟩ q) (abs_nonneg _)
        _ = |CE| * K₁ * (1 + ‖q‖) ^ 1 := by ring
    have hi0 : Integrable (fun q ↦ opE φ lam f (q, i)) (eKernelPhase (d := d) lam φ u₁ p) :=
      integrable_eKernelPhase_of_poly hu₁.1 p (hEm i) (fun q ↦ hEp q i)
    rw [← integral_sub hi1 hi0, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hdom : Integrable (fun q : PhaseSpace d ↦ K_e * δ * (1 + ‖q‖) ^ 2)
        (eKernelPhase (d := d) lam φ u₁ p) :=
      integrable_eKernelPhase_of_poly hu₁.1 p (by fun_prop) (C := K_e * δ) (deg := 2)
        fun q ↦ by rw [abs_of_nonneg (by positivity)]
    calc ∫ q, ‖markovStepOp (eKernelPhase (d := d) lam φ δ) (fun v ↦ opE φ lam f (v, i)) q -
            opE φ lam f (q, i)‖ ∂eKernelPhase (d := d) lam φ u₁ p
        ≤ ∫ q, K_e * δ * (1 + ‖q‖) ^ 2 ∂eKernelPhase (d := d) lam φ u₁ p :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hdom
            (ae_of_all _ fun q ↦ by dsimp only; rw [Real.norm_eq_abs]; exact hKe δ hδ0 hδ1 q)
      _ = K_e * δ * ∫ q, (1 + ‖q‖) ^ 2 ∂eKernelPhase (d := d) lam φ u₁ p := integral_const_mul _ _
      _ ≤ K_e * δ * (K_m * (1 + ‖p‖) ^ 2) :=
          mul_le_mul_of_nonneg_left (hKm u₁ hu₁ p) (by positivity)
      _ = K_e * K_m * (1 + ‖p‖) ^ 2 * δ := by ring
  let L_e := K_e * K_m * (1 + ‖p‖) ^ 2
  have hLe0 : 0 ≤ L_e := by positivity
  refine Metric.continuousOn_iff.mpr fun u hu ε hε ↦
    ⟨ε / (L_e + 1), div_pos hε (by linarith), fun u' hu' hd ↦ ?_⟩
  rw [Real.dist_eq] at hd ⊢
  have hbd : |markovStepOp (eKernel lam φ u') (opE φ lam f) (p, i) -
      markovStepOp (eKernel lam φ u) (opE φ lam f) (p, i)| ≤ L_e * |u' - u| := by
    rcases le_total u u' with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; exact hstep u hu u' hu' hle
    · rw [abs_sub_comm, abs_sub_comm u' u, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hstep u' hu' u hu hle
  calc _ ≤ L_e * |u' - u| := hbd
    _ < (L_e + 1) * (ε / (L_e + 1)) := by nlinarith [abs_nonneg (u' - u)]
    _ = ε := mul_div_cancel₀ ε (by linarith)

private lemma continuousOn_statePairing_eKernel_of_smooth
    {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    {a b c lam φ : ℝ} (ha : 0 < a) (hb : 0 < b) (hdisc : c ^ 2 / 4 < a * b)
    (h3 : IsAssumption3 U Q a b c) (hlam : 0 ≤ lam)
    {f η' : RegimeState d m → ℝ}
    (hf_cd : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun p : PhaseSpace d ↦ f (p, i)))
    (hf_supp : ∀ i, HasCompactSupport (fun p : PhaseSpace d ↦ f (p, i)))
    (hη' : IsGibbsPolySmooth U Q 0 η') :
    ContinuousOn (fun r ↦ statePairing (markovStepOp (eKernel lam φ r) f) η') (Icc 0 1) := by
  obtain ⟨B, hB, hBr⟩ := contDiff_markovStepOp_eKernel_bounded lam φ hf_cd hf_supp
  obtain ⟨C_n, _, hCn⟩ := norm_phase_le_mul_lyapunovW (d := d) ha hb hdisc
  have hV0 := lyapunovQuad_nonneg (d := d) ha hb hdisc
  have hf_meas : Measurable f := (measurable_regimeState_iff f).mpr fun i ↦
    (hf_cd i).continuous.measurable
  have hη'_in := hη'.inL1V h3 ha hb hdisc
  have hη'_meas (i : Fin m) :
      AEStronglyMeasurable (fun p : PhaseSpace d ↦ η' (p, i)) volume :=
    (hη'.contDiff_slice (by omega) h3.contDiff_U i).continuous.aestronglyMeasurable
  let L_c : ℝ := (C_n * B + 2 * lam * B) * normL1V (lyapunovQuad a b c) η'
  have hLc0 : 0 ≤ L_c := mul_nonneg (by positivity) (normL1V_nonneg hV0 η')
  refine Metric.continuousOn_iff.mpr fun r hr ε hε ↦
    ⟨ε / (L_c + 1), div_pos hε (by linarith), fun r' hr' hd ↦ ?_⟩
  rw [Real.dist_eq] at hd ⊢
  have hdiff_pt : ∀ z : RegimeState d m,
      |markovStepOp (eKernel lam φ r') f z - markovStepOp (eKernel lam φ r) f z| ≤
        ((C_n * B + 2 * lam * B) * |r' - r|) * lyapunovW a b c z.1 := fun ⟨p, i⟩ ↦ by
    have h1 := markovStepOp_eKernel_sub_eq_integral hlam φ hr'.1 hr'.2 hf_cd hf_supp (p, i)
    have h2 := markovStepOp_eKernel_sub_eq_integral hlam φ hr.1 hr.2 hf_cd hf_supp (p, i)
    have hcont_opE := continuousOn_opE_eKernel_of_smooth hlam φ hf_cd hf_supp p i
    have hint_t (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : IntervalIntegrable
        (fun u ↦ opE φ lam (markovStepOp (eKernel lam φ u) f) (p, i)) volume 0 t :=
      (hcont_opE.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have hsub2 : markovStepOp (eKernel lam φ r') f (p, i) -
        markovStepOp (eKernel lam φ r) f (p, i) =
        ∫ u in r..r', opE φ lam (markovStepOp (eKernel lam φ u) f) (p, i) := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals (hint_t r hr)
        ((hint_t r hr).symm.trans (hint_t r' hr'))
      linarith
    rw [hsub2, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (C_n * B + 2 * lam * B) *
        lyapunovW a b c p) fun u hu ↦ ?_).trans_eq (by ring)
    have hu1 : u ∈ Icc (0 : ℝ) 1 := by
      rcases Set.mem_uIoc.mp hu with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
      · exact ⟨hr.1.trans hlo.le, hhi.trans hr'.2⟩
      · exact ⟨hr'.1.trans hlo.le, hhi.trans hr.2⟩
    rw [Real.norm_eq_abs]
    exact abs_opE_le_of_bounded ha hb hdisc hlam hB hCn
      (fun j ↦ (hBr u hu1 j).1.of_le (by norm_num))
      (fun q j ↦ ((hBr u hu1 j).2 q).1) (fun q j ↦ ((hBr u hu1 j).2 q).2.1) p i
  have h1i (i : Fin m) : Integrable (fun p : PhaseSpace d ↦
      markovStepOp (eKernel lam φ r') f (p, i) * η' (p, i)) volume :=
    integrable_mul_of_le_lyapunovW ha hb hdisc hB
      (hf_meas.stronglyMeasurable.integral_kernel.measurable)
      (fun ⟨p, j⟩ ↦ ((hBr r' hr' j).2 p).1.trans (le_mul_of_one_le_right hB
        (one_le_lyapunovW ha hb hdisc p))) hη'_in hη'_meas i
  have h2i (i : Fin m) : Integrable (fun p : PhaseSpace d ↦
      markovStepOp (eKernel lam φ r) f (p, i) * η' (p, i)) volume :=
    integrable_mul_of_le_lyapunovW ha hb hdisc hB
      (hf_meas.stronglyMeasurable.integral_kernel.measurable)
      (fun ⟨p, j⟩ ↦ ((hBr r hr j).2 p).1.trans (le_mul_of_one_le_right hB
        (one_le_lyapunovW ha hb hdisc p))) hη'_in hη'_meas i
  rw [← statePairing_sub_left h1i h2i]
  have hbd := abs_statePairing_le_of_le_lyapunovW ha hb hdisc (by positivity)
    ((hf_meas.stronglyMeasurable.integral_kernel.measurable).sub
      (hf_meas.stronglyMeasurable.integral_kernel.measurable))
    hdiff_pt hη'_in hη'_meas
  calc _ ≤ L_c * |r' - r| := hbd.trans_eq (by dsimp only [L_c]; ring)
    _ < (L_c + 1) * (ε / (L_c + 1)) := by nlinarith [abs_nonneg (r' - r)]
    _ = ε := mul_div_cancel₀ ε (by linarith)

private lemma statePairing_eKernel_taylor_eq_of_smooth
    {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    {a b c lam φ s : ℝ} (ha : 0 < a) (hb : 0 < b) (hdisc : c ^ 2 / 4 < a * b)
    (h3 : IsAssumption3 U Q a b c) (hlam : 0 ≤ lam) (hφ0 : 0 < φ) (hφpi : φ ≤ Real.pi / 2)
    (hs : s ∈ Icc (0 : ℝ) 1) {f η : RegimeState d m → ℝ}
    (hf_cd : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun p : PhaseSpace d ↦ f (p, i)))
    (hf_supp : ∀ i, HasCompactSupport (fun p : PhaseSpace d ↦ f (p, i)))
    (hη : IsGibbsPolySmooth U Q 4 η) :
    statePairing (markovStepOp (eKernel lam φ s) f) η -
        statePairing f (taylorEStar φ lam s η) =
      ∫ r in (0 : ℝ)..s, ((s - r) ^ 3 / 6) *
        statePairing (markovStepOp (eKernel lam φ r) f) ((opEStar φ lam)^[4] η) := by
  have hη1 : IsGibbsPolySmooth U Q 3 (opEStar φ lam η) :=
    hη.opEStar (by omega) h3.contDiff_U hφ0 hφpi
  have hη2 : IsGibbsPolySmooth U Q 2 ((opEStar φ lam)^[2] η) :=
    hη1.opEStar (by omega) h3.contDiff_U hφ0 hφpi
  have hη3 : IsGibbsPolySmooth U Q 1 ((opEStar φ lam)^[3] η) :=
    hη2.opEStar (by omega) h3.contDiff_U hφ0 hφpi
  have hη4 : IsGibbsPolySmooth U Q 0 ((opEStar φ lam)^[4] η) :=
    hη3.opEStar (by omega) h3.contDiff_U hφ0 hφpi
  obtain ⟨B, hB, hBr⟩ := contDiff_markovStepOp_eKernel_bounded lam φ hf_cd hf_supp
  obtain ⟨C_n, _, hCn⟩ := norm_phase_le_mul_lyapunovW (d := d) ha hb hdisc
  obtain ⟨c_lo, hc_lo, _, _, hcoer⟩ := lyapunovQuad_coercive (d := d) ha hb hdisc
  let γ_W : ℝ := 2 * max 1 c_lo⁻¹
  have hγ_W0 : 0 ≤ γ_W := by dsimp only [γ_W]; positivity
  have hW_lower (p : PhaseSpace d) : (1 + ‖p‖) ^ 2 ≤ γ_W * lyapunovW a b c p := by
    rw [lyapunovW_apply]
    have hsq : ‖p‖ ^ 2 ≤ c_lo⁻¹ * lyapunovQuad a b c p := by
      have hmul := mul_le_mul_of_nonneg_left (hcoer p).1 (inv_nonneg.mpr hc_lo.le)
      rw [← mul_assoc, inv_mul_cancel₀ hc_lo.ne', one_mul] at hmul
      exact (norm_phase_sq_le p).trans hmul
    have hVp := lyapunovQuad_nonneg ha hb hdisc p
    have h1 : 2 ≤ γ_W := by dsimp only [γ_W]; linarith [le_max_left (1 : ℝ) c_lo⁻¹]
    have h2 : 2 * c_lo⁻¹ ≤ γ_W := by dsimp only [γ_W]; linarith [le_max_right (1 : ℝ) c_lo⁻¹]
    nlinarith [sq_nonneg (1 - ‖p‖)]
  have hV0 := lyapunovQuad_nonneg (d := d) ha hb hdisc
  have hf_meas : Measurable f := (measurable_regimeState_iff f).mpr fun i ↦
    (hf_cd i).continuous.measurable
  have hf_poly : ∀ (p : PhaseSpace d) (i : Fin m), |f (p, i)| ≤ B * (1 + ‖p‖) ^ 0 := fun p i ↦ by
    have h0 := ((hBr 0 ⟨le_rfl, zero_le_one⟩ i).2 p).1
    rw [markovStepOp_apply, eKernel_zero, Kernel.id_apply, integral_dirac] at h0
    simpa only [pow_zero, mul_one] using h0
  let G : ℕ → ℝ → ℝ := fun k r ↦
    statePairing (markovStepOp (eKernel lam φ r) f) ((opEStar φ lam)^[k] η)
  have hderiv_gen : ∀ {η' : RegimeState d m → ℝ}, IsGibbsPolySmooth U Q 1 η' →
      ∀ r ∈ Ioo (0 : ℝ) s,
        HasDerivWithinAt (fun t ↦ statePairing (markovStepOp (eKernel lam φ t) f) η')
          (statePairing (markovStepOp (eKernel lam φ r) f) (opEStar φ lam η')) (Ioi r) r := by
    intro η' hη' r hr
    have hr1 : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.le.trans hs.2⟩
    have hη'_in := hη'.inL1V h3 ha hb hdisc
    have hη'_meas (i : Fin m) :
        AEStronglyMeasurable (fun p : PhaseSpace d ↦ η' (p, i)) volume :=
      (hη'.contDiff_slice (by omega) h3.contDiff_U i).continuous.aestronglyMeasurable
    have hadj : statePairing (opE φ lam (markovStepOp (eKernel lam φ r) f)) η' =
        statePairing (markovStepOp (eKernel lam φ r) f) (opEStar φ lam η') :=
      opE_adjoint_of_bounded_gibbs ha hb hdisc h3 hφ0 hφpi hB
        (fun i ↦ (hBr r hr1 i).1.of_le (by norm_num))
        (fun p i ↦ ((hBr r hr1 i).2 p).1) (fun p i ↦ ((hBr r hr1 i).2 p).2.1) hη'
    rw [← hadj, hasDerivWithinAt_iff_tendsto_slope,
      show Ioi r \ {r} = Ioi r from Set.sdiff_singleton_eq_self (notMem_Ioi.mpr le_rfl)]
    have hK_all : ∀ i : Fin m, ∃ K : ℝ, 0 ≤ K ∧ ∀ δ ∈ Icc (0 : ℝ) 1, ∀ p : PhaseSpace d,
        |markovStepOp (eKernelPhase (d := d) lam φ δ)
            (fun q ↦ markovStepOp (eKernel lam φ r) f (q, i)) p -
          markovStepOp (eKernel lam φ r) f (p, i) -
          δ * opE φ lam (markovStepOp (eKernel lam φ r) f) (p, i)| ≤
          K * δ ^ 2 * (1 + ‖p‖) ^ 2 := fun i ↦ by
      obtain ⟨K, hK0, hK⟩ := abs_eKernelPhase_sub_opE_le_of_bounded hlam φ (hBr r hr1 i).1 hB
        (fun q ↦ ((hBr r hr1 i).2 q).1) (fun q ↦ ((hBr r hr1 i).2 q).2.1)
        (fun q ↦ ((hBr r hr1 i).2 q).2.2)
      refine ⟨K, hK0, fun δ hδ p ↦ ?_⟩
      have heq := inner_gradient_fst_eq_fderiv (fun j ↦ (hBr r hr1 j).1.of_le (by norm_num)) p i
      simpa only [opE_apply, opR_apply, heq] using hK δ hδ p
    choose K_fn hK_nn hK_bd using hK_all
    let K_tot : ℝ := ∑ i : Fin m, K_fn i
    have hKtot0 : 0 ≤ K_tot := Finset.sum_nonneg fun i _ ↦ hK_nn i
    let C_slope : ℝ := K_tot * γ_W * normL1V (lyapunovQuad a b c) η'
    have hCs0 : 0 ≤ C_slope := mul_nonneg (mul_nonneg hKtot0 hγ_W0) (normL1V_nonneg hV0 η')
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hnhds : Ioo r (r + min 1 (ε / (C_slope + 1))) ∈ 𝓝[>] r :=
      Ioo_mem_nhdsGT (lt_add_of_pos_right r (lt_min zero_lt_one (div_pos hε (by linarith))))
    filter_upwards [hnhds] with t ht
    rw [Real.dist_eq, slope_def_field]
    let δ := t - r
    have hδ_pos : 0 < δ := sub_pos.mpr ht.1
    have hδ_le1 : δ ≤ 1 := by linarith [ht.2, min_le_left (1 : ℝ) (ε / (C_slope + 1))]
    have hδ_lt : δ < ε / (C_slope + 1) :=
      lt_of_lt_of_le (by linarith [ht.2]) (min_le_right (1 : ℝ) (ε / (C_slope + 1)))
    have hfr_int (i : Fin m) : Integrable (fun p : PhaseSpace d ↦
        markovStepOp (eKernel lam φ r) f (p, i) * η' (p, i)) volume :=
      integrable_mul_of_le_lyapunovW ha hb hdisc hB
        (hf_meas.stronglyMeasurable.integral_kernel.measurable)
        (fun ⟨p, j⟩ ↦ ((hBr r hr1 j).2 p).1.trans (le_mul_of_one_le_right hB
          (one_le_lyapunovW ha hb hdisc p))) hη'_in hη'_meas i
    have hft_int (i : Fin m) : Integrable (fun p : PhaseSpace d ↦
        markovStepOp (eKernel lam φ t) f (p, i) * η' (p, i)) volume := by
      have hcomp_t : ∀ z, markovStepOp (eKernel lam φ t) f z =
          markovStepOp (eKernel lam φ δ) (markovStepOp (eKernel lam φ r) f) z := fun z ↦ by
        have h := markovStepOp_eKernel_comp_of_poly (φ := φ) hlam hr1.1 hδ_pos.le
          (fun j ↦ (hf_cd j).continuous.measurable) hf_poly z
        rwa [show r + δ = t by dsimp only [δ]; ring] at h
      have hft_bd : ∀ z : RegimeState d m, |markovStepOp (eKernel lam φ t) f z| ≤
          B * lyapunovW a b c z.1 := fun ⟨p, j⟩ ↦ by
        rw [hcomp_t (p, j), markovStepOp_eKernel_eq_eKernelPhase, markovStepOp_apply,
          ← Real.norm_eq_abs]
        calc ‖∫ q, markovStepOp (eKernel lam φ r) f (q, j) ∂eKernelPhase (d := d) lam φ δ p‖
            ≤ ∫ q, ‖markovStepOp (eKernel lam φ r) f (q, j)‖ ∂eKernelPhase (d := d) lam φ δ p :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ _, B ∂eKernelPhase (d := d) lam φ δ p :=
              integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const B)
                (ae_of_all _ fun q ↦ by
                  dsimp only; rw [Real.norm_eq_abs]; exact ((hBr r hr1 j).2 q).1)
          _ = B := by simp [integral_const]
          _ ≤ B * lyapunovW a b c p := le_mul_of_one_le_right hB (one_le_lyapunovW ha hb hdisc p)
      exact integrable_mul_of_le_lyapunovW ha hb hdisc hB
        (hf_meas.stronglyMeasurable.integral_kernel.measurable) hft_bd hη'_in hη'_meas i
    have hmeas_E : Measurable (opE φ lam (markovStepOp (eKernel lam φ r) f)) :=
      measurable_opE_of_contDiff fun j ↦ (hBr r hr1 j).1.of_le (by norm_num)
    have hEf_int (i : Fin m) : Integrable (fun p : PhaseSpace d ↦
        opE φ lam (markovStepOp (eKernel lam φ r) f) (p, i) * η' (p, i)) volume :=
      integrable_mul_of_le_lyapunovW ha hb hdisc (by positivity) hmeas_E
        (fun ⟨p, j⟩ ↦ abs_opE_le_of_bounded ha hb hdisc hlam hB hCn
          (fun k ↦ (hBr r hr1 k).1.of_le (by norm_num))
          (fun q k ↦ ((hBr r hr1 k).2 q).1) (fun q k ↦ ((hBr r hr1 k).2 q).2.1) p j)
        hη'_in hη'_meas i
    have hdiff_eq : (statePairing (markovStepOp (eKernel lam φ t) f) η' -
        statePairing (markovStepOp (eKernel lam φ r) f) η') / δ -
        statePairing (opE φ lam (markovStepOp (eKernel lam φ r) f)) η' =
        statePairing (fun z ↦ (markovStepOp (eKernel lam φ t) f z -
          markovStepOp (eKernel lam φ r) f z) / δ -
          opE φ lam (markovStepOp (eKernel lam φ r) f) z) η' := by
      have hstep1 : (statePairing (markovStepOp (eKernel lam φ t) f) η' -
          statePairing (markovStepOp (eKernel lam φ r) f) η') / δ =
          statePairing (δ⁻¹ • (markovStepOp (eKernel lam φ t) f -
            markovStepOp (eKernel lam φ r) f)) η' := by
        rw [statePairing_smul_left, statePairing_sub_left hft_int hfr_int, div_eq_inv_mul]
      rw [hstep1, ← statePairing_sub_left (fun i ↦ by
        refine (((hft_int i).sub (hfr_int i)).const_mul δ⁻¹).congr (ae_of_all _ fun p ↦ ?_)
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring) hEf_int]
      congr 1; funext z; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
    rw [hdiff_eq]
    have hpt_slope : ∀ z : RegimeState d m,
        |(markovStepOp (eKernel lam φ t) f z - markovStepOp (eKernel lam φ r) f z) / δ -
          opE φ lam (markovStepOp (eKernel lam φ r) f) z| ≤
          (K_tot * γ_W * δ) * lyapunovW a b c z.1 := fun ⟨p, i⟩ ↦ by
      have hcomp := markovStepOp_eKernel_comp_of_poly (φ := φ) hlam hr1.1 hδ_pos.le
        (fun j ↦ (hf_cd j).continuous.measurable) hf_poly (p, i)
      rw [show r + δ = t by dsimp only [δ]; ring] at hcomp
      rw [hcomp, markovStepOp_eKernel_eq_eKernelPhase]
      have hKi : K_fn i ≤ K_tot := Finset.single_le_sum (fun j _ ↦ hK_nn j) (Finset.mem_univ i)
      have hbd_i := hK_bd i δ ⟨hδ_pos.le, hδ_le1⟩ p
      have hdiv : |(markovStepOp (eKernelPhase (d := d) lam φ δ)
            (fun q ↦ markovStepOp (eKernel lam φ r) f (q, i)) p -
          markovStepOp (eKernel lam φ r) f (p, i)) / δ -
          opE φ lam (markovStepOp (eKernel lam φ r) f) (p, i)| =
          |markovStepOp (eKernelPhase (d := d) lam φ δ)
            (fun q ↦ markovStepOp (eKernel lam φ r) f (q, i)) p -
          markovStepOp (eKernel lam φ r) f (p, i) -
          δ * opE φ lam (markovStepOp (eKernel lam φ r) f) (p, i)| / δ := by
        have hsub : (markovStepOp (eKernelPhase (d := d) lam φ δ)
              (fun q ↦ markovStepOp (eKernel lam φ r) f (q, i)) p -
            markovStepOp (eKernel lam φ r) f (p, i)) / δ -
            opE φ lam (markovStepOp (eKernel lam φ r) f) (p, i) =
            (markovStepOp (eKernelPhase (d := d) lam φ δ)
              (fun q ↦ markovStepOp (eKernel lam φ r) f (q, i)) p -
            markovStepOp (eKernel lam φ r) f (p, i) -
            δ * opE φ lam (markovStepOp (eKernel lam φ r) f) (p, i)) / δ := by
          field_simp [hδ_pos.ne']
        rw [hsub, abs_div, abs_of_pos hδ_pos]
      rw [hdiv]
      calc _ ≤ (K_fn i * δ ^ 2 * (1 + ‖p‖) ^ 2) / δ := div_le_div_of_nonneg_right hbd_i hδ_pos.le
        _ = K_fn i * δ * (1 + ‖p‖) ^ 2 := by field_simp [hδ_pos.ne']
        _ ≤ K_tot * δ * (γ_W * lyapunovW a b c p) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hKi hδ_pos.le) (hW_lower p)
              (by positivity) (by positivity)
        _ = K_tot * γ_W * δ * lyapunovW a b c p := by ring
    have hmeas_sl : Measurable (fun z ↦ (markovStepOp (eKernel lam φ t) f z -
        markovStepOp (eKernel lam φ r) f z) / δ -
        opE φ lam (markovStepOp (eKernel lam φ r) f) z) :=
      ((hf_meas.stronglyMeasurable.integral_kernel.measurable.sub
        hf_meas.stronglyMeasurable.integral_kernel.measurable).div_const δ).sub hmeas_E
    have hbd_sl := abs_statePairing_le_of_le_lyapunovW ha hb hdisc (by positivity) hmeas_sl
      hpt_slope hη'_in hη'_meas
    calc |statePairing (fun z ↦ (markovStepOp (eKernel lam φ t) f z -
            markovStepOp (eKernel lam φ r) f z) / δ -
            opE φ lam (markovStepOp (eKernel lam φ r) f) z) η'|
        ≤ C_slope * δ := hbd_sl.trans_eq (by dsimp only [C_slope]; ring)
      _ < (C_slope + 1) * (ε / (C_slope + 1)) := by nlinarith
      _ = ε := mul_div_cancel₀ ε (by linarith)
  have hsubIcc : Icc (0 : ℝ) s ⊆ Icc 0 1 := Icc_subset_Icc_right hs.2
  have hftc := fourth_order_ftc_taylor_right hs.1 (G 0) (G 1) (G 2) (G 3) (G 4)
    ((continuousOn_statePairing_eKernel_of_smooth ha hb hdisc h3 hlam hf_cd hf_supp
      (hη.mono (by omega))).mono hsubIcc)
    ((continuousOn_statePairing_eKernel_of_smooth ha hb hdisc h3 hlam hf_cd hf_supp
      (hη1.mono (by omega))).mono hsubIcc)
    ((continuousOn_statePairing_eKernel_of_smooth ha hb hdisc h3 hlam hf_cd hf_supp
      (hη2.mono (by omega))).mono hsubIcc)
    ((continuousOn_statePairing_eKernel_of_smooth ha hb hdisc h3 hlam hf_cd hf_supp
      (hη3.mono (by omega))).mono hsubIcc)
    ((continuousOn_statePairing_eKernel_of_smooth ha hb hdisc h3 hlam hf_cd hf_supp
      hη4).mono hsubIcc)
    (fun r hr ↦ hderiv_gen (hη.mono (by omega)) r hr)
    (fun r hr ↦ hderiv_gen (hη1.mono (by omega)) r hr)
    (fun r hr ↦ hderiv_gen (hη2.mono (by omega)) r hr)
    (fun r hr ↦ hderiv_gen hη3 r hr)
  have hGk0 (k : ℕ) : G k 0 = statePairing f ((opEStar φ lam)^[k] η) := by
    dsimp only [G]
    congr 1; funext z; rw [markovStepOp_apply, eKernel_zero, Kernel.id_apply, integral_dirac]
  have hf_int_k (k : ℕ) (hk : IsGibbsPolySmooth U Q 0 ((opEStar φ lam)^[k] η)) (i : Fin m) :
      Integrable (fun p : PhaseSpace d ↦ f (p, i) * ((opEStar φ lam)^[k] η) (p, i)) volume :=
    integrable_mul_of_le_lyapunovW ha hb hdisc hB hf_meas
      (fun ⟨p, j⟩ ↦ by
        have h0 := hf_poly p j; simp only [pow_zero, mul_one] at h0
        exact h0.trans (le_mul_of_one_le_right hB (one_le_lyapunovW ha hb hdisc p)))
      (hk.inL1V h3 ha hb hdisc)
      (fun j ↦ (hk.contDiff_slice (by omega) h3.contDiff_U j).continuous.aestronglyMeasurable) i
  have hT_eq : statePairing f (taylorEStar φ lam s η) =
      G 0 0 + s * G 1 0 + (s ^ 2 / 2) * G 2 0 + (s ^ 3 / 6) * G 3 0 := by
    rw [hGk0 0, hGk0 1, hGk0 2, hGk0 3]
    have h0 : ∀ i : Fin m, Integrable (fun p : PhaseSpace d ↦ f (p, i) * η (p, i)) volume := by
      simpa only [Function.iterate_zero, id_eq] using hf_int_k 0 (hη.mono (by omega))
    have h1 : ∀ i : Fin m,
        Integrable (fun p : PhaseSpace d ↦ f (p, i) * opEStar φ lam η (p, i)) volume := by
      simpa only [Function.iterate_one] using hf_int_k 1 (hη1.mono (by omega))
    have h2 := hf_int_k 2 (hη2.mono (by omega))
    have h3i := hf_int_k 3 (hη3.mono (by omega))
    have hs1 (i : Fin m) : Integrable (fun p ↦ f (p, i) * (s • opEStar φ lam η) (p, i)) volume :=
      ((h1 i).const_mul s).congr (ae_of_all _ fun p ↦ by
        simp only [Pi.smul_apply, smul_eq_mul]; ring)
    have hs2 (i : Fin m) : Integrable (fun p ↦ f (p, i) *
        ((s ^ 2 / 2) • (opEStar φ lam)^[2] η) (p, i)) volume :=
      ((h2 i).const_mul (s ^ 2 / 2)).congr (ae_of_all _ fun p ↦ by
        simp only [Pi.smul_apply, smul_eq_mul]; ring)
    have hs3 (i : Fin m) : Integrable (fun p ↦ f (p, i) *
        ((s ^ 3 / 6) • (opEStar φ lam)^[3] η) (p, i)) volume :=
      ((h3i i).const_mul (s ^ 3 / 6)).congr (ae_of_all _ fun p ↦ by
        simp only [Pi.smul_apply, smul_eq_mul]; ring)
    have hadd1 (i : Fin m) : Integrable (fun p ↦
        f (p, i) * (η + s • opEStar φ lam η) (p, i)) volume :=
      ((h0 i).add (hs1 i)).congr (ae_of_all _ fun p ↦ by simp only [Pi.add_apply]; ring)
    have hadd2 (i : Fin m) : Integrable (fun p ↦ f (p, i) *
        (η + s • opEStar φ lam η + (s ^ 2 / 2) • (opEStar φ lam)^[2] η) (p, i)) volume :=
      ((hadd1 i).add (hs2 i)).congr (ae_of_all _ fun p ↦ by simp only [Pi.add_apply]; ring)
    rw [taylorEStar_def, show taylorOp3 (opEStar φ lam) s η =
        η + s • opEStar φ lam η + (s ^ 2 / 2) • (opEStar φ lam)^[2] η +
          (s ^ 3 / 6) • (opEStar φ lam)^[3] η from by
        ext z; simp [taylorOp3_apply, Function.iterate_succ_apply'],
      statePairing_add_right hadd2 hs3, statePairing_add_right hadd1 hs2,
      statePairing_add_right h0 hs1, statePairing_smul_right, statePairing_smul_right,
      statePairing_smul_right]
    simp [Function.iterate_succ_apply']
  rw [hT_eq]; change G 0 s - _ = _; linarith

/-- Fourth-order `E`-stage adjoint Taylor stripping bound: there exists `C_E ≥ 0` (independent of
`s, M, g, η`) such that for all `s ∈ [0, 1]`, measurable `g` with `|g z| ≤ M * lyapunovW a b c z.1`,
and `η ∈ IsGibbsPolySmooth U Q 4`,
`|⟨P^E_s g, η⟩ - ⟨g, T^E*_s η⟩| ≤ (s^4 / 24) * C_E * M * ‖(E^*)^4 η‖_{L^{1,V}}`. -/
theorem statePairing_eKernel_sub_taylorEStar_le
    {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    {a b c lam φ : ℝ} (ha : 0 < a) (hb : 0 < b) (hdisc : c ^ 2 / 4 < a * b)
    (h3 : IsAssumption3 U Q a b c) (hlam : 0 ≤ lam) (hφ0 : 0 < φ) (hφpi : φ ≤ Real.pi / 2) :
    ∃ C_E : ℝ, 0 ≤ C_E ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ M : ℝ, 0 ≤ M →
      ∀ g η : RegimeState d m → ℝ, Measurable g →
        (∀ z, |g z| ≤ M * lyapunovW a b c z.1) →
        IsGibbsPolySmooth U Q 4 η →
        |statePairing (markovStepOp (eKernel lam φ s) g) η -
            statePairing g (taylorEStar φ lam s η)| ≤
          (s ^ 4 / 24) * C_E * M * normL1V (lyapunovQuad a b c) ((opEStar φ lam)^[4] η) := by
  obtain ⟨C_E, hCE0, hCE⟩ := abs_markovStepOp_eKernel_le (d := d) (m := m) ha hb hdisc hlam φ
  refine ⟨C_E, hCE0, fun s hs M hM g η hg_meas hg_bd hη ↦ ?_⟩
  have hη1 : IsGibbsPolySmooth U Q 3 (opEStar φ lam η) :=
    hη.opEStar (by omega) h3.contDiff_U hφ0 hφpi
  have hη2 : IsGibbsPolySmooth U Q 2 ((opEStar φ lam)^[2] η) :=
    hη1.opEStar (by omega) h3.contDiff_U hφ0 hφpi
  have hη3 : IsGibbsPolySmooth U Q 1 ((opEStar φ lam)^[3] η) :=
    hη2.opEStar (by omega) h3.contDiff_U hφ0 hφpi
  have hη4 : IsGibbsPolySmooth U Q 0 ((opEStar φ lam)^[4] η) :=
    hη3.opEStar (by omega) h3.contDiff_U hφ0 hφpi
  have hTη : IsGibbsPolySmooth U Q 1 (taylorEStar φ lam s η) :=
    hη.taylorEStar (by omega) h3.contDiff_U hφ0 hφpi lam s
  have hV0 := lyapunovQuad_nonneg (d := d) ha hb hdisc
  obtain ⟨C_mol, hCmol0, fn, hfn_sm, hfn_bd, hfn_ae⟩ :=
    exists_smooth_compactSupport_approx ha hb hdisc hM hg_meas hg_bd
  have hfn_meas (n : ℕ) : Measurable (fn n) :=
    (measurable_regimeState_iff _).mpr fun i ↦ (hfn_sm n i).1.continuous.measurable
  have htend_pair : ∀ {ψ : ℕ → RegimeState d m → ℝ} {ψ₀ η' : RegimeState d m → ℝ} {B₀ : ℝ},
      0 ≤ B₀ → (∀ n, Measurable (ψ n)) → (∀ n z, |ψ n z| ≤ B₀ * lyapunovW a b c z.1) →
      (∀ i : Fin m, ∀ᵐ p : PhaseSpace d ∂volume,
        Tendsto (fun n ↦ ψ n (p, i)) atTop (𝓝 (ψ₀ (p, i)))) →
      IsGibbsPolySmooth U Q 0 η' →
      Tendsto (fun n ↦ statePairing (ψ n) η') atTop (𝓝 (statePairing ψ₀ η')) := by
    intro ψ ψ₀ η' B₀ hB₀ hψm hψbd hψae hη'
    rw [statePairing_def]
    simp_rw [statePairing_def]
    have hterm : ∀ i : Fin m, Tendsto
        (fun n ↦ ∫ p : PhaseSpace d, ψ n (p, i) * η' (p, i)) atTop
        (𝓝 (∫ p : PhaseSpace d, ψ₀ (p, i) * η' (p, i))) := fun i ↦ by
      have hη'c := (hη'.contDiff_slice (by omega) h3.contDiff_U i).continuous
      refine tendsto_integral_of_dominated_convergence
        (fun p ↦ B₀ * (|η' (p, i)| * (1 + lyapunovQuad a b c p)))
        (fun n ↦ ((hψm n).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable.mul
          hη'c.aestronglyMeasurable)
        ((inL1V_iff.mp (hη'.inL1V h3 ha hb hdisc) i).const_mul B₀)
        (fun n ↦ ae_of_all _ fun p ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          calc |ψ n (p, i)| * |η' (p, i)|
              ≤ (B₀ * (1 + lyapunovQuad a b c p)) * |η' (p, i)| :=
                mul_le_mul_of_nonneg_right (hψbd n (p, i)) (abs_nonneg _)
            _ = B₀ * (|η' (p, i)| * (1 + lyapunovQuad a b c p)) := by ring)
        ?_
      filter_upwards [hψae i] with p hp
      exact hp.mul tendsto_const_nhds
    suffices hsum : ∀ s : Finset (Fin m), Tendsto
        (fun n ↦ ∑ i ∈ s, ∫ p : PhaseSpace d, ψ n (p, i) * η' (p, i)) atTop
        (𝓝 (∑ i ∈ s, ∫ p : PhaseSpace d, ψ₀ (p, i) * η' (p, i))) from hsum Finset.univ
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hterm a).add ih
  have htend_L : Tendsto (fun n ↦ statePairing (markovStepOp (eKernel lam φ s) (fn n)) η) atTop
      (𝓝 (statePairing (markovStepOp (eKernel lam φ s) g) η)) :=
    htend_pair (mul_nonneg hCE0 (mul_nonneg hCmol0 hM))
      (fun n ↦ (hfn_meas n).stronglyMeasurable.integral_kernel.measurable)
      (fun n z ↦ (hCE s hs (C_mol * M) (mul_nonneg hCmol0 hM) (fn n) (hfn_meas n) (hfn_bd n)
        z).trans_eq (by ring))
      (ae_tendsto_markovStepOp_eKernel ha hb hdisc hφ0 hφpi hs.1 hfn_meas hfn_bd hfn_ae)
      (hη.mono (by omega))
  have htend_T : Tendsto (fun n ↦ statePairing (fn n) (taylorEStar φ lam s η)) atTop
      (𝓝 (statePairing g (taylorEStar φ lam s η))) :=
    htend_pair (mul_nonneg hCmol0 hM) hfn_meas hfn_bd hfn_ae (hTη.mono (by omega))
  have hη4_in := hη4.inL1V h3 ha hb hdisc
  have hη4_meas (i : Fin m) :
      AEStronglyMeasurable (fun p : PhaseSpace d ↦ ((opEStar φ lam)^[4] η) (p, i)) volume :=
    (hη4.contDiff_slice (by omega) h3.contDiff_U i).continuous.aestronglyMeasurable
  have hfn_r_cont (n : ℕ) : ContinuousOn (fun r ↦ ((s - r) ^ 3 / 6) *
      statePairing (markovStepOp (eKernel lam φ r) (fn n)) ((opEStar φ lam)^[4] η)) (Icc 0 s) :=
    ((((continuous_const.sub continuous_id).pow 3).div_const 6).continuousOn).mul
      ((continuousOn_statePairing_eKernel_of_smooth ha hb hdisc h3 hlam
        (fun i ↦ (hfn_sm n i).1) (fun i ↦ (hfn_sm n i).2) hη4).mono (Icc_subset_Icc_right hs.2))
  have hfn_r_meas (n : ℕ) : AEStronglyMeasurable (fun r ↦ ((s - r) ^ 3 / 6) *
      statePairing (markovStepOp (eKernel lam φ r) (fn n)) ((opEStar φ lam)^[4] η))
      (volume.restrict (uIoc 0 s)) := by
    rw [Set.uIoc_of_le hs.1]
    exact (hfn_r_cont n |>.intervalIntegrable_of_Icc hs.1).1.aestronglyMeasurable
  have htend_R : Tendsto (fun n ↦ ∫ r in (0 : ℝ)..s, ((s - r) ^ 3 / 6) *
        statePairing (markovStepOp (eKernel lam φ r) (fn n)) ((opEStar φ lam)^[4] η)) atTop
      (𝓝 (∫ r in (0 : ℝ)..s, ((s - r) ^ 3 / 6) *
        statePairing (markovStepOp (eKernel lam φ r) g) ((opEStar φ lam)^[4] η))) := by
    let B_dom : ℝ := (s ^ 3 / 6) * (C_E * (C_mol * M) *
      normL1V (lyapunovQuad a b c) ((opEStar φ lam)^[4] η))
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B_dom)
      (Eventually.of_forall hfn_r_meas)
      (Eventually.of_forall fun n ↦ ae_of_all _ fun r hr ↦ ?_)
      intervalIntegrable_const
      (ae_of_all _ fun r hr ↦ ?_)
    · rw [Set.uIoc_of_le hs.1] at hr
      have hr1 : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.trans hs.2⟩
      have hsr0 : 0 ≤ (s - r) ^ 3 / 6 := by have : 0 ≤ s - r := sub_nonneg.mpr hr.2; positivity
      have hs3_nn : 0 ≤ s ^ 3 / 6 := by have := hs.1; positivity
      have hsr_le : (s - r) ^ 3 / 6 ≤ s ^ 3 / 6 :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr hr.2) (by linarith [hr.1]) 3)
          (by norm_num)
      have hbd_r := abs_statePairing_le_of_le_lyapunovW ha hb hdisc
        (mul_nonneg hCE0 (mul_nonneg hCmol0 hM))
        ((hfn_meas n).stronglyMeasurable.integral_kernel.measurable)
        (fun z ↦ (hCE r hr1 (C_mol * M) (mul_nonneg hCmol0 hM) (fn n) (hfn_meas n) (hfn_bd n)
          z).trans_eq (by ring)) hη4_in hη4_meas
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hsr0]
      exact (mul_le_mul hsr_le hbd_r (abs_nonneg _) hs3_nn).trans_eq
        (by dsimp only [B_dom])
    · rw [Set.uIoc_of_le hs.1] at hr
      have hr1 : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.trans hs.2⟩
      exact tendsto_const_nhds.mul (htend_pair (mul_nonneg hCE0 (mul_nonneg hCmol0 hM))
        (fun n ↦ (hfn_meas n).stronglyMeasurable.integral_kernel.measurable)
        (fun n z ↦ (hCE r hr1 (C_mol * M) (mul_nonneg hCmol0 hM) (fn n) (hfn_meas n) (hfn_bd n)
          z).trans_eq (by ring))
        (ae_tendsto_markovStepOp_eKernel ha hb hdisc hφ0 hφpi hr.1.le hfn_meas hfn_bd hfn_ae) hη4)
  have heq_n : ∀ n : ℕ, statePairing (markovStepOp (eKernel lam φ s) (fn n)) η -
      statePairing (fn n) (taylorEStar φ lam s η) =
      ∫ r in (0 : ℝ)..s, ((s - r) ^ 3 / 6) *
        statePairing (markovStepOp (eKernel lam φ r) (fn n)) ((opEStar φ lam)^[4] η) := fun n ↦
    statePairing_eKernel_taylor_eq_of_smooth ha hb hdisc h3 hlam hφ0 hφpi hs
      (fun i ↦ (hfn_sm n i).1) (fun i ↦ (hfn_sm n i).2) hη
  have heq_g : statePairing (markovStepOp (eKernel lam φ s) g) η -
      statePairing g (taylorEStar φ lam s η) =
      ∫ r in (0 : ℝ)..s, ((s - r) ^ 3 / 6) *
        statePairing (markovStepOp (eKernel lam φ r) g) ((opEStar φ lam)^[4] η) :=
    tendsto_nhds_unique (htend_L.sub htend_T) (by simpa only [← heq_n] using htend_R)
  have hint_g : IntervalIntegrable (fun r ↦ ((s - r) ^ 3 / 6) *
      statePairing (markovStepOp (eKernel lam φ r) g) ((opEStar φ lam)^[4] η)) volume 0 s := by
    have hae_m : AEStronglyMeasurable (fun r ↦ ((s - r) ^ 3 / 6) *
        statePairing (markovStepOp (eKernel lam φ r) g) ((opEStar φ lam)^[4] η))
        (volume.restrict (Ioc 0 s)) := by
      refine aestronglyMeasurable_of_tendsto_ae atTop
        (fun n ↦ (hfn_r_cont n |>.intervalIntegrable_of_Icc hs.1).1.aestronglyMeasurable)
        ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun r hr ↦ ?_))
      have hr1 : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.trans hs.2⟩
      exact tendsto_const_nhds.mul (htend_pair (mul_nonneg hCE0 (mul_nonneg hCmol0 hM))
        (fun n ↦ (hfn_meas n).stronglyMeasurable.integral_kernel.measurable)
        (fun n z ↦ (hCE r hr1 (C_mol * M) (mul_nonneg hCmol0 hM) (fn n) (hfn_meas n) (hfn_bd n)
          z).trans_eq (by ring))
        (ae_tendsto_markovStepOp_eKernel ha hb hdisc hφ0 hφpi hr.1.le hfn_meas hfn_bd hfn_ae) hη4)
    refine ⟨?_, ?_⟩
    · refine Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne)
          (C := (s ^ 3 / 6) * (C_E * M * normL1V (lyapunovQuad a b c) ((opEStar φ lam)^[4] η))))
        hae_m ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun r hr ↦ ?_))
      have hr1 : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.trans hs.2⟩
      have hsr0 : 0 ≤ (s - r) ^ 3 / 6 := by have : 0 ≤ s - r := sub_nonneg.mpr hr.2; positivity
      have hs3 : 0 ≤ s ^ 3 / 6 := by have := hs.1; positivity
      have hsr_le : (s - r) ^ 3 / 6 ≤ s ^ 3 / 6 :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr hr.2) (by linarith [hr.1]) 3)
          (by norm_num)
      have hbd_r := abs_statePairing_le_of_le_lyapunovW ha hb hdisc (mul_nonneg hCE0 hM)
        (hg_meas.stronglyMeasurable.integral_kernel.measurable)
        (hCE r hr1 M hM g hg_meas hg_bd) hη4_in hη4_meas
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hsr0]
      exact mul_le_mul hsr_le hbd_r (abs_nonneg _) hs3
    · rw [Set.Ioc_eq_empty (not_lt.mpr hs.1)]; exact integrableOn_empty
  rw [heq_g]
  refine (abs_intervalIntegral_cubic_remainder_le
    (C_E * M * normL1V (lyapunovQuad a b c) ((opEStar φ lam)^[4] η)) hs.1 hint_g
    fun r hr ↦ ?_).trans_eq (by ring)
  exact abs_statePairing_le_of_le_lyapunovW ha hb hdisc (mul_nonneg hCE0 hM)
    (hg_meas.stronglyMeasurable.integral_kernel.measurable)
    (hCE r ⟨hr.1, hr.2.trans hs.2⟩ M hM g hg_meas hg_bd) hη4_in hη4_meas

end EStripping

end Papers.arxiv_2606_13234
