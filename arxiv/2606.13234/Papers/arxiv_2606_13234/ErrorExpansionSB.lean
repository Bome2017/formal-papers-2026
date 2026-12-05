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
public import Papers.arxiv_2606_13234.SwitchingIntegrators

import PaperLib.Probability.MarkovProcess.MatrixUniformization
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2606_13234.EKernelRegularity
import Papers.arxiv_2606_13234.RegularityClasses

/-!
# Fourth-Order Adjoint Taylor Stripping for the `S` and `B` Substeps

Fourth-order adjoint Taylor remainder bounds for the switching kernel `sKernel` and the
deterministic velocity-kick kernel `bKernel` paired against `IsGibbsPolySmooth` densities and
general measurable observables `g ∈ L^∞_V` for A. Sharma, *Switching Hamiltonian Monte Carlo for
sampling from mixture distributions* (`arXiv:2606.13234v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_13234.abs_intervalIntegral_cubic_remainder_le`: integral-remainder bound
  for `∫ r in 0..s, ((s - r)^3 / 6) * F r`.
* `Papers.arxiv_2606_13234.statePairing_sKernel_sub_taylorSStar_le`: fourth-order `S`-stage
  adjoint Taylor stripping bound.
* `Papers.arxiv_2606_13234.statePairing_bKernel_sub_taylorBStar_le`: fourth-order `B`-stage
  adjoint Taylor stripping bound.

## Source correspondence

`main.tex` (`arXiv:2606.13234v1`):
* Section 5.2 (lines 1212–1327): `B`-step and `S`-step fourth-order Taylor expansions and
  adjoint remainder bounds in `L^{1,V}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped Topology ENNReal NNReal BigOperators InnerProductSpace RealInnerProductSpace ContDiff
  Gradient

namespace Papers.arxiv_2606_13234

section SBStripping

variable {d m : ℕ}

/-- Exact evaluation `∫ r in 0..s, (s - r)^3 / 6 = s^4 / 24`. -/
theorem intervalIntegral_sub_pow_three_div_six (s : ℝ) :
    ∫ r in (0 : ℝ)..s, (s - r) ^ 3 / 6 = s ^ 4 / 24 := by
  have hd : ∀ r ∈ uIcc (0 : ℝ) s,
      HasDerivAt (fun u : ℝ ↦ -(s - u) ^ 4 / 24) ((s - r) ^ 3 / 6) r := fun r _ ↦ by
    have hsu : HasDerivAt (fun u : ℝ ↦ s - u) (-1) r :=
      ((hasDerivAt_const r s).sub (hasDerivAt_id r)).congr_deriv (by ring)
    exact (((hsu.pow 4).neg).div_const 24).congr_deriv (by ring)
  have hc : Continuous (fun r : ℝ ↦ (s - r) ^ 3 / 6) :=
    ((continuous_const.sub continuous_id).pow 3).div_const 6
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 s)]
  ring

/-- Uniform bound on a fourth-order cubic-kernel Taylor remainder integral. -/
theorem abs_intervalIntegral_cubic_remainder_le {s : ℝ} (B : ℝ) (hs0 : 0 ≤ s) {F : ℝ → ℝ}
    (hF_int : IntervalIntegrable (fun r ↦ ((s - r) ^ 3 / 6) * F r) volume 0 s)
    (hF_bd : ∀ r ∈ Icc (0 : ℝ) s, |F r| ≤ B) :
    |∫ r in (0 : ℝ)..s, ((s - r) ^ 3 / 6) * F r| ≤ (s ^ 4 / 24) * B := by
  have hconst_int : IntervalIntegrable (fun r ↦ ((s - r) ^ 3 / 6) * B) volume 0 s :=
    (((continuous_const.sub continuous_id).pow 3).div_const 6 |>.mul
      continuous_const).intervalIntegrable 0 s
  calc |∫ r in (0 : ℝ)..s, ((s - r) ^ 3 / 6) * F r|
      ≤ ∫ r in (0 : ℝ)..s, |((s - r) ^ 3 / 6) * F r| :=
        intervalIntegral.abs_integral_le_integral_abs hs0
    _ ≤ ∫ r in (0 : ℝ)..s, ((s - r) ^ 3 / 6) * B := by
        refine intervalIntegral.integral_mono_on hs0 hF_int.abs hconst_int fun r hr ↦ ?_
        have hsr : 0 ≤ (s - r) ^ 3 / 6 := by
          have : 0 ≤ s - r := sub_nonneg.mpr hr.2
          positivity
        rw [abs_mul, abs_of_nonneg hsr]
        exact mul_le_mul_of_nonneg_left (hF_bd r hr) hsr
    _ = (∫ r in (0 : ℝ)..s, (s - r) ^ 3 / 6) * B := intervalIntegral.integral_mul_const _ _
    _ = (s ^ 4 / 24) * B := by rw [intervalIntegral_sub_pow_three_div_six]

/-- Integrability of `g (p, i) * η (p, i)` when `|g z| ≤ M * lyapunovW a b c z.1` and
`η ∈ InL1V`. -/
theorem integrable_mul_of_le_lyapunovW {a b c M : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hdisc : c ^ 2 / 4 < a * b) (hM : 0 ≤ M) {g η : RegimeState d m → ℝ}
    (hg_meas : Measurable g) (hg_bd : ∀ z, |g z| ≤ M * lyapunovW a b c z.1)
    (hη_in : InL1V (lyapunovQuad a b c) η)
    (hη_meas : ∀ i, AEStronglyMeasurable (fun p : PhaseSpace d ↦ η (p, i)) volume) (i : Fin m) :
    Integrable (fun p : PhaseSpace d ↦ g (p, i) * η (p, i)) volume := by
  have hV0 := lyapunovQuad_nonneg (d := d) ha hb hdisc
  have hg_in := inLInfV_and_normLInfV_le_of_forall hV0 hg_meas hM fun z ↦ by
    simpa only [lyapunovW_apply] using hg_bd z
  exact integrable_mul_of_inLInfV_inL1V hV0 hg_in.1 hη_in hη_meas i

/-- State-pairing bound `|statePairing g η| ≤ M * normL1V V η` when `|g z| ≤ M * lyapunovW`. -/
theorem abs_statePairing_le_of_le_lyapunovW {a b c M : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hdisc : c ^ 2 / 4 < a * b) (hM : 0 ≤ M) {g η : RegimeState d m → ℝ}
    (hg_meas : Measurable g) (hg_bd : ∀ z, |g z| ≤ M * lyapunovW a b c z.1)
    (hη_in : InL1V (lyapunovQuad a b c) η)
    (hη_meas : ∀ i, AEStronglyMeasurable (fun p : PhaseSpace d ↦ η (p, i)) volume) :
    |statePairing g η| ≤ M * normL1V (lyapunovQuad a b c) η := by
  have hV0 := lyapunovQuad_nonneg (d := d) ha hb hdisc
  have hg_in := inLInfV_and_normLInfV_le_of_forall hV0 hg_meas hM fun z ↦ by
    simpa only [lyapunovW_apply] using hg_bd z
  rw [statePairing_def]
  exact (abs_sum_integral_mul_le_normLInfV_mul_normL1V hV0 hg_in.1 hη_in hη_meas).trans
    (mul_le_mul_of_nonneg_right hg_in.2 (normL1V_nonneg hV0 η))

/-! ### 1. Switching Stage (`S`) Fourth-Order Adjoint Taylor Bound -/

private lemma hasDerivAt_exp_smul_entry (A : Matrix (Fin m) (Fin m) ℝ) (r : ℝ) (i j : Fin m) :
    HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • A) i j)
      ((A * NormedSpace.exp (r • A)) i j) r :=
  HasFDerivAtFilter.of_isLittleOTVS
    ((((Matrix.hasDerivAt_exp_smul_left A r).isLittleOTVS).proj i).proj j)

private lemma hasDerivAt_sKernel_sum_mul
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (g η : RegimeState d m → ℝ) (p : PhaseSpace d) (r : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ ∑ i : Fin m, (∑ j : Fin m, NormedSpace.exp (t • Q p.1) i j * g (p, j)) *
        η (p, i))
      (∑ i : Fin m, (∑ j : Fin m, NormedSpace.exp (r • Q p.1) i j * g (p, j)) *
        opSStar Q η (p, i)) r := by
  have hd : HasDerivAt
      (fun t : ℝ ↦ ∑ i : Fin m, (∑ j : Fin m, NormedSpace.exp (t • Q p.1) i j * g (p, j)) *
        η (p, i))
      (∑ i : Fin m, (∑ j : Fin m, (Q p.1 * NormedSpace.exp (r • Q p.1)) i j * g (p, j)) *
        η (p, i)) r :=
    HasDerivAt.fun_sum fun i _ ↦
      (HasDerivAt.fun_sum fun j _ ↦
        (hasDerivAt_exp_smul_entry (Q p.1) r i j).mul_const (g (p, j))).mul_const (η (p, i))
  refine hd.congr_deriv ?_
  calc ∑ i : Fin m, (∑ j : Fin m, (Q p.1 * NormedSpace.exp (r • Q p.1)) i j * g (p, j)) *
        η (p, i)
      = ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
          Q p.1 i k * NormedSpace.exp (r • Q p.1) k j * g (p, j) * η (p, i) := by
        simp only [Matrix.mul_apply, Finset.sum_mul]
    _ = ∑ i : Fin m, ∑ k : Fin m, ∑ j : Fin m,
          Q p.1 i k * NormedSpace.exp (r • Q p.1) k j * g (p, j) * η (p, i) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ k : Fin m, ∑ i : Fin m, ∑ j : Fin m,
          Q p.1 i k * NormedSpace.exp (r • Q p.1) k j * g (p, j) * η (p, i) := Finset.sum_comm
    _ = ∑ k : Fin m, ∑ j : Fin m, ∑ i : Fin m,
          Q p.1 i k * NormedSpace.exp (r • Q p.1) k j * g (p, j) * η (p, i) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ k : Fin m, (∑ j : Fin m, NormedSpace.exp (r • Q p.1) k j * g (p, j)) *
          opSStar Q η (p, k) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [opSStar_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private lemma continuous_sKernel_sum_mul
    (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (g η : RegimeState d m → ℝ) (p : PhaseSpace d) :
    Continuous (fun t : ℝ ↦ ∑ i : Fin m,
      (∑ j : Fin m, NormedSpace.exp (t • Q p.1) i j * g (p, j)) * η (p, i)) :=
  continuous_finsetSum _ fun i _ ↦
    (continuous_finsetSum _ fun j _ ↦
      (((continuous_apply_apply i j).comp (Matrix.continuous_exp_smul (Q p.1))).mul
        continuous_const)).mul continuous_const

/-- Fourth-order `S`-stage adjoint Taylor stripping bound: for any measurable `g` bounded by
`M * lyapunovW a b c` and `η ∈ IsGibbsPolySmooth U Q 0`,
`|⟨P^S_s g, η⟩ - ⟨g, T^S*_s η⟩| ≤ (s^4 / 24) * M * ‖(S^*)^4 η‖_{L^{1,V}}`. -/
theorem statePairing_sKernel_sub_taylorSStar_le
    {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    {a b c s M : ℝ} (ha : 0 < a) (hb : 0 < b) (hdisc : c ^ 2 / 4 < a * b)
    (hQ : IsMarkovSwitchingMatrix Q) (hQm : ∀ i j, Measurable (fun x ↦ Q x i j))
    (h3 : IsAssumption3 U Q a b c) (hs0 : 0 ≤ s) (hM : 0 ≤ M)
    {g η : RegimeState d m → ℝ} (hg_meas : Measurable g)
    (hg_bd : ∀ z, |g z| ≤ M * lyapunovW a b c z.1)
    (hη : IsGibbsPolySmooth U Q 0 η) :
    |statePairing (markovStepOp (sKernel Q hQm s) g) η -
        statePairing g (taylorSStar Q s η)| ≤
      (s ^ 4 / 24) * M * normL1V (lyapunovQuad a b c) ((opSStar Q)^[4] η) := by
  have hη1 : IsGibbsPolySmooth U Q 0 (opSStar Q η) := hη.opSStar (by omega) h3.contDiff_Q
  have hη2 : IsGibbsPolySmooth U Q 0 ((opSStar Q)^[2] η) := hη1.opSStar (by omega) h3.contDiff_Q
  have hη3 : IsGibbsPolySmooth U Q 0 ((opSStar Q)^[3] η) := hη2.opSStar (by omega) h3.contDiff_Q
  have hη4 : IsGibbsPolySmooth U Q 0 ((opSStar Q)^[4] η) := hη3.opSStar (by omega) h3.contDiff_Q
  have hTη : IsGibbsPolySmooth U Q 0 (taylorSStar Q s η) :=
    hη.taylorSStar (by omega) h3.contDiff_Q s
  have hPg_meas : Measurable (markovStepOp (sKernel Q hQm s) g) :=
    hg_meas.stronglyMeasurable.integral_kernel.measurable
  have hPg_bd : ∀ z, |markovStepOp (sKernel Q hQm s) g z| ≤ M * lyapunovW a b c z.1 :=
    abs_markovStepOp_sKernel_le hQm s M hg_bd
  have hint_L (i : Fin m) :
      Integrable (fun p : PhaseSpace d ↦
        markovStepOp (sKernel Q hQm s) g (p, i) * η (p, i)) volume :=
    integrable_mul_of_le_lyapunovW ha hb hdisc hM hPg_meas hPg_bd
      (hη.inL1V h3 ha hb hdisc)
      (fun j ↦ (hη.contDiff_slice (by omega) h3.contDiff_U j).continuous.aestronglyMeasurable) i
  have hint_R (i : Fin m) :
      Integrable (fun p : PhaseSpace d ↦ g (p, i) * taylorSStar Q s η (p, i)) volume :=
    integrable_mul_of_le_lyapunovW ha hb hdisc hM hg_meas hg_bd
      (hTη.inL1V h3 ha hb hdisc)
      (fun j ↦ (hTη.contDiff_slice (by omega) h3.contDiff_U j).continuous.aestronglyMeasurable) i
  have hsub_eq : statePairing (markovStepOp (sKernel Q hQm s) g) η -
      statePairing g (taylorSStar Q s η) =
      ∫ p : PhaseSpace d, ∑ i : Fin m,
        (markovStepOp (sKernel Q hQm s) g (p, i) * η (p, i) -
          g (p, i) * taylorSStar Q s η (p, i)) := by
    rw [statePairing_def, statePairing_def, ← Finset.sum_sub_distrib]
    simp_rw [← integral_sub (hint_L _) (hint_R _)]
    exact (integral_finsetSum Finset.univ fun i _ ↦ (hint_L i).sub (hint_R i)).symm
  have hpt : ∀ p : PhaseSpace d,
      |∑ i : Fin m, (markovStepOp (sKernel Q hQm s) g (p, i) * η (p, i) -
          g (p, i) * taylorSStar Q s η (p, i))| ≤
        (s ^ 4 / 24) * M * ∑ i : Fin m,
          |((opSStar Q)^[4] η) (p, i)| * (1 + lyapunovQuad a b c p) := fun p ↦ by
    let F : ℕ → ℝ → ℝ := fun k t ↦
      ∑ i : Fin m, (∑ j : Fin m, NormedSpace.exp (t • Q p.1) i j * g (p, j)) *
        ((opSStar Q)^[k] η) (p, i)
    have hftc := fourth_order_ftc_taylor hs0 (F 0) (F 1) (F 2) (F 3) (F 4)
      (continuous_sKernel_sum_mul Q g ((opSStar Q)^[4] η) p).continuousOn
      (fun r _ ↦ hasDerivAt_sKernel_sum_mul Q g η p r)
      (fun r _ ↦ hasDerivAt_sKernel_sum_mul Q g (opSStar Q η) p r)
      (fun r _ ↦ hasDerivAt_sKernel_sum_mul Q g ((opSStar Q)^[2] η) p r)
      (fun r _ ↦ hasDerivAt_sKernel_sum_mul Q g ((opSStar Q)^[3] η) p r)
    have hF0s : F 0 s = ∑ i : Fin m, markovStepOp (sKernel Q hQm s) g (p, i) * η (p, i) := by
      dsimp only [F]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [markovStepOp_sKernel_eq_sum hQm hQ hs0]; rfl
    have hFk0 (k : ℕ) : F k 0 = ∑ i : Fin m, g (p, i) * ((opSStar Q)^[k] η) (p, i) := by
      dsimp only [F]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Matrix.one_apply]
    have hTsum : ∑ i : Fin m, g (p, i) * taylorSStar Q s η (p, i) =
        F 0 0 + s * F 1 0 + (s ^ 2 / 2) * F 2 0 + (s ^ 3 / 6) * F 3 0 := by
      simp_rw [hFk0, taylorSStar_def, taylorOp3_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Function.iterate_succ_apply']; ring
    have hdiff : ∑ i : Fin m, (markovStepOp (sKernel Q hQm s) g (p, i) * η (p, i) -
        g (p, i) * taylorSStar Q s η (p, i)) =
        ∫ r in (0 : ℝ)..s, ((s - r) ^ 3 / 6) * F 4 r := by
      rw [Finset.sum_sub_distrib, ← hF0s, hTsum]; linarith
    rw [hdiff]
    have hF4_int : IntervalIntegrable (fun r ↦ ((s - r) ^ 3 / 6) * F 4 r) volume 0 s :=
      ((((continuous_const.sub continuous_id).pow 3).div_const 6).mul
        (continuous_sKernel_sum_mul Q g ((opSStar Q)^[4] η) p)).intervalIntegrable 0 s
    let B_p : ℝ := M * ∑ i : Fin m, |((opSStar Q)^[4] η) (p, i)| * (1 + lyapunovQuad a b c p)
    refine (abs_intervalIntegral_cubic_remainder_le B_p hs0 hF4_int fun r hr ↦ ?_).trans_eq
      (by dsimp only [B_p]; ring)
    have hst := Matrix.isStochasticMatrix_exp_smul (hQ p.1) hr.1
    have hW_eq : lyapunovW a b c p = 1 + lyapunovQuad a b c p := rfl
    calc |F 4 r|
        ≤ ∑ i : Fin m, |(∑ j : Fin m, NormedSpace.exp (r • Q p.1) i j * g (p, j)) *
            ((opSStar Q)^[4] η) (p, i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin m, (M * (1 + lyapunovQuad a b c p)) * |((opSStar Q)^[4] η) (p, i)| := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          calc |∑ j : Fin m, NormedSpace.exp (r • Q p.1) i j * g (p, j)|
              ≤ ∑ j : Fin m, |NormedSpace.exp (r • Q p.1) i j * g (p, j)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ = ∑ j : Fin m, NormedSpace.exp (r • Q p.1) i j * |g (p, j)| :=
                Finset.sum_congr rfl fun j _ ↦ by
                  rw [abs_mul, abs_of_nonneg (hst.nonneg i j)]
            _ ≤ ∑ j : Fin m, NormedSpace.exp (r • Q p.1) i j *
                  (M * (1 + lyapunovQuad a b c p)) :=
                Finset.sum_le_sum fun j _ ↦
                  mul_le_mul_of_nonneg_left (hW_eq ▸ hg_bd (p, j)) (hst.nonneg i j)
            _ = M * (1 + lyapunovQuad a b c p) := by
                rw [← Finset.sum_mul, hst.row_sum i, one_mul]
      _ = B_p := by
          dsimp only [B_p]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hη4_int := inL1V_iff.mp (hη4.inL1V h3 ha hb hdisc)
  have hrhs_int : Integrable (fun p : PhaseSpace d ↦
      (s ^ 4 / 24) * M * ∑ i : Fin m,
        |((opSStar Q)^[4] η) (p, i)| * (1 + lyapunovQuad a b c p)) volume :=
    (integrable_finsetSum _ fun i _ ↦ hη4_int i).const_mul _
  rw [hsub_eq, ← Real.norm_eq_abs]
  calc ‖∫ p : PhaseSpace d, ∑ i : Fin m, (markovStepOp (sKernel Q hQm s) g (p, i) * η (p, i) -
          g (p, i) * taylorSStar Q s η (p, i))‖
      ≤ ∫ p : PhaseSpace d, ‖∑ i : Fin m, (markovStepOp (sKernel Q hQm s) g (p, i) * η (p, i) -
          g (p, i) * taylorSStar Q s η (p, i))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ p : PhaseSpace d, (s ^ 4 / 24) * M * ∑ i : Fin m,
          |((opSStar Q)^[4] η) (p, i)| * (1 + lyapunovQuad a b c p) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hrhs_int
          (ae_of_all _ fun p ↦ by dsimp only; rw [Real.norm_eq_abs]; exact hpt p)
    _ = (s ^ 4 / 24) * M * normL1V (lyapunovQuad a b c) ((opSStar Q)^[4] η) := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hη4_int i, normL1V_def]

/-! ### 2. Velocity-Kick Stage (`B`) Fourth-Order Adjoint Taylor Bound -/

private lemma hasDerivAt_bFlow_vel
    {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    {η : RegimeState d m → ℝ} (hη : IsGibbsPolySmooth U Q 0 η)
    (x v : EuclideanSpace ℝ (Fin d)) (i : Fin m) (r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ η ((x, v + t • gradient (U i) x), i))
      (opBStar U η ((x, v + r • gradient (U i) x), i)) r := by
  let u := gradient (U i) x
  have hdiff : DifferentiableAt ℝ (fun w ↦ η ((x, w), i)) (v + r • u) :=
    differentiableAt_vel_of_isGibbsPolySmooth hη (x, v + r • u) i
  have hline : HasDerivAt (fun t : ℝ ↦ v + t • u) u r := by
    simpa only [one_smul] using ((hasDerivAt_id' r).smul_const u).const_add v
  have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt r hline
  refine hcomp.congr_deriv ?_
  rw [opBStar_apply, real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]

/-- Fourth-order `B`-stage adjoint Taylor stripping bound: under `IsAssumption1` and
`IsAssumption3`, there exists `C_B ≥ 0` (independent of `s, M, g, η`) such that for all
`s ∈ [0, 1]`, measurable `g` with `|g z| ≤ M * lyapunovW a b c z.1`, and
`η ∈ IsGibbsPolySmooth U Q 0`,
`|⟨P^B_s g, η⟩ - ⟨g, T^B*_s η⟩| ≤ (s^4 / 24) * C_B * M * ‖(B^*)^4 η‖_{L^{1,V}}`. -/
theorem statePairing_bKernel_sub_taylorBStar_le
    {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    {L Lq qBound a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hdisc : c ^ 2 / 4 < a * b)
    (h1 : IsAssumption1 U Q L Lq qBound) (h3 : IsAssumption3 U Q a b c) :
    ∃ C_B : ℝ, 0 ≤ C_B ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ M : ℝ, 0 ≤ M →
      ∀ g η : RegimeState d m → ℝ, Measurable g →
        (∀ z, |g z| ≤ M * lyapunovW a b c z.1) →
        IsGibbsPolySmooth U Q 0 η →
        |statePairing (markovStepOp (bKernel U s) g) η -
            statePairing g (taylorBStar U s η)| ≤
          (s ^ 4 / 24) * C_B * M * normL1V (lyapunovQuad a b c) ((opBStar U)^[4] η) := by
  obtain ⟨C_B, hCB0, hCB⟩ := abs_markovStepOp_bKernel_le ha hb hdisc h1
  refine ⟨C_B, hCB0, fun s hs M hM g η hg_meas hg_bd hη ↦ ?_⟩
  have hη1 : IsGibbsPolySmooth U Q 0 (opBStar U η) := hη.opBStar h3.contDiff_U
  have hη2 : IsGibbsPolySmooth U Q 0 ((opBStar U)^[2] η) := hη1.opBStar h3.contDiff_U
  have hη3 : IsGibbsPolySmooth U Q 0 ((opBStar U)^[3] η) := hη2.opBStar h3.contDiff_U
  have hη4 : IsGibbsPolySmooth U Q 0 ((opBStar U)^[4] η) := hη3.opBStar h3.contDiff_U
  have hTη : IsGibbsPolySmooth U Q 0 (taylorBStar U s η) :=
    hη.taylorBStar (by omega) h3.contDiff_U s
  have hPg_meas : Measurable (markovStepOp (bKernel U s) g) :=
    hg_meas.stronglyMeasurable.integral_kernel.measurable
  have hPg_bd : ∀ z, |markovStepOp (bKernel U s) g z| ≤ C_B * M * lyapunovW a b c z.1 :=
    hCB s hs M hM g hg_bd
  have hV0 := lyapunovQuad_nonneg (d := d) ha hb hdisc
  have hint_L (i : Fin m) :
      Integrable (fun p : PhaseSpace d ↦ markovStepOp (bKernel U s) g (p, i) * η (p, i)) volume :=
    integrable_mul_of_le_lyapunovW ha hb hdisc (mul_nonneg hCB0 hM) hPg_meas hPg_bd
      (hη.inL1V h3 ha hb hdisc)
      (fun j ↦ (hη.contDiff_slice (by omega) h3.contDiff_U j).continuous.aestronglyMeasurable) i
  have hint_R (i : Fin m) :
      Integrable (fun p : PhaseSpace d ↦ g (p, i) * taylorBStar U s η (p, i)) volume :=
    integrable_mul_of_le_lyapunovW ha hb hdisc hM hg_meas hg_bd
      (hTη.inL1V h3 ha hb hdisc)
      (fun j ↦ (hTη.contDiff_slice (by omega) h3.contDiff_U j).continuous.aestronglyMeasurable) i
  have hgrad_cont (i : Fin m) : Continuous (gradient (U i)) := h1.continuous_gradient i
  have hshift_int (i : Fin m) :
      Integrable (fun p : PhaseSpace d ↦
        g (p, i) * η ((p.1, p.2 + s • gradient (U i) p.1), i)) volume := by
    have hmeas_R : Measurable (fun p : PhaseSpace d ↦
        g (p, i) * η ((p.1, p.2 + s • gradient (U i) p.1), i)) :=
      (hg_meas.comp (measurable_id.prodMk measurable_const)).mul
        ((hη.contDiff_slice (by omega) h3.contDiff_U i).continuous.measurable.comp
          (measurable_fst.prodMk (measurable_snd.add
            (((hgrad_cont i).measurable.comp measurable_fst).const_smul s))))
    refine ⟨hmeas_R.aestronglyMeasurable, ?_⟩
    have hL_fin := (hint_L i).2
    rw [HasFiniteIntegral, Measure.volume_eq_prod] at hL_fin ⊢
    rw [lintegral_prod _ hmeas_R.eNorm.aemeasurable]
    have hL_meas : AEMeasurable (fun p : PhaseSpace d ↦
        ‖markovStepOp (bKernel U s) g (p, i) * η (p, i)‖ₑ) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]; exact (hint_L i).aestronglyMeasurable.eNorm
    rw [lintegral_prod _ hL_meas] at hL_fin
    have heq : (∫⁻ x, ∫⁻ v, ‖g ((x, v), i) * η ((x, v + s • gradient (U i) x), i)‖ₑ) =
        ∫⁻ x, ∫⁻ v, ‖markovStepOp (bKernel U s) g ((x, v), i) * η ((x, v), i)‖ₑ := by
      refine lintegral_congr fun (x : EuclideanSpace ℝ (Fin d)) ↦ ?_
      have htr := (lintegral_sub_right_eq_self
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
        (fun w ↦ ‖g ((x, w), i) * η ((x, w + s • gradient (U i) x), i)‖ₑ)
        (s • gradient (U i) x)).symm
      refine htr.trans (lintegral_congr fun v ↦ ?_)
      rw [sub_add_cancel, markovStepOp_bKernel, bSwitchMap_apply, bStep_def]
    rwa [heq]
  have hshift_eq (i : Fin m) :
      ∫ p : PhaseSpace d, markovStepOp (bKernel U s) g (p, i) * η (p, i) =
        ∫ p : PhaseSpace d, g (p, i) * η ((p.1, p.2 + s • gradient (U i) p.1), i) := by
    have hL' : Integrable (fun p : PhaseSpace d ↦
        g ((p.1, p.2 - s • gradient (U i) p.1), i) * η (p, i)) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (hint_L i).congr (ae_of_all _ fun p ↦ by
        dsimp only; rw [markovStepOp_bKernel, bSwitchMap_apply, bStep_def])
    have hR' : Integrable (fun p : PhaseSpace d ↦
        g (p, i) * η ((p.1, p.2 + s • gradient (U i) p.1), i)) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]; exact hshift_int i
    calc ∫ p : PhaseSpace d, markovStepOp (bKernel U s) g (p, i) * η (p, i)
        = ∫ p : PhaseSpace d, g ((p.1, p.2 - s • gradient (U i) p.1), i) * η (p, i)
            ∂(volume.prod volume) := by
          rw [Measure.volume_eq_prod]
          exact integral_congr_ae (ae_of_all _ fun p ↦ by
            dsimp only; rw [markovStepOp_bKernel, bSwitchMap_apply, bStep_def])
      _ = ∫ x, ∫ v, g ((x, v - s • gradient (U i) x), i) * η ((x, v), i) := integral_prod _ hL'
      _ = ∫ x, ∫ v, g ((x, v), i) * η ((x, v + s • gradient (U i) x), i) := by
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          simpa only [add_sub_cancel_right] using (integral_add_right_eq_self
            (fun v ↦ g ((x, v - s • gradient (U i) x), i) * η ((x, v), i))
            (s • gradient (U i) x)).symm
      _ = ∫ p : PhaseSpace d, g (p, i) * η ((p.1, p.2 + s • gradient (U i) p.1), i) := by
          rw [Measure.volume_eq_prod, integral_prod _ hR']
  have hslice_bd (i : Fin m) :
      |(∫ p : PhaseSpace d, markovStepOp (bKernel U s) g (p, i) * η (p, i)) -
          ∫ p : PhaseSpace d, g (p, i) * taylorBStar U s η (p, i)| ≤
        (s ^ 4 / 24) * C_B * M *
          ∫ p : PhaseSpace d, |((opBStar U)^[4] η) (p, i)| * (1 + lyapunovQuad a b c p) := by
    let η4_i : PhaseSpace d → ℝ := fun p ↦ ((opBStar U)^[4] η) (p, i)
    rw [hshift_eq i, ← integral_sub (hshift_int i) (hint_R i)]
    have hpt_bd : ∀ p : PhaseSpace d,
        ‖g (p, i) * η ((p.1, p.2 + s • gradient (U i) p.1), i) -
            g (p, i) * taylorBStar U s η (p, i)‖ₑ ≤
          ∫⁻ r in Ioc (0 : ℝ) s, ENNReal.ofReal (((s - r) ^ 3 / 6) *
            (|g (p, i)| * |η4_i (p.1, p.2 + r • gradient (U i) p.1)|)) := by
      intro p
      let G : ℕ → ℝ → ℝ := fun k t ↦
        ((opBStar U)^[k] η) ((p.1, p.2 + t • gradient (U i) p.1), i)
      have hG4_cont : Continuous (G 4) :=
        (hη4.contDiff_slice (by omega) h3.contDiff_U i).continuous.comp
          (continuous_const.prodMk (continuous_const.add (continuous_id.smul continuous_const)))
      have hftc := fourth_order_ftc_taylor hs.1 (G 0) (G 1) (G 2) (G 3) (G 4)
        hG4_cont.continuousOn
        (fun r _ ↦ hasDerivAt_bFlow_vel hη p.1 p.2 i r)
        (fun r _ ↦ hasDerivAt_bFlow_vel hη1 p.1 p.2 i r)
        (fun r _ ↦ hasDerivAt_bFlow_vel hη2 p.1 p.2 i r)
        (fun r _ ↦ hasDerivAt_bFlow_vel hη3 p.1 p.2 i r)
      have hdiff_p : η ((p.1, p.2 + s • gradient (U i) p.1), i) - taylorBStar U s η (p, i) =
          ∫ r in (0 : ℝ)..s, ((s - r) ^ 3 / 6) * G 4 r := by
        have hT : taylorBStar U s η (p, i) =
            G 0 0 + s * G 1 0 + (s ^ 2 / 2) * G 2 0 + (s ^ 3 / 6) * G 3 0 := by
          simp [G, taylorOp3_apply, Function.iterate_succ_apply']
        rw [hT]; change G 0 s - _ = _; linarith
      have hle_real : |g (p, i) * η ((p.1, p.2 + s • gradient (U i) p.1), i) -
          g (p, i) * taylorBStar U s η (p, i)| ≤
          ∫ r in (0 : ℝ)..s, ((s - r) ^ 3 / 6) * (|g (p, i)| * |G 4 r|) := by
        rw [← mul_sub, abs_mul, hdiff_p]
        calc |g (p, i)| * |∫ r in (0 : ℝ)..s, ((s - r) ^ 3 / 6) * G 4 r|
            ≤ |g (p, i)| * ∫ r in (0 : ℝ)..s, |((s - r) ^ 3 / 6) * G 4 r| :=
              mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs hs.1)
                (abs_nonneg _)
          _ = ∫ r in (0 : ℝ)..s, |g (p, i)| * |((s - r) ^ 3 / 6) * G 4 r| :=
              (intervalIntegral.integral_const_mul _ _).symm
          _ = ∫ r in (0 : ℝ)..s, ((s - r) ^ 3 / 6) * (|g (p, i)| * |G 4 r|) := by
              refine intervalIntegral.integral_congr fun r hr ↦ ?_
              rw [Set.uIcc_of_le hs.1] at hr
              have hsr : 0 ≤ (s - r) ^ 3 / 6 := by
                have : 0 ≤ s - r := sub_nonneg.mpr hr.2; positivity
              rw [abs_mul, abs_of_nonneg hsr]; ring
      have hcont_rhs : Continuous (fun r : ℝ ↦ ((s - r) ^ 3 / 6) * (|g (p, i)| * |G 4 r|)) :=
        (((continuous_const.sub continuous_id).pow 3).div_const 6).mul
          (continuous_const.mul hG4_cont.abs)
      have hint_rhs : IntegrableOn (fun r : ℝ ↦ ((s - r) ^ 3 / 6) * (|g (p, i)| * |G 4 r|))
          (Ioc 0 s) volume :=
        (hcont_rhs.integrableOn_Icc).mono_set Ioc_subset_Icc_self
      have hnn_rhs : ∀ r ∈ Ioc (0 : ℝ) s,
          0 ≤ ((s - r) ^ 3 / 6) * (|g (p, i)| * |G 4 r|) := fun r hr ↦ by
        have : 0 ≤ s - r := sub_nonneg.mpr hr.2; positivity
      rw [Real.eNorm_eq_ofReal_abs]
      refine (ENNReal.ofReal_le_ofReal hle_real).trans ?_
      rw [intervalIntegral.integral_of_le hs.1,
        ofReal_integral_eq_lintegral_ofReal hint_rhs ((ae_restrict_iff' measurableSet_Ioc).mpr
          (ae_of_all _ hnn_rhs))]
    have hη4_i := inL1V_iff.mp (hη4.inL1V h3 ha hb hdisc) i
    let I_η4 : ℝ := ∫ p : PhaseSpace d, |η4_i p| * (1 + lyapunovQuad a b c p)
    have hrhs_nn : 0 ≤ (s ^ 4 / 24) * C_B * M * I_η4 := by
      have hint_nn : 0 ≤ I_η4 :=
        integral_nonneg fun p ↦ mul_nonneg (abs_nonneg _) (by linarith [hV0 p])
      have hs4 : 0 ≤ s ^ 4 / 24 := by positivity
      positivity
    rw [← ENNReal.ofReal_le_ofReal_iff hrhs_nn, ← Real.eNorm_eq_ofReal_abs]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    have hη4_cont : Continuous η4_i :=
      (hη4.contDiff_slice (by omega) h3.contDiff_U i).continuous
    have hm_g_abs : Measurable (fun q : PhaseSpace d × ℝ ↦ |g (q.1, i)|) :=
      continuous_abs.measurable.comp (hg_meas.comp (measurable_fst.prodMk measurable_const))
    have hm_η4_shift : Measurable (fun q : PhaseSpace d × ℝ ↦
        |η4_i (q.1.1, q.1.2 + q.2 • gradient (U i) q.1.1)|) := by
      have hmap : Continuous (fun q : PhaseSpace d × ℝ ↦
          (q.1.1, q.1.2 + q.2 • gradient (U i) q.1.1)) :=
        (continuous_fst.comp continuous_fst).prodMk
          ((continuous_snd.comp continuous_fst).add
            (continuous_snd.smul ((hgrad_cont i).comp (continuous_fst.comp continuous_fst))))
      exact (hη4_cont.comp hmap).abs.measurable
    have hm_joint : Measurable (fun q : PhaseSpace d × ℝ ↦
        ENNReal.ofReal (((s - q.2) ^ 3 / 6) *
          (|g (q.1, i)| * |η4_i (q.1.1, q.1.2 + q.2 • gradient (U i) q.1.1)|))) :=
      ENNReal.measurable_ofReal.comp
        (((((measurable_const.sub measurable_snd).pow_const 3).div_const 6).mul
          (hm_g_abs.mul hm_η4_shift)))
    have hr_bound : ∀ r ∈ Ioc (0 : ℝ) s,
        ∫⁻ p : PhaseSpace d, ENNReal.ofReal (((s - r) ^ 3 / 6) *
          (|g (p, i)| * |η4_i (p.1, p.2 + r • gradient (U i) p.1)|)) ≤
        ENNReal.ofReal (((s - r) ^ 3 / 6) * (C_B * M * I_η4)) := by
      intro r hr
      have hr_icc : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.trans hs.2⟩
      have hsr : 0 ≤ (s - r) ^ 3 / 6 := by have : 0 ≤ s - r := sub_nonneg.mpr hr.2; positivity
      have hmeas_p : Measurable (fun p : PhaseSpace d ↦
          ENNReal.ofReal (((s - r) ^ 3 / 6) *
            (|g (p, i)| * |η4_i (p.1, p.2 + r • gradient (U i) p.1)|))) := by
        have hmap_p : Continuous (fun p : PhaseSpace d ↦ (p.1, p.2 + r • gradient (U i) p.1)) :=
          continuous_fst.prodMk
            (continuous_snd.add (((hgrad_cont i).comp continuous_fst).const_smul r))
        exact ENNReal.measurable_ofReal.comp (measurable_const.mul
          ((continuous_abs.measurable.comp
            (hg_meas.comp (measurable_id.prodMk measurable_const))).mul
              (hη4_cont.comp hmap_p).abs.measurable))
      have hmeas_q : Measurable (fun p : PhaseSpace d ↦
          ENNReal.ofReal (((s - r) ^ 3 / 6) *
            (|g ((p.1, p.2 - r • gradient (U i) p.1), i)| * |η4_i p|))) := by
        have hback : Measurable (fun p : PhaseSpace d ↦ (p.1, p.2 - r • gradient (U i) p.1)) :=
          (continuous_fst.prodMk (continuous_snd.sub
            (((hgrad_cont i).comp continuous_fst).const_smul r))).measurable
        exact ENNReal.measurable_ofReal.comp (measurable_const.mul
          ((continuous_abs.measurable.comp
            (hg_meas.comp (hback.prodMk measurable_const))).mul hη4_cont.abs.measurable))
      have htr : ∫⁻ p : PhaseSpace d, ENNReal.ofReal (((s - r) ^ 3 / 6) *
            (|g (p, i)| * |η4_i (p.1, p.2 + r • gradient (U i) p.1)|)) =
          ∫⁻ p : PhaseSpace d, ENNReal.ofReal (((s - r) ^ 3 / 6) *
            (|g ((p.1, p.2 - r • gradient (U i) p.1), i)| * |η4_i p|)) := by
        rw [Measure.volume_eq_prod, lintegral_prod _ hmeas_p.aemeasurable,
          lintegral_prod _ hmeas_q.aemeasurable]
        refine lintegral_congr fun (x : EuclideanSpace ℝ (Fin d)) ↦ ?_
        have h1' := (lintegral_sub_right_eq_self
          (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
          (fun w ↦ ENNReal.ofReal (((s - r) ^ 3 / 6) *
            (|g ((x, w), i)| * |η4_i (x, w + r • gradient (U i) x)|)))
          (r • gradient (U i) x)).symm
        refine h1'.trans (lintegral_congr fun v ↦ ?_)
        simp only [sub_add_cancel]
      rw [htr]
      have hstep_r : ∀ p : PhaseSpace d,
          |g ((p.1, p.2 - r • gradient (U i) p.1), i)| ≤ C_B * M * (1 + lyapunovQuad a b c p) := by
        intro p
        have h := hCB r hr_icc M hM g hg_bd (p, i)
        rwa [markovStepOp_bKernel, bSwitchMap_apply, bStep_def, lyapunovW_apply] at h
      calc ∫⁻ p : PhaseSpace d, ENNReal.ofReal (((s - r) ^ 3 / 6) *
              (|g ((p.1, p.2 - r • gradient (U i) p.1), i)| * |η4_i p|))
          ≤ ∫⁻ p : PhaseSpace d, ENNReal.ofReal (((s - r) ^ 3 / 6) * (C_B * M) *
              (|η4_i p| * (1 + lyapunovQuad a b c p))) := by
            refine lintegral_mono fun p ↦ ENNReal.ofReal_le_ofReal ?_
            have h1p := mul_le_mul_of_nonneg_right (hstep_r p) (abs_nonneg (η4_i p))
            have h2p := mul_le_mul_of_nonneg_left h1p hsr
            linarith
        _ = ENNReal.ofReal (((s - r) ^ 3 / 6) * (C_B * M * I_η4)) := by
            rw [← ofReal_integral_eq_lintegral_ofReal (hη4_i.const_mul _) (ae_of_all _ fun p ↦
              mul_nonneg (mul_nonneg hsr (mul_nonneg hCB0 hM))
                (mul_nonneg (abs_nonneg _) (by linarith [hV0 p]))),
              integral_const_mul, mul_assoc]
    calc ∫⁻ p : PhaseSpace d,
            ‖g (p, i) * η ((p.1, p.2 + s • gradient (U i) p.1), i) -
              g (p, i) * taylorBStar U s η (p, i)‖ₑ
        ≤ ∫⁻ p : PhaseSpace d, ∫⁻ r in Ioc (0 : ℝ) s, ENNReal.ofReal (((s - r) ^ 3 / 6) *
            (|g (p, i)| * |η4_i (p.1, p.2 + r • gradient (U i) p.1)|)) :=
          lintegral_mono hpt_bd
      _ = ∫⁻ r in Ioc (0 : ℝ) s, ∫⁻ p : PhaseSpace d, ENNReal.ofReal (((s - r) ^ 3 / 6) *
            (|g (p, i)| * |η4_i (p.1, p.2 + r • gradient (U i) p.1)|)) :=
          lintegral_lintegral_swap hm_joint.aemeasurable
      _ ≤ ∫⁻ r in Ioc (0 : ℝ) s, ENNReal.ofReal (((s - r) ^ 3 / 6) * (C_B * M * I_η4)) :=
          setLIntegral_mono_ae' measurableSet_Ioc (ae_of_all _ hr_bound)
      _ = ENNReal.ofReal ((s ^ 4 / 24) * C_B * M * I_η4) := by
          have hint_nn : 0 ≤ C_B * M * I_η4 :=
            mul_nonneg (mul_nonneg hCB0 hM) (integral_nonneg fun p ↦
              mul_nonneg (abs_nonneg _) (by linarith [hV0 p]))
          have hcont_r : Continuous (fun r : ℝ ↦ ((s - r) ^ 3 / 6) * (C_B * M * I_η4)) :=
            (((continuous_const.sub continuous_id).pow 3).div_const 6).mul continuous_const
          rw [← ofReal_integral_eq_lintegral_ofReal
            (hcont_r.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
            ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun r hr ↦ by
              have : 0 ≤ s - r := sub_nonneg.mpr hr.2; positivity)),
            ← intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_mul_const,
            intervalIntegral_sub_pow_three_div_six]
          congr 1; ring
  rw [statePairing_def, statePairing_def, ← Finset.sum_sub_distrib, normL1V_def, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hslice_bd i)

end SBStripping

end Papers.arxiv_2606_13234
