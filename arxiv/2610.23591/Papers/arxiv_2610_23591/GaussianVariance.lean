module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niko Nikov, Leonardo Tolomeo, "Gaussian
   measures under the Navier-Stokes and heat flows are mutually singular", arXiv:2610.23591,
   https://arxiv.org/abs/2610.23591. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_23591.GaussianMoments
public import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Gaussian Shell Variance of the Navier–Stokes Nonlinearity

This module formalizes the shell variance bound `\eqref{eqn:varZj}` of Lemma 3.2 from Section 3
of Niko Nikov and
Leonardo Tolomeo, *"Gaussian measures under the Navier--Stokes and heat flows are mutually
singular"*, `arXiv:2610.23591`: for every $d \ge 2$, $t > 0$, $\lambda \in \mathbb{R}$, and
$j \ge 1$,
$$
  \mathrm{Var}_{u \sim \mu_t}\bigl(\mathrm{e}^{\lambda t j} \|P_j B(u)\|_{\dot{H}^s}^2\bigr)
  \lesssim |A_j| \mathrm{e}^{2(\lambda - 1) t j} j^{2s - 4\alpha - 2\beta_d},
$$
under standard Lean axioms.

## Main declarations

* `freqPairDist`: shell frequency pair distance $\rho(n, n') = \min\{|n - n'|, |n + n'|\}$.
* `variance_exp_mul_norm_projShell_nseB_sq_le`: `\eqref{eqn:varZj}` of Lemma 3.2 in all dimensions
  $d \ge 2$.

## Source correspondence

* `draft_34_submission.tex` (`arXiv:2610.23591`):
  Section 3 (`\label{sec:gaussian}`, Lemma `\label{lem:Gaussian expectations}`, lines 667–670,
  772–798, and 821–822).

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2610_23591

open MeasureTheory Complex Filter ProbabilityTheory
open scoped BigOperators Real InnerProductSpace ComplexConjugate Topology ENNReal

/-! ### 1. Octuple Covariance Bound and Frequency-Distance Estimate -/

/-- Frequency-pair signed distance $\rho(n, n') = \min\{|n - n'|, |n + n'|\}$ appearing in
`\eqref{eqn:varZj bd}`. -/
def freqPairDist {d : ℕ} (n n' : Fin d → ℤ) : ℝ :=
  min ‖toRealVec (n - n')‖ ‖toRealVec (n + n')‖

theorem freqPairDist_def {d : ℕ} (n n' : Fin d → ℤ) :
    freqPairDist n n' = min ‖toRealVec (n - n')‖ ‖toRealVec (n + n')‖ := by rfl

theorem freqPairDist_nonneg {d : ℕ} (n n' : Fin d → ℤ) : 0 ≤ freqPairDist n n' :=
  le_min (norm_nonneg _) (norm_nonneg _)

private lemma quadModePair_inner_integrable_mul_conj {d : ℕ}
    (n n' n₁ n₃ n₁' n₃' : Fin d → ℤ) :
    let G := canonVecGaussianModes d
    let P := vecHermitianGaussianMeasure d
    let X : GaussianModeSpace d → ℂ :=
      fun ω ↦ ⟪quadModePair G n n₁ (n - n₁) ω, quadModePair G n n₃ (n - n₃) ω⟫_ℂ
    let Y : GaussianModeSpace d → ℂ :=
      fun ω ↦ ⟪quadModePair G n' n₁' (n' - n₁') ω, quadModePair G n' n₃' (n' - n₃') ω⟫_ℂ
    Integrable (fun ω ↦ X ω * starRingEnd ℂ (Y ω)) P ∧
    ‖(∫ ω, X ω * starRingEnd ℂ (Y ω) ∂P) -
        (∫ ω, X ω ∂P) * starRingEnd ℂ (∫ ω, Y ω ∂P)‖ ≤
      5 *
        Real.sqrt (∫ ω, ‖quadModePair G n n₁ (n - n₁) ω‖ ^ 2 ∂P) *
        Real.sqrt (∫ ω, ‖quadModePair G n n₃ (n - n₃) ω‖ ^ 2 ∂P) *
        Real.sqrt (∫ ω, ‖quadModePair G n' n₁' (n' - n₁') ω‖ ^ 2 ∂P) *
        Real.sqrt (∫ ω, ‖quadModePair G n' n₃' (n' - n₃') ω‖ ^ 2 ∂P) := by
  intro G P X Y
  let V₁ (ω : GaussianModeSpace d) := quadModePair G n n₁ (n - n₁) ω
  let V₂ (ω : GaussianModeSpace d) := quadModePair G n n₃ (n - n₃) ω
  let V₃ (ω : GaussianModeSpace d) := quadModePair G n' n₁' (n' - n₁') ω
  let V₄ (ω : GaussianModeSpace d) := quadModePair G n' n₃' (n' - n₃') ω
  have hmeas_v (m a : Fin d → ℤ) :
      AEStronglyMeasurable (fun ω ↦ ‖quadModePair G m a (m - a) ω‖) P :=
    (measurable_quadModePair m a (m - a)).norm.aestronglyMeasurable
  have hint4 (m a : Fin d → ℤ) :
      Integrable (fun ω ↦ ‖quadModePair G m a (m - a) ω‖ ^ 4) P :=
    integrable_norm_pow_four_quadModePair m a (m - a)
  have hint2 (m a : Fin d → ℤ) :
      Integrable (fun ω ↦ ‖quadModePair G m a (m - a) ω‖ ^ 2) P :=
    ((hint4 m a).add (integrable_const (1 : ℝ))).mono' ((hmeas_v m a).pow 2)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
        nlinarith only [sq_nonneg (‖quadModePair G m a (m - a) ω‖ ^ 2 - 1)])
  have hmem2 (m a : Fin d → ℤ) : MemLp (fun ω ↦ ‖quadModePair G m a (m - a) ω‖) 2 P :=
    (memLp_two_iff_integrable_sq (hmeas_v m a)).mpr (hint2 m a)
  have hmem_sq (m a : Fin d → ℤ) :
      MemLp (fun ω ↦ ‖quadModePair G m a (m - a) ω‖ ^ 2) 2 P :=
    (memLp_two_iff_integrable_sq ((hmeas_v m a).pow 2)).mpr
      ((hint4 m a).congr (Eventually.of_forall fun ω ↦ by dsimp only [Pi.pow_apply]; ring))
  have hX_meas : AEStronglyMeasurable X P :=
    (integrable_quadModePair_inner (G := G) (P := P) n n₁ (n - n₁) n₃
      (n - n₃)).aestronglyMeasurable
  have hY_meas : AEStronglyMeasurable Y P :=
    (integrable_quadModePair_inner (G := G) (P := P) n' n₁' (n' - n₁') n₃'
      (n' - n₃')).aestronglyMeasurable
  have hXY_meas : AEStronglyMeasurable (fun ω ↦ X ω * starRingEnd ℂ (Y ω)) P :=
    hX_meas.mul (Complex.continuous_conj.comp_aestronglyMeasurable hY_meas)
  have hpt (ω : GaussianModeSpace d) :
      ‖X ω * starRingEnd ℂ (Y ω)‖ ≤ ‖V₁ ω‖ * ‖V₂ ω‖ * (‖V₃ ω‖ * ‖V₄ ω‖) := by
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
      (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hmem_prod (V A : GaussianModeSpace d → CVec d)
      (hVm : AEStronglyMeasurable (fun ω ↦ ‖V ω‖) P)
      (hAm : AEStronglyMeasurable (fun ω ↦ ‖A ω‖) P)
      (hV4 : Integrable (fun ω ↦ ‖V ω‖ ^ 4) P)
      (hA4 : Integrable (fun ω ↦ ‖A ω‖ ^ 4) P) :
      MemLp (fun ω ↦ ‖V ω‖ * ‖A ω‖) 2 P := by
    refine (memLp_two_iff_integrable_sq (hVm.mul hAm)).mpr ?_
    exact ((hV4.add hA4).mono' ((hVm.mul hAm).pow 2) (Eventually.of_forall fun ω ↦ by
      dsimp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply]
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith only [sq_nonneg (‖V ω‖ ^ 2 - ‖A ω‖ ^ 2)])).congr
      (Eventually.of_forall fun ω ↦ by dsimp only [Pi.pow_apply, Pi.mul_apply])
  have hmem12 : MemLp (fun ω ↦ ‖V₁ ω‖ * ‖V₂ ω‖) 2 P :=
    hmem_prod V₁ V₂ (hmeas_v n n₁) (hmeas_v n n₃) (hint4 n n₁) (hint4 n n₃)
  have hmem34 : MemLp (fun ω ↦ ‖V₃ ω‖ * ‖V₄ ω‖) 2 P :=
    hmem_prod V₃ V₄ (hmeas_v n' n₁') (hmeas_v n' n₃') (hint4 n' n₁') (hint4 n' n₃')
  have hint_prod : Integrable (fun ω ↦ ‖V₁ ω‖ * ‖V₂ ω‖ * (‖V₃ ω‖ * ‖V₄ ω‖)) P :=
    hmem12.integrable_mul hmem34
  have hintXY : Integrable (fun ω ↦ X ω * starRingEnd ℂ (Y ω)) P :=
    hint_prod.mono' hXY_meas (Eventually.of_forall hpt)
  refine ⟨hintXY, ?_⟩
  have hcs12 := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (hmem2 n n₁) (hmem2 n n₃)
  have hcs34 := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (hmem2 n' n₁') (hmem2 n' n₃')
  have hcs_sq (m a b : Fin d → ℤ) (hm : m ≠ 0) :
      (∫ ω, ‖quadModePair G m a (m - a) ω‖ ^ 2 * ‖quadModePair G m b (m - b) ω‖ ^ 2 ∂P) ≤
        4 * (∫ ω, ‖quadModePair G m a (m - a) ω‖ ^ 2 ∂P) *
          (∫ ω, ‖quadModePair G m b (m - b) ω‖ ^ 2 ∂P) := by
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (hmem_sq m a) (hmem_sq m b)
    have h4a : ∫ ω, (‖quadModePair G m a (m - a) ω‖ ^ 2) ^ 2 ∂P ≤
        4 * (∫ ω, ‖quadModePair G m a (m - a) ω‖ ^ 2 ∂P) ^ 2 := by
      simpa only [show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 from fun _ ↦ by ring] using
        integral_norm_pow_four_quadModePair_le (G := G) (P := P) hm (add_sub_cancel a m)
    have h4b : ∫ ω, (‖quadModePair G m b (m - b) ω‖ ^ 2) ^ 2 ∂P ≤
        4 * (∫ ω, ‖quadModePair G m b (m - b) ω‖ ^ 2 ∂P) ^ 2 := by
      simpa only [show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 from fun _ ↦ by ring] using
        integral_norm_pow_four_quadModePair_le (G := G) (P := P) hm (add_sub_cancel b m)
    have hmul :
        (∫ ω, ‖quadModePair G m a (m - a) ω‖ ^ 2 * ‖quadModePair G m b (m - b) ω‖ ^ 2 ∂P) ^ 2 ≤
          (4 * (∫ ω, ‖quadModePair G m a (m - a) ω‖ ^ 2 ∂P) *
            (∫ ω, ‖quadModePair G m b (m - b) ω‖ ^ 2 ∂P)) ^ 2 :=
      hcs.trans ((mul_le_mul h4a h4b (integral_nonneg fun _ ↦ sq_nonneg _)
        (by positivity)).trans_eq (by ring))
    exact (sq_le_sq₀ (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _))
        (integral_nonneg fun _ ↦ sq_nonneg _))).mp hmul
  by_cases hn0 : n = 0
  · subst hn0
    have hX0 : ∀ ω, X ω = 0 := fun ω ↦ by simp [X]
    simp [hX0]
  by_cases hn'0 : n' = 0
  · subst hn'0
    have hY0 : ∀ ω, Y ω = 0 := fun ω ↦ by simp [Y]
    simp [hY0]
  have h12_norm : ∫ ω, ‖V₁ ω‖ * ‖V₂ ω‖ ∂P ≤
      Real.sqrt (∫ ω, ‖V₁ ω‖ ^ 2 ∂P) * Real.sqrt (∫ ω, ‖V₂ ω‖ ^ 2 ∂P) := by
    refine (Real.sqrt_le_sqrt hcs12).trans' ?_ |>.trans_eq (by
      rw [Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)])
    exact (Real.sqrt_sq (integral_nonneg fun _ ↦
      mul_nonneg (norm_nonneg _) (norm_nonneg _))).symm.le
  have h34_norm : ∫ ω, ‖V₃ ω‖ * ‖V₄ ω‖ ∂P ≤
      Real.sqrt (∫ ω, ‖V₃ ω‖ ^ 2 ∂P) * Real.sqrt (∫ ω, ‖V₄ ω‖ ^ 2 ∂P) := by
    refine (Real.sqrt_le_sqrt hcs34).trans' ?_ |>.trans_eq (by
      rw [Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)])
    exact (Real.sqrt_sq (integral_nonneg fun _ ↦
      mul_nonneg (norm_nonneg _) (norm_nonneg _))).symm.le
  have hXY_bd : ‖∫ ω, X ω * starRingEnd ℂ (Y ω) ∂P‖ ≤
      4 * Real.sqrt (∫ ω, ‖V₁ ω‖ ^ 2 ∂P) * Real.sqrt (∫ ω, ‖V₂ ω‖ ^ 2 ∂P) *
        Real.sqrt (∫ ω, ‖V₃ ω‖ ^ 2 ∂P) * Real.sqrt (∫ ω, ‖V₄ ω‖ ^ 2 ∂P) := by
    have hcs_all := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hmem12 hmem34
    have hsq12 : ∫ ω, (‖V₁ ω‖ * ‖V₂ ω‖) ^ 2 ∂P ≤
        4 * (∫ ω, ‖V₁ ω‖ ^ 2 ∂P) * (∫ ω, ‖V₂ ω‖ ^ 2 ∂P) := by
      simpa only [mul_pow] using hcs_sq n n₁ n₃ hn0
    have hsq34 : ∫ ω, (‖V₃ ω‖ * ‖V₄ ω‖) ^ 2 ∂P ≤
        4 * (∫ ω, ‖V₃ ω‖ ^ 2 ∂P) * (∫ ω, ‖V₄ ω‖ ^ 2 ∂P) := by
      simpa only [mul_pow] using hcs_sq n' n₁' n₃' hn'0
    have hle1 : ∫ ω, ‖V₁ ω‖ * ‖V₂ ω‖ * (‖V₃ ω‖ * ‖V₄ ω‖) ∂P ≤
        4 * Real.sqrt (∫ ω, ‖V₁ ω‖ ^ 2 ∂P) * Real.sqrt (∫ ω, ‖V₂ ω‖ ^ 2 ∂P) *
          Real.sqrt (∫ ω, ‖V₃ ω‖ ^ 2 ∂P) * Real.sqrt (∫ ω, ‖V₄ ω‖ ^ 2 ∂P) := by
      refine (sq_le_sq₀ (integral_nonneg fun _ ↦ mul_nonneg (mul_nonneg (norm_nonneg _)
        (norm_nonneg _)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))) (by positivity)).mp ?_
      refine hcs_all.trans ((mul_le_mul hsq12 hsq34 (integral_nonneg fun _ ↦ sq_nonneg _)
        (by positivity)).trans_eq ?_)
      rw [mul_pow, mul_pow, mul_pow, mul_pow,
        Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
        Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
        Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
        Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]; ring
    exact (norm_integral_le_integral_norm _).trans
      ((integral_mono hintXY.norm hint_prod hpt).trans hle1)
  have hX_bd : ‖∫ ω, X ω ∂P‖ ≤
      Real.sqrt (∫ ω, ‖V₁ ω‖ ^ 2 ∂P) * Real.sqrt (∫ ω, ‖V₂ ω‖ ^ 2 ∂P) :=
    (norm_integral_le_integral_norm _).trans ((integral_mono
      (integrable_quadModePair_inner (G := G) (P := P) n n₁ (n - n₁) n₃ (n - n₃)).norm
      ((hmem2 n n₁).integrable_mul (hmem2 n n₃)) fun _ ↦ norm_inner_le_norm _ _).trans h12_norm)
  have hY_bd : ‖∫ ω, Y ω ∂P‖ ≤
      Real.sqrt (∫ ω, ‖V₃ ω‖ ^ 2 ∂P) * Real.sqrt (∫ ω, ‖V₄ ω‖ ^ 2 ∂P) :=
    (norm_integral_le_integral_norm _).trans ((integral_mono
      (integrable_quadModePair_inner (G := G) (P := P) n' n₁' (n' - n₁') n₃' (n' - n₃')).norm
      ((hmem2 n' n₁').integrable_mul (hmem2 n' n₃')) fun _ ↦ norm_inner_le_norm _ _).trans
      h34_norm)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_conj]
  linarith only [hXY_bd, mul_le_mul hX_bd hY_bd (norm_nonneg _) (by positivity)]

private lemma freqPairDist_sq_le_of_not_disjoint {d : ℕ} {n n' n₁ n₃ n₁' n₃' : Fin d → ℤ}
    (hmatch : ¬ ∀ a ∈ ([n₁, n - n₁, n₃, n - n₃] : List (Fin d → ℤ)),
      ∀ b ∈ ([n₁', n' - n₁', n₃', n' - n₃'] : List (Fin d → ℤ)), a ≠ b ∧ a + b ≠ 0) :
    freqPairDist n n' ^ 2 ≤ 8 * (‖halfDiffVec n n₁‖ ^ 2 + ‖halfDiffVec n n₃‖ ^ 2 +
      ‖halfDiffVec n' n₁'‖ ^ 2 + ‖halfDiffVec n' n₃'‖ ^ 2) := by
  push Not at hmatch
  obtain ⟨a, ha, b, hb, hab⟩ := hmatch
  have hreal_u : ∃ u : Vec d, toRealVec a - (1 / 2 : ℝ) • toRealVec n = u ∧
      ‖u‖ ^ 2 ≤ ‖halfDiffVec n n₁‖ ^ 2 + ‖halfDiffVec n n₃‖ ^ 2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with ha_eq | ha_eq | ha_eq | ha_eq
    · refine ⟨-halfDiffVec n n₁, by ext i; simp [ha_eq, halfDiffVec_apply]; ring, ?_⟩
      rw [norm_neg]; linarith [sq_nonneg ‖halfDiffVec n n₃‖]
    · refine ⟨halfDiffVec n n₁, by ext i; simp [ha_eq, halfDiffVec_apply]; ring, ?_⟩
      linarith [sq_nonneg ‖halfDiffVec n n₃‖]
    · refine ⟨-halfDiffVec n n₃, by ext i; simp [ha_eq, halfDiffVec_apply]; ring, ?_⟩
      rw [norm_neg]; linarith [sq_nonneg ‖halfDiffVec n n₁‖]
    · refine ⟨halfDiffVec n n₃, by ext i; simp [ha_eq, halfDiffVec_apply]; ring, ?_⟩
      linarith [sq_nonneg ‖halfDiffVec n n₁‖]
  have hreal_v : ∃ v : Vec d, toRealVec b - (1 / 2 : ℝ) • toRealVec n' = v ∧
      ‖v‖ ^ 2 ≤ ‖halfDiffVec n' n₁'‖ ^ 2 + ‖halfDiffVec n' n₃'‖ ^ 2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with hb_eq | hb_eq | hb_eq | hb_eq
    · refine ⟨-halfDiffVec n' n₁', by ext i; simp [hb_eq, halfDiffVec_apply]; ring, ?_⟩
      rw [norm_neg]; linarith [sq_nonneg ‖halfDiffVec n' n₃'‖]
    · refine ⟨halfDiffVec n' n₁', by ext i; simp [hb_eq, halfDiffVec_apply]; ring, ?_⟩
      linarith [sq_nonneg ‖halfDiffVec n' n₃'‖]
    · refine ⟨-halfDiffVec n' n₃', by ext i; simp [hb_eq, halfDiffVec_apply]; ring, ?_⟩
      rw [norm_neg]; linarith [sq_nonneg ‖halfDiffVec n' n₁'‖]
    · refine ⟨halfDiffVec n' n₃', by ext i; simp [hb_eq, halfDiffVec_apply]; ring, ?_⟩
      linarith [sq_nonneg ‖halfDiffVec n' n₁'‖]
  obtain ⟨u, hu_eq, hu_sq⟩ := hreal_u
  obtain ⟨v, hv_eq, hv_sq⟩ := hreal_v
  have hrho : freqPairDist n n' ≤ 2 * (‖u‖ + ‖v‖) := by
    by_cases heq : a = b
    · have hvec : toRealVec (n - n') = (-2 : ℝ) • (u - v) := by
        ext i; have heq_i : (a i : ℝ) = (b i : ℝ) := by rw [heq]
        have hu_i := congrArg (fun z : Vec d ↦ z i) hu_eq
        have hv_i := congrArg (fun z : Vec d ↦ z i) hv_eq
        simp only [toRealVec_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Pi.sub_apply,
          Int.cast_sub] at hu_i hv_i ⊢
        linarith only [heq_i, hu_i, hv_i]
      refine (min_le_left _ _).trans ?_
      rw [hvec, norm_smul, Real.norm_of_nonpos (by norm_num), neg_neg]
      linarith only [norm_sub_le u v]
    · have hadd : a + b = 0 := hab heq
      have hvec : toRealVec (n + n') = (-2 : ℝ) • (u + v) := by
        ext i; have hadd_i : (a i : ℝ) + (b i : ℝ) = 0 := by exact_mod_cast congrFun hadd i
        have hu_i := congrArg (fun z : Vec d ↦ z i) hu_eq
        have hv_i := congrArg (fun z : Vec d ↦ z i) hv_eq
        simp only [toRealVec_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Pi.add_apply, Int.cast_add] at hu_i hv_i ⊢
        linarith only [hadd_i, hu_i, hv_i]
      refine (min_le_right _ _).trans ?_
      rw [hvec, norm_smul, Real.norm_of_nonpos (by norm_num), neg_neg]
      linarith only [norm_add_le u v]
  have hsq : freqPairDist n n' ^ 2 ≤ 4 * (‖u‖ + ‖v‖) ^ 2 :=
    (pow_le_pow_left₀ (freqPairDist_nonneg n n') hrho 2).trans_eq (by ring)
  nlinarith only [hsq, hu_sq, hv_sq, sq_nonneg (‖u‖ - ‖v‖)]

private lemma variance_shell_sum_symBox_le {d : ℕ} (_hd : 2 ≤ d) (α : ℝ) {t : ℝ} (ht : 0 < t)
    {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    let P := vecHermitianGaussianMeasure d
    let G := canonVecGaussianModes d
    let Sk (n : Fin d → ℤ) (ω : GaussianModeSpace d) : CVec d :=
      ∑ n₁ ∈ symBox n k, heatModeWeight α t n₁ (n - n₁) • quadModePair G n n₁ (n - n₁) ω
    ∀ C1 : ℝ, 0 < C1 →
      (∀ n ∈ freqShell d j, ∀ n₁ : Fin d → ℤ,
        (heatModeWeight α t n₁ (n - n₁)) ^ 2 *
            ∫ ω, ‖quadModePair G n n₁ (n - n₁) ω‖ ^ 2 ∂P ≤
          C1 * Real.exp (-t * (j : ℝ)) * (j : ℝ) ^ (-2 * α - (betaDim d : ℝ)) *
            (1 + ‖halfDiffVec n n₁‖ ^ 2) ^ 2 * Real.exp (-t * ‖halfDiffVec n n₁‖ ^ 2)) →
      ProbabilityTheory.variance (fun ω ↦ ∑ n ∈ freqShell d j, ‖Sk n ω‖ ^ 2) P ≤
        (5 * C1 ^ 2 *
          (∑' v : Fin d → ℤ,
            (1 + (freqSq v : ℝ) / 4) * Real.exp (-(t / 16) * (freqSq v : ℝ))) ^ 4 *
          (2 * ∑' v : Fin d → ℤ, Real.exp (-(t / 32) * (freqSq v : ℝ)))) *
          (freqShell d j).card * Real.exp (-2 * t * (j : ℝ)) *
          (j : ℝ) ^ (-4 * α - 2 * (betaDim d : ℝ)) := by
  classical
  intro P G Sk C1 hC1 hquad_bd
  have hjpos : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
  let w (n n₁ : Fin d → ℤ) : ℝ := heatModeWeight α t n₁ (n - n₁)
  let V (n n₁ : Fin d → ℤ) (ω : GaussianModeSpace d) : CVec d :=
    quadModePair G n n₁ (n - n₁) ω
  let W (ω : GaussianModeSpace d) : ℝ := ∑ n ∈ freqShell d j, ‖Sk n ω‖ ^ 2
  have hSk_meas (n : Fin d → ℤ) : Measurable (Sk n) :=
    Finset.measurable_sum _ fun n₁ _ ↦
      (measurable_quadModePair n n₁ (n - n₁)).const_smul (w n n₁)
  have hW_meas : Measurable W :=
    Finset.measurable_sum _ fun n _ ↦ (hSk_meas n).norm.pow_const 2
  have hW_sq_int : Integrable (fun ω ↦ W ω ^ 2) P := by
    let B (ω : GaussianModeSpace d) : ℝ :=
      ((freqShell d j).card : ℝ) * ∑ n ∈ freqShell d j,
        ((symBox n k).card : ℝ) ^ 3 * ∑ n₁ ∈ symBox n k,
          w n n₁ ^ 4 * ‖V n n₁ ω‖ ^ 4
    have hB_int : Integrable B P :=
      (integrable_finsetSum _ fun n _ ↦
        (integrable_finsetSum _ fun n₁ _ ↦
          (integrable_norm_pow_four_quadModePair n n₁ (n - n₁)).const_mul _).const_mul _
        ).const_mul _
    refine hB_int.mono' ((hW_meas.pow_const 2).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hSk_pow4 (n : Fin d → ℤ) : ‖Sk n ω‖ ^ 4 ≤
        ((symBox n k).card : ℝ) ^ 3 * ∑ n₁ ∈ symBox n k, w n n₁ ^ 4 * ‖V n n₁ ω‖ ^ 4 := by
      have h1 : ‖Sk n ω‖ ≤ ∑ n₁ ∈ symBox n k, w n n₁ * ‖V n n₁ ω‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun n₁ _ ↦ by
          rw [norm_smul, Real.norm_of_nonneg (heatModeWeight_nonneg ..)])
      have h2 : ‖Sk n ω‖ ^ 2 ≤ ((symBox n k).card : ℝ) *
          ∑ n₁ ∈ symBox n k, (w n n₁ * ‖V n n₁ ω‖) ^ 2 := by
        refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (symBox n k)
          (fun _ ↦ (1 : ℝ)) (fun n₁ ↦ w n n₁ * ‖V n n₁ ω‖)
        simpa using hcs
      have h3 : (∑ n₁ ∈ symBox n k, (w n n₁ * ‖V n n₁ ω‖) ^ 2) ^ 2 ≤
          ((symBox n k).card : ℝ) *
            ∑ n₁ ∈ symBox n k, ((w n n₁ * ‖V n n₁ ω‖) ^ 2) ^ 2 := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (symBox n k)
          (fun _ ↦ (1 : ℝ)) (fun n₁ ↦ (w n n₁ * ‖V n n₁ ω‖) ^ 2)
        simpa using hcs
      calc ‖Sk n ω‖ ^ 4 = (‖Sk n ω‖ ^ 2) ^ 2 := by ring
        _ ≤ (((symBox n k).card : ℝ) *
              ∑ n₁ ∈ symBox n k, (w n n₁ * ‖V n n₁ ω‖) ^ 2) ^ 2 :=
            pow_le_pow_left₀ (sq_nonneg _) h2 2
        _ ≤ ((symBox n k).card : ℝ) ^ 2 *
              (((symBox n k).card : ℝ) *
                ∑ n₁ ∈ symBox n k, ((w n n₁ * ‖V n n₁ ω‖) ^ 2) ^ 2) := by
            rw [mul_pow]; exact mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
        _ = ((symBox n k).card : ℝ) ^ 3 *
              ∑ n₁ ∈ symBox n k, w n n₁ ^ 4 * ‖V n n₁ ω‖ ^ 4 := by
            rw [← mul_assoc, show ((symBox n k).card : ℝ) ^ 2 * ((symBox n k).card : ℝ) =
              ((symBox n k).card : ℝ) ^ 3 by ring]
            congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hW_sq : W ω ^ 2 ≤ ((freqShell d j).card : ℝ) * ∑ n ∈ freqShell d j, ‖Sk n ω‖ ^ 4 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (freqShell d j)
        (fun _ ↦ (1 : ℝ)) (fun n ↦ ‖Sk n ω‖ ^ 2)
      simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
        show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 from fun _ ↦ by ring] using hcs
    exact hW_sq.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ hSk_pow4 n)
      (Nat.cast_nonneg _))
  have hW_mem : MemLp W 2 P :=
    (memLp_two_iff_integrable_sq hW_meas.aestronglyMeasurable).mpr hW_sq_int
  have hvar_eq : ProbabilityTheory.variance W P =
      (∫ ω, W ω ^ 2 ∂P) - (∫ ω, W ω ∂P) ^ 2 := by
    simpa [Pi.pow_apply] using ProbabilityTheory.variance_eq_sub hW_mem
  let Idx := Σ n : Fin d → ℤ, (Fin d → ℤ) × (Fin d → ℤ)
  let idx : Finset Idx := (freqShell d j).sigma fun n ↦ symBox n k ×ˢ symBox n k
  let wt (p : Idx) : ℝ := w p.1 p.2.1 * w p.1 p.2.2
  let ZZ (p : Idx) (ω : GaussianModeSpace d) : ℂ := ⟪V p.1 p.2.1 ω, V p.1 p.2.2 ω⟫_ℂ
  have hW_C (ω : GaussianModeSpace d) :
      ((W ω : ℝ) : ℂ) = ∑ p ∈ idx, (wt p : ℂ) * ZZ p ω := by
    have hSk_C (n : Fin d → ℤ) : ((‖Sk n ω‖ ^ 2 : ℝ) : ℂ) =
        ∑ q ∈ symBox n k ×ˢ symBox n k,
          ((w n q.1 * w n q.2 : ℝ) : ℂ) * ⟪V n q.1 ω, V n q.2 ω⟫_ℂ := by
      rw [show ((‖Sk n ω‖ ^ 2 : ℝ) : ℂ) = ⟪Sk n ω, Sk n ω⟫_ℂ by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast]
      have hsmul (r : ℝ) (v : CVec d) : r • v = (r : ℂ) • v := by ext i; simp [Complex.real_smul]
      simp_rw [Sk, hsmul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal]
      rw [Finset.sum_product]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
    dsimp only [idx, wt, ZZ, w, V]
    rw [show W ω = ∑ n ∈ freqShell d j, ‖Sk n ω‖ ^ 2 from rfl, Complex.ofReal_sum,
      Finset.sum_congr rfl fun n _ ↦ hSk_C n, Finset.sum_sigma']
  have hZZ_int (p : Idx) : Integrable (fun ω ↦ (wt p : ℂ) * ZZ p ω) P :=
    (integrable_quadModePair_inner (G := G) (P := P) p.1 p.2.1 (p.1 - p.2.1)
      p.2.2 (p.1 - p.2.2)).const_mul _
  have hCov_int (p q : Idx) :
      Integrable (fun ω ↦ ((wt p * wt q : ℝ) : ℂ) * (ZZ p ω * starRingEnd ℂ (ZZ q ω))) P :=
    (quadModePair_inner_integrable_mul_conj p.1 q.1 p.2.1 p.2.2 q.2.1 q.2.2).1.const_mul _
  let Cov (p q : Idx) : ℂ :=
    (∫ ω, ZZ p ω * starRingEnd ℂ (ZZ q ω) ∂P) -
      (∫ ω, ZZ p ω ∂P) * starRingEnd ℂ (∫ ω, ZZ q ω ∂P)
  have hvar_C : ((ProbabilityTheory.variance W P : ℝ) : ℂ) =
      ∑ p ∈ idx, ∑ q ∈ idx, ((wt p * wt q : ℝ) : ℂ) * Cov p q := by
    rw [hvar_eq, Complex.ofReal_sub, Complex.ofReal_pow, ← integral_complex_ofReal,
      ← integral_complex_ofReal]
    have hsq_pt (ω : GaussianModeSpace d) : ((W ω ^ 2 : ℝ) : ℂ) =
        ∑ p ∈ idx, ∑ q ∈ idx, ((wt p * wt q : ℝ) : ℂ) * (ZZ p ω * starRingEnd ℂ (ZZ q ω)) := by
      have hreal : starRingEnd ℂ ((W ω : ℝ) : ℂ) = ((W ω : ℝ) : ℂ) := Complex.conj_ofReal _
      calc ((W ω ^ 2 : ℝ) : ℂ)
          = ((W ω : ℝ) : ℂ) * starRingEnd ℂ ((W ω : ℝ) : ℂ) := by
            rw [hreal]; push_cast; ring
        _ = (∑ p ∈ idx, (wt p : ℂ) * ZZ p ω) *
              starRingEnd ℂ (∑ q ∈ idx, (wt q : ℂ) * ZZ q ω) := by rw [hW_C]
        _ = (∑ p ∈ idx, (wt p : ℂ) * ZZ p ω) *
              ∑ q ∈ idx, (wt q : ℂ) * starRingEnd ℂ (ZZ q ω) := by
            congr 1; rw [map_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [map_mul, Complex.conj_ofReal]
        _ = ∑ p ∈ idx, ∑ q ∈ idx,
              ((wt p * wt q : ℝ) : ℂ) * (ZZ p ω * starRingEnd ℂ (ZZ q ω)) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
            push_cast; ring
    have hmean_sq : (∫ ω, ((W ω : ℝ) : ℂ) ∂P) ^ 2 =
        ∑ p ∈ idx, ∑ q ∈ idx,
          ((wt p * wt q : ℝ) : ℂ) * ((∫ ω, ZZ p ω ∂P) * starRingEnd ℂ (∫ ω, ZZ q ω ∂P)) := by
      have hint_re : (∫ ω, ((W ω : ℝ) : ℂ) ∂P) = ∑ p ∈ idx, (wt p : ℂ) * ∫ ω, ZZ p ω ∂P := by
        simp_rw [hW_C, integral_finsetSum _ fun p _ ↦ hZZ_int p, integral_const_mul]
      have hconj : starRingEnd ℂ (∫ ω, ((W ω : ℝ) : ℂ) ∂P) = ∫ ω, ((W ω : ℝ) : ℂ) ∂P := by
        rw [integral_complex_ofReal, Complex.conj_ofReal]
      calc (∫ ω, ((W ω : ℝ) : ℂ) ∂P) ^ 2
          = (∫ ω, ((W ω : ℝ) : ℂ) ∂P) * starRingEnd ℂ (∫ ω, ((W ω : ℝ) : ℂ) ∂P) := by
            rw [hconj, sq]
        _ = (∑ p ∈ idx, (wt p : ℂ) * ∫ ω, ZZ p ω ∂P) *
              starRingEnd ℂ (∑ q ∈ idx, (wt q : ℂ) * ∫ ω, ZZ q ω ∂P) := by rw [hint_re]
        _ = (∑ p ∈ idx, (wt p : ℂ) * ∫ ω, ZZ p ω ∂P) *
              ∑ q ∈ idx, (wt q : ℂ) * starRingEnd ℂ (∫ ω, ZZ q ω ∂P) := by
            congr 1; rw [map_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [map_mul, Complex.conj_ofReal]
        _ = ∑ p ∈ idx, ∑ q ∈ idx, ((wt p * wt q : ℝ) : ℂ) *
              ((∫ ω, ZZ p ω ∂P) * starRingEnd ℂ (∫ ω, ZZ q ω ∂P)) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
            push_cast; ring
    rw [funext hsq_pt, integral_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ hCov_int p q,
      hmean_sq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [integral_finsetSum _ fun q _ ↦ hCov_int p q, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [integral_const_mul]; dsimp only [Cov]; ring
  have hvar_norm : ProbabilityTheory.variance W P ≤
      ∑ p ∈ idx, ∑ q ∈ idx, wt p * wt q * ‖Cov p q‖ := by
    have hnn := ProbabilityTheory.variance_nonneg W P
    rw [← Real.norm_of_nonneg hnn, ← Complex.norm_real, hvar_C]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun q _ ↦ ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (mul_nonneg
      (heatModeWeight_nonneg ..) (heatModeWeight_nonneg ..)) (mul_nonneg (heatModeWeight_nonneg ..)
      (heatModeWeight_nonneg ..)))]
  let term (m a : Fin d → ℤ) : ℝ :=
    (1 + ‖halfDiffVec m a‖ ^ 2) * Real.exp (-(t / 4) * ‖halfDiffVec m a‖ ^ 2)
  have hterm_nn (m a : Fin d → ℤ) : 0 ≤ term m a := by positivity
  have hsqrt_bd (m a : Fin d → ℤ) (hm : m ∈ freqShell d j) :
      w m a * Real.sqrt (∫ ω, ‖V m a ω‖ ^ 2 ∂P) ≤
        Real.sqrt C1 * Real.exp (-(t / 2) * (j : ℝ)) *
          (j : ℝ) ^ (-α - (betaDim d : ℝ) / 2) *
          (term m a * Real.exp (-(t / 4) * ‖halfDiffVec m a‖ ^ 2)) := by
    have h1 := hquad_bd m hm a
    refine (sq_le_sq₀ (mul_nonneg (heatModeWeight_nonneg ..) (Real.sqrt_nonneg _))
      (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _), mul_pow, mul_pow, mul_pow,
      mul_pow, Real.sq_sqrt hC1.le, ← Real.exp_nat_mul,
      ← Real.rpow_natCast ((j : ℝ) ^ (-α - (betaDim d : ℝ) / 2)) 2, ← Real.rpow_mul hjpos.le]
    refine h1.trans_eq ?_
    have hexp_m : (term m a) ^ 2 * (Real.exp (-(t / 4) * ‖halfDiffVec m a‖ ^ 2)) ^ 2 =
        (1 + ‖halfDiffVec m a‖ ^ 2) ^ 2 * Real.exp (-t * ‖halfDiffVec m a‖ ^ 2) := by
      dsimp only [term]
      rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
      congr 1; push_cast; ring
    have hrpow_j : (-α - (betaDim d : ℝ) / 2) * (2 : ℕ) = -2 * α - (betaDim d : ℝ) := by
      push_cast; ring
    rw [hrpow_j, hexp_m, show ((2 : ℕ) : ℝ) * (-(t / 2) * (j : ℝ)) = -t * (j : ℝ) by
      push_cast; ring]
    ring
  let base : ℝ := 5 * C1 ^ 2 * Real.exp (-2 * t * (j : ℝ)) *
    (j : ℝ) ^ (-4 * α - 2 * (betaDim d : ℝ))
  have hbase_nn : 0 ≤ base := by positivity
  have hpair_bd (p q : Idx) (hp : p ∈ idx) (hq : q ∈ idx) :
      wt p * wt q * ‖Cov p q‖ ≤
        base * Real.exp (-(t / 32) * freqPairDist p.1 q.1 ^ 2) *
          (term p.1 p.2.1 * term p.1 p.2.2 * term q.1 q.2.1 * term q.1 q.2.2) := by
    have hp_sh : p.1 ∈ freqShell d j := (Finset.mem_sigma.mp hp).1
    have hq_sh : q.1 ∈ freqShell d j := (Finset.mem_sigma.mp hq).1
    by_cases hdisj : ∀ a ∈ ([p.2.1, p.1 - p.2.1, p.2.2, p.1 - p.2.2] : List (Fin d → ℤ)),
        ∀ b ∈ ([q.2.1, q.1 - q.2.1, q.2.2, q.1 - q.2.2] : List (Fin d → ℤ)), a ≠ b ∧ a + b ≠ 0
    · have hcov0 : Cov p q = 0 := cov_quadModePair_inner_eq_zero_of_disjoint hdisj
      rw [hcov0, norm_zero, mul_zero]; positivity
    · have hrho := freqPairDist_sq_le_of_not_disjoint hdisj
      have hexp_rho :
          Real.exp (-(t / 4) * ‖halfDiffVec p.1 p.2.1‖ ^ 2) *
            Real.exp (-(t / 4) * ‖halfDiffVec p.1 p.2.2‖ ^ 2) *
            Real.exp (-(t / 4) * ‖halfDiffVec q.1 q.2.1‖ ^ 2) *
            Real.exp (-(t / 4) * ‖halfDiffVec q.1 q.2.2‖ ^ 2) ≤
          Real.exp (-(t / 32) * freqPairDist p.1 q.1 ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith only [ht, hrho])
      have hcov_bd := (quadModePair_inner_integrable_mul_conj p.1 q.1 p.2.1 p.2.2 q.2.1 q.2.2).2
      have hwt_nn : 0 ≤ wt p * wt q := mul_nonneg (mul_nonneg (heatModeWeight_nonneg ..)
        (heatModeWeight_nonneg ..)) (mul_nonneg (heatModeWeight_nonneg ..)
        (heatModeWeight_nonneg ..))
      have hnn_m (m a : Fin d → ℤ) : 0 ≤ w m a * Real.sqrt (∫ ω, ‖V m a ω‖ ^ 2 ∂P) :=
        mul_nonneg (heatModeWeight_nonneg ..) (Real.sqrt_nonneg _)
      have h4 := mul_le_mul (mul_le_mul (mul_le_mul (hsqrt_bd p.1 p.2.1 hp_sh)
        (hsqrt_bd p.1 p.2.2 hp_sh) (hnn_m p.1 p.2.2) (by positivity))
        (hsqrt_bd q.1 q.2.1 hq_sh) (hnn_m q.1 q.2.1) (by positivity))
        (hsqrt_bd q.1 q.2.2 hq_sh) (hnn_m q.1 q.2.2) (by positivity)
      have h4_eq :
          (w p.1 p.2.1 * Real.sqrt (∫ ω, ‖V p.1 p.2.1 ω‖ ^ 2 ∂P)) *
            (w p.1 p.2.2 * Real.sqrt (∫ ω, ‖V p.1 p.2.2 ω‖ ^ 2 ∂P)) *
            (w q.1 q.2.1 * Real.sqrt (∫ ω, ‖V q.1 q.2.1 ω‖ ^ 2 ∂P)) *
            (w q.1 q.2.2 * Real.sqrt (∫ ω, ‖V q.1 q.2.2 ω‖ ^ 2 ∂P)) =
          wt p * wt q * (Real.sqrt (∫ ω, ‖V p.1 p.2.1 ω‖ ^ 2 ∂P) *
            Real.sqrt (∫ ω, ‖V p.1 p.2.2 ω‖ ^ 2 ∂P) *
            Real.sqrt (∫ ω, ‖V q.1 q.2.1 ω‖ ^ 2 ∂P) *
            Real.sqrt (∫ ω, ‖V q.1 q.2.2 ω‖ ^ 2 ∂P)) := by
        dsimp only [wt]; ring
      have hrhs_eq :
          (Real.sqrt C1 * Real.exp (-(t / 2) * (j : ℝ)) *
              (j : ℝ) ^ (-α - (betaDim d : ℝ) / 2) *
              (term p.1 p.2.1 * Real.exp (-(t / 4) * ‖halfDiffVec p.1 p.2.1‖ ^ 2))) *
            (Real.sqrt C1 * Real.exp (-(t / 2) * (j : ℝ)) *
              (j : ℝ) ^ (-α - (betaDim d : ℝ) / 2) *
              (term p.1 p.2.2 * Real.exp (-(t / 4) * ‖halfDiffVec p.1 p.2.2‖ ^ 2))) *
            (Real.sqrt C1 * Real.exp (-(t / 2) * (j : ℝ)) *
              (j : ℝ) ^ (-α - (betaDim d : ℝ) / 2) *
              (term q.1 q.2.1 * Real.exp (-(t / 4) * ‖halfDiffVec q.1 q.2.1‖ ^ 2))) *
            (Real.sqrt C1 * Real.exp (-(t / 2) * (j : ℝ)) *
              (j : ℝ) ^ (-α - (betaDim d : ℝ) / 2) *
              (term q.1 q.2.2 * Real.exp (-(t / 4) * ‖halfDiffVec q.1 q.2.2‖ ^ 2))) =
          C1 ^ 2 * Real.exp (-2 * t * (j : ℝ)) * (j : ℝ) ^ (-4 * α - 2 * (betaDim d : ℝ)) *
            (Real.exp (-(t / 4) * ‖halfDiffVec p.1 p.2.1‖ ^ 2) *
              Real.exp (-(t / 4) * ‖halfDiffVec p.1 p.2.2‖ ^ 2) *
              Real.exp (-(t / 4) * ‖halfDiffVec q.1 q.2.1‖ ^ 2) *
              Real.exp (-(t / 4) * ‖halfDiffVec q.1 q.2.2‖ ^ 2)) *
            (term p.1 p.2.1 * term p.1 p.2.2 * term q.1 q.2.1 * term q.1 q.2.2) := by
        have hc_sq : Real.sqrt C1 * Real.sqrt C1 * Real.sqrt C1 * Real.sqrt C1 = C1 ^ 2 := by
          calc Real.sqrt C1 * Real.sqrt C1 * Real.sqrt C1 * Real.sqrt C1
              = (Real.sqrt C1 * Real.sqrt C1) * (Real.sqrt C1 * Real.sqrt C1) := by ring
            _ = C1 * C1 := by rw [Real.mul_self_sqrt hC1.le]
            _ = C1 ^ 2 := by ring
        have he_j : Real.exp (-(t / 2) * (j : ℝ)) * Real.exp (-(t / 2) * (j : ℝ)) *
            Real.exp (-(t / 2) * (j : ℝ)) * Real.exp (-(t / 2) * (j : ℝ)) =
            Real.exp (-2 * t * (j : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
        have hj_4 : (j : ℝ) ^ (-α - (betaDim d : ℝ) / 2) *
            (j : ℝ) ^ (-α - (betaDim d : ℝ) / 2) *
            (j : ℝ) ^ (-α - (betaDim d : ℝ) / 2) *
            (j : ℝ) ^ (-α - (betaDim d : ℝ) / 2) =
            (j : ℝ) ^ (-4 * α - 2 * (betaDim d : ℝ)) := by
          rw [← Real.rpow_add hjpos, ← Real.rpow_add hjpos, ← Real.rpow_add hjpos]
          congr 1; ring
        calc _ = (Real.sqrt C1 * Real.sqrt C1 * Real.sqrt C1 * Real.sqrt C1) *
              (Real.exp (-(t / 2) * (j : ℝ)) * Real.exp (-(t / 2) * (j : ℝ)) *
                Real.exp (-(t / 2) * (j : ℝ)) * Real.exp (-(t / 2) * (j : ℝ))) *
              ((j : ℝ) ^ (-α - (betaDim d : ℝ) / 2) *
                (j : ℝ) ^ (-α - (betaDim d : ℝ) / 2) *
                (j : ℝ) ^ (-α - (betaDim d : ℝ) / 2) *
                (j : ℝ) ^ (-α - (betaDim d : ℝ) / 2)) *
              (Real.exp (-(t / 4) * ‖halfDiffVec p.1 p.2.1‖ ^ 2) *
                Real.exp (-(t / 4) * ‖halfDiffVec p.1 p.2.2‖ ^ 2) *
                Real.exp (-(t / 4) * ‖halfDiffVec q.1 q.2.1‖ ^ 2) *
                Real.exp (-(t / 4) * ‖halfDiffVec q.1 q.2.2‖ ^ 2)) *
              (term p.1 p.2.1 * term p.1 p.2.2 * term q.1 q.2.1 * term q.1 q.2.2) := by ring
          _ = _ := by rw [hc_sq, he_j, hj_4]
      rw [h4_eq, hrhs_eq] at h4
      have h5 := (mul_le_mul_of_nonneg_left hcov_bd hwt_nn).trans
        ((mul_le_mul_of_nonneg_left h4 (by norm_num : (0 : ℝ) ≤ 5)).trans_eq' (by ring))
      have hterm_prod_nn :
          0 ≤ term p.1 p.2.1 * term p.1 p.2.2 * term q.1 q.2.1 * term q.1 q.2.2 := by positivity
      calc wt p * wt q * ‖Cov p q‖
          ≤ base * (Real.exp (-(t / 4) * ‖halfDiffVec p.1 p.2.1‖ ^ 2) *
              Real.exp (-(t / 4) * ‖halfDiffVec p.1 p.2.2‖ ^ 2) *
              Real.exp (-(t / 4) * ‖halfDiffVec q.1 q.2.1‖ ^ 2) *
              Real.exp (-(t / 4) * ‖halfDiffVec q.1 q.2.2‖ ^ 2)) *
              (term p.1 p.2.1 * term p.1 p.2.2 * term q.1 q.2.1 * term q.1 q.2.2) :=
            h5.trans_eq (by dsimp only [base]; ring)
        _ ≤ base * Real.exp (-(t / 32) * freqPairDist p.1 q.1 ^ 2) *
              (term p.1 p.2.1 * term p.1 p.2.2 * term q.1 q.2.1 * term q.1 q.2.2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_rho hbase_nn) hterm_prod_nn
  let K_hd : ℝ := ∑' v : Fin d → ℤ,
    (1 + (freqSq v : ℝ) / 4) * Real.exp (-(t / 16) * (freqSq v : ℝ))
  have hK_hd_nn : 0 ≤ K_hd := tsum_nonneg fun _ ↦ by positivity
  have hsym_bd (m : Fin d → ℤ) : ∑ a ∈ symBox m k, term m a ≤ K_hd := by
    obtain ⟨hs_hd, hts_hd⟩ := summable_halfDiff_rpow_mul_exp m 1 (by positivity : 0 < t / 4)
    have hpow1 : ∀ a, (1 + ‖halfDiffVec m a‖ ^ 2) ^ 1 *
        Real.exp (-(t / 4) * ‖halfDiffVec m a‖ ^ 2) = term m a := fun _ ↦ by
      dsimp only [term]; rw [pow_one]
    have hts1 : ∑' v : Fin d → ℤ,
        (1 + (freqSq v : ℝ) / 4) ^ 1 * Real.exp (-((t / 4) / 4) * (freqSq v : ℝ)) = K_hd := by
      refine tsum_congr fun _ ↦ ?_; rw [pow_one]; ring_nf
    refine ((hs_hd.sum_le_tsum (symBox m k) fun _ _ ↦ by positivity).trans_eq' ?_).trans
      (hts_hd.trans_eq hts1)
    exact Finset.sum_congr rfl fun a _ ↦ hpow1 a
  let K_rho : ℝ := ∑' v : Fin d → ℤ, Real.exp (-(t / 32) * (freqSq v : ℝ))
  have hK_rho_sum : Summable (fun v : Fin d → ℤ ↦ Real.exp (-(t / 32) * (freqSq v : ℝ))) := by
    refine (summable_freqSq_rpow_mul_exp (d := d) 0 (by positivity : 0 < t / 64)).congr fun v ↦ ?_
    rw [Real.rpow_zero, one_mul]; ring_nf
  have hrho_bd (n : Fin d → ℤ) :
      ∑ n' ∈ freqShell d j, Real.exp (-(t / 32) * freqPairDist n n' ^ 2) ≤ 2 * K_rho := by
    have hinj1 : Function.Injective (fun n' : Fin d → ℤ ↦ n - n') :=
      fun a b h ↦ by ext i; have hi := congrFun h i; dsimp at hi; omega
    have hinj2 : Function.Injective (fun n' : Fin d → ℤ ↦ n + n') :=
      fun a b h ↦ by ext i; have hi := congrFun h i; dsimp at hi; omega
    have hpt_n' (n' : Fin d → ℤ) :
        Real.exp (-(t / 32) * freqPairDist n n' ^ 2) ≤
          Real.exp (-(t / 32) * (freqSq (n - n') : ℝ)) +
            Real.exp (-(t / 32) * (freqSq (n + n') : ℝ)) := by
      have hmin : freqPairDist n n' ^ 2 = (freqSq (n - n') : ℝ) ∨
          freqPairDist n n' ^ 2 = (freqSq (n + n') : ℝ) := by
        rw [freqPairDist_def, ← norm_toRealVec_sq (n - n'), ← norm_toRealVec_sq (n + n')]
        rcases min_choice ‖toRealVec (n - n')‖ ‖toRealVec (n + n')‖ with h | h <;> rw [h]
        exacts [Or.inl rfl, Or.inr rfl]
      rcases hmin with h | h <;> rw [h]
      exacts [le_add_of_nonneg_right (Real.exp_pos _).le,
        le_add_of_nonneg_left (Real.exp_pos _).le]
    have hs1 : ∑ n' ∈ freqShell d j, Real.exp (-(t / 32) * (freqSq (n - n') : ℝ)) ≤ K_rho := by
      rw [← Finset.sum_image (f := fun v : Fin d → ℤ ↦ Real.exp (-(t / 32) * (freqSq v : ℝ)))
        (g := fun n' ↦ n - n') (fun _ _ _ _ h ↦ hinj1 h)]
      exact hK_rho_sum.sum_le_tsum _ fun _ _ ↦ (Real.exp_pos _).le
    have hs2 : ∑ n' ∈ freqShell d j, Real.exp (-(t / 32) * (freqSq (n + n') : ℝ)) ≤ K_rho := by
      rw [← Finset.sum_image (f := fun v : Fin d → ℤ ↦ Real.exp (-(t / 32) * (freqSq v : ℝ)))
        (g := fun n' ↦ n + n') (fun _ _ _ _ h ↦ hinj2 h)]
      exact hK_rho_sum.sum_le_tsum _ fun _ _ ↦ (Real.exp_pos _).le
    calc ∑ n' ∈ freqShell d j, Real.exp (-(t / 32) * freqPairDist n n' ^ 2)
        ≤ ∑ n' ∈ freqShell d j,
            (Real.exp (-(t / 32) * (freqSq (n - n') : ℝ)) +
              Real.exp (-(t / 32) * (freqSq (n + n') : ℝ))) :=
          Finset.sum_le_sum fun n' _ ↦ hpt_n' n'
      _ = (∑ n' ∈ freqShell d j, Real.exp (-(t / 32) * (freqSq (n - n') : ℝ))) +
            (∑ n' ∈ freqShell d j, Real.exp (-(t / 32) * (freqSq (n + n') : ℝ))) :=
          Finset.sum_add_distrib
      _ ≤ K_rho + K_rho := add_le_add hs1 hs2
      _ = 2 * K_rho := by ring
  have hsum_all := hvar_norm.trans (Finset.sum_le_sum fun p hp ↦
    Finset.sum_le_sum fun q hq ↦ hpair_bd p q hp hq)
  have hfactor :
      ∑ p ∈ idx, ∑ q ∈ idx,
          base * Real.exp (-(t / 32) * freqPairDist p.1 q.1 ^ 2) *
            (term p.1 p.2.1 * term p.1 p.2.2 * term q.1 q.2.1 * term q.1 q.2.2) =
        base * ∑ n ∈ freqShell d j, ∑ n' ∈ freqShell d j,
          Real.exp (-(t / 32) * freqPairDist n n' ^ 2) *
            ((∑ n₁ ∈ symBox n k, term n n₁) * (∑ n₃ ∈ symBox n k, term n n₃) *
              (∑ n₁' ∈ symBox n' k, term n' n₁') * (∑ n₃' ∈ symBox n' k, term n' n₃')) := by
    dsimp only [idx]; rw [Finset.mul_sum, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_product]; dsimp only
    have hq_sum (n₁ n₃ : Fin d → ℤ) :
        ∑ q ∈ (freqShell d j).sigma (fun n' ↦ symBox n' k ×ˢ symBox n' k),
            base * Real.exp (-(t / 32) * freqPairDist n q.1 ^ 2) *
              (term n n₁ * term n n₃ * term q.1 q.2.1 * term q.1 q.2.2) =
          ∑ n' ∈ freqShell d j, ∑ n₁' ∈ symBox n' k, ∑ n₃' ∈ symBox n' k,
            base * Real.exp (-(t / 32) * freqPairDist n n' ^ 2) *
              (term n n₁ * term n n₃ * term n' n₁' * term n' n₃') := by
      rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun n' _ ↦ ?_
      rw [Finset.sum_product]
    rw [Finset.sum_congr rfl fun n₁ _ ↦ Finset.sum_congr rfl fun n₃ _ ↦ hq_sum n₁ n₃]
    have hpair_prod (A B : ℝ) (s : Finset (Fin d → ℤ)) (f g : (Fin d → ℤ) → ℝ) :
        ∑ a ∈ s, ∑ b ∈ s, A * (f a * g b * B) = A * ((∑ a ∈ s, f a) * (∑ b ∈ s, g b) * B) := by
      have hp : (∑ a ∈ s, f a) * (∑ b ∈ s, g b) = ∑ a ∈ s, ∑ b ∈ s, f a * g b := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.mul_sum s g (f a)
      rw [hp, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]
    have hinner (n₁ n₃ : Fin d → ℤ) :
        ∑ n' ∈ freqShell d j, ∑ n₁' ∈ symBox n' k, ∑ n₃' ∈ symBox n' k,
            base * Real.exp (-(t / 32) * freqPairDist n n' ^ 2) *
              (term n n₁ * term n n₃ * term n' n₁' * term n' n₃') =
          ∑ n' ∈ freqShell d j,
            base * Real.exp (-(t / 32) * freqPairDist n n' ^ 2) *
              (term n n₁ * term n n₃ *
                ((∑ n₁' ∈ symBox n' k, term n' n₁') * (∑ n₃' ∈ symBox n' k, term n' n₃'))) := by
      refine Finset.sum_congr rfl fun n' _ ↦ ?_
      refine (Finset.sum_congr rfl fun n₁' _ ↦ Finset.sum_congr rfl fun n₃' _ ↦ ?_).trans
        ((hpair_prod (base * Real.exp (-(t / 32) * freqPairDist n n' ^ 2))
          (term n n₁ * term n n₃) (symBox n' k) (term n') (term n')).trans (by ring))
      ring
    simp_rw [hinner]
    rw [Finset.sum_congr rfl fun n₁ _ ↦ Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n' _ ↦ ?_
    exact (hpair_prod (base * Real.exp (-(t / 32) * freqPairDist n n' ^ 2))
      ((∑ n₁' ∈ symBox n' k, term n' n₁') * (∑ n₃' ∈ symBox n' k, term n' n₃'))
      (symBox n k) (term n) (term n)).trans (by ring)
  refine hsum_all.trans (hfactor ▸ ?_)
  have h_n' (n : Fin d → ℤ) :
      ∑ n' ∈ freqShell d j, Real.exp (-(t / 32) * freqPairDist n n' ^ 2) *
          ((∑ n₁ ∈ symBox n k, term n n₁) * (∑ n₃ ∈ symBox n k, term n n₃) *
            (∑ n₁' ∈ symBox n' k, term n' n₁') * (∑ n₃' ∈ symBox n' k, term n' n₃')) ≤
        (2 * K_rho) * K_hd ^ 4 := by
    have h1 : ∀ n' ∈ freqShell d j,
        Real.exp (-(t / 32) * freqPairDist n n' ^ 2) *
            ((∑ n₁ ∈ symBox n k, term n n₁) * (∑ n₃ ∈ symBox n k, term n n₃) *
              (∑ n₁' ∈ symBox n' k, term n' n₁') * (∑ n₃' ∈ symBox n' k, term n' n₃')) ≤
          Real.exp (-(t / 32) * freqPairDist n n' ^ 2) * K_hd ^ 4 := fun n' _ ↦ by
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have hb1 := hsym_bd n; have hb2 := hsym_bd n'
      have hnn1 : 0 ≤ ∑ a ∈ symBox n k, term n a := Finset.sum_nonneg fun _ _ ↦ hterm_nn ..
      have hnn2 : 0 ≤ ∑ a ∈ symBox n' k, term n' a := Finset.sum_nonneg fun _ _ ↦ hterm_nn ..
      exact (mul_le_mul (mul_le_mul (mul_le_mul hb1 hb1 hnn1 hK_hd_nn) hb2 hnn2
        (mul_nonneg hK_hd_nn hK_hd_nn)) hb2 hnn2 (by positivity)).trans_eq (by ring)
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hrho_bd n) (pow_nonneg hK_hd_nn 4)
  have h_n : ∑ n ∈ freqShell d j, ∑ n' ∈ freqShell d j,
        Real.exp (-(t / 32) * freqPairDist n n' ^ 2) *
          ((∑ n₁ ∈ symBox n k, term n n₁) * (∑ n₃ ∈ symBox n k, term n n₃) *
            (∑ n₁' ∈ symBox n' k, term n' n₁') * (∑ n₃' ∈ symBox n' k, term n' n₃')) ≤
      (freqShell d j).card * ((2 * K_rho) * K_hd ^ 4) :=
    (Finset.sum_le_sum fun n _ ↦ h_n' n).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  exact (mul_le_mul_of_nonneg_left h_n hbase_nn).trans_eq (by dsimp only [base, K_hd, K_rho]; ring)

/-- Lemma 3.2 (`\label{lem:Gaussian expectations}`, `\eqref{eqn:varZj}`):
for $d \ge 2$, $t > 0$, $\lambda \in \mathbb{R}$, and $j \ge 1$,
$\mathrm{Var}_{u \sim \mu_t}(\mathrm{e}^{\lambda t j} \|P_j B(u)\|_{\dot{H}^s}^2) \lesssim
|A_j| \mathrm{e}^{2(\lambda - 1) t j} j^{2s - 4\alpha - 2\beta_d}$. -/
theorem variance_exp_mul_norm_projShell_nseB_sq_le {d : ℕ} (hd : 2 ≤ d) (α : ℝ) {σ s : ℝ}
    (hs : (d : ℝ) / 2 < s) (hsσ : s + 1 ≤ σ) {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ (lam : ℝ) {j : ℕ}, 1 ≤ j →
      ProbabilityTheory.variance (fun u : Hdot d σ ↦ Real.exp (lam * t * (j : ℝ)) *
          ‖projShell j (nseB hs (Hdot.embed (by linarith : s ≤ σ) u) (Hdot.embed hsσ u))‖ ^ 2)
          (heatGaussianMeasureHdot d α σ t ht) ≤
        C * (freqShell d j).card * Real.exp (2 * (lam - 1) * t * (j : ℝ)) *
          (j : ℝ) ^ (2 * s - 4 * α - 2 * (betaDim d : ℝ)) := by
  obtain ⟨C1, hC1, hquad_bd⟩ := heatModeWeight_sq_mul_integral_quadModePair_le hd α ht
  let K_hd : ℝ := ∑' v : Fin d → ℤ,
    (1 + (freqSq v : ℝ) / 4) * Real.exp (-(t / 16) * (freqSq v : ℝ))
  let K_rho : ℝ := ∑' v : Fin d → ℤ, Real.exp (-(t / 32) * (freqSq v : ℝ))
  let C_raw : ℝ := (5 / 16 : ℝ) * C1 ^ 2 * K_hd ^ 4 * (2 * K_rho)
  have hK_hd_nn : 0 ≤ K_hd := tsum_nonneg fun _ ↦ by positivity
  have hK_rho_nn : 0 ≤ K_rho := tsum_nonneg fun _ ↦ (Real.exp_pos _).le
  refine ⟨C_raw + 1, by positivity, fun lam {j} hj ↦ ?_⟩
  have hjpos : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
  let P := vecHermitianGaussianMeasure d
  let G := canonVecGaussianModes d
  let F₀ : Hdot d σ → ℝ := fun u ↦
    ‖projShell j (nseB hs (Hdot.embed (by linarith : s ≤ σ) u) (Hdot.embed hsσ u))‖ ^ 2
  have hF₀_cont : Continuous F₀ :=
    (((projShell j).continuous.comp (continuous_nseB_on_sigma hs hsσ)).norm).pow 2
  have hvar_lam :
      ProbabilityTheory.variance (fun u : Hdot d σ ↦ Real.exp (lam * t * (j : ℝ)) * F₀ u)
          (heatGaussianMeasureHdot d α σ t ht) =
        Real.exp (2 * lam * t * (j : ℝ)) *
          ProbabilityTheory.variance F₀ (heatGaussianMeasureHdot d α σ t ht) := by
    rw [ProbabilityTheory.variance_const_mul, ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  have hvar_map :
      ProbabilityTheory.variance F₀ (heatGaussianMeasureHdot d α σ t ht) =
        ProbabilityTheory.variance (F₀ ∘ heatGaussianSample d α σ t ht) P := by
    rw [heatGaussianMeasureHdot_def]
    exact ProbabilityTheory.variance_map hF₀_cont.aemeasurable
      (measurable_heatGaussianSample d α σ t ht).aemeasurable
  let S (n : Fin d → ℤ) (ω : GaussianModeSpace d) : CVec d := ∑' n₁ : Fin d → ℤ,
    heatModeWeight α t n₁ (n - n₁) • quadModePair G n n₁ (n - n₁) ω
  let W_lim (ω : GaussianModeSpace d) : ℝ := ∑ n ∈ freqShell d j, ‖S n ω‖ ^ 2
  have hae_F₀ : (F₀ ∘ heatGaussianSample d α σ t ht) =ᵐ[P]
      fun ω ↦ ((j : ℝ) ^ s / 4) * W_lim ω := by
    filter_upwards [ae_projShell_nseB_sq_heatGaussianSample α hs hsσ ht 0 hj] with ω hω
    simpa [F₀, W_lim, S, G, zero_mul] using hω
  have hvar_scale :
      ProbabilityTheory.variance (F₀ ∘ heatGaussianSample d α σ t ht) P =
        ((j : ℝ) ^ (2 * s) / 16) * ProbabilityTheory.variance W_lim P := by
    rw [ProbabilityTheory.variance_congr hae_F₀, ProbabilityTheory.variance_const_mul,
      div_pow, ← Real.rpow_natCast ((j : ℝ) ^ s) 2, ← Real.rpow_mul hjpos.le]
    norm_num [mul_comm]
  let Sk (k : ℕ) (n : Fin d → ℤ) (ω : GaussianModeSpace d) : CVec d :=
    ∑ n₁ ∈ symBox n k, heatModeWeight α t n₁ (n - n₁) • quadModePair G n n₁ (n - n₁) ω
  let W (k : ℕ) (ω : GaussianModeSpace d) : ℝ := ∑ n ∈ freqShell d j, ‖Sk k n ω‖ ^ 2
  have hSk_meas (k : ℕ) (n : Fin d → ℤ) : Measurable (Sk k n) :=
    Finset.measurable_sum _ fun n₁ _ ↦
      (measurable_quadModePair n n₁ (n - n₁)).const_smul (heatModeWeight α t n₁ (n - n₁))
  have hW_meas (k : ℕ) : Measurable (W k) :=
    Finset.measurable_sum _ fun n _ ↦ (hSk_meas k n).norm.pow_const 2
  have hdom : ∃ M₂ : GaussianModeSpace d → ℝ, Measurable M₂ ∧ (∀ ω, 0 ≤ M₂ ω) ∧
      Integrable M₂ P ∧ Integrable (fun ω ↦ M₂ ω ^ 2) P ∧
      (∀ᵐ ω ∂P, Filter.Tendsto (fun k ↦ W k ω) Filter.atTop (𝓝 (W_lim ω))) ∧
      (∀ᵐ ω ∂P, ∀ k : ℕ, W k ω ≤ M₂ ω) ∧
      (∀ᵐ ω ∂P, W_lim ω ≤ M₂ ω) := by
    have hbn : ∀ n : Fin d → ℤ, ∃ B : GaussianModeSpace d → ℝ,
        Measurable B ∧ (∀ ω, 0 ≤ B ω) ∧ Integrable (fun ω ↦ B ω ^ 4) P ∧
          Integrable (fun ω ↦ B ω ^ 2) P ∧
          (∀ᵐ ω ∂P, Filter.Tendsto (fun k ↦ Sk k n ω) Filter.atTop (𝓝 (S n ω))) ∧
          (∀ᵐ ω ∂P, ∀ k, ‖Sk k n ω‖ ≤ B ω) ∧ (∀ᵐ ω ∂P, ‖S n ω‖ ≤ B ω) := fun n ↦ by
      by_cases hn : n = 0
      · refine ⟨fun _ ↦ 0, measurable_const, fun _ ↦ le_rfl,
          (integrable_const (0 : ℝ)).congr (Eventually.of_forall fun _ ↦ by simp),
          (integrable_const (0 : ℝ)).congr (Eventually.of_forall fun _ ↦ by simp), ?_,
          Eventually.of_forall fun _ _ ↦ by simp [Sk, hn],
          Eventually.of_forall fun _ ↦ by simp [S, hn]⟩
        exact Eventually.of_forall fun ω ↦ by
          simp only [Sk, S, hn, quadModePair_zero_mode, smul_zero, Finset.sum_const_zero,
            tsum_zero, tendsto_const_nhds]
      · obtain ⟨B, hBm, hBnn, hB4, hB2, hae_sum, hae_Sk, hae_S⟩ := heatModeSum_dom hd α ht hn
        exact ⟨B, hBm, hBnn, hB4, hB2, hae_sum.mono fun ω hω ↦ tendsto_sum_symBox n hω.of_norm,
          hae_Sk, hae_S⟩
    choose B hBm hBnn hB4 hB2 hae_lim hae_Sk hae_S using hbn
    let M₂ (ω : GaussianModeSpace d) : ℝ := ∑ n ∈ freqShell d j, B n ω ^ 2
    have hM₂_meas : Measurable M₂ :=
      Finset.measurable_sum _ fun n _ ↦ (hBm n).pow_const 2
    have hM₂_nn (ω) : 0 ≤ M₂ ω := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hM₂_int : Integrable M₂ P := integrable_finsetSum _ fun n _ ↦ hB2 n
    have hM₂_sq_int : Integrable (fun ω ↦ M₂ ω ^ 2) P := by
      refine ((integrable_finsetSum (freqShell d j) fun n _ ↦ hB4 n).const_mul
        ((freqShell d j).card : ℝ)).mono' ((hM₂_meas.pow_const 2).aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (freqShell d j)
        (fun _ ↦ (1 : ℝ)) (fun n ↦ B n ω ^ 2)
      simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
        show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 from fun _ ↦ by ring] using hcs
    have hball_lim := (ae_ball_iff (freqShell d j).countable_toSet).mpr fun n _ ↦ hae_lim n
    have hball_Sk := (ae_ball_iff (freqShell d j).countable_toSet).mpr fun n _ ↦ hae_Sk n
    have hball_S := (ae_ball_iff (freqShell d j).countable_toSet).mpr fun n _ ↦ hae_S n
    refine ⟨M₂, hM₂_meas, hM₂_nn, hM₂_int, hM₂_sq_int, ?_, ?_, ?_⟩
    · filter_upwards [hball_lim] with ω hω
      suffices ∀ s₀ : Finset (Fin d → ℤ), s₀ ⊆ freqShell d j →
          Filter.Tendsto (fun k ↦ ∑ n ∈ s₀, ‖Sk k n ω‖ ^ 2) Filter.atTop
            (𝓝 (∑ n ∈ s₀, ‖S n ω‖ ^ 2)) from this _ Finset.Subset.rfl
      intro s₀ hs₀; classical
      induction s₀ using Finset.induction_on with
      | empty => simp
      | insert a s₀ ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (((continuous_norm.pow 2).continuousAt.tendsto).comp
          (hω a (hs₀ (Finset.mem_insert_self a s₀)))).add
          (ih fun _ hx ↦ hs₀ (Finset.mem_insert_of_mem hx))
    · filter_upwards [hball_Sk] with ω hω k
      exact Finset.sum_le_sum fun n hn ↦ pow_le_pow_left₀ (norm_nonneg _) (hω n hn k) 2
    · filter_upwards [hball_S] with ω hω
      exact Finset.sum_le_sum fun n hn ↦ pow_le_pow_left₀ (norm_nonneg _) (hω n hn) 2
  obtain ⟨M₂, hM₂_meas, hM₂_nn, hM₂_int, hM₂_sq_int, hae_W_lim, hae_Wk_le, hae_Wlim_le⟩ := hdom
  have hWlim_meas : AEStronglyMeasurable W_lim P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hW_meas k).aestronglyMeasurable) hae_W_lim
  have hWlim_mem : MemLp W_lim 2 P :=
    (memLp_two_iff_integrable_sq hWlim_meas).mpr
      (hM₂_sq_int.mono' (hWlim_meas.pow 2) (hae_Wlim_le.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hω 2))
  have hWk_mem (k : ℕ) : MemLp (W k) 2 P :=
    (memLp_two_iff_integrable_sq (hW_meas k).aestronglyMeasurable).mpr
      (hM₂_sq_int.mono' ((hW_meas k).pow_const 2).aestronglyMeasurable
        (hae_Wk_le.mono fun ω hω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hω k) 2))
  have htend_1 : Filter.Tendsto (fun k ↦ ∫ ω, W k ω ∂P) Filter.atTop (𝓝 (∫ ω, W_lim ω ∂P)) :=
    tendsto_integral_of_dominated_convergence M₂ (fun k ↦ (hW_meas k).aestronglyMeasurable)
      hM₂_int (fun k ↦ hae_Wk_le.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]; exact hω k)
      hae_W_lim
  have htend_2 :
      Filter.Tendsto (fun k ↦ ∫ ω, W k ω ^ 2 ∂P) Filter.atTop (𝓝 (∫ ω, W_lim ω ^ 2 ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun ω ↦ M₂ ω ^ 2)
      (fun k ↦ ((hW_meas k).pow_const 2).aestronglyMeasurable) hM₂_sq_int
      (fun k ↦ hae_Wk_le.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hω k) 2)
      (hae_W_lim.mono fun ω hω ↦ (continuous_pow 2).continuousAt.tendsto.comp hω)
  have htend_var : Filter.Tendsto (fun k ↦ ProbabilityTheory.variance (W k) P)
      Filter.atTop (𝓝 (ProbabilityTheory.variance W_lim P)) := by
    simp_rw [fun k ↦ show ProbabilityTheory.variance (W k) P =
        (∫ ω, W k ω ^ 2 ∂P) - (∫ ω, W k ω ∂P) ^ 2 by
      simpa [Pi.pow_apply] using ProbabilityTheory.variance_eq_sub (hWk_mem k),
      show ProbabilityTheory.variance W_lim P =
        (∫ ω, W_lim ω ^ 2 ∂P) - (∫ ω, W_lim ω ∂P) ^ 2 by
      simpa [Pi.pow_apply] using ProbabilityTheory.variance_eq_sub hWlim_mem]
    exact htend_2.sub (htend_1.pow 2)
  have hvar_Wlim : ProbabilityTheory.variance W_lim P ≤
      (5 * C1 ^ 2 * K_hd ^ 4 * (2 * K_rho)) *
        (freqShell d j).card * Real.exp (-2 * t * (j : ℝ)) *
        (j : ℝ) ^ (-4 * α - 2 * (betaDim d : ℝ)) :=
    le_of_tendsto htend_var (Eventually.of_forall fun k ↦
      variance_shell_sum_symBox_le hd α ht hj k C1 hC1 fun n hn n₁ ↦ hquad_bd hj n hn n₁)
  rw [hvar_lam, hvar_map, hvar_scale]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvar_Wlim (by positivity))
    (Real.exp_pos _).le).trans ?_
  rw [show Real.exp (2 * lam * t * (j : ℝ)) * (((j : ℝ) ^ (2 * s) / 16) *
      (5 * C1 ^ 2 * K_hd ^ 4 * (2 * K_rho) * (freqShell d j).card *
        Real.exp (-2 * t * (j : ℝ)) * (j : ℝ) ^ (-4 * α - 2 * (betaDim d : ℝ)))) =
      C_raw * (freqShell d j).card *
        (Real.exp (2 * lam * t * (j : ℝ)) * Real.exp (-2 * t * (j : ℝ))) *
        ((j : ℝ) ^ (2 * s) * (j : ℝ) ^ (-4 * α - 2 * (betaDim d : ℝ))) by
      dsimp only [C_raw]; ring, ← Real.exp_add, ← Real.rpow_add hjpos,
    show 2 * lam * t * (j : ℝ) + -2 * t * (j : ℝ) = 2 * (lam - 1) * t * (j : ℝ) by ring,
    show 2 * s + (-4 * α - 2 * (betaDim d : ℝ)) = 2 * s - 4 * α - 2 * (betaDim d : ℝ) by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith) (Nat.cast_nonneg _)) (Real.exp_pos _).le) (by positivity)

end Papers.arxiv_2610_23591
