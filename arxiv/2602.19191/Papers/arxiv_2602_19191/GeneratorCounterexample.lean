module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaorong Zou, "An attractive analytic
   solution of the Maxwell's equation", arXiv:2602.19191, https://arxiv.org/abs/2602.19191.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2602_19191.GeneratorCurrent
public import «Papers».arxiv_2602_19191.GeneratorCounterexampleSetup

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Counterexample to Literal Theorem `\ref{theorem-main-3}` Under $C^1$ and $\ell^1$ Assumptions

Formalizes a counterexample refuting the literal statement of Theorem `\ref{theorem-main-3}`
(`MAXWELL_CloseFormSolution_vacuum.tex:568--587`, `arXiv:2602.19191v2`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), demonstrating why the Case-1 weighted-$\ell^1$
hypothesis in `GeneratorCurrent.lean` is essential: even when `Jg` is periodic, `ContDiff ℝ 1 Jg`,
and its Fourier coefficients satisfy `Summable fun m ↦ ‖a m‖`, `currentPhiR b a` need not be
differentiable at `0`.

## Main declarations

* `Papers.«arxiv-2602.19191».currentPhiR_not_differentiableAt_of_contDiff_one`: existence of
  positive periods `b`, absolutely summable Fourier coefficients `a`, and a `2π`-periodic $C^1$
  current `Jg` represented by `a` such that `¬ DifferentiableAt ℝ (currentPhiR b a) 0`.
* `Papers.«arxiv-2602.19191».theorem_main_3_counterexample`: refutation of the literal conclusion
  `IsRealMaxwellSolutionWithCurrent 1 1 (fun _ ↦ Jg) ...` of Theorem `\ref{theorem-main-3}`.
-/

public section

namespace Papers.arxiv_2602_19191

open Electromagnetism MeasureTheory
open scoped ContDiff Topology


private lemma neg_pi_lt_pi : -Real.pi < Real.pi := neg_lt_self Real.pi_pos
private lemma norm_exp_I_mul_real (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]; simp
private lemma tsum_fin3_z0 {E : Type*} [NormedAddCommGroup E]
    {f : (Fin 3 → ℤ) → E} (hf : ∀ m : Fin 3 → ℤ, m 2 ≠ 0 → f m = 0) :
    (∑' m : Fin 3 → ℤ, f m) = ∑' p : ℤ × ℤ, f ![p.1, p.2, 0] := by
  let S : Set (Fin 3 → ℤ) := {m : Fin 3 → ℤ | m 2 = 0}
  have hsupp : Function.support f ⊆ S := fun m hm ↦ by by_contra hm2; exact hm (hf m hm2)
  let e : ℤ × ℤ ≃ S :=
    { toFun := fun p ↦ ⟨![p.1, p.2, 0], rfl⟩
      invFun := fun m ↦ (m.1 0, m.1 1)
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨m, hm⟩ ↦ Subtype.ext <| by
        have hm2 : m 2 = 0 := hm; ext j; fin_cases j <;> simp [hm2] }
  rw [← tsum_subtype_eq_of_support_subset hsupp, ← e.tsum_eq]; rfl

/-! ### Section 3: Zero-Log Harmonic Kernel and 2D Fourier Integration by Parts -/

private noncomputable def cutoffChi : ContDiffBump (0 : ℝ) := ⟨1, 4, by norm_num, by norm_num⟩
private lemma cutoffChi_contDiff : ContDiff ℝ ∞ (cutoffChi : ℝ → ℝ) := cutoffChi.contDiff (n := ⊤)
private lemma cutoffChi_one_of_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : cutoffChi t = 1 :=
  cutoffChi.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; dsimp [cutoffChi]
    exact ⟨by linarith, by linarith⟩)
private lemma cutoffChi_zero_of_le {t : ℝ} (ht : 4 ≤ t) : cutoffChi t = 0 := by
  by_contra hne
  have hm := cutoffChi.support_eq ▸ Function.mem_support.mpr hne
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hm; dsimp [cutoffChi] at hm; linarith

private noncomputable def kernelV (p : ℝ × ℝ) : ℝ :=
  if p = 0 then 0 else p.1 / (p.1 ^ 2 + p.2 ^ 2)

private lemma sq_add_sq_pos_of_ne_zero {p : ℝ × ℝ} (hp : p ≠ 0) : 0 < p.1 ^ 2 + p.2 ^ 2 := by
  by_contra hle; rw [not_lt] at hle
  exact hp (Prod.ext (sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg p.2]) (sq_nonneg _)))
    (sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg p.1]) (sq_nonneg _))))

private lemma contDiffAt_kernelV {p : ℝ × ℝ} (hp : p ≠ 0) : ContDiffAt ℝ ∞ kernelV p := by
  have hg : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ q.1 / (q.1 ^ 2 + q.2 ^ 2)) p :=
    contDiffAt_fst.div ((contDiffAt_fst.pow 2).add (contDiffAt_snd.pow 2))
      (sq_add_sq_pos_of_ne_zero hp).ne'
  exact hg.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ne.mem_nhds hp)
    fun q hq ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hq)

private noncomputable def testU (δ h : ℝ) (p : ℝ × ℝ) : ℝ :=
  (cutoffChi ((p.1 ^ 2 + p.2 ^ 2) / δ ^ 2) - cutoffChi ((p.1 ^ 2 + p.2 ^ 2) / h ^ 2)) *
    kernelV p

private lemma testU_eq_zero_of_le {δ h : ℝ} (hh : 0 < h) (hδ : h ≤ δ) {p : ℝ × ℝ}
    (hp : p.1 ^ 2 + p.2 ^ 2 ≤ h ^ 2) : testU δ h p = 0 := by
  have hδ0 := hh.trans_le hδ; have hnn : 0 ≤ p.1 ^ 2 + p.2 ^ 2 := by positivity
  have hhδ : h ^ 2 ≤ δ ^ 2 := sq_le_sq' (by linarith) hδ
  have hc1 := cutoffChi_one_of_le (div_nonneg hnn (sq_nonneg δ))
    ((div_le_one (sq_pos_of_pos hδ0)).mpr (hp.trans hhδ))
  have hc2 := cutoffChi_one_of_le (div_nonneg hnn (sq_nonneg h))
    ((div_le_one (sq_pos_of_pos hh)).mpr hp)
  simp [testU, hc1, hc2]

private lemma testU_eq_zero_of_ge {δ h : ℝ} (hh : 0 < h) (hδ : h ≤ δ) {p : ℝ × ℝ}
    (hp : 4 * δ ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2) : testU δ h p = 0 := by
  have hδ0 := hh.trans_le hδ
  have hhδ : h ^ 2 ≤ δ ^ 2 := sq_le_sq' (by linarith) hδ
  have h4h : 4 * h ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := by linarith
  have hc1 := cutoffChi_zero_of_le ((le_div_iff₀ (sq_pos_of_pos hδ0)).mpr hp)
  have hc2 := cutoffChi_zero_of_le ((le_div_iff₀ (sq_pos_of_pos hh)).mpr h4h)
  simp [testU, hc1, hc2]

private lemma contDiff_testU {δ h : ℝ} (hh : 0 < h) (hδ : h ≤ δ) : ContDiff ℝ ∞ (testU δ h) := by
  have hcut : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦
      cutoffChi ((q.1 ^ 2 + q.2 ^ 2) / δ ^ 2) - cutoffChi ((q.1 ^ 2 + q.2 ^ 2) / h ^ 2)) :=
    (cutoffChi_contDiff.comp (((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).div_const _)).sub
      (cutoffChi_contDiff.comp (((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).div_const _))
  rw [contDiff_iff_contDiffAt]; intro p
  by_cases hp : p = 0
  · subst hp
    exact contDiffAt_const.congr_of_eventuallyEq (Filter.eventually_of_mem
      ((isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).mem_nhds
        (by simpa using sq_pos_of_pos hh))
      fun q hq ↦ testU_eq_zero_of_le hh hδ (le_of_lt hq))
  · exact hcut.contDiffAt.mul (contDiffAt_kernelV hp)

private noncomputable def dX (F : (ℝ × ℝ) → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ F p (1, 0)
private noncomputable def dY (F : (ℝ × ℝ) → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ F p (0, 1)
private noncomputable def lap2D (F : (ℝ × ℝ) → ℝ) (p : ℝ × ℝ) : ℝ := dX (dX F) p + dY (dY F) p
private noncomputable def mix2D (F : (ℝ × ℝ) → ℝ) (p : ℝ × ℝ) : ℝ := dY (dX F) p

private lemma contDiff_dX {F : (ℝ × ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (dX F) :=
  (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).contDiff.comp (hF.fderiv_right (by simp))
private lemma contDiff_dY {F : (ℝ × ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (dY F) :=
  (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).contDiff.comp (hF.fderiv_right (by simp))
private lemma hasDerivAt_dX {F : (ℝ × ℝ) → ℝ} (hF : Differentiable ℝ F) (x y : ℝ) :
    HasDerivAt (fun s : ℝ ↦ F (s, y)) (dX F (x, y)) x :=
  (hF (x, y)).hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
private lemma hasDerivAt_dY {F : (ℝ × ℝ) → ℝ} (hF : Differentiable ℝ F) (x y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ F (x, t)) (dY F (x, y)) y :=
  (hF (x, y)).hasFDerivAt.comp_hasDerivAt y ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
private lemma dX_eq_zero_on {F : (ℝ × ℝ) → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hF : ∀ q ∈ U, F q = 0) {p : ℝ × ℝ} (hp : p ∈ U) : dX F p = 0 := by
  have hev : F =ᶠ[𝓝 p] 0 := Filter.eventually_of_mem (hU.mem_nhds hp) hF; simp [dX, hev.fderiv_eq]
private lemma dY_eq_zero_on {F : (ℝ × ℝ) → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hF : ∀ q ∈ U, F q = 0) {p : ℝ × ℝ} (hp : p ∈ U) : dY F p = 0 := by
  have hev : F =ᶠ[𝓝 p] 0 := Filter.eventually_of_mem (hU.mem_nhds hp) hF; simp [dY, hev.fderiv_eq]

private lemma testU_boundary_zero {δ h : ℝ} (hh : 0 < h) (hδ : h ≤ δ) (hδ1 : δ ≤ 1) :
    (∀ y : ℝ, testU δ h (-Real.pi, y) = 0 ∧ testU δ h (Real.pi, y) = 0 ∧
      dX (testU δ h) (-Real.pi, y) = 0 ∧ dX (testU δ h) (Real.pi, y) = 0) ∧
    (∀ x : ℝ, testU δ h (x, -Real.pi) = 0 ∧ testU δ h (x, Real.pi) = 0 ∧
      dY (testU δ h) (x, -Real.pi) = 0 ∧ dY (testU δ h) (x, Real.pi) = 0 ∧
      dX (testU δ h) (x, -Real.pi) = 0 ∧ dX (testU δ h) (x, Real.pi) = 0) := by
  have hpi3 := Real.pi_gt_three
  let U : Set (ℝ × ℝ) := {q : ℝ × ℝ | 4 < q.1 ^ 2 + q.2 ^ 2}
  have hU : IsOpen U :=
    isOpen_lt continuous_const ((continuous_fst.pow 2).add (continuous_snd.pow 2))
  have hU0 : ∀ q ∈ U, testU δ h q = 0 := fun q hq ↦
    testU_eq_zero_of_ge hh hδ (by nlinarith [show 4 < q.1 ^ 2 + q.2 ^ 2 from hq])
  have hpiU1 : ∀ y : ℝ, (-Real.pi, y) ∈ U ∧ (Real.pi, y) ∈ U := fun y ↦
    ⟨by change 4 < (-Real.pi) ^ 2 + y ^ 2; nlinarith [sq_nonneg y],
     by change 4 < Real.pi ^ 2 + y ^ 2; nlinarith [sq_nonneg y]⟩
  have hpiU2 : ∀ x : ℝ, (x, -Real.pi) ∈ U ∧ (x, Real.pi) ∈ U := fun x ↦
    ⟨by change 4 < x ^ 2 + (-Real.pi) ^ 2; nlinarith [sq_nonneg x],
     by change 4 < x ^ 2 + Real.pi ^ 2; nlinarith [sq_nonneg x]⟩
  exact ⟨fun y ↦ ⟨hU0 _ (hpiU1 y).1, hU0 _ (hpiU1 y).2, dX_eq_zero_on hU hU0 (hpiU1 y).1,
      dX_eq_zero_on hU hU0 (hpiU1 y).2⟩,
    fun x ↦ ⟨hU0 _ (hpiU2 x).1, hU0 _ (hpiU2 x).2, dY_eq_zero_on hU hU0 (hpiU2 x).1,
      dY_eq_zero_on hU hU0 (hpiU2 x).2, dX_eq_zero_on hU hU0 (hpiU2 x).1,
      dX_eq_zero_on hU hU0 (hpiU2 x).2⟩⟩

private lemma ibp_1d_zero_bd {g g' : ℝ → ℝ} (hg'_cont : Continuous g')
    (hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t) (hg_bd : g (-Real.pi) = 0 ∧ g Real.pi = 0)
    (k : ℤ) :
    (∫ t in (-Real.pi)..Real.pi, Complex.exp (Complex.I * ((k : ℂ) * (t : ℂ))) * (g' t : ℂ)) =
      -(Complex.I * (k : ℂ)) *
        ∫ t in (-Real.pi)..Real.pi, Complex.exp (Complex.I * ((k : ℂ) * (t : ℂ))) * (g t : ℂ) := by
  let u : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * ((k : ℂ) * (t : ℂ)))
  let u' : ℝ → ℂ := fun t ↦ (Complex.I * (k : ℂ)) * u t
  have hu_deriv : ∀ t : ℝ, HasDerivAt u (u' t) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * ((k : ℂ) * (s : ℂ)))
      (Complex.I * (k : ℂ)) t := by
      simpa using ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := t)).const_mul (k : ℂ)).const_mul
        Complex.I
    simpa [u, u', mul_comm] using hlin.cexp
  have hv_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (g s : ℂ)) (g' t : ℂ) t := fun t ↦ by
    have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hg_deriv t); exact h
  have hu'_cont : Continuous u' := continuous_const.mul (Complex.continuous_exp.comp
    (continuous_const.mul (continuous_const.mul Complex.continuous_ofReal)))
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t _ ↦ hu_deriv t) (fun t _ ↦ hv_deriv t)
    (hu'_cont.intervalIntegrable (-Real.pi) Real.pi)
    ((Complex.continuous_ofReal.comp hg'_cont).intervalIntegrable (-Real.pi) Real.pi)
  rw [hg_bd.1, hg_bd.2, Complex.ofReal_zero, mul_zero, mul_zero, sub_self, zero_sub] at hibp
  rw [hibp, show (∫ t in (-Real.pi)..Real.pi, u' t * (g t : ℂ)) =
      ∫ t in (-Real.pi)..Real.pi, (Complex.I * (k : ℂ)) * (u t * (g t : ℂ)) from
      intervalIntegral.integral_congr fun t _ ↦ by dsimp [u']; ring,
    intervalIntegral.integral_const_mul, neg_mul]

private noncomputable def eMode (n l : ℤ) (p : ℝ × ℝ) : ℂ :=
  Complex.exp (Complex.I * ((n : ℂ) * (p.1 : ℂ) + (l : ℂ) * (p.2 : ℂ)))
private lemma norm_eMode (n l : ℤ) (p : ℝ × ℝ) : ‖eMode n l p‖ = 1 := by
  have heq : Complex.I * ((n : ℂ) * (p.1 : ℂ) + (l : ℂ) * (p.2 : ℂ)) =
      Complex.I * (((n : ℝ) * p.1 + (l : ℝ) * p.2 : ℝ) : ℂ) := by push_cast; ring
  dsimp [eMode]; rw [heq, norm_exp_I_mul_real]
private lemma continuous_eMode (n l : ℤ) : Continuous (eMode n l) :=
  Complex.continuous_exp.comp (continuous_const.mul
    ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).add
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))))

private noncomputable def boxMeas : Measure (ℝ × ℝ) :=
  (volume.restrict (Set.Ioc (-Real.pi) Real.pi)).prod
    (volume.restrict (Set.Ioc (-Real.pi) Real.pi))

private lemma integrable_boxMeas_of_continuous {E : Type*} [NormedAddCommGroup E]
    {f : ℝ × ℝ → E} (hf : Continuous f) : Integrable f boxMeas := by
  have h : IntegrableOn f (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    ContinuousOn.integrableOn_compact
      ((isCompact_Icc : IsCompact (Set.Icc (-Real.pi) Real.pi)).prod isCompact_Icc)
      hf.continuousOn
  have hm := h.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  rwa [IntegrableOn, ← Measure.prod_restrict] at hm

private lemma integral_boxMeas_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ × ℝ →
    E} (hf : Continuous f) :
    ∫ p : ℝ × ℝ, f p ∂boxMeas =
      ∫ x in (-Real.pi)..Real.pi, ∫ y in (-Real.pi)..Real.pi, f (x, y) := by
  rw [boxMeas, integral_prod _ (integrable_boxMeas_of_continuous hf)]
  simp only [intervalIntegral.integral_of_le neg_pi_lt_pi.le]

private lemma integral_boxMeas_swap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} (hf : Continuous f) :
    (∫ x in (-Real.pi)..Real.pi, ∫ y in (-Real.pi)..Real.pi, f (x, y)) =
      ∫ y in (-Real.pi)..Real.pi, ∫ x in (-Real.pi)..Real.pi, f (x, y) := by
  rw [← integral_boxMeas_eq hf, boxMeas, integral_prod_symm _ (integrable_boxMeas_of_continuous hf)]
  simp only [intervalIntegral.integral_of_le neg_pi_lt_pi.le]

private lemma ibp_fourier_lap2D_eq_mix2D {δ h : ℝ} (hh : 0 < h) (hδ : h ≤ δ) (hδ1 : δ ≤ 1)
    (n l : ℤ) :
    (if (n, l) = (0, 0) then 0 else
      ((n : ℂ) * (l : ℂ) / ((n : ℂ) ^ 2 + (l : ℂ) ^ 2)) *
        ∫ p : ℝ × ℝ, eMode n l p * (lap2D (testU δ h) p : ℂ) ∂boxMeas) =
      ∫ p : ℝ × ℝ, eMode n l p * (mix2D (testU δ h) p : ℂ) ∂boxMeas := by
  have hu := contDiff_testU hh hδ
  have hux := contDiff_dX hu; have huy := contDiff_dY hu
  have huxx := contDiff_dX hux; have huyy := contDiff_dY huy; have huxy := contDiff_dY hux
  have hbd := testU_boundary_zero hh hδ hδ1
  have he_fac : ∀ x y : ℝ, eMode n l (x, y) =
      Complex.exp (Complex.I * ((n : ℂ) * (x : ℂ))) *
        Complex.exp (Complex.I * ((l : ℂ) * (y : ℂ))) := fun x y ↦ by
    dsimp [eMode]; rw [mul_add, Complex.exp_add]
  have hstepX : ∀ {g : (ℝ × ℝ) → ℝ} (hg : ContDiff ℝ ∞ g)
      (hg_bd : ∀ y : ℝ, g (-Real.pi, y) = 0 ∧ g (Real.pi, y) = 0) (y : ℝ),
      (∫ x in (-Real.pi)..Real.pi, eMode n l (x, y) * (dX g (x, y) : ℂ)) =
        -(Complex.I * (n : ℂ)) *
          ∫ x in (-Real.pi)..Real.pi, eMode n l (x, y) * (g (x, y) : ℂ) := fun {g} hg hg_bd y ↦ by
    have hgx : Continuous fun x : ℝ ↦ dX g (x, y) :=
      (contDiff_dX hg).continuous.comp (continuous_id.prodMk continuous_const)
    have h1 := ibp_1d_zero_bd hgx (fun x ↦ hasDerivAt_dX (hg.differentiable (by simp)) x y)
      (hg_bd y) n
    have hmul : ∀ (φ : ℝ × ℝ → ℝ),
        (∫ x in (-Real.pi)..Real.pi, eMode n l (x, y) * (φ (x, y) : ℂ)) =
          Complex.exp (Complex.I * ((l : ℂ) * (y : ℂ))) *
            ∫ x in (-Real.pi)..Real.pi,
              Complex.exp (Complex.I * ((n : ℂ) * (x : ℂ))) * (φ (x, y) : ℂ) := fun φ ↦ by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ ↦ by rw [he_fac]; ring
    rw [hmul (dX g), h1, hmul g]; ring
  have hstepY : ∀ {g : (ℝ × ℝ) → ℝ} (hg : ContDiff ℝ ∞ g)
      (hg_bd : ∀ x : ℝ, g (x, -Real.pi) = 0 ∧ g (x, Real.pi) = 0) (x : ℝ),
      (∫ y in (-Real.pi)..Real.pi, eMode n l (x, y) * (dY g (x, y) : ℂ)) =
        -(Complex.I * (l : ℂ)) *
          ∫ y in (-Real.pi)..Real.pi, eMode n l (x, y) * (g (x, y) : ℂ) := fun {g} hg hg_bd x ↦ by
    have hgy : Continuous fun y : ℝ ↦ dY g (x, y) :=
      (contDiff_dY hg).continuous.comp (continuous_const.prodMk continuous_id)
    have h1 := ibp_1d_zero_bd hgy (fun y ↦ hasDerivAt_dY (hg.differentiable (by simp)) x y)
      (hg_bd x) l
    have hmul : ∀ (φ : ℝ × ℝ → ℝ),
        (∫ y in (-Real.pi)..Real.pi, eMode n l (x, y) * (φ (x, y) : ℂ)) =
          Complex.exp (Complex.I * ((n : ℂ) * (x : ℂ))) *
            ∫ y in (-Real.pi)..Real.pi,
              Complex.exp (Complex.I * ((l : ℂ) * (y : ℂ))) * (φ (x, y) : ℂ) := fun φ ↦ by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun y _ ↦ by rw [he_fac]; ring
    rw [hmul (dY g), h1, hmul g]; ring
  let I0 : ℂ := ∫ p : ℝ × ℝ, eMode n l p * (testU δ h p : ℂ) ∂boxMeas
  have hmc : ∀ {φ : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ φ →
      Continuous fun p : ℝ × ℝ ↦ eMode n l p * (φ p : ℂ) := fun hφ ↦
    (continuous_eMode n l).mul (Complex.continuous_ofReal.comp hφ.continuous)
  have hIxx : (∫ p : ℝ × ℝ, eMode n l p * (dX (dX (testU δ h)) p : ℂ) ∂boxMeas) =
      -((n : ℂ) ^ 2) * I0 := by
    rw [integral_boxMeas_eq (hmc huxx), integral_boxMeas_swap (hmc huxx)]
    rw [intervalIntegral.integral_congr fun y _ ↦
        hstepX hux (fun y' ↦ ⟨(hbd.1 y').2.2.1, (hbd.1 y').2.2.2⟩) y,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_congr fun y _ ↦
        hstepX hu (fun y' ↦ ⟨(hbd.1 y').1, (hbd.1 y').2.1⟩) y,
      intervalIntegral.integral_const_mul, ← integral_boxMeas_swap (hmc hu),
      ← integral_boxMeas_eq (hmc hu)]
    calc -(Complex.I * (n : ℂ)) * (-(Complex.I * (n : ℂ)) * I0)
        = (Complex.I ^ 2 * (n : ℂ) ^ 2) * I0 := by ring
      _ = -((n : ℂ) ^ 2) * I0 := by rw [Complex.I_sq]; ring
  have hIyy : (∫ p : ℝ × ℝ, eMode n l p * (dY (dY (testU δ h)) p : ℂ) ∂boxMeas) =
      -((l : ℂ) ^ 2) * I0 := by
    rw [integral_boxMeas_eq (hmc huyy)]
    rw [intervalIntegral.integral_congr fun x _ ↦
        hstepY huy (fun x' ↦ ⟨(hbd.2 x').2.2.1, (hbd.2 x').2.2.2.1⟩) x,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_congr fun x _ ↦
        hstepY hu (fun x' ↦ ⟨(hbd.2 x').1, (hbd.2 x').2.1⟩) x,
      intervalIntegral.integral_const_mul, ← integral_boxMeas_eq (hmc hu)]
    calc -(Complex.I * (l : ℂ)) * (-(Complex.I * (l : ℂ)) * I0)
        = (Complex.I ^ 2 * (l : ℂ) ^ 2) * I0 := by ring
      _ = -((l : ℂ) ^ 2) * I0 := by rw [Complex.I_sq]; ring
  have hIxy : (∫ p : ℝ × ℝ, eMode n l p * (mix2D (testU δ h) p : ℂ) ∂boxMeas) =
      -((n : ℂ) * (l : ℂ)) * I0 := by
    dsimp only [mix2D]; rw [integral_boxMeas_eq (hmc huxy)]
    rw [intervalIntegral.integral_congr fun x _ ↦
        hstepY hux (fun x' ↦ ⟨(hbd.2 x').2.2.2.2.1, (hbd.2 x').2.2.2.2.2⟩) x,
      intervalIntegral.integral_const_mul, integral_boxMeas_swap (hmc hux)]
    rw [intervalIntegral.integral_congr fun y _ ↦
        hstepX hu (fun y' ↦ ⟨(hbd.1 y').1, (hbd.1 y').2.1⟩) y,
      intervalIntegral.integral_const_mul, ← integral_boxMeas_swap (hmc hu),
      ← integral_boxMeas_eq (hmc hu)]
    calc -(Complex.I * (l : ℂ)) * (-(Complex.I * (n : ℂ)) * I0)
        = (Complex.I ^ 2 * ((n : ℂ) * (l : ℂ))) * I0 := by ring
      _ = -((n : ℂ) * (l : ℂ)) * I0 := by rw [Complex.I_sq]; ring
  have hIlap : (∫ p : ℝ × ℝ, eMode n l p * (lap2D (testU δ h) p : ℂ) ∂boxMeas) =
      -(((n : ℂ) ^ 2 + (l : ℂ) ^ 2)) * I0 := by
    have hsplit : (fun p : ℝ × ℝ ↦ eMode n l p * (lap2D (testU δ h) p : ℂ)) =
        fun p ↦ eMode n l p * (dX (dX (testU δ h)) p : ℂ) +
          eMode n l p * (dY (dY (testU δ h)) p : ℂ) := by
      ext p; dsimp [lap2D]; push_cast; ring
    rw [hsplit, integral_add (integrable_boxMeas_of_continuous (hmc huxx))
      (integrable_boxMeas_of_continuous (hmc huyy)), hIxx, hIyy]; ring
  rw [hIlap, hIxy]; split_ifs with h0
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0; simp
  · have hden : (n : ℂ) ^ 2 + (l : ℂ) ^ 2 ≠ 0 := by
      have hne : (n : ℝ) ≠ 0 ∨ (l : ℝ) ≠ 0 := by
        by_contra hb; push Not at hb
        exact h0 (Prod.ext (Int.cast_eq_zero.mp hb.1) (Int.cast_eq_zero.mp hb.2))
      have hpos : (0 : ℝ) < (n : ℝ) ^ 2 + (l : ℝ) ^ 2 := by
        rcases hne with hn | hl
        · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hn) (sq_nonneg _)
        · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hl)
      have hC : (((n : ℝ) ^ 2 + (l : ℝ) ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      push_cast at hC; exact hC
    field_simp [hden]

private noncomputable def phiCoeff (p : ℤ × ℤ) : ℂ :=
  if p = (0, 0) then 0 else ((p.1 : ℂ) * (p.2 : ℂ) / ((p.1 : ℂ) ^ 2 +
    (p.2 : ℂ) ^ 2)) * cCoeff p.1 p.2

private lemma norm_phiCoeff_le (p : ℤ × ℤ) : ‖phiCoeff p‖ ≤ ‖cCoeff p.1 p.2‖ := by
  dsimp [phiCoeff]; split_ifs with h0
  · simp
  · rw [norm_mul]
    have hle : ‖(p.1 : ℂ) * (p.2 : ℂ) / ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)‖ ≤ 1 := by
      have hden : (0 : ℝ) < (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
        have hne : (p.1 : ℝ) ≠ 0 ∨ (p.2 : ℝ) ≠ 0 := by
          by_contra hb; push Not at hb
          exact h0 (Prod.ext (Int.cast_eq_zero.mp hb.1) (Int.cast_eq_zero.mp hb.2))
        rcases hne with h1 | h2
        · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h1) (sq_nonneg _)
        · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h2)
      have hcast : ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) = (((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 : ℝ) : ℂ) := by
        push_cast; rfl
      rw [norm_div, norm_mul, Complex.norm_intCast, Complex.norm_intCast, hcast, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hden, div_le_one hden]
      nlinarith [sq_nonneg (|(p.1 : ℝ)| - |(p.2 : ℝ)|), sq_abs (p.1 : ℝ), sq_abs (p.2 : ℝ)]
    exact (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans (one_mul _).le

private lemma summable_norm_phiCoeff : Summable fun p : ℤ × ℤ ↦ ‖phiCoeff p‖ :=
  summable_norm_cCoeff.of_nonneg_of_le (fun _ ↦ norm_nonneg _) norm_phiCoeff_le

private noncomputable def phiModeTerm (m : Fin 3 → ℤ) : Vec3C :=
  if m = 0 then 0 else
    modeCoeff (latticeWaveVec bPer m) (counterA m) 0 • curlEigVec (latticeWaveVec bPer m) 0

private lemma currentPhiC_one_eq_tsum (x y : ℝ) :
    currentPhiC bPer counterA ![x, y, 0] 1 =
      ∑' p : ℤ × ℤ, phiCoeff p * eMode p.1 p.2 (x, y) := by
  have hsum_phi : Summable fun m : Fin 3 → ℤ ↦
      modePlaneWave (latticeWaveVec bPer m) ![x, y, 0] • phiModeTerm m := by
    refine .of_norm_bounded (summable_norm_counterA.mul_left 3) fun m ↦ ?_
    rw [norm_smul, norm_modePlaneWave, one_mul]
    by_cases hm : m = 0; · simp [phiModeTerm, hm]
    · simp only [phiModeTerm, hm, ↓reduceIte]; exact norm_modeCoeff_smul_curlEigVec_le _ _ 0
  have hphi_eq : currentPhiC bPer counterA ![x, y, 0] =
      counterA 0 + ∑' m : Fin 3 → ℤ,
        modePlaneWave (latticeWaveVec bPer m) ![x, y, 0] • phiModeTerm m := by
    rw [currentPhiC_def]; congr 1; refine tsum_congr fun m ↦ ?_
    by_cases hm : m = 0; · simp [phiModeTerm, hm]
    · simp only [phiModeTerm, hm, ↓reduceIte]; rw [smul_comm (modeCoeff _ _ 0)]
  rw [hphi_eq, Pi.add_apply, show counterA 0 1 = 0 by simp [counterA], zero_add]
  let PiProj : Vec3C →L[ℝ] ℂ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) 1
  have hproj := PiProj.map_tsum hsum_phi; dsimp [PiProj] at hproj; rw [hproj]
  change (∑' m : Fin 3 →
    ℤ, (modePlaneWave (latticeWaveVec bPer m) ![x, y, 0] • phiModeTerm m) 1) = _
  rw [tsum_fin3_z0 fun m hm2 ↦ by
    by_cases hz : m = 0 <;> simp [phiModeTerm, hz, counterA, hm2]]
  refine tsum_congr fun p ↦ ?_
  have hdot : latticeWaveVec bPer ![p.1, p.2, 0] ⬝ᵥ ![x, y, 0] = (p.1 : ℝ) * x + (p.2 : ℝ) * y := by
    simp only [dotProduct, Fin.sum_univ_three, latticeWaveVec_bPer]; simp
  have hewave : modePlaneWave (latticeWaveVec bPer ![p.1, p.2, 0]) ![x, y, 0] =
      eMode p.1 p.2 (x, y) := by
    simp only [modePlaneWave_apply, hdot, eMode]; push_cast; rfl
  simp only [Pi.smul_apply, smul_eq_mul, hewave]; rw [mul_comm]; congr 1
  by_cases hp0 : p = (0, 0)
  · obtain ⟨h1, h2⟩ := Prod.mk.inj hp0
    have hm0 : (![p.1, p.2, 0] : Fin 3 → ℤ) = 0 := by ext i; fin_cases i <;> simp [h1, h2]
    rw [hm0]; simp [phiModeTerm, phiCoeff, hp0]
  · have hm_ne : (![p.1, p.2, 0] : Fin 3 → ℤ) ≠ 0 :=
      fun h0 ↦ hp0 (Prod.ext (congr_fun h0 0) (congr_fun h0 1))
    have hw_ne : latticeWaveVec bPer ![p.1, p.2, 0] ≠ 0 :=
      (latticeWaveVec_eq_zero_iff (fun i ↦ (hbPer i).ne') _).not.mpr hm_ne
    have hca : counterA ![p.1, p.2, 0] = ![cCoeff p.1 p.2, 0, 0] := by simp [counterA]
    have hw0 := latticeWaveVec_bPer ![p.1, p.2, 0] 0
    have hw1 := latticeWaveVec_bPer ![p.1, p.2, 0] 1
    have hw2 := latticeWaveVec_bPer ![p.1, p.2, 0] 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at hw0 hw1 hw2
    have hmc : modeCoeff (latticeWaveVec bPer ![p.1, p.2, 0]) (counterA ![p.1, p.2, 0]) 0 =
        (((euclidNormR (latticeWaveVec bPer ![p.1, p.2, 0]))⁻¹ : ℝ) : ℂ) *
          (p.1 : ℂ) * cCoeff p.1 p.2 := by
      rw [modeCoeff_eq_hermitianDot, hermitianDot_def]
      simp only [curlEigVec, hw_ne, ↓reduceIte, curlEigVec1, Pi.smul_apply, realToComplexVec_apply,
        smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal, hca, Fin.sum_univ_three,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        hw0, hw1, hw2]
      simp [mul_assoc]
    have hcev1 : curlEigVec (latticeWaveVec bPer ![p.1, p.2, 0]) 0 1 =
        (((euclidNormR (latticeWaveVec bPer ![p.1, p.2, 0]))⁻¹ : ℝ) : ℂ) * (p.2 : ℂ) := by
      simp only [curlEigVec, hw_ne, ↓reduceIte, curlEigVec1, Pi.smul_apply, realToComplexVec_apply,
        smul_eq_mul, Fin.isValue, hw1]
      simp
    have hnsq : (euclidNormR (latticeWaveVec bPer ![p.1, p.2, 0]) : ℝ) ^ 2 =
        (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
      rw [euclidNormR_sq, normSqR_eq_sum_sq, hw0, hw1, hw2]; simp
    simp only [phiModeTerm, hm_ne, ↓reduceIte, Pi.smul_apply, smul_eq_mul, hmc, hcev1, phiCoeff,
      hp0]
    have hinv2 : ((((euclidNormR (latticeWaveVec bPer ![p.1, p.2, 0]))⁻¹ : ℝ) : ℂ) *
        (((euclidNormR (latticeWaveVec bPer ![p.1, p.2, 0]))⁻¹ : ℝ) : ℂ)) =
        (((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)⁻¹) := by
      rw [← Complex.ofReal_mul, ← mul_inv, ← sq, hnsq]; push_cast; rfl
    calc (((euclidNormR (latticeWaveVec bPer ![p.1, p.2, 0]))⁻¹ : ℝ) : ℂ) *
          (p.1 : ℂ) * cCoeff p.1 p.2 *
          ((((euclidNormR (latticeWaveVec bPer ![p.1, p.2, 0]))⁻¹ : ℝ) : ℂ) * (p.2 : ℂ))
        = ((((euclidNormR (latticeWaveVec bPer ![p.1, p.2, 0]))⁻¹ : ℝ) : ℂ) *
            (((euclidNormR (latticeWaveVec bPer ![p.1, p.2, 0]))⁻¹ : ℝ) : ℂ)) *
            ((p.1 : ℂ) * (p.2 : ℂ)) * cCoeff p.1 p.2 := by ring
      _ = ((p.1 : ℂ) * (p.2 : ℂ) / ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) * cCoeff p.1 p.2 := by
          rw [hinv2]; ring

private lemma continuous_currentPhiC_plane :
    Continuous fun p : ℝ × ℝ ↦ currentPhiC bPer counterA ![p.1, p.2, 0] 1 := by
  rw [show (fun p : ℝ × ℝ ↦ currentPhiC bPer counterA ![p.1, p.2, 0] 1) =
      fun p : ℝ × ℝ ↦ ∑' q : ℤ × ℤ, phiCoeff q * eMode q.1 q.2 p from
    funext fun p ↦ currentPhiC_one_eq_tsum p.1 p.2]
  exact continuous_tsum
    (fun q ↦ (continuous_const : Continuous fun _ : ℝ × ℝ ↦ phiCoeff q).mul
      (continuous_eMode q.1 q.2))
    summable_norm_phiCoeff fun q p ↦ by rw [norm_mul, norm_eMode, mul_one]

private lemma continuous_currentPhiR_plane :
    Continuous fun p : ℝ × ℝ ↦ currentPhiR bPer counterA ![p.1, p.2, 0] 1 :=
  Complex.continuous_re.comp continuous_currentPhiC_plane

private lemma integral_boxMeas_tsum_eMode {coeff : ℤ × ℤ → ℂ}
    (hcoeff : Summable fun q : ℤ × ℤ ↦ ‖coeff q‖) {g : ℝ × ℝ → ℝ} (hg : Continuous g) :
    (∫ p : ℝ × ℝ, (∑' q : ℤ × ℤ, coeff q * eMode q.1 q.2 p) * (g p : ℂ) ∂boxMeas) =
      ∑' q : ℤ × ℤ, coeff q * ∫ p : ℝ × ℝ, eMode q.1 q.2 p * (g p : ℂ) ∂boxMeas := by
  obtain ⟨M, hM⟩ := ((isCompact_Icc : IsCompact (Set.Icc (-Real.pi) Real.pi)).prod
    isCompact_Icc).exists_bound_of_continuousOn hg.continuousOn
  have hI_const : ∀ C : ℝ, (∫ _ : ℝ × ℝ, C ∂boxMeas) = C * (4 * Real.pi ^ 2) := fun C ↦ by
    rw [integral_boxMeas_eq continuous_const]; simp [intervalIntegral.integral_const,
      smul_eq_mul]; ring
  rw [show (fun p : ℝ × ℝ ↦ (∑' q : ℤ × ℤ, coeff q * eMode q.1 q.2 p) * (g p : ℂ)) =
      fun p : ℝ × ℝ ↦ ∑' q : ℤ × ℤ, coeff q * (eMode q.1 q.2 p * (g p : ℂ)) from funext fun p ↦ by
    have hsum : Summable fun q : ℤ × ℤ ↦ coeff q * eMode q.1 q.2 p :=
      .of_norm_bounded hcoeff fun q ↦ by rw [norm_mul, norm_eMode, mul_one]
    rw [← hsum.tsum_mul_right (g p : ℂ)]; exact tsum_congr fun q ↦ by ring]
  have hterm : ∀ q : ℤ × ℤ,
      Integrable (fun p : ℝ × ℝ ↦ coeff q * (eMode q.1 q.2 p * (g p : ℂ))) boxMeas := fun q ↦
    integrable_boxMeas_of_continuous
      (continuous_const.mul ((continuous_eMode q.1 q.2).mul (Complex.continuous_ofReal.comp hg)))
  have hbound : Summable fun q : ℤ × ℤ ↦
      ∫ p : ℝ × ℝ, ‖coeff q * (eMode q.1 q.2 p * (g p : ℂ))‖ ∂boxMeas := by
    refine (hcoeff.mul_right (max M 0 * (4 * Real.pi ^ 2))).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun q ↦ ?_
    have hle_ae : ∀ᵐ p ∂boxMeas,
        ‖coeff q * (eMode q.1 q.2 p * (g p : ℂ))‖ ≤ ‖coeff q‖ * max M 0 := by
      rw [boxMeas, Measure.prod_restrict,
        ae_restrict_iff' (MeasurableSet.prod measurableSet_Ioc measurableSet_Ioc)]
      refine Filter.Eventually.of_forall fun p hp ↦ ?_
      rw [norm_mul, norm_mul, norm_eMode, one_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_left ((hM p (Set.prod_mono Set.Ioc_subset_Icc_self
        Set.Ioc_subset_Icc_self hp)).trans (le_max_left _ _)) (norm_nonneg _)
    calc ∫ p : ℝ × ℝ, ‖coeff q * (eMode q.1 q.2 p * (g p : ℂ))‖ ∂boxMeas
        ≤ ∫ _ : ℝ × ℝ, ‖coeff q‖ * max M 0 ∂boxMeas :=
          integral_mono_ae (hterm q).norm (integrable_boxMeas_of_continuous continuous_const) hle_ae
      _ = ‖coeff q‖ * (max M 0 * (4 * Real.pi ^ 2)) := by rw [hI_const _]; ring
  rw [← integral_tsum_of_summable_integral_norm hterm hbound]
  exact tsum_congr fun q ↦ integral_const_mul _ _

private lemma phi_lap2D_eq_genG0_mix2D {δ h : ℝ} (hh : 0 < h) (hδ : h ≤ δ) (hδ1 : δ ≤ 1) :
    (∫ x in (-Real.pi)..Real.pi, ∫ y in (-Real.pi)..Real.pi,
      currentPhiR bPer counterA ![x, y, 0] 1 * lap2D (testU δ h) (x, y)) =
    ∫ x in (-Real.pi)..Real.pi, ∫ y in (-Real.pi)..Real.pi,
      genG0 x y * mix2D (testU δ h) (x, y) := by
  have hu := contDiff_testU hh hδ
  have hlap_cd := (contDiff_dX (contDiff_dX hu)).add (contDiff_dY (contDiff_dY hu))
  have hmix_cd := contDiff_dY (contDiff_dX hu)
  have hphi_cont : Continuous fun p : ℝ × ℝ ↦
      (currentPhiC bPer counterA ![p.1, p.2, 0] 1) * (lap2D (testU δ h) p : ℂ) :=
    continuous_currentPhiC_plane.mul (Complex.continuous_ofReal.comp hlap_cd.continuous)
  have hG_cont : Continuous fun p : ℝ × ℝ ↦ (genGPer p.1 p.2 : ℂ) * (mix2D (testU δ h) p : ℂ) :=
    (Complex.continuous_ofReal.comp contDiff_genGPer.continuous).mul
      (Complex.continuous_ofReal.comp hmix_cd.continuous)
  have hF1 : (∫ p : ℝ × ℝ, (currentPhiC bPer counterA ![p.1, p.2, 0] 1) *
      (lap2D (testU δ h) p : ℂ) ∂boxMeas) =
      ∑' q : ℤ × ℤ, phiCoeff q * ∫ p : ℝ × ℝ,
        eMode q.1 q.2 p * (lap2D (testU δ h) p : ℂ) ∂boxMeas := by
    rw [show (fun p : ℝ × ℝ ↦ currentPhiC bPer counterA ![p.1, p.2, 0] 1 *
        (lap2D (testU δ h) p : ℂ)) = fun p ↦
        (∑' q : ℤ × ℤ, phiCoeff q * eMode q.1 q.2 p) * (lap2D (testU δ h) p : ℂ) by
        ext p; rw [currentPhiC_one_eq_tsum p.1 p.2]]
    exact integral_boxMeas_tsum_eMode summable_norm_phiCoeff hlap_cd.continuous
  have hF2 : (∫ p : ℝ × ℝ, (genGPer p.1 p.2 : ℂ) * (mix2D (testU δ h) p : ℂ) ∂boxMeas) =
      ∑' q : ℤ × ℤ, cCoeff q.1 q.2 *
        ∫ p : ℝ × ℝ, eMode q.1 q.2 p * (mix2D (testU δ h) p : ℂ) ∂boxMeas := by
    rw [show (fun p : ℝ × ℝ ↦ (genGPer p.1 p.2 : ℂ) * (mix2D (testU δ h) p : ℂ)) =
        fun p ↦ (∑' q : ℤ × ℤ, cCoeff q.1 q.2 * eMode q.1 q.2 p) *
          (mix2D (testU δ h) p : ℂ) by
        ext p; rw [← fourier_cCoeff_eq_genGPer p.1 p.2]; rfl]
    exact integral_boxMeas_tsum_eMode summable_norm_cCoeff hmix_cd.continuous
  have hC_eq : (∫ p : ℝ × ℝ, (currentPhiC bPer counterA ![p.1, p.2, 0] 1) *
      (lap2D (testU δ h) p : ℂ) ∂boxMeas) =
      ∫ p : ℝ × ℝ, (genGPer p.1 p.2 : ℂ) * (mix2D (testU δ h) p : ℂ) ∂boxMeas := by
    rw [hF1, hF2]; refine tsum_congr fun q ↦ ?_
    rw [← ibp_fourier_lap2D_eq_mix2D hh hδ hδ1 q.1 q.2]
    dsimp [phiCoeff]; split_ifs <;> [simp; ring]
  have hre := congrArg Complex.re hC_eq
  have hre1 : (∫ p : ℝ × ℝ, (currentPhiC bPer counterA ![p.1, p.2, 0] 1) *
      (lap2D (testU δ h) p : ℂ) ∂boxMeas).re =
      ∫ p : ℝ × ℝ, currentPhiR bPer counterA ![p.1, p.2, 0] 1 * lap2D (testU δ h) p ∂boxMeas := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm
      (integrable_boxMeas_of_continuous hphi_cont)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by simp [currentPhiR_apply])
  have hre2 : (∫ p : ℝ × ℝ, (genGPer p.1 p.2 : ℂ) * (mix2D (testU δ h) p : ℂ) ∂boxMeas).re =
      ∫ p : ℝ × ℝ, genGPer p.1 p.2 * mix2D (testU δ h) p ∂boxMeas := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm
      (integrable_boxMeas_of_continuous hG_cont)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by simp)
  rw [hre1, hre2] at hre
  have hR_phi := integral_boxMeas_eq
    (f := fun p : ℝ × ℝ ↦ currentPhiR bPer counterA ![p.1, p.2, 0] 1 * lap2D (testU δ h) p)
    (continuous_currentPhiR_plane.mul hlap_cd.continuous)
  have hR_Gper := integral_boxMeas_eq
    (f := fun p : ℝ × ℝ ↦ genGPer p.1 p.2 * mix2D (testU δ h) p)
    (contDiff_genGPer.continuous.mul hmix_cd.continuous)
  have hR_G0 : (∫ x in (-Real.pi)..Real.pi, ∫ y in (-Real.pi)..Real.pi,
      genGPer x y * mix2D (testU δ h) (x, y)) =
      ∫ x in (-Real.pi)..Real.pi, ∫ y in (-Real.pi)..Real.pi,
        genG0 x y * mix2D (testU δ h) (x, y) := by
    refine intervalIntegral.integral_congr fun x hx ↦ intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [Set.uIcc_of_le neg_pi_lt_pi.le] at hx hy
    rw [genGPer_eq_genG0_of_mem_Icc hx hy]
  rw [← hR_phi, hre, hR_Gper, hR_G0]

/-! ### Section 4: Counterexample Contradiction and Refutation of Literal Theorem 3 -/

private lemma dX_eq_of_eqOn_open {F G : (ℝ × ℝ) → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hFG : ∀ q ∈ U, F q = G q) {p : ℝ × ℝ} (hp : p ∈ U) : dX F p = dX G p := by
  have hev : F =ᶠ[𝓝 p] G := Filter.eventually_of_mem (hU.mem_nhds hp) hFG
  simp [dX, hev.fderiv_eq]

private lemma dY_eq_of_eqOn_open {F G : (ℝ × ℝ) → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hFG : ∀ q ∈ U, F q = G q) {p : ℝ × ℝ} (hp : p ∈ U) : dY F p = dY G p := by
  have hev : F =ᶠ[𝓝 p] G := Filter.eventually_of_mem (hU.mem_nhds hp) hFG
  simp [dY, hev.fderiv_eq]

private lemma lap2D_mix2D_eq_of_eqOn_open {F G : (ℝ × ℝ) → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hFG : ∀ q ∈ U, F q = G q) {p : ℝ × ℝ} (hp : p ∈ U) :
    lap2D F p = lap2D G p ∧ mix2D F p = mix2D G p := by
  have hdX : ∀ q ∈ U, dX F q = dX G q := fun q hq ↦ dX_eq_of_eqOn_open hU hFG hq
  have hdY : ∀ q ∈ U, dY F q = dY G q := fun q hq ↦ dY_eq_of_eqOn_open hU hFG hq
  exact ⟨by rw [lap2D, lap2D, dX_eq_of_eqOn_open hU hdX hp, dY_eq_of_eqOn_open hU hdY hp],
    dY_eq_of_eqOn_open hU hdX hp⟩

private lemma lap2D_mix2D_zero_of_eqOn_open {F : (ℝ × ℝ) → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hF : ∀ q ∈ U, F q = 0) {p : ℝ × ℝ} (hp : p ∈ U) :
    lap2D F p = 0 ∧ mix2D F p = 0 := by
  have h := lap2D_mix2D_eq_of_eqOn_open (G := (0 : (ℝ × ℝ) → ℝ)) hU hF hp
  have hdx0 : dX (0 : (ℝ × ℝ) → ℝ) = 0 := funext fun q ↦ by simp [dX]
  have hdy0 : dY (0 : (ℝ × ℝ) → ℝ) = 0 := funext fun q ↦ by simp [dY]
  have h0 : lap2D (0 : (ℝ × ℝ) → ℝ) p = 0 ∧ mix2D (0 : (ℝ × ℝ) → ℝ) p = 0 := by
    rw [lap2D, mix2D, hdx0, hdy0]; simp [dX, dY]
  exact ⟨h.1.trans h0.1, h.2.trans h0.2⟩

private lemma contDiffAt_dX {F : (ℝ × ℝ) → ℝ} {p : ℝ × ℝ} (hF : ContDiffAt ℝ ∞ F p) :
    ContDiffAt ℝ ∞ (dX F) p :=
  (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).contDiff.contDiffAt.comp p
    (hF.fderiv_right (by simp))

private lemma contDiffAt_dY {F : (ℝ × ℝ) → ℝ} {p : ℝ × ℝ} (hF : ContDiffAt ℝ ∞ F p) :
    ContDiffAt ℝ ∞ (dY F) p :=
  (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).contDiff.contDiffAt.comp p
    (hF.fderiv_right (by simp))

private lemma dX_eq_of_hasDerivAt {F : (ℝ × ℝ) → ℝ} {p : ℝ × ℝ} {d : ℝ}
    (hF : DifferentiableAt ℝ F p) (hd : HasDerivAt (fun s : ℝ ↦ F (s, p.2)) d p.1) :
    dX F p = d := by
  have h1 : HasDerivAt (fun s : ℝ ↦ F (s, p.2)) (dX F p) p.1 :=
    hF.hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  exact h1.unique hd

private lemma dY_eq_of_hasDerivAt {F : (ℝ × ℝ) → ℝ} {p : ℝ × ℝ} {d : ℝ}
    (hF : DifferentiableAt ℝ F p) (hd : HasDerivAt (fun t : ℝ ↦ F (p.1, t)) d p.2) :
    dY F p = d := by
  have h1 : HasDerivAt (fun t : ℝ ↦ F (p.1, t)) (dY F p) p.2 :=
    hF.hasFDerivAt.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
  exact h1.unique hd

private noncomputable def kernelVRat (p : ℝ × ℝ) : ℝ := p.1 / (p.1 ^ 2 + p.2 ^ 2)
private noncomputable def kernelVXRat (p : ℝ × ℝ) : ℝ :=
  (p.2 ^ 2 - p.1 ^ 2) / (p.1 ^ 2 + p.2 ^ 2) ^ 2
private noncomputable def kernelVYRat (p : ℝ × ℝ) : ℝ :=
  (-2 * p.1 * p.2) / (p.1 ^ 2 + p.2 ^ 2) ^ 2

private lemma dX_kernelV {p : ℝ × ℝ} (hp : p ≠ 0) : dX kernelV p = kernelVXRat p := by
  have hr : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := (sq_add_sq_pos_of_ne_zero hp).ne'
  have hcd : ContDiffAt ℝ ∞ kernelVRat p :=
    contDiffAt_fst.div ((contDiffAt_fst.pow 2).add (contDiffAt_snd.pow 2)) hr
  have hdiff : DifferentiableAt ℝ kernelVRat p := hcd.differentiableAt (by simp)
  have hdx : HasDerivAt (fun s : ℝ ↦ kernelVRat (s, p.2)) _ p.1 :=
    ((hasDerivAt_id p.1).div (((hasDerivAt_id p.1).pow 2).add (hasDerivAt_const p.1 (p.2 ^ 2)))
      hr).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  rw [dX_eq_of_eqOn_open (F := kernelV) (G := kernelVRat) isOpen_ne
      (fun q hq ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hq) hp,
    dX_eq_of_hasDerivAt hdiff hdx]
  dsimp [kernelVXRat]; field_simp [hr]; ring

private lemma dY_kernelV {p : ℝ × ℝ} (hp : p ≠ 0) : dY kernelV p = kernelVYRat p := by
  have hr : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := (sq_add_sq_pos_of_ne_zero hp).ne'
  have hcd : ContDiffAt ℝ ∞ kernelVRat p :=
    contDiffAt_fst.div ((contDiffAt_fst.pow 2).add (contDiffAt_snd.pow 2)) hr
  have hdiff : DifferentiableAt ℝ kernelVRat p := hcd.differentiableAt (by simp)
  have hdy : HasDerivAt (fun t : ℝ ↦ kernelVRat (p.1, t)) _ p.2 :=
    ((hasDerivAt_const p.2 p.1).div
      ((hasDerivAt_const p.2 (p.1 ^ 2)).add ((hasDerivAt_id p.2).pow 2))
      hr).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  rw [dY_eq_of_eqOn_open (F := kernelV) (G := kernelVRat) isOpen_ne
      (fun q hq ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hq) hp,
    dY_eq_of_hasDerivAt hdiff hdy]
  dsimp [kernelVYRat]; field_simp [hr]; ring

private lemma lap2D_kernelV {p : ℝ × ℝ} (hp : p ≠ 0) : lap2D kernelV p = 0 := by
  have hr : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := (sq_add_sq_pos_of_ne_zero hp).ne'
  have hr2 : (p.1 ^ 2 + p.2 ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hr
  have hcdX : ContDiffAt ℝ ∞ kernelVXRat p :=
    ((contDiffAt_snd.pow 2).sub (contDiffAt_fst.pow 2)).div
      (((contDiffAt_fst.pow 2).add (contDiffAt_snd.pow 2)).pow 2) hr2
  have hdiffX : DifferentiableAt ℝ kernelVXRat p := hcdX.differentiableAt (by simp)
  have hcdY : ContDiffAt ℝ ∞ kernelVYRat p :=
    (((contDiffAt_const.mul contDiffAt_fst).mul contDiffAt_snd)).div
      (((contDiffAt_fst.pow 2).add (contDiffAt_snd.pow 2)).pow 2) hr2
  have hdiffY : DifferentiableAt ℝ kernelVYRat p := hcdY.differentiableAt (by simp)
  have hdX : HasDerivAt (fun s : ℝ ↦ kernelVXRat (s, p.2)) _ p.1 :=
    (((hasDerivAt_const p.1 (p.2 ^ 2)).sub ((hasDerivAt_id p.1).pow 2)).div
      ((((hasDerivAt_id p.1).pow 2).add (hasDerivAt_const p.1 (p.2 ^ 2))).pow 2)
      hr2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hdY : HasDerivAt (fun t : ℝ ↦ kernelVYRat (p.1, t)) _ p.2 :=
    (((hasDerivAt_const p.2 (-2 * p.1)).mul (hasDerivAt_id p.2)).div
      ((((hasDerivAt_const p.2 (p.1 ^ 2)).add ((hasDerivAt_id p.2).pow 2))).pow 2)
      hr2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
        simp [kernelVYRat, mul_assoc])
  have hxx : dX (dX kernelV) p = dX kernelVXRat p :=
    dX_eq_of_eqOn_open isOpen_ne (fun _ hq ↦ dX_kernelV hq) hp
  have hyy : dY (dY kernelV) p = dY kernelVYRat p :=
    dY_eq_of_eqOn_open isOpen_ne (fun _ hq ↦ dY_kernelV hq) hp
  rw [lap2D, hxx, hyy, dX_eq_of_hasDerivAt hdiffX hdX, dY_eq_of_hasDerivAt hdiffY hdY]
  dsimp; field_simp [hr]; ring

private lemma mix2D_kernelV {p : ℝ × ℝ} (hp : p ≠ 0) :
    mix2D kernelV p = 2 * p.2 * (3 * p.1 ^ 2 - p.2 ^ 2) / (p.1 ^ 2 + p.2 ^ 2) ^ 3 := by
  have hr : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := (sq_add_sq_pos_of_ne_zero hp).ne'
  have hr2 : (p.1 ^ 2 + p.2 ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hr
  have hcdX : ContDiffAt ℝ ∞ kernelVXRat p :=
    ((contDiffAt_snd.pow 2).sub (contDiffAt_fst.pow 2)).div
      (((contDiffAt_fst.pow 2).add (contDiffAt_snd.pow 2)).pow 2) hr2
  have hdiffX : DifferentiableAt ℝ kernelVXRat p := hcdX.differentiableAt (by simp)
  have hdY : HasDerivAt (fun t : ℝ ↦ kernelVXRat (p.1, t)) _ p.2 :=
    ((((hasDerivAt_id p.2).pow 2).sub (hasDerivAt_const p.2 (p.1 ^ 2))).div
      ((((hasDerivAt_const p.2 (p.1 ^ 2)).add ((hasDerivAt_id p.2).pow 2))).pow 2)
      hr2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hxy : mix2D kernelV p = dY kernelVXRat p :=
    dY_eq_of_eqOn_open isOpen_ne (fun _ hq ↦ dX_kernelV hq) hp
  rw [hxy, dY_eq_of_hasDerivAt hdiffX hdY]
  dsimp; field_simp [hr]; ring

private lemma dX_dY_scale_congr {F G : (ℝ × ℝ) → ℝ} {p : ℝ × ℝ} {α c : ℝ}
    (hev : F =ᶠ[𝓝 p] fun q ↦ α * G (c • q)) (hG : DifferentiableAt ℝ G (c • p)) :
    dX F p = (α * c) * dX G (c • p) ∧ dY F p = (α * c) * dY G (c • p) := by
  let S : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := c • ContinuousLinearMap.id ℝ (ℝ × ℝ)
  have hd : HasFDerivAt (fun q ↦ α * G (c • q))
      (α • ((fderiv ℝ G (c • p)).comp S)) p :=
    (hG.hasFDerivAt.comp p S.hasFDerivAt).const_mul α
  rw [dX, dY, hev.fderiv_eq, hd.fderiv]
  constructor <;> simp [S, dX, dY, mul_assoc]

private noncomputable def outerTest (δ : ℝ) (p : ℝ × ℝ) : ℝ :=
  cutoffChi ((p.1 ^ 2 + p.2 ^ 2) / δ ^ 2) * kernelV p

private noncomputable def outerLap (δ : ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.1 ^ 2 + p.2 ^ 2 ≤ δ ^ 2 / 2 then 0 else lap2D (outerTest δ) p

private noncomputable def innerW0 (p : ℝ × ℝ) : ℝ :=
  (1 - cutoffChi (p.1 ^ 2 + p.2 ^ 2)) * kernelV p

private lemma contDiffAt_outerTest {δ : ℝ} {p : ℝ × ℝ} (hp : p ≠ 0) :
    ContDiffAt ℝ ∞ (outerTest δ) p :=
  (cutoffChi_contDiff.comp
    (((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).div_const _)).contDiffAt.mul
    (contDiffAt_kernelV hp)

private lemma continuous_outerLap {δ : ℝ} (hδ : 0 < δ) : Continuous (outerLap δ) := by
  rw [continuous_iff_continuousAt]; intro p
  let U₁ : Set (ℝ × ℝ) := {q | q.1 ^ 2 + q.2 ^ 2 < δ ^ 2}
  let U₂ : Set (ℝ × ℝ) := {q | δ ^ 2 / 2 < q.1 ^ 2 + q.2 ^ 2}
  have hU₁ : IsOpen U₁ :=
    isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  have hU₂ : IsOpen U₂ :=
    isOpen_lt continuous_const ((continuous_fst.pow 2).add (continuous_snd.pow 2))
  by_cases hp1 : p ∈ U₁
  · have hzero : outerLap δ =ᶠ[𝓝 p] 0 := by
      refine Filter.eventually_of_mem (hU₁.mem_nhds hp1) fun q hq ↦ ?_
      dsimp only [outerLap]; split_ifs with hq2
      · rfl
      · have hq0 : q ≠ 0 := fun hz ↦ by
          subst hz; norm_num at hq2; linarith [sq_pos_of_pos hδ]
        have hopen : IsOpen (U₁ ∩ U₂) := hU₁.inter hU₂
        have hq12 : q ∈ U₁ ∩ U₂ := ⟨hq, lt_of_not_ge hq2⟩
        have heq : ∀ u ∈ U₁ ∩ U₂, outerTest δ u = kernelV u := fun u hu ↦ by
          have hc := cutoffChi_one_of_le (div_nonneg (by positivity) (sq_nonneg δ))
            ((div_le_one (sq_pos_of_pos hδ)).mpr (le_of_lt hu.1))
          simp [outerTest, hc]
        rw [(lap2D_mix2D_eq_of_eqOn_open hopen heq hq12).1, lap2D_kernelV hq0]; rfl
    exact continuousAt_const.congr hzero.symm
  · have hp2 : p ∈ U₂ := by
      change δ ^ 2 / 2 < p.1 ^ 2 + p.2 ^ 2
      have hle : δ ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := not_lt.mp hp1
      linarith [sq_pos_of_pos hδ]
    have hp0 : p ≠ 0 := fun hz ↦ by
      subst hz; change δ ^ 2 / 2 < (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 at hp2
      linarith [sq_pos_of_pos hδ]
    have hcd : ContDiffAt ℝ ∞ (lap2D (outerTest δ)) p :=
      (contDiffAt_dX (contDiffAt_dX (contDiffAt_outerTest hp0))).add
        (contDiffAt_dY (contDiffAt_dY (contDiffAt_outerTest hp0)))
    have hev : outerLap δ =ᶠ[𝓝 p] lap2D (outerTest δ) :=
      Filter.eventually_of_mem (hU₂.mem_nhds hp2) fun q hq ↦
        ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le_of_gt hq)
    exact hcd.continuousAt.congr hev.symm

private lemma contDiff_innerW0 : ContDiff ℝ ∞ innerW0 := by
  have hcut : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ 1 - cutoffChi (q.1 ^ 2 + q.2 ^ 2)) :=
    contDiff_const.sub (cutoffChi_contDiff.comp ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)))
  rw [contDiff_iff_contDiffAt]; intro p
  by_cases hp : p = 0
  · subst hp
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (Filter.eventually_of_mem
      ((isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).mem_nhds
        (by norm_num : (0 : ℝ) ^ 2 + 0 ^ 2 < 1)) fun q hq ↦ ?_)
    change q.1 ^ 2 + q.2 ^ 2 < 1 at hq
    have hc := cutoffChi_one_of_le (by positivity) (le_of_lt hq)
    simp [innerW0, hc]
  · exact hcut.contDiffAt.mul (contDiffAt_kernelV hp)

private lemma lap2D_innerW0_eq_zero_of_gt {p : ℝ × ℝ} (hp : 4 < p.1 ^ 2 + p.2 ^ 2) :
    lap2D innerW0 p = 0 := by
  let U : Set (ℝ × ℝ) := {q | 4 < q.1 ^ 2 + q.2 ^ 2}
  have hU : IsOpen U :=
    isOpen_lt continuous_const ((continuous_fst.pow 2).add (continuous_snd.pow 2))
  have hp0 : p ≠ 0 := fun hz ↦ by subst hz; norm_num at hp
  have heq : ∀ q ∈ U, innerW0 q = kernelV q := fun q hq ↦ by
    have hc := cutoffChi_zero_of_le (le_of_lt hq)
    simp [innerW0, hc]
  rw [(lap2D_mix2D_eq_of_eqOn_open hU heq hp).1, lap2D_kernelV hp0]

private lemma lap2D_mix2D_testU_zero_of_lt {δ h : ℝ} (hh : 0 < h) (hδ : h ≤ δ) {p : ℝ × ℝ}
    (hp : p.1 ^ 2 + p.2 ^ 2 < h ^ 2) : lap2D (testU δ h) p = 0 ∧ mix2D (testU δ h) p = 0 :=
  lap2D_mix2D_zero_of_eqOn_open
    (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const)
    (fun _ hq ↦ testU_eq_zero_of_le hh hδ (le_of_lt hq)) hp

private lemma lap2D_mix2D_testU_zero_of_gt {δ h : ℝ} (hh : 0 < h) (hδ : h ≤ δ) {p : ℝ × ℝ}
    (hp : 4 * δ ^ 2 < p.1 ^ 2 + p.2 ^ 2) :
    lap2D (testU δ h) p = 0 ∧ mix2D (testU δ h) p = 0 :=
  lap2D_mix2D_zero_of_eqOn_open
    (isOpen_lt continuous_const ((continuous_fst.pow 2).add (continuous_snd.pow 2)))
    (fun _ hq ↦ testU_eq_zero_of_ge hh hδ (le_of_lt hq)) hp

private lemma lap2D_mix2D_testU_eq_outerTest {δ h : ℝ} (hh : 0 < h) {p : ℝ × ℝ}
    (hp : 4 * h ^ 2 < p.1 ^ 2 + p.2 ^ 2) :
    lap2D (testU δ h) p = lap2D (outerTest δ) p ∧
      mix2D (testU δ h) p = mix2D (outerTest δ) p :=
  lap2D_mix2D_eq_of_eqOn_open
    (isOpen_lt continuous_const ((continuous_fst.pow 2).add (continuous_snd.pow 2)))
    (fun q hq ↦ by
      change 4 * h ^ 2 < q.1 ^ 2 + q.2 ^ 2 at hq
      have hc := cutoffChi_zero_of_le ((le_div_iff₀ (sq_pos_of_pos hh)).mpr (le_of_lt hq))
      dsimp only [testU, outerTest]; rw [hc, sub_zero]) hp

private lemma lap2D_mix2D_testU_eq_kernelV {δ h : ℝ} (hh : 0 < h) (hδ : 0 < δ) {p : ℝ × ℝ}
    (hp1 : 4 * h ^ 2 < p.1 ^ 2 + p.2 ^ 2) (hp2 : p.1 ^ 2 + p.2 ^ 2 < δ ^ 2) :
    lap2D (testU δ h) p = 0 ∧ mix2D (testU δ h) p = mix2D kernelV p := by
  let U : Set (ℝ × ℝ) := {q | 4 * h ^ 2 < q.1 ^ 2 + q.2 ^ 2 ∧ q.1 ^ 2 + q.2 ^ 2 < δ ^ 2}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const ((continuous_fst.pow 2).add (continuous_snd.pow 2))).inter
      (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const)
  have hp0 : p ≠ 0 := fun hz ↦ by
    subst hz; norm_num at hp1; linarith [sq_pos_of_pos hh]
  have heq : ∀ q ∈ U, testU δ h q = kernelV q := fun q hq ↦ by
    have hc1 := cutoffChi_one_of_le (div_nonneg (by positivity) (sq_nonneg δ))
      ((div_le_one (sq_pos_of_pos hδ)).mpr (le_of_lt hq.2))
    have hc2 := cutoffChi_zero_of_le ((le_div_iff₀ (sq_pos_of_pos hh)).mpr (le_of_lt hq.1))
    dsimp only [testU]; rw [hc1, hc2, sub_zero, one_mul]
  have hm := lap2D_mix2D_eq_of_eqOn_open hU heq ⟨hp1, hp2⟩
  exact ⟨hm.1.trans (lap2D_kernelV hp0), hm.2⟩

private lemma lap2D_testU_eq_scale_innerW0 {δ h : ℝ} (hh : 0 < h) (hδ : 0 < δ) {p : ℝ × ℝ}
    (hp : p.1 ^ 2 + p.2 ^ 2 < δ ^ 2) :
    lap2D (testU δ h) p = h⁻¹ ^ 3 * lap2D innerW0 (h⁻¹ • p) := by
  let U : Set (ℝ × ℝ) := {q | q.1 ^ 2 + q.2 ^ 2 < δ ^ 2}
  have hU : IsOpen U :=
    isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  have hscale : ∀ q ∈ U, testU δ h q = h⁻¹ * innerW0 (h⁻¹ • q) := fun q hq ↦ by
    have hc1 := cutoffChi_one_of_le (div_nonneg (by positivity) (sq_nonneg δ))
      ((div_le_one (sq_pos_of_pos hδ)).mpr (le_of_lt hq))
    have hsq : (h⁻¹ • q).1 ^ 2 + (h⁻¹ • q).2 ^ 2 = (q.1 ^ 2 + q.2 ^ 2) / h ^ 2 := by
      simp [smul_eq_mul]; ring
    have hkv : h⁻¹ * kernelV (h⁻¹ • q) = kernelV q := by
      by_cases hq0 : q = 0
      · subst hq0; simp [kernelV]
      · have hsq0 : (h⁻¹ • q) ≠ 0 := by
          intro hz; exact hq0 (Prod.ext
            (by simpa only [Prod.smul_fst, smul_eq_mul, Prod.fst_zero, mul_eq_zero, inv_eq_zero,
              hh.ne', false_or] using congr_arg Prod.fst hz)
            (by simpa only [Prod.smul_snd, smul_eq_mul, Prod.snd_zero, mul_eq_zero, inv_eq_zero,
              hh.ne', false_or] using congr_arg Prod.snd hz))
        simp only [kernelV, hq0, hsq0, ↓reduceIte, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        have hr : q.1 ^ 2 + q.2 ^ 2 ≠ 0 := (sq_add_sq_pos_of_ne_zero hq0).ne'
        field_simp [hh.ne', hr]
    rw [testU, innerW0, hc1, mul_left_comm, hkv, hsq]
  have hd1 : ∀ q ∈ U, dX (testU δ h) q = h⁻¹ ^ 2 * dX innerW0 (h⁻¹ • q) ∧
      dY (testU δ h) q = h⁻¹ ^ 2 * dY innerW0 (h⁻¹ • q) := fun q hq ↦ by
    have h := dX_dY_scale_congr (Filter.eventually_of_mem (hU.mem_nhds hq) hscale)
      ((contDiff_innerW0.differentiable (by simp)).differentiableAt)
    simpa [sq] using h
  have hdx := (dX_dY_scale_congr (F := dX (testU δ h)) (G := dX innerW0)
    (Filter.eventually_of_mem (hU.mem_nhds hp) fun q hq ↦ (hd1 q hq).1)
    (((contDiff_dX contDiff_innerW0).differentiable (by simp)).differentiableAt)).1
  have hdy := (dX_dY_scale_congr (F := dY (testU δ h)) (G := dY innerW0)
    (Filter.eventually_of_mem (hU.mem_nhds hp) fun q hq ↦ (hd1 q hq).2)
    (((contDiff_dY contDiff_innerW0).differentiable (by simp)).differentiableAt)).2
  rw [lap2D, hdx, hdy, lap2D]; ring

private lemma lap2D_testU_abs_le {δ h : ℝ} (hh : 0 < h) (h2h : 2 * h < δ) (p : ℝ × ℝ) :
    |lap2D (testU δ h) p| ≤ |outerLap δ p| + h⁻¹ ^ 3 * |lap2D innerW0 (h⁻¹ • p)| := by
  have hδ : 0 < δ := by linarith
  have h4h : 4 * h ^ 2 < δ ^ 2 := by nlinarith
  by_cases hp : p.1 ^ 2 + p.2 ^ 2 < δ ^ 2
  · rw [lap2D_testU_eq_scale_innerW0 hh hδ hp, abs_mul, abs_of_nonneg (by positivity)]
    linarith [abs_nonneg (outerLap δ p)]
  · have hge : δ ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := not_lt.mp hp
    have h4hp : 4 * h ^ 2 < p.1 ^ 2 + p.2 ^ 2 := lt_of_lt_of_le h4h hge
    have hδ2 : δ ^ 2 / 2 < p.1 ^ 2 + p.2 ^ 2 := by linarith [sq_pos_of_pos hδ]
    rw [(lap2D_mix2D_testU_eq_outerTest hh h4hp).1,
      show outerLap δ p = lap2D (outerTest δ) p from
        ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le_of_gt hδ2)]
    linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ h⁻¹ ^ 3)
      (abs_nonneg (lap2D innerW0 (h⁻¹ • p)))]

private lemma ibp_1d_linear_zero_bd {g g' g'' : ℝ → ℝ} (hg'_cont : Continuous g')
    (hg''_cont : Continuous g'') (hg : ∀ t, HasDerivAt g (g' t) t)
    (hg' : ∀ t, HasDerivAt g' (g'' t) t)
    (hbd : g (-Real.pi) = 0 ∧ g Real.pi = 0 ∧ g' (-Real.pi) = 0 ∧ g' Real.pi = 0)
    (A B : ℝ) : ∫ t in (-Real.pi)..Real.pi, (A + B * t) * g'' t = 0 := by
  have hv : ∀ t, HasDerivAt (fun s : ℝ ↦ A + B * s) B t := fun t ↦
    (((hasDerivAt_const t A).add ((hasDerivAt_id t).const_mul B)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t _ ↦ hv t) (fun t _ ↦ hg' t)
    intervalIntegrable_const (hg''_cont.intervalIntegrable (-Real.pi) Real.pi)
  have hint_g' : ∫ t in (-Real.pi)..Real.pi, B * g' t = 0 := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hg t)
        (hg'_cont.intervalIntegrable (-Real.pi) Real.pi),
      hbd.1, hbd.2.1, sub_self, mul_zero]
  rw [hibp, hbd.2.2.1, hbd.2.2.2, mul_zero, mul_zero, sub_self, zero_sub, hint_g', neg_zero]

private lemma intervalIntegral_eq_of_abs_ge {φ : ℝ → ℝ} (hφ : Continuous φ) {R : ℝ}
    (hR0 : 0 ≤ R) (hRpi : R ≤ Real.pi) (hsupp : ∀ t, R ≤ |t| → φ t = 0) :
    ∫ t in (-Real.pi)..Real.pi, φ t = ∫ t in (-R)..R, φ t := by
  have hi : ∀ a b, IntervalIntegrable φ volume a b := fun a b ↦ hφ.intervalIntegrable a b
  have hL : ∫ t in (-Real.pi)..(-R), φ t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ by
      rw [Set.uIcc_of_le (neg_le_neg hRpi)] at ht
      exact hsupp t (by rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2]),
      intervalIntegral.integral_zero]
  have hR : ∫ t in R..Real.pi, φ t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ by
      rw [Set.uIcc_of_le hRpi] at ht
      exact hsupp t (by rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.1]),
      intervalIntegral.integral_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-Real.pi) (-R)) (hi (-R) Real.pi),
    hL, zero_add,
    ← intervalIntegral.integral_add_adjacent_intervals (hi (-R) R) (hi R Real.pi),
    hR, add_zero]

private lemma innerW0_scale_integral_eq {δ h : ℝ} (hh : 0 < h) (hδ : δ ≤ 1 / 2)
    (h2h : 2 * h < δ) :
    (∫ p : ℝ × ℝ, √(p.1 ^ 2 + p.2 ^ 2) * (h⁻¹ ^ 3 * |lap2D innerW0 (h⁻¹ • p)|) ∂boxMeas) =
      ∫ u in (-3 : ℝ)..3, ∫ v in (-3 : ℝ)..3, √(u ^ 2 + v ^ 2) * |lap2D innerW0 (u, v)| := by
  have hlap_cd := (contDiff_dX (contDiff_dX contDiff_innerW0)).add
    (contDiff_dY (contDiff_dY contDiff_innerW0))
  have hlap_cont : Continuous (lap2D innerW0) := hlap_cd.continuous
  let F : ℝ × ℝ → ℝ := fun p ↦
    √(p.1 ^ 2 + p.2 ^ 2) * (h⁻¹ ^ 3 * |lap2D innerW0 (h⁻¹ • p)|)
  let G : ℝ × ℝ → ℝ := fun p ↦ √(p.1 ^ 2 + p.2 ^ 2) * |lap2D innerW0 p|
  have hF_cont : Continuous F :=
    (((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt).mul
      (continuous_const.mul
        (hlap_cont.comp ((continuous_const (y := h⁻¹)).smul continuous_id)).abs)
  have h3h0 : 0 ≤ 3 * h := by positivity
  have h3hpi : 3 * h ≤ Real.pi := by have := Real.pi_gt_three; linarith
  have hsupp : ∀ x y : ℝ, (3 * h ≤ |x| ∨ 3 * h ≤ |y|) → F (x, y) = 0 := fun x y hxy ↦ by
    have hgt : 4 < (h⁻¹ • (x, y)).1 ^ 2 + (h⁻¹ • (x, y)).2 ^ 2 := by
      rcases hxy with hx | hy
      · have hx2 : 9 * h ^ 2 ≤ x ^ 2 := by nlinarith [sq_abs x]
        have h1 : 9 ≤ (h⁻¹ * x) ^ 2 := by
          rw [mul_pow, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (sq_pos_of_pos hh)]; linarith
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        linarith [sq_nonneg (h⁻¹ * y)]
      · have hy2 : 9 * h ^ 2 ≤ y ^ 2 := by nlinarith [sq_abs y]
        have h1 : 9 ≤ (h⁻¹ * y) ^ 2 := by
          rw [mul_pow, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (sq_pos_of_pos hh)]; linarith
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        linarith [sq_nonneg (h⁻¹ * x)]
    dsimp [F]; rw [show (h⁻¹ * x, h⁻¹ * y) = h⁻¹ • (x, y) by rfl,
      lap2D_innerW0_eq_zero_of_gt hgt, abs_zero, mul_zero, mul_zero]
  have houter_cont : Continuous fun x : ℝ ↦ ∫ y in (-Real.pi)..Real.pi, F (x, y) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF_cont _ _
  rw [integral_boxMeas_eq hF_cont,
    intervalIntegral_eq_of_abs_ge houter_cont h3h0 h3hpi fun x hx ↦ by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun y _ ↦
        hsupp x y (Or.inl hx), intervalIntegral.integral_zero]]
  have hinner_eq : ∀ x : ℝ, (∫ y in (-Real.pi)..Real.pi, F (x, y)) =
      ∫ y in (-(3 * h))..(3 * h), F (x, y) := fun x ↦
    intervalIntegral_eq_of_abs_ge (hF_cont.comp (continuous_const.prodMk continuous_id))
      h3h0 h3hpi fun y hy ↦ hsupp x y (Or.inr hy)
  simp_rw [hinner_eq]
  have hscale : ∀ u v : ℝ, F (h * u, h * v) = h⁻¹ ^ 2 * G (u, v) := fun u v ↦ by
    have hsm : (h⁻¹ * (h * u), h⁻¹ * (h * v)) = (u, v) := by
      ext <;> simp [← mul_assoc, inv_mul_cancel₀ hh.ne']
    have hsq : (h * u) ^ 2 + (h * v) ^ 2 = h ^ 2 * (u ^ 2 + v ^ 2) := by ring
    have hsqrt : √((h * u) ^ 2 + (h * v) ^ 2) = h * √(u ^ 2 + v ^ 2) := by
      rw [hsq, Real.sqrt_mul (sq_nonneg h), Real.sqrt_sq hh.le]
    dsimp [F, G]; rw [hsm, hsqrt]; field_simp [hh.ne']
  have hstep1 : ∀ x : ℝ, (∫ y in (-(3 * h))..(3 * h), F (x, y)) =
      h * ∫ v in (-3 : ℝ)..3, F (x, h * v) := fun x ↦ by
    rw [show -(3 * h) = h * (-3) by ring, show (3 * h) = h * 3 by ring,
      ← intervalIntegral.smul_integral_comp_mul_left, smul_eq_mul]
  simp_rw [hstep1, intervalIntegral.integral_const_mul]
  have hstep2 : (∫ x in (-(3 * h))..(3 * h), ∫ v in (-3 : ℝ)..3, F (x, h * v)) =
      h * ∫ u in (-3 : ℝ)..3, ∫ v in (-3 : ℝ)..3, F (h * u, h * v) := by
    rw [show -(3 * h) = h * (-3) by ring, show (3 * h) = h * 3 by ring,
      ← intervalIntegral.smul_integral_comp_mul_left, smul_eq_mul]
  rw [hstep2]
  simp_rw [hscale, intervalIntegral.integral_const_mul]
  rw [← mul_assoc, ← mul_assoc, show h * h * h⁻¹ ^ 2 = 1 by field_simp [hh.ne'], one_mul]

private lemma exists_delta_and_upper_bound
    (hdiff : DifferentiableAt ℝ (currentPhiR bPer counterA) 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∃ M : ℝ, ∀ h : ℝ, 0 < h → 2 * h < δ →
      ∫ x in (-Real.pi)..Real.pi, ∫ y in (-Real.pi)..Real.pi,
        currentPhiR bPer counterA ![x, y, 0] 1 * lap2D (testU δ h) (x, y) ≤ M := by
  let T : (ℝ × ℝ) →L[ℝ] Vec3R := ContinuousLinearMap.pi fun i ↦ match i with
    | 0 => ContinuousLinearMap.fst ℝ ℝ ℝ
    | 1 => ContinuousLinearMap.snd ℝ ℝ ℝ
    | 2 => 0
  let P1 : Vec3R →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1
  let φ₁ : (ℝ × ℝ) → ℝ := fun p ↦ currentPhiR bPer counterA ![p.1, p.2, 0] 1
  have hT_eq : ∀ p : ℝ × ℝ, T p = ![p.1, p.2, 0] := fun p ↦ by
    ext i; fin_cases i <;> rfl
  have hφ₁_eq : φ₁ = P1 ∘ currentPhiR bPer counterA ∘ T :=
    funext fun p ↦ by simp [φ₁, P1, hT_eq]
  have hφ₁_diff : DifferentiableAt ℝ φ₁ 0 := by
    rw [hφ₁_eq]
    have hdiffT : DifferentiableAt ℝ (currentPhiR bPer counterA) (T 0) := by
      rw [map_zero]; exact hdiff
    exact P1.differentiableAt.comp 0 (hdiffT.comp 0 T.differentiableAt)
  let L : (ℝ × ℝ) → ℝ := fun p ↦ φ₁ 0 + fderiv ℝ φ₁ 0 p
  have ho := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hφ₁_diff.hasFDerivAt).bound zero_lt_one
  rw [Metric.eventually_nhds_iff] at ho
  obtain ⟨r, hr, hball⟩ := ho
  let δ : ℝ := min (1 / 2) (r / 4)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ12 : δ ≤ 1 / 2 := min_le_left _ _
  have hδr : 2 * δ < r := by
    have := min_le_right (1 / 2 : ℝ) (r / 4); linarith
  have hφ₁_L : ∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 ≤ 4 * δ ^ 2 →
      |φ₁ p - L p| ≤ √(p.1 ^ 2 + p.2 ^ 2) := fun p hp ↦ by
    have hnorm : ‖p‖ ≤ √(p.1 ^ 2 + p.2 ^ 2) := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff]
      exact ⟨by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg p.2]),
        by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg p.1])⟩
    have hp_lt : dist p 0 < r := by
      rw [dist_zero_right]
      have hsq : √(p.1 ^ 2 + p.2 ^ 2) ≤ 2 * δ := by
        rw [show 2 * δ = √(4 * δ ^ 2) by
          rw [show 4 * δ ^ 2 = (2 * δ) ^ 2 by ring, Real.sqrt_sq (by positivity)]]
        exact Real.sqrt_le_sqrt hp
      linarith
    have hb := hball hp_lt
    simp only [zero_add, Real.norm_eq_abs, one_mul, sub_sub] at hb
    exact hb.trans hnorm
  let C_outer : ℝ := ∫ p : ℝ × ℝ, √(p.1 ^ 2 + p.2 ^ 2) * |outerLap δ p| ∂boxMeas
  let C_inner : ℝ :=
    ∫ u in (-3 : ℝ)..3, ∫ v in (-3 : ℝ)..3, √(u ^ 2 + v ^ 2) * |lap2D innerW0 (u, v)|
  refine ⟨δ, hδ, hδ12, C_outer + C_inner, fun h hh h2h ↦ ?_⟩
  have hδh : h ≤ δ := by linarith
  have hδ1 : δ ≤ 1 := by linarith
  have hu := contDiff_testU hh hδh
  have hux := contDiff_dX hu; have huy := contDiff_dY hu
  have huxx := contDiff_dX hux; have huyy := contDiff_dY huy
  have hlap_cd := huxx.add huyy
  have hφ₁_cont : Continuous φ₁ := continuous_currentPhiR_plane
  have hL_cont : Continuous L :=
    continuous_const.add (fderiv ℝ φ₁ 0).continuous
  have hL_lin : ∀ x y : ℝ,
      L (x, y) = φ₁ 0 + x * fderiv ℝ φ₁ 0 (1, 0) + y * fderiv ℝ φ₁ 0 (0, 1) := fun x y ↦ by
    have hxy : (x, y) = x • ((1, 0) : ℝ × ℝ) + y • ((0, 1) : ℝ × ℝ) := by ext <;> simp
    dsimp [L]; rw [hxy, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  have hbd := testU_boundary_zero hh hδh hδ1
  have hL_zero : (∫ p : ℝ × ℝ, L p * lap2D (testU δ h) p ∂boxMeas) = 0 := by
    have hsp : (fun p : ℝ × ℝ ↦ L p * lap2D (testU δ h) p) =
        fun p ↦ L p * dX (dX (testU δ h)) p + L p * dY (dY (testU δ h)) p := by
      ext p; dsimp [lap2D]; ring
    rw [hsp, integral_add (f := fun p ↦ L p * dX (dX (testU δ h)) p)
      (g := fun p ↦ L p * dY (dY (testU δ h)) p)
      (integrable_boxMeas_of_continuous (hL_cont.mul huxx.continuous))
      (integrable_boxMeas_of_continuous (hL_cont.mul huyy.continuous))]
    have hIX : (∫ p : ℝ × ℝ, L p * dX (dX (testU δ h)) p ∂boxMeas) = 0 := by
      rw [integral_boxMeas_eq (f := fun p ↦ L p * dX (dX (testU δ h)) p)
          (hL_cont.mul huxx.continuous),
        integral_boxMeas_swap (f := fun p ↦ L p * dX (dX (testU δ h)) p)
          (hL_cont.mul huxx.continuous)]
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun y _ ↦ by
        rw [intervalIntegral.integral_congr (fun x _ ↦
          show L (x, y) * dX (dX (testU δ h)) (x, y) =
            ((φ₁ 0 + y * fderiv ℝ φ₁ 0 (0, 1)) + fderiv ℝ φ₁ 0 (1, 0) * x) *
              dX (dX (testU δ h)) (x, y) by rw [hL_lin x y]; ring)]
        exact ibp_1d_linear_zero_bd
          (hux.continuous.comp (continuous_id.prodMk continuous_const))
          (huxx.continuous.comp (continuous_id.prodMk continuous_const))
          (fun x ↦ hasDerivAt_dX (hu.differentiable (by simp)) x y)
          (fun x ↦ hasDerivAt_dX (hux.differentiable (by simp)) x y)
          ⟨(hbd.1 y).1, (hbd.1 y).2.1, (hbd.1 y).2.2.1, (hbd.1 y).2.2.2⟩
          (φ₁ 0 + y * fderiv ℝ φ₁ 0 (0, 1)) (fderiv ℝ φ₁ 0 (1, 0)),
        intervalIntegral.integral_zero]
    have hIY : (∫ p : ℝ × ℝ, L p * dY (dY (testU δ h)) p ∂boxMeas) = 0 := by
      rw [integral_boxMeas_eq (f := fun p ↦ L p * dY (dY (testU δ h)) p)
        (hL_cont.mul huyy.continuous)]
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun x _ ↦ by
        rw [intervalIntegral.integral_congr (fun y _ ↦
          show L (x, y) * dY (dY (testU δ h)) (x, y) =
            ((φ₁ 0 + x * fderiv ℝ φ₁ 0 (1, 0)) + fderiv ℝ φ₁ 0 (0, 1) * y) *
              dY (dY (testU δ h)) (x, y) by rw [hL_lin x y]; ring)]
        exact ibp_1d_linear_zero_bd
          (huy.continuous.comp (continuous_const.prodMk continuous_id))
          (huyy.continuous.comp (continuous_const.prodMk continuous_id))
          (fun y ↦ hasDerivAt_dY (hu.differentiable (by simp)) x y)
          (fun y ↦ hasDerivAt_dY (huy.differentiable (by simp)) x y)
          ⟨(hbd.2 x).1, (hbd.2 x).2.1, (hbd.2 x).2.2.1, (hbd.2 x).2.2.2.1⟩
          (φ₁ 0 + x * fderiv ℝ φ₁ 0 (1, 0)) (fderiv ℝ φ₁ 0 (0, 1)),
        intervalIntegral.integral_zero]
    rw [hIX, hIY, add_zero]
  have hsub_eq : (∫ x in (-Real.pi)..Real.pi, ∫ y in (-Real.pi)..Real.pi,
      φ₁ (x, y) * lap2D (testU δ h) (x, y)) =
      ∫ p : ℝ × ℝ, (φ₁ p - L p) * lap2D (testU δ h) p ∂boxMeas := by
    rw [← integral_boxMeas_eq (f := fun p : ℝ × ℝ ↦ φ₁ p * lap2D (testU δ h) p)
        (hφ₁_cont.mul hlap_cd.continuous)]
    rw [← sub_zero (∫ p : ℝ × ℝ, φ₁ p * lap2D (testU δ h) p ∂boxMeas)]
    conv_lhs => rhs; rw [← hL_zero]
    rw [← integral_sub (f := fun p ↦ φ₁ p * lap2D (testU δ h) p)
        (g := fun p ↦ L p * lap2D (testU δ h) p)
        (integrable_boxMeas_of_continuous (hφ₁_cont.mul hlap_cd.continuous))
        (integrable_boxMeas_of_continuous (hL_cont.mul hlap_cd.continuous))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by ring)
  have hpt : ∀ p : ℝ × ℝ, |(φ₁ p - L p) * lap2D (testU δ h) p| ≤
      √(p.1 ^ 2 + p.2 ^ 2) * |outerLap δ p| +
        √(p.1 ^ 2 + p.2 ^ 2) * (h⁻¹ ^ 3 * |lap2D innerW0 (h⁻¹ • p)|) := fun p ↦ by
    by_cases hp4 : p.1 ^ 2 + p.2 ^ 2 ≤ 4 * δ ^ 2
    · rw [abs_mul]
      calc |φ₁ p - L p| * |lap2D (testU δ h) p|
          ≤ √(p.1 ^ 2 + p.2 ^ 2) * |lap2D (testU δ h) p| :=
            mul_le_mul_of_nonneg_right (hφ₁_L p hp4) (abs_nonneg _)
        _ ≤ √(p.1 ^ 2 + p.2 ^ 2) * (|outerLap δ p| + h⁻¹ ^ 3 * |lap2D innerW0 (h⁻¹ • p)|) :=
            mul_le_mul_of_nonneg_left (lap2D_testU_abs_le hh h2h p) (Real.sqrt_nonneg _)
        _ = _ := by ring
    · rw [(lap2D_mix2D_testU_zero_of_gt hh hδh (not_le.mp hp4)).1, mul_zero, abs_zero]
      exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by positivity) (abs_nonneg _)))
  have h1_cont : Continuous fun p : ℝ × ℝ ↦ √(p.1 ^ 2 + p.2 ^ 2) * |outerLap δ p| :=
    (((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt).mul
      (continuous_outerLap hδ).abs
  have hlap_w0_cont : Continuous (lap2D innerW0) :=
    ((contDiff_dX (contDiff_dX contDiff_innerW0)).add
      (contDiff_dY (contDiff_dY contDiff_innerW0))).continuous
  have h2_cont : Continuous fun p : ℝ × ℝ ↦
      √(p.1 ^ 2 + p.2 ^ 2) * (h⁻¹ ^ 3 * |lap2D innerW0 (h⁻¹ • p)|) :=
    (((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt).mul
      (continuous_const.mul
        (hlap_w0_cont.comp ((continuous_const (y := h⁻¹)).smul continuous_id)).abs)
  calc ∫ x in (-Real.pi)..Real.pi, ∫ y in (-Real.pi)..Real.pi,
        currentPhiR bPer counterA ![x, y, 0] 1 * lap2D (testU δ h) (x, y)
      = ∫ p : ℝ × ℝ, (φ₁ p - L p) * lap2D (testU δ h) p ∂boxMeas := hsub_eq
    _ ≤ ∫ p : ℝ × ℝ, |(φ₁ p - L p) * lap2D (testU δ h) p| ∂boxMeas :=
        integral_mono (integrable_boxMeas_of_continuous
          ((hφ₁_cont.sub hL_cont).mul hlap_cd.continuous))
          (integrable_boxMeas_of_continuous
            ((hφ₁_cont.sub hL_cont).mul hlap_cd.continuous)).abs
          fun p ↦ le_abs_self _
    _ ≤ ∫ p : ℝ × ℝ, (√(p.1 ^ 2 + p.2 ^ 2) * |outerLap δ p| +
          √(p.1 ^ 2 + p.2 ^ 2) * (h⁻¹ ^ 3 * |lap2D innerW0 (h⁻¹ • p)|)) ∂boxMeas :=
        integral_mono (integrable_boxMeas_of_continuous
          ((hφ₁_cont.sub hL_cont).mul hlap_cd.continuous)).abs
          (integrable_boxMeas_of_continuous (h1_cont.add h2_cont)) hpt
    _ = C_outer + C_inner := by
        rw [integral_add (integrable_boxMeas_of_continuous h1_cont)
          (integrable_boxMeas_of_continuous h2_cont), innerW0_scale_integral_eq hh hδ12 h2h]

private lemma intervalIntegral_ge_subbox_of_nonneg {g : ℝ → ℝ} (hg : Continuous g)
    (hg0 : ∀ t, 0 ≤ g t) {a b c : ℝ} (ha : -Real.pi ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi)
    (hgc : ∀ t ∈ Set.Icc a b, c ≤ g t) : c * (b - a) ≤ ∫ t in (-Real.pi)..Real.pi, g t := by
  have hi : ∀ u v, IntervalIntegrable g volume u v := fun u v ↦ hg.intervalIntegrable u v
  have h1 : 0 ≤ ∫ t in (-Real.pi)..a, g t :=
    intervalIntegral.integral_nonneg ha fun t _ ↦ hg0 t
  have h2 : 0 ≤ ∫ t in b..Real.pi, g t :=
    intervalIntegral.integral_nonneg hb fun t _ ↦ hg0 t
  have h3 : c * (b - a) ≤ ∫ t in a..b, g t := by
    have hle := intervalIntegral.integral_mono_on hab intervalIntegrable_const (hi a b) hgc
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hle
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-Real.pi) a) (hi a Real.pi),
    ← intervalIntegral.integral_add_adjacent_intervals (hi a b) (hi b Real.pi)]
  linarith

private lemma mix2D_kernelV_ge_on_box {k : ℕ} {x y : ℝ} (hx1 : 3 * dyadRho k ≤ x)
    (hx2 : x ≤ 4 * dyadRho k) (hy1 : (1 / 2) * dyadRho k ≤ y) (hy2 : y ≤ dyadRho k) :
    (26 / 4913 : ℝ) * (dyadRho k)⁻¹ ^ 3 ≤ mix2D kernelV (x, y) := by
  have hρ := dyadRho_pos k
  have hp0 : (x, y) ≠ 0 := fun hz ↦ by
    have := congr_arg Prod.fst hz; dsimp at this; linarith
  rw [mix2D_kernelV hp0]
  have hnum : 26 * dyadRho k ^ 3 ≤ 2 * y * (3 * x ^ 2 - y ^ 2) := by
    have h3xy : 26 * dyadRho k ^ 2 ≤ 3 * x ^ 2 - y ^ 2 := by nlinarith
    have hy2' : dyadRho k ≤ 2 * y := by linarith
    nlinarith
  have hden_pos : 0 < (x ^ 2 + y ^ 2) ^ 3 := pow_pos (sq_add_sq_pos_of_ne_zero hp0) 3
  have hden_le : (x ^ 2 + y ^ 2) ^ 3 ≤ 4913 * dyadRho k ^ 6 := by
    have hr : x ^ 2 + y ^ 2 ≤ 17 * dyadRho k ^ 2 := by nlinarith
    have hhr : (x ^ 2 + y ^ 2) ^ 3 ≤ (17 * dyadRho k ^ 2) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hr 3
    linarith [show (17 * dyadRho k ^ 2) ^ 3 = 4913 * dyadRho k ^ 6 by ring]
  have hpos_num : 0 ≤ 2 * y * (3 * x ^ 2 - y ^ 2) :=
    le_trans (by positivity) hnum
  calc (26 / 4913 : ℝ) * (dyadRho k)⁻¹ ^ 3
      = (26 * dyadRho k ^ 3) / (4913 * dyadRho k ^ 6) := by field_simp [hρ.ne']
    _ ≤ (2 * y * (3 * x ^ 2 - y ^ 2)) / (x ^ 2 + y ^ 2) ^ 3 :=
        div_le_div₀ hpos_num hnum hden_pos hden_le

private lemma integral_finset_sum_boxMeas (s : Finset ℕ) {f : ℕ → ℝ × ℝ → ℝ}
    (hf : ∀ k ∈ s, Continuous (f k)) :
    Integrable (fun p : ℝ × ℝ ↦ ∑ k ∈ s, f k p) boxMeas ∧
      (∫ p : ℝ × ℝ, ∑ k ∈ s, f k p ∂boxMeas) = ∑ k ∈ s, ∫ p : ℝ × ℝ, f k p ∂boxMeas := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | @insert a s ha ih =>
    have hih := ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    have ha_int : Integrable (f a) boxMeas :=
      integrable_boxMeas_of_continuous (hf a (Finset.mem_insert_self _ _))
    refine ⟨?_, ?_⟩
    · simp only [Finset.sum_insert ha]; exact ha_int.add hih.1
    · simp only [Finset.sum_insert ha]
      rw [integral_add ha_int hih.1, hih.2]

private lemma genG0_mix2D_lower_bound {δ : ℝ} (hδ : 0 < δ) (hδ12 : δ ≤ 1 / 2) :
    ∃ k₀ : ℕ, ∃ C_low : ℝ, ∀ N : ℕ, k₀ ≤ N →
      0 < 6 * dyadRho (N + 1) ∧ 2 * (6 * dyadRho (N + 1)) < δ ∧
        C_low + (13 / 19652 : ℝ) * ∑ k ∈ Finset.Ico k₀ (N + 1), (1 / (k + 1 : ℝ)) ≤
          ∫ x in (-Real.pi)..Real.pi, ∫ y in (-Real.pi)..Real.pi,
            genG0 x y * mix2D (testU δ (6 * dyadRho (N + 1))) (x, y) := by
  obtain ⟨k₀, hk₀⟩ := (Metric.tendsto_atTop.mp tendsto_dyadRho) (δ / 5) (by positivity)
  have hk₀_lt : dyadRho k₀ < δ / 5 := by
    have h := hk₀ k₀ le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_pos (dyadRho_pos k₀)] at h
  let C_low : ℝ := ∑ k ∈ Finset.range k₀,
    ∫ p : ℝ × ℝ, ((k + 1 : ℝ)⁻¹) * blockB k p.1 p.2 * mix2D (outerTest δ) p ∂boxMeas
  refine ⟨k₀, C_low, fun N hN ↦ ?_⟩
  let h : ℝ := 6 * dyadRho (N + 1)
  have hh : 0 < h := mul_pos (by norm_num) (dyadRho_pos (N + 1))
  have h2h : 2 * h < δ := by
    have hle : dyadRho N ≤ dyadRho k₀ := dyadRho_strictAnti.antitone hN
    have hsucc : dyadRho (N + 1) = (16 : ℝ)⁻¹ * dyadRho N := dyadRho_succ N
    dsimp [h]; linarith
  have hδh : h ≤ δ := by linarith
  refine ⟨hh, h2h, ?_⟩
  have hu := contDiff_testU hh hδh
  have hmix_cd := contDiff_dY (contDiff_dX hu)
  have hG_cont : Continuous fun p : ℝ × ℝ ↦ genG0 p.1 p.2 * mix2D (testU δ h) p :=
    contDiff_genG0.continuous.mul hmix_cd.continuous
  have hterm_cont : ∀ k : ℕ, Continuous fun p : ℝ × ℝ ↦
      ((k + 1 : ℝ)⁻¹) * blockB k p.1 p.2 * mix2D (testU δ h) p := fun k ↦
    (continuous_const.mul (contDiff_blockB k).continuous).mul hmix_cd.continuous
  have h4h_le : ∀ k ≤ N, 4 * h ^ 2 < 9 * dyadRho k ^ 2 := fun k hk ↦ by
    have hle : dyadRho N ≤ dyadRho k := dyadRho_strictAnti.antitone hk
    have hsucc : dyadRho (N + 1) = (16 : ℝ)⁻¹ * dyadRho N := dyadRho_succ N
    have hρk := dyadRho_pos k
    have hN1_le : dyadRho (N + 1) ≤ (16 : ℝ)⁻¹ * dyadRho k := by linarith
    have hsq : dyadRho (N + 1) ^ 2 ≤ ((16 : ℝ)⁻¹ * dyadRho k) ^ 2 :=
      sq_le_sq' (by linarith [dyadRho_pos (N + 1)]) hN1_le
    dsimp [h]; nlinarith [sq_pos_of_pos hρk]
  have hpt_eq : ∀ p : ℝ × ℝ, genG0 p.1 p.2 * mix2D (testU δ h) p =
      ∑ k ∈ Finset.range (N + 1), ((k + 1 : ℝ)⁻¹) * blockB k p.1 p.2 * mix2D (testU δ h) p :=
    fun p ↦ by
    by_cases hp : p.1 ^ 2 + p.2 ^ 2 < h ^ 2
    · rw [(lap2D_mix2D_testU_zero_of_lt hh hδh hp).2]; simp
    · have hge : h ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := not_lt.mp hp
      by_cases hex : ∃ k : ℕ, p ∈ blockBox k
      · obtain ⟨k, hpk⟩ := hex
        have hg_eq := genG0_eq_of_mem_blockBox hpk
        have hj0 : ∀ j : ℕ, j ≠ k → blockB j p.1 p.2 = 0 := fun j hj ↦ by
          by_contra hne
          exact absurd hpk (Set.disjoint_left.mp (blockBox_disjoint hj)
            (mem_blockBox_of_blockB_ne_zero hne))
        by_cases hkN : k ∈ Finset.range (N + 1)
        · rw [hg_eq, ← Finset.sum_mul, Finset.sum_eq_single k
            (fun j _ hj ↦ by simp [hj0 j hj]) (fun hmem ↦ absurd hkN hmem)]
        · rw [Finset.mem_range, not_lt] at hkN
          have hbk0 : blockB k p.1 p.2 = 0 := by
            by_contra hne
            have hm := mem_Ioo_of_blockB_ne_zero hne
            have hle_rho : dyadRho k ≤ dyadRho (N + 1) := dyadRho_strictAnti.antitone hkN
            have hρk := dyadRho_pos k
            have hp_le : p.1 ^ 2 + p.2 ^ 2 ≤ 17 * dyadRho k ^ 2 := by
              nlinarith [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2]
            have hsq : dyadRho k ^ 2 ≤ dyadRho (N + 1) ^ 2 := sq_le_sq' (by linarith) hle_rho
            have : h ^ 2 = 36 * dyadRho (N + 1) ^ 2 := by dsimp [h]; ring
            linarith [sq_pos_of_pos (dyadRho_pos (N + 1))]
          have hsum0 : ∑ j ∈ Finset.range (N + 1),
              ((j + 1 : ℝ)⁻¹) * blockB j p.1 p.2 * mix2D (testU δ h) p = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              have hne : j ≠ k := by rw [Finset.mem_range] at hj; omega
              simp [hj0 j hne]
          rw [hg_eq, hbk0, mul_zero, zero_mul, hsum0]
      · push Not at hex
        have hg0 := genG0_eq_zero_of_forall_not_mem hex
        have hj0 : ∀ j : ℕ, blockB j p.1 p.2 = 0 := fun j ↦ by
          by_contra hne; exact hex j (mem_blockBox_of_blockB_ne_zero hne)
        simp [hg0, hj0]
  rw [← integral_boxMeas_eq hG_cont, show (fun p : ℝ × ℝ ↦ genG0 p.1 p.2 * mix2D (testU δ h) p) =
      fun p ↦ ∑ k ∈ Finset.range (N + 1),
        ((k + 1 : ℝ)⁻¹) * blockB k p.1 p.2 * mix2D (testU δ h) p from funext hpt_eq,
    (integral_finset_sum_boxMeas _ fun k _ ↦ hterm_cont k).2,
    ← Finset.sum_range_add_sum_Ico _ (by omega : k₀ ≤ N + 1)]
  have hlow_eq : ∑ k ∈ Finset.range k₀, ∫ p : ℝ × ℝ,
      ((k + 1 : ℝ)⁻¹) * blockB k p.1 p.2 * mix2D (testU δ h) p ∂boxMeas = C_low := by
    dsimp only [C_low]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkN : k ≤ N := by rw [Finset.mem_range] at hk; omega
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    by_cases hbp : blockB k p.1 p.2 = 0
    · simp [hbp]
    · have hm := mem_Ioo_of_blockB_ne_zero hbp
      have hp4 : 4 * h ^ 2 < p.1 ^ 2 + p.2 ^ 2 := by
        have hρk := dyadRho_pos k
        have h9 : 9 * dyadRho k ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := by nlinarith [hm.1, hm.2.2.1]
        linarith [h4h_le k hkN]
      exact congr_arg (((k + 1 : ℝ)⁻¹ * blockB k p.1 p.2) * ·)
        (lap2D_mix2D_testU_eq_outerTest hh hp4).2
  have hmid_ge : ∀ k ∈ Finset.Ico k₀ (N + 1),
      (13 / 19652 : ℝ) * (1 / (k + 1 : ℝ)) ≤ ∫ p : ℝ × ℝ,
        ((k + 1 : ℝ)⁻¹) * blockB k p.1 p.2 * mix2D (testU δ h) p ∂boxMeas := fun k hk ↦ by
    rw [Finset.mem_Ico] at hk
    have hkN : k ≤ N := by omega
    have hρk := dyadRho_pos k
    have hρ16 : dyadRho k ≤ 1 / 16 := by
      simpa [one_div] using dyadRho_le_one_sixteenth k
    have hδ_box : ∀ p : ℝ × ℝ, 3 * dyadRho k ≤ p.1 → p.1 ≤ 4 * dyadRho k →
        (1 / 2) * dyadRho k ≤ p.2 → p.2 ≤ dyadRho k →
        4 * h ^ 2 < p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 < δ ^ 2 := fun p hx1 hx2 hy1 hy2 ↦ by
      have h9 : 9 * dyadRho k ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := by nlinarith
      have h17 : p.1 ^ 2 + p.2 ^ 2 ≤ 17 * dyadRho k ^ 2 := by nlinarith
      have hle_k0 : dyadRho k ≤ dyadRho k₀ := dyadRho_strictAnti.antitone hk.1
      have hsqk : dyadRho k ^ 2 ≤ dyadRho k₀ ^ 2 := sq_le_sq' (by linarith) hle_k0
      have h17k0 : 17 * dyadRho k₀ ^ 2 < δ ^ 2 := by nlinarith [hk₀_lt, dyadRho_pos k₀]
      exact ⟨by linarith [h4h_le k hkN], by linarith⟩
    let f : ℝ × ℝ → ℝ := fun p ↦ ((k + 1 : ℝ)⁻¹) * blockB k p.1 p.2 * mix2D (testU δ h) p
    have hf_nn : ∀ p : ℝ × ℝ, 0 ≤ f p := fun p ↦ by
      by_cases hbp : blockB k p.1 p.2 = 0
      · simp [f, hbp]
      · have hm := mem_Ioo_of_blockB_ne_zero hbp
        have hdb := hδ_box p hm.1.le hm.2.1.le hm.2.2.1.le hm.2.2.2.le
        have hmv := (lap2D_mix2D_testU_eq_kernelV hh hδ hdb.1 hdb.2).2
        have hge0 : 0 ≤ mix2D kernelV p := le_trans (by positivity)
          (mix2D_kernelV_ge_on_box hm.1.le hm.2.1.le hm.2.2.1.le hm.2.2.2.le)
        dsimp [f]; rw [hmv]
        exact mul_nonneg (mul_nonneg (by positivity) (blockB_nonneg k p.1 p.2)) hge0
    have hpi3 := Real.pi_gt_three
    let a₁ : ℝ := 13 / 4 * dyadRho k
    let b₁ : ℝ := 15 / 4 * dyadRho k
    let a₂ : ℝ := 5 / 8 * dyadRho k
    let b₂ : ℝ := 7 / 8 * dyadRho k
    have ha₁ : -Real.pi ≤ a₁ := by dsimp [a₁]; linarith
    have hab₁ : a₁ ≤ b₁ := by dsimp [a₁, b₁]; linarith
    have hb₁ : b₁ ≤ Real.pi := by dsimp [b₁]; linarith
    have ha₂ : -Real.pi ≤ a₂ := by dsimp [a₂]; linarith
    have hab₂ : a₂ ≤ b₂ := by dsimp [a₂, b₂]; linarith
    have hb₂ : b₂ ≤ Real.pi := by dsimp [b₂]; linarith
    let c₀ : ℝ := (k + 1 : ℝ)⁻¹ * dyadRho k * ((26 / 4913 : ℝ) * (dyadRho k)⁻¹ ^ 3)
    have hy_sub : ∀ x ∈ Set.Icc a₁ b₁, c₀ * (b₂ - a₂) ≤ ∫ y in (-Real.pi)..Real.pi, f (x, y) :=
      fun x hx ↦ intervalIntegral_ge_subbox_of_nonneg
        ((hterm_cont k).comp (continuous_const.prodMk continuous_id))
        (fun y ↦ hf_nn (x, y)) ha₂ hab₂ hb₂ fun y hy ↦ by
          have hx1 : 3 * dyadRho k ≤ x := by dsimp [a₁] at hx; linarith [hx.1]
          have hx2 : x ≤ 4 * dyadRho k := by dsimp [b₁] at hx; linarith [hx.2]
          have hy1 : (1 / 2) * dyadRho k ≤ y := by dsimp [a₂] at hy; linarith [hy.1]
          have hy2 : y ≤ dyadRho k := by dsimp [b₂] at hy; linarith [hy.2]
          have hdb := hδ_box (x, y) hx1 hx2 hy1 hy2
          have hmv := (lap2D_mix2D_testU_eq_kernelV hh hδ hdb.1 hdb.2).2
          have hbb := blockB_eq_dyadRho_of_mem hx hy
          have hge := mix2D_kernelV_ge_on_box hx1 hx2 hy1 hy2
          dsimp [f, c₀]; rw [hmv, hbb]
          exact mul_le_mul_of_nonneg_left hge (by positivity)
    have houter_cont : Continuous fun x : ℝ ↦ ∫ y in (-Real.pi)..Real.pi, f (x, y) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hterm_cont k) _ _
    have hx_sub := intervalIntegral_ge_subbox_of_nonneg houter_cont
      (fun x ↦ intervalIntegral.integral_nonneg neg_pi_lt_pi.le fun y _ ↦ hf_nn (x, y))
      ha₁ hab₁ hb₁ hy_sub
    rw [integral_boxMeas_eq (hterm_cont k)]
    refine le_trans ?_ hx_sub
    have hcalc : c₀ * (b₂ - a₂) * (b₁ - a₁) = (13 / 19652 : ℝ) * (1 / (k + 1 : ℝ)) := by
      dsimp [c₀, a₁, b₁, a₂, b₂]; field_simp [hρk.ne']; ring
    exact hcalc.ge
  rw [hlow_eq]
  have hsum_ge := Finset.sum_le_sum hmid_ge
  rw [← Finset.mul_sum] at hsum_ge
  linarith

private lemma currentPhiR_not_differentiableAt :
    ¬ DifferentiableAt ℝ (currentPhiR bPer counterA) 0 := by
  intro hdiff
  obtain ⟨δ, hδ, hδ12, M, hM⟩ := exists_delta_and_upper_bound hdiff
  obtain ⟨k₀, C_low, hlow⟩ := genG0_mix2D_lower_bound hδ hδ12
  have hbound : ∀ N : ℕ, k₀ ≤ N →
      ∑ k ∈ Finset.Ico k₀ (N + 1), (1 / (k + 1 : ℝ)) ≤ (M - C_low) * (19652 / 13) := by
    intro N hN
    let h : ℝ := 6 * dyadRho (N + 1)
    obtain ⟨hh, h2h, hge⟩ := hlow N hN
    have hδh : h ≤ δ := by linarith
    have hδ1 : δ ≤ 1 := by linarith
    have hup := hM h hh h2h
    rw [phi_lap2D_eq_genG0_mix2D hh hδh hδ1] at hup
    linarith
  let B : ℝ := (∑ k ∈ Finset.range k₀, (1 / (k + 1 : ℝ))) + (M - C_low) * (19652 / 13)
  have hev := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop B).and
    (Filter.eventually_ge_atTop (k₀ + 1))
  obtain ⟨m, hmB, hmk⟩ := hev.exists
  obtain ⟨N, rfl⟩ : ∃ N : ℕ, m = N + 1 := ⟨m - 1, by omega⟩
  have hN : k₀ ≤ N := by omega
  have hsplit : ∑ i ∈ Finset.range (N + 1), (1 / (i + 1 : ℝ)) =
      (∑ i ∈ Finset.range k₀, (1 / (i + 1 : ℝ))) +
        ∑ k ∈ Finset.Ico k₀ (N + 1), (1 / (k + 1 : ℝ)) :=
    (Finset.sum_range_add_sum_Ico _ (by omega : k₀ ≤ N + 1)).symm
  have hb := hbound N hN
  dsimp only [B] at hmB
  linarith

/-- Existence of a `2π`-periodic $C^1$ generator current `Jg` with absolutely summable Fourier
coefficients `a` whose longitudinal component `currentPhiR b a` fails to be differentiable at
`0`. -/
theorem currentPhiR_not_differentiableAt_of_contDiff_one :
    ∃ (b : Vec3R) (a : (Fin 3 → ℤ) → Vec3C) (Jg : Vec3R → Vec3R),
      (∀ i, 0 < b i) ∧
      (∀ i x, Jg (x + b i • stdBasisR i) = Jg x) ∧
      ContDiff ℝ 1 Jg ∧
      (Summable fun m ↦ ‖a m‖) ∧
      (∀ x, (∑' m, modePlaneWave (latticeWaveVec b m) x • a m) = realToComplexVec (Jg x)) ∧
      ¬ DifferentiableAt ℝ (currentPhiR b a) 0 :=
  ⟨bPer, counterA, counterJg, hbPer, counterJg_periodic, contDiff_counterJg,
    summable_norm_counterA, fourier_counterA_eq, currentPhiR_not_differentiableAt⟩

/-- Counterexample refuting the literal statement of Theorem `\ref{theorem-main-3}`
(`MAXWELL_CloseFormSolution_vacuum.tex:568--587`, `arXiv:2602.19191v2`) under $C^1$ and $\ell^1$
assumptions alone. -/
theorem theorem_main_3_counterexample :
    ∃ (b : Vec3R) (a : (Fin 3 → ℤ) → Vec3C) (Jg H₀ E₀ : Vec3R → Vec3R)
      (V U : ℝ → Vec3R → Vec3R),
      (∀ i, 0 < b i) ∧
      (∀ i x, Jg (x + b i • stdBasisR i) = Jg x) ∧
      ContDiff ℝ 1 Jg ∧
      (Summable fun m ↦ ‖a m‖) ∧
      (∀ x, (∑' m, modePlaneWave (latticeWaveVec b m) x • a m) = realToComplexVec (Jg x)) ∧
      IsRealMaxwellSolution 1 1 V U (fun x ↦ H₀ x - currentPsiR b a x) E₀ ∧
      ¬ IsRealMaxwellSolutionWithCurrent 1 1 (fun _ ↦ Jg)
        (fun t x ↦ V t x + currentPsiR b a x)
        (fun t x ↦ U t x - t • currentPhiR b a x) H₀ E₀ := by
  obtain ⟨b, a, Jg, hb, hper, hcd, ha, hJg, hnotdiff⟩ :=
    currentPhiR_not_differentiableAt_of_contDiff_one
  let H₀ : Vec3R → Vec3R := currentPsiR b a
  let E₀ : Vec3R → Vec3R := 0
  let V : ℝ → Vec3R → Vec3R := 0
  let U : ℝ → Vec3R → Vec3R := 0
  have hzero : IsRealMaxwellSolution 1 1 V U (fun x ↦ H₀ x - currentPsiR b a x) E₀ := by
    rw [isRealMaxwellSolution_def]
    refine ⟨fun _ _ ↦ differentiableAt_const _, fun _ _ ↦ differentiableAt_const _,
      fun _ _ ↦ differentiableAt_const _, fun _ _ ↦ differentiableAt_const _,
      fun t x ↦ ?_, fun t x ↦ ?_, fun x ↦ ?_, fun x ↦ rfl⟩
    · have hcurl : realCurl3D (U t) x = 0 := by ext i; simp [U, realCurl3D_def]
      simp [V, timeDerivR_def, hcurl]
    · have hcurl : realCurl3D (V t) x = 0 := by ext i; simp [V, realCurl3D_def]
      simp [U, timeDerivR_def, hcurl]
    · simp [V, H₀]
  refine ⟨b, a, Jg, H₀, E₀, V, U, hb, hper, hcd, ha, hJg, hzero, fun hsol ↦ ?_⟩
  obtain ⟨_, hE_sp, _⟩ := (isRealMaxwellSolutionWithCurrent_def _ _ _ _ _ _ _).mp hsol
  have h1 := hE_sp 1 0
  have heq : (fun x ↦ U 1 x - (1 : ℝ) • currentPhiR b a x) = fun x ↦ -currentPhiR b a x := by
    ext x; simp [U]
  rw [heq] at h1
  exact hnotdiff (by simpa using h1.neg)

end Papers.arxiv_2602_19191
