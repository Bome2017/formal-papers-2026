module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Boumediene Hamzi, Houman Owhadi, Umesh Vaidya, "Kernel Methods for Some Transport Equations with
Application to Learning Kernels for the Approximation of Koopman Eigenfunctions: A Unified Approach
via Variational Methods, Green's Functions and the Method of Characteristics", arXiv:2603.06872
(2026-03-06, v1), https://arxiv.org/abs/2603.06872v1. Original paper copyright (c) 2026 Boumediene
Hamzi, Houman Owhadi, Umesh Vaidya, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
proofs, and formalization notes translated into Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2603_06872.KernelGallery
public import Papers.arxiv_2603_06872.KoopmanLinearization
public import Papers.arxiv_2603_06872.LionsVariational

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Boundary-Regularized Lions Formulations, Concrete `C¹`-RKHS Operators, and 1D Cubic Benchmark

Formalization under standard Lean axioms of concrete differential Koopman-residual and boundary
penalty operators on scalar RKHSs, boundary-regularized and anchored Lions variational problems,
a hyperbolic nullspace counterexample in `Linear1DRKHS`, and the 1D singular-kernel cubic benchmark
from Section 4.1 of `arXiv:2603.06872v1` (in `namespace Papers.arxiv_2603_06872`).

## Main declarations & source correspondence (`main_koopman.tex`, Section 4.1)

* Lines 846–896: `c1RkhsTransportCLM`, `norm_c1RkhsTransportCLM_sq`,
  `lionsObjective_c1RkhsTransportCLM_eq`, `Linear1DRKHS`,
  `linearRKHS_hyperbolic_nullspace_counterexample`.
* Lines 919–986: `rkhsRestrictionToLpCLM`, `norm_rkhsRestrictionToLpCLM_sq`,
  `boundaryLionsObjective`, `boundaryLionsOp`, `boundaryLionsMinimizer`,
  `existsUnique_isMinOn_boundaryLionsObjective`, `boundaryLionsMinimizer_normal_eq`,
  `boundaryLionsObjective_min_mono_muPen`, `anchoredBoundaryLionsObjective`,
  `anchoredBoundaryLionsMinimizer`, `anchoredBoundaryLionsMinimizer_properties`,
  `anchoredBoundaryLionsObjective_min_mono_muPen`, `existsUnique_isMinOn_c1Rkhs_boundaryLions`.
* Lines 987–1044: `cubicDomain`, `cubicCoreDomain`, `CubicInteriorDomain`, `cubicBenchKernel`,
  `CubicBenchRKHS`, `cubicSingMode`, `cubicExtend`, `cubicKoopmanResidualCLM`,
  `cubicBoundaryLayerCLM`, `cubicBoundaryTraceCLM`, `cubicDerivZeroCLM`,
  `cubic_boundaryLions_benchmark`.

## Formalization Notes

* `main_koopman.tex`, Section 4.1 (lines 851 & 894,
  `arXiv:2603.06872v1`): line 894 asserts that when `Df(0)` has no eigenvalues on `iℝ`, `f · ∇ - λ`
  has trivial nullspace in `H_k`, while line 851 assumes all eigenfunctions for `λ` lie in `H_k`.
  On `Ω = (-1/2, 1/2)` with `f = id` (`Df(0) = 1 ∉ iℝ`) and `λ = 1` in `Linear1DRKHS`, all
  differentiable eigenfunctions lie in `Linear1DRKHS` and `φ(x) = x ≠ 0` lies in `ker L`
  (`linearRKHS_hyperbolic_nullspace_counterexample`); unique minimization still holds for `η > 0`.
-/

public section
noncomputable section
namespace Papers.arxiv_2603_06872
open ContinuousLinearMap Filter InnerProductSpace MeasureTheory RKHS Set
open scoped BigOperators ContDiff InnerProductSpace Topology

/-! ### 1. Concrete `C¹`-RKHS Differential Residual and Boundary Restriction `L²` Operators -/

section C1RKHSBridge
private lemma norm_sq_eq_integral_sq_of_ae_eq {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (u : Lp ℝ 2 ν) {g : X → ℝ} (h : (u : X → ℝ) =ᵐ[ν] g) : ‖u‖ ^ 2 = ∫ x, (g x) ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (h.mono fun x hx ↦ by
    dsimp only; rw [hx, RCLike.inner_apply, conj_trivial, sq])
private lemma integrable_sq_of_ae_eq {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (u : Lp ℝ 2 ν) {g : X → ℝ} (h : (u : X → ℝ) =ᵐ[ν] g) : Integrable (fun x ↦ (g x) ^ 2) ν :=
  (L2.integrable_inner (𝕜 := ℝ) u u).congr (h.mono fun x hx ↦ by
    dsimp only; rw [hx, RCLike.inner_apply, conj_trivial, sq])

private def mkBoundedLpCLM {X H : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (T : H →ₗ[ℝ] (X → ℝ))
    (hmeas : ∀ φ : H, AEStronglyMeasurable (T φ) ν) {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ φ : H, ∀ᵐ x ∂ν, ‖T φ x‖ ≤ C * ‖φ‖) : H →L[ℝ] Lp ℝ 2 ν :=
  let hmem : ∀ φ : H, MemLp (T φ) 2 ν := fun φ ↦ MemLp.of_bound (hmeas φ) (C * ‖φ‖) (hbdd φ)
  LinearMap.mkContinuous
    { toFun := fun φ ↦ (hmem φ).toLp (T φ)
      map_add' := fun φ ψ ↦ (((hmem (φ + ψ)).toLp_eq_toLp_iff ((hmem φ).add (hmem ψ))).mpr
        (EventuallyEq.of_eq (map_add T φ ψ))).trans (MemLp.toLp_add (hmem φ) (hmem ψ))
      map_smul' := fun c φ ↦ by
        rw [RingHom.id_apply]; exact (((hmem (c • φ)).toLp_eq_toLp_iff ((hmem φ).const_smul c)).mpr
          (EventuallyEq.of_eq (map_smul T c φ))).trans (MemLp.toLp_const_smul c (hmem φ)) }
    (Real.sqrt (ν.real Set.univ) * C) fun φ ↦ by
      set u : Lp ℝ 2 ν := (hmem φ).toLp (T φ)
      have hae : (u : X → ℝ) =ᵐ[ν] T φ := (hmem φ).coeFn_toLp
      have hsq_eq := norm_sq_eq_integral_sq_of_ae_eq u hae
      have hdom : ∀ᵐ x ∂ν, (T φ x) ^ 2 ≤ (C * ‖φ‖) ^ 2 := (hbdd φ).mono fun x hx ↦ by
        rw [Real.norm_eq_abs] at hx
        exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hx 2)
      have hint_le := integral_mono_ae (integrable_sq_of_ae_eq u hae) (integrable_const _) hdom
      have hconst : (∫ _ : X, (C * ‖φ‖) ^ 2 ∂ν) = (Real.sqrt (ν.real Set.univ) * C * ‖φ‖) ^ 2 := by
        rw [integral_const, smul_eq_mul, show (Real.sqrt (ν.real Set.univ) * C * ‖φ‖) ^ 2 =
          Real.sqrt (ν.real Set.univ) ^ 2 * (C * ‖φ‖) ^ 2 by ring, Real.sq_sqrt measureReal_nonneg]
      change ‖u‖ ≤ Real.sqrt (ν.real Set.univ) * C * ‖φ‖
      rw [← Real.sqrt_sq (norm_nonneg u),
        ← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (ν.real Set.univ) * C * ‖φ‖)]
      exact Real.sqrt_le_sqrt (by linarith)
private lemma mkBoundedLpCLM_ae_eq {X H : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsFiniteMeasure ν] [NormedAddCommGroup H] [NormedSpace ℝ H] (T : H →ₗ[ℝ] (X → ℝ))
    (hmeas : ∀ φ : H, AEStronglyMeasurable (T φ) ν) {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ φ : H, ∀ᵐ x ∂ν, ‖T φ x‖ ≤ C * ‖φ‖) (φ : H) :
    (mkBoundedLpCLM T hmeas hC hbdd φ : X → ℝ) =ᵐ[ν] T φ :=
  (MemLp.of_bound (hmeas φ) (C * ‖φ‖) (hbdd φ)).coeFn_toLp
private lemma rkhs_abs_apply_le {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] (φ : H) (x : X) : |φ x| ≤ ‖kerFun H x 1‖ * ‖φ‖ := by
  have heq : φ x = ⟪kerFun H x 1, φ⟫_ℝ := by
    rw [kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one]
  exact heq ▸ abs_real_inner_le_norm (kerFun H x 1) φ

section RestrictionCLM
variable {X H : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
  (hmeas : ∀ φ : H, AEStronglyMeasurable (⇑φ) ν)
  (hbdd : ∃ κ : ℝ, 0 ≤ κ ∧ ∀ᵐ x ∂ν, ‖kerFun H x 1‖ ≤ κ)
/-- Bounded restriction operator `H →L[ℝ] Lp ℝ 2 ν` on a scalar RKHS `H` under finite `ν`. -/
def rkhsRestrictionToLpCLM : H →L[ℝ] Lp ℝ 2 ν :=
  mkBoundedLpCLM (RKHS.coeCLM ℝ).toLinearMap hmeas hbdd.choose_spec.1 fun φ ↦
    hbdd.choose_spec.2.mono fun x hx ↦ by
      change ‖φ x‖ ≤ hbdd.choose * ‖φ‖; rw [Real.norm_eq_abs]
      exact (rkhs_abs_apply_le φ x).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg φ))
theorem rkhsRestrictionToLpCLM_ae_eq (φ : H) :
    (rkhsRestrictionToLpCLM hmeas hbdd φ : X → ℝ) =ᵐ[ν] ⇑φ :=
  mkBoundedLpCLM_ae_eq _ hmeas hbdd.choose_spec.1 _ φ
theorem norm_rkhsRestrictionToLpCLM_sq (φ : H) :
    ‖rkhsRestrictionToLpCLM hmeas hbdd φ‖ ^ 2 = ∫ x, (φ x) ^ 2 ∂ν :=
  norm_sq_eq_integral_sq_of_ae_eq _ (rkhsRestrictionToLpCLM_ae_eq hmeas hbdd φ)
end RestrictionCLM

private def c1TransportLinearMap {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H E ℝ]
    (f : E → E) (lam : ℝ) (D : E → (H →L[ℝ] (E →L[ℝ] ℝ))) : H →ₗ[ℝ] (E → ℝ) where
  toFun φ x := D x φ (f x) - lam * φ x
  map_add' φ ψ := by ext x; simp only [map_add, add_apply, coe_add, Pi.add_apply]; ring
  map_smul' c φ := by
    ext x; simp only [map_smul, smul_apply, coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
private lemma c1TransportLinearMap_ae_eq {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {μ : Measure E} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H E ℝ] (f : E → E) (lam : ℝ) (D : E → (H →L[ℝ] (E →L[ℝ] ℝ)))
    (hD : ∀ φ : H, ∀ᵐ x ∂μ, HasFDerivAt (⇑φ) (D x φ) x) (φ : H) :
    c1TransportLinearMap f lam D φ =ᵐ[μ] transportOp f lam (⇑φ) :=
  (hD φ).mono fun x hx ↦ by
    change D x φ (f x) - lam * φ x = fderiv ℝ (⇑φ) x (f x) - lam * φ x; rw [hx.fderiv]

section TransportCLM
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {μ : Measure E} [IsFiniteMeasure μ] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H E ℝ] (f : E → E) (lam : ℝ) (D : E → (H →L[ℝ] (E →L[ℝ] ℝ)))
  (hD : ∀ φ : H, ∀ᵐ x ∂μ, HasFDerivAt (⇑φ) (D x φ) x)
  (hmeas : ∀ φ : H, AEStronglyMeasurable (transportOp f lam (⇑φ)) μ)
  (hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂μ, ‖D x‖ * ‖f x‖ + |lam| * ‖kerFun H x 1‖ ≤ C)
/-- Bounded differential Koopman-transport residual operator `H →L[ℝ] Lp ℝ 2 μ` on a `C¹` RKHS. -/
def c1RkhsTransportCLM : H →L[ℝ] Lp ℝ 2 μ :=
  mkBoundedLpCLM (c1TransportLinearMap f lam D)
    (fun φ ↦ (hmeas φ).congr (c1TransportLinearMap_ae_eq f lam D hD φ).symm)
    hbdd.choose_spec.1 fun φ ↦ hbdd.choose_spec.2.mono fun x hx ↦ by
      change ‖D x φ (f x) - lam * φ x‖ ≤ hbdd.choose * ‖φ‖
      have hd : ‖D x φ (f x)‖ ≤ ‖D x‖ * ‖f x‖ * ‖φ‖ := ((D x φ).le_opNorm (f x)).trans
        ((mul_le_mul_of_nonneg_right ((D x).le_opNorm φ) (norm_nonneg (f x))).trans_eq (by ring))
      have hev : ‖lam * φ x‖ ≤ |lam| * ‖kerFun H x 1‖ * ‖φ‖ := by
        rw [Real.norm_eq_abs, abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (rkhs_abs_apply_le φ x) (abs_nonneg lam)
      exact (norm_sub_le _ _).trans ((add_le_add hd hev).trans
        ((by ring : _ = (‖D x‖ * ‖f x‖ + |lam| * ‖kerFun H x 1‖) * ‖φ‖).trans_le
          (mul_le_mul_of_nonneg_right hx (norm_nonneg φ))))
theorem c1RkhsTransportCLM_ae_eq (φ : H) :
    (c1RkhsTransportCLM f lam D hD hmeas hbdd φ : E → ℝ) =ᵐ[μ] transportOp f lam (⇑φ) :=
  (mkBoundedLpCLM_ae_eq _ _ hbdd.choose_spec.1 _ φ).trans (c1TransportLinearMap_ae_eq f lam D hD φ)
theorem norm_c1RkhsTransportCLM_sq (φ : H) : ‖c1RkhsTransportCLM f lam D hD hmeas hbdd φ‖ ^ 2 =
    ∫ x, (fderiv ℝ (⇑φ) x (f x) - lam * φ x) ^ 2 ∂μ :=
  norm_sq_eq_integral_sq_of_ae_eq _ (c1RkhsTransportCLM_ae_eq f lam D hD hmeas hbdd φ)
theorem lionsObjective_c1RkhsTransportCLM_eq (η : ℝ) (φ : H) :
    lionsObjective (c1RkhsTransportCLM f lam D hD hmeas hbdd) η φ =
      (∫ x, (fderiv ℝ (⇑φ) x (f x) - lam * φ x) ^ 2 ∂μ) + η * ‖φ‖ ^ 2 := by
  rw [lionsObjective_def, norm_c1RkhsTransportCLM_sq]
end TransportCLM

/-- Canonical Kolmogorov RKHS of the 1D linear kernel `linearKernel x y = x * y` on `ℝ`. -/
abbrev Linear1DRKHS : Type := Matrix.PosSemidef.KolmogorovSpace (posSemidef_linearKernel (E := ℝ))
private lemma linear1DRKHS_apply_eq (φ : Linear1DRKHS) (x : ℝ) : φ x = φ 1 * x := by
  have hker : kerFun Linear1DRKHS x 1 = x • kerFun Linear1DRKHS 1 1 := RKHS.ext fun y ↦ by
    rw [kerFun_apply, coe_smul, Pi.smul_apply, kerFun_apply,
      thm1_forward (posSemidef_linearKernel (E := ℝ)),
      thm1_forward (posSemidef_linearKernel (E := ℝ)), linearKernel_apply, linearKernel_apply,
      RCLike.inner_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul]; ring
  have h1 (z : ℝ) : φ z = ⟪kerFun Linear1DRKHS z 1, φ⟫_ℝ := by
    rw [kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one]
  rw [h1 x, hker, real_inner_smul_left, ← h1 1, mul_comm]

private lemma linear_ode_unique_on_Ioo {ψ : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hdiff : DifferentiableOn ℝ ψ (Set.Ioo (-r) r))
    (hpde : ∀ x ∈ Set.Ioo (-r) r, transportOp (id : ℝ → ℝ) 1 ψ x = 0) :
    ∀ x ∈ Set.Ioo (-r) r, ψ x = deriv ψ 0 * x := by
  have hdat (y) (hy : y ∈ Set.Ioo (-r) r) := hdiff.differentiableAt (Ioo_mem_nhds hy.1 hy.2)
  have hpt (y) (hy : y ∈ Set.Ioo (-r) r) : deriv ψ y * y = ψ y := by
    have h := hpde y hy; have hd : fderiv ℝ ψ y y = deriv ψ y * y := by
      rw [(hdat y hy).hasDerivAt.hasFDerivAt.fderiv]; simp [mul_comm]
    rw [transportOp_apply, id_eq, hd, one_mul, sub_eq_zero] at h; exact h
  have hψ0 : ψ 0 = 0 := by simpa using (hpt 0 ⟨by linarith, hr⟩).symm
  intro x hx; let h : ℝ → ℝ := fun s ↦ Real.exp s * ψ (Real.exp (-s) * x)
  have hmem (s : ℝ) (hs : 0 ≤ s) : Real.exp (-s) * x ∈ Set.Ioo (-r) r := abs_lt.mp <| by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_left (abs_nonneg x)
      (Real.exp_le_one_iff.mpr (by linarith))).trans_lt (abs_lt.mpr hx)
  have hderiv (s : ℝ) (hs : 0 ≤ s) : HasDerivAt h 0 s := by
    have inner_d : HasDerivAt (fun u : ℝ ↦ Real.exp (-u) * x) (-(Real.exp (-s) * x)) s := by
      simpa [neg_mul] using ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)).mul_const x
    have comp_d : HasDerivAt (fun u : ℝ ↦ ψ (Real.exp (-u) * x))
        (deriv ψ (Real.exp (-s) * x) * -(Real.exp (-s) * x)) s :=
      (hdat _ (hmem s hs)).hasDerivAt.comp s inner_d
    refine ((Real.hasDerivAt_exp s).mul comp_d).congr_deriv ?_
    rw [mul_neg, hpt _ (hmem s hs)]; ring
  have hconst (s : ℝ) (hs : 0 < s) : h s = ψ x := by
    obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope h hs
      (fun t ht ↦ (hderiv t ht.1).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t ht.1.le).differentiableAt.differentiableWithinAt)
    have h0 : (h s - h 0) / (s - 0) = 0 := by rw [← hmv, (hderiv c hc.1.le).deriv]
    simpa [h, sub_eq_zero] using (div_eq_zero_iff.mp h0).resolve_right (sub_ne_zero.mpr hs.ne')
  by_cases hx0 : x = 0
  · subst hx0; simp [hψ0]
  · have htend0 : Tendsto (fun s : ℝ ↦ Real.exp (-s) * x) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const x,
          Eventually.of_forall fun _ ↦ mul_ne_zero (Real.exp_ne_zero _) hx0⟩
    have hlim : Tendsto (fun s : ℝ ↦ x * slope ψ 0 (Real.exp (-s) * x)) atTop
        (𝓝 (deriv ψ 0 * x)) := by
      simpa [mul_comm] using ((hasDerivAt_iff_tendsto_slope.mp
        (hdat 0 ⟨by linarith, hr⟩).hasDerivAt).comp htend0).const_mul x
    have heq_ev : (fun s : ℝ ↦ x * slope ψ 0 (Real.exp (-s) * x)) =ᶠ[atTop] fun _ ↦ ψ x := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      rw [slope_def_field, hψ0, sub_zero, sub_zero, ← hconst s hs]; dsimp only [h]
      field_simp [Real.exp_ne_zero (-s), hx0]; conv_lhs =>
        rw [show ψ (x * Real.exp (-s)) = (Real.exp (-s) * Real.exp s) * ψ (x * Real.exp (-s)) by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]]
      ring
    exact (tendsto_nhds_unique (hlim.congr' heq_ev) tendsto_const_nhds).symm

/-- **Hyperbolic linear-RKHS nullspace counterexample**: on `Ω = (-1/2, 1/2)` with `f = id`
(`Df(0) = id`, eigenvalue `1 ∉ iℝ`) and `λ = 1` on `Linear1DRKHS`, all hypotheses of the
regularized Lions theorem hold, yet `ker L ≠ ⊥`, while `lionsObjective L η` has a unique minimizer
for `η > 0`. -/
theorem linearRKHS_hyperbolic_nullspace_counterexample :
    let Ω : Set ℝ := Set.Ioo (-1 / 2 : ℝ) (1 / 2)
    let μ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))
    let _ : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
    let D : ℝ → (Linear1DRKHS →L[ℝ] (ℝ →L[ℝ] ℝ)) := fun _ ↦
      (innerSL ℝ (kerFun Linear1DRKHS (1 : ℝ) 1)).smulRight (ContinuousLinearMap.id ℝ ℝ)
    IsOpen Ω ∧ Bornology.IsBounded Ω ∧ (0 : ℝ) ∈ Ω ∧ (volume : Measure ℝ).restrict Ω = μ ∧
      ContDiff ℝ ∞ (id : ℝ → ℝ) ∧ fderiv ℝ (id : ℝ → ℝ) 0 = ContinuousLinearMap.id ℝ ℝ ∧
      (∀ z : ℂ, (∃ v : ℂ, v ≠ 0 ∧ (1 : ℂ) * v = z * v) → z.re ≠ 0) ∧
      (∀ φ : Linear1DRKHS, ContDiff ℝ ∞ (⇑φ) ∧ MemLp (⇑φ) 2 μ) ∧
      (∀ ψ : ℝ → ℝ, DifferentiableOn ℝ ψ Ω → (∀ x ∈ Ω, transportOp (id : ℝ → ℝ) 1 ψ x = 0) →
        ∃ φ : Linear1DRKHS, ∀ x ∈ Ω, ψ x = φ x) ∧
      ∃ (hD : ∀ φ : Linear1DRKHS, ∀ᵐ x ∂μ, HasFDerivAt (⇑φ) (D x φ) x)
        (hmeas : ∀ φ : Linear1DRKHS, AEStronglyMeasurable (transportOp (id : ℝ → ℝ) 1 (⇑φ)) μ)
        (hbdd : ∃ C : ℝ, 0 ≤ C ∧
          ∀ᵐ x ∂μ, ‖D x‖ * ‖(id : ℝ → ℝ) x‖ + |(1 : ℝ)| * ‖kerFun Linear1DRKHS x 1‖ ≤ C),
        let L := c1RkhsTransportCLM (id : ℝ → ℝ) 1 D hD hmeas hbdd
        LinearMap.ker (L : Linear1DRKHS →ₗ[ℝ] Lp ℝ 2 μ) ≠ ⊥ ∧
          (¬ ∃! φ : Linear1DRKHS, IsMinOn (unregLionsObjective L) Set.univ φ) ∧
          ∀ {η : ℝ}, 0 < η →
            ∃! φStar : Linear1DRKHS, IsMinOn (lionsObjective L η) Set.univ φStar := by
  intro Ω μ _ D
  have hD_apply (φ : Linear1DRKHS) (x v : ℝ) : D x φ v = φ 1 * v := by
    change (⟪kerFun Linear1DRKHS 1 1, φ⟫_ℝ • ContinuousLinearMap.id ℝ ℝ) v = φ 1 * v
    rw [kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one, smul_apply, id_apply, smul_eq_mul]
  have hfd_all (φ : Linear1DRKHS) (x : ℝ) : HasFDerivAt (⇑φ) (D x φ) x := by
    rw [funext (linear1DRKHS_apply_eq φ)]
    exact ((ContinuousLinearMap.id ℝ ℝ).hasFDerivAt.const_mul (φ 1)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [hD_apply φ x v, mul_comm])
  have htr_zero (φ : Linear1DRKHS) : transportOp (id : ℝ → ℝ) 1 (⇑φ) = 0 := funext fun x ↦ by
    rw [Pi.zero_apply, transportOp_apply, (hfd_all φ x).fderiv, hD_apply φ x (id x), id_eq,
      linear1DRKHS_apply_eq φ x]; ring
  have hD : ∀ φ : Linear1DRKHS, ∀ᵐ x ∂μ, HasFDerivAt (⇑φ) (D x φ) x :=
    fun φ ↦ Eventually.of_forall (hfd_all φ)
  have hmeas : ∀ φ : Linear1DRKHS, AEStronglyMeasurable (transportOp (id : ℝ → ℝ) 1 (⇑φ)) μ :=
    fun φ ↦ by rw [htr_zero φ]; exact aestronglyMeasurable_zero
  have hbdd : ∃ C : ℝ, 0 ≤ C ∧
      ∀ᵐ x ∂μ, ‖D x‖ * ‖(id : ℝ → ℝ) x‖ + |(1 : ℝ)| * ‖kerFun Linear1DRKHS x 1‖ ≤ C := by
    refine ⟨‖D 0‖ + 1, by positivity, (ae_restrict_iff' measurableSet_Icc).mpr
      (Eventually.of_forall fun x hx ↦ ?_)⟩
    have hx_abs : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hkn : ‖kerFun Linear1DRKHS x 1‖ = |x| := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, inner_kerFun_one,
        thm1_forward (posSemidef_linearKernel (E := ℝ)), linearKernel_apply, RCLike.inner_apply,
        conj_trivial, ← sq, Real.sqrt_sq_eq_abs]
    change ‖D 0‖ * ‖x‖ + |(1 : ℝ)| * ‖kerFun Linear1DRKHS x 1‖ ≤ ‖D 0‖ + 1
    rw [Real.norm_eq_abs, abs_one, one_mul, hkn]; nlinarith [norm_nonneg (D 0)]
  refine ⟨isOpen_Ioo, Metric.isBounded_Ioo _ _, ⟨by norm_num, by norm_num⟩,
    Measure.restrict_congr_set Ioo_ae_eq_Icc, contDiff_id, fderiv_id, ?_, ?_, ?_, hD, hmeas,
    hbdd, ?_⟩
  · rintro z ⟨v, hv, heig⟩; rw [show z = 1 from mul_right_cancel₀ hv heig.symm]; norm_num
  · intro φ; have heq := funext (linear1DRKHS_apply_eq φ)
    refine ⟨heq ▸ contDiff_const.mul contDiff_id, MemLp.of_bound
      (heq ▸ (continuous_const.mul continuous_id).aestronglyMeasurable) |φ 1|
      ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun x hx ↦ ?_))⟩
    rw [linear1DRKHS_apply_eq φ x, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  · intro ψ hdiff hpde; have hΩ : Ω = Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) := by dsimp only [Ω]; norm_num
    refine ⟨deriv ψ 0 • kerFun Linear1DRKHS 1 1, fun x hx ↦ ?_⟩
    rw [linear_ode_unique_on_Ioo (ψ := ψ) (by norm_num : (0 : ℝ) < 1 / 2) (hΩ ▸ hdiff) (hΩ ▸ hpde)
      x (hΩ ▸ hx), coe_smul, Pi.smul_apply, smul_eq_mul, kerFun_apply,
      thm1_forward (posSemidef_linearKernel (E := ℝ)), linearKernel_apply, RCLike.inner_apply,
      conj_trivial, one_mul]
  · set L := c1RkhsTransportCLM (id : ℝ → ℝ) 1 D hD hmeas hbdd
    let φ₀ : Linear1DRKHS := kerFun Linear1DRKHS 1 1
    have hφ₀_ne : φ₀ ≠ 0 := fun h0 ↦ by
      have h1 := congrArg (fun g : Linear1DRKHS ↦ g 1) h0
      rw [RKHS.coe_zero, Pi.zero_apply, kerFun_apply,
        thm1_forward (posSemidef_linearKernel (E := ℝ)), linearKernel_apply, RCLike.inner_apply,
        conj_trivial] at h1; norm_num at h1
    have hfun : (fun x : ℝ ↦ (fderiv ℝ (⇑φ₀) x (id x) - 1 * φ₀ x) ^ 2) = fun _ ↦ 0 := funext
      fun x ↦ by have hx := congrFun (htr_zero φ₀) x; rw [Pi.zero_apply, transportOp_apply] at hx
                 rw [hx, zero_pow two_ne_zero]
    have hLφ₀ : L φ₀ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      (by rw [norm_c1RkhsTransportCLM_sq, hfun, integral_zero]))
    have hker_ne : LinearMap.ker (L : Linear1DRKHS →ₗ[ℝ] Lp ℝ 2 μ) ≠ ⊥ := fun hbot ↦ hφ₀_ne
      (by have hm := LinearMap.mem_ker.mpr hLφ₀; rwa [hbot, Submodule.mem_bot] at hm)
    exact ⟨hker_ne, (ker_ne_bot_iff_not_existsUnique_isMinOn_unregLionsObjective L).mp hker_ne,
      fun hη ↦ (existsUnique_isMinOn_lionsObjective L hη).2.2⟩
end C1RKHSBridge

/-! ### 2. Boundary-Regularized and Anchored Lions Variational Problems -/

private lemma adjoint_smul_real' {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    (c : ℝ) (A : H →L[ℝ] K) : (c • A).adjoint = c • A.adjoint := by simp

section BoundaryRegularizedLions
variable {X Y H : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] (L : H →L[ℝ] Lp ℝ 2 μ) (P : H →L[ℝ] Lp ℝ 2 ν)
/-- Boundary-regularized Lions functional `‖L φ‖ ^ 2 + η * ‖φ‖ ^ 2 + μPen * ‖P φ‖ ^ 2`. -/
def boundaryLionsObjective (η μPen : ℝ) (φ : H) : ℝ := ‖L φ‖ ^ 2 + η * ‖φ‖ ^ 2 + μPen * ‖P φ‖ ^ 2
theorem boundaryLionsObjective_def (η μPen : ℝ) (φ : H) :
    boundaryLionsObjective L P η μPen φ = ‖L φ‖ ^ 2 + η * ‖φ‖ ^ 2 + μPen * ‖P φ‖ ^ 2 := by rfl
@[simp, grind =] theorem boundaryLionsObjective_apply (η μPen : ℝ) (φ : H) :
    boundaryLionsObjective L P η μPen φ = ‖L φ‖ ^ 2 + η * ‖φ‖ ^ 2 + μPen * ‖P φ‖ ^ 2 := by rfl
/-- Combined operator `(L, √μPen • P) : H →L[ℝ] WithLp 2 (Lp ℝ 2 μ × Lp ℝ 2 ν)`. -/
def boundaryLionsOp (μPen : ℝ) : H →L[ℝ] WithLp 2 (Lp ℝ 2 μ × Lp ℝ 2 ν) :=
  pairL2CLM L (Real.sqrt μPen • P)
theorem boundaryLionsOp_def (μPen : ℝ) :
    boundaryLionsOp L P μPen = pairL2CLM L (Real.sqrt μPen • P) := by rfl
@[simp, grind =] theorem boundaryLionsOp_apply (μPen : ℝ) (φ : H) :
    boundaryLionsOp L P μPen φ = WithLp.toLp 2 (L φ, Real.sqrt μPen • P φ) := by
  rw [boundaryLionsOp_def, pairL2CLM_apply, smul_apply]
theorem boundaryLionsObjective_eq_tikhonovFunctional (η : ℝ) {μPen : ℝ} (hμ : 0 ≤ μPen) (φ : H) :
    boundaryLionsObjective L P η μPen φ =
      (boundaryLionsOp L P μPen).tikhonovFunctional 0 0 η φ := by
  rw [boundaryLionsObjective_def, tikhonovFunctional_def, sub_zero, sub_zero, boundaryLionsOp_def,
    norm_pairL2CLM_sq L P hμ φ]; ring
theorem boundaryLionsObjective_coercive (η : ℝ) {μPen : ℝ} (hμ : 0 ≤ μPen) (φ : H) :
    η * ‖φ‖ ^ 2 ≤ boundaryLionsObjective L P η μPen φ := by
  rw [boundaryLionsObjective_def]; have : 0 ≤ μPen * ‖P φ‖ ^ 2 := by positivity
  linarith [sq_nonneg ‖L φ‖]
theorem strictConvexOn_boundaryLionsObjective {η μPen : ℝ} (hη : 0 < η) (hμ : 0 ≤ μPen) :
    StrictConvexOn ℝ Set.univ (boundaryLionsObjective L P η μPen) :=
  funext (boundaryLionsObjective_eq_tikhonovFunctional L P η hμ) ▸
    strictConvexOn_tikhonovFunctional (boundaryLionsOp L P μPen) 0 0 hη
/-- Unique global minimizer of `boundaryLionsObjective L P η μPen` for `0 < η`. -/
def boundaryLionsMinimizer [CompleteSpace H] {η : ℝ} (hη : 0 < η) (μPen : ℝ) : H :=
  (boundaryLionsOp L P μPen).tikhonovMinimizer hη 0 0
theorem boundaryLionsMinimizer_def [CompleteSpace H] {η : ℝ} (hη : 0 < η) (μPen : ℝ) :
    boundaryLionsMinimizer L P hη μPen = (boundaryLionsOp L P μPen).tikhonovMinimizer hη 0 0 := by
  rfl
theorem existsUnique_isMinOn_boundaryLionsObjective [CompleteSpace H] {η μPen : ℝ}
    (hη : 0 < η) (hμ : 0 ≤ μPen) :
    IsMinOn (boundaryLionsObjective L P η μPen) Set.univ (boundaryLionsMinimizer L P hη μPen) ∧
      ∃! φStar : H, IsMinOn (boundaryLionsObjective L P η μPen) Set.univ φStar := by
  have hfun := funext (boundaryLionsObjective_eq_tikhonovFunctional L P η hμ)
  simp only [hfun, isMinOn_univ_iff, boundaryLionsMinimizer_def]
  exact ⟨(boundaryLionsOp L P μPen).tikhonovFunctional_tikhonovMinimizer_le hη 0 0,
    (boundaryLionsOp L P μPen).existsUnique_forall_le_tikhonovFunctional hη 0 0⟩
theorem boundaryLionsMinimizer_normal_eq [CompleteSpace H] {η μPen : ℝ}
    (hη : 0 < η) (hμ : 0 ≤ μPen) :
    L.adjoint (L (boundaryLionsMinimizer L P hη μPen)) +
      μPen • P.adjoint (P (boundaryLionsMinimizer L P hη μPen)) +
      η • boundaryLionsMinimizer L P hη μPen = 0 := by
  set φStar := boundaryLionsMinimizer L P hη μPen
  have hnorm := (boundaryLionsOp L P μPen).tikhonovMinimizer_zero_data_normal_eq hη 0
  change (boundaryLionsOp L P μPen).adjoint (boundaryLionsOp L P μPen φStar) + η • φStar =
    η • (0 : H) at hnorm
  rw [boundaryLionsOp_def, pairL2CLM_apply, adjoint_pairL2CLM_apply, adjoint_smul_real', smul_zero]
    at hnorm
  simpa only [smul_apply, map_smul, smul_smul, Real.mul_self_sqrt hμ] using hnorm
theorem boundaryLionsObjective_min_mono_muPen {S : Set H} {η μ₁ μ₂ : ℝ} (hμ₁₂ : μ₁ ≤ μ₂)
    {φ₁ φ₂ : H} (hmin₁ : IsMinOn (boundaryLionsObjective L P η μ₁) S φ₁) (hφ₂ : φ₂ ∈ S) :
    boundaryLionsObjective L P η μ₁ φ₁ ≤ boundaryLionsObjective L P η μ₂ φ₂ := by
  have h1 := isMinOn_iff.mp hmin₁ φ₂ hφ₂
  have hpen : μ₁ * ‖P φ₂‖ ^ 2 ≤ μ₂ * ‖P φ₂‖ ^ 2 := mul_le_mul_of_nonneg_right hμ₁₂ (sq_nonneg _)
  rw [boundaryLionsObjective_def, boundaryLionsObjective_def] at h1 ⊢; linarith

section AnchoredBoundary
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (B : H →L[ℝ] V)
private def anchoredBoundaryOp (μPen γc : ℝ) :
    H →L[ℝ] WithLp 2 (WithLp 2 (Lp ℝ 2 μ × Lp ℝ 2 ν) × V) :=
  pairL2CLM (boundaryLionsOp L P μPen) (Real.sqrt γc • B)
/-- Soft-anchored boundary-regularized Lions functional. -/
def anchoredBoundaryLionsObjective (eL : V) (η μPen γc : ℝ) (φ : H) : ℝ :=
  ‖L φ‖ ^ 2 + η * ‖φ‖ ^ 2 + μPen * ‖P φ‖ ^ 2 + γc * ‖B φ - eL‖ ^ 2
theorem anchoredBoundaryLionsObjective_def (eL : V) (η μPen γc : ℝ) (φ : H) :
    anchoredBoundaryLionsObjective L P B eL η μPen γc φ =
      ‖L φ‖ ^ 2 + η * ‖φ‖ ^ 2 + μPen * ‖P φ‖ ^ 2 + γc * ‖B φ - eL‖ ^ 2 := by rfl
@[simp, grind =] theorem anchoredBoundaryLionsObjective_apply (eL : V) (η μPen γc : ℝ) (φ : H) :
    anchoredBoundaryLionsObjective L P B eL η μPen γc φ =
      ‖L φ‖ ^ 2 + η * ‖φ‖ ^ 2 + μPen * ‖P φ‖ ^ 2 + γc * ‖B φ - eL‖ ^ 2 := by rfl
private lemma anchoredBoundaryLionsObjective_eq_tikhonovFunctional (eL : V) (η : ℝ) {μPen γc : ℝ}
    (hμ : 0 ≤ μPen) (hγc : 0 ≤ γc) (φ : H) :
    anchoredBoundaryLionsObjective L P B eL η μPen γc φ =
      (anchoredBoundaryOp L P B μPen γc).tikhonovFunctional
        (WithLp.toLp 2 (0, Real.sqrt γc • eL)) 0 η φ := by
  rw [anchoredBoundaryLionsObjective_def, tikhonovFunctional_def, anchoredBoundaryOp,
    norm_pairL2CLM_sub_sq (boundaryLionsOp L P μPen) B hγc 0 eL φ, sub_zero, sub_zero,
    boundaryLionsOp_def, norm_pairL2CLM_sq L P hμ φ]; ring
/-- Unique global minimizer of `anchoredBoundaryLionsObjective L P B eL η μPen γc` for `0 < η`. -/
def anchoredBoundaryLionsMinimizer [CompleteSpace H] (eL : V) {η : ℝ} (hη : 0 < η) (μPen γc : ℝ) :
    H := (anchoredBoundaryOp L P B μPen γc).tikhonovMinimizer hη
      (WithLp.toLp 2 (0, Real.sqrt γc • eL)) 0
theorem anchoredBoundaryLionsMinimizer_properties [CompleteSpace H] [CompleteSpace V] (eL : V)
    {η μPen γc : ℝ} (hη : 0 < η) (hμ : 0 ≤ μPen) (hγc : 0 ≤ γc) :
    let φStar := anchoredBoundaryLionsMinimizer L P B eL hη μPen γc
    StrictConvexOn ℝ Set.univ (anchoredBoundaryLionsObjective L P B eL η μPen γc) ∧
      IsMinOn (anchoredBoundaryLionsObjective L P B eL η μPen γc) Set.univ φStar ∧
      (∃! ψ : H, IsMinOn (anchoredBoundaryLionsObjective L P B eL η μPen γc) Set.univ ψ) ∧
      L.adjoint (L φStar) + μPen • P.adjoint (P φStar) + γc • B.adjoint (B φStar) + η • φStar =
        γc • B.adjoint eL ∧ (0 < γc → B.adjoint eL ≠ 0 → φStar ≠ 0) := by
  intro φStar
  have hfun := funext (anchoredBoundaryLionsObjective_eq_tikhonovFunctional L P B eL η hμ hγc)
  have hsc := hfun ▸ strictConvexOn_tikhonovFunctional (anchoredBoundaryOp L P B μPen γc) _ 0 hη
  have hmin : IsMinOn (anchoredBoundaryLionsObjective L P B eL η μPen γc) Set.univ φStar := by
    rw [hfun, isMinOn_univ_iff]
    exact (anchoredBoundaryOp L P B μPen γc).tikhonovFunctional_tikhonovMinimizer_le hη _ 0
  have hex : ∃! ψ : H, IsMinOn (anchoredBoundaryLionsObjective L P B eL η μPen γc) Set.univ ψ := by
    simp only [hfun, isMinOn_univ_iff]
    exact (anchoredBoundaryOp L P B μPen γc).existsUnique_forall_le_tikhonovFunctional hη _ 0
  have hnorm_raw := (anchoredBoundaryOp L P B μPen γc).tikhonovMinimizer_normal_eq hη
    (WithLp.toLp 2 (0, Real.sqrt γc • eL)) 0
  change (anchoredBoundaryOp L P B μPen γc).adjoint (anchoredBoundaryOp L P B μPen γc φStar) +
      η • φStar = (anchoredBoundaryOp L P B μPen γc).adjoint (WithLp.toLp 2 (0, Real.sqrt γc • eL))
      + η • (0 : H) at hnorm_raw
  rw [anchoredBoundaryOp, pairL2CLM_apply, adjoint_pairL2CLM_apply, adjoint_pairL2CLM_apply,
    boundaryLionsOp_def, pairL2CLM_apply, adjoint_pairL2CLM_apply, adjoint_smul_real',
    adjoint_smul_real', map_zero, zero_add, smul_zero, add_zero] at hnorm_raw
  have hnorm : L.adjoint (L φStar) + μPen • P.adjoint (P φStar) + γc • B.adjoint (B φStar) +
      η • φStar = γc • B.adjoint eL := by
    simpa only [smul_apply, map_smul, smul_smul, Real.mul_self_sqrt hμ, Real.mul_self_sqrt hγc,
      add_assoc] using hnorm_raw
  refine ⟨hsc, hmin, hex, hnorm, fun hγc_pos heL h0 ↦ ?_⟩
  simp only [h0, map_zero, smul_zero, add_zero] at hnorm
  exact smul_ne_zero hγc_pos.ne' heL hnorm.symm
theorem anchoredBoundaryLionsObjective_min_mono_muPen [CompleteSpace H] (eL : V)
    {η μ₁ μ₂ γc : ℝ} (hη : 0 < η) (hμ₁ : 0 ≤ μ₁) (hμ₁₂ : μ₁ ≤ μ₂) (hγc : 0 ≤ γc) :
    anchoredBoundaryLionsObjective L P B eL η μ₁ γc
        (anchoredBoundaryLionsMinimizer L P B eL hη μ₁ γc) ≤
      anchoredBoundaryLionsObjective L P B eL η μ₂ γc
        (anchoredBoundaryLionsMinimizer L P B eL hη μ₂ γc) := by
  set φ₁ := anchoredBoundaryLionsMinimizer L P B eL hη μ₁ γc
  set φ₂ := anchoredBoundaryLionsMinimizer L P B eL hη μ₂ γc
  have hfun₁ := anchoredBoundaryLionsObjective_eq_tikhonovFunctional L P B eL η hμ₁ hγc
  have hopt₁ : anchoredBoundaryLionsObjective L P B eL η μ₁ γc φ₁ ≤
      anchoredBoundaryLionsObjective L P B eL η μ₁ γc φ₂ := by
    rw [hfun₁ φ₁, hfun₁ φ₂]
    exact (anchoredBoundaryOp L P B μ₁ γc).tikhonovFunctional_tikhonovMinimizer_le hη _ 0 φ₂
  have hpen : μ₁ * ‖P φ₂‖ ^ 2 ≤ μ₂ * ‖P φ₂‖ ^ 2 := mul_le_mul_of_nonneg_right hμ₁₂ (sq_nonneg _)
  rw [anchoredBoundaryLionsObjective_def, anchoredBoundaryLionsObjective_def] at hopt₁ ⊢; linarith
end AnchoredBoundary
end BoundaryRegularizedLions

/-- **Concrete `C¹`-RKHS boundary-regularized Lions theorem** for finite measures `μ` and `ν`. -/
theorem existsUnique_isMinOn_c1Rkhs_boundaryLions {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H E ℝ]
    (f : E → E) (lam : ℝ) (D : E → (H →L[ℝ] (E →L[ℝ] ℝ)))
    (hD : ∀ φ : H, ∀ᵐ x ∂μ, HasFDerivAt (⇑φ) (D x φ) x)
    (hmeasL : ∀ φ : H, AEStronglyMeasurable (transportOp f lam (⇑φ)) μ)
    (hbddL : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂μ, ‖D x‖ * ‖f x‖ + |lam| * ‖kerFun H x 1‖ ≤ C)
    (hmeasP : ∀ φ : H, AEStronglyMeasurable (⇑φ) ν)
    (hbddP : ∃ κ : ℝ, 0 ≤ κ ∧ ∀ᵐ x ∂ν, ‖kerFun H x 1‖ ≤ κ) {η μPen : ℝ} (hη : 0 < η)
    (hμ : 0 ≤ μPen) :
    let J : H → ℝ := fun φ ↦
      (∫ x, (fderiv ℝ (⇑φ) x (f x) - lam * φ x) ^ 2 ∂μ) + η * ‖φ‖ ^ 2 + μPen * ∫ x, (φ x) ^ 2 ∂ν
    (∀ φ : H, η * ‖φ‖ ^ 2 ≤ J φ) ∧ StrictConvexOn ℝ Set.univ J ∧
      ∃! φStar : H, IsMinOn J Set.univ φStar := by
  intro J; let L := c1RkhsTransportCLM f lam D hD hmeasL hbddL
  let P := rkhsRestrictionToLpCLM hmeasP hbddP
  have hJ : J = boundaryLionsObjective L P η μPen := funext fun φ ↦ by
    dsimp only [J]; rw [boundaryLionsObjective_def, norm_c1RkhsTransportCLM_sq,
      norm_rkhsRestrictionToLpCLM_sq]
  rw [hJ]; exact ⟨boundaryLionsObjective_coercive L P η hμ,
    strictConvexOn_boundaryLionsObjective L P hη hμ,
    (existsUnique_isMinOn_boundaryLionsObjective L P hη hμ).2⟩

/-! ### 3. Concrete 1D Cubic Benchmark on `[-99/100, 99/100]` with Core `[-9/10, 9/10]` -/

section CubicBenchmark
/-- Compact interior interval `Set.Icc (-99 / 100 : ℝ) (99 / 100) ⊂ Set.Ioo (-1 : ℝ) 1`. -/
def cubicDomain : Set ℝ := Set.Icc (-99 / 100 : ℝ) (99 / 100)
/-- Compact interior core `Set.Icc (-9 / 10 : ℝ) (9 / 10) ⊂ cubicDomain`. -/
def cubicCoreDomain : Set ℝ := Set.Icc (-9 / 10 : ℝ) (9 / 10)
/-- Subtype of points in `cubicDomain`. -/
abbrev CubicInteriorDomain : Type := ↥cubicDomain
private def cubicToIoo (x : CubicInteriorDomain) : Set.Ioo (-1 : ℝ) 1 :=
  ⟨(x : ℝ), by linarith [x.2.1], by linarith [x.2.2]⟩
/-- Positive-semidefinite kernel `1 + singularKernel` restricted to `CubicInteriorDomain`. -/
def cubicBenchKernel (x y : CubicInteriorDomain) : ℝ :=
  1 + singularKernel (cubicToIoo x) (cubicToIoo y)
theorem posSemidef_cubicBenchKernel : Matrix.PosSemidef cubicBenchKernel := by
  let K₁ : Matrix CubicInteriorDomain CubicInteriorDomain ℝ := constKernel (1 : ℝ)
  have heq : K₁ + Matrix.submatrix singularKernel cubicToIoo cubicToIoo = cubicBenchKernel :=
    Matrix.ext fun x y ↦ by
      change constKernel (1 : ℝ) x y + singularKernel (cubicToIoo x) (cubicToIoo y) = _
      rw [constKernel_apply]; rfl
  exact heq ▸ (posSemidef_constKernel zero_le_one).add
    (posSemidef_singularKernel.submatrix cubicToIoo)
/-- Canonical Kolmogorov RKHS of `cubicBenchKernel` on `CubicInteriorDomain`. -/
abbrev CubicBenchRKHS : Type := Matrix.PosSemidef.KolmogorovSpace posSemidef_cubicBenchKernel
private lemma cubicBenchKernel_eq (x y : CubicInteriorDomain) :
    cubicBenchKernel x y = 1 + φCubic (x : ℝ) * φCubic (y : ℝ) := by
  rw [cubicBenchKernel, singularKernel_eq_rankOneKernel, rankOneKernel_apply, starRingEnd_apply,
    star_trivial, singularFeature_def, singularFeature_def]; rfl
private def cubicZeroPt : CubicInteriorDomain := ⟨0, by norm_num, by norm_num⟩
private def cubicRefPt : CubicInteriorDomain := ⟨3 / 5, by norm_num, by norm_num⟩
private lemma φCubic_refPt : φCubic (cubicRefPt : ℝ) = 3 / 4 := by
  rw [show (cubicRefPt : ℝ) = 3 / 5 from rfl, φCubic_apply,
    show (1 - (3 / 5 : ℝ) ^ 2) = (4 / 5 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
private def cubicConstMode : CubicBenchRKHS := kerFun CubicBenchRKHS cubicZeroPt 1
/-- Exact singular Koopman mode in `CubicBenchRKHS` realizing `φCubic` on `CubicInteriorDomain`. -/
def cubicSingMode : CubicBenchRKHS := (4 / 3 : ℝ) • (kerFun _ cubicRefPt 1 - cubicConstMode)
private lemma cubicConstMode_apply (x : CubicInteriorDomain) : cubicConstMode x = 1 := by
  rw [cubicConstMode, kerFun_apply, thm1_forward posSemidef_cubicBenchKernel,
    cubicBenchKernel_eq, show (cubicZeroPt : ℝ) = 0 from rfl, φCubic_apply]; norm_num
private lemma cubicSingMode_apply (x : CubicInteriorDomain) : cubicSingMode x = φCubic (x : ℝ) := by
  rw [cubicSingMode, coe_smul, coe_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, kerFun_apply,
    thm1_forward posSemidef_cubicBenchKernel, cubicBenchKernel_eq, cubicConstMode_apply,
    φCubic_refPt]; ring
private lemma cubicBenchRKHS_decomp (φ : CubicBenchRKHS) :
    φ = ⟪cubicConstMode, φ⟫_ℝ • cubicConstMode + ⟪cubicSingMode, φ⟫_ℝ • cubicSingMode := by
  have hker (x : CubicInteriorDomain) :
      kerFun CubicBenchRKHS x 1 = cubicConstMode + φCubic (x : ℝ) • cubicSingMode :=
    RKHS.ext fun y ↦ by rw [kerFun_apply, thm1_forward posSemidef_cubicBenchKernel,
      cubicBenchKernel_eq, coe_add, coe_smul, Pi.add_apply, Pi.smul_apply, cubicConstMode_apply,
      cubicSingMode_apply, smul_eq_mul, mul_comm]
  refine RKHS.ext fun x ↦ ?_
  rw [show φ x = ⟪kerFun CubicBenchRKHS x 1, φ⟫_ℝ by
      rw [kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one],
    hker x, inner_add_left, real_inner_smul_left, coe_add, coe_smul, coe_smul, Pi.add_apply,
    Pi.smul_apply, Pi.smul_apply, cubicConstMode_apply, cubicSingMode_apply]; ring
private lemma cubicModes_orthonormal : ⟪cubicConstMode, cubicConstMode⟫_ℝ = 1 ∧
    ⟪cubicConstMode, cubicSingMode⟫_ℝ = 0 ∧ ⟪cubicSingMode, cubicSingMode⟫_ℝ = 1 := by
  have h00 : ⟪cubicConstMode, cubicConstMode⟫_ℝ = 1 := by
    rw [cubicConstMode, inner_kerFun_one, thm1_forward posSemidef_cubicBenchKernel,
      cubicBenchKernel_eq, show (cubicZeroPt : ℝ) = 0 from rfl, φCubic_apply]; norm_num
  have h0r : ⟪cubicConstMode, kerFun CubicBenchRKHS cubicRefPt 1⟫_ℝ = 1 := by
    rw [cubicConstMode, inner_kerFun_one, thm1_forward posSemidef_cubicBenchKernel,
      cubicBenchKernel_eq, show (cubicZeroPt : ℝ) = 0 from rfl, φCubic_apply]; norm_num
  have hrr : ⟪kerFun CubicBenchRKHS cubicRefPt 1, kerFun CubicBenchRKHS cubicRefPt 1⟫_ℝ =
      25 / 16 := by rw [inner_kerFun_one, thm1_forward posSemidef_cubicBenchKernel,
    cubicBenchKernel_eq, φCubic_refPt]; norm_num
  refine ⟨h00, by rw [cubicSingMode, real_inner_smul_right, inner_sub_right, h0r, h00, sub_self,
    mul_zero], ?_⟩
  rw [cubicSingMode, real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
    inner_sub_right, real_inner_comm cubicConstMode (kerFun CubicBenchRKHS cubicRefPt 1), hrr, h0r,
    h00]; norm_num
/-- Zero-extension `Function.extend Subtype.val (⇑φ) 0` of `φ : CubicBenchRKHS` to `ℝ`. -/
def cubicExtend (φ : CubicBenchRKHS) : ℝ → ℝ := Function.extend Subtype.val (⇑φ) 0
private lemma cubicExtend_eq_indicator (φ : CubicBenchRKHS) (x : ℝ) :
    cubicExtend φ x = cubicDomain.indicator
      (fun t ↦ ⟪cubicConstMode, φ⟫_ℝ + ⟪cubicSingMode, φ⟫_ℝ * φCubic t) x := by
  by_cases hx : x ∈ cubicDomain
  · let xΩ : CubicInteriorDomain := ⟨x, hx⟩
    rw [show cubicExtend φ x = φ xΩ from Subtype.val_injective.extend_apply (⇑φ) 0 xΩ,
      indicator_of_mem hx]
    conv_lhs => rw [cubicBenchRKHS_decomp φ]
    rw [coe_add, coe_smul, coe_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      cubicConstMode_apply, cubicSingMode_apply, smul_eq_mul, smul_eq_mul, mul_one]
  · have hout : ¬ ∃ xΩ : CubicInteriorDomain, (xΩ : ℝ) = x := fun ⟨xΩ, heq⟩ ↦ hx (heq ▸ xΩ.2)
    rw [cubicExtend, Function.extend_apply' _ _ _ hout, Pi.zero_apply, indicator_of_notMem hx]
private lemma deriv_cubicExtend_on_Ioo (φ : CubicBenchRKHS) {x : ℝ}
    (hx : x ∈ Set.Ioo (-99 / 100 : ℝ) (99 / 100)) :
    deriv (cubicExtend φ) x = ⟪cubicSingMode, φ⟫_ℝ * deriv φCubic x := by
  let g : ℝ → ℝ := fun t ↦ ⟪cubicConstMode, φ⟫_ℝ + ⟪cubicSingMode, φ⟫_ℝ * φCubic t
  have hev : cubicExtend φ =ᶠ[nhds x] g := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    rw [cubicExtend_eq_indicator φ t,
      indicator_of_mem (show t ∈ cubicDomain from ⟨ht.1.le, ht.2.le⟩)]
  have hφc := hasDerivAt_φCubic ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hg : HasDerivAt g (0 + ⟪cubicSingMode, φ⟫_ℝ * (1 / ((1 - x ^ 2) * Real.sqrt (1 - x ^ 2))))
      x := (hasDerivAt_const x ⟪cubicConstMode, φ⟫_ℝ).add (hφc.const_mul ⟪cubicSingMode, φ⟫_ℝ)
  rw [hev.deriv_eq, hg.deriv, hφc.deriv, zero_add]
private lemma memLp_indicator_const_cubic (ν : Measure ℝ) [IsFiniteMeasure ν] :
    MemLp (cubicDomain.indicator fun _ : ℝ ↦ (1 : ℝ)) 2 ν :=
  MemLp.of_bound (measurable_const.indicator measurableSet_Icc).aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ by by_cases hx : x ∈ cubicDomain <;> simp [hx])
private lemma memLp_indicator_φCubic (ν : Measure ℝ) [IsFiniteMeasure ν] :
    MemLp (cubicDomain.indicator φCubic) 2 ν := by
  have hm : Measurable (cubicDomain.indicator φCubic) := by
    rw [funext φCubic_apply]
    exact (measurable_id.div ((measurable_const : Measurable fun _ : ℝ ↦ (1 : ℝ)).sub
      (measurable_id.pow_const 2)).sqrt).indicator (measurableSet_Icc : MeasurableSet cubicDomain)
  refine MemLp.of_bound hm.aestronglyMeasurable 8 (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ cubicDomain
  · rw [indicator_of_mem hx, Real.norm_eq_abs, φCubic_apply, abs_div]
    have hden : (1 / 8 : ℝ) ≤ Real.sqrt (1 - x ^ 2) := (Real.sqrt_sq (by norm_num)).symm.trans_le
      (Real.sqrt_le_sqrt (by nlinarith [hx.1, hx.2]))
    rw [abs_of_pos (by linarith : 0 < Real.sqrt (1 - x ^ 2))]
    exact (div_le_div₀ zero_le_one (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      (by norm_num) hden).trans_eq (by norm_num)
  · simp [hx]
private def cubicEvalToLpCLM (ν : Measure ℝ) [IsFiniteMeasure ν] : CubicBenchRKHS →L[ℝ] Lp ℝ 2 ν :=
  (innerSL ℝ cubicConstMode).smulRight ((memLp_indicator_const_cubic ν).toLp _) +
    (innerSL ℝ cubicSingMode).smulRight ((memLp_indicator_φCubic ν).toLp _)
private lemma cubicEvalToLpCLM_ae_eq (ν : Measure ℝ) [IsFiniteMeasure ν] (φ : CubicBenchRKHS) :
    (cubicEvalToLpCLM ν φ : ℝ → ℝ) =ᵐ[ν] cubicExtend φ := by
  let u₁ := (memLp_indicator_const_cubic ν).toLp (cubicDomain.indicator fun _ : ℝ ↦ (1 : ℝ))
  let u₂ := (memLp_indicator_φCubic ν).toLp (cubicDomain.indicator φCubic)
  change ((⟪cubicConstMode, φ⟫_ℝ • u₁ + ⟪cubicSingMode, φ⟫_ℝ • u₂ : Lp ℝ 2 ν) : ℝ → ℝ) =ᵐ[ν] _
  filter_upwards [Lp.coeFn_add (⟪cubicConstMode, φ⟫_ℝ • u₁) (⟪cubicSingMode, φ⟫_ℝ • u₂),
    Lp.coeFn_smul ⟪cubicConstMode, φ⟫_ℝ u₁, Lp.coeFn_smul ⟪cubicSingMode, φ⟫_ℝ u₂,
    (memLp_indicator_const_cubic ν).coeFn_toLp, (memLp_indicator_φCubic ν).coeFn_toLp]
    with x hadd hs1 hs2 hc1 hc2
  rw [hadd, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, hc1, hc2, smul_eq_mul,
    smul_eq_mul, cubicExtend_eq_indicator]; by_cases hx : x ∈ cubicDomain <;> simp [hx]
/-- Interior `L²` measure on `cubicDomain = [-99/100, 99/100]`. -/
def cubicInteriorMeasure : Measure ℝ := (volume : Measure ℝ).restrict cubicDomain
/-- Boundary layer `L²` measure on `cubicDomain \ cubicCoreDomain`. -/
def cubicLayerMeasure : Measure ℝ := (volume : Measure ℝ).restrict (cubicDomain \ cubicCoreDomain)
/-- Boundary trace measure `δ_{-99/100} + δ_{99/100}` at the endpoints of `cubicDomain`. -/
def cubicTraceMeasure : Measure ℝ := Measure.dirac (-99 / 100 : ℝ) + Measure.dirac (99 / 100 : ℝ)
private instance instIsFiniteMeasureCubicInterior : IsFiniteMeasure cubicInteriorMeasure :=
  ⟨by rw [cubicInteriorMeasure, Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
private instance instIsFiniteMeasureCubicLayer : IsFiniteMeasure cubicLayerMeasure :=
  ⟨by rw [cubicLayerMeasure, Measure.restrict_apply_univ]
      exact lt_of_le_of_lt (measure_mono sdiff_subset) measure_Icc_lt_top⟩
private instance instIsFiniteMeasureCubicTrace : IsFiniteMeasure cubicTraceMeasure := by
  rw [cubicTraceMeasure]; infer_instance
/-- Pointwise Koopman residual `fCubic x * deriv (cubicExtend φ) x - 1 * cubicExtend φ x`. -/
def cubicResidualFun (φ : CubicBenchRKHS) (x : ℝ) : ℝ :=
  fCubic x * deriv (cubicExtend φ) x - 1 * cubicExtend φ x
private lemma cubicResidualFun_ae_eq_const (φ : CubicBenchRKHS) :
    cubicResidualFun φ =ᵐ[cubicInteriorMeasure] fun _ : ℝ ↦ -⟪cubicConstMode, φ⟫_ℝ := by
  have hae : ∀ᵐ x ∂cubicInteriorMeasure, x ∈ Set.Ioo (-99 / 100 : ℝ) (99 / 100) := by
    rw [cubicInteriorMeasure, cubicDomain, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hae] with x hx
  have hpde := cubic_koopmanPDE (x := x) ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [cubicResidualFun, deriv_cubicExtend_on_Ioo φ hx, cubicExtend_eq_indicator φ x,
    indicator_of_mem (show x ∈ cubicDomain from ⟨hx.1.le, hx.2.le⟩),
    show fCubic x * (⟪cubicSingMode, φ⟫_ℝ * deriv φCubic x) =
      ⟪cubicSingMode, φ⟫_ℝ * (fCubic x * deriv φCubic x) by ring, hpde]; ring
/-- Bounded Koopman residual operator `CubicBenchRKHS →L[ℝ] Lp ℝ 2 cubicInteriorMeasure`. -/
def cubicKoopmanResidualCLM : CubicBenchRKHS →L[ℝ] Lp ℝ 2 cubicInteriorMeasure :=
  -(innerSL ℝ cubicConstMode).smulRight (Lp.const 2 cubicInteriorMeasure (1 : ℝ))
/-- Boundary layer penalty operator `CubicBenchRKHS →L[ℝ] Lp ℝ 2 cubicLayerMeasure`. -/
def cubicBoundaryLayerCLM : CubicBenchRKHS →L[ℝ] Lp ℝ 2 cubicLayerMeasure :=
  cubicEvalToLpCLM cubicLayerMeasure
/-- Boundary trace penalty operator `CubicBenchRKHS →L[ℝ] Lp ℝ 2 cubicTraceMeasure`. -/
def cubicBoundaryTraceCLM : CubicBenchRKHS →L[ℝ] Lp ℝ 2 cubicTraceMeasure :=
  cubicEvalToLpCLM cubicTraceMeasure
/-- Origin-derivative anchor functional `φ ↦ deriv (cubicExtend φ) 0` on `CubicBenchRKHS`. -/
def cubicDerivZeroCLM : CubicBenchRKHS →L[ℝ] ℝ := innerSL ℝ cubicSingMode

/-- **Joint 1D cubic benchmark theorem** on `[-99/100, 99/100]` with core `[-9/10, 9/10]`. -/
theorem cubic_boundaryLions_benchmark {η μPen γc : ℝ} (hη : 0 < η) (hμ : 0 ≤ μPen) (hγc : 0 < γc) :
    Nontrivial CubicBenchRKHS ∧
      (∀ φ, (cubicKoopmanResidualCLM φ : ℝ → ℝ) =ᵐ[cubicInteriorMeasure] cubicResidualFun φ) ∧
      (∀ φ, (cubicBoundaryTraceCLM φ : ℝ → ℝ) =ᵐ[cubicTraceMeasure] cubicExtend φ) ∧
      (∀ φ, (cubicBoundaryLayerCLM φ : ℝ → ℝ) =ᵐ[cubicLayerMeasure] cubicExtend φ) ∧
      LinearMap.ker (cubicKoopmanResidualCLM : CubicBenchRKHS →ₗ[ℝ] Lp ℝ 2 cubicInteriorMeasure) ≠
        ⊥ ∧ cubicKoopmanResidualCLM ≠ 0 ∧ (∀ φ, cubicDerivZeroCLM φ = deriv (cubicExtend φ) 0) ∧
      anchoredBoundaryLionsMinimizer cubicKoopmanResidualCLM cubicBoundaryTraceCLM
        cubicDerivZeroCLM (1 : ℝ) hη μPen γc ≠ 0 ∧
      anchoredBoundaryLionsMinimizer cubicKoopmanResidualCLM cubicBoundaryLayerCLM
        cubicDerivZeroCLM (1 : ℝ) hη μPen γc ≠ 0 ∧
      ∀ x : CubicInteriorDomain,
        hardAnchoredLionsMinimizer cubicKoopmanResidualCLM hη cubicDerivZeroCLM cubicSingMode x =
          φCubic (x : ℝ) := by
  obtain ⟨h00, h01, h11⟩ := cubicModes_orthonormal
  have hsing_ne : cubicSingMode ≠ 0 := fun h0 ↦ by rw [h0, inner_zero_right] at h11; norm_num at h11
  have hae_res (φ : CubicBenchRKHS) :
      (cubicKoopmanResidualCLM φ : ℝ → ℝ) =ᵐ[cubicInteriorMeasure] cubicResidualFun φ := by
    let c1 := Lp.const 2 cubicInteriorMeasure (1 : ℝ)
    change ((-(⟪cubicConstMode, φ⟫_ℝ • c1) : Lp ℝ 2 cubicInteriorMeasure) : ℝ → ℝ) =ᵐ[_] _
    filter_upwards [Lp.coeFn_neg (⟪cubicConstMode, φ⟫_ℝ • c1),
      Lp.coeFn_smul ⟪cubicConstMode, φ⟫_ℝ c1, Lp.coeFn_const 2 cubicInteriorMeasure (1 : ℝ),
      cubicResidualFun_ae_eq_const φ] with x hneg hsmul hconst hres
    rw [hneg, Pi.neg_apply, hsmul, Pi.smul_apply, hconst, Function.const_apply, smul_eq_mul,
      mul_one, hres]
  have hsing_ker : cubicSingMode ∈
      LinearMap.ker (cubicKoopmanResidualCLM : CubicBenchRKHS →ₗ[ℝ] Lp ℝ 2 cubicInteriorMeasure) :=
    LinearMap.mem_ker.mpr (by
      change -(⟪cubicConstMode, cubicSingMode⟫_ℝ • Lp.const 2 cubicInteriorMeasure (1 : ℝ)) = 0
      rw [h01, zero_smul, neg_zero])
  have hker_ne_bot :
      LinearMap.ker (cubicKoopmanResidualCLM : CubicBenchRKHS →ₗ[ℝ] Lp ℝ 2 cubicInteriorMeasure) ≠
        ⊥ := fun hbot ↦ hsing_ne (by rwa [hbot, Submodule.mem_bot] at hsing_ker)
  have hL_ne : cubicKoopmanResidualCLM ≠ 0 := fun h0 ↦ by
    have hc : cubicKoopmanResidualCLM cubicConstMode = 0 := by rw [h0]; rfl
    change -(⟪cubicConstMode, cubicConstMode⟫_ℝ • Lp.const 2 cubicInteriorMeasure (1 : ℝ)) = 0 at hc
    rw [h00, one_smul, neg_eq_zero] at hc
    have hsq := norm_sq_eq_integral_sq_of_ae_eq (Lp.const 2 cubicInteriorMeasure (1 : ℝ))
      (Lp.coeFn_const 2 cubicInteriorMeasure (1 : ℝ))
    have hreal : cubicInteriorMeasure.real Set.univ = 99 / 50 := by
      rw [cubicInteriorMeasure, measureReal_def, Measure.restrict_apply_univ, cubicDomain,
        Real.volume_Icc]; norm_num
    rw [hc, norm_zero, zero_pow two_ne_zero] at hsq
    simp only [Function.const_apply, one_pow, integral_const, smul_eq_mul, mul_one, hreal] at hsq
    norm_num at hsq
  have hderiv0 (φ : CubicBenchRKHS) : cubicDerivZeroCLM φ = deriv (cubicExtend φ) 0 := by
    have hd0 : deriv φCubic 0 = 1 := by
      simpa using (hasDerivAt_φCubic (x := 0) ⟨by norm_num, by norm_num⟩).deriv
    rw [deriv_cubicExtend_on_Ioo φ ⟨by norm_num, by norm_num⟩, hd0, mul_one]; rfl
  have hadj_ne : cubicDerivZeroCLM.adjoint (1 : ℝ) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun w : CubicBenchRKHS ↦ ⟪w, cubicSingMode⟫_ℝ) h0
    rw [adjoint_inner_left, inner_zero_left, RCLike.inner_apply, conj_trivial] at h1
    change ⟪cubicSingMode, cubicSingMode⟫_ℝ * 1 = 0 at h1; rw [h11, mul_one] at h1; norm_num at h1
  have hhard_eq :
      hardAnchoredLionsMinimizer cubicKoopmanResidualCLM hη cubicDerivZeroCLM cubicSingMode =
        cubicSingMode := by
    have hex := (existsUnique_isMinOn_lionsObjective_affine cubicKoopmanResidualCLM hη
      cubicDerivZeroCLM cubicSingMode).2
    refine (hex.unique ⟨rfl, ?_⟩ ⟨hardAnchoredLionsMinimizer_apply_anchor _ hη _ _,
      (existsUnique_isMinOn_lionsObjective_affine _ hη _ _).1⟩).symm
    rw [isMinOn_iff]; intro v hv; rw [Set.mem_ofPred_eq] at hv
    have hv_sing : ⟪cubicSingMode, v⟫_ℝ = 1 := by
      simpa only [cubicDerivZeroCLM, innerSL_apply_apply, h11] using hv
    have hsq : ‖v‖ ^ 2 = ⟪cubicConstMode, v⟫_ℝ ^ 2 + ⟪cubicSingMode, v⟫_ℝ ^ 2 := by
      conv_lhs => rw [← real_inner_self_eq_norm_sq, cubicBenchRKHS_decomp v]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm cubicConstMode cubicSingMode, h00, h01, h11]; ring
    have hnorm_s : ‖cubicSingMode‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, h11]
    have hLs : cubicKoopmanResidualCLM cubicSingMode = 0 := LinearMap.mem_ker.mp hsing_ker
    rw [lionsObjective_def, lionsObjective_def, hLs, norm_zero, zero_pow two_ne_zero, zero_add,
      hnorm_s, mul_one, hsq, hv_sing]
    nlinarith [sq_nonneg ‖cubicKoopmanResidualCLM v‖, sq_nonneg ⟪cubicConstMode, v⟫_ℝ]
  exact ⟨⟨⟨cubicSingMode, 0, hsing_ne⟩⟩, hae_res, cubicEvalToLpCLM_ae_eq cubicTraceMeasure,
    cubicEvalToLpCLM_ae_eq cubicLayerMeasure, hker_ne_bot, hL_ne, hderiv0,
    (anchoredBoundaryLionsMinimizer_properties cubicKoopmanResidualCLM cubicBoundaryTraceCLM
      cubicDerivZeroCLM (1 : ℝ) hη hμ hγc.le).2.2.2.2 hγc hadj_ne,
    (anchoredBoundaryLionsMinimizer_properties cubicKoopmanResidualCLM cubicBoundaryLayerCLM
      cubicDerivZeroCLM (1 : ℝ) hη hμ hγc.le).2.2.2.2 hγc hadj_ne,
    fun x ↦ by rw [hhard_eq, cubicSingMode_apply]⟩
end CubicBenchmark
end Papers.arxiv_2603_06872
