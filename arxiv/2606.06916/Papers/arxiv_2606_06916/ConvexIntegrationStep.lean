module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Gismondi, Kunyi, Ma, Mandon
   Pathak, Alexandru F. Radu, "Non-unique solutions to the periodic gKdV equation",
   arXiv:2606.06916, https://arxiv.org/abs/2606.06916. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_06916.Defs
public import Papers.arxiv_2606_06916.LittlewoodPaley
public import Papers.arxiv_2606_06916.WienerSpace
public import Papers.arxiv_2606_06916.IntermittentSlab
public import Papers.arxiv_2606_06916.Increment
public import Papers.arxiv_2606_06916.ErrorEstimates
public import Papers.arxiv_2606_06916.AbsSummability

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.Analysis.Fourier.AddCircle

/-!
# Relaxed Dispersive Equation, Base Case, and Inductive Proposition

Formalizes the Fourier-mode relaxed dispersive equation `IsRelaxedDispersiveSol`, its weak
formulation (`\eqref{eq:weak_form_relax}`), the base-case construction (`q = 0`, L986–992), and
the full Inductive Proposition (`\label{prop:ind}`, L941–984) both for general odd dispersive
symbols of polynomial order (`\label{sec:other-dispersive-variants}`, L3884–3947) and specialized
to periodic $k$-gKdV.

## Main declarations

* `IsRelaxedDispersiveSol`, `isRelaxedDispersiveSol_def`, `isRelaxedDispersiveSol_gkdvSymbol_iff`,
  `relaxedDispersive_weak_identity`: Fourier-mode relaxed equation for general odd dispersive
  symbols, equivalence with `IsRelaxedGKdVSol` for `gkdvSymbol`, and integration by parts against
  smooth periodic spacetime test functions.
* `inductive_proposition_dispersive`: Inductive Proposition for any odd
  dispersive symbol $\ell$ with $|\ell(\xi)/\xi| \le C_\ell |\xi|^r$ and $s > r + 1$.
* `inductive_proposition`: specialization of `inductive_proposition_dispersive` to periodic
  $k$-gKdV (`\label{prop:ind}`, `s > 3`).

## Source correspondence

* `gkdv.tex` (`arXiv:2606.06916`):
  * Section 4 (`\label{prop:ind}`, L938–992; `\eqref{eq:weak_form_relax}`, L1000–1004).
  * Sections 5.1–5.7 (inductive step assembly, L1079–3352).
  * Sections 6.2–6.3 (`\label{sec:gBO-variant}`,
    L3775–3947).

## Formalization Notes

* Uses shifted stage index `q + 1` (intermittency exponent $\epsilon_{q+2} = 2^{-(q+2)} \le 1/4$)
  at step `q → q + 1` to avoid the `q = 0` frequency-support obstruction
  (`support_cond_fails_at_q_zero` in `Increment.lean`) while preserving the exact frequency annulus
  $2\lambda_{q'-1}^{3/2} < |\xi| < \lambda_{q'}^{3/2}$ for all $q' \ge 0$.
-/

public section
noncomputable section

open Complex MeasureTheory AddCircle Set Filter Topology PeriodicGKdV
open scoped ContDiff ENNReal

namespace Papers.arxiv_2606_06916

/-! ### 0. Shared Helper Lemmas -/

private theorem continuous_eval_slice' (u : SmoothSpacetimeFun) (t : ℝ) :
    Continuous (u.eval t) := by
  rw [← u.slice_eval]; exact (u.slice t).continuous_eval

private theorem integrable_eval_slice' (u : SmoothSpacetimeFun) (t : ℝ) :
    Integrable (u.eval t) circleMeasure :=
  (continuous_eval_slice' u t).integrable_of_hasCompactSupport (.of_compactSpace _)

private theorem realFourierCoeff_sub' {f g : UnitCircle → ℝ}
    (hf : Integrable f circleMeasure) (hg : Integrable g circleMeasure) (ξ : ℤ) :
    realFourierCoeff (fun x ↦ f x - g x) ξ = realFourierCoeff f ξ - realFourierCoeff g ξ := by
  simpa [sub_eq_add_neg, neg_one_mul] using
    (realFourierCoeff_add hf (hg.const_mul (-1)) ξ).trans
      (by rw [realFourierCoeff_smul (-1) g ξ]; simp)

private theorem realFourierCoeff_dx_eq' (u : SmoothSpacetimeFun) (n : ℕ) (t : ℝ) (ξ : ℤ) :
    realFourierCoeff (u.dx n t) ξ =
      (2 * Real.pi * I * (ξ : ℂ)) ^ n * realFourierCoeff (u.eval t) ξ := by
  have hdx : u.dx n t = ((u.slice t).derivN n).eval := by
    have hlift : (u.slice t).liftFun = u.liftFun t := funext fun r ↦ by
      rw [← (u.slice t).eval_coe, u.slice_eval, u.eval_coe]
    ext x; induction x using QuotientAddGroup.induction_on with
    | H r => rw [u.dx_coe, (u.slice t).derivN_eval_coe, hlift]
  rw [hdx, (u.slice t).realFourierCoeff_derivN n ξ, u.slice_eval]

private theorem eq_of_realFourierCoeff_eq_cont' {f g : UnitCircle → ℝ} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ ξ, realFourierCoeff f ξ = realFourierCoeff g ξ) : f = g := by
  have h0 : ContinuousMap.mk (fun x : UnitCircle ↦ ((f x - g x : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp (hf.sub hg)) = 0 :=
    ContinuousMap.eq_zero_of_forall_fourierCoeff_eq_zero _ fun ξ ↦ by
      change fourierCoeff (fun x : UnitCircle ↦ ((f x - g x : ℝ) : ℂ)) ξ = 0
      rw [← realFourierCoeff_apply,
        realFourierCoeff_sub' (hf.integrable_of_hasCompactSupport (.of_compactSpace _))
          (hg.integrable_of_hasCompactSupport (.of_compactSpace _)), h, sub_self]
  ext x; simpa [sub_eq_zero] using congrArg (fun F : C(UnitCircle, ℂ) ↦ F x) h0

private theorem odd_zero {ℓ : ℤ → ℝ} (hodd : ∀ ξ, ℓ (-ξ) = -ℓ ξ) : ℓ 0 = 0 := by
  have h := hodd 0; simp only [neg_zero] at h; linarith

private theorem eLpNorm_toReal_le_of_abs_le {f : UnitCircle → ℝ} (hfc : Continuous f) {p : ℝ≥0∞}
    {M : ℝ} (hM : 0 ≤ M) (hf : ∀ x : UnitCircle, |f x| ≤ M) :
    (eLpNorm f p circleMeasure).toReal ≤ M := by
  have hle : eLpNorm f p circleMeasure ≤ ENNReal.ofReal M :=
    (eLpNorm_le_of_ae_bound hfc.aestronglyMeasurable (C := M) (Eventually.of_forall fun x ↦ by
      simpa [Real.norm_eq_abs] using hf x)).trans_eq (by simp)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hM)

private theorem hasDerivAt_realFourierCoeff_st (u : SmoothSpacetimeFun) (ξ : ℤ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ realFourierCoeff (u.eval s) ξ) (realFourierCoeff (u.dt t) ξ) t := by
  let F : ℝ → ℝ → ℂ := fun s x ↦
    Complex.exp (2 * Real.pi * I * ((-ξ : ℤ) : ℂ) * (x : ℂ)) * (u.liftFun s x : ℂ)
  have hF : ContDiff ℝ ∞ (Function.uncurry F) :=
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)).cexp).mul
      (Complex.ofRealCLM.contDiff.comp u.smooth)
  have hvol : (volume : Measure ℝ) (Set.Ioc (0 : ℝ) 1) ≠ ⊤ := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have heq : (fun s : ℝ ↦ realFourierCoeff (u.eval s) ξ) =
      fun s : ℝ ↦ ∫ x in Set.Ioc (0 : ℝ) 1, F s x := funext fun s ↦ by
    rw [realFourierCoeff_apply, fourierCoeff_eq_intervalIntegral _ ξ 0, div_one, one_smul,
      zero_add, intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
    rw [smul_eq_mul, fourier_coe_apply, Complex.ofReal_one, div_one, u.eval_coe]
  have hderiv := (hasFDerivAt_integral_of_contDiffOn (μ := volume) (f := F) (x₀ := t)
    (u := Set.univ) Filter.univ_mem isCompact_Icc hvol Set.Ioc_subset_Icc_self
    ((hF.of_le (by simp)).contDiffOn)).hasDerivAt
  rw [heq]; convert hderiv using 1
  rw [ContinuousLinearMap.integral_apply]
  · rw [realFourierCoeff_apply, fourierCoeff_eq_intervalIntegral _ ξ 0, div_one, one_smul,
      zero_add, intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
    rw [smul_eq_mul, fourier_coe_apply, Complex.ofReal_one, div_one, u.dt_coe]
    have hdu : DifferentiableAt ℝ (fun s ↦ u.liftFun s x) t :=
      ((u.smooth.comp (contDiff_id.prodMk (contDiff_const (c := x)))).differentiable
        (by simp)).differentiableAt
    have hFc := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hdu.hasDerivAt).const_mul
      (Complex.exp (2 * Real.pi * I * ((-ξ : ℤ) : ℂ) * (x : ℂ)))
    rw [show (fun s ↦ F s x) = fun s ↦
        Complex.exp (2 * Real.pi * I * ((-ξ : ℤ) : ℂ) * (x : ℂ)) *
          (Complex.ofRealCLM ∘ fun y ↦ u.liftFun y x) s from rfl, hFc.hasFDerivAt.fderiv]
    simp
  · have h2 := (((hF.of_le (by simp)).contDiffOn
      (s := Set.univ ×ˢ Set.Icc (0 : ℝ) 1)).fderiv_left isOpen_univ (n := 0)).continuousOn
    exact ((h2.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hx ↦
      ⟨trivial, hx⟩).integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self

private theorem exists_freqBox_of_rad {u : SmoothSpacetimeFun}
    (hu : ∃ R : ℝ, ∀ (t : ℝ) (ξ : ℤ), R < |(ξ : ℝ)| → realFourierCoeff (u.eval t) ξ = 0) :
    ∃ S : Finset ℤ, ∀ (t : ℝ) (ξ : ℤ), ξ ∉ S → realFourierCoeff (u.eval t) ξ = 0 := by
  obtain ⟨R, hR⟩ := hu
  refine ⟨Finset.Icc (-⌈max R 0⌉) ⌈max R 0⌉, fun t ξ hξ ↦ hR t ξ ?_⟩
  simp only [Finset.mem_Icc, not_and_or, not_le] at hξ
  have h1 : (⌈max R 0⌉ : ℤ) < |ξ| := by
    rcases hξ with hlt | hgt
    · exact lt_of_lt_of_le (by omega) (neg_le_abs ξ)
    · exact lt_of_lt_of_le hgt (le_abs_self ξ)
  exact (le_max_left R 0).trans_lt ((Int.le_ceil (max R 0)).trans_lt
    (by rw [← Int.cast_abs]; exact_mod_cast h1))

/-! ### 1. Relaxed Dispersive Equation and Weak Formulation -/

/-- Fourier-mode relaxed dispersive equation
$\partial_t \hat{u}(t,\xi) + i\ell(\xi)\hat{u}(t,\xi) + \sigma \widehat{\partial_x(u^k)}(t,\xi)
= \widehat{\partial_x E}(t,\xi)$. -/
def IsRelaxedDispersiveSol (k : ℕ) (σ : ℝ) (ℓ : ℤ → ℝ) (u E : SmoothSpacetimeFun) : Prop :=
  ∀ t : ℝ, ∀ ξ : ℤ,
    realFourierCoeff (u.dt t) ξ + I * (ℓ ξ : ℂ) * realFourierCoeff (u.eval t) ξ +
      (σ : ℂ) * realFourierCoeff ((u.pow k).dx 1 t) ξ =
    realFourierCoeff (E.dx 1 t) ξ

/-- Definitional unfolding of `IsRelaxedDispersiveSol`. -/
theorem isRelaxedDispersiveSol_def (k : ℕ) (σ : ℝ) (ℓ : ℤ → ℝ) (u E : SmoothSpacetimeFun) :
    IsRelaxedDispersiveSol k σ ℓ u E ↔
      ∀ t : ℝ, ∀ ξ : ℤ,
        realFourierCoeff (u.dt t) ξ + I * (ℓ ξ : ℂ) * realFourierCoeff (u.eval t) ξ +
          (σ : ℂ) * realFourierCoeff ((u.pow k).dx 1 t) ξ =
        realFourierCoeff (E.dx 1 t) ξ :=
  Iff.rfl

/-- For the Airy symbol `gkdvSymbol`, `IsRelaxedDispersiveSol` is equivalent to
`IsRelaxedGKdVSol`. -/
theorem isRelaxedDispersiveSol_gkdvSymbol_iff (k : ℕ) (σ : ℝ) (u E : SmoothSpacetimeFun) :
    IsRelaxedDispersiveSol k σ gkdvSymbol u E ↔ IsRelaxedGKdVSol k σ u E := by
  have hdx3 : ∀ (t : ℝ) (ξ : ℤ),
      realFourierCoeff (u.dx 3 t) ξ = I * (gkdvSymbol ξ : ℂ) * realFourierCoeff (u.eval t) ξ := by
    intro t ξ; rw [realFourierCoeff_dx_eq']; congr 1
    simp only [gkdvSymbol_apply, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_intCast]
    have hI3 : (I : ℂ) ^ 3 = -I := by rw [pow_succ, Complex.I_sq]; ring
    calc (2 * (Real.pi : ℂ) * I * (ξ : ℂ)) ^ 3
        = (2 * (Real.pi : ℂ) * (ξ : ℂ)) ^ 3 * (I : ℂ) ^ 3 := by ring
      _ = (2 * (Real.pi : ℂ) * (ξ : ℂ)) ^ 3 * (-I) := by rw [hI3]
      _ = I * -((2 * (Real.pi : ℂ) * (ξ : ℂ)) ^ 3) := by ring
  have hpow_dx : ∀ (t x : ℝ),
      (u.pow k).dx 1 t (x : UnitCircle) =
        (k : ℝ) * (u.liftFun t x) ^ (k - 1) * u.dx 1 t (x : UnitCircle) := fun t x ↦ by
    rw [SmoothSpacetimeFun.dx_coe, SmoothSpacetimeFun.dx_coe, iteratedDeriv_one, iteratedDeriv_one]
    have hdu : HasDerivAt (u.liftFun t) (deriv (u.liftFun t) x) x :=
      ((u.smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) x).hasDerivAt
    have hfn : (u.pow k).liftFun t = fun y ↦ (u.liftFun t y) ^ k := funext fun y ↦ by
      rw [← SmoothSpacetimeFun.eval_coe, SmoothSpacetimeFun.pow_eval, SmoothSpacetimeFun.eval_coe]
    rw [hfn]; exact (hdu.pow k).deriv
  have hcont_lhs : ∀ t : ℝ, Continuous (fun x : UnitCircle ↦
      u.dt t x + u.dx 3 t x + σ * (u.pow k).dx 1 t x) := fun t ↦ by
    have h1 : Continuous (u.dt t) := by rw [← u.dtFun_eval]; exact continuous_eval_slice' u.dtFun t
    have h2 : Continuous (u.dx 3 t) := by
      rw [← u.dxFun_eval]; exact continuous_eval_slice' (u.dxFun 3) t
    have h3 : Continuous ((u.pow k).dx 1 t) := by
      rw [← (u.pow k).dxFun_eval]; exact continuous_eval_slice' ((u.pow k).dxFun 1) t
    exact (h1.add h2).add (continuous_const.mul h3)
  have hcont_rhs : ∀ t : ℝ, Continuous (E.dx 1 t) := fun t ↦ by
    rw [← E.dxFun_eval]; exact continuous_eval_slice' (E.dxFun 1) t
  have hfc_lhs : ∀ (t : ℝ) (ξ : ℤ),
      realFourierCoeff (fun x ↦ u.dt t x + u.dx 3 t x + σ * (u.pow k).dx 1 t x) ξ =
        realFourierCoeff (u.dt t) ξ + I * (gkdvSymbol ξ : ℂ) * realFourierCoeff (u.eval t) ξ +
          (σ : ℂ) * realFourierCoeff ((u.pow k).dx 1 t) ξ := fun t ξ ↦ by
    have hi1 : Integrable (u.dt t) circleMeasure := by
      rw [← u.dtFun_eval]; exact integrable_eval_slice' u.dtFun t
    have hi2 : Integrable (u.dx 3 t) circleMeasure := by
      rw [← u.dxFun_eval]; exact integrable_eval_slice' (u.dxFun 3) t
    have hi3 : Integrable ((u.pow k).dx 1 t) circleMeasure := by
      rw [← (u.pow k).dxFun_eval]; exact integrable_eval_slice' ((u.pow k).dxFun 1) t
    have h1 := realFourierCoeff_add (f := fun x ↦ u.dt t x + u.dx 3 t x)
      (g := fun x ↦ σ * (u.pow k).dx 1 t x) (hi1.add hi2) (hi3.const_mul σ) ξ
    rw [h1, realFourierCoeff_add hi1 hi2, realFourierCoeff_smul, hdx3]
  rw [isRelaxedGKdVSol_def, isRelaxedDispersiveSol_def]
  constructor
  · intro hrel t x
    have heq : (fun y : UnitCircle ↦ u.dt t y + u.dx 3 t y + σ * (u.pow k).dx 1 t y) =
        E.dx 1 t := eq_of_realFourierCoeff_eq_cont' (hcont_lhs t) (hcont_rhs t) fun ξ ↦ by
      rw [hfc_lhs t ξ, hrel t ξ]
    have hpt := congrFun heq (x : UnitCircle); rw [hpow_dx t x] at hpt; linarith
  · intro hgkdv t ξ
    have heq : (fun y : UnitCircle ↦ u.dt t y + u.dx 3 t y + σ * (u.pow k).dx 1 t y) =
        E.dx 1 t := by
      ext y; induction y using QuotientAddGroup.induction_on with
      | H r => rw [hpow_dx t r]; linarith [hgkdv t r]
    rw [← hfc_lhs t ξ, heq]

private theorem realFourierCoeff_pow_eq_tsum (k : ℕ) (u : SmoothSpacetimeFun)
    {S : Finset ℤ} (hS : ∀ (t : ℝ) (ξ : ℤ), ξ ∉ S → realFourierCoeff (u.eval t) ξ = 0)
    (t : TimeIcc) (η : ℤ) :
    realFourierCoeff ((u.pow k).eval t.1) η =
      ∑' ξ : {ξ : Fin k → ℤ // ∑ i, ξ i = η}, ∏ i, u.toTimeCoeff (ξ.1 i) t := by
  simp_rw [SmoothSpacetimeFun.toTimeCoeff_apply]
  induction k generalizing η with
  | zero =>
    have h0 : (u.pow 0).eval t.1 = fun _ ↦ (1 : ℝ) := funext fun _ ↦ by simp
    rw [h0, realFourierCoeff_const]
    by_cases hη : η = 0
    · subst hη
      let x0 : {ξ : Fin 0 → ℤ // ∑ i, ξ i = 0} := ⟨Fin.elim0, by simp⟩
      rw [ite_eq_left_iff.2 fun h ↦ absurd rfl h, tsum_eq_single x0]
      · simp
      · intro y hy; exact absurd (Subtype.ext (funext fun i ↦ i.elim0)) hy
    · rw [ite_eq_right_iff.2 fun h ↦ absurd h hη]
      have : IsEmpty {ξ : Fin 0 → ℤ // ∑ i, ξ i = η} := ⟨fun y ↦ hη (by simpa using y.2.symm)⟩
      exact tsum_empty.symm
  | succ m ih =>
    have hev : (u.pow (m + 1)).eval t.1 = fun x ↦ ((u.pow m).slice t.1).eval x *
        (u.slice t.1).eval x := funext fun x ↦ by
      rw [SmoothSpacetimeFun.pow_eval, pow_succ, SmoothSpacetimeFun.slice_eval,
        SmoothSpacetimeFun.slice_eval, SmoothSpacetimeFun.pow_eval]
    rw [hev, realFourierCoeff_mul, fourierConv_def]
    simp_rw [SmoothSpacetimeFun.slice_eval, ih]
    let snocZ : (Fin m → ℤ) → ℤ → (Fin (m + 1) → ℤ) := Fin.snoc (α := fun _ ↦ ℤ)
    let e : (Σ ζ : ℤ, {ξ : Fin m → ℤ // ∑ i, ξ i = η - ζ}) ≃
        {ξ : Fin (m + 1) → ℤ // ∑ i, ξ i = η} :=
      { toFun := fun p ↦ ⟨snocZ p.2.1 p.1, by
          rw [Fin.sum_univ_castSucc]; simp [snocZ, p.2.2]⟩
        invFun := fun ξ ↦ ⟨ξ.1 (Fin.last m), ⟨Fin.init ξ.1, by
          have := ξ.2; rw [Fin.sum_univ_castSucc] at this
          dsimp [Fin.init]; linarith⟩⟩
        left_inv := fun ⟨ζ, ⟨ξ, hξ⟩⟩ ↦ by
          have h1 : snocZ ξ ζ (Fin.last m) = ζ := by
            dsimp [snocZ]; exact Fin.snoc_last (α := fun _ ↦ ℤ) ζ ξ
          refine Sigma.ext h1 ?_
          exact (Subtype.heq_iff_coe_eq (fun _ ↦ by dsimp only; rw [h1])).2
            (funext fun i ↦ by
              dsimp [snocZ, Fin.init]; exact Fin.snoc_castSucc (α := fun _ ↦ ℤ) ζ ξ i)
        right_inv := fun ⟨ξ, hξ⟩ ↦ Subtype.ext (Fin.snoc_init_self ξ) }
    let B : Finset (Fin (m + 1) → ℤ) := Fintype.piFinset fun _ : Fin (m + 1) ↦ S
    have hprod_zero : ∀ ξ : Fin (m + 1) → ℤ, ξ ∉ B →
        (∏ i, realFourierCoeff (u.eval t.1) (ξ i)) = 0 := by
      intro ξ hξ; rw [Fintype.mem_piFinset] at hξ; push Not at hξ; obtain ⟨i₀, hi₀⟩ := hξ
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (hS t.1 _ hi₀)
    have hsnoc_prod : ∀ (ζ : ℤ) (ξ : Fin m → ℤ),
        (∏ i : Fin (m + 1), realFourierCoeff (u.eval t.1) (snocZ ξ ζ i)) =
          (∏ i : Fin m, realFourierCoeff (u.eval t.1) (ξ i)) *
            realFourierCoeff (u.eval t.1) ζ := fun ζ ξ ↦ by
      rw [Fin.prod_univ_castSucc]; simp [snocZ]
    have hsum_eq : (∑' ξ : {ξ : Fin (m + 1) → ℤ // ∑ i, ξ i = η},
          ∏ i, realFourierCoeff (u.eval t.1) (ξ.1 i)) =
        ∑' p : (Σ ζ : ℤ, {ξ : Fin m → ℤ // ∑ i, ξ i = η - ζ}),
          (∏ i, realFourierCoeff (u.eval t.1) (p.2.1 i)) * realFourierCoeff (u.eval t.1) p.1 := by
      rw [← e.tsum_eq]; exact tsum_congr fun ⟨ζ, ⟨ξ, _⟩⟩ ↦ hsnoc_prod ζ ξ
    rw [hsum_eq]
    have hsumm : Summable fun p : (Σ ζ : ℤ, {ξ : Fin m → ℤ // ∑ i, ξ i = η - ζ}) ↦
        (∏ i, realFourierCoeff (u.eval t.1) (p.2.1 i)) * realFourierCoeff (u.eval t.1) p.1 :=
      (e.summable_iff.2 (summable_of_ne_finset_zero (s := B.subtype fun ξ ↦ ∑ i, ξ i = η)
        fun ξ hξ ↦ hprod_zero ξ.1 fun hmem ↦ hξ (Finset.mem_subtype.2 hmem))).congr
          fun ⟨ζ, ⟨ξ, _⟩⟩ ↦ hsnoc_prod ζ ξ
    rw [hsumm.tsum_sigma']
    · exact tsum_congr fun ζ ↦ (tsum_mul_right).symm
    · intro ζ
      let Bm : Finset (Fin m → ℤ) := Fintype.piFinset fun _ : Fin m ↦ S
      refine summable_of_ne_finset_zero (s := Bm.subtype fun ξ ↦ ∑ i, ξ i = η - ζ) fun ξ hξ ↦ ?_
      have hnot : ξ.1 ∉ Bm := fun hmem ↦ hξ (Finset.mem_subtype.2 hmem)
      rw [Fintype.mem_piFinset] at hnot; push Not at hnot; obtain ⟨i₀, hi₀⟩ := hnot
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (hS t.1 _ hi₀), zero_mul]

/-- Integration by parts for a smooth solution `(u, E)` of `IsRelaxedDispersiveSol` against any
test function `φ : SmoothPeriodicTimeTestFun 1`, yielding `\eqref{eq:weak_form_relax}` in Fourier
pairing form. -/
theorem relaxedDispersive_weak_identity {k : ℕ} {σ : ℝ} {ℓ : ℤ → ℝ}
    (hodd : ∀ ξ, ℓ (-ξ) = -ℓ ξ) {u E : SmoothSpacetimeFun}
    (hrel : IsRelaxedDispersiveSol k σ ℓ u E)
    (hu_supp : ∃ R : ℝ, ∀ (t : ℝ) (ξ : ℤ), R < |(ξ : ℝ)| → realFourierCoeff (u.eval t) ξ = 0)
    (hu0 : u.eval 0 = 0) (φ : SmoothPeriodicTimeTestFun 1) :
    (∫ t in (0 : ℝ)..1,
      if ht : t ∈ Set.Icc (0 : ℝ) 1 then
        fourierPairing (fun ξ ↦ realFourierCoeff (u.eval t) ξ) (realFourierCoeff (φ.dt t)) +
        dotFourierPairing (fun ξ ↦ realFourierCoeff (u.eval t) ξ)
          (fun ξ ↦ I * (ℓ ξ : ℂ) * realFourierCoeff (φ.eval t) ξ) +
        σ * dotFourierPairing
          (fun η ↦ nonZeroFourierProdCoeff k (fun _ ↦ u.toTimeCoeff) η ⟨t, ht⟩)
          (realFourierCoeff (φ.dx 1 t))
      else 0) =
    ∫ t in (0 : ℝ)..1,
      if _ : t ∈ Set.Icc (0 : ℝ) 1 then
        dotFourierPairing (fun ξ ↦ realFourierCoeff (E.eval t) ξ) (realFourierCoeff (φ.dx 1 t))
      else 0 := by
  obtain ⟨S, hS⟩ := exists_freqBox_of_rad hu_supp
  let ψ : SmoothSpacetimeFun := testFunToSmoothSpacetime φ
  have hℓ0 : ℓ 0 = 0 := odd_zero hodd
  have hdom_pair : ∀ (f g : SmoothSpacetimeFun),
      Summable fun ξ : ℤ ↦ ‖f.toTimeCoeff ξ‖ * ‖g.toTimeCoeff ξ‖ := fun f g ↦ by
    have hfg : Summable fun ξ : ℤ ↦ ‖f.toTimeCoeff ξ‖ := by
      have h := (memWienerST_def 0 f.toTimeCoeff).1 (f.memWienerST 0)
      simpa using h
    obtain ⟨Mg, hMg, hg⟩ := g.exists_sup_bound
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun ξ ↦ ?_) (hfg.mul_right Mg)
    refine mul_le_mul_of_nonneg_left ((ContinuousMap.norm_le _ hMg).2 fun t ↦ ?_) (norm_nonneg _)
    rw [SmoothSpacetimeFun.toTimeCoeff_apply]
    exact (norm_realFourierCoeff_le (g.eval t.1) ξ).trans <|
      (integral_mono ((continuous_eval_slice' g t.1).abs.integrable_of_hasCompactSupport
        (.of_compactSpace _)) (integrable_const Mg) (hg t.1 t.2)).trans_eq (by simp)
  have hdom_ℓ : Summable fun ξ : ℤ ↦ ‖u.toTimeCoeff ξ‖ * (|ℓ ξ| * ‖ψ.toTimeCoeff ξ‖) := by
    refine summable_of_ne_finset_zero (s := S) fun ξ hξ ↦ ?_
    have h0 : u.toTimeCoeff ξ = 0 := by
      ext t; rw [SmoothSpacetimeFun.toTimeCoeff_apply, ContinuousMap.zero_apply]; exact hS t.1 ξ hξ
    simp [h0]
  have hswap : ∀ (F : ℤ → ℝ → ℂ) (B : ℤ → ℝ), (∀ ξ, Continuous (F ξ)) →
      (∀ ξ t, t ∈ Set.Icc (0 : ℝ) 1 → ‖F ξ t‖ ≤ B ξ) → Summable B →
      (∫ t in (0 : ℝ)..1, (∑' ξ : ℤ, F ξ t).re) =
        (∑' ξ : ℤ, ∫ t in (0 : ℝ)..1, F ξ t).re := by
    intro F B hFc hFB hBs
    have hint_F : ∀ ξ, IntegrableOn (F ξ) (Set.Ioc (0 : ℝ) 1) volume := fun ξ ↦
      ((hFc ξ).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
    have hdom_int : Summable fun ξ : ℤ ↦ ∫ t in Set.Ioc (0 : ℝ) 1, ‖F ξ t‖ :=
      Summable.of_nonneg_of_le
        (fun _ ↦ setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _)
        (fun ξ ↦ (setIntegral_mono_on (hint_F ξ).norm (integrableOn_const (by simp))
          measurableSet_Ioc fun t ht ↦ hFB ξ t (Set.Ioc_subset_Icc_self ht)).trans_eq (by simp)) hBs
    have htsum_int : IntegrableOn (fun t ↦ ∑' ξ : ℤ, F ξ t) (Set.Ioc (0 : ℝ) 1) volume := by
      refine Integrable.mono' (integrableOn_const (C := ∑' ξ, B ξ) (by simp))
        (Measurable.aestronglyMeasurable (Measurable.tsum fun ξ ↦ (hFc ξ).measurable)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hs' := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun ξ ↦ hFB ξ t (Set.Ioc_subset_Icc_self ht)) hBs
      exact (norm_tsum_le_tsum_norm hs').trans
        (hs'.tsum_le_tsum (fun ξ ↦ hFB ξ t (Set.Ioc_subset_Icc_self ht)) hBs)
    rw [intervalIntegral.integral_of_le zero_le_one,
      show (fun t ↦ (∑' ξ : ℤ, F ξ t).re) = fun t ↦ Complex.reCLM (∑' ξ : ℤ, F ξ t) from rfl,
      Complex.reCLM.integral_comp_comm htsum_int,
      ← integral_tsum_of_summable_integral_norm hint_F hdom_int]
    simp_rw [intervalIntegral.integral_of_le zero_le_one]; rfl
  let F1 : ℤ → ℝ → ℂ := fun ξ t ↦
    realFourierCoeff (u.eval t) ξ * starRingEnd ℂ (realFourierCoeff (φ.dt t) ξ)
  let F2 : ℤ → ℝ → ℂ := fun ξ t ↦ if ξ = 0 then 0 else realFourierCoeff (u.eval t) ξ *
    starRingEnd ℂ (I * (ℓ ξ : ℂ) * realFourierCoeff (φ.eval t) ξ)
  let F3 : ℤ → ℝ → ℂ := fun ξ t ↦ if ξ = 0 then 0 else (σ : ℂ) *
    realFourierCoeff ((u.pow k).eval t) ξ * starRingEnd ℂ (realFourierCoeff (φ.dx 1 t) ξ)
  let F4 : ℤ → ℝ → ℂ := fun ξ t ↦ if ξ = 0 then 0 else
    realFourierCoeff (E.eval t) ξ * starRingEnd ℂ (realFourierCoeff (φ.dx 1 t) ξ)
  have hcont_fc : ∀ (f : SmoothSpacetimeFun) (ξ : ℤ),
      Continuous (fun t : ℝ ↦ realFourierCoeff (f.eval t) ξ) := fun f ξ ↦
    continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_realFourierCoeff_st f ξ t).continuousAt
  have hF1c : ∀ ξ, Continuous (F1 ξ) := fun ξ ↦ by
    dsimp [F1]; simp_rw [← testFunToSmoothSpacetime_dt, ← SmoothSpacetimeFun.dtFun_eval]
    exact (hcont_fc u ξ).mul (Complex.conjCLE.continuous.comp (hcont_fc ψ.dtFun ξ))
  have hF2c : ∀ ξ, Continuous (F2 ξ) := fun ξ ↦ by
    dsimp [F2]; split_ifs
    · exact continuous_const
    · simp_rw [← testFunToSmoothSpacetime_eval]
      exact (hcont_fc u ξ).mul (Complex.conjCLE.continuous.comp
        (continuous_const.mul (hcont_fc ψ ξ)))
  have hF3c : ∀ ξ, Continuous (F3 ξ) := fun ξ ↦ by
    dsimp [F3]; split_ifs
    · exact continuous_const
    · simp_rw [← testFunToSmoothSpacetime_dx, ← SmoothSpacetimeFun.dxFun_eval]
      exact (continuous_const.mul (hcont_fc (u.pow k) ξ)).mul
        (Complex.conjCLE.continuous.comp (hcont_fc (ψ.dxFun 1) ξ))
  have hF4c : ∀ ξ, Continuous (F4 ξ) := fun ξ ↦ by
    dsimp [F4]; split_ifs
    · exact continuous_const
    · simp_rw [← testFunToSmoothSpacetime_dx, ← SmoothSpacetimeFun.dxFun_eval]
      exact (hcont_fc E ξ).mul (Complex.conjCLE.continuous.comp (hcont_fc (ψ.dxFun 1) ξ))
  have hcoeff_le : ∀ (f : SmoothSpacetimeFun) (ξ : ℤ) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
      ‖realFourierCoeff (f.eval t) ξ‖ ≤ ‖f.toTimeCoeff ξ‖ := fun f ξ t ht ↦ by
    rw [← SmoothSpacetimeFun.toTimeCoeff_apply f ξ ⟨t, ht⟩]
    exact ContinuousMap.norm_coe_le_norm (f.toTimeCoeff ξ) ⟨t, ht⟩
  have hF1b : ∀ ξ t, t ∈ Set.Icc (0 : ℝ) 1 →
      ‖F1 ξ t‖ ≤ ‖u.toTimeCoeff ξ‖ * ‖ψ.dtFun.toTimeCoeff ξ‖ := fun ξ t ht ↦ by
    dsimp [F1]; rw [norm_mul, starRingEnd_apply, norm_star, ← testFunToSmoothSpacetime_dt,
      ← SmoothSpacetimeFun.dtFun_eval]
    exact mul_le_mul (hcoeff_le u ξ t ht) (hcoeff_le ψ.dtFun ξ t ht) (norm_nonneg _) (norm_nonneg _)
  have hF2b : ∀ ξ t, t ∈ Set.Icc (0 : ℝ) 1 →
      ‖F2 ξ t‖ ≤ ‖u.toTimeCoeff ξ‖ * (|ℓ ξ| * ‖ψ.toTimeCoeff ξ‖) := fun ξ t ht ↦ by
    dsimp [F2]; split_ifs
    · rw [norm_zero]; positivity
    · rw [norm_mul, starRingEnd_apply, norm_star, norm_mul, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, ← testFunToSmoothSpacetime_eval]
      exact mul_le_mul (hcoeff_le u ξ t ht)
        (mul_le_mul_of_nonneg_left (hcoeff_le ψ ξ t ht) (abs_nonneg _))
        (by positivity) (norm_nonneg _)
  have hF3b : ∀ ξ t, t ∈ Set.Icc (0 : ℝ) 1 →
      ‖F3 ξ t‖ ≤ |σ| * (‖(u.pow k).toTimeCoeff ξ‖ * ‖(ψ.dxFun 1).toTimeCoeff ξ‖) := fun ξ t ht ↦ by
    dsimp [F3]; split_ifs
    · rw [norm_zero]; positivity
    · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, starRingEnd_apply, norm_star,
        ← testFunToSmoothSpacetime_dx, ← SmoothSpacetimeFun.dxFun_eval, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hcoeff_le (u.pow k) ξ t ht)
        (hcoeff_le (ψ.dxFun 1) ξ t ht) (norm_nonneg _) (norm_nonneg _)) (abs_nonneg _)
  have hF4b : ∀ ξ t, t ∈ Set.Icc (0 : ℝ) 1 →
      ‖F4 ξ t‖ ≤ ‖E.toTimeCoeff ξ‖ * ‖(ψ.dxFun 1).toTimeCoeff ξ‖ := fun ξ t ht ↦ by
    dsimp [F4]; split_ifs
    · rw [norm_zero]; positivity
    · rw [norm_mul, starRingEnd_apply, norm_star, ← testFunToSmoothSpacetime_dx,
        ← SmoothSpacetimeFun.dxFun_eval]
      exact mul_le_mul (hcoeff_le E ξ t ht) (hcoeff_le (ψ.dxFun 1) ξ t ht)
        (norm_nonneg _) (norm_nonneg _)
  have hL_eq : (∫ t in (0 : ℝ)..1,
      if ht : t ∈ Set.Icc (0 : ℝ) 1 then
        fourierPairing (fun ξ ↦ realFourierCoeff (u.eval t) ξ) (realFourierCoeff (φ.dt t)) +
        dotFourierPairing (fun ξ ↦ realFourierCoeff (u.eval t) ξ)
          (fun ξ ↦ I * (ℓ ξ : ℂ) * realFourierCoeff (φ.eval t) ξ) +
        σ * dotFourierPairing
          (fun η ↦ nonZeroFourierProdCoeff k (fun _ ↦ u.toTimeCoeff) η ⟨t, ht⟩)
          (realFourierCoeff (φ.dx 1 t))
      else 0) = (∫ t in (0 : ℝ)..1, (∑' ξ : ℤ, (F1 ξ t + F2 ξ t + F3 ξ t)).re) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht; simp only [ht, ↓reduceDIte]
    have hs1 := Summable.of_norm_bounded (hdom_pair u ψ.dtFun) fun ξ ↦ hF1b ξ t ht
    have hs2 := Summable.of_norm_bounded hdom_ℓ fun ξ ↦ hF2b ξ t ht
    have hs3 := Summable.of_norm_bounded ((hdom_pair (u.pow k) (ψ.dxFun 1)).mul_left |σ|)
      fun ξ ↦ hF3b ξ t ht
    rw [(hs1.add hs2).tsum_add hs3, hs1.tsum_add hs2, Complex.add_re, Complex.add_re,
      fourierPairing_def, dotFourierPairing_def, dotFourierPairing_def]
    congr 1
    rw [show σ * (∑' η : ℤ, if η = 0 then (0 : ℂ) else
        nonZeroFourierProdCoeff k (fun _ ↦ u.toTimeCoeff) η ⟨t, ht⟩ *
          starRingEnd ℂ (realFourierCoeff (φ.dx 1 t) η)).re =
      ((σ : ℂ) * ∑' η : ℤ, if η = 0 then (0 : ℂ) else
        nonZeroFourierProdCoeff k (fun _ ↦ u.toTimeCoeff) η ⟨t, ht⟩ *
          starRingEnd ℂ (realFourierCoeff (φ.dx 1 t) η)).re by simp, ← tsum_mul_left]
    congr 1; refine tsum_congr fun η ↦ ?_
    dsimp [F3]; split_ifs with hη
    · simp
    · rw [nonZeroFourierProdCoeff_of_ne_zero k _ hη, ← realFourierCoeff_pow_eq_tsum k u hS ⟨t, ht⟩,
        mul_assoc]
  have hR_eq : (∫ t in (0 : ℝ)..1,
      if _ : t ∈ Set.Icc (0 : ℝ) 1 then
        dotFourierPairing (fun ξ ↦ realFourierCoeff (E.eval t) ξ) (realFourierCoeff (φ.dx 1 t))
      else 0) = (∫ t in (0 : ℝ)..1, (∑' ξ : ℤ, F4 ξ t).re) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht; simp only [ht, ↓reduceDIte, dotFourierPairing_def]; rfl
  rw [hL_eq, hR_eq,
    hswap (fun ξ t ↦ F1 ξ t + F2 ξ t + F3 ξ t)
      (fun ξ ↦ ‖u.toTimeCoeff ξ‖ * ‖ψ.dtFun.toTimeCoeff ξ‖ +
        ‖u.toTimeCoeff ξ‖ * (|ℓ ξ| * ‖ψ.toTimeCoeff ξ‖) +
        |σ| * (‖(u.pow k).toTimeCoeff ξ‖ * ‖(ψ.dxFun 1).toTimeCoeff ξ‖))
      (fun ξ ↦ ((hF1c ξ).add (hF2c ξ)).add (hF3c ξ))
      (fun ξ t ht ↦ (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (hF1b ξ t ht) (hF2b ξ t ht))) (hF3b ξ t ht)))
      (((hdom_pair u ψ.dtFun).add hdom_ℓ).add ((hdom_pair (u.pow k) (ψ.dxFun 1)).mul_left |σ|)),
    hswap F4 (fun ξ ↦ ‖E.toTimeCoeff ξ‖ * ‖(ψ.dxFun 1).toTimeCoeff ξ‖) hF4c hF4b
      (hdom_pair E (ψ.dxFun 1))]
  congr 1; refine tsum_congr fun ξ ↦ ?_
  have hcont_u' : Continuous (fun t ↦ realFourierCoeff (u.dt t) ξ *
      starRingEnd ℂ (realFourierCoeff (φ.eval t) ξ)) := by
    simp_rw [← u.dtFun_eval, ← testFunToSmoothSpacetime_eval]
    exact (hcont_fc u.dtFun ξ).mul (Complex.conjCLE.continuous.comp (hcont_fc ψ ξ))
  have hibp : ∫ t in (0 : ℝ)..1, F1 ξ t =
      -(∫ t in (0 : ℝ)..1, realFourierCoeff (u.dt t) ξ *
        starRingEnd ℂ (realFourierCoeff (φ.eval t) ξ)) := by
    have hder : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s ↦ realFourierCoeff (u.eval s) ξ *
          starRingEnd ℂ (realFourierCoeff (φ.eval s) ξ))
          (realFourierCoeff (u.dt t) ξ * starRingEnd ℂ (realFourierCoeff (φ.eval t) ξ) + F1 ξ t)
          t := fun t _ ↦ by
      have h1 := hasDerivAt_realFourierCoeff_st u ξ t
      have h2' := hasDerivAt_realFourierCoeff_st ψ ξ t
      dsimp only [ψ] at h2'
      simp_rw [testFunToSmoothSpacetime_eval, testFunToSmoothSpacetime_dt] at h2'
      exact h1.mul (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t h2')
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((hcont_u'.add (hF1c ξ)).intervalIntegrable 0 1)
    have hfc0 : ∀ f : UnitCircle → ℝ, f = 0 → realFourierCoeff f ξ = 0 := fun f hf ↦ by
      rw [hf, show (0 : UnitCircle → ℝ) = fun _ ↦ (0 : ℝ) from rfl, realFourierCoeff_const]
      split_ifs
      · exact Complex.ofReal_zero
      · rfl
    have h1_0 : realFourierCoeff (φ.eval 1) ξ = 0 := hfc0 (φ.eval 1) <| by
      ext x; induction x using QuotientAddGroup.induction_on with
      | H r => rw [φ.eval_coe, φ.vanish_top 1 r le_rfl]; rfl
    rw [h1_0, hfc0 (u.eval 0) hu0, map_zero, mul_zero, zero_mul, sub_self,
      intervalIntegral.integral_add (hcont_u'.intervalIntegrable 0 1)
        ((hF1c ξ).intervalIntegrable 0 1)] at hftc
    exact eq_neg_of_add_eq_zero_right hftc
  have hmode : ∀ t : ℝ, -(realFourierCoeff (u.dt t) ξ *
        starRingEnd ℂ (realFourierCoeff (φ.eval t) ξ)) + F2 ξ t + F3 ξ t = F4 ξ t := fun t ↦ by
    have hrel_t := hrel t ξ
    have hconj_dx : ∀ f : SmoothSpacetimeFun,
        realFourierCoeff (f.dx 1 t) ξ * starRingEnd ℂ (realFourierCoeff (φ.eval t) ξ) =
          -(realFourierCoeff (f.eval t) ξ * starRingEnd ℂ (realFourierCoeff (φ.dx 1 t) ξ)) :=
      fun f ↦ by
        rw [realFourierCoeff_dx_eq', pow_one, ← testFunToSmoothSpacetime_dx,
          realFourierCoeff_dx_eq', pow_one, testFunToSmoothSpacetime_eval]
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_intCast, map_ofNat]; ring
    by_cases hξ : ξ = 0
    · subst hξ
      have hdx0 : ∀ f : SmoothSpacetimeFun, realFourierCoeff (f.dx 1 t) 0 = 0 := fun f ↦ by
        rw [realFourierCoeff_dx_eq']; simp
      rw [hℓ0, hdx0 (u.pow k), hdx0 E] at hrel_t
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, add_zero] at hrel_t
      dsimp [F2, F3, F4]; simp [hrel_t]
    · dsimp [F2, F3, F4]; simp only [hξ, ↓reduceIte]
      have h2 : I * (ℓ ξ : ℂ) * realFourierCoeff (u.eval t) ξ *
          starRingEnd ℂ (realFourierCoeff (φ.eval t) ξ) =
          -(realFourierCoeff (u.eval t) ξ *
            starRingEnd ℂ (I * (ℓ ξ : ℂ) * realFourierCoeff (φ.eval t) ξ)) := by
        rw [map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
      have hmul := congrArg (· * starRingEnd ℂ (realFourierCoeff (φ.eval t) ξ)) hrel_t
      linear_combination -hmul + h2 + (σ : ℂ) * hconj_dx (u.pow k) - hconj_dx E
  let G1 : ℝ → ℂ := fun t ↦
    -(realFourierCoeff (u.dt t) ξ * starRingEnd ℂ (realFourierCoeff (φ.eval t) ξ))
  have hG1c : Continuous G1 := hcont_u'.neg
  rw [intervalIntegral.integral_add (f := fun t ↦ F1 ξ t + F2 ξ t) (g := F3 ξ)
      (((hF1c ξ).add (hF2c ξ)).intervalIntegrable 0 1) ((hF3c ξ).intervalIntegrable 0 1),
    intervalIntegral.integral_add (f := F1 ξ) (g := F2 ξ)
      ((hF1c ξ).intervalIntegrable 0 1) ((hF2c ξ).intervalIntegrable 0 1),
    hibp, ← intervalIntegral.integral_neg,
    ← intervalIntegral.integral_add (f := G1) (g := F2 ξ)
      (hG1c.intervalIntegrable 0 1) ((hF2c ξ).intervalIntegrable 0 1),
    ← intervalIntegral.integral_add (f := fun t ↦ G1 t + F2 ξ t) (g := F3 ξ)
      ((hG1c.add (hF2c ξ)).intervalIntegrable 0 1) ((hF3c ξ).intervalIntegrable 0 1)]
  exact intervalIntegral.integral_congr fun t _ ↦ hmode t

/-! ### 2. Base Case Construction (`q = 0`, `gkdv.tex`, L986–992) -/

private def baseU (A : ℝ) (m : ℕ) (r₁ r₂ : ℝ) : SmoothSpacetimeFun where
  liftFun t x := A * Real.cos (2 * Real.pi * ((2 : ℝ) ^ m) * x) * timeCutoff r₁ r₂ t
  smooth := ((contDiff_const.mul (Real.contDiff_cos.comp
    (contDiff_const.mul contDiff_snd))).mul ((timeCutoff_smooth r₁ r₂).comp contDiff_fst))
  periodic_x t x := by
    have hper : 2 * Real.pi * (2 : ℝ) ^ m * (x + 1) =
        2 * Real.pi * (2 : ℝ) ^ m * x + ((2 ^ m : ℕ) : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    rw [hper, Real.cos_add_nat_mul_two_pi]

private theorem baseU_eq_smul (A : ℝ) (m : ℕ) (r₁ r₂ : ℝ) :
    baseU A m r₁ r₂ = (baseU 1 m r₁ r₂).smul A := by
  ext t x; rw [SmoothSpacetimeFun.smul_liftFun]; dsimp [baseU]; ring

private theorem baseU_eval_zero_outside {A : ℝ} {m : ℕ} {r₁ r₂ : ℝ} (hr : r₁ < r₂)
    {t : ℝ} (ht : t ∉ Set.Ioo (1 / 2 - r₂) (1 / 2 + r₂)) :
    (baseU A m r₁ r₂).eval t = 0 := by
  ext x; induction x using QuotientAddGroup.induction_on with
  | H r =>
    rw [SmoothSpacetimeFun.eval_coe, Pi.zero_apply]
    dsimp [baseU]; rw [timeCutoff_eq_zero_of_notMem_Ioo hr ht, mul_zero]

private theorem realFourierCoeff_baseU (A : ℝ) (m : ℕ) (r₁ r₂ t : ℝ) (ξ : ℤ) :
    realFourierCoeff ((baseU A m r₁ r₂).eval t) ξ =
      if ξ = (2 ^ m : ℤ) ∨ ξ = -(2 ^ m : ℤ) then
        ((A * timeCutoff r₁ r₂ t / 2 : ℝ) : ℂ)
      else 0 := by
  let k : ℤ := (2 ^ m : ℤ)
  let c : ℂ := ((A * timeCutoff r₁ r₂ t / 2 : ℝ) : ℂ)
  have hk_ne : k ≠ -k := by
    have hpos : (0 : ℤ) < k := by positivity
    omega
  have hcos : ∀ x : UnitCircle, ((baseU A m r₁ r₂).eval t x : ℂ) =
      c * fourier k x + c * fourier (-k) x := fun x ↦ by
    induction x using QuotientAddGroup.induction_on with
    | H r =>
      rw [SmoothSpacetimeFun.eval_coe, fourier_coe_apply (T := (1 : ℝ)) (n := k) (x := r),
        fourier_coe_apply (T := (1 : ℝ)) (n := -k) (x := r), Complex.ofReal_one, div_one, div_one]
      dsimp [baseU, c]
      have harg : ((2 * Real.pi * (2 : ℝ) ^ m * r : ℝ) : ℂ) =
          2 * (Real.pi : ℂ) * (k : ℂ) * (r : ℂ) := by dsimp [k]; push_cast; ring
      rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_cos, harg, Complex.cos,
        show (2 * (Real.pi : ℂ) * (k : ℂ) * (r : ℂ)) * I =
          2 * (Real.pi : ℂ) * I * (k : ℂ) * (r : ℂ) by ring,
        show -(2 * (Real.pi : ℂ) * (k : ℂ) * (r : ℂ)) * I =
          2 * (Real.pi : ℂ) * I * ((-k : ℤ) : ℂ) * (r : ℂ) by push_cast; ring]
      push_cast; ring
  have hfc_eval : realFourierCoeff ((baseU A m r₁ r₂).eval t) ξ =
      c * fourierCoeff (fourier (T := (1 : ℝ)) k) ξ +
      c * fourierCoeff (fourier (T := (1 : ℝ)) (-k)) ξ := by
    rw [realFourierCoeff_apply, fourierCoeff,
      show (fun x : UnitCircle ↦ fourier (-ξ) x • ((baseU A m r₁ r₂).eval t x : ℂ)) =
        fun x ↦ c * (fourier (-ξ) x • fourier k x) + c * (fourier (-ξ) x • fourier (-k) x) from
          funext fun x ↦ by rw [hcos x]; simp only [smul_eq_mul]; ring,
      integral_add
        (f := fun x : UnitCircle ↦ c * (fourier (-ξ) x • fourier k x))
        (g := fun x : UnitCircle ↦ c * (fourier (-ξ) x • fourier (-k) x))
        ((continuous_const.mul ((fourier (-ξ)).continuous.smul (fourier k).continuous))
          |>.integrable_of_hasCompactSupport (.of_compactSpace _))
        ((continuous_const.mul ((fourier (-ξ)).continuous.smul (fourier (-k)).continuous))
          |>.integrable_of_hasCompactSupport (.of_compactSpace _)),
      integral_const_mul, integral_const_mul]
    rfl
  rw [hfc_eval, fourierCoeff_fourier, fourierCoeff_fourier, Pi.single_apply, Pi.single_apply]
  by_cases h1 : ξ = k
  · subst h1; simp [hk_ne, c, k]
  · by_cases h2 : ξ = -k
    · subst h2; simp [hk_ne.symm, c, k]
    · simp [h1, h2, k]

private def baseFreqBox (m : ℕ) : Finset ℤ := {(2 ^ m : ℤ), -(2 ^ m : ℤ)}

private theorem baseU_freq_support (A : ℝ) (m : ℕ) (r₁ r₂ t : ℝ) {ξ : ℤ}
    (hξ : ξ ∉ baseFreqBox m) : realFourierCoeff ((baseU A m r₁ r₂).eval t) ξ = 0 := by
  rw [realFourierCoeff_baseU]; simp only [baseFreqBox, Finset.mem_insert, Finset.mem_singleton,
    not_or] at hξ
  simp [hξ.1, hξ.2]

private theorem baseU_coeff_zero (A : ℝ) (m : ℕ) (r₁ r₂ t : ℝ) :
    realFourierCoeff ((baseU A m r₁ r₂).eval t) 0 = 0 :=
  baseU_freq_support A m r₁ r₂ t <| by
    simp only [baseFreqBox, Finset.mem_insert, Finset.mem_singleton, not_or]
    have : (0 : ℤ) < (2 ^ m : ℤ) := by positivity
    omega

private def baseE (k : ℕ) (σ : ℝ) (ℓ : ℤ → ℝ) (A : ℝ) (m : ℕ) (r₁ r₂ : ℝ) :
    SmoothSpacetimeFun :=
  let u := baseU A m r₁ r₂
  let S := baseFreqBox m
  ((tempError (meanFreeAntideriv u S)).add (dispErrorSymbol ℓ u S)).add ((u.pow k).smul σ)

private theorem baseE_isRelaxedDispersiveSol (k : ℕ) (σ : ℝ) {ℓ : ℤ → ℝ}
    (hodd : ∀ ξ, ℓ (-ξ) = -ℓ ξ) (A : ℝ) (m : ℕ) (r₁ r₂ : ℝ) :
    IsRelaxedDispersiveSol k σ ℓ (baseU A m r₁ r₂) (baseE k σ ℓ A m r₁ r₂) := by
  intro t ξ; let u := baseU A m r₁ r₂; let S := baseFreqBox m
  have hfc_dx_add : ∀ f g : SmoothSpacetimeFun,
      realFourierCoeff ((f.add g).dx 1 t) ξ =
        realFourierCoeff (f.dx 1 t) ξ + realFourierCoeff (g.dx 1 t) ξ := fun f g ↦ by
    rw [realFourierCoeff_dx_eq', realFourierCoeff_dx_eq', realFourierCoeff_dx_eq',
      show (f.add g).eval t = fun x ↦ f.eval t x + g.eval t x from funext fun x ↦ f.add_eval g t x,
      realFourierCoeff_add (integrable_eval_slice' f t) (integrable_eval_slice' g t)]; ring
  have hET : (tempError (meanFreeAntideriv u S)).dx 1 t = u.dt t := by
    rw [tempError_def, (meanFreeAntideriv u S).dtFun_dx_one t]
    ext x; induction x using QuotientAddGroup.induction_on with
    | H r =>
      rw [SmoothSpacetimeFun.dt_coe, SmoothSpacetimeFun.dt_coe,
        show (fun s ↦ ((meanFreeAntideriv u S).dxFun 1).liftFun s r) = fun s ↦ u.liftFun s r from
          funext fun s ↦ by
            rw [← SmoothSpacetimeFun.eval_coe, SmoothSpacetimeFun.dxFun_eval,
              meanFreeAntideriv_dx_one u S (baseU_coeff_zero A m r₁ r₂)
                (fun τ _ hξ ↦ baseU_freq_support A m r₁ r₂ τ hξ) s,
              SmoothSpacetimeFun.eval_coe]]
  have hED := dispErrorSymbol_dx_one_coeff hodd u S
    (fun τ _ hξ ↦ baseU_freq_support A m r₁ r₂ τ hξ) t ξ
  have hNL : realFourierCoeff (((u.pow k).smul σ).dx 1 t) ξ =
      (σ : ℂ) * realFourierCoeff ((u.pow k).dx 1 t) ξ := by
    rw [realFourierCoeff_dx_eq', realFourierCoeff_dx_eq',
      show ((u.pow k).smul σ).eval t = fun x ↦ σ * (u.pow k).eval t x from
        funext fun x ↦ (u.pow k).smul_eval σ t x, realFourierCoeff_smul]; ring
  change _ = realFourierCoeff ((((tempError (meanFreeAntideriv u S)).add
    (dispErrorSymbol ℓ u S)).add ((u.pow k).smul σ)).dx 1 t) ξ
  rw [hfc_dx_add, hfc_dx_add, hET, hED, hNL]

private theorem baseE_eval_zero_outside {k : ℕ} (hk : 1 ≤ k) (σ : ℝ) (ℓ : ℤ → ℝ)
    (A : ℝ) (m : ℕ) {r₁ r₂ : ℝ} (hr : r₁ < r₂)
    {t : ℝ} (ht : t ∉ Set.Ioo (1 / 2 - r₂) (1 / 2 + r₂)) :
    (baseE k σ ℓ A m r₁ r₂).eval t = 0 := by
  let u := baseU A m r₁ r₂; let S := baseFreqBox m
  have hu : ∀ s ∉ Set.Ioo (1 / 2 - r₂) (1 / 2 + r₂), u.eval s = 0 :=
    fun s hs ↦ baseU_eval_zero_outside hr hs
  have hv : ∀ s ∉ Set.Ioo (1 / 2 - r₂) (1 / 2 + r₂), (meanFreeAntideriv u S).eval s = 0 :=
    fun s hs ↦ meanFreeAntideriv_eval_eq_zero_of_eq_zero u S (hu s hs)
  have h1 := (meanFreeAntideriv u S).dt_eq_zero_of_eval_eq_zero_outside_Ioo hv ht
  have h2 := dispErrorSymbol_support_t ℓ u S (hu t ht)
  have h3 := hu t ht
  ext x; dsimp only [baseE]; change (((tempError (meanFreeAntideriv u S)).add
    (dispErrorSymbol ℓ u S)).add ((u.pow k).smul σ)).eval t x = 0
  rw [SmoothSpacetimeFun.add_eval, SmoothSpacetimeFun.add_eval, SmoothSpacetimeFun.smul_eval,
    SmoothSpacetimeFun.pow_eval, tempError_def, SmoothSpacetimeFun.dtFun_eval, h1, h2, h3]
  simp [zero_pow (by omega : k ≠ 0)]

private theorem baseE_dotWienerSTNorm_le {k : ℕ} (hk : 1 ≤ k) (σ : ℝ) {ℓ : ℤ → ℝ}
    (hodd : ∀ ξ, ℓ (-ξ) = -ℓ ξ) (s : ℝ) (m : ℕ) (r₁ r₂ : ℝ) :
    ∃ M ≥ 0, ∀ A : ℝ, 0 < A → A ≤ 1 →
      dotWienerSTNorm (-s) (baseE k σ ℓ A m r₁ r₂).toTimeCoeff ≤ A * M := by
  let u1 := baseU 1 m r₁ r₂; let S := baseFreqBox m
  let T1 := tempError (meanFreeAntideriv u1 S); let D1 := dispErrorSymbol ℓ u1 S
  let N1 := u1.pow k
  refine ⟨dotWienerSTNorm (-s) T1.toTimeCoeff + dotWienerSTNorm (-s) D1.toTimeCoeff +
      |σ| * dotWienerSTNorm (-s) N1.toTimeCoeff,
    by have := dotWienerSTNorm_nonneg (-s) T1.toTimeCoeff
       have := dotWienerSTNorm_nonneg (-s) D1.toTimeCoeff
       have := dotWienerSTNorm_nonneg (-s) N1.toTimeCoeff
       positivity,
    fun A hA0 hA1 ↦ ?_⟩
  let u := baseU A m r₁ r₂
  have hu_sm : u = u1.smul A := baseU_eq_smul A m r₁ r₂
  have hT_eq : (tempError (meanFreeAntideriv u S)).toTimeCoeff = A • T1.toTimeCoeff := by
    ext ξ t; dsimp only [T1]
    rw [Pi.smul_apply, ContinuousMap.smul_apply, Complex.real_smul,
      SmoothSpacetimeFun.toTimeCoeff_apply, SmoothSpacetimeFun.toTimeCoeff_apply,
      tempError_def, tempError_def, SmoothSpacetimeFun.dtFun_eval, SmoothSpacetimeFun.dtFun_eval]
    by_cases hξ : ξ = 0
    · subst hξ
      rw [realFourierCoeff_meanFreeAntideriv_dt_zero, realFourierCoeff_meanFreeAntideriv_dt_zero,
        mul_zero]
    · rw [realFourierCoeff_meanFreeAntideriv_dt_of_support u S
            (fun τ _ h ↦ baseU_freq_support A m r₁ r₂ τ h) t.1 hξ,
          realFourierCoeff_meanFreeAntideriv_dt_of_support u1 S
            (fun τ _ h ↦ baseU_freq_support 1 m r₁ r₂ τ h) t.1 hξ]
      have hdt : u.dt t.1 = fun x ↦ A * u1.dt t.1 x := by
        ext x; induction x using QuotientAddGroup.induction_on with
        | H r =>
          have hdu1 : DifferentiableAt ℝ (fun s ↦ u1.liftFun s r) t.1 :=
            ((u1.smooth.comp (contDiff_id.prodMk (contDiff_const (c := r)))).differentiable
              (by simp)).differentiableAt
          rw [SmoothSpacetimeFun.dt_coe, SmoothSpacetimeFun.dt_coe,
            show (fun s ↦ u.liftFun s r) = fun s ↦ A * u1.liftFun s r from funext fun s ↦ by
              rw [hu_sm, SmoothSpacetimeFun.smul_liftFun],
            deriv_const_mul A hdu1]
      rw [hdt, realFourierCoeff_smul]; ring
  have hD_eq : (dispErrorSymbol ℓ u S).toTimeCoeff = A • D1.toTimeCoeff := by
    ext ξ t; dsimp only [D1]
    rw [Pi.smul_apply, ContinuousMap.smul_apply, Complex.real_smul,
      SmoothSpacetimeFun.toTimeCoeff_apply, SmoothSpacetimeFun.toTimeCoeff_apply,
      dispErrorSymbol_coeff hodd u S (fun τ _ h ↦ baseU_freq_support A m r₁ r₂ τ h) t.1 ξ,
      dispErrorSymbol_coeff hodd u1 S (fun τ _ h ↦ baseU_freq_support 1 m r₁ r₂ τ h) t.1 ξ]
    split_ifs
    · simp
    · rw [hu_sm, show (u1.smul A).eval t.1 = fun x ↦ A * u1.eval t.1 x from
        funext fun x ↦ u1.smul_eval A t.1 x, realFourierCoeff_smul]; ring
  have hN_eq : ((u.pow k).smul σ).toTimeCoeff = (σ * A ^ k) • N1.toTimeCoeff := by
    ext ξ t
    rw [Pi.smul_apply, ContinuousMap.smul_apply, Complex.real_smul,
      SmoothSpacetimeFun.toTimeCoeff_apply, SmoothSpacetimeFun.toTimeCoeff_apply,
      show ((u.pow k).smul σ).eval t.1 = fun x ↦ (σ * A ^ k) * N1.eval t.1 x from funext fun x ↦ by
        rw [SmoothSpacetimeFun.smul_eval, SmoothSpacetimeFun.pow_eval, hu_sm,
          SmoothSpacetimeFun.smul_eval, mul_pow, SmoothSpacetimeFun.pow_eval]; ring,
      realFourierCoeff_smul]
  have htri : dotWienerSTNorm (-s) (baseE k σ ℓ A m r₁ r₂).toTimeCoeff ≤
      dotWienerSTNorm (-s) (tempError (meanFreeAntideriv u S)).toTimeCoeff +
      dotWienerSTNorm (-s) (dispErrorSymbol ℓ u S).toTimeCoeff +
      dotWienerSTNorm (-s) ((u.pow k).smul σ).toTimeCoeff := by
    change dotWienerSTNorm (-s) ((((tempError (meanFreeAntideriv u S)).add
      (dispErrorSymbol ℓ u S)).add ((u.pow k).smul σ)).toTimeCoeff) ≤ _
    rw [SmoothSpacetimeFun.toTimeCoeff_add, SmoothSpacetimeFun.toTimeCoeff_add]
    have h1 := dotWienerSTNorm_add_le
      (((tempError (meanFreeAntideriv u S)).add (dispErrorSymbol ℓ u S)).memDotWienerST (-s))
      (((u.pow k).smul σ).memDotWienerST (-s))
    rw [SmoothSpacetimeFun.toTimeCoeff_add] at h1
    have h2 := dotWienerSTNorm_add_le
      ((tempError (meanFreeAntideriv u S)).memDotWienerST (-s))
      ((dispErrorSymbol ℓ u S).memDotWienerST (-s))
    linarith
  rw [hT_eq, hD_eq, hN_eq, dotWienerSTNorm_smul, dotWienerSTNorm_smul, dotWienerSTNorm_smul,
    Real.norm_of_nonneg hA0.le, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hA0] at htri
  have hAk : A ^ k ≤ A := by
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
    calc A ^ (k' + 1) = A * A ^ k' := pow_succ' A k'
      _ ≤ A * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hA0.le hA1) hA0.le
      _ = A := mul_one A
  have hN_nn := dotWienerSTNorm_nonneg (-s) N1.toTimeCoeff
  calc dotWienerSTNorm (-s) (baseE k σ ℓ A m r₁ r₂).toTimeCoeff
      ≤ A * dotWienerSTNorm (-s) T1.toTimeCoeff + A * dotWienerSTNorm (-s) D1.toTimeCoeff +
          |σ| * A ^ k * dotWienerSTNorm (-s) N1.toTimeCoeff := htri
    _ ≤ A * dotWienerSTNorm (-s) T1.toTimeCoeff + A * dotWienerSTNorm (-s) D1.toTimeCoeff +
          |σ| * A * dotWienerSTNorm (-s) N1.toTimeCoeff := by gcongr
    _ = A * (dotWienerSTNorm (-s) T1.toTimeCoeff + dotWienerSTNorm (-s) D1.toTimeCoeff +
          |σ| * dotWienerSTNorm (-s) N1.toTimeCoeff) := by ring

/-! ### 3. Shifted Item 5 Closure (`stageIncrement k (q + 1) N`) -/

private theorem exists_N_stageLam_rpow_lt' (q' : ℕ) {α M : ℝ} (hα : α < 0) (hM : 0 < M) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, stageLam q' N ^ α < M := by
  obtain ⟨N₀, hN₀⟩ := exists_N_stageLam_gt q' (M ^ (1 / α))
  exact ⟨N₀, fun N hN ↦ by
    have hlt := Real.rpow_lt_rpow_of_neg (Real.rpow_pos_of_pos hM _) (hN₀ N hN) hα
    rwa [← Real.rpow_mul hM.le, one_div_mul_cancel hα.ne, Real.rpow_one] at hlt⟩

private theorem isAbsSummableProduct_of_finite_support' {k : ℕ} {s : ℝ} {u : TimeCoeff}
    {S : Finset ℤ} (hu : ∀ ξ ∉ S, u ξ = 0) :
    IsAbsSummableProduct k s (fun _ ↦ u) := by
  rw [isAbsSummableProduct_def]
  refine summable_of_ne_finset_zero (s := Fintype.piFinset fun _ : Fin k ↦ S) fun ξ hξ ↦ ?_
  rw [Fintype.mem_piFinset] at hξ; push Not at hξ; obtain ⟨i₀, hi₀⟩ := hξ
  have h0 : ∏ i : Fin k, u (ξ i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i₀) (hu _ hi₀)
  simp [h0]

private theorem exists_A_and_N_item5_step_shifted {k q : ℕ} (hk : 2 ≤ k) {σ s C : ℝ}
    (hσ : σ ^ 2 = 1) (hs : 1 < s) (u E : SmoothSpacetimeFun)
    (hu_supp : ∃ R : ℝ, ∀ (t : ℝ) (ξ : ℤ), R < |(ξ : ℝ)| → realFourierCoeff (u.eval t) ξ = 0)
    (hE_supp : ∀ t ∉ Set.Icc (0 : ℝ) 1, E.eval t = 0)
    (hE_err : dotWienerSTNorm (-s) E.toTimeCoeff < (2 : ℝ) ^ (-(q : ℤ) - 200))
    (hC : absSummableProductSum k (-s) (fun _ ↦ u.toTimeCoeff) < C - (2 : ℝ) ^ (-(q : ℤ) - 100)) :
    ∃ (A : ℝ) (hA : ∀ t x, 0 < A - σ * E.liftFun t x),
      2 * wienerSTNorm 0 E.toTimeCoeff + 1 ≤ A ∧
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h),
        (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h t ∧ h t ≤ 1) →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, E.eval t ≠ 0 → h t = 1) →
        let w := stageIncrement k (q + 1) N (amplitudeFun k σ A E hA) h hh
        IsAbsSummableProduct k (-s) (fun _ ↦ (u.add w).toTimeCoeff) ∧
          absSummableProductSum k (-s) (fun _ ↦ (u.add w).toTimeCoeff) <
            C - (2 : ℝ) ^ (-((q + 1 : ℕ) : ℤ) - 100) := by
  obtain ⟨Su, hSu'⟩ := exists_freqBox_of_rad hu_supp
  have hSu : ∀ ξ ∉ Su, u.toTimeCoeff ξ = 0 := fun ξ hξ ↦ by
    ext t; rw [SmoothSpacetimeFun.toTimeCoeff_apply, ContinuousMap.zero_apply]; exact hSu' t.1 ξ hξ
  obtain ⟨Ck, hCk, hpure⟩ := afSum_stageIncrement_k_le (by omega : 1 ≤ k) hs E
  let cf : ℕ → ℝ := fun m ↦
    if hm : 1 ≤ m then (mixedProdSum_stageIncrement_le hk hm hs u E hu_supp).choose else 1
  have hcf_pos : ∀ m, 0 < cf m := fun m ↦ by
    dsimp only [cf]; split_ifs with hm
    exacts [(mixedProdSum_stageIncrement_le hk hm hs u E hu_supp).choose_spec.1, zero_lt_one]
  let Cm : ℝ := 1 + ∑ m ∈ Finset.Icc 1 (k - 1), cf m
  have hCm : 0 < Cm := lt_of_lt_of_le zero_lt_one
    (le_add_of_nonneg_right (Finset.sum_nonneg fun m _ ↦ (hcf_pos m).le))
  let A : ℝ := max (max (2 * wienerSTNorm 0 E.toTimeCoeff + 1) 1) (Ck * (2 : ℝ) ^ ((q : ℤ) + 105))
  have hA_ge1 : 1 ≤ A := (le_max_right _ _).trans (le_max_left _ _)
  have hA_pos : 0 < A := zero_lt_one.trans_le hA_ge1
  have hA_2E1 : 2 * wienerSTNorm 0 E.toTimeCoeff + 1 ≤ A :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hA_2E : 2 * wienerSTNorm 0 E.toTimeCoeff ≤ A := by linarith
  have hσ_abs : |σ| = 1 := by nlinarith [sq_abs σ, abs_nonneg σ]
  have hA_strict : ∀ t x : ℝ, 0 < A - σ * E.liftFun t x := fun t x ↦ by
    have hE_le : |E.liftFun t x| ≤ wienerSTNorm 0 E.toTimeCoeff := by
      by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
      · simpa [SmoothSpacetimeFun.eval_coe] using E.abs_eval_le_wienerSTNorm_zero ⟨t, ht⟩ x
      · rw [show E.liftFun t x = 0 by
            simpa [SmoothSpacetimeFun.eval_coe] using congrFun (hE_supp t ht) (x : UnitCircle),
          abs_zero]
        exact wienerSTNorm_nonneg 0 E.toTimeCoeff
    have : |σ * E.liftFun t x| ≤ wienerSTNorm 0 E.toTimeCoeff := by
      rw [abs_mul, hσ_abs, one_mul]; exact hE_le
    linarith [le_abs_self (σ * E.liftFun t x), wienerSTNorm_nonneg 0 E.toTimeCoeff]
  have hA_inv : Ck * A⁻¹ ≤ (2 : ℝ) ^ (-(q : ℤ) - 105) := by
    rw [show -(q : ℤ) - 105 = -((q : ℤ) + 105) by ring, zpow_neg, ← div_eq_mul_inv,
      div_le_iff₀ hA_pos, ← mul_le_mul_iff_right₀ (zpow_pos zero_lt_two ((q : ℤ) + 105)), mul_comm]
    have h2ne : ((2 : ℝ) ^ ((q : ℤ) + 105)) ≠ 0 := (zpow_pos zero_lt_two _).ne'
    have hge : Ck * (2 : ℝ) ^ ((q : ℤ) + 105) ≤ A := le_max_right _ _
    exact hge.trans_eq (by field_simp [h2ne])
  obtain ⟨N₂, hN₂⟩ := exists_N_stageLam_rpow_lt' (q + 1)
    (mul_neg_of_neg_of_pos (by linarith) (epsParam_pos (q + 2)) : -s * epsParam (q + 2) < 0)
    (div_pos (zpow_pos zero_lt_two (-(q : ℤ) - 105)) (mul_pos hCk (by linarith : 0 < A + 1)))
  let α_mix : ℝ := (1 - epsParam (q + 2)) * (((k - 1 : ℕ) : ℝ) / (k : ℝ) - 1)
  have hα_mix : α_mix < 0 := mul_neg_of_pos_of_neg (one_sub_epsParam_succ_pos (q + 1)) <|
    sub_neg.2 ((div_lt_one (by positivity)).2 (by exact_mod_cast (by omega : k - 1 < k)))
  let Bmix : ℝ := (∑ m ∈ Finset.Icc 1 (k - 1), (Nat.choose k m : ℝ)) * Cm * A + 1
  have hBmix_pos : 0 < Bmix := lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_left (mul_nonneg
    (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) hCm.le) hA_pos.le))
  obtain ⟨N₃, hN₃⟩ := exists_N_stageLam_rpow_lt' (q + 1) hα_mix
    (div_pos (zpow_pos zero_lt_two (-(q : ℤ) - 103)) hBmix_pos)
  refine ⟨A, hA_strict, hA_2E1, max (4 * k) (max N₂ N₃), fun N hN h hh hh01 hh_supp ↦ ?_⟩
  intro w
  have hN_1 : 4 * k ≤ 2 ^ N := (le_of_lt Nat.lt_two_pow_self).trans
    (Nat.pow_le_pow_right (by norm_num) ((le_max_left _ _).trans hN))
  have hw_supp : ∀ ξ ∉ stageIncrementFreqBox (q + 1) N, w.toTimeCoeff ξ = 0 := fun ξ hξ ↦ by
    ext t; rw [SmoothSpacetimeFun.toTimeCoeff_apply, ContinuousMap.zero_apply]
    exact stageIncrement_coeff_eq_zero_of_notMem_freqBox k (q + 1) N _ h hh t.1 hξ
  refine ⟨isAbsSummableProduct_of_finite_support' (S := Su ∪ stageIncrementFreqBox (q + 1) N)
    fun ξ hξ ↦ by
      rw [Finset.mem_union, not_or] at hξ
      rw [SmoothSpacetimeFun.toTimeCoeff_add, Pi.add_apply, hSu _ hξ.1, hw_supp _ hξ.2, add_zero],
    ?_⟩
  have hexp := absSummableProductSum_add_le hk (s := s) hSu hw_supp
  have hpure_le : afSum s k w.toTimeCoeff ≤ (2 : ℝ) ^ (-(q : ℤ) - 103) := by
    have h1 := hpure (q + 1) N hN_1 hσ hA_pos hA_2E hA_strict h hh hh01 hh_supp
    have h2 := (mul_le_of_le_one_left (dotWienerSTNorm_nonneg (-s) E.toTimeCoeff)
      (pureErrorCoeff_le_one hk (q + 1) N)).trans hE_err.le
    have h3 := (lt_div_iff₀ (mul_pos hCk (by linarith : 0 < A + 1))).1
      (hN₂ N ((le_max_left _ _).trans ((le_max_right _ _).trans hN)))
    have h4 : (2 : ℝ) ^ (-(q : ℤ) - 105) = (2 : ℝ) ^ (-(q : ℤ) - 103) / 4 := by
      rw [show -(q : ℤ) - 105 = (-(q : ℤ) - 103) - 2 by ring, zpow_sub₀ two_ne_zero]; norm_num
    linarith [zpow_le_zpow_right₀ (one_le_two (α := ℝ)) (by omega : -(q : ℤ) - 200 ≤ -q - 105),
      zpow_pos (zero_lt_two (α := ℝ)) (-(q : ℤ) - 103)]
  have hmix_le : (∑ m ∈ Finset.Icc 1 (k - 1), (Nat.choose k m : ℝ) *
      mixedProdSum m (k - m) s w.toTimeCoeff u.toTimeCoeff) ≤ (2 : ℝ) ^ (-(q : ℤ) - 103) := by
    have hlt3 := (lt_div_iff₀ hBmix_pos).1
      (hN₃ N ((le_max_right _ _).trans ((le_max_right _ _).trans hN)))
    calc _ ≤ ∑ m ∈ Finset.Icc 1 (k - 1),
            (Nat.choose k m : ℝ) * (Cm * stageLam (q + 1) N ^ α_mix * A) :=
          Finset.sum_le_sum fun m hm ↦ by
            rcases Finset.mem_Icc.1 hm with ⟨hm1, hmk⟩
            have h1 := (mixedProdSum_stageIncrement_le hk hm1 hs u E hu_supp).choose_spec.2
              (q + 1) N (by omega) hσ (max_le hA_2E hA_ge1) hA_strict h hh hh01 hh_supp
            have hcf_le : (mixedProdSum_stageIncrement_le hk hm1 hs u E hu_supp).choose ≤ Cm := by
              have := Finset.single_le_sum (f := cf) (fun i _ ↦ (hcf_pos i).le) hm
              simp only [cf, hm1, ↓reduceDIte] at this; dsimp only [Cm]; linarith
            have hlam_m : stageLam (q + 1) N ^
                ((1 - epsParam (q + 2)) * ((m : ℝ) / (k : ℝ) - 1)) ≤
                stageLam (q + 1) N ^ α_mix :=
              Real.rpow_le_rpow_of_exponent_le (one_le_stageLam (q + 1) N)
                (mul_le_mul_of_nonneg_left (sub_le_sub_right (div_le_div_of_nonneg_right
                  (by exact_mod_cast hmk) (by positivity)) 1)
                  (one_sub_epsParam_succ_pos (q + 1)).le)
            have hA_m : A ^ ((m : ℝ) / (k : ℝ)) ≤ A := (Real.rpow_le_rpow_of_exponent_le hA_ge1
              (div_le_one_of_le₀ (by exact_mod_cast (by omega : m ≤ k)) (by positivity))).trans_eq
              (Real.rpow_one A)
            have := Real.rpow_nonneg (stageLam_pos (q + 1) N).le
              ((1 - epsParam (q + 2)) * ((m : ℝ) / (k : ℝ) - 1))
            have := Real.rpow_nonneg (stageLam_pos (q + 1) N).le α_mix
            have := Real.rpow_nonneg hA_pos.le ((m : ℝ) / (k : ℝ))
            exact mul_le_mul_of_nonneg_left (h1.trans (by gcongr)) (Nat.cast_nonneg _)
      _ = stageLam (q + 1) N ^ α_mix *
            ((∑ m ∈ Finset.Icc 1 (k - 1), (Nat.choose k m : ℝ)) * Cm * A) := by
          rw [← Finset.sum_mul]; ring
      _ ≤ (2 : ℝ) ^ (-(q : ℤ) - 103) := (mul_le_mul_of_nonneg_left (by dsimp only [Bmix]; linarith)
          (Real.rpow_nonneg (stageLam_pos (q + 1) N).le _)).trans hlt3.le
  rw [show absSummableProductSum k (-s) (fun _ ↦ (u.add w).toTimeCoeff) =
      absSummableProductSum k (-s) (fun _ ↦ fun ξ ↦ u.toTimeCoeff ξ + w.toTimeCoeff ξ) by
    congr 1; funext _ ξ; rw [SmoothSpacetimeFun.toTimeCoeff_add, Pi.add_apply]]
  have h103 : (2 : ℝ) ^ (-(q : ℤ) - 103) = (2 : ℝ) ^ (-(q : ℤ) - 100) / 8 := by
    rw [show -(q : ℤ) - 103 = (-(q : ℤ) - 100) - 3 by ring, zpow_sub₀ two_ne_zero]; norm_num
  have hq1 : (2 : ℝ) ^ (-((q + 1 : ℕ) : ℤ) - 100) = (2 : ℝ) ^ (-(q : ℤ) - 100) / 2 := by
    rw [show -((q + 1 : ℕ) : ℤ) - 100 = (-(q : ℤ) - 100) - 1 by push_cast; ring,
      zpow_sub₀ two_ne_zero]; norm_num
  linarith [zpow_pos (zero_lt_two (α := ℝ)) (-(q : ℤ) - 100)]

/-! ### 4. Inductive State and Proof of Proposition `prop:ind` -/

private structure IndState (k : ℕ) (σ : ℝ) (ℓ : ℤ → ℝ) (s β δ C : ℝ) (q : ℕ) where
  u : SmoothSpacetimeFun
  E : SmoothSpacetimeFun
  lam : ℝ
  rad : ℝ
  hlam_pow : ∃ m : ℕ, lam = (2 : ℝ) ^ m
  hlam_ge : 2 ≤ lam
  hrad_pos : 0 < rad
  hrad_le : rad ≤ 1 / 4 - (2 : ℝ) ^ (-(q : ℤ) - 100)
  hrel : IsRelaxedDispersiveSol k σ ℓ u E
  hmean : ∀ t, realFourierCoeff (u.eval t) 0 = 0
  hsupp_u : ∀ t ∉ Set.Ioo (1 / 2 - rad) (1 / 2 + rad), u.eval t = 0
  hsupp_E : ∀ t ∉ Set.Ioo (1 / 2 - rad) (1 / 2 + rad), E.eval t = 0
  hfreq_u : ∀ (t : ℝ) (ξ : ℤ), lam ^ ((3 : ℝ) / 2) ≤ |(ξ : ℝ)| → realFourierCoeff (u.eval t) ξ = 0
  hL1 : ∃ t ∈ Set.Icc (0 : ℝ) 1,
    δ * (1 + (2 : ℝ) ^ (-(q : ℤ))) < (eLpNorm (u.eval t) 1 circleMeasure).toReal
  hE_err : dotWienerSTNorm (-s) E.toTimeCoeff < (2 : ℝ) ^ (-(q : ℤ) - 200)
  hsum : IsAbsSummableProduct k (-s) (fun _ ↦ u.toTimeCoeff)
  hsum_lt : absSummableProductSum k (-s) (fun _ ↦ u.toTimeCoeff) < C - (2 : ℝ) ^ (-(q : ℤ) - 100)

private structure IndStep {k : ℕ} {σ : ℝ} {ℓ : ℤ → ℝ} {s β δ C : ℝ} {q : ℕ}
    (st : IndState k σ ℓ s β δ C q) where
  next : IndState k σ ℓ s β δ C (q + 1)
  hlam_lt : st.lam < next.lam
  hrad_eq : next.rad = st.rad + next.lam ^ (-β)
  hfreq_diff : ∀ (t : ℝ) (ξ : ℤ),
    realFourierCoeff (next.u.eval t - st.u.eval t) ξ ≠ 0 →
      2 * st.lam ^ ((3 : ℝ) / 2) < |(ξ : ℝ)| ∧ |(ξ : ℝ)| < next.lam ^ ((3 : ℝ) / 2)
  hLp_diff : ∀ {p : ℝ≥0∞}, 1 ≤ p → p ≤ ENNReal.ofReal (lpTargetExp k (q + 1)) →
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (eLpNorm (next.u.eval t - st.u.eval t) p circleMeasure).toReal ≤
        (2 : ℝ) ^ (-((q + 1 : ℕ) : ℤ))
  hSob_diff : 3 ≤ k → ∀ α ∈ Set.Icc (0 : ℝ) (sobolevTargetExp k (q + 1)),
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      dotSobolevNorm α (realFourierCoeff (next.u.eval t - st.u.eval t)) ≤
        (2 : ℝ) ^ (-((q + 1 : ℕ) : ℤ))

private theorem exists_base_state {k : ℕ} (hk : 2 ≤ k) {σ : ℝ} {ℓ : ℤ → ℝ}
    (hodd : ∀ ξ, ℓ (-ξ) = -ℓ ξ) {s β : ℝ} (hβ0 : 0 < β) :
    ∃ (δ C : ℝ), 0 < δ ∧ 0 < C ∧ ∃ st : IndState k σ ℓ s β δ C 0,
      st.rad = st.lam ^ (-β) ∧
      (∀ (t : ℝ) (ξ : ℤ), realFourierCoeff (st.u.eval t) ξ ≠ 0 →
        0 < |(ξ : ℝ)| ∧ |(ξ : ℝ)| < st.lam ^ ((3 : ℝ) / 2)) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (3 / β)
  let m₀ : ℕ := max m 1; let lam₀ : ℝ := (2 : ℝ) ^ m₀
  have hlam₀_ge : 2 ≤ lam₀ :=
    (pow_one (2 : ℝ)).symm.trans_le (pow_le_pow_right₀ one_le_two (le_max_right m 1))
  have hlam₀_pos : 0 < lam₀ := by linarith
  have hrad_le_eighth : lam₀ ^ (-β) ≤ 1 / 8 := by
    have hexp : (3 : ℝ) ≤ (m₀ : ℝ) * β := by
      have h1 : 3 / β < (m₀ : ℝ) := hm.trans_le (by exact_mod_cast le_max_left m 1)
      linarith [(div_lt_iff₀ hβ0).1 h1]
    have hpow : (8 : ℝ) ≤ lam₀ ^ β := by
      dsimp [lam₀]; rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
      exact (show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num).trans_le
        (Real.rpow_le_rpow_of_exponent_le one_le_two hexp)
    rw [Real.rpow_neg hlam₀_pos.le, one_div]; exact inv_anti₀ (by norm_num) hpow
  let r₂ : ℝ := lam₀ ^ (-β); let r₁ : ℝ := r₂ / 2
  have hr₂_pos : 0 < r₂ := Real.rpow_pos_of_pos hlam₀_pos (-β)
  have hr₁_pos : 0 < r₁ := half_pos hr₂_pos
  have hr₁₂ : r₁ < r₂ := half_lt_self hr₂_pos
  obtain ⟨M, hM0, hME⟩ := baseE_dotWienerSTNorm_le (by omega : 1 ≤ k) σ hodd s m₀ r₁ r₂
  let A : ℝ := min 1 ((2 : ℝ) ^ (-201 : ℤ) / (M + 1))
  have hA0 : 0 < A := lt_min zero_lt_one (div_pos (zpow_pos zero_lt_two _) (by linarith))
  have hA1 : A ≤ 1 := min_le_left _ _
  let u₀ := baseU A m₀ r₁ r₂; let E₀ := baseE k σ ℓ A m₀ r₁ r₂
  have hE_lt : dotWienerSTNorm (-s) E₀.toTimeCoeff < (2 : ℝ) ^ (-((0 : ℕ) : ℤ) - 200) := by
    have h1 : dotWienerSTNorm (-s) E₀.toTimeCoeff ≤ A * M := hME A hA0 hA1
    have h2 : A * M ≤ (2 : ℝ) ^ (-201 : ℤ) / (M + 1) * M :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hM0
    have h3 : (2 : ℝ) ^ (-201 : ℤ) / (M + 1) * M < (2 : ℝ) ^ (-201 : ℤ) := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith [zpow_pos (zero_lt_two (α := ℝ)) (-201 : ℤ)]
    have h4 : (2 : ℝ) ^ (-201 : ℤ) < (2 : ℝ) ^ (-((0 : ℕ) : ℤ) - 200) :=
      zpow_lt_zpow_right₀ one_lt_two (by omega)
    exact ((h1.trans h2).trans_lt h3).trans h4
  have hL1_pos : 0 < (eLpNorm (u₀.eval (1 / 2)) 1 circleMeasure).toReal := by
    have hint := integrable_eval_slice' u₀ (1 / 2)
    rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hint,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hfc := norm_realFourierCoeff_le (u₀.eval (1 / 2)) (2 ^ m₀ : ℤ)
    rw [realFourierCoeff_baseU, ite_eq_left_iff.2 (fun h ↦ absurd (Or.inl rfl) h),
      timeCutoff_eq_one_of_mem_Icc hr₁₂ (by constructor <;> linarith), mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hA0)] at hfc
    simp only [Real.norm_eq_abs]; linarith [half_pos hA0]
  let δ : ℝ := (eLpNorm (u₀.eval (1 / 2)) 1 circleMeasure).toReal / 4
  have hδ : 0 < δ := by positivity
  have hsum₀ : IsAbsSummableProduct k (-s) (fun _ ↦ u₀.toTimeCoeff) :=
    isAbsSummableProduct_of_finite_support' (S := baseFreqBox m₀) fun ξ hξ ↦ by
      ext t; rw [SmoothSpacetimeFun.toTimeCoeff_apply, ContinuousMap.zero_apply]
      exact baseU_freq_support A m₀ r₁ r₂ t.1 hξ
  let C : ℝ := absSummableProductSum k (-s) (fun _ ↦ u₀.toTimeCoeff) + 1
  have hC : 0 < C := by
    have hnn : 0 ≤ absSummableProductSum k (-s) (fun _ ↦ u₀.toTimeCoeff) := by
      rw [absSummableProductSum_def]; exact tsum_nonneg fun _ ↦ by split_ifs <;> positivity
    linarith
  have hlam_lt_rpow : lam₀ < lam₀ ^ ((3 : ℝ) / 2) := by
    have h1 : (1 : ℝ) < lam₀ ^ ((1 : ℝ) / 2) := Real.one_lt_rpow (by linarith) (by norm_num)
    calc lam₀ = lam₀ ^ (1 : ℝ) * 1 := by rw [Real.rpow_one, mul_one]
      _ < lam₀ ^ (1 : ℝ) * lam₀ ^ ((1 : ℝ) / 2) :=
          mul_lt_mul_of_pos_left h1 (Real.rpow_pos_of_pos hlam₀_pos 1)
      _ = lam₀ ^ ((3 : ℝ) / 2) := by rw [← Real.rpow_add hlam₀_pos]; norm_num
  have hfreq0 : ∀ (t : ℝ) (ξ : ℤ), realFourierCoeff (u₀.eval t) ξ ≠ 0 →
      0 < |(ξ : ℝ)| ∧ |(ξ : ℝ)| < lam₀ ^ ((3 : ℝ) / 2) := fun t ξ hne ↦ by
    have hmem : ξ ∈ baseFreqBox m₀ := by
      by_contra hnot; exact hne (baseU_freq_support A m₀ r₁ r₂ t hnot)
    simp only [baseFreqBox, Finset.mem_insert, Finset.mem_singleton] at hmem
    have habs : |(ξ : ℝ)| = lam₀ := by
      rcases hmem with rfl | rfl
      · push_cast; exact abs_of_pos hlam₀_pos
      · push_cast; rw [abs_neg]; exact abs_of_pos hlam₀_pos
    rw [habs]; exact ⟨hlam₀_pos, hlam_lt_rpow⟩
  let st0 : IndState k σ ℓ s β δ C 0 :=
    { u := u₀, E := E₀, lam := lam₀, rad := r₂
      hlam_pow := ⟨m₀, rfl⟩, hlam_ge := hlam₀_ge, hrad_pos := hr₂_pos
      hrad_le := by
        have h100 : (2 : ℝ) ^ (-((0 : ℕ) : ℤ) - 100) ≤ 1 / 8 := by norm_num
        dsimp [r₂]; linarith
      hrel := baseE_isRelaxedDispersiveSol k σ hodd A m₀ r₁ r₂
      hmean := baseU_coeff_zero A m₀ r₁ r₂
      hsupp_u := fun t ht ↦ baseU_eval_zero_outside hr₁₂ ht
      hsupp_E := fun t ht ↦ baseE_eval_zero_outside (by omega : 1 ≤ k) σ ℓ A m₀ hr₁₂ ht
      hfreq_u := fun t ξ hle ↦ by by_contra hne; linarith [(hfreq0 t ξ hne).2]
      hL1 := ⟨1 / 2, by norm_num, by
        simp only [CharP.cast_eq_zero, neg_zero, zpow_zero]; dsimp [δ]; linarith⟩
      hE_err := hE_lt, hsum := hsum₀
      hsum_lt := by
        have h100 : (2 : ℝ) ^ (-100 : ℤ) < 1 := by norm_num
        simp only [CharP.cast_eq_zero, neg_zero, zero_sub]
        dsimp [C]; linarith }
  exact ⟨δ, C, hδ, hC, st0, rfl, hfreq0⟩

private theorem exists_next_step {k : ℕ} (hk : 2 ≤ k) {σ : ℝ} (hσ : σ ^ 2 = 1) {ℓ : ℤ → ℝ}
    (hodd : ∀ ξ, ℓ (-ξ) = -ℓ ξ) {r Cℓ s β δ C : ℝ} (hr : 0 ≤ r) (hCℓ : 0 ≤ Cℓ)
    (hs : r + 1 < s) (hbound : ∀ ξ : ℤ, ξ ≠ 0 → |ℓ ξ / (ξ : ℝ)| ≤ Cℓ * |(ξ : ℝ)| ^ r)
    (hβ0 : 0 < β) (hβ : β < (1 / 16 : ℝ) * (1 - 1 / (k : ℝ))) (hδ : 0 < δ) {q : ℕ}
    (st : IndState k σ ℓ s β δ C q) : Nonempty (IndStep st) := by
  have hs1 : 1 < s := by linarith
  have hu_supp_rad : ∃ R : ℝ, ∀ (t : ℝ) (ξ : ℤ), R < |(ξ : ℝ)| →
      realFourierCoeff (st.u.eval t) ξ = 0 :=
    ⟨st.lam ^ ((3 : ℝ) / 2), fun t ξ hξ ↦ st.hfreq_u t ξ hξ.le⟩
  have hE_supp_Icc : ∀ t ∉ Set.Icc (0 : ℝ) 1, st.E.eval t = 0 := fun t ht ↦
    st.hsupp_E t fun hmem ↦ ht
      ⟨by linarith [hmem.1, st.hrad_le, zpow_pos (zero_lt_two (α := ℝ)) (-(q : ℤ) - 100)],
       by linarith [hmem.2, st.hrad_le, zpow_pos (zero_lt_two (α := ℝ)) (-(q : ℤ) - 100)]⟩
  obtain ⟨A, hA, _, N5, hN5⟩ := exists_A_and_N_item5_step_shifted hk hσ hs1 st.u st.E
    hu_supp_rad hE_supp_Icc st.hE_err st.hsum_lt
  let a := amplitudeFun k σ A st.E hA
  obtain ⟨Ma, hMa, ha_sup⟩ := a.exists_sup_bound
  obtain ⟨N1, hN1⟩ := exists_N_stageLam_gt (q + 1)
    (max st.lam ((2 : ℝ) ^ (((q + 101 : ℕ) : ℝ) / β)))
  obtain ⟨Nfreq, hNfreq⟩ := exists_N_freq_annulus (q := q + 1) (by omega) st.lam
  let εLp : ℝ := min (δ * (2 : ℝ) ^ (-((q + 1 : ℕ) : ℤ))) ((2 : ℝ) ^ (-((q + 1 : ℕ) : ℤ)))
  have hεLp : 0 < εLp := lt_min (mul_pos hδ (zpow_pos zero_lt_two _)) (zpow_pos zero_lt_two _)
  obtain ⟨NLp, hNLp⟩ := exists_N_stageIncrement_Lp_le (k := k) (q + 1) a hMa ha_sup zero_le_one
    (one_le_lpTargetExp hk (q + 1)) (lpTargetExp_lt_k k (q + 1)) hεLp
  have hNSob_ex : ∃ NSob : ℕ, 3 ≤ k → ∀ N ≥ NSob, ∀ (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h),
      (∀ t ∈ Set.Icc (0 : ℝ) 1, |h t| ≤ 1) →
      ∀ α ∈ Set.Icc (0 : ℝ) (sobolevTargetExp k (q + 1)), ∀ t ∈ Set.Icc (0 : ℝ) 1,
        dotSobolevNorm α (realFourierCoeff ((stageIncrement k (q + 1) N a h hh).eval t)) ≤
          (2 : ℝ) ^ (-((q + 1 : ℕ) : ℤ)) := by
    by_cases hk3 : 3 ≤ k
    · obtain ⟨NSob, hNSob⟩ := exists_N_stageIncrement_dotSobolev_le hk3 (by omega : 1 ≤ q + 1)
        a hMa ha_sup zero_le_one (zpow_pos zero_lt_two (-((q + 1 : ℕ) : ℤ)))
      exact ⟨NSob, fun _ ↦ hNSob⟩
    · exact ⟨0, fun h ↦ absurd h hk3⟩
  obtain ⟨NSob, hNSob⟩ := hNSob_ex
  obtain ⟨N4, hN4⟩ := exists_N_nextErrorDispersive_small hk hσ hodd hr hCℓ hs hbound hβ0 hβ
    timeCutoffDerivConst_pos.le (q + 1) st.u st.E A hA
    (zpow_pos zero_lt_two (-((q + 1 : ℕ) : ℤ) - 200))
  let N : ℕ := max (max (max N1 Nfreq) (max NLp NSob)) (max N4 N5)
  have hN_1 : N1 ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hN_freq : Nfreq ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hN_Lp : NLp ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hN_Sob : NSob ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hN_4 : N4 ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have hN_5 : N5 ≤ N := (le_max_right _ _).trans (le_max_right _ _)
  rcases hNfreq N hN_freq with ⟨hN2, hfreq_lo, hfreq_hi⟩
  let lamNext : ℝ := stageLam (q + 1) N
  have hlam_gt : max st.lam ((2 : ℝ) ^ (((q + 101 : ℕ) : ℝ) / β)) < lamNext := hN1 N hN_1
  have hlam_lt : st.lam < lamNext := lt_of_le_of_lt (le_max_left _ _) hlam_gt
  have hradNext_le : st.rad + lamNext ^ (-β) ≤ 1 / 4 - (2 : ℝ) ^ (-((q + 1 : ℕ) : ℤ) - 100) :=
    item1_step hβ0 st.hrad_le ((le_max_right _ _).trans hlam_gt.le)
  let r₁ : ℝ := st.rad; let r₂ : ℝ := st.rad + lamNext ^ (-β)
  have hr₁₂ : r₁ < r₂ := by
    dsimp [r₁, r₂]; linarith [Real.rpow_pos_of_pos (stageLam_pos (q + 1) N) (-β)]
  let h : ℝ → ℝ := timeCutoff r₁ r₂; have hh : ContDiff ℝ ∞ h := timeCutoff_smooth r₁ r₂
  have hh01 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h t ∧ h t ≤ 1 := fun t _ ↦
    ⟨timeCutoff_nonneg r₁ r₂ t, timeCutoff_le_one r₁ r₂ t⟩
  have hh_abs : ∀ t ∈ Set.Icc (0 : ℝ) 1, |h t| ≤ 1 := fun t ht ↦ by
    rw [abs_of_nonneg (hh01 t ht).1]; exact (hh01 t ht).2
  have hh_E : ∀ t ∈ Set.Icc (0 : ℝ) 1, st.E.eval t ≠ 0 → h t = 1 := fun t _ hne ↦
    timeCutoff_eq_one_of_mem_Icc hr₁₂ (Set.Ioo_subset_Icc_self (by
      by_contra hnot; exact hne (st.hsupp_E t hnot)))
  have hh_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |deriv h t| ≤ timeCutoffDerivConst * lamNext ^ β := fun t _ ↦
    (abs_deriv_timeCutoff_le hr₁₂ t).trans_eq <| by
      rw [show r₂ - r₁ = lamNext ^ (-β) by dsimp [r₁, r₂]; ring,
        Real.rpow_neg (stageLam_pos (q + 1) N).le, div_inv_eq_mul]
  let w := stageIncrement k (q + 1) N a h hh; let v := stageAntideriv k (q + 1) N a h hh
  let uNext := st.u.add w
  let ENext := nextErrorDispersive k σ ℓ (stageIncrementFreqBox (q + 1) N) st.u st.E w v
  have hdiff_eq : ∀ t : ℝ, uNext.eval t - st.u.eval t = w.eval t := fun t ↦ by ext x; simp [uNext]
  have hsupp_next := fun t (ht : t ∉ Set.Ioo (1 / 2 - r₂) (1 / 2 + r₂)) ↦
    nextErrorDispersive_temporal_support (by omega : 1 ≤ k) σ ℓ (stageIncrementFreqBox (q + 1) N)
      (fun s hs ↦ st.hsupp_u s fun hm ↦ hs ⟨by linarith [hm.1], by linarith [hm.2]⟩)
      (fun s hs ↦ st.hsupp_E s fun hm ↦ hs ⟨by linarith [hm.1], by linarith [hm.2]⟩)
      (fun s hs ↦ stageIncrement_support_t k (q + 1) N a h hh
        (timeCutoff_eq_zero_of_notMem_Ioo hr₁₂ hs))
      (fun s hs ↦ stageAntideriv_support_t k (q + 1) N a h hh
        (timeCutoff_eq_zero_of_notMem_Ioo hr₁₂ hs)) ht
  have hLp_all : ∀ {p : ℝ≥0∞}, 1 ≤ p → p ≤ ENNReal.ofReal (lpTargetExp k (q + 1)) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, (eLpNorm (w.eval t) p circleMeasure).toReal ≤ εLp :=
    fun hp1 hple t ht ↦ by
      have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (hNLp N hN_Lp h hh hh_abs hp1 hple t ht)
      rwa [ENNReal.toReal_ofReal hεLp.le] at hreal
  have hL1_w : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (eLpNorm (w.eval t) 1 circleMeasure).toReal ≤ δ * (2 : ℝ) ^ (-((q + 1 : ℕ) : ℤ)) :=
    fun t ht ↦ (hLp_all (p := 1) le_rfl (by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (one_le_lpTargetExp hk (q + 1)))
      t ht).trans (min_le_left _ _)
  have hitem5 := hN5 N hN_5 h hh hh01 hh_E
  refine ⟨⟨{
    u := uNext, E := ENext, lam := lamNext, rad := r₂
    hlam_pow := stageLam_is_two_pow (q + 1) N, hlam_ge := two_le_stageLam (q + 1) (by omega)
    hrad_pos := by dsimp [r₂]; linarith [st.hrad_pos], hrad_le := hradNext_le
    hrel := fun t ξ ↦ relaxedDispersive_step_fourier (by omega : 1 ≤ k) hodd
      (stageIncrementFreqBox (q + 1) N) st.hrel (stageAntideriv_dx_one k (q + 1) hN2 a h hh)
      (fun τ _ hnot ↦ stageIncrement_coeff_eq_zero_of_notMem_freqBox k (q + 1) N a h hh τ hnot)
      t ξ
    hmean := fun t ↦ by
      rw [show uNext.eval t = fun x ↦ st.u.eval t x + w.eval t x from
          funext fun x ↦ st.u.add_eval w t x,
        realFourierCoeff_add (integrable_eval_slice' st.u t) (integrable_eval_slice' w t),
        st.hmean t, stageIncrement_coeff_zero k (q + 1) hN2 a h hh t, add_zero]
    hsupp_u := fun t ht ↦ (hsupp_next t ht).1, hsupp_E := fun t ht ↦ (hsupp_next t ht).2
    hfreq_u := fun t ξ hle ↦ by
      rw [show uNext.eval t = fun x ↦ st.u.eval t x + w.eval t x from
          funext fun x ↦ st.u.add_eval w t x,
        realFourierCoeff_add (integrable_eval_slice' st.u t) (integrable_eval_slice' w t)]
      have hlam_pow_le : st.lam ^ ((3 : ℝ) / 2) ≤ lamNext ^ ((3 : ℝ) / 2) :=
        Real.rpow_le_rpow (by linarith [st.hlam_ge]) hlam_lt.le (by norm_num)
      rw [st.hfreq_u t ξ (hlam_pow_le.trans hle),
        stageIncrement_coeff_eq_zero_of_gt k (q + 1) N a h hh t (hfreq_hi.trans_le hle), add_zero]
    hL1 := item3_eLpNorm_one_lower_step st.hL1 hL1_w
    hE_err := hN4 N hN_4 h hh hh01 hh_E hh_deriv
    hsum := hitem5.1, hsum_lt := hitem5.2 },
    hlam_lt, rfl,
    fun t ξ hne ↦ by
      rw [hdiff_eq t] at hne
      have hfs := stageIncrement_freq_support k (q + 1) a h hh t hne
      exact ⟨hfreq_lo.trans_le hfs.1, hfs.2.trans_lt hfreq_hi⟩,
    fun hp1 hple t ht ↦ by rw [hdiff_eq t]; exact (hLp_all hp1 hple t ht).trans (min_le_right _ _),
    fun hk3 α hα t ht ↦ by rw [hdiff_eq t]; exact hNSob hk3 N hN_Sob h hh hh_abs α hα t ht⟩⟩

/-- **Inductive Proposition (`\label{prop:ind}`, `gkdv.tex`, L941–984; general dispersive form,
L3884–3947):** for any $k \ge 2$, $\sigma^2 = 1$, odd symbol $\ell : \mathbb{Z} \to \mathbb{R}$
with $|\ell(\xi)/\xi| \le C_\ell |\xi|^r$ ($r \ge 0$), $s > r + 1$, and
$0 < \beta < \frac{1}{16}(1 - \frac{1}{k})$, there exist smooth sequences `(u q, E q)`, dyadic
frequencies `lam q`, and constants `δ, C > 0` satisfying Items 1–5 of Proposition `prop:ind` for
all `q : ℕ`. -/
theorem inductive_proposition_dispersive {k : ℕ} (hk : 2 ≤ k) {σ : ℝ} (hσ : σ ^ 2 = 1)
    {ℓ : ℤ → ℝ} (hodd : ∀ ξ, ℓ (-ξ) = -ℓ ξ) {r Cℓ s β : ℝ} (hr : 0 ≤ r) (hCℓ : 0 ≤ Cℓ)
    (hs : r + 1 < s) (hbound : ∀ ξ : ℤ, ξ ≠ 0 → |ℓ ξ / (ξ : ℝ)| ≤ Cℓ * |(ξ : ℝ)| ^ r)
    (hβ0 : 0 < β) (hβ : β < (1 / 16 : ℝ) * (1 - 1 / (k : ℝ))) :
    ∃ (u E : ℕ → SmoothSpacetimeFun) (lam : ℕ → ℝ) (δ C : ℝ),
      0 < δ ∧ 0 < C ∧
      (∀ q : ℕ,
        ((∃ m : ℕ, lam q = (2 : ℝ) ^ m) ∧ 1 ≤ lam q ∧
          (∀ q' ≤ q, (if q' = 0 then (0 : ℝ) else lam (q' - 1)) < lam q') ∧
          ∑ q' ∈ Finset.range (q + 1), lam q' ^ (-β) ≤ 1 / 4 - (2 : ℝ) ^ (-(q : ℤ) - 100)) ∧
        (IsRelaxedDispersiveSol k σ ℓ (u q) (E q) ∧
          (∀ t, realFourierCoeff ((u q).eval t) 0 = 0) ∧
          (∀ t ∉ Set.Ioo (1 / 2 - ∑ q' ∈ Finset.range (q + 1), lam q' ^ (-β))
              (1 / 2 + ∑ q' ∈ Finset.range (q + 1), lam q' ^ (-β)),
            (u q).eval t = 0 ∧ (E q).eval t = 0)) ∧
        ((∀ q' ≤ q, ∀ (t : ℝ) (ξ : ℤ),
            let uPrev := if q' = 0 then SmoothSpacetimeFun.zero else u (q' - 1)
            let lamPrev := if q' = 0 then (0 : ℝ) else lam (q' - 1)
            realFourierCoeff ((u q').eval t - uPrev.eval t) ξ ≠ 0 →
              2 * lamPrev ^ ((3 : ℝ) / 2) < |(ξ : ℝ)| ∧ |(ξ : ℝ)| < lam q' ^ ((3 : ℝ) / 2)) ∧
          (∃ t ∈ Set.Icc (0 : ℝ) 1,
            δ * (1 + (2 : ℝ) ^ (-(q : ℤ))) < (eLpNorm ((u q).eval t) 1 circleMeasure).toReal)) ∧
        (dotWienerSTNorm (-s) (E q).toTimeCoeff < (2 : ℝ) ^ (-(q : ℤ) - 200)) ∧
        (IsAbsSummableProduct k (-s) (fun _ ↦ (u q).toTimeCoeff) ∧
          absSummableProductSum k (-s) (fun _ ↦ (u q).toTimeCoeff) <
            C - (2 : ℝ) ^ (-(q : ℤ) - 100))) ∧
      (∀ p : ℝ, 1 ≤ p → p < (k : ℝ) → ∃ Cp > 0, ∀ q' : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        let uPrev := if q' = 0 then SmoothSpacetimeFun.zero else u (q' - 1)
        (eLpNorm ((u q').eval t - uPrev.eval t) (ENNReal.ofReal p) circleMeasure).toReal ≤
          Cp * (2 : ℝ) ^ (-(q' : ℤ))) ∧
      (3 ≤ k → ∀ α : ℝ, 0 < α → α < (1 : ℝ) / 2 - 1 / (k : ℝ) →
        ∃ Cα > 0, ∀ q' : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          let uPrev := if q' = 0 then SmoothSpacetimeFun.zero else u (q' - 1)
          dotSobolevNorm α (realFourierCoeff ((u q').eval t - uPrev.eval t)) ≤
            Cα * (2 : ℝ) ^ (-(q' : ℤ))) := by
  obtain ⟨δ, C, hδ, hC, st0, hrad0, hfreq0⟩ := exists_base_state hk hodd (s := s) hβ0
  let stepFn : ∀ q, (st : IndState k σ ℓ s β δ C q) → IndStep st := fun q st ↦
    Classical.choice (exists_next_step hk hσ hodd hr hCℓ hs hbound hβ0 hβ hδ st)
  let seq : ∀ q : ℕ, IndState k σ ℓ s β δ C q := Nat.rec st0 (fun q st ↦ (stepFn q st).next)
  let u : ℕ → SmoothSpacetimeFun := fun q ↦ (seq q).u
  let E : ℕ → SmoothSpacetimeFun := fun q ↦ (seq q).E
  let lam : ℕ → ℝ := fun q ↦ (seq q).lam
  have hrad_sum : ∀ q : ℕ, (seq q).rad = ∑ q' ∈ Finset.range (q + 1), lam q' ^ (-β) := by
    intro q; induction q with
    | zero => simpa [lam, seq] using hrad0
    | succ q ih => rw [Finset.sum_range_succ, ← ih]; exact (stepFn q (seq q)).hrad_eq
  have hlam_inc : ∀ q' : ℕ, (if q' = 0 then (0 : ℝ) else lam (q' - 1)) < lam q' := fun q' ↦ by
    cases q' with
    | zero => simp only [↓reduceIte]; linarith [(seq 0).hlam_ge]
    | succ q => simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
                exact (stepFn q (seq q)).hlam_lt
  have hfreq_all : ∀ (q' : ℕ) (t : ℝ) (ξ : ℤ),
      let uPrev := if q' = 0 then SmoothSpacetimeFun.zero else u (q' - 1)
      let lamPrev := if q' = 0 then (0 : ℝ) else lam (q' - 1)
      realFourierCoeff ((u q').eval t - uPrev.eval t) ξ ≠ 0 →
        2 * lamPrev ^ ((3 : ℝ) / 2) < |(ξ : ℝ)| ∧ |(ξ : ℝ)| < lam q' ^ ((3 : ℝ) / 2) := by
    intro q' t ξ uPrev lamPrev hne
    cases q' with
    | zero =>
      have h0 : (u 0).eval t - uPrev.eval t = (u 0).eval t := by ext x; simp [uPrev]
      rw [h0] at hne
      simpa [lam, seq, lamPrev, Real.zero_rpow (by norm_num : ((3 : ℝ) / 2) ≠ 0)] using
        hfreq0 t ξ hne
    | succ q => exact (stepFn q (seq q)).hfreq_diff t ξ hne
  let diffFun : ℕ → SmoothSpacetimeFun := fun q' ↦
    if q' = 0 then u 0 else (u q').add ((u (q' - 1)).smul (-1))
  have hdiff_ev : ∀ q' t, (diffFun q').eval t =
      (u q').eval t - (if q' = 0 then SmoothSpacetimeFun.zero else u (q' - 1)).eval t :=
    fun q' t ↦ by
      cases q' with
      | zero => ext x; simp [diffFun]
      | succ q => ext x; simp [diffFun]; ring
  refine ⟨u, E, lam, δ, C, hδ, hC, fun q ↦ ?_, ?_, ?_⟩
  · refine ⟨⟨(seq q).hlam_pow, by linarith [(seq q).hlam_ge], fun q' _ ↦ hlam_inc q',
        hrad_sum q ▸ (seq q).hrad_le⟩,
      ⟨(seq q).hrel, (seq q).hmean, fun t ht ↦ by
        rw [← hrad_sum q] at ht; exact ⟨(seq q).hsupp_u t ht, (seq q).hsupp_E t ht⟩⟩,
      ⟨fun q' _ t ξ ↦ hfreq_all q' t ξ, (seq q).hL1⟩,
      (seq q).hE_err, ⟨(seq q).hsum, (seq q).hsum_lt⟩⟩
  · intro p hp1 hpk
    obtain ⟨q₀, hq₀⟩ := exists_q0_lpTargetExp_ge hpk
    let N₀ : ℕ := max q₀ 1
    let Mf : ℕ → ℝ := fun q' ↦ (diffFun q').exists_sup_bound.choose
    have hMf_nn : ∀ q', 0 ≤ Mf q' := fun q' ↦ (diffFun q').exists_sup_bound.choose_spec.1
    let Cp : ℝ := 1 + ∑ q' ∈ Finset.range N₀, Mf q' * (2 : ℝ) ^ (q' : ℤ)
    have hCp1 : 1 ≤ Cp := le_add_of_nonneg_right
      (Finset.sum_nonneg fun q' _ ↦ mul_nonneg (hMf_nn q') (zpow_pos zero_lt_two _).le)
    refine ⟨Cp, by linarith, fun q' t ht ↦ ?_⟩
    dsimp only
    by_cases hlt : q' < N₀
    · rw [← hdiff_ev q' t]
      have hterm : Mf q' * (2 : ℝ) ^ (q' : ℤ) ≤ Cp := by
        have hsing := Finset.single_le_sum (f := fun j : ℕ ↦ Mf j * (2 : ℝ) ^ (j : ℤ))
          (fun j _ ↦ mul_nonneg (hMf_nn j) (zpow_pos zero_lt_two _).le) (Finset.mem_range.2 hlt)
        dsimp [Cp]; linarith
      calc (eLpNorm ((diffFun q').eval t) (ENNReal.ofReal p) circleMeasure).toReal
          ≤ Mf q' := eLpNorm_toReal_le_of_abs_le (continuous_eval_slice' (diffFun q') t)
            (hMf_nn q') ((diffFun q').exists_sup_bound.choose_spec.2 t ht)
        _ = (Mf q' * (2 : ℝ) ^ (q' : ℤ)) * (2 : ℝ) ^ (-(q' : ℤ)) := by
            rw [mul_assoc, ← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero, mul_one]
        _ ≤ Cp * (2 : ℝ) ^ (-(q' : ℤ)) :=
            mul_le_mul_of_nonneg_right hterm (zpow_pos zero_lt_two _).le
    · have hge : N₀ ≤ q' := not_lt.1 hlt
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ((le_max_right q₀ 1).trans hge)
      have hstep := (stepFn m (seq m)).hLp_diff
        (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1)
        (ENNReal.ofReal_le_ofReal (hq₀ (m + 1) ((le_max_left q₀ 1).trans hge))) t ht
      exact hstep.trans (le_mul_of_one_le_left (zpow_pos zero_lt_two _).le hCp1)
  · intro hk3 α hα0 hα_lt
    obtain ⟨q₀, hq₀1, hq₀⟩ := exists_q0_sobolevTargetExp_ge hα_lt
    let Bα : ℕ → ℝ := fun q' ↦
      (lam q' ^ ((3 : ℝ) / 2)) ^ α * (diffFun q').exists_sup_bound.choose
    have hBα_nn : ∀ q', 0 ≤ Bα q' := fun q' ↦ mul_nonneg
      (Real.rpow_nonneg (Real.rpow_nonneg (by linarith [(seq q').hlam_ge]) _) _)
      (diffFun q').exists_sup_bound.choose_spec.1
    let Cα : ℝ := 1 + ∑ q' ∈ Finset.range q₀, Bα q' * (2 : ℝ) ^ (q' : ℤ)
    have hCα1 : 1 ≤ Cα := le_add_of_nonneg_right
      (Finset.sum_nonneg fun q' _ ↦ mul_nonneg (hBα_nn q') (zpow_pos zero_lt_two _).le)
    refine ⟨Cα, by linarith, fun q' t ht ↦ ?_⟩
    dsimp only
    by_cases hlt : q' < q₀
    · rw [← hdiff_ev q' t]
      have hfreq : ∀ ξ : ℤ, lam q' ^ ((3 : ℝ) / 2) < |(ξ : ℝ)| →
          realFourierCoeff ((diffFun q').eval t) ξ = 0 := fun ξ hgt ↦ by
        by_contra hne; rw [hdiff_ev q' t] at hne; linarith [(hfreq_all q' t ξ hne).2]
      have hbd : dotSobolevNorm α (realFourierCoeff ((diffFun q').eval t)) ≤ Bα q' :=
        (dotSobolevNorm_le_of_freq_bound (continuous_eval_slice' (diffFun q') t)
          (Real.rpow_nonneg (by linarith [(seq q').hlam_ge]) _) hα0.le hfreq).2.trans
          (mul_le_mul_of_nonneg_left
            (eLpNorm_toReal_le_of_abs_le (continuous_eval_slice' (diffFun q') t)
              (diffFun q').exists_sup_bound.choose_spec.1
              ((diffFun q').exists_sup_bound.choose_spec.2 t ht))
            (Real.rpow_nonneg (Real.rpow_nonneg (by linarith [(seq q').hlam_ge]) _) _))
      have hterm : Bα q' * (2 : ℝ) ^ (q' : ℤ) ≤ Cα := by
        have hsing := Finset.single_le_sum (f := fun j : ℕ ↦ Bα j * (2 : ℝ) ^ (j : ℤ))
          (fun j _ ↦ mul_nonneg (hBα_nn j) (zpow_pos zero_lt_two _).le) (Finset.mem_range.2 hlt)
        dsimp [Cα]; linarith
      calc dotSobolevNorm α (realFourierCoeff ((diffFun q').eval t))
          ≤ Bα q' := hbd
        _ = (Bα q' * (2 : ℝ) ^ (q' : ℤ)) * (2 : ℝ) ^ (-(q' : ℤ)) := by
            rw [mul_assoc, ← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero, mul_one]
        _ ≤ Cα * (2 : ℝ) ^ (-(q' : ℤ)) :=
            mul_le_mul_of_nonneg_right hterm (zpow_pos zero_lt_two _).le
    · have hge : q₀ ≤ q' := not_lt.1 hlt
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (hq₀1.trans hge)
      have hstep := (stepFn m (seq m)).hSob_diff hk3 α ⟨hα0.le, hq₀ (m + 1) hge⟩ t ht
      exact hstep.trans (le_mul_of_one_le_left (zpow_pos zero_lt_two _).le hCα1)

/-- **Inductive Proposition for periodic $k$-gKdV (`\label{prop:ind}`, `gkdv.tex`, L941–984):**
specialization of `inductive_proposition_dispersive` to the Airy symbol `gkdvSymbol` (`s > 3`). -/
theorem inductive_proposition {k : ℕ} (hk : 2 ≤ k) {σ : ℝ} (hσ : σ ^ 2 = 1)
    {s β : ℝ} (hs : 3 < s) (hβ0 : 0 < β) (hβ : β < (1 / 16 : ℝ) * (1 - 1 / (k : ℝ))) :
    ∃ (u E : ℕ → SmoothSpacetimeFun) (lam : ℕ → ℝ) (δ C : ℝ),
      0 < δ ∧ 0 < C ∧
      (∀ q : ℕ,
        ((∃ m : ℕ, lam q = (2 : ℝ) ^ m) ∧ 1 ≤ lam q ∧
          (∀ q' ≤ q, (if q' = 0 then (0 : ℝ) else lam (q' - 1)) < lam q') ∧
          ∑ q' ∈ Finset.range (q + 1), lam q' ^ (-β) ≤ 1 / 4 - (2 : ℝ) ^ (-(q : ℤ) - 100)) ∧
        (IsRelaxedGKdVSol k σ (u q) (E q) ∧
          (∀ t, realFourierCoeff ((u q).eval t) 0 = 0) ∧
          (∀ t ∉ Set.Ioo (1 / 2 - ∑ q' ∈ Finset.range (q + 1), lam q' ^ (-β))
              (1 / 2 + ∑ q' ∈ Finset.range (q + 1), lam q' ^ (-β)),
            (u q).eval t = 0 ∧ (E q).eval t = 0)) ∧
        ((∀ q' ≤ q, ∀ (t : ℝ) (ξ : ℤ),
            let uPrev := if q' = 0 then SmoothSpacetimeFun.zero else u (q' - 1)
            let lamPrev := if q' = 0 then (0 : ℝ) else lam (q' - 1)
            realFourierCoeff ((u q').eval t - uPrev.eval t) ξ ≠ 0 →
              2 * lamPrev ^ ((3 : ℝ) / 2) < |(ξ : ℝ)| ∧ |(ξ : ℝ)| < lam q' ^ ((3 : ℝ) / 2)) ∧
          (∃ t ∈ Set.Icc (0 : ℝ) 1,
            δ * (1 + (2 : ℝ) ^ (-(q : ℤ))) < (eLpNorm ((u q).eval t) 1 circleMeasure).toReal)) ∧
        (dotWienerSTNorm (-s) (E q).toTimeCoeff < (2 : ℝ) ^ (-(q : ℤ) - 200)) ∧
        (IsAbsSummableProduct k (-s) (fun _ ↦ (u q).toTimeCoeff) ∧
          absSummableProductSum k (-s) (fun _ ↦ (u q).toTimeCoeff) <
            C - (2 : ℝ) ^ (-(q : ℤ) - 100))) ∧
      (∀ p : ℝ, 1 ≤ p → p < (k : ℝ) → ∃ Cp > 0, ∀ q' : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        let uPrev := if q' = 0 then SmoothSpacetimeFun.zero else u (q' - 1)
        (eLpNorm ((u q').eval t - uPrev.eval t) (ENNReal.ofReal p) circleMeasure).toReal ≤
          Cp * (2 : ℝ) ^ (-(q' : ℤ))) ∧
      (3 ≤ k → ∀ α : ℝ, 0 < α → α < (1 : ℝ) / 2 - 1 / (k : ℝ) →
        ∃ Cα > 0, ∀ q' : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          let uPrev := if q' = 0 then SmoothSpacetimeFun.zero else u (q' - 1)
          dotSobolevNorm α (realFourierCoeff ((u q').eval t - uPrev.eval t)) ≤
            Cα * (2 : ℝ) ^ (-(q' : ℤ))) := by
  obtain ⟨u, E, lam, δ, C, hδ, hC, hq, hLp, hSob⟩ :=
    inductive_proposition_dispersive hk hσ gkdvSymbol_odd (r := 2) (Cℓ := (2 * Real.pi) ^ 3)
      (s := s) (by norm_num) (by positivity) (by linarith) gkdvSymbol_div_bound hβ0 hβ
  refine ⟨u, E, lam, δ, C, hδ, hC, fun q ↦ ?_, hLp, hSob⟩
  rcases hq q with ⟨h1, ⟨hrel, hmean, hsupp⟩, h3, h4, h5⟩
  exact ⟨h1, ⟨(isRelaxedDispersiveSol_gkdvSymbol_iff k σ (u q) (E q)).1 hrel, hmean, hsupp⟩,
    h3, h4, h5⟩

end Papers.arxiv_2606_06916
