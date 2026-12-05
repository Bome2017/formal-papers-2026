module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "On convolved weight
   matrices and local solvability with controlled loss of regularity", arXiv:2607.28112,
   https://arxiv.org/abs/2607.28112. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28112.HyperbolicFourierSlice
public import Papers.arxiv_2607_28112.HyperbolicOperator
public import Papers.arxiv_2607_28112.PDOGrowthRelations

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Transformed Hyperbolic ODE Solution, Exponential Decay, and Polynomial Decay

Formalizes the explicit ODE solution `uHat` to `(∂_t + a t^p ξ^{2k} - b t^q ξ^k) û(ξ, t) = f̂(ξ, t)`
with initial condition `û(ξ, -T) = 0`, its smoothness, joint `(ξ, t)` continuity of all time
derivatives, exponential associated-weight decay, and rapid polynomial decay uniform on compact
time intervals.

## Main declarations

- `Papers.arxiv_2607_28112.uHat`, `uHat_def`, `uHat_eq_integral`, `uHat_eq_zero_of_le_neg`.
- `Papers.arxiv_2607_28112.hasDerivAt_uHat`, `deriv_uHat`, `contDiff_uHat`.
- `Papers.arxiv_2607_28112.iteratedDeriv_phasePoly_eq`, `continuous_iteratedDeriv_phasePoly`,
  `norm_iteratedDeriv_phasePoly_le`, `continuous_iteratedDeriv_uHat`.
- `Papers.arxiv_2607_28112.norm_uHat_exp_decay_of_bound`, `uHat_poly_decay`.

## Source correspondence & errata

- `Convolvedweights.tex`: Section 4.3
  (`Theorem \ref{Thm12igeneral}`, `\eqref{mainPDEequ2}`–`\eqref{Thm12igeneralequ1}`).
- Errata: None.
-/

public section

namespace Papers.arxiv_2607_28112

open Complex Filter Finset MeasureTheory MultiIndex Real Set TopologicalSpace
open scoped ContDiff Distributions Topology

noncomputable section HyperbolicODEImpl

/-! ### ODE Solution `uHat`, Time Differentiation, and Smoothness -/

/-- Explicit solution to the transformed ODE `(∂_t + phasePoly) û(ξ, t) = f̂(ξ, t)` vanishing
for `t ≤ -T`: `û(ξ, t) = ∫_{-T}^t exp(B(ξ, t, t')) f̂(ξ, t') dt'`. -/
noncomputable def uHat (a b : ℝ) (p q k : ℕ) (T : ℝ) (f : (Fin 2 → ℝ) → ℂ) (ξ t : ℝ) : ℂ :=
  Complex.exp ((phaseB a b p q k ξ t 0 : ℝ) : ℂ) *
    ∫ t' in (-T)..t, Complex.exp ((-phaseB a b p q k ξ t' 0 : ℝ) : ℂ) * fHat f ξ t'

theorem uHat_def (a b : ℝ) (p q k : ℕ) (T : ℝ) (f : (Fin 2 → ℝ) → ℂ) (ξ t : ℝ) :
    uHat a b p q k T f ξ t = Complex.exp ((phaseB a b p q k ξ t 0 : ℝ) : ℂ) *
      ∫ t' in (-T)..t, Complex.exp ((-phaseB a b p q k ξ t' 0 : ℝ) : ℂ) * fHat f ξ t' := by
  rfl

/-- Equivalent integral representation `uHat ... ξ t = ∫_{-T}^t exp(B(ξ, t, t')) f̂(ξ, t') dt'`. -/
theorem uHat_eq_integral (a b : ℝ) (p q k : ℕ) (T : ℝ) (f : (Fin 2 → ℝ) → ℂ) (ξ t : ℝ) :
    uHat a b p q k T f ξ t =
      ∫ t' in (-T)..t, Complex.exp ((phaseB a b p q k ξ t t' : ℝ) : ℂ) * fHat f ξ t' := by
  rw [uHat_def, ← intervalIntegral.integral_const_mul]
  congr 1 with t'
  have hph : phaseB a b p q k ξ t 0 + (-phaseB a b p q k ξ t' 0) =
      phaseB a b p q k ξ t t' := by
    simp only [phaseB_apply]; ring
  rw [← mul_assoc, ← Complex.exp_add, ← Complex.ofReal_add, hph]

/-- Vanishing of `uHat` for `t ≤ -T` when `f` is supported inside `(-T, T)^2`. -/
theorem uHat_eq_zero_of_le_neg {K : Compacts (Fin 2 → ℝ)} {T : ℝ}
    (hbox : ∀ v ∈ (K : Set (Fin 2 → ℝ)), |v 0| < T ∧ |v 1| < T)
    {f : (Fin 2 → ℝ) → ℂ} (hsupp : EqOn f 0 (K : Set (Fin 2 → ℝ))ᶜ)
    (a b : ℝ) (p q k : ℕ) (ξ : ℝ) {t : ℝ} (ht : t ≤ -T) :
    uHat a b p q k T f ξ t = 0 := by
  have hint :
      (∫ t' in (-T)..t, Complex.exp ((-phaseB a b p q k ξ t' 0 : ℝ) : ℂ) * fHat f ξ t') =
        ∫ _t' in (-T)..t, (0 : ℂ) :=
    intervalIntegral.integral_congr fun t' ht' ↦ by
      rw [Set.uIcc_of_ge ht] at ht'
      have hge : T ≤ |t'| := by linarith [ht'.2, neg_le_abs t']
      rw [fHat_eq_zero_of_abs_ge hbox hsupp ξ hge, mul_zero]
  rw [uHat_def, hint, intervalIntegral.integral_zero, mul_zero]

/-- Time derivative of `uHat`: `∂_t û(ξ, t) = -phasePoly(ξ, t) û(ξ, t) + f̂(ξ, t)`. -/
theorem hasDerivAt_uHat {K : Compacts (Fin 2 → ℝ)} {T : ℝ}
    (hbox : ∀ v ∈ (K : Set (Fin 2 → ℝ)), |v 0| < T ∧ |v 1| < T)
    {f : (Fin 2 → ℝ) → ℂ} (hf_cd : ContDiff ℝ ∞ f) (hsupp : EqOn f 0 (K : Set (Fin 2 → ℝ))ᶜ)
    (a b : ℝ) (p q k : ℕ) (ξ t : ℝ) :
    HasDerivAt (uHat a b p q k T f ξ)
      (-(phasePoly a b p q k ξ t : ℂ) * uHat a b p q k T f ξ t + fHat f ξ t) t := by
  let g₁ : ℝ → ℂ := fun s ↦ Complex.exp ((phaseB a b p q k ξ s 0 : ℝ) : ℂ)
  let φ : ℝ → ℂ := fun t' ↦ Complex.exp ((-phaseB a b p q k ξ t' 0 : ℝ) : ℂ) * fHat f ξ t'
  let g₂ : ℝ → ℂ := fun s ↦ ∫ t' in (-T)..s, φ t'
  have hg₁ : HasDerivAt g₁ (-(phasePoly a b p q k ξ t : ℂ) * g₁ t) t := by
    have hph := (hasDerivAt_phaseB a b p q k ξ t 0).ofReal_comp
    have hexp := (Complex.hasDerivAt_exp _).comp t hph
    have hd : Complex.exp ((phaseB a b p q k ξ t 0 : ℝ) : ℂ) *
        ((-phasePoly a b p q k ξ t : ℝ) : ℂ) = -(phasePoly a b p q k ξ t : ℂ) * g₁ t := by
      simp only [g₁]; push_cast; ring
    exact hd ▸ hexp
  have hph_cont : Continuous fun t' : ℝ ↦ phaseB a b p q k ξ t' 0 := by
    simp only [phaseB_apply]; fun_prop
  have hf_cont : Continuous (fHat f ξ) :=
    (contDiff_and_iteratedDeriv_fHat hbox hf_cd hsupp ξ).1.continuous
  have hφ_cont : Continuous φ :=
    (Complex.continuous_exp.comp (Complex.continuous_ofReal.comp hph_cont.neg)).mul hf_cont
  have hg₂ : HasDerivAt g₂ (φ t) t :=
    intervalIntegral.integral_hasDerivAt_right (hφ_cont.intervalIntegrable (-T) t)
      (hφ_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hφ_cont.continuousAt
  have hexp_inv : g₁ t * Complex.exp ((-phaseB a b p q k ξ t 0 : ℝ) : ℂ) = 1 := by
    dsimp only [g₁]
    rw [← Complex.exp_add, ← Complex.ofReal_add, add_neg_cancel, Complex.ofReal_zero,
      Complex.exp_zero]
  have hderiv : (-(phasePoly a b p q k ξ t : ℂ) * g₁ t) * g₂ t + g₁ t * φ t =
      -(phasePoly a b p q k ξ t : ℂ) * uHat a b p q k T f ξ t + fHat f ξ t := by
    dsimp only [φ]
    rw [← mul_assoc (g₁ t), hexp_inv, one_mul, uHat_def]
    dsimp only [g₁, g₂]
    ring
  have heq : uHat a b p q k T f ξ = g₁ * g₂ := funext fun s ↦ by rw [uHat_def]; rfl
  rw [← hderiv, heq]
  exact hg₁.mul hg₂

/-- Derivative identity for `uHat`: `∂_t û(ξ, t) = -phasePoly(ξ, t) * û(ξ, t) + f̂(ξ, t)`. -/
theorem deriv_uHat {K : Compacts (Fin 2 → ℝ)} {T : ℝ}
    (hbox : ∀ v ∈ (K : Set (Fin 2 → ℝ)), |v 0| < T ∧ |v 1| < T)
    {f : (Fin 2 → ℝ) → ℂ} (hf_cd : ContDiff ℝ ∞ f) (hsupp : EqOn f 0 (K : Set (Fin 2 → ℝ))ᶜ)
    (a b : ℝ) (p q k : ℕ) (ξ : ℝ) :
    deriv (uHat a b p q k T f ξ) =
      fun t : ℝ ↦ -(phasePoly a b p q k ξ t : ℂ) * uHat a b p q k T f ξ t + fHat f ξ t :=
  funext fun t ↦ (hasDerivAt_uHat hbox hf_cd hsupp a b p q k ξ t).deriv

/-- Smoothness `ContDiff ℝ ∞` of `t ↦ uHat a b p q k T f ξ t`. -/
theorem contDiff_uHat {K : Compacts (Fin 2 → ℝ)} {T : ℝ}
    (hbox : ∀ v ∈ (K : Set (Fin 2 → ℝ)), |v 0| < T ∧ |v 1| < T)
    {f : (Fin 2 → ℝ) → ℂ} (hf_cd : ContDiff ℝ ∞ f) (hsupp : EqOn f 0 (K : Set (Fin 2 → ℝ))ᶜ)
    (a b : ℝ) (p q k : ℕ) (ξ : ℝ) :
    ContDiff ℝ ∞ (uHat a b p q k T f ξ) := by
  refine contDiff_infty.mpr fun n ↦ ?_
  induction n with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_uHat hbox hf_cd hsupp a b p q k ξ t).continuousAt)
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hasDerivAt_uHat hbox hf_cd hsupp a b p q k ξ t).differentiableAt,
      fun h ↦ absurd h (by simp), ?_⟩
    rw [deriv_uHat hbox hf_cd hsupp]
    have hP_re : ContDiff ℝ ∞ (phasePoly a b p q k ξ) := by
      have h : phasePoly a b p q k ξ = fun y : ℝ ↦ a * y ^ p * ξ ^ (2 * k) - b * y ^ q * ξ ^ k :=
        funext (phasePoly_apply a b p q k ξ)
      rw [h]; fun_prop
    have hP : ContDiff ℝ n (fun t : ℝ ↦ -(phasePoly a b p q k ξ t : ℂ)) :=
      (Complex.ofRealCLM.contDiff.comp hP_re).neg.of_le (by simp)
    have hF : ContDiff ℝ n (fHat f ξ) :=
      (contDiff_and_iteratedDeriv_fHat hbox hf_cd hsupp ξ).1.of_le (by simp)
    exact (hP.mul ih).add hF

/-! ### Phase Polynomial Derivatives and Joint Continuity of Time Derivatives -/

private lemma iteratedDeriv_ofReal (r : ℕ) (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (t : ℝ) :
    iteratedDeriv r (fun y : ℝ ↦ (g y : ℂ)) t = ((iteratedDeriv r g t : ℝ) : ℂ) := by
  induction r generalizing t with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ, show iteratedDeriv r (fun y : ℝ ↦ (g y : ℂ)) =
        fun y ↦ ((iteratedDeriv r g y : ℝ) : ℂ) from funext fun y ↦ ih y]
    have hd : HasDerivAt (iteratedDeriv r g) (deriv (iteratedDeriv r g) t) t :=
      (hg.differentiable_iteratedDeriv r
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top r))).differentiableAt.hasDerivAt
    exact hd.ofReal_comp.deriv

/-- Explicit formula for iterated time derivatives of the complexified phase polynomial. -/
theorem iteratedDeriv_phasePoly_eq (a b : ℝ) (p q k r : ℕ) (ξ t : ℝ) :
    iteratedDeriv r (fun y : ℝ ↦ (phasePoly a b p q k ξ y : ℂ)) t =
      ((a * ξ ^ (2 * k) * ((p.descFactorial r : ℝ) * t ^ (p - r)) -
        b * ξ ^ k * ((q.descFactorial r : ℝ) * t ^ (q - r)) : ℝ) : ℂ) := by
  have hP_cd : ContDiff ℝ ∞ (phasePoly a b p q k ξ) := by
    have h : phasePoly a b p q k ξ = fun y : ℝ ↦ a * y ^ p * ξ ^ (2 * k) - b * y ^ q * ξ ^ k :=
      funext (phasePoly_apply a b p q k ξ)
    rw [h]; fun_prop
  rw [iteratedDeriv_ofReal r (phasePoly a b p q k ξ) hP_cd t]
  congr 1
  have hsub : phasePoly a b p q k ξ =
      (fun y : ℝ ↦ (a * ξ ^ (2 * k)) * y ^ p) - (fun y : ℝ ↦ (b * ξ ^ k) * y ^ q) :=
    funext fun y ↦ by simp only [Pi.sub_apply, phasePoly_apply]; ring
  rw [hsub, iteratedDeriv_sub (by fun_prop) (by fun_prop), iteratedDeriv_const_mul_field,
    iteratedDeriv_const_mul_field, iteratedDeriv_pow, iteratedDeriv_pow]

/-- Joint continuity in `(ξ, t)` of `iteratedDeriv r (fun y ↦ (phasePoly ... ξ y : ℂ)) t`. -/
theorem continuous_iteratedDeriv_phasePoly (a b : ℝ) (p q k r : ℕ) :
    Continuous (fun q' : ℝ × ℝ ↦
      iteratedDeriv r (fun y : ℝ ↦ (phasePoly a b p q k q'.1 y : ℂ)) q'.2) := by
  simp_rw [iteratedDeriv_phasePoly_eq]; fun_prop

/-- Uniform polynomial bound in `ξ` of degree `2k` on `iteratedDeriv r (phasePoly ...)` for
`t ∈ Icc (-T₀) T₀`. -/
theorem norm_iteratedDeriv_phasePoly_le (a b : ℝ) (p q k r : ℕ) (T₀ : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ ξ : ℝ, ∀ t ∈ Icc (-T₀) T₀,
      ‖iteratedDeriv r (fun y : ℝ ↦ (phasePoly a b p q k ξ y : ℂ)) t‖ ≤
        C * (1 + |ξ|) ^ (2 * k) := by
  let C : ℝ := |a| * (p.descFactorial r : ℝ) * max T₀ 1 ^ (p - r) +
    |b| * (q.descFactorial r : ℝ) * max T₀ 1 ^ (q - r)
  refine ⟨C, by positivity, fun ξ t ht ↦ ?_⟩
  have htT : |t| ≤ max T₀ 1 :=
    (abs_le.mpr ⟨ht.1, ht.2⟩).trans (le_max_left T₀ 1)
  have hξ2k : |ξ| ^ (2 * k) ≤ (1 + |ξ|) ^ (2 * k) :=
    pow_le_pow_left₀ (abs_nonneg ξ) (le_add_of_nonneg_left zero_le_one) (2 * k)
  have hξk : |ξ| ^ k ≤ (1 + |ξ|) ^ (2 * k) :=
    (pow_le_pow_left₀ (abs_nonneg ξ) (le_add_of_nonneg_left zero_le_one) k).trans
      (pow_le_pow_right₀ (by linarith [abs_nonneg ξ]) (by omega))
  rw [iteratedDeriv_phasePoly_eq, Complex.norm_real, Real.norm_eq_abs]
  refine (abs_sub _ _).trans ?_
  have h1 : |a * ξ ^ (2 * k) * ((p.descFactorial r : ℝ) * t ^ (p - r))| ≤
      |a| * (p.descFactorial r : ℝ) * max T₀ 1 ^ (p - r) * (1 + |ξ|) ^ (2 * k) := by
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, Nat.abs_cast]
    calc |a| * |ξ| ^ (2 * k) * ((p.descFactorial r : ℝ) * |t| ^ (p - r))
        = |a| * (p.descFactorial r : ℝ) * |t| ^ (p - r) * |ξ| ^ (2 * k) := by ring
      _ ≤ |a| * (p.descFactorial r : ℝ) * max T₀ 1 ^ (p - r) * (1 + |ξ|) ^ (2 * k) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) htT _)
            (by positivity)) hξ2k (by positivity) (by positivity)
  have h2 : |b * ξ ^ k * ((q.descFactorial r : ℝ) * t ^ (q - r))| ≤
      |b| * (q.descFactorial r : ℝ) * max T₀ 1 ^ (q - r) * (1 + |ξ|) ^ (2 * k) := by
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, Nat.abs_cast]
    calc |b| * |ξ| ^ k * ((q.descFactorial r : ℝ) * |t| ^ (q - r))
        = |b| * (q.descFactorial r : ℝ) * |t| ^ (q - r) * |ξ| ^ k := by ring
      _ ≤ |b| * (q.descFactorial r : ℝ) * max T₀ 1 ^ (q - r) * (1 + |ξ|) ^ (2 * k) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) htT _)
            (by positivity)) hξk (by positivity) (by positivity)
  exact (add_le_add h1 h2).trans_eq (by dsimp only [C]; ring)

private lemma iteratedDeriv_uHat_succ {K : Compacts (Fin 2 → ℝ)} {T : ℝ}
    (hbox : ∀ v ∈ (K : Set (Fin 2 → ℝ)), |v 0| < T ∧ |v 1| < T)
    {f : (Fin 2 → ℝ) → ℂ} (hf_cd : ContDiff ℝ ∞ f) (hsupp : EqOn f 0 (K : Set (Fin 2 → ℝ))ᶜ)
    (a b : ℝ) (p q k j : ℕ) (ξ t : ℝ) :
    iteratedDeriv (j + 1) (uHat a b p q k T f ξ) t =
      -(∑ r ∈ Finset.range (j + 1), (j.choose r : ℂ) *
        iteratedDeriv r (fun y : ℝ ↦ (phasePoly a b p q k ξ y : ℂ)) t *
        iteratedDeriv (j - r) (uHat a b p q k T f ξ) t) +
        fHat (partialDerivVec ℝ (Pi.single 0 j) f) ξ t := by
  let Pξ : ℝ → ℂ := fun y ↦ (phasePoly a b p q k ξ y : ℂ)
  let Uξ : ℝ → ℂ := uHat a b p q k T f ξ
  let Fξ : ℝ → ℂ := fHat f ξ
  let NUξ : ℝ → ℂ := fun y ↦ -(Pξ y * Uξ y)
  have hP_cd : ContDiff ℝ ∞ Pξ := Complex.ofRealCLM.contDiff.comp (by
    have h : phasePoly a b p q k ξ = fun y : ℝ ↦ a * y ^ p * ξ ^ (2 * k) - b * y ^ q * ξ ^ k :=
      funext (phasePoly_apply a b p q k ξ)
    rw [h]; fun_prop)
  have hU_cd : ContDiff ℝ ∞ Uξ := contDiff_uHat hbox hf_cd hsupp a b p q k ξ
  have hNU_cd : ContDiff ℝ ∞ NUξ := (hP_cd.mul hU_cd).neg
  have hF_cd : ContDiff ℝ ∞ Fξ := (contDiff_and_iteratedDeriv_fHat hbox hf_cd hsupp ξ).1
  rw [iteratedDeriv_succ', deriv_uHat hbox hf_cd hsupp]
  have hfn : (fun t ↦ -(phasePoly a b p q k ξ t : ℂ) * uHat a b p q k T f ξ t + fHat f ξ t) =
      NUξ + Fξ := funext fun s ↦ by simp only [Pi.add_apply, NUξ, Pξ, Uξ, Fξ, neg_mul]
  rw [hfn, iteratedDeriv_add (hNU_cd.contDiffAt.of_le (by simp))
      (hF_cd.contDiffAt.of_le (by simp))]
  have hNU_eq : NUξ = -(Pξ * Uξ) := rfl
  rw [hNU_eq, iteratedDeriv_neg,
    iteratedDeriv_mul (hP_cd.contDiffAt.of_le (by simp)) (hU_cd.contDiffAt.of_le (by simp)),
    (contDiff_and_iteratedDeriv_fHat hbox hf_cd hsupp ξ).2 j t]

/-- Joint continuity in `(ξ, t)` of `iteratedDeriv j (uHat a b p q k T f ξ) t`. -/
theorem continuous_iteratedDeriv_uHat {K : Compacts (Fin 2 → ℝ)} {T : ℝ}
    (hbox : ∀ v ∈ (K : Set (Fin 2 → ℝ)), |v 0| < T ∧ |v 1| < T)
    {f : (Fin 2 → ℝ) → ℂ} (hf_cd : ContDiff ℝ ∞ f) (hsupp : EqOn f 0 (K : Set (Fin 2 → ℝ))ᶜ)
    (a b : ℝ) (p q k j : ℕ) :
    Continuous (fun q' : ℝ × ℝ ↦ iteratedDeriv j (uHat a b p q k T f q'.1) q'.2) := by
  suffices h : ∀ j : ℕ, ∀ i ≤ j,
      Continuous (fun q' : ℝ × ℝ ↦ iteratedDeriv i (uHat a b p q k T f q'.1) q'.2) from
    h j j le_rfl
  intro j; induction j with
  | zero =>
    intro i hi; obtain rfl : i = 0 := Nat.le_zero.mp hi
    simp_rw [iteratedDeriv_zero, uHat_def]
    have h1 : Continuous (fun q' : ℝ × ℝ ↦
        Complex.exp ((phaseB a b p q k q'.1 q'.2 0 : ℝ) : ℂ)) := by
      simp only [phaseB_apply]; fun_prop
    have hF : Continuous (Function.uncurry fun ξ t' : ℝ ↦
        Complex.exp ((-phaseB a b p q k ξ t' 0 : ℝ) : ℂ) * fHat f ξ t') :=
      (by simp only [phaseB_apply]; fun_prop : Continuous fun r : ℝ × ℝ ↦
        Complex.exp ((-phaseB a b p q k r.1 r.2 0 : ℝ) : ℂ)).mul
        (continuous_fHat_prod hbox hf_cd hsupp)
    exact h1.mul (intervalIntegral.continuous_parametric_primitive_of_continuous hF)
  | succ j ih =>
    intro i hi
    rcases Nat.lt_or_eq_of_le hi with hlt | rfl
    · exact ih i (Nat.lt_succ_iff.mp hlt)
    · have heq : (fun q' : ℝ × ℝ ↦ iteratedDeriv (j + 1) (uHat a b p q k T f q'.1) q'.2) =
          fun q' : ℝ × ℝ ↦ -(∑ r ∈ Finset.range (j + 1), (j.choose r : ℂ) *
            iteratedDeriv r (fun y : ℝ ↦ (phasePoly a b p q k q'.1 y : ℂ)) q'.2 *
            iteratedDeriv (j - r) (uHat a b p q k T f q'.1) q'.2) +
            fHat (partialDerivVec ℝ (Pi.single 0 j) f) q'.1 q'.2 :=
        funext fun q' ↦ iteratedDeriv_uHat_succ hbox hf_cd hsupp a b p q k j q'.1 q'.2
      rw [heq]
      refine Continuous.add ?_ (continuous_fHat_prod hbox
        (partialDerivVec_contDiff hf_cd (Pi.single 0 j))
        (eqOn_partialDerivVec_compl hsupp (Pi.single 0 j)))
      refine Continuous.neg ?_
      have hterm (r : ℕ) (hr : r ≤ j) : Continuous (fun q' : ℝ × ℝ ↦
          (j.choose r : ℂ) *
            iteratedDeriv r (fun y : ℝ ↦ (phasePoly a b p q k q'.1 y : ℂ)) q'.2 *
            iteratedDeriv (j - r) (uHat a b p q k T f q'.1) q'.2) :=
        (continuous_const.mul (continuous_iteratedDeriv_phasePoly a b p q k r)).mul
          (ih (j - r) (by omega))
      clear heq
      have hsub : ∀ s : Finset ℕ, (∀ r ∈ s, r ≤ j) → Continuous (fun q' : ℝ × ℝ ↦
          ∑ r ∈ s, (j.choose r : ℂ) *
            iteratedDeriv r (fun y : ℝ ↦ (phasePoly a b p q k q'.1 y : ℂ)) q'.2 *
            iteratedDeriv (j - r) (uHat a b p q k T f q'.1) q'.2) := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; exact continuous_const
        | @insert r s hrs ihs =>
          simp only [Finset.sum_insert hrs]
          exact (hterm r (hs r (Finset.mem_insert_self r s))).add
            (ihs fun r' hr' ↦ hs r' (Finset.mem_insert_of_mem hr'))
      exact hsub (Finset.range (j + 1)) fun r hr ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)

/-! ### Associated-Weight Exponential Decay and Polynomial Decay of `uHat` -/

/-- Global associated-weight exponential decay of `uHat a b p q k T f ξ t` in `ξ`, uniform
in all `t : ℝ`. -/
theorem norm_uHat_exp_decay_of_bound {K : Compacts (Fin 2 → ℝ)} {T : ℝ} (hT : 0 ≤ T)
    (hbox : ∀ v ∈ (K : Set (Fin 2 → ℝ)), |v 0| < T ∧ |v 1| < T)
    {f : (Fin 2 → ℝ) → ℂ} (hf_cd : ContDiff ℝ ∞ f) (hsupp : EqOn f 0 (K : Set (Fin 2 → ℝ))ᶜ)
    (a b : ℝ) (p q k : ℕ) {M N : ℕ → ℝ} {C₁ D c c₁ B_pdo r : ℝ} (hD : 0 ≤ D)
    (hphase : ∀ ξ t t' : ℝ, t' ≤ t → phaseB a b p q k ξ t t' ≤ C₁ * |ξ| ^ r)
    (hfhat : ∀ ξ t' : ℝ, ‖fHat f ξ t'‖ ≤ D * Real.exp (-assocFun1D M (c * |ξ|)))
    (hpdo : ∀ ξ : ℝ,
      assocFun1D N (c₁ * |ξ|) + C₁ * |ξ| ^ r ≤ assocFun1D M (c * |ξ|) + B_pdo) :
    ∀ ξ t : ℝ, ‖uHat a b p q k T f ξ t‖ ≤
      (2 * T * D * Real.exp B_pdo) * Real.exp (-assocFun1D N (c₁ * |ξ|)) := by
  intro ξ t
  let φ : ℝ → ℂ := fun t' ↦ Complex.exp ((phaseB a b p q k ξ t t' : ℝ) : ℂ) * fHat f ξ t'
  have h_integrand (t' : ℝ) (ht't : t' ≤ t) :
      ‖φ t'‖ ≤ (D * Real.exp B_pdo) * Real.exp (-assocFun1D N (c₁ * |ξ|)) := by
    dsimp only [φ]
    rw [norm_mul, Complex.norm_exp, Complex.ofReal_re]
    have hexp_ph : Real.exp (phaseB a b p q k ξ t t') ≤ Real.exp (C₁ * |ξ| ^ r) :=
      Real.exp_le_exp.mpr (hphase ξ t t' ht't)
    have hprod := mul_le_mul hexp_ph (hfhat ξ t') (norm_nonneg _) (Real.exp_pos _).le
    have hexp_comb : Real.exp (C₁ * |ξ| ^ r) * Real.exp (-assocFun1D M (c * |ξ|)) ≤
        Real.exp B_pdo * Real.exp (-assocFun1D N (c₁ * |ξ|)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [hpdo ξ])
    calc Real.exp (phaseB a b p q k ξ t t') * ‖fHat f ξ t'‖
        ≤ Real.exp (C₁ * |ξ| ^ r) * (D * Real.exp (-assocFun1D M (c * |ξ|))) := hprod
      _ = D * (Real.exp (C₁ * |ξ| ^ r) * Real.exp (-assocFun1D M (c * |ξ|))) := by ring
      _ ≤ D * (Real.exp B_pdo * Real.exp (-assocFun1D N (c₁ * |ξ|))) :=
          mul_le_mul_of_nonneg_left hexp_comb hD
      _ = (D * Real.exp B_pdo) * Real.exp (-assocFun1D N (c₁ * |ξ|)) := by ring
  rcases le_or_gt t (-T) with ht_neg | ht_gt_neg
  · rw [uHat_eq_zero_of_le_neg hbox hsupp a b p q k ξ ht_neg, norm_zero]
    positivity
  · rcases le_or_gt t T with ht_le_T | ht_gt_T
    · rw [uHat_eq_integral]
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := -T) (b := t)
        (f := φ) (C := (D * Real.exp B_pdo) * Real.exp (-assocFun1D N (c₁ * |ξ|))) fun t' ht' ↦ by
        rw [Set.uIoc_of_le ht_gt_neg.le] at ht'
        exact h_integrand t' ht'.2
      have hlen : |t - (-T)| ≤ 2 * T := by
        rw [abs_of_nonneg (by linarith)]; linarith
      refine hint.trans ?_
      calc (D * Real.exp B_pdo) * Real.exp (-assocFun1D N (c₁ * |ξ|)) * |t - -T|
          ≤ (D * Real.exp B_pdo) * Real.exp (-assocFun1D N (c₁ * |ξ|)) * (2 * T) :=
            mul_le_mul_of_nonneg_left hlen (by positivity)
        _ = (2 * T * D * Real.exp B_pdo) * Real.exp (-assocFun1D N (c₁ * |ξ|)) := by ring
    · have hφ_cont : Continuous φ := by
        have hph : Continuous fun t' : ℝ ↦ phaseB a b p q k ξ t t' := by
          simp only [phaseB_apply]; fun_prop
        exact (Complex.continuous_exp.comp (Complex.continuous_ofReal.comp hph)).mul
          (contDiff_and_iteratedDeriv_fHat hbox hf_cd hsupp ξ).1.continuous
      have hsplit : ∫ t' in (-T)..t, φ t' =
          (∫ t' in (-T)..T, φ t') + ∫ t' in T..t, φ t' :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hφ_cont.intervalIntegrable (-T) T) (hφ_cont.intervalIntegrable T t)).symm
      have htail : ∫ t' in T..t, φ t' = 0 := by
        have h0 : ∫ t' in T..t, φ t' = ∫ _t' in T..t, (0 : ℂ) :=
          intervalIntegral.integral_congr fun t' ht' ↦ by
            rw [Set.uIcc_of_le ht_gt_T.le] at ht'
            have hge : T ≤ |t'| := ht'.1.trans (le_abs_self t')
            dsimp only [φ]
            rw [fHat_eq_zero_of_abs_ge hbox hsupp ξ hge, mul_zero]
        rw [h0, intervalIntegral.integral_zero]
      rw [uHat_eq_integral]
      change ‖∫ t' in (-T)..t, φ t'‖ ≤ _
      rw [hsplit, htail, add_zero]
      have hTT : -T ≤ T := by linarith
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := -T) (b := T)
        (f := φ) (C := (D * Real.exp B_pdo) * Real.exp (-assocFun1D N (c₁ * |ξ|))) fun t' ht' ↦ by
        rw [Set.uIoc_of_le hTT] at ht'
        exact h_integrand t' (ht'.2.trans ht_gt_T.le)
      have hlen : |T - (-T)| = 2 * T := by rw [abs_of_nonneg (by linarith)]; ring
      rw [hlen] at hint
      exact hint.trans_eq (by ring)

/-- Rapid polynomial decay in `ξ` of every time derivative `∂_t^j uHat`, uniform on `[-T₀, T₀]`. -/
theorem uHat_poly_decay {K : Compacts (Fin 2 → ℝ)} {T : ℝ}
    (hbox : ∀ v ∈ (K : Set (Fin 2 → ℝ)), |v 0| < T ∧ |v 1| < T)
    {f : (Fin 2 → ℝ) → ℂ} (hf_cd : ContDiff ℝ ∞ f) (hsupp : EqOn f 0 (K : Set (Fin 2 → ℝ))ᶜ)
    (a b : ℝ) (p q k : ℕ) {N : ℕ → ℝ} (hNw : IsWeightSeq1D N) {c₁ C₀ : ℝ} (hc₁ : 0 < c₁)
    (hu_exp : ∀ ξ t : ℝ, ‖uHat a b p q k T f ξ t‖ ≤ C₀ * Real.exp (-assocFun1D N (c₁ * |ξ|)))
    (T₀ : ℝ) (j m : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ ξ : ℝ, ∀ t ∈ Icc (-T₀) T₀,
      (1 + |ξ|) ^ m * ‖iteratedDeriv j (uHat a b p q k T f ξ) t‖ ≤ B := by
  have hNp := isPosSeq1D_iff.mp (isWeightSeq1D_iff.mp hNw).1
  have hpow_exp (r : ℕ) (ξ : ℝ) :
      |ξ| ^ r * Real.exp (-assocFun1D N (c₁ * |ξ|)) ≤ N r / (N 0 * c₁ ^ r) := by
    by_cases hξ : ξ = 0
    · subst hξ; rcases r with _ | r
      · simp [(hNp 0).ne']
      · simp only [abs_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          not_false_eq_true, zero_pow, mul_zero, zero_mul]
        exact div_nonneg (hNp (r + 1)).le (mul_nonneg (hNp 0).le (pow_nonneg hc₁.le (r + 1)))
    · have hct : c₁ * |ξ| ≠ 0 := (mul_pos hc₁ (abs_pos.mpr hξ)).ne'
      have hlog := le_assocFun1D hNw hct r
      have hexp := Real.exp_le_exp.mpr hlog
      rw [abs_of_pos (mul_pos hc₁ (abs_pos.mpr hξ)),
        Real.exp_log (div_pos (mul_pos (hNp 0) (pow_pos (mul_pos hc₁ (abs_pos.mpr hξ)) r))
          (hNp r)), mul_pow, div_le_iff₀ (hNp r)] at hexp
      have hinv := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-assocFun1D N (c₁ * |ξ|))).le
      have hcan : Real.exp (assocFun1D N (c₁ * |ξ|)) * Real.exp (-assocFun1D N (c₁ * |ξ|)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [mul_right_comm (Real.exp (assocFun1D N (c₁ * |ξ|))) (N r), hcan, one_mul] at hinv
      have hden : 0 < N 0 * c₁ ^ r := mul_pos (hNp 0) (pow_pos hc₁ r)
      rw [le_div_iff₀ hden]
      linarith
  have h_base (n : ℕ) : ∃ B ≥ (0 : ℝ), ∀ ξ t : ℝ,
      (1 + |ξ|) ^ n * ‖uHat a b p q k T f ξ t‖ ≤ B := by
    refine ⟨max C₀ 0 * ∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) * (N r / (N 0 * c₁ ^ r)),
      mul_nonneg (le_max_right C₀ 0)
        (Finset.sum_nonneg fun r _ ↦ mul_nonneg (Nat.cast_nonneg _)
          (div_nonneg (hNp r).le (mul_nonneg (hNp 0).le (pow_nonneg hc₁.le r)))),
      fun ξ t ↦ ?_⟩
    have hu_nn : ‖uHat a b p q k T f ξ t‖ ≤ max C₀ 0 * Real.exp (-assocFun1D N (c₁ * |ξ|)) :=
      (hu_exp ξ t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    calc (1 + |ξ|) ^ n * ‖uHat a b p q k T f ξ t‖
        ≤ (1 + |ξ|) ^ n * (max C₀ 0 * Real.exp (-assocFun1D N (c₁ * |ξ|))) :=
          mul_le_mul_of_nonneg_left hu_nn (pow_nonneg (by positivity) n)
      _ = max C₀ 0 * ((|ξ| + 1) ^ n * Real.exp (-assocFun1D N (c₁ * |ξ|))) := by ring
      _ = max C₀ 0 * ∑ r ∈ Finset.range (n + 1),
            (n.choose r : ℝ) * (|ξ| ^ r * Real.exp (-assocFun1D N (c₁ * |ξ|))) := by
          rw [add_pow |ξ| 1 n, Finset.sum_mul]
          congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_; simp only [one_pow, mul_one]; ring
      _ ≤ max C₀ 0 * ∑ r ∈ Finset.range (n + 1),
            (n.choose r : ℝ) * (N r / (N 0 * c₁ ^ r)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ ?_) (le_max_right _ _)
          exact mul_le_mul_of_nonneg_left (hpow_exp r ξ) (Nat.cast_nonneg _)
  suffices h : ∀ j m : ℕ, ∃ B ≥ (0 : ℝ), ∀ i ≤ j, ∀ ξ : ℝ, ∀ t ∈ Icc (-T₀) T₀,
      (1 + |ξ|) ^ m * ‖iteratedDeriv i (uHat a b p q k T f ξ) t‖ ≤ B by
    obtain ⟨B, hB, hbd⟩ := h j m
    exact ⟨B, hB, fun ξ t ht ↦ hbd j le_rfl ξ t ht⟩
  intro j; induction j with
  | zero =>
    intro m; obtain ⟨B, hB, hbd⟩ := h_base m
    exact ⟨B, hB, fun i hi ξ t _ ↦ by obtain rfl : i = 0 := Nat.le_zero.mp hi; simpa using hbd ξ t⟩
  | succ j ih =>
    intro m
    obtain ⟨B_ih, hB_ih, hbd_ih⟩ := ih m
    obtain ⟨Bu, hBu, hbd_u⟩ := ih (m + 2 * k)
    obtain ⟨Bf, hBf, hbd_f⟩ := fHat_poly_decay hbox hf_cd hsupp j m
    have hP_bd (r : ℕ) : ∃ C ≥ (0 : ℝ), ∀ ξ : ℝ, ∀ t ∈ Icc (-T₀) T₀,
        ‖iteratedDeriv r (fun y : ℝ ↦ (phasePoly a b p q k ξ y : ℂ)) t‖ ≤
          C * (1 + |ξ|) ^ (2 * k) :=
      norm_iteratedDeriv_phasePoly_le a b p q k r T₀
    choose Cp hCp0 hCp using hP_bd
    let B_sum : ℝ := ∑ r ∈ Finset.range (j + 1), (j.choose r : ℝ) * Cp r * Bu
    refine ⟨max B_ih (B_sum + Bf), le_max_of_le_left hB_ih, fun i hi ξ t ht ↦ ?_⟩
    rcases Nat.lt_or_eq_of_le hi with hlt | rfl
    · exact (hbd_ih i (Nat.lt_succ_iff.mp hlt) ξ t ht).trans (le_max_left _ _)
    · rw [iteratedDeriv_uHat_succ hbox hf_cd hsupp]
      have hle_sum : (1 + |ξ|) ^ m *
          (∑ r ∈ Finset.range (j + 1), ‖(j.choose r : ℂ) *
            iteratedDeriv r (fun y : ℝ ↦ (phasePoly a b p q k ξ y : ℂ)) t *
            iteratedDeriv (j - r) (uHat a b p q k T f ξ) t‖) ≤ B_sum := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun r hr ↦ ?_
        have hr_le : j - r ≤ j := by omega
        rw [norm_mul, norm_mul, Complex.norm_natCast]
        have hP := hCp r ξ t ht
        have hU := hbd_u (j - r) hr_le ξ t ht
        have h1ξ : 0 ≤ 1 + |ξ| := by positivity
        calc (1 + |ξ|) ^ m * ((j.choose r : ℝ) *
              ‖iteratedDeriv r (fun y : ℝ ↦ (phasePoly a b p q k ξ y : ℂ)) t‖ *
              ‖iteratedDeriv (j - r) (uHat a b p q k T f ξ) t‖)
            ≤ (1 + |ξ|) ^ m * ((j.choose r : ℝ) * (Cp r * (1 + |ξ|) ^ (2 * k)) *
              ‖iteratedDeriv (j - r) (uHat a b p q k T f ξ) t‖) := by gcongr
          _ = (j.choose r : ℝ) * Cp r *
              ((1 + |ξ|) ^ (m + 2 * k) * ‖iteratedDeriv (j - r) (uHat a b p q k T f ξ) t‖) := by
              rw [pow_add]; ring
          _ ≤ (j.choose r : ℝ) * Cp r * Bu :=
              mul_le_mul_of_nonneg_left hU (mul_nonneg (Nat.cast_nonneg _) (hCp0 r))
      have hf_le : (1 + |ξ|) ^ m * ‖fHat (partialDerivVec ℝ (Pi.single 0 j) f) ξ t‖ ≤ Bf := by
        simpa only [(contDiff_and_iteratedDeriv_fHat hbox hf_cd hsupp ξ).2 j t] using hbd_f t ξ
      have htri : ‖-(∑ r ∈ Finset.range (j + 1), (j.choose r : ℂ) *
            iteratedDeriv r (fun y : ℝ ↦ (phasePoly a b p q k ξ y : ℂ)) t *
            iteratedDeriv (j - r) (uHat a b p q k T f ξ) t) +
            fHat (partialDerivVec ℝ (Pi.single 0 j) f) ξ t‖ ≤
          (∑ r ∈ Finset.range (j + 1), ‖(j.choose r : ℂ) *
            iteratedDeriv r (fun y : ℝ ↦ (phasePoly a b p q k ξ y : ℂ)) t *
            iteratedDeriv (j - r) (uHat a b p q k T f ξ) t‖) +
          ‖fHat (partialDerivVec ℝ (Pi.single 0 j) f) ξ t‖ :=
        (norm_add_le _ _).trans (add_le_add
          ((norm_neg _).trans_le (norm_sum_le _ _)) le_rfl)
      have hcomb := mul_le_mul_of_nonneg_left htri
        (pow_nonneg (by positivity : (0 : ℝ) ≤ 1 + |ξ|) m)
      rw [mul_add] at hcomb
      exact (hcomb.trans (add_le_add hle_sum hf_le)).trans (le_max_right _ _)

end HyperbolicODEImpl

end Papers.arxiv_2607_28112
