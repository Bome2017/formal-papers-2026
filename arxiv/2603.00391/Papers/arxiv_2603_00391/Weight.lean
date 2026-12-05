module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shulin Lyu, Yuanfei Lyu, "Hankel
   Determinant for a Perturbed Laguerre Weight with Pole Singularities and Generalized Painlevé
   III' Equation", arXiv:2603.00391 (v1), https://arxiv.org/abs/2603.00391. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.SemiClassical.ParamDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# General-`m` Perturbed Laguerre Weight, Decay, and Smoothness of Laurent Moments

This module establishes the analytic foundations for the `m`-time singularly perturbed Laguerre
weight
$$w(x; \mathbf{t}) = x^{\alpha} \exp\!\left(-x - \sum_{k=1}^{m} \frac{t_k}{x^k}\right),
\qquad x > 0,$$
on the open parameter domain `ValidParam m hm = {t : Fin m → ℝ | 0 < t ⟨m - 1, _⟩}` for any
`m ≥ 1` and `α : ℝ`.

## Main declarations

* `ValidParam`, `isOpen_validParam`: open parameter domain `t_m > 0`.
* `partialDeriv`, `partialDeriv₂`, `contDiffOn_partialDeriv`, `partialDeriv₂_comm`:
  coordinate partial derivatives on `Fin m → ℝ`, arithmetic rules, preservation of `C^∞`
  smoothness, and Schwarz symmetry on open sets.
* `perturbedWeight`, `perturbedPotential`, `perturbedPotentialDeriv`,
  `exp_neg_perturbedPotential_eq`, `weightPotential_perturbedWeight_eq`,
  `continuousOn_perturbedWeight`, `hasDerivAt_perturbedPotential`, `hasDerivAt_perturbedWeight`:
  the weight, external potential $v = -\log w$, its derivative $v'$, and $w' = -v' w$ on $(0, ∞)$.
* `exists_locally_dominated_zpow_mul_perturbedWeight`, `tendsto_zpow_mul_perturbedWeight_zero`,
  `tendsto_zpow_mul_perturbedWeight_atTop`, `integrableOn_zpow_mul_perturbedWeight`,
  `integrableOn_pow_mul_perturbedWeight`, `integral_eval_sq_mul_perturbedWeight_pos`:
  uniform local exponential bounds, super-polynomial decay at $0^+$ and $+\infty$, integrability
  of all integer Laurent moments, and strict positivity of weighted polynomial-square integrals.
* `laurentMoment`, `hasFDerivAt_laurentMoment`, `hasDerivAt_laurentMoment_update`,
  `partialDeriv_laurentMoment`, `contDiffOn_laurentMoment`, `hasWeightParamDeriv_perturbedWeight`:
  joint `C^∞` smoothness and parameter differentiation of Laurent moments and the
  `Polynomial.HasWeightParamDeriv` structure along every coordinate direction.

## Source correspondence

`pLUEdoubletime.tex` (`arXiv:2603.00391v1`):
* `\eqref{w}` and `\eqref{wm}`: `ValidParam`, `perturbedWeight`, `perturbedPotential`,
  `perturbedPotentialDeriv`.
* Section 6 decay and moment differentiation setup: `tendsto_zpow_mul_perturbedWeight_zero`,
  `tendsto_zpow_mul_perturbedWeight_atTop`, `integrableOn_zpow_mul_perturbedWeight`,
  `hasFDerivAt_laurentMoment`, `contDiffOn_laurentMoment`, `hasWeightParamDeriv_perturbedWeight`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_00391

open Filter Finset MeasureTheory Set
open scoped ContDiff Polynomial Topology

/-! ### Parameter domain and coordinate partial derivatives -/

/-- The open parameter domain for the `m`-time perturbed Laguerre weight (`1 ≤ m`), consisting of
parameter vectors `t : Fin m → ℝ` whose highest-order pole coefficient `t ⟨m - 1, _⟩` is strictly
positive. -/
def ValidParam (m : ℕ) (hm : 1 ≤ m) : Set (Fin m → ℝ) :=
  {t | 0 < t ⟨m - 1, Nat.sub_lt hm one_pos⟩}

theorem validParam_def (m : ℕ) (hm : 1 ≤ m) :
    ValidParam m hm = {t | 0 < t ⟨m - 1, Nat.sub_lt hm one_pos⟩} :=
  rfl

@[simp, grind =]
theorem mem_validParam {m : ℕ} {hm : 1 ≤ m} {t : Fin m → ℝ} :
    t ∈ ValidParam m hm ↔ 0 < t ⟨m - 1, Nat.sub_lt hm one_pos⟩ :=
  Iff.rfl

/-- The parameter domain `ValidParam m hm` is open in `Fin m → ℝ`. -/
theorem isOpen_validParam (m : ℕ) (hm : 1 ≤ m) : IsOpen (ValidParam m hm) :=
  isOpen_lt continuous_const (continuous_apply (⟨m - 1, Nat.sub_lt hm one_pos⟩ : Fin m))

/-- First-order coordinate partial derivative `∂_{t_i} f(t)` of a function `f : (Fin m → ℝ) → ℝ`
along the `i`-th coordinate axis. -/
noncomputable def partialDeriv {m : ℕ} (i : Fin m) (f : (Fin m → ℝ) → ℝ) (t : Fin m → ℝ) : ℝ :=
  deriv (fun u ↦ f (Function.update t i u)) (t i)

theorem partialDeriv_def {m : ℕ} (i : Fin m) (f : (Fin m → ℝ) → ℝ) (t : Fin m → ℝ) :
    partialDeriv i f t = deriv (fun u ↦ f (Function.update t i u)) (t i) :=
  rfl

/-- Second-order coordinate partial derivative `∂_{t_i} ∂_{t_j} f(t)`. -/
noncomputable def partialDeriv₂ {m : ℕ} (i j : Fin m) (f : (Fin m → ℝ) → ℝ)
    (t : Fin m → ℝ) : ℝ :=
  partialDeriv i (partialDeriv j f) t

theorem partialDeriv₂_def {m : ℕ} (i j : Fin m) (f : (Fin m → ℝ) → ℝ) (t : Fin m → ℝ) :
    partialDeriv₂ i j f t = partialDeriv i (partialDeriv j f) t :=
  rfl

private lemma update_eq_add_smul_single {m : ℕ} (t : Fin m → ℝ) (i : Fin m) (u : ℝ) :
    Function.update t i u = t + (u - t i) • Pi.single i (1 : ℝ) := by
  classical
  ext k
  by_cases hki : k = i
  · subst hki; simp
  · simp [Function.update_of_ne hki, Pi.single_eq_of_ne hki]

private lemma hasDerivAt_update {m : ℕ} (t : Fin m → ℝ) (i : Fin m) (u : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Function.update t i s) (Pi.single i (1 : ℝ)) u := by
  have hfun : (fun s : ℝ ↦ Function.update t i s) =
      fun s : ℝ ↦ t + (s - t i) • Pi.single i (1 : ℝ) := by
    ext s k; exact congrFun (update_eq_add_smul_single t i s) k
  rw [hfun]
  have h1 : HasDerivAt (fun s : ℝ ↦ (s - t i) • (Pi.single i (1 : ℝ) : Fin m → ℝ))
      ((1 : ℝ) • (Pi.single i (1 : ℝ) : Fin m → ℝ)) u :=
    ((hasDerivAt_id' u).sub_const (t i)).smul_const (Pi.single i (1 : ℝ) : Fin m → ℝ)
  simpa using h1.const_add t

private lemma continuous_update_coord {m : ℕ} (t : Fin m → ℝ) (i : Fin m) :
    Continuous (fun u : ℝ ↦ Function.update t i u) :=
  continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_update t i u).continuousAt

/-- If `f` has Fréchet derivative `L` at `t`, then its `i`-th coordinate slice has derivative
`L (Pi.single i 1)` at `t i`. -/
theorem hasDerivAt_update_of_hasFDerivAt {m : ℕ} {f : (Fin m → ℝ) → ℝ}
    {L : (Fin m → ℝ) →L[ℝ] ℝ} {t : Fin m → ℝ} (hf : HasFDerivAt f L t) (i : Fin m) :
    HasDerivAt (fun u ↦ f (Function.update t i u)) (L (Pi.single i (1 : ℝ))) (t i) := by
  have h0 : Function.update t i (t i) = t := Function.update_eq_self i t
  exact (h0.symm ▸ hf).comp_hasDerivAt (t i) (hasDerivAt_update t i (t i))

/-- If `f` has Fréchet derivative `L` at `t`, then `partialDeriv i f t = L (Pi.single i 1)`. -/
theorem partialDeriv_eq_of_hasFDerivAt {m : ℕ} {f : (Fin m → ℝ) → ℝ}
    {L : (Fin m → ℝ) →L[ℝ] ℝ} {t : Fin m → ℝ} (hf : HasFDerivAt f L t) (i : Fin m) :
    partialDeriv i f t = L (Pi.single i (1 : ℝ)) :=
  (hasDerivAt_update_of_hasFDerivAt hf i).deriv

/-- For a Fréchet-differentiable function `f` at `t`, the `i`-th coordinate partial agrees with
evaluating `fderiv ℝ f t` at the `i`-th standard basis vector. -/
theorem partialDeriv_eq_fderiv {m : ℕ} {f : (Fin m → ℝ) → ℝ} {t : Fin m → ℝ}
    (hf : DifferentiableAt ℝ f t) (i : Fin m) :
    partialDeriv i f t = fderiv ℝ f t (Pi.single i (1 : ℝ)) :=
  partialDeriv_eq_of_hasFDerivAt hf.hasFDerivAt i

/-- If `f` is Fréchet-differentiable at `t`, then its `i`-th coordinate slice has derivative
`partialDeriv i f t` at `t i`. -/
theorem hasDerivAt_update_of_differentiableAt {m : ℕ} {f : (Fin m → ℝ) → ℝ} {t : Fin m → ℝ}
    (hf : DifferentiableAt ℝ f t) (i : Fin m) :
    HasDerivAt (fun u ↦ f (Function.update t i u)) (partialDeriv i f t) (t i) := by
  rw [partialDeriv_eq_fderiv hf i]
  exact hasDerivAt_update_of_hasFDerivAt hf.hasFDerivAt i

/-- If `f` is Fréchet-differentiable at `t`, then its `i`-th coordinate slice is differentiable
at `t i`. -/
theorem differentiableAt_update_of_differentiableAt {m : ℕ} {f : (Fin m → ℝ) → ℝ} {t : Fin m → ℝ}
    (hf : DifferentiableAt ℝ f t) (i : Fin m) :
    DifferentiableAt ℝ (fun u ↦ f (Function.update t i u)) (t i) :=
  (hasDerivAt_update_of_differentiableAt hf i).differentiableAt

/-- If `f` is `C^n` at `t` with `1 ≤ n`, then its `i`-th coordinate slice has derivative
`partialDeriv i f t` at `t i`. -/
theorem hasDerivAt_update_of_contDiffAt {m : ℕ} {n : WithTop ℕ∞} {f : (Fin m → ℝ) → ℝ}
    {t : Fin m → ℝ} (hf : ContDiffAt ℝ n f t) (hn : 1 ≤ n) (i : Fin m) :
    HasDerivAt (fun u ↦ f (Function.update t i u)) (partialDeriv i f t) (t i) :=
  hasDerivAt_update_of_differentiableAt (hf.differentiableAt fun h ↦ by simp [h] at hn) i

/-- If `f` is `C^∞` on an open set `U` and `t ∈ U`, then its `i`-th coordinate slice has
derivative `partialDeriv i f t` at `t i`. -/
theorem hasDerivAt_update_of_contDiffOn {m : ℕ} {f : (Fin m → ℝ) → ℝ} {U : Set (Fin m → ℝ)}
    {t : Fin m → ℝ} (hf : ContDiffOn ℝ ∞ f U) (hU : IsOpen U) (ht : t ∈ U) (i : Fin m) :
    HasDerivAt (fun u ↦ f (Function.update t i u)) (partialDeriv i f t) (t i) :=
  hasDerivAt_update_of_contDiffAt (hf.contDiffAt (hU.mem_nhds ht)) (by simp) i

/-- If `f` is `C^n` on an open set `U` and `k + 1 ≤ n`, then `partialDeriv i f` is `C^k` on
`U`. -/
theorem contDiffOn_partialDeriv_of_le {m : ℕ} {n k : WithTop ℕ∞} {f : (Fin m → ℝ) → ℝ}
    {U : Set (Fin m → ℝ)} (hf : ContDiffOn ℝ n f U) (hU : IsOpen U) (hkn : k + 1 ≤ n)
    (i : Fin m) :
    ContDiffOn ℝ k (partialDeriv i f) U := by
  have hfd : ContDiffOn ℝ k (fderiv ℝ f) U := hf.fderiv_of_isOpen hU hkn
  let ev : ((Fin m → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))
  have hcomp : ContDiffOn ℝ k (fun t ↦ ev (fderiv ℝ f t)) U := ev.contDiff.comp_contDiffOn hfd
  have hn0 : n ≠ 0 := by
    intro h0
    rw [h0] at hkn
    exact absurd (le_trans le_add_self hkn) (by simp)
  refine hcomp.congr fun t ht ↦ ?_
  exact partialDeriv_eq_fderiv ((hf.contDiffAt (hU.mem_nhds ht)).differentiableAt hn0) i

/-- If `f` is `C^∞` on an open set `U`, then `partialDeriv i f` is `C^∞` on `U`. -/
theorem contDiffOn_partialDeriv {m : ℕ} {f : (Fin m → ℝ) → ℝ} {U : Set (Fin m → ℝ)}
    (hf : ContDiffOn ℝ ∞ f U) (hU : IsOpen U) (i : Fin m) :
    ContDiffOn ℝ ∞ (partialDeriv i f) U :=
  contDiffOn_partialDeriv_of_le hf hU (by simp) i

/-- Two functions agreeing on an open set `U` have the same `i`-th partial derivative at every
point `t ∈ U`. -/
theorem partialDeriv_congr_of_isOpen {m : ℕ} {f g : (Fin m → ℝ) → ℝ} {U : Set (Fin m → ℝ)}
    {t : Fin m → ℝ} (hU : IsOpen U) (ht : t ∈ U) (hfg : ∀ s ∈ U, f s = g s) (i : Fin m) :
    partialDeriv i f t = partialDeriv i g t := by
  apply Filter.EventuallyEq.deriv_eq
  have hmem : (fun u : ℝ ↦ Function.update t i u) ⁻¹' U ∈ 𝓝 (t i) := by
    have ht' : Function.update t i (t i) ∈ U := by simpa using ht
    exact (continuous_update_coord t i).continuousAt.preimage_mem_nhds (hU.mem_nhds ht')
  filter_upwards [hmem] with u hu
  exact hfg _ hu

@[simp]
theorem partialDeriv_const {m : ℕ} (i : Fin m) (c : ℝ) (t : Fin m → ℝ) :
    partialDeriv i (fun _ ↦ c) t = 0 :=
  deriv_const (t i) c

@[simp]
theorem partialDeriv_apply_self {m : ℕ} (i : Fin m) (t : Fin m → ℝ) :
    partialDeriv i (fun s ↦ s i) t = 1 := by
  have hfun : (fun u : ℝ ↦ Function.update t i u i) = fun u ↦ u := by
    ext u; simp
  rw [partialDeriv_def, hfun]
  exact (hasDerivAt_id' (t i)).deriv

/-- Partial derivative of coordinate `j` along a distinct coordinate `i ≠ j` is zero. -/
theorem partialDeriv_apply_of_ne {m : ℕ} {i j : Fin m} (hji : j ≠ i) (t : Fin m → ℝ) :
    partialDeriv i (fun s ↦ s j) t = 0 := by
  have hfun : (fun u : ℝ ↦ Function.update t i u j) = fun _ ↦ t j := by
    ext u; exact Function.update_of_ne hji u t
  rw [partialDeriv_def, hfun]
  exact deriv_const (t i) (t j)

/-- Negation rule for `partialDeriv`. -/
theorem partialDeriv_neg {m : ℕ} (i : Fin m) (f : (Fin m → ℝ) → ℝ) (t : Fin m → ℝ) :
    partialDeriv i (fun s ↦ -f s) t = -partialDeriv i f t :=
  deriv.fun_neg

/-- Constant-multiple rule for `partialDeriv`. -/
theorem partialDeriv_const_mul {m : ℕ} (i : Fin m) (c : ℝ) (f : (Fin m → ℝ) → ℝ)
    (t : Fin m → ℝ) :
    partialDeriv i (fun s ↦ c * f s) t = c * partialDeriv i f t :=
  deriv_const_mul_field c

/-- Sum rule for `partialDeriv`. -/
theorem partialDeriv_add {m : ℕ} (i : Fin m) {f g : (Fin m → ℝ) → ℝ} {t : Fin m → ℝ}
    (hf : DifferentiableAt ℝ (fun u ↦ f (Function.update t i u)) (t i))
    (hg : DifferentiableAt ℝ (fun u ↦ g (Function.update t i u)) (t i)) :
    partialDeriv i (fun s ↦ f s + g s) t = partialDeriv i f t + partialDeriv i g t :=
  deriv_fun_add hf hg

/-- Difference rule for `partialDeriv`. -/
theorem partialDeriv_sub {m : ℕ} (i : Fin m) {f g : (Fin m → ℝ) → ℝ} {t : Fin m → ℝ}
    (hf : DifferentiableAt ℝ (fun u ↦ f (Function.update t i u)) (t i))
    (hg : DifferentiableAt ℝ (fun u ↦ g (Function.update t i u)) (t i)) :
    partialDeriv i (fun s ↦ f s - g s) t = partialDeriv i f t - partialDeriv i g t :=
  deriv_fun_sub hf hg

/-- Product rule for `partialDeriv`. -/
theorem partialDeriv_mul {m : ℕ} (i : Fin m) {f g : (Fin m → ℝ) → ℝ} {t : Fin m → ℝ}
    (hf : DifferentiableAt ℝ (fun u ↦ f (Function.update t i u)) (t i))
    (hg : DifferentiableAt ℝ (fun u ↦ g (Function.update t i u)) (t i)) :
    partialDeriv i (fun s ↦ f s * g s) t =
      partialDeriv i f t * g t + f t * partialDeriv i g t := by
  simpa [partialDeriv_def] using deriv_fun_mul hf hg

/-- Quotient rule for `partialDeriv`. -/
theorem partialDeriv_div {m : ℕ} (i : Fin m) {f g : (Fin m → ℝ) → ℝ} {t : Fin m → ℝ}
    (hf : DifferentiableAt ℝ (fun u ↦ f (Function.update t i u)) (t i))
    (hg : DifferentiableAt ℝ (fun u ↦ g (Function.update t i u)) (t i))
    (hg0 : g t ≠ 0) :
    partialDeriv i (fun s ↦ f s / g s) t =
      (partialDeriv i f t * g t - f t * partialDeriv i g t) / (g t) ^ 2 := by
  have hg0' : g (Function.update t i (t i)) ≠ 0 := by simpa using hg0
  simpa [partialDeriv_def] using deriv_fun_div hf hg hg0'

/-- Finite-sum rule for `partialDeriv`. -/
theorem partialDeriv_finsetSum {m : ℕ} {ι : Type*} (s : Finset ι) (i : Fin m)
    {f : ι → (Fin m → ℝ) → ℝ} {t : Fin m → ℝ}
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (fun u ↦ f a (Function.update t i u)) (t i)) :
    partialDeriv i (fun x ↦ ∑ a ∈ s, f a x) t = ∑ a ∈ s, partialDeriv i (f a) t :=
  deriv_fun_sum hf

/-- Logarithmic-derivative rule for `partialDeriv`. -/
theorem partialDeriv_log {m : ℕ} (i : Fin m) {f : (Fin m → ℝ) → ℝ} {t : Fin m → ℝ}
    (hf : DifferentiableAt ℝ (fun u ↦ f (Function.update t i u)) (t i)) (hf0 : f t ≠ 0) :
    partialDeriv i (fun s ↦ Real.log (f s)) t = partialDeriv i f t / f t := by
  have hf0' : f (Function.update t i (t i)) ≠ 0 := by simpa using hf0
  simpa [partialDeriv_def] using (hf.hasDerivAt.log hf0').deriv

/-- Exponential-chain rule for `partialDeriv`. -/
theorem partialDeriv_exp {m : ℕ} (i : Fin m) {f : (Fin m → ℝ) → ℝ} {t : Fin m → ℝ}
    (hf : DifferentiableAt ℝ (fun u ↦ f (Function.update t i u)) (t i)) :
    partialDeriv i (fun s ↦ Real.exp (f s)) t = Real.exp (f t) * partialDeriv i f t := by
  simpa [partialDeriv_def] using hf.hasDerivAt.exp.deriv

/-- Schwarz symmetry of mixed second-order coordinate partial derivatives for `C^n` functions
(`2 ≤ n`) on an open set `U`. -/
theorem partialDeriv₂_comm {m : ℕ} {n : WithTop ℕ∞} {f : (Fin m → ℝ) → ℝ}
    {U : Set (Fin m → ℝ)} {t : Fin m → ℝ} (hf : ContDiffOn ℝ n f U) (hn : 2 ≤ n)
    (hU : IsOpen U) (ht : t ∈ U) (i j : Fin m) :
    partialDeriv₂ i j f t = partialDeriv₂ j i f t := by
  have hn0 : n ≠ 0 := fun h0 ↦ by simp [h0] at hn
  have h11 : (1 : WithTop ℕ∞) + 1 ≤ n := by simpa only [one_add_one_eq_two] using hn
  have hfd_on : ContDiffOn ℝ 1 (fderiv ℝ f) U := hf.fderiv_of_isOpen hU h11
  have hfd_diff : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) t) t :=
    ((hfd_on.contDiffAt (hU.mem_nhds ht)).differentiableAt one_ne_zero).hasFDerivAt
  have hf_ev : ∀ᶠ s in 𝓝 t, HasFDerivAt f (fderiv ℝ f s) s := by
    filter_upwards [hU.mem_nhds ht] with s hs
    exact ((hf.contDiffAt (hU.mem_nhds hs)).differentiableAt hn0).hasFDerivAt
  have hsymm : fderiv ℝ (fderiv ℝ f) t (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ)) =
      fderiv ℝ (fderiv ℝ f) t (Pi.single j (1 : ℝ)) (Pi.single i (1 : ℝ)) :=
    second_derivative_symmetric_of_eventually_of_real hf_ev hfd_diff
      (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))
  have hstep : ∀ a b : Fin m,
      partialDeriv₂ a b f t =
        fderiv ℝ (fderiv ℝ f) t (Pi.single a (1 : ℝ)) (Pi.single b (1 : ℝ)) := by
    intro a b
    let ev : ((Fin m → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (Pi.single b (1 : ℝ))
    have heq : partialDeriv b f =ᶠ[𝓝 t] fun s ↦ ev (fderiv ℝ f s) := by
      filter_upwards [hU.mem_nhds ht] with s hs
      exact partialDeriv_eq_fderiv ((hf.contDiffAt (hU.mem_nhds hs)).differentiableAt hn0) b
    have hL : HasFDerivAt (fun s ↦ ev (fderiv ℝ f s)) (ev.comp (fderiv ℝ (fderiv ℝ f) t)) t :=
      ev.hasFDerivAt.comp t hfd_diff
    simpa [partialDeriv₂_def, ev] using
      partialDeriv_eq_of_hasFDerivAt (hL.congr_of_eventuallyEq heq) a
  rw [hstep i j, hstep j i, hsymm]

/-! ### Perturbed Laguerre weight, potential, and potential derivative -/

/-- The `m`-time singularly perturbed Laguerre weight
`w(x; t) = x ^ α * exp (-x - ∑_{k=1}^m t_k / x^k)` for `x > 0`, extended by `0` on `x ≤ 0`. -/
noncomputable def perturbedWeight (m : ℕ) (α : ℝ) (t : Fin m → ℝ) (x : ℝ) : ℝ :=
  if 0 < x then x ^ α * Real.exp (-x - ∑ k : Fin m, t k / x ^ ((k : ℕ) + 1)) else 0

theorem perturbedWeight_def (m : ℕ) (α : ℝ) (t : Fin m → ℝ) (x : ℝ) :
    perturbedWeight m α t x =
      if 0 < x then x ^ α * Real.exp (-x - ∑ k : Fin m, t k / x ^ ((k : ℕ) + 1)) else 0 :=
  rfl

/-- Evaluation of `perturbedWeight` on the positive half-line `0 < x`. -/
@[simp]
theorem perturbedWeight_of_pos (m : ℕ) (α : ℝ) (t : Fin m → ℝ) {x : ℝ} (hx : 0 < x) :
    perturbedWeight m α t x =
      x ^ α * Real.exp (-x - ∑ k : Fin m, t k / x ^ ((k : ℕ) + 1)) := by
  simp [perturbedWeight_def, hx]

/-- `perturbedWeight` vanishes for `x ≤ 0`. -/
@[simp]
theorem perturbedWeight_of_nonpos (m : ℕ) (α : ℝ) (t : Fin m → ℝ) {x : ℝ} (hx : x ≤ 0) :
    perturbedWeight m α t x = 0 := by
  simp [perturbedWeight_def, not_lt.mpr hx]

/-- Strict positivity of `perturbedWeight` on `0 < x`. -/
theorem perturbedWeight_pos (m : ℕ) (α : ℝ) (t : Fin m → ℝ) {x : ℝ} (hx : 0 < x) :
    0 < perturbedWeight m α t x := by
  rw [perturbedWeight_of_pos m α t hx]
  exact mul_pos (Real.rpow_pos_of_pos hx α) (Real.exp_pos _)

/-- Nonnegativity of `perturbedWeight` on all of `ℝ`. -/
theorem perturbedWeight_nonneg (m : ℕ) (α : ℝ) (t : Fin m → ℝ) (x : ℝ) :
    0 ≤ perturbedWeight m α t x := by
  by_cases hx : 0 < x
  · exact (perturbedWeight_pos m α t hx).le
  · rw [perturbedWeight_of_nonpos m α t (not_lt.mp hx)]

/-- The external potential `v(x) = -α * log x + x + ∑_{k=1}^m t_k / x^k` associated with
`perturbedWeight`. -/
noncomputable def perturbedPotential (m : ℕ) (α : ℝ) (t : Fin m → ℝ) (x : ℝ) : ℝ :=
  -α * Real.log x + x + ∑ k : Fin m, t k / x ^ ((k : ℕ) + 1)

theorem perturbedPotential_def (m : ℕ) (α : ℝ) (t : Fin m → ℝ) (x : ℝ) :
    perturbedPotential m α t x =
      -α * Real.log x + x + ∑ k : Fin m, t k / x ^ ((k : ℕ) + 1) :=
  rfl

/-- The explicit derivative `v'(x) = -α / x + 1 - ∑_{k=1}^m k * t_k / x^{k+1}` of
`perturbedPotential` on `x > 0`. -/
noncomputable def perturbedPotentialDeriv (m : ℕ) (α : ℝ) (t : Fin m → ℝ) (x : ℝ) : ℝ :=
  -α / x + 1 - ∑ k : Fin m, ((k : ℕ) + 1 : ℝ) * t k / x ^ ((k : ℕ) + 2)

theorem perturbedPotentialDeriv_def (m : ℕ) (α : ℝ) (t : Fin m → ℝ) (x : ℝ) :
    perturbedPotentialDeriv m α t x =
      -α / x + 1 - ∑ k : Fin m, ((k : ℕ) + 1 : ℝ) * t k / x ^ ((k : ℕ) + 2) :=
  rfl

/-- On `0 < x`, `exp (-perturbedPotential m α t x) = perturbedWeight m α t x`. -/
theorem exp_neg_perturbedPotential_eq (m : ℕ) (α : ℝ) (t : Fin m → ℝ) {x : ℝ} (hx : 0 < x) :
    Real.exp (-perturbedPotential m α t x) = perturbedWeight m α t x := by
  rw [perturbedPotential_def, perturbedWeight_of_pos m α t hx]
  have harg : -(-α * Real.log x + x + ∑ k : Fin m, t k / x ^ ((k : ℕ) + 1)) =
      Real.log x * α + (-x - ∑ k : Fin m, t k / x ^ ((k : ℕ) + 1)) := by ring
  rw [harg, Real.exp_add, ← Real.rpow_def_of_pos hx α]

/-- On `0 < x`, the canonical `Polynomial.weightPotential` of `perturbedWeight` equals
`perturbedPotential`. -/
theorem weightPotential_perturbedWeight_eq (m : ℕ) (α : ℝ) (t : Fin m → ℝ) {x : ℝ}
    (hx : 0 < x) :
    Polynomial.weightPotential (perturbedWeight m α t) x = perturbedPotential m α t x := by
  rw [Polynomial.weightPotential_apply, ← exp_neg_perturbedPotential_eq m α t hx,
    Real.log_exp, neg_neg]

/-- `perturbedWeight m α t` is continuous on `(0, +∞)`. -/
theorem continuousOn_perturbedWeight (m : ℕ) (α : ℝ) (t : Fin m → ℝ) :
    ContinuousOn (perturbedWeight m α t) (Set.Ioi 0) := by
  have hsum : ContinuousOn (fun x : ℝ ↦ ∑ k : Fin m, t k / x ^ ((k : ℕ) + 1)) (Set.Ioi 0) :=
    continuousOn_finsetSum Finset.univ fun k _ ↦
      continuousOn_const.div (continuousOn_pow ((k : ℕ) + 1))
        fun x hx ↦ pow_ne_zero _ (ne_of_gt hx)
  have hrpow : ContinuousOn (fun x : ℝ ↦ x ^ α) (Set.Ioi 0) :=
    continuousOn_id.rpow_const fun x hx ↦ Or.inl (ne_of_gt hx)
  have hexp : ContinuousOn
      (fun x : ℝ ↦ Real.exp (-x - ∑ k : Fin m, t k / x ^ ((k : ℕ) + 1))) (Set.Ioi 0) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_id.neg.sub hsum)
  exact (hrpow.mul hexp).congr fun x hx ↦ perturbedWeight_of_pos m α t hx

/-- Derivative of `perturbedPotential m α t` at any `x > 0`. -/
theorem hasDerivAt_perturbedPotential (m : ℕ) (α : ℝ) (t : Fin m → ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (perturbedPotential m α t) (perturbedPotentialDeriv m α t x) x := by
  have hlog : HasDerivAt (fun y : ℝ ↦ -α * Real.log y) (-α / x) x := by
    simpa [div_eq_mul_inv] using (Real.hasDerivAt_log hx.ne').const_mul (-α)
  have hsum : HasDerivAt (fun y : ℝ ↦ ∑ k : Fin m, t k / y ^ ((k : ℕ) + 1))
      (∑ k : Fin m, -(((k : ℕ) + 1 : ℝ) * t k / x ^ ((k : ℕ) + 2))) x := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have hpow : HasDerivAt (fun y : ℝ ↦ y ^ ((k : ℕ) + 1))
        ((((k : ℕ) + 1 : ℕ) : ℝ) * x ^ (k : ℕ)) x := by
      simpa using hasDerivAt_pow ((k : ℕ) + 1) x
    have hdiv := (hasDerivAt_const x (t k)).div hpow (pow_ne_zero _ hx.ne')
    have hsimp : (0 * x ^ ((k : ℕ) + 1) - t k * ((((k : ℕ) + 1 : ℕ) : ℝ) * x ^ (k : ℕ))) /
        (x ^ ((k : ℕ) + 1)) ^ 2 = -(((k : ℕ) + 1 : ℝ) * t k / x ^ ((k : ℕ) + 2)) := by
      have hx0 : x ≠ 0 := hx.ne'
      push_cast
      field_simp [hx0]
      ring
    rwa [hsimp] at hdiv
  have htot := (hlog.add (hasDerivAt_id x)).add hsum
  have hval : -α / x + 1 + ∑ k : Fin m, -(((k : ℕ) + 1 : ℝ) * t k / x ^ ((k : ℕ) + 2)) =
      perturbedPotentialDeriv m α t x := by
    rw [Finset.sum_neg_distrib, ← sub_eq_add_neg, perturbedPotentialDeriv_def]
  rwa [hval] at htot

/-- Derivative of `perturbedWeight m α t` at any `x > 0`: `w'(x) = -v'(x) * w(x)`. -/
theorem hasDerivAt_perturbedWeight (m : ℕ) (α : ℝ) (t : Fin m → ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (perturbedWeight m α t)
      (-perturbedPotentialDeriv m α t x * perturbedWeight m α t x) x := by
  have hexp : HasDerivAt (fun y ↦ Real.exp (-perturbedPotential m α t y))
      (Real.exp (-perturbedPotential m α t x) * -perturbedPotentialDeriv m α t x) x :=
    (hasDerivAt_perturbedPotential m α t hx).neg.exp
  have heq : perturbedWeight m α t =ᶠ[𝓝 x] fun y ↦ Real.exp (-perturbedPotential m α t y) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact (exp_neg_perturbedPotential_eq m α t hy).symm
  rw [exp_neg_perturbedPotential_eq m α t hx, mul_comm] at hexp
  exact hexp.congr_of_eventuallyEq heq

/-! ### Uniform local exponential bounds, endpoint decay, and integrability -/

private lemma pow_mul_exp_neg_mul_le {a u : ℝ} (ha : 0 < a) (hu : 0 ≤ u) (N : ℕ) :
    u ^ N * Real.exp (-(a * u)) ≤ (N.factorial : ℝ) / a ^ N := by
  have hfac : (a * u) ^ N / (N.factorial : ℝ) ≤ Real.exp (a * u) :=
    Real.pow_div_factorial_le_exp (a * u) (mul_nonneg ha.le hu) N
  have hNpos : (0 : ℝ) < (N.factorial : ℝ) := by positivity
  have h1 : a ^ N * u ^ N ≤ Real.exp (a * u) * (N.factorial : ℝ) := by
    rw [← mul_pow]; exact (div_le_iff₀ hNpos).mp hfac
  have h2 : a ^ N * (u ^ N * Real.exp (-(a * u))) ≤ (N.factorial : ℝ) := by
    calc
      a ^ N * (u ^ N * Real.exp (-(a * u))) = (a ^ N * u ^ N) * Real.exp (-(a * u)) := by ring
      _ ≤ (Real.exp (a * u) * (N.factorial : ℝ)) * Real.exp (-(a * u)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = (N.factorial : ℝ) * (Real.exp (a * u) * Real.exp (-(a * u))) := by ring
      _ = (N.factorial : ℝ) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  exact (le_div_iff₀' (pow_pos ha N)).mpr h2

private lemma poleSum_lower_small {m : ℕ} (hm : 1 ≤ m) {t : Fin m → ℝ} {c M x : ℝ}
    (hc : 0 < c) (hM : 0 ≤ M)
    (ht_last : c ≤ t ⟨m - 1, Nat.sub_lt hm one_pos⟩)
    (ht_sum : ∑ j : Fin m, |t j| ≤ M)
    (hx0 : 0 < x) (hx1 : x ≤ 1) (hxδ : x ≤ c / (2 * (M + 1))) :
    c / (2 * x ^ m) ≤ ∑ j : Fin m, t j / x ^ ((j : ℕ) + 1) := by
  classical
  let last : Fin m := ⟨m - 1, Nat.sub_lt hm one_pos⟩
  have hxm_pos : 0 < x ^ m := pow_pos hx0 m
  have hsplit : ∑ j : Fin m, t j / x ^ ((j : ℕ) + 1) =
      t last / x ^ m + ∑ j ∈ Finset.univ.erase last, t j / x ^ ((j : ℕ) + 1) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last), Nat.sub_add_cancel hm]
  have hterm_last : c / x ^ m ≤ t last / x ^ m :=
    div_le_div_of_nonneg_right ht_last hxm_pos.le
  have hbound : ∑ j ∈ Finset.univ.erase last, -(t j / x ^ ((j : ℕ) + 1)) ≤ c / (2 * x ^ m) := by
    have h1 : ∀ j ∈ Finset.univ.erase last,
        -(t j / x ^ ((j : ℕ) + 1)) ≤ |t j| * x / x ^ m := by
      intro j hj
      have hj_ne : j ≠ last := (Finset.mem_erase.mp hj).1
      have hj_lt : (j : ℕ) < m - 1 := by
        have h1' : (j : ℕ) < m := j.isLt
        have h2' : (j : ℕ) ≠ m - 1 := fun h ↦ hj_ne (Fin.ext h)
        omega
      have hdiff : 1 ≤ m - ((j : ℕ) + 1) := by omega
      have hadd : (j : ℕ) + 1 + (m - ((j : ℕ) + 1)) = m := by omega
      have hpow_le : x ^ (m - ((j : ℕ) + 1)) ≤ x :=
        (pow_le_pow_of_le_one hx0.le hx1 hdiff).trans_eq (pow_one x)
      have hpow_m : x ^ m = x ^ ((j : ℕ) + 1) * x ^ (m - ((j : ℕ) + 1)) := by
        rw [← pow_add, hadd]
      have hdiv_eq : |t j| / x ^ ((j : ℕ) + 1) = |t j| * x ^ (m - ((j : ℕ) + 1)) / x ^ m := by
        rw [hpow_m]; field_simp [hx0.ne']
      calc
        -(t j / x ^ ((j : ℕ) + 1)) = (-t j) / x ^ ((j : ℕ) + 1) := by ring
        _ ≤ |t j| / x ^ ((j : ℕ) + 1) :=
            div_le_div_of_nonneg_right (neg_le_abs (t j)) (pow_pos hx0 _).le
        _ = |t j| * x ^ (m - ((j : ℕ) + 1)) / x ^ m := hdiv_eq
        _ ≤ |t j| * x / x ^ m :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _)) hxm_pos.le
    have hM1 : M + 1 ≠ 0 := by linarith
    calc
      ∑ j ∈ Finset.univ.erase last, -(t j / x ^ ((j : ℕ) + 1))
          ≤ ∑ j ∈ Finset.univ.erase last, |t j| * x / x ^ m := Finset.sum_le_sum h1
      _ = (∑ j ∈ Finset.univ.erase last, |t j|) * (x / x ^ m) := by
          simp_rw [mul_div_assoc, ← Finset.sum_mul]
      _ ≤ (∑ j : Fin m, |t j|) * (x / x ^ m) :=
          mul_le_mul_of_nonneg_right
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              fun _ _ _ ↦ abs_nonneg _) (div_nonneg hx0.le hxm_pos.le)
      _ ≤ M * (x / x ^ m) := mul_le_mul_of_nonneg_right ht_sum (div_nonneg hx0.le hxm_pos.le)
      _ ≤ M * (c / (2 * (M + 1)) / x ^ m) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hxδ hxm_pos.le) hM
      _ = (M / (M + 1)) * (c / (2 * x ^ m)) := by field_simp [hxm_pos.ne', hM1]
      _ ≤ 1 * (c / (2 * x ^ m)) :=
          mul_le_mul_of_nonneg_right ((div_le_one (by linarith)).mpr (by linarith)) (by positivity)
      _ = c / (2 * x ^ m) := one_mul _
  rw [Finset.sum_neg_distrib] at hbound
  rw [hsplit]
  have hsub : c / x ^ m - c / (2 * x ^ m) = c / (2 * x ^ m) := by ring
  linarith

private lemma zpow_mul_perturbedWeight_le_small {m : ℕ} (hm : 1 ≤ m) (α : ℝ) {t : Fin m → ℝ}
    {c M x : ℝ} (hc : 0 < c) (hM : 0 ≤ M)
    (ht_last : c ≤ t ⟨m - 1, Nat.sub_lt hm one_pos⟩)
    (ht_sum : ∑ j : Fin m, |t j| ≤ M)
    (k : ℤ) (hx0 : 0 < x) (hx1 : x ≤ 1) (hxδ : x ≤ c / (2 * (M + 1))) (N : ℕ)
    (hN : -((k : ℝ) + α) ≤ (N : ℝ)) :
    x ^ k * perturbedWeight m α t x ≤ (N.factorial : ℝ) / (c / 2) ^ N := by
  have hpole := poleSum_lower_small hm hc hM ht_last ht_sum hx0 hx1 hxδ
  have hinv_ge : (1 : ℝ) ≤ x⁻¹ := (one_le_inv₀ hx0).mpr hx1
  have hpow_ge : x⁻¹ ≤ (x⁻¹) ^ m := (pow_one _).symm.trans_le (pow_le_pow_right₀ hinv_ge hm)
  have hc2 : c / 2 * x⁻¹ ≤ c / (2 * x ^ m) := by
    calc
      c / 2 * x⁻¹ ≤ c / 2 * (x⁻¹) ^ m := mul_le_mul_of_nonneg_left hpow_ge (by positivity)
      _ = c / (2 * x ^ m) := by rw [inv_pow]; ring
  have hrpow_le : x ^ k * x ^ α ≤ (x⁻¹) ^ N := by
    have hcomb : x ^ k * x ^ α = (x⁻¹) ^ (-((k : ℝ) + α)) := by
      rw [← Real.rpow_intCast, ← Real.rpow_add hx0, Real.inv_rpow hx0.le,
        Real.rpow_neg hx0.le, inv_inv]
    rw [hcomb, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hinv_ge hN
  rw [perturbedWeight_of_pos m α t hx0, ← mul_assoc]
  calc
    x ^ k * x ^ α * Real.exp (-x - ∑ j : Fin m, t j / x ^ ((j : ℕ) + 1))
        ≤ (x⁻¹) ^ N * Real.exp (-(c / 2 * x⁻¹)) :=
        mul_le_mul hrpow_le (Real.exp_le_exp.mpr (by linarith))
          (Real.exp_pos _).le (pow_nonneg (inv_nonneg.mpr hx0.le) N)
    _ ≤ (N.factorial : ℝ) / (c / 2) ^ N :=
        pow_mul_exp_neg_mul_le (by positivity) (inv_nonneg.mpr hx0.le) N

private lemma zpow_mul_perturbedWeight_le_mid {m : ℕ} (α : ℝ) {t : Fin m → ℝ} {M δ x : ℝ}
    (ht_sum : ∑ j : Fin m, |t j| ≤ M) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hxδ : δ ≤ x) (hx1 : x ≤ 1) (k : ℤ) :
    x ^ k * perturbedWeight m α t x ≤ max (δ ^ ((k : ℝ) + α)) 1 * Real.exp (M / δ ^ m) := by
  have hx0 : 0 < x := lt_of_lt_of_le hδ0 hxδ
  have hsum_neg : ∑ j : Fin m, -(t j / x ^ ((j : ℕ) + 1)) ≤ M / δ ^ m := by
    have h1 : ∀ j : Fin m, -(t j / x ^ ((j : ℕ) + 1)) ≤ |t j| / δ ^ m := fun j ↦ by
      have hδpow : δ ^ m ≤ x ^ ((j : ℕ) + 1) :=
        (pow_le_pow_of_le_one hδ0.le hδ1 (Nat.succ_le_of_lt j.isLt)).trans
          (pow_le_pow_left₀ hδ0.le hxδ _)
      calc
        -(t j / x ^ ((j : ℕ) + 1)) = (-t j) / x ^ ((j : ℕ) + 1) := by ring
        _ ≤ |t j| / x ^ ((j : ℕ) + 1) :=
            div_le_div_of_nonneg_right (neg_le_abs (t j)) (pow_pos hx0 _).le
        _ ≤ |t j| / δ ^ m :=
            div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hδ0 m) hδpow
    calc
      ∑ j : Fin m, -(t j / x ^ ((j : ℕ) + 1)) ≤ ∑ j : Fin m, |t j| / δ ^ m :=
          Finset.sum_le_sum fun j _ ↦ h1 j
      _ = (∑ j : Fin m, |t j|) / δ ^ m := (Finset.sum_div _ _ _).symm
      _ ≤ M / δ ^ m := div_le_div_of_nonneg_right ht_sum (pow_pos hδ0 m).le
  rw [Finset.sum_neg_distrib] at hsum_neg
  have hrpow : x ^ k * x ^ α ≤ max (δ ^ ((k : ℝ) + α)) 1 := by
    rw [← Real.rpow_intCast, ← Real.rpow_add hx0]
    rcases le_total 0 ((k : ℝ) + α) with hr | hr
    · exact (Real.rpow_le_rpow hx0.le hx1 hr).trans_eq (Real.one_rpow _) |>.trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos hδ0 hxδ hr).trans (le_max_left _ _)
  rw [perturbedWeight_of_pos m α t hx0, ← mul_assoc]
  exact mul_le_mul hrpow (Real.exp_le_exp.mpr (by linarith))
    (Real.exp_pos _).le (le_trans zero_le_one (le_max_right _ _))

private lemma zpow_mul_perturbedWeight_le_large {m : ℕ} (α : ℝ) {t : Fin m → ℝ} {M x : ℝ}
    (ht_sum : ∑ j : Fin m, |t j| ≤ M) (hx1 : 1 ≤ x) (k : ℤ) (K : ℕ)
    (hK : (k : ℝ) + α ≤ (K : ℝ)) :
    x ^ k * perturbedWeight m α t x ≤
      (Real.exp M * ((K.factorial : ℝ) / (1 / 2 : ℝ) ^ K)) * Real.exp (-(1 / 2 : ℝ) * x) := by
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx1
  have hsum_neg : ∑ j : Fin m, -(t j / x ^ ((j : ℕ) + 1)) ≤ M := by
    have h1 : ∀ j : Fin m, -(t j / x ^ ((j : ℕ) + 1)) ≤ |t j| := fun j ↦ by
      calc
        -(t j / x ^ ((j : ℕ) + 1)) = (-t j) / x ^ ((j : ℕ) + 1) := by ring
        _ ≤ |t j| / x ^ ((j : ℕ) + 1) :=
            div_le_div_of_nonneg_right (neg_le_abs (t j)) (pow_pos hx0 _).le
        _ ≤ |t j| / 1 := div_le_div_of_nonneg_left (abs_nonneg _) one_pos (one_le_pow₀ hx1)
        _ = |t j| := div_one _
    exact (Finset.sum_le_sum fun j _ ↦ h1 j).trans ht_sum
  rw [Finset.sum_neg_distrib] at hsum_neg
  have hrpow : x ^ k * x ^ α ≤ x ^ K := by
    rw [← Real.rpow_intCast, ← Real.rpow_add hx0, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 hK
  have hexp_split : Real.exp (M - x) =
      Real.exp M * Real.exp (-((1 / 2 : ℝ) * x)) * Real.exp (-(1 / 2 : ℝ) * x) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hpow_exp := pow_mul_exp_neg_mul_le (by norm_num : (0 : ℝ) < 1 / 2) hx0.le K
  rw [perturbedWeight_of_pos m α t hx0, ← mul_assoc]
  calc
    x ^ k * x ^ α * Real.exp (-x - ∑ j : Fin m, t j / x ^ ((j : ℕ) + 1))
        ≤ x ^ K * Real.exp (M - x) :=
        mul_le_mul hrpow (Real.exp_le_exp.mpr (by linarith))
          (Real.exp_pos _).le (pow_nonneg hx0.le K)
    _ = Real.exp M * (x ^ K * Real.exp (-((1 / 2 : ℝ) * x))) *
          Real.exp (-(1 / 2 : ℝ) * x) := by rw [hexp_split]; ring
    _ ≤ (Real.exp M * ((K.factorial : ℝ) / (1 / 2 : ℝ) ^ K)) * Real.exp (-(1 / 2 : ℝ) * x) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow_exp (Real.exp_pos _).le) (Real.exp_pos _).le

private lemma const_le_exp_half_mul {C x : ℝ} (hC : 0 ≤ C) (hx1 : x ≤ 1) :
    C ≤ (C * Real.exp (1 / 2)) * Real.exp (-(1 / 2 : ℝ) * x) := by
  have h1 : (1 : ℝ) ≤ Real.exp (1 / 2) * Real.exp (-(1 / 2 : ℝ) * x) := by
    rw [← Real.exp_add, Real.one_le_exp_iff]; linarith
  calc
    C = C * 1 := (mul_one C).symm
    _ ≤ C * (Real.exp (1 / 2) * Real.exp (-(1 / 2 : ℝ) * x)) :=
        mul_le_mul_of_nonneg_left h1 hC
    _ = (C * Real.exp (1 / 2)) * Real.exp (-(1 / 2 : ℝ) * x) := by ring

/-- On the canonical open ball `Metric.ball t₀ (min 1 (t₀ last / 2)) ⊆ ValidParam m hm`, every
integer-weighted perturbed Laguerre weight `x ^ k * w(x; t)` is uniformly dominated on `(0, +∞)`
by a single exponential envelope `C * exp (-(1/2) * x)`. -/
theorem exists_uniform_exp_bound_zpow_mul_perturbedWeight {m : ℕ} (hm : 1 ≤ m) (α : ℝ)
    {t₀ : Fin m → ℝ} (ht₀ : t₀ ∈ ValidParam m hm) (k : ℤ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ∈ Metric.ball t₀ (min 1 (t₀ ⟨m - 1, Nat.sub_lt hm one_pos⟩ / 2)),
        ∀ x > 0, ‖x ^ k * perturbedWeight m α t x‖ ≤ C * Real.exp (-(1 / 2 : ℝ) * x) := by
  let last : Fin m := ⟨m - 1, Nat.sub_lt hm one_pos⟩
  let c : ℝ := t₀ last / 2
  have hc : 0 < c := half_pos (mem_validParam.mp ht₀)
  let M : ℝ := ∑ j : Fin m, (|t₀ j| + 1)
  have hM : 0 ≤ M := Finset.sum_nonneg fun j _ ↦ by positivity
  let δ : ℝ := min 1 (c / (2 * (M + 1)))
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  let rExp : ℝ := (k : ℝ) + α
  let N₀ : ℕ := Nat.ceil (max 0 (-rExp))
  let K : ℕ := Nat.ceil (max 0 rExp)
  let CB : ℝ := (N₀.factorial : ℝ) / (c / 2) ^ N₀
  let CC : ℝ := max (δ ^ rExp) 1 * Real.exp (M / δ ^ m)
  let CA : ℝ := Real.exp M * ((K.factorial : ℝ) / (1 / 2 : ℝ) ^ K)
  let C : ℝ := max (max (CB * Real.exp (1 / 2)) (CC * Real.exp (1 / 2))) CA
  refine ⟨C, le_trans (by positivity : 0 ≤ CA) (le_max_right _ _), fun t ht x hx0 ↦ ?_⟩
  have hdist : ∀ j : Fin m, |t j - t₀ j| < min 1 c := fun j ↦
    lt_of_le_of_lt (by simpa [Real.dist_eq] using dist_le_pi_dist t t₀ j) (Metric.mem_ball.mp ht)
  have ht_last : c ≤ t last := by
    have h1 : |t last - t₀ last| < c := (hdist last).trans_le (min_le_right _ _)
    have h2 : t₀ last - t last ≤ |t last - t₀ last| := by
      simpa [abs_sub_comm] using le_abs_self (t₀ last - t last)
    dsimp only [c] at h1 ⊢; linarith
  have ht_sum : ∑ j : Fin m, |t j| ≤ M := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have h1 : |t j - t₀ j| ≤ 1 := ((hdist j).trans_le (min_le_left _ _)).le
    have h2 : |t j| ≤ |t j - t₀ j| + |t₀ j| := by
      simpa [sub_add_cancel] using abs_add_le (t j - t₀ j) (t₀ j)
    linarith
  rw [Real.norm_of_nonneg (mul_nonneg (zpow_nonneg hx0.le k) (perturbedWeight_nonneg m α t x))]
  by_cases hxδ : x ≤ δ
  · have h1 := zpow_mul_perturbedWeight_le_small hm α hc hM ht_last ht_sum k hx0
      (hxδ.trans (min_le_left _ _)) (hxδ.trans (min_le_right _ _)) N₀
      ((le_max_right 0 (-rExp)).trans (Nat.le_ceil _))
    exact (h1.trans (const_le_exp_half_mul (by positivity) (hxδ.trans (min_le_left _ _)))).trans
      (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _))
        (Real.exp_pos _).le)
  · push Not at hxδ
    by_cases hx1 : x ≤ 1
    · have h1 := zpow_mul_perturbedWeight_le_mid α ht_sum hδ0 (min_le_left _ _) hxδ.le hx1 k
      have hCC : 0 ≤ CC :=
        mul_nonneg (le_trans zero_le_one (le_max_right _ _)) (Real.exp_pos _).le
      exact (h1.trans (const_le_exp_half_mul hCC hx1)).trans
        (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_left _ _))
          (Real.exp_pos _).le)
    · push Not at hx1
      have h1 := zpow_mul_perturbedWeight_le_large α ht_sum hx1.le k K
        ((le_max_right 0 rExp).trans (Nat.le_ceil _))
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

/-- Around every `t₀ ∈ ValidParam m hm`, for every `k : ℤ`, there exists an open neighborhood
`N ⊆ ValidParam m hm` of `t₀` and a nonnegative integrable envelope `G` on `(0, +∞)` uniformly
dominating `‖x ^ k * perturbedWeight m α t x‖` for all `t ∈ N` and `x > 0`. -/
theorem exists_locally_dominated_zpow_mul_perturbedWeight {m : ℕ} (hm : 1 ≤ m) (α : ℝ)
    {t₀ : Fin m → ℝ} (ht₀ : t₀ ∈ ValidParam m hm) (k : ℤ) :
    ∃ N : Set (Fin m → ℝ), IsOpen N ∧ t₀ ∈ N ∧ N ⊆ ValidParam m hm ∧
      ∃ G : ℝ → ℝ, (∀ x, 0 ≤ G x) ∧ IntegrableOn G (Set.Ioi 0) ∧
        ∀ t ∈ N, ∀ x > 0, ‖x ^ k * perturbedWeight m α t x‖ ≤ G x := by
  let last : Fin m := ⟨m - 1, Nat.sub_lt hm one_pos⟩
  let r : ℝ := min 1 (t₀ last / 2)
  have hr : 0 < r := lt_min one_pos (half_pos (mem_validParam.mp ht₀))
  obtain ⟨C, hC, hbound⟩ := exists_uniform_exp_bound_zpow_mul_perturbedWeight hm α ht₀ k
  refine ⟨Metric.ball t₀ r, Metric.isOpen_ball, Metric.mem_ball_self hr, ?_,
    fun x ↦ C * Real.exp (-(1 / 2 : ℝ) * x), fun x ↦ mul_nonneg hC (Real.exp_pos _).le, ?_,
    hbound⟩
  · intro t ht
    rw [mem_validParam]
    have h1 : |t last - t₀ last| < t₀ last / 2 :=
      lt_of_lt_of_le (lt_of_le_of_lt (by simpa [Real.dist_eq] using dist_le_pi_dist t t₀ last)
        (Metric.mem_ball.mp ht)) (min_le_right _ _)
    have h2 : t₀ last - t last ≤ |t last - t₀ last| := by
      simpa [abs_sub_comm] using le_abs_self (t₀ last - t last)
    linarith [mem_validParam.mp ht₀]
  · exact (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).const_mul C

/-- Super-polynomial decay at `0⁺`: for every `t ∈ ValidParam m hm` and every integer `k : ℤ`,
`x ^ k * perturbedWeight m α t x → 0` as `x → 0⁺`. -/
theorem tendsto_zpow_mul_perturbedWeight_zero {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) (k : ℤ) :
    Tendsto (fun x ↦ x ^ k * perturbedWeight m α t x) (𝓝[>] 0) (𝓝 0) := by
  let last : Fin m := ⟨m - 1, Nat.sub_lt hm one_pos⟩
  let c : ℝ := t last
  have hc : 0 < c := mem_validParam.mp ht
  let M : ℝ := ∑ j : Fin m, |t j|
  have hM : 0 ≤ M := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  let δ : ℝ := min 1 (c / (2 * (M + 1)))
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  let N : ℕ := Nat.ceil (max 0 (-(((k - 1 : ℤ) : ℝ) + α)))
  let C : ℝ := (N.factorial : ℝ) / (c / 2) ^ N
  have hzero : Tendsto (fun x : ℝ ↦ x * C) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuousWithinAt_id (s := Set.Ioi (0 : ℝ)) (x := (0 : ℝ))).mul_const C).tendsto
  refine squeeze_zero' ?_ ?_ hzero
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_nonneg (zpow_nonneg (Set.mem_Ioi.mp hx).le k) (perturbedWeight_nonneg m α t x)
  · filter_upwards [Ioo_mem_nhdsGT hδ0] with x hx
    have hsplit : x ^ k * perturbedWeight m α t x =
        x * (x ^ (k - 1) * perturbedWeight m α t x) := by
      rw [← mul_assoc, zpow_sub_one₀ hx.1.ne']; field_simp [hx.1.ne']
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left
      (zpow_mul_perturbedWeight_le_small hm α hc hM le_rfl le_rfl (k - 1) hx.1
        (hx.2.le.trans (min_le_left _ _)) (hx.2.le.trans (min_le_right _ _)) N
        ((le_max_right 0 _).trans (Nat.le_ceil _))) hx.1.le

/-- Exponential decay at `+∞`: for every `t ∈ ValidParam m hm` and every integer `k : ℤ`,
`x ^ k * perturbedWeight m α t x → 0` as `x → +∞`. -/
theorem tendsto_zpow_mul_perturbedWeight_atTop {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) (k : ℤ) :
    Tendsto (fun x ↦ x ^ k * perturbedWeight m α t x) atTop (𝓝 0) := by
  let r : ℝ := min 1 (t ⟨m - 1, Nat.sub_lt hm one_pos⟩ / 2)
  have hr : 0 < r := lt_min one_pos (half_pos (mem_validParam.mp ht))
  obtain ⟨C, _, hbound⟩ := exists_uniform_exp_bound_zpow_mul_perturbedWeight hm α ht k
  have hzero : Tendsto (fun x : ℝ ↦ C * Real.exp (-(1 / 2 : ℝ) * x)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ -(1 / 2 : ℝ) * x) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C
  refine squeeze_zero' ?_ ?_ hzero
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact mul_nonneg (zpow_nonneg hx.le k) (perturbedWeight_nonneg m α t x)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hnonneg : 0 ≤ x ^ k * perturbedWeight m α t x :=
      mul_nonneg (zpow_nonneg hx.le k) (perturbedWeight_nonneg m α t x)
    have hb := hbound t (Metric.mem_ball_self hr) x hx
    rwa [Real.norm_of_nonneg hnonneg] at hb

/-- Every integer Laurent moment integrand `x ^ k * perturbedWeight m α t x` is integrable on
`(0, +∞)` for `t ∈ ValidParam m hm`. -/
theorem integrableOn_zpow_mul_perturbedWeight {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) (k : ℤ) :
    IntegrableOn (fun x ↦ x ^ k * perturbedWeight m α t x) (Set.Ioi 0) := by
  obtain ⟨N, _, htN, _, G, _, hG_int, hbound⟩ :=
    exists_locally_dominated_zpow_mul_perturbedWeight hm α ht k
  have hcont : ContinuousOn (fun x ↦ x ^ k * perturbedWeight m α t x) (Set.Ioi 0) :=
    (continuousOn_id.zpow₀ k fun x hx ↦ Or.inl (ne_of_gt hx)).mul
      (continuousOn_perturbedWeight m α t)
  refine hG_int.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact hbound t htN x hx

/-- Every nonnegative monomial moment integrand `x ^ k * perturbedWeight m α t x` (`k : ℕ`) is
integrable on `(0, +∞)` for `t ∈ ValidParam m hm`. -/
theorem integrableOn_pow_mul_perturbedWeight {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) (k : ℕ) :
    IntegrableOn (fun x ↦ x ^ k * perturbedWeight m α t x) (Set.Ioi 0) := by
  simpa only [zpow_natCast] using integrableOn_zpow_mul_perturbedWeight α ht (k : ℤ)

/-- Every polynomial weighted by `perturbedWeight m α t` is integrable on `(0, +∞)` for
`t ∈ ValidParam m hm`. -/
theorem integrableOn_eval_mul_perturbedWeight {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) (Q : ℝ[X]) :
    IntegrableOn (fun x ↦ Q.eval x * perturbedWeight m α t x) (Set.Ioi 0) := by
  have hfun : (fun x ↦ Q.eval x * perturbedWeight m α t x) =
      fun x ↦ ∑ k ∈ Finset.range (Q.natDegree + 1),
        Q.coeff k * (x ^ k * perturbedWeight m α t x) := by
    ext x
    rw [Q.eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hfun]
  exact MeasureTheory.integrable_finsetSum _ fun k _ ↦
    (integrableOn_pow_mul_perturbedWeight α ht k).const_mul (Q.coeff k)

/-- Every nonzero real polynomial has strictly positive weighted `L²` integral on `(0, +∞)`
against `perturbedWeight m α t` for `t ∈ ValidParam m hm`. -/
theorem integral_eval_sq_mul_perturbedWeight_pos {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) (Q : ℝ[X]) (hQ : Q ≠ 0) :
    0 < ∫ x in Set.Ioi 0, (Q.eval x) ^ 2 * perturbedWeight m α t x := by
  obtain ⟨x₀, hx₀_mem, hx₀_not_root⟩ :=
    ((Set.Ioo_infinite one_lt_two).sdiff Q.roots.toFinset.finite_toSet).nonempty
  have hx₀_ne : Q.eval x₀ ≠ 0 := fun heval ↦ hx₀_not_root <| by
    simp [Multiset.mem_toFinset, Polynomial.mem_roots hQ, heval]
  have hpos_x₀ : 0 < (Q.eval x₀) ^ 2 * perturbedWeight m α t x₀ :=
    mul_pos (sq_pos_of_ne_zero hx₀_ne)
      (perturbedWeight_pos m α t (lt_trans zero_lt_one hx₀_mem.1))
  have hcont : ContinuousOn (fun x ↦ (Q.eval x) ^ 2 * perturbedWeight m α t x)
      (Set.Icc (1 : ℝ) 2) :=
    ((Q.continuous.pow 2).continuousOn).mul
      ((continuousOn_perturbedWeight m α t).mono fun x hx ↦ lt_of_lt_of_le zero_lt_one hx.1)
  have hint_pos : 0 < ∫ x in (1 : ℝ)..2, (Q.eval x) ^ 2 * perturbedWeight m α t x :=
    intervalIntegral.integral_pos one_lt_two hcont
      (fun x _ ↦ mul_nonneg (sq_nonneg _) (perturbedWeight_nonneg m α t x))
      ⟨x₀, Set.Ioo_subset_Icc_self hx₀_mem, hpos_x₀⟩
  rw [intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hint_pos
  have hint_all : IntegrableOn (fun x ↦ (Q.eval x) ^ 2 * perturbedWeight m α t x) (Set.Ioi 0) := by
    have hfun : (fun x ↦ (Q.eval x) ^ 2 * perturbedWeight m α t x) =
        fun x ↦ (Q ^ 2).eval x * perturbedWeight m α t x := by
      ext x; simp [Polynomial.eval_pow]
    rw [hfun]
    exact integrableOn_eval_mul_perturbedWeight α ht (Q ^ 2)
  have hmono : ∫ x in Set.Ioc (1 : ℝ) 2, (Q.eval x) ^ 2 * perturbedWeight m α t x ≤
      ∫ x in Set.Ioi 0, (Q.eval x) ^ 2 * perturbedWeight m α t x := by
    refine MeasureTheory.setIntegral_mono_set hint_all ?_
      (Filter.Eventually.of_forall fun x hx ↦ lt_trans zero_lt_one hx.1)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    exact mul_nonneg (sq_nonneg _) (perturbedWeight_nonneg m α t x)
  exact lt_of_lt_of_le hint_pos hmono

/-! ### Laurent moments, smoothness, and `HasWeightParamDeriv` -/

/-- The `k`-th Laurent moment `∫_0^∞ x ^ k * w(x; t) dx` (`k : ℤ`) of `perturbedWeight`. -/
noncomputable def laurentMoment (m : ℕ) (α : ℝ) (t : Fin m → ℝ) (k : ℤ) : ℝ :=
  ∫ x in Set.Ioi 0, x ^ k * perturbedWeight m α t x

theorem laurentMoment_def (m : ℕ) (α : ℝ) (t : Fin m → ℝ) (k : ℤ) :
    laurentMoment m α t k = ∫ x in Set.Ioi 0, x ^ k * perturbedWeight m α t x :=
  rfl

private lemma hasFDerivAt_zpow_mul_perturbedWeight {m : ℕ} (α : ℝ) (k : ℤ) {x : ℝ} (hx : 0 < x)
    (s : Fin m → ℝ) :
    HasFDerivAt (fun u : Fin m → ℝ ↦ x ^ k * perturbedWeight m α u x)
      (-∑ i : Fin m,
        (x ^ (k - ((i : ℕ) + 1 : ℤ)) * perturbedWeight m α s x) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i) s := by
  have hsum : HasFDerivAt (fun u : Fin m → ℝ ↦ ∑ i : Fin m, u i / x ^ ((i : ℕ) + 1))
      (∑ i : Fin m, (x ^ ((i : ℕ) + 1))⁻¹ •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i) s :=
    HasFDerivAt.fun_sum fun i _ ↦ by
      simpa [div_eq_inv_mul] using
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).hasFDerivAt.const_mul
          (x ^ ((i : ℕ) + 1))⁻¹
  have hmul := (hsum.const_sub (-x)).exp.const_mul (x ^ k * x ^ α)
  have hfun : (fun u : Fin m → ℝ ↦ x ^ k * perturbedWeight m α u x) =
      fun u : Fin m → ℝ ↦
        (x ^ k * x ^ α) * Real.exp (-x - ∑ i : Fin m, u i / x ^ ((i : ℕ) + 1)) := by
    ext u; rw [perturbedWeight_of_pos m α u hx, mul_assoc]
  rw [hfun]
  have hderiv_eq :
      (x ^ k * x ^ α) •
        (Real.exp (-x - ∑ i : Fin m, s i / x ^ ((i : ℕ) + 1)) •
          -∑ i : Fin m, (x ^ ((i : ℕ) + 1))⁻¹ •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i) =
      -∑ i : Fin m,
        (x ^ (k - ((i : ℕ) + 1 : ℤ)) * perturbedWeight m α s x) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i := by
    ext v
    simp only [smul_apply, neg_apply, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, mul_neg, neg_inj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [perturbedWeight_of_pos m α s hx, zpow_sub₀ hx.ne']
    have hpow : x ^ (((i : ℕ) + 1 : ℤ)) = x ^ ((i : ℕ) + 1) := by
      exact_mod_cast zpow_natCast x ((i : ℕ) + 1)
    rw [hpow, div_eq_mul_inv]
    ring
  rwa [hderiv_eq] at hmul

/-- Total Fréchet derivative of the Laurent moment `t ↦ laurentMoment m α t k` at any
`t ∈ ValidParam m hm`:
`D_t μ_k(t) = -∑_i μ_{k - (i + 1)}(t) · proj_i`. -/
theorem hasFDerivAt_laurentMoment {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) (k : ℤ) :
    HasFDerivAt (fun s ↦ laurentMoment m α s k)
      (-∑ i : Fin m,
        laurentMoment m α t (k - ((i : ℕ) + 1 : ℤ)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i) t := by
  let r : ℝ := min 1 (t ⟨m - 1, Nat.sub_lt hm one_pos⟩ / 2)
  have hr : 0 < r := lt_min one_pos (half_pos (mem_validParam.mp ht))
  let N : Set (Fin m → ℝ) := Metric.ball t r
  let F : (Fin m → ℝ) → ℝ → ℝ := fun s x ↦ x ^ k * perturbedWeight m α s x
  let F' : (Fin m → ℝ) → ℝ → (Fin m → ℝ) →L[ℝ] ℝ := fun s x ↦
    -∑ i : Fin m,
      (x ^ (k - ((i : ℕ) + 1 : ℤ)) * perturbedWeight m α s x) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i
  have hC_ex : ∀ i : Fin m, ∃ C : ℝ, 0 ≤ C ∧
      ∀ s ∈ N, ∀ x > 0,
        ‖x ^ (k - ((i : ℕ) + 1 : ℤ)) * perturbedWeight m α s x‖ ≤
          C * Real.exp (-(1 / 2 : ℝ) * x) :=
    fun i ↦ exists_uniform_exp_bound_zpow_mul_perturbedWeight hm α ht (k - ((i : ℕ) + 1 : ℤ))
  choose C hC_nonneg hC_bound using hC_ex
  let bound : ℝ → ℝ := fun x ↦ (∑ i : Fin m, C i) * Real.exp (-(1 / 2 : ℝ) * x)
  have hF_meas : ∀ᶠ s in 𝓝 t,
      AEStronglyMeasurable (F s) (volume.restrict (Set.Ioi 0)) :=
    Filter.Eventually.of_forall fun s ↦
      ((continuousOn_id.zpow₀ k fun x hx ↦ Or.inl (ne_of_gt hx)).mul
        (continuousOn_perturbedWeight m α s)).aestronglyMeasurable measurableSet_Ioi
  have hF'_meas : AEStronglyMeasurable (F' t) (volume.restrict (Set.Ioi 0)) := by
    have hcont : ContinuousOn (F' t) (Set.Ioi 0) :=
      (continuousOn_finsetSum Finset.univ fun i _ ↦
        ((continuousOn_id.zpow₀ _ fun x hx ↦ Or.inl (ne_of_gt hx)).mul
          (continuousOn_perturbedWeight m α t)).smul continuousOn_const).neg
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hproj_norm : ∀ i : Fin m,
      ‖ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i‖ ≤ 1 := fun i ↦
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      simpa [one_mul] using norm_le_pi_norm v i
  have h_bound : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), ∀ s ∈ N, ‖F' s x‖ ≤ bound x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s hs
    calc
      ‖F' s x‖ = ‖∑ i : Fin m,
          (x ^ (k - ((i : ℕ) + 1 : ℤ)) * perturbedWeight m α s x) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i‖ := norm_neg _
      _ ≤ ∑ i : Fin m, ‖(x ^ (k - ((i : ℕ) + 1 : ℤ)) * perturbedWeight m α s x) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin m, C i * Real.exp (-(1 / 2 : ℝ) * x) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [norm_smul]
          exact (mul_le_mul (hC_bound i s hs x hx) (hproj_norm i) (norm_nonneg _)
            (mul_nonneg (hC_nonneg i) (Real.exp_pos _).le)).trans_eq (mul_one _)
      _ = bound x := (Finset.sum_mul _ _ _).symm
  have hraw := hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds t hr)
    hF_meas (integrableOn_zpow_mul_perturbedWeight α ht k) hF'_meas h_bound
    ((integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).const_mul _)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s _
      exact hasFDerivAt_zpow_mul_perturbedWeight α k hx s)
  have hint_eq : (∫ x in Set.Ioi 0, F' t x) =
      -∑ i : Fin m,
        laurentMoment m α t (k - ((i : ℕ) + 1 : ℤ)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i := by
    dsimp only [F']
    rw [MeasureTheory.integral_neg, MeasureTheory.integral_finsetSum]
    · congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_smul_const, laurentMoment_def]
    · intro i _
      exact (integrableOn_zpow_mul_perturbedWeight α ht (k - ((i : ℕ) + 1 : ℤ))).smul_const _
  rwa [hint_eq] at hraw

/-- Coordinate-slice derivative of `laurentMoment`:
`∂/∂u μ_k(update t i u)|_{u = t i} = -μ_{k - (i + 1)}(t)`. -/
theorem hasDerivAt_laurentMoment_update {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) (i : Fin m) (k : ℤ) :
    HasDerivAt (fun u ↦ laurentMoment m α (Function.update t i u) k)
      (-laurentMoment m α t (k - ((i : ℕ) + 1 : ℤ))) (t i) := by
  classical
  have h := hasDerivAt_update_of_hasFDerivAt (hasFDerivAt_laurentMoment α ht k) i
  have hval :
      (-∑ j : Fin m,
        laurentMoment m α t (k - ((j : ℕ) + 1 : ℤ)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j)
        (Pi.single i (1 : ℝ)) =
      -laurentMoment m α t (k - ((i : ℕ) + 1 : ℤ)) := by
    simp [Pi.single_apply]
  rwa [hval] at h

/-- Coordinate partial derivative of `laurentMoment` on `ValidParam m hm`. -/
theorem partialDeriv_laurentMoment {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) (i : Fin m) (k : ℤ) :
    partialDeriv i (fun s ↦ laurentMoment m α s k) t =
      -laurentMoment m α t (k - ((i : ℕ) + 1 : ℤ)) :=
  (hasDerivAt_laurentMoment_update α ht i k).deriv

/-- Every integer Laurent moment `t ↦ laurentMoment m α t k` is jointly `C^∞` on
`ValidParam m hm`. -/
theorem contDiffOn_laurentMoment (m : ℕ) (hm : 1 ≤ m) (α : ℝ) (k : ℤ) :
    ContDiffOn ℝ ∞ (fun t ↦ laurentMoment m α t k) (ValidParam m hm) := by
  rw [contDiffOn_infty]
  intro r
  induction r generalizing k with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun t ht ↦ (hasFDerivAt_laurentMoment α ht k).continuousAt.continuousWithinAt
  | succ r ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen (isOpen_validParam m hm)]
    refine ⟨fun t ht ↦ (hasFDerivAt_laurentMoment α ht k).differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h, ?_⟩
    have hsum : ContDiffOn ℝ (r : WithTop ℕ∞)
        (fun t ↦ -∑ i : Fin m,
          laurentMoment m α t (k - ((i : ℕ) + 1 : ℤ)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i)
        (ValidParam m hm) := by
      refine (ContDiffOn.sum fun i _ ↦ ?_).neg
      exact (ih (k - ((i : ℕ) + 1 : ℤ))).smul contDiffOn_const
    exact hsum.congr fun t ht ↦ (hasFDerivAt_laurentMoment α ht k).fderiv

/-- Along every coordinate direction `i : Fin m`, the perturbed Laguerre weight satisfies
`Polynomial.HasWeightParamDeriv` at `t i` for every `t ∈ ValidParam m hm`, with derivative weight
`x ↦ -(x ^ (-((i + 1) : ℤ)) * w(x; t))`. -/
theorem hasWeightParamDeriv_perturbedWeight {m : ℕ} {hm : 1 ≤ m} (α : ℝ) {t : Fin m → ℝ}
    (ht : t ∈ ValidParam m hm) (i : Fin m) :
    Polynomial.HasWeightParamDeriv (Set.Ioi 0)
      (fun u x ↦ perturbedWeight m α (Function.update t i u) x)
      (fun x ↦ -(x ^ (-(((i : ℕ) + 1 : ℤ))) * perturbedWeight m α t x)) (t i) := by
  have hev : ∀ᶠ u in 𝓝 (t i), Function.update t i u ∈ ValidParam m hm := by
    have ht' : Function.update t i (t i) ∈ ValidParam m hm := by simpa using ht
    exact (continuous_update_coord t i).continuousAt.preimage_mem_nhds
      ((isOpen_validParam m hm).mem_nhds ht')
  have hpoint : ∀ (k : ℕ), ∀ x ∈ Set.Ioi (0 : ℝ),
      x ^ k * -(x ^ (-(((i : ℕ) + 1 : ℤ))) * perturbedWeight m α t x) =
        -(x ^ ((k : ℤ) - ((i : ℕ) + 1 : ℤ)) * perturbedWeight m α t x) := by
    intro k x hx
    rw [mul_neg, ← mul_assoc, ← zpow_natCast x k, ← zpow_add₀ (ne_of_gt hx), ← sub_eq_add_neg]
  refine
    { integrable_moments := by
        filter_upwards [hev] with u hu k
        exact integrableOn_pow_mul_perturbedWeight α hu k
      pos_sq := by
        filter_upwards [hev] with u hu Q hQ
        exact integral_eval_sq_mul_perturbedWeight_pos α hu Q hQ
      integrable_deriv_moments := fun k ↦
        (integrableOn_zpow_mul_perturbedWeight α ht ((k : ℤ) - ((i : ℕ) + 1 : ℤ))).neg.congr_fun
          (fun x hx ↦ (hpoint k x hx).symm) measurableSet_Ioi
      hasDerivAt_moment := fun k ↦ by
        have h := hasDerivAt_laurentMoment_update α ht i (k : ℤ)
        have hfun : (fun u ↦ laurentMoment m α (Function.update t i u) (k : ℤ)) =
            fun u ↦ ∫ x in Set.Ioi 0, x ^ k * perturbedWeight m α (Function.update t i u) x := by
          ext u; simp only [laurentMoment_def, zpow_natCast]
        have hval : -laurentMoment m α t ((k : ℤ) - ((i : ℕ) + 1 : ℤ)) =
            ∫ x in Set.Ioi 0, x ^ k * -(x ^ (-(((i : ℕ) + 1 : ℤ))) * perturbedWeight m α t x) := by
          rw [laurentMoment_def, ← MeasureTheory.integral_neg]
          exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx ↦
            (hpoint k x hx).symm
        rwa [hfun, hval] at h }

end Papers.arxiv_2603_00391

end
