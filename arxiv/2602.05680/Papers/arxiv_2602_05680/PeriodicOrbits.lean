module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas J. Bridges, David J. B. Lloyd,
   Daniel J. Ratliff, Patrick Sprenger, "Heteroclinic connections between finite-amplitude
   periodic orbits emerging from a codimension two singularity", arXiv:2602.05680,
   https://arxiv.org/abs/2602.05680. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2602_05680.PrimaryODE

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Periodic Orbits, GNLS4 Reduction, Averaged Variational Principle, and Lemma 3.1

Formalizes the `2π`-periodic calculus and integration-by-parts API, the fourth-order GNLS
standing-wave reduction `(1.22)`–`(1.23)` and `(2.1)`–`(2.5)`, the rescaled periodic ODE `(3.2)`,
periodic Hamiltonian `(3.7)`, periodic action `(3.5)` and its ensemble-integral link, the
averaged Lagrangian identity `L̄_k = A(k)`, Lemma 3.1 (`H_k = k A_k`, `H_{kk} = A_k + k A_{kk}`),
and the Case-1 discrepancy in the displayed GNLS4 action formula of Section 2.1. All results
are verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2602_05680

open Filter MeasureTheory Set TauCeti
open scoped ContDiff Interval Topology

/-! ### 1. Shared `2π`-Periodic Calculus, Inner Product, and Integration by Parts -/

section PeriodicCalculus

/-- An `m + k`-times continuously differentiable function has `C^m` `k`-th iterated derivative. -/
theorem contDiffAt_iteratedDeriv_of_le {k m : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ (m + k : ℕ) f x) : ContDiffAt ℝ m (iteratedDeriv k f) x := by
  rw [show iteratedDeriv k f = fun y ↦ iteratedFDeriv ℝ k f y fun _ : Fin k ↦ (1 : ℝ) from
    funext fun y ↦ iteratedDeriv_eq_iteratedFDeriv]
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ) ℝ
    (fun _ : Fin k ↦ (1 : ℝ))).contDiff.contDiffAt.comp x
    (hf.iteratedFDeriv_right (m := m) le_rfl)

/-- Global `ContDiff` version of `contDiffAt_iteratedDeriv_of_le`. -/
theorem contDiff_iteratedDeriv_of_le {k m : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ (m + k : ℕ) f) :
    ContDiff ℝ m (iteratedDeriv k f) :=
  contDiff_iff_contDiffAt.2 fun _ ↦ contDiffAt_iteratedDeriv_of_le hf.contDiffAt

/-- If `f` is `C^n` at `x` with `k < n`, `iteratedDeriv k f` has derivative
`iteratedDeriv (k + 1) f x`. -/
theorem hasDerivAt_iteratedDeriv_of_lt {k n : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ n f x) (hk : k < n) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
  have hd : DifferentiableAt ℝ (iteratedDeriv k f) x :=
    (contDiffAt_iteratedDeriv_of_le (hf.of_le (by exact_mod_cast (by omega : 1 + k ≤ n)))
      ).differentiableAt one_ne_zero
  rw [iteratedDeriv_succ]; exact hd.hasDerivAt

/-- Iterated `partialFst` preserves `ContDiffOn` on open planar domains. -/
theorem contDiffOn_partialFst_iterate {n m : ℕ} :
    ∀ k : ℕ, ∀ {Ω : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ},
      IsOpen Ω → ContDiffOn ℝ m F Ω → n + k ≤ m → ContDiffOn ℝ n (partialFst^[k] F) Ω
  | 0, _, _, _, hF, hnm => hF.of_le (by exact_mod_cast hnm)
  | k + 1, Ω, F, hΩ, hF, _ => by
    rw [Function.iterate_succ_apply']
    exact contDiffOn_partialFst (contDiffOn_partialFst_iterate (n := n + 1) k hΩ hF (by omega)) hΩ

/-- Iterated `partialSnd` preserves `ContDiffOn` on open planar domains. -/
theorem contDiffOn_partialSnd_iterate {n m : ℕ} :
    ∀ k : ℕ, ∀ {Ω : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ},
      IsOpen Ω → ContDiffOn ℝ m F Ω → n + k ≤ m → ContDiffOn ℝ n (partialSnd^[k] F) Ω
  | 0, _, _, _, hF, hnm => hF.of_le (by exact_mod_cast hnm)
  | k + 1, Ω, F, hΩ, hF, _ => by
    rw [Function.iterate_succ_apply']
    exact contDiffOn_partialSnd (contDiffOn_partialSnd_iterate (n := n + 1) k hΩ hF (by omega)) hΩ

/-- Evaluates `partialFst^[k]` on `Function.uncurry u` as `iteratedDeriv k` in the first slot. -/
theorem partialFst_iterate_uncurry (u : ℝ → ℝ → ℝ) :
    ∀ k : ℕ, ∀ x s : ℝ,
      partialFst^[k] (Function.uncurry u) (x, s) = iteratedDeriv k (fun x' ↦ u x' s) x
  | 0, _, _ => by rfl
  | k + 1, x, s => by
    rw [Function.iterate_succ_apply', partialFst_def, iteratedDeriv_succ]
    exact congrArg (deriv · x) (funext fun x' ↦ partialFst_iterate_uncurry u k x' s)

/-- Evaluates `partialSnd^[k]` on `Function.uncurry û` as `iteratedDeriv k` in the second slot. -/
theorem partialSnd_iterate_uncurry (û : ℝ → ℝ → ℝ) :
    ∀ k : ℕ, ∀ m z : ℝ,
      partialSnd^[k] (Function.uncurry û) (m, z) = iteratedDeriv k (û m) z
  | 0, _, _ => by rfl
  | k + 1, m, z => by
    rw [Function.iterate_succ_apply', partialSnd_def, iteratedDeriv_succ]
    exact congrArg (deriv · z) (funext fun z' ↦ partialSnd_iterate_uncurry û k m z')

/-- Chain rule for `iteratedDeriv` composed with an affine map `y ↦ k * y + b`. -/
theorem iteratedDeriv_comp_affine_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k b : ℝ) : ∀ (n : ℕ) {f : ℝ → E} {x : ℝ}, ContDiffAt ℝ n f (k * x + b) →
      iteratedDeriv n (fun y ↦ f (k * y + b)) x = k ^ n • iteratedDeriv n f (k * x + b)
  | 0, _, _, _ => by simp
  | n + 1, f, x, hf => by
    have hcont : Continuous fun y : ℝ ↦ k * y + b :=
      (continuous_const.mul continuous_id).add continuous_const
    have hfun : (fun y ↦ iteratedDeriv n (fun t ↦ f (k * t + b)) y) =ᶠ[𝓝 x]
        fun y ↦ k ^ n • iteratedDeriv n f (k * y + b) :=
      (hcont.continuousAt.eventually ((hf.of_le (by exact_mod_cast Nat.le_succ n)).eventually
        (by simp))).mono fun y hy ↦ iteratedDeriv_comp_affine_at k b n hy
    have hdf : DifferentiableAt ℝ (iteratedDeriv n f) (k * x + b) := by
      rw [show iteratedDeriv n f = fun y ↦ iteratedFDeriv ℝ n f y fun _ : Fin n ↦ (1 : ℝ) from
        funext fun y ↦ iteratedDeriv_eq_iteratedFDeriv]
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ ℝ) E
        (fun _ : Fin n ↦ (1 : ℝ))).differentiableAt.comp _
        ((hf.iteratedFDeriv_right (m := (1 : ℕ)) (by exact_mod_cast (by omega : 1 + n ≤ n + 1))
          ).differentiableAt one_ne_zero)
    have haff : HasDerivAt (fun y : ℝ ↦ k * y + b) k x := by
      simpa using ((hasDerivAt_id x).const_mul k).add_const b
    have hcomp := (HasDerivAt.scomp x hdf.hasDerivAt haff).const_smul (k ^ n)
    rw [iteratedDeriv_succ, hfun.deriv_eq]
    change deriv (k ^ n • iteratedDeriv n f ∘ fun y ↦ k * y + b) x = _
    rw [hcomp.deriv, iteratedDeriv_succ, pow_succ', mul_smul, smul_comm]

private lemma iteratedDeriv_comp_mul_at (k : ℝ) (n : ℕ) {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ n f (k * x)) :
    iteratedDeriv n (fun y ↦ f (k * y)) x = k ^ n * iteratedDeriv n f (k * x) := by
  simpa [add_zero] using
    (iteratedDeriv_comp_affine_at k 0 n (by simpa [add_zero] using hf)).trans (smul_eq_mul _ _)

/-- Any iterated derivative of a `T`-periodic function is `T`-periodic. -/
theorem periodic_iteratedDeriv {f : ℝ → ℝ} {T : ℝ} (hf : Function.Periodic f T)
    (n : ℕ) : Function.Periodic (iteratedDeriv n f) T := fun z ↦ by
  have h := congrFun (iteratedDeriv_comp_add_const n f T) z
  simpa [show (fun w ↦ f (w + T)) = f from funext hf] using h.symm

/-- Integral of `deriv f` over a full period `[0, T]` vanishes for `T`-periodic `f`. -/
theorem integral_deriv_periodic_eq_zero {f : ℝ → ℝ} {T : ℝ}
    (hf : Function.Periodic f T) (hdiff : ∀ z ∈ [[(0 : ℝ), T]], DifferentiableAt ℝ f z)
    (hint : IntervalIntegrable (deriv f) volume 0 T) : ∫ z in (0 : ℝ)..T, deriv f z = 0 := by
  rw [intervalIntegral.integral_deriv_eq_sub hdiff hint,
    show f T = f 0 by simpa using hf 0, sub_self]

/-- First-order periodic integration by parts on `[0, T]`. -/
theorem intervalIntegral_mul_deriv_periodic {f g : ℝ → ℝ} {T : ℝ}
    (hf : Function.Periodic f T) (hg : Function.Periodic g T)
    (hfd : ∀ z ∈ [[(0 : ℝ), T]], DifferentiableAt ℝ f z)
    (hgd : ∀ z ∈ [[(0 : ℝ), T]], DifferentiableAt ℝ g z)
    (hfc : ContinuousOn (deriv f) [[(0 : ℝ), T]])
    (hgc : ContinuousOn (deriv g) [[(0 : ℝ), T]]) :
    ∫ z in (0 : ℝ)..T, f z * deriv g z = -∫ z in (0 : ℝ)..T, deriv f z * g z := by
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun z hz ↦ (hfd z hz).hasDerivAt)
    (fun z hz ↦ (hgd z hz).hasDerivAt) hfc.intervalIntegrable hgc.intervalIntegrable,
    show f T * g T - f 0 * g 0 = 0 by
      rw [show f T = f 0 by simpa using hf 0, show g T = g 0 by simpa using hg 0, sub_self],
    zero_sub]

/-- Single-step periodic integration by parts for `f * iteratedDeriv (k + 1) g`. -/
theorem intervalIntegral_mul_iteratedDeriv_succ_periodic {f g : ℝ → ℝ} {T : ℝ}
    (hf : Function.Periodic f T) (hg : Function.Periodic g T)
    (hf1 : ContDiff ℝ 1 f) {k : ℕ} (hgk : ContDiff ℝ (k + 1 : ℕ) g) :
    ∫ z in (0 : ℝ)..T, f z * iteratedDeriv (k + 1) g z =
      -∫ z in (0 : ℝ)..T, deriv f z * iteratedDeriv k g z := by
  simp_rw [iteratedDeriv_succ]
  have hdg : Differentiable ℝ (iteratedDeriv k g) := fun z ↦
    (contDiffAt_iteratedDeriv_of_le (k := k) (m := 1)
      (by simpa [Nat.add_comm] using hgk.contDiffAt)).differentiableAt one_ne_zero
  have hgc : Continuous (deriv (iteratedDeriv k g)) := by
    rw [← iteratedDeriv_succ]; exact hgk.continuous_iteratedDeriv (k + 1) le_rfl
  exact intervalIntegral_mul_deriv_periodic hf (periodic_iteratedDeriv hg k)
    (fun z _ ↦ hf1.differentiable one_ne_zero z) (fun z _ ↦ hdg z)
    (hf1.continuous_deriv le_rfl).continuousOn hgc.continuousOn

/-- One-step periodic integration by parts on `[0, T]` reducing `f * g''` to `-f' * g'`. -/
theorem intervalIntegral_mul_deriv2_periodic {f g : ℝ → ℝ} {T : ℝ}
    (hf : Function.Periodic f T) (hg : Function.Periodic g T)
    (hf1 : ContDiff ℝ 1 f) (hg2 : ContDiff ℝ 2 g) :
    ∫ z in (0 : ℝ)..T, f z * iteratedDeriv 2 g z =
      -∫ z in (0 : ℝ)..T, deriv f z * deriv g z := by
  simpa [iteratedDeriv_one] using
    intervalIntegral_mul_iteratedDeriv_succ_periodic (k := 1) hf hg hf1 hg2

/-- Second-order symmetric periodic integration by parts on `[0, T]`. -/
theorem intervalIntegral_mul_iteratedDeriv2_periodic {f g : ℝ → ℝ} {T : ℝ}
    (hf : Function.Periodic f T) (hg : Function.Periodic g T)
    (hf2 : ContDiff ℝ 2 f) (hg2 : ContDiff ℝ 2 g) :
    ∫ z in (0 : ℝ)..T, f z * iteratedDeriv 2 g z =
      ∫ z in (0 : ℝ)..T, iteratedDeriv 2 f z * g z := by
  have hf1 : ContDiff ℝ 1 (deriv f) := by
    simpa [iteratedDeriv_one] using contDiff_iteratedDeriv_of_le (k := 1) (m := 1) hf2
  have hddf : deriv (deriv f) = iteratedDeriv 2 f := by
    rw [← iteratedDeriv_one (f := f), ← iteratedDeriv_succ]
  rw [intervalIntegral_mul_deriv2_periodic hf hg (hf2.of_le (by norm_num)) hg2,
    intervalIntegral_mul_deriv_periodic
      (by simpa [iteratedDeriv_one] using periodic_iteratedDeriv hf 1) hg
      (fun z _ ↦ hf1.differentiable one_ne_zero z) (fun z _ ↦ hg2.differentiable (by norm_num) z)
      (hf1.continuous_deriv le_rfl).continuousOn
        (hg2.continuous_deriv (by norm_num)).continuousOn,
    neg_neg, hddf]

/-- Third-order skew-symmetric periodic integration by parts on `[0, T]`. -/
theorem intervalIntegral_mul_iteratedDeriv3_periodic {f g : ℝ → ℝ} {T : ℝ}
    (hf : Function.Periodic f T) (hg : Function.Periodic g T)
    (hf3 : ContDiff ℝ 3 f) (hg3 : ContDiff ℝ 3 g) :
    ∫ z in (0 : ℝ)..T, f z * iteratedDeriv 3 g z =
      -∫ z in (0 : ℝ)..T, iteratedDeriv 3 f z * g z := by
  have hg1 : ContDiff ℝ 2 (deriv g) := by
    simpa [iteratedDeriv_one] using contDiff_iteratedDeriv_of_le (k := 1) (m := 2) hg3
  have hf2 : ContDiff ℝ 1 (iteratedDeriv 2 f) :=
    contDiff_iteratedDeriv_of_le (k := 2) (m := 1) hf3
  calc
    ∫ z in (0 : ℝ)..T, f z * iteratedDeriv 3 g z
        = ∫ z in (0 : ℝ)..T, f z * iteratedDeriv 2 (deriv g) z := by simp_rw [iteratedDeriv_succ']
    _ = ∫ z in (0 : ℝ)..T, iteratedDeriv 2 f z * deriv g z :=
          intervalIntegral_mul_iteratedDeriv2_periodic hf
            (by simpa [iteratedDeriv_one] using periodic_iteratedDeriv hg 1)
            (hf3.of_le (by norm_num)) hg1
    _ = -∫ z in (0 : ℝ)..T, deriv (iteratedDeriv 2 f) z * g z :=
          intervalIntegral_mul_deriv_periodic (periodic_iteratedDeriv hf 2) hg
            (fun z _ ↦ hf2.differentiable one_ne_zero z)
            (fun z _ ↦ hg3.differentiable (by norm_num) z)
            (hf2.continuous_deriv le_rfl).continuousOn
            (hg3.continuous_deriv (by norm_num)).continuousOn
    _ = -∫ z in (0 : ℝ)..T, iteratedDeriv 3 f z * g z := by simp_rw [iteratedDeriv_succ]

private lemma iteratedDeriv_four_eq (h : ℝ → ℝ) :
    iteratedDeriv 4 h = iteratedDeriv 2 (iteratedDeriv 2 h) := by
  symm
  rw [iteratedDeriv_succ', ← iteratedDeriv_succ, iteratedDeriv_succ', ← iteratedDeriv_succ,
    iteratedDeriv_zero]

/-- Fourth-order symmetric periodic integration by parts on `[0, T]`. -/
theorem intervalIntegral_mul_iteratedDeriv4_periodic {f g : ℝ → ℝ} {T : ℝ}
    (hf : Function.Periodic f T) (hg : Function.Periodic g T)
    (hf4 : ContDiff ℝ 4 f) (hg4 : ContDiff ℝ 4 g) :
    ∫ z in (0 : ℝ)..T, f z * iteratedDeriv 4 g z =
      ∫ z in (0 : ℝ)..T, iteratedDeriv 4 f z * g z := by
  have hf2 := contDiff_iteratedDeriv_of_le (k := 2) (m := 2) hf4
  have hg2 := contDiff_iteratedDeriv_of_le (k := 2) (m := 2) hg4
  rw [iteratedDeriv_four_eq g,
    intervalIntegral_mul_iteratedDeriv2_periodic hf (periodic_iteratedDeriv hg 2)
      (hf4.of_le (by norm_num)) hg2,
    intervalIntegral_mul_iteratedDeriv2_periodic (periodic_iteratedDeriv hf 2) hg
      hf2 (hg4.of_le (by norm_num)),
    ← iteratedDeriv_four_eq f]

/-- `L²`-normalized inner product `(1 / (2π)) ∫₀^{2π} a(z) b(z) dz` on `2π`-periodic functions
from `(3.11)` / `\label{ip-def}`. -/
noncomputable def periodicInnerProd (a b : ℝ → ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ z in (0 : ℝ)..(2 * Real.pi), a z * b z

theorem periodicInnerProd_def :
    periodicInnerProd = fun a b : ℝ → ℝ ↦
      (1 / (2 * Real.pi)) * ∫ z in (0 : ℝ)..(2 * Real.pi), a z * b z := by rfl

@[simp] theorem periodicInnerProd_apply (a b : ℝ → ℝ) :
    periodicInnerProd a b =
      Real.pi⁻¹ * 2⁻¹ * ∫ z in (0 : ℝ)..(2 * Real.pi), a z * b z := by
  rw [periodicInnerProd_def, one_div, mul_inv_rev]

/-- Symmetry of `periodicInnerProd`. -/
theorem periodicInnerProd_comm (a b : ℝ → ℝ) :
    periodicInnerProd a b = periodicInnerProd b a := by
  simp only [periodicInnerProd_apply]
  exact congrArg (Real.pi⁻¹ * 2⁻¹ * ·) (intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _)

/-- Left additivity of `periodicInnerProd`. -/
theorem periodicInnerProd_add_left {a b c : ℝ → ℝ}
    (hac : IntervalIntegrable (fun z ↦ a z * c z) volume 0 (2 * Real.pi))
    (hbc : IntervalIntegrable (fun z ↦ b z * c z) volume 0 (2 * Real.pi)) :
    periodicInnerProd (fun z ↦ a z + b z) c =
      periodicInnerProd a c + periodicInnerProd b c := by
  simp only [periodicInnerProd_apply]
  rw [show (fun z ↦ (a z + b z) * c z) = fun z ↦ a z * c z + b z * c z from
    funext fun z ↦ add_mul _ _ _, intervalIntegral.integral_add hac hbc, mul_add]

/-- Right additivity of `periodicInnerProd`. -/
theorem periodicInnerProd_add_right {a b c : ℝ → ℝ}
    (hab : IntervalIntegrable (fun z ↦ a z * b z) volume 0 (2 * Real.pi))
    (hac : IntervalIntegrable (fun z ↦ a z * c z) volume 0 (2 * Real.pi)) :
    periodicInnerProd a (fun z ↦ b z + c z) =
      periodicInnerProd a b + periodicInnerProd a c := by
  rw [periodicInnerProd_comm, periodicInnerProd_add_left
    (by simpa [mul_comm] using hab) (by simpa [mul_comm] using hac),
    periodicInnerProd_comm b a, periodicInnerProd_comm c a]

/-- Left homogeneity of `periodicInnerProd`. -/
theorem periodicInnerProd_smul_left (c : ℝ) (a b : ℝ → ℝ) :
    periodicInnerProd (fun z ↦ c * a z) b = c * periodicInnerProd a b := by
  simp only [periodicInnerProd_apply]
  rw [show (fun z ↦ c * a z * b z) = fun z ↦ c * (a z * b z) from funext fun z ↦ mul_assoc _ _ _,
    intervalIntegral.integral_const_mul, mul_left_comm]

/-- Right homogeneity of `periodicInnerProd`. -/
theorem periodicInnerProd_smul_right (c : ℝ) (a b : ℝ → ℝ) :
    periodicInnerProd a (fun z ↦ c * b z) = c * periodicInnerProd a b := by
  rw [periodicInnerProd_comm, periodicInnerProd_smul_left, periodicInnerProd_comm]

/-- Nonnegativity of `periodicInnerProd a a`. -/
theorem periodicInnerProd_self_nonneg (a : ℝ → ℝ) : 0 ≤ periodicInnerProd a a := by
  rw [periodicInnerProd_apply]
  exact mul_nonneg (mul_nonneg (inv_nonneg.2 Real.pi_pos.le) (by norm_num))
    (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun z _ ↦ mul_self_nonneg (a z))

/-- Definiteness of `periodicInnerProd` on continuous `2π`-periodic functions. -/
theorem periodicInnerProd_self_eq_zero_iff {a : ℝ → ℝ}
    (ha : Continuous a) (hper : Function.Periodic a (2 * Real.pi)) :
    periodicInnerProd a a = 0 ↔ a = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  rw [periodicInnerProd_apply, mul_eq_zero] at h
  rcases h with hpi | hint
  · exact absurd hpi (mul_ne_zero (inv_ne_zero Real.pi_ne_zero) (by norm_num))
  · have hae : ∀ᵐ z ∂volume.restrict (Ioc 0 (2 * Real.pi) ∪ Ioc (2 * Real.pi) 0),
        a z * a z = 0 :=
      (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun z ↦ mul_self_nonneg (a z))
        ((ha.mul ha).intervalIntegrable _ _)).1 hint
    by_contra hne
    obtain ⟨x, hx⟩ : ∃ x, a x ≠ 0 := by
      by_contra hnone; push Not at hnone; exact hne (funext hnone)
    obtain ⟨y, hy, hxy⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos x
    have hyne : a y ≠ 0 := hxy ▸ hx
    obtain ⟨z₁, hz₁, haz₁⟩ : ∃ z₁ ∈ Ioo (0 : ℝ) (2 * Real.pi), a z₁ ≠ 0 := by
      rcases eq_or_lt_of_le hy.1 with rfl | hypos
      · obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
          (ha.continuousAt.eventually (isOpen_ne.mem_nhds hyne))
        refine ⟨min Real.pi (δ / 2), ⟨lt_min Real.pi_pos (half_pos hδ),
          (min_le_left _ _).trans_lt (by linarith [Real.pi_pos])⟩, hball ?_⟩
        rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg
          (le_min Real.pi_pos.le (half_pos hδ).le)]
        exact (min_le_right _ _).trans_lt (half_lt_self hδ)
      · exact ⟨y, ⟨hypos, hy.2⟩, hyne⟩
    let U : Set ℝ := {z | a z * a z ≠ 0} ∩ Ioo 0 (2 * Real.pi)
    have hUopen : IsOpen U := (isOpen_ne.preimage (ha.mul ha)).inter isOpen_Ioo
    have h0 : volume.restrict (Ioc 0 (2 * Real.pi) ∪ Ioc (2 * Real.pi) 0) U = 0 :=
      measure_mono_null (fun z hz ↦ hz.1) (ae_iff.1 hae)
    rw [Measure.restrict_apply hUopen.measurableSet,
      inter_eq_left.2 fun z hz ↦ Or.inl ⟨hz.2.1, hz.2.2.le⟩] at h0
    exact hUopen.measure_ne_zero volume ⟨z₁, mul_ne_zero haz₁ haz₁, hz₁⟩ h0

/-- First-order integration by parts in `periodicInnerProd`. -/
theorem periodicInnerProd_deriv_left {f g : ℝ → ℝ}
    (hf : Function.Periodic f (2 * Real.pi)) (hg : Function.Periodic g (2 * Real.pi))
    (hf1 : ContDiff ℝ 1 f) (hg1 : ContDiff ℝ 1 g) :
    periodicInnerProd (deriv f) g = -periodicInnerProd f (deriv g) := by
  simp only [periodicInnerProd_apply]
  have h := intervalIntegral_mul_deriv_periodic hf hg
    (fun z _ ↦ hf1.differentiable one_ne_zero z) (fun z _ ↦ hg1.differentiable one_ne_zero z)
    (hf1.continuous_deriv le_rfl).continuousOn (hg1.continuous_deriv le_rfl).continuousOn
  rw [show ∫ z in (0 : ℝ)..(2 * Real.pi), deriv f z * g z =
    -∫ z in (0 : ℝ)..(2 * Real.pi), f z * deriv g z by linarith]; ring

/-- Second-order symmetric integration by parts in `periodicInnerProd`. -/
theorem periodicInnerProd_iteratedDeriv2_left {f g : ℝ → ℝ}
    (hf : Function.Periodic f (2 * Real.pi)) (hg : Function.Periodic g (2 * Real.pi))
    (hf2 : ContDiff ℝ 2 f) (hg2 : ContDiff ℝ 2 g) :
    periodicInnerProd (iteratedDeriv 2 f) g = periodicInnerProd f (iteratedDeriv 2 g) := by
  simp only [periodicInnerProd_apply]
  rw [intervalIntegral_mul_iteratedDeriv2_periodic hf hg hf2 hg2]

/-- Third-order skew-symmetric integration by parts in `periodicInnerProd`. -/
theorem periodicInnerProd_iteratedDeriv3_left {f g : ℝ → ℝ}
    (hf : Function.Periodic f (2 * Real.pi)) (hg : Function.Periodic g (2 * Real.pi))
    (hf3 : ContDiff ℝ 3 f) (hg3 : ContDiff ℝ 3 g) :
    periodicInnerProd (iteratedDeriv 3 f) g = -periodicInnerProd f (iteratedDeriv 3 g) := by
  simp only [periodicInnerProd_apply]
  have h := intervalIntegral_mul_iteratedDeriv3_periodic hf hg hf3 hg3
  rw [show ∫ z in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 3 f z * g z =
    -∫ z in (0 : ℝ)..(2 * Real.pi), f z * iteratedDeriv 3 g z by linarith]; ring

/-- Fourth-order symmetric integration by parts in `periodicInnerProd`. -/
theorem periodicInnerProd_iteratedDeriv4_left {f g : ℝ → ℝ}
    (hf : Function.Periodic f (2 * Real.pi)) (hg : Function.Periodic g (2 * Real.pi))
    (hf4 : ContDiff ℝ 4 f) (hg4 : ContDiff ℝ 4 g) :
    periodicInnerProd (iteratedDeriv 4 f) g = periodicInnerProd f (iteratedDeriv 4 g) := by
  simp only [periodicInnerProd_apply]
  rw [intervalIntegral_mul_iteratedDeriv4_periodic hf hg hf4 hg4]

/-- Parametric derivative of the averaged periodic integral `(1/(2π)) ∫_0^{2π} G(k, z) dz`. -/
theorem hasDerivAt_avg_intervalIntegral {G : ℝ × ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    {k : ℝ} (hk : k ∈ I) (hG : ContDiffOn ℝ 1 G (I ×ˢ Set.univ)) {val : ℝ}
    (hval : val = (1 / (2 * Real.pi)) *
      ∫ z in (0 : ℝ)..(2 * Real.pi), fderiv ℝ G (k, z) (1, 0)) :
    HasDerivAt (fun k' ↦ (1 / (2 * Real.pi)) * ∫ z in (0 : ℝ)..(2 * Real.pi), G (k', z))
      val k := by
  obtain ⟨_, hd⟩ := TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn (hI.prod isOpen_univ) hG
    (fun p hp ↦ ⟨by simpa using hp.1 ▸ hk, Set.mem_univ _⟩)
  simpa [hval] using hd.const_mul (1 / (2 * Real.pi))

/-- `partialFst` version of `hasDerivAt_avg_intervalIntegral`. -/
theorem hasDerivAt_avg_intervalIntegral_partialFst {G : ℝ × ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    {k : ℝ} (hk : k ∈ I) (hG : ContDiffOn ℝ 1 G (I ×ˢ Set.univ)) {val : ℝ}
    (hval : val = (1 / (2 * Real.pi)) *
      ∫ z in (0 : ℝ)..(2 * Real.pi), partialFst G (k, z)) :
    HasDerivAt (fun k' ↦ (1 / (2 * Real.pi)) * ∫ z in (0 : ℝ)..(2 * Real.pi), G (k', z))
      val k := by
  refine hasDerivAt_avg_intervalIntegral hI hk hG ?_
  rw [hval]
  exact congrArg ((1 / (2 * Real.pi)) * ·) (intervalIntegral.integral_congr fun z _ ↦
    contDiffOn_partialFst_eq_fderiv hG (hI.prod isOpen_univ) le_rfl (p := (k, z))
      ⟨hk, Set.mem_univ z⟩)

/-- Builds `ContDiff ℝ 1 V` from pointwise `HasDerivAt V (V' y) y` and `Continuous V'`. -/
theorem contDiff_one_of_hasDerivAt {V V' : ℝ → ℝ}
    (hV : ∀ y, HasDerivAt V (V' y) y) (hV' : Continuous V') : ContDiff ℝ 1 V :=
  contDiff_one_iff_deriv.2 ⟨fun y ↦ (hV y).differentiableAt,
    by simpa [funext fun y ↦ (hV y).deriv] using hV'⟩

/-- Vertical slice `z ↦ F (k, z)` inherits `ContDiff ℝ n` from `ContDiffOn ℝ n F (I ×ˢ univ)`. -/
theorem contDiff_slice_fst {n : WithTop ℕ∞} {I : Set ℝ} {k : ℝ} (hk : k ∈ I)
    {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ n F (I ×ˢ Set.univ)) : ContDiff ℝ n fun z ↦ F (k, z) :=
  contDiffOn_univ.1 (hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    fun z _ ↦ ⟨hk, Set.mem_univ z⟩)

/-- Periodicity in `z` passes to the parameter derivative
`partialFst (Function.uncurry û) (k, z)`. -/
theorem partialFst_periodic_of_periodic {I : Set ℝ} (hI : IsOpen I) {k T : ℝ}
    (hk : k ∈ I) {û : ℝ → ℝ → ℝ} (hper : ∀ k' ∈ I, Function.Periodic (û k') T) :
    Function.Periodic (fun z ↦ partialFst (Function.uncurry û) (k, z)) T := fun z ↦ by
  have hev : (fun k' ↦ û k' (z + T)) =ᶠ[𝓝 k] fun k' ↦ û k' z := by
    filter_upwards [hI.mem_nhds hk] with k' hk'; exact hper k' hk' z
  exact hev.deriv_eq

/-- Periodicity in `z` passes to all higher parameter derivatives `partialFst^[m]`. -/
theorem partialFst_iterate_periodic_of_periodic {I : Set ℝ} (hI : IsOpen I) {T : ℝ}
    {û : ℝ → ℝ → ℝ} (hper : ∀ k' ∈ I, Function.Periodic (û k') T) :
    ∀ m : ℕ, ∀ {k : ℝ}, k ∈ I →
      Function.Periodic (fun z ↦ partialFst^[m] (Function.uncurry û) (k, z)) T
  | 0, k, hk => hper k hk
  | m + 1, k, hk => fun z ↦ by
    have hev : (fun k' ↦ partialFst^[m] (Function.uncurry û) (k', z + T)) =ᶠ[𝓝 k]
        fun k' ↦ partialFst^[m] (Function.uncurry û) (k', z) := by
      filter_upwards [hI.mem_nhds hk] with k' hk'
      exact partialFst_iterate_periodic_of_periodic hI hper m hk' z
    rw [Function.iterate_succ_apply']; exact hev.deriv_eq

/-- Commutes `partialFst` with `partialSnd^[m]` for `C^(m + 1)` planar functions on
`I ×ˢ univ`. -/
theorem partialFst_partialSnd_iterate_eq {I : Set ℝ} (hI : IsOpen I) {F : ℝ × ℝ → ℝ} :
    ∀ m : ℕ, ContDiffOn ℝ (m + 1 : ℕ) F (I ×ˢ Set.univ) → ∀ {k z : ℝ}, k ∈ I →
      partialFst (partialSnd^[m] F) (k, z) = iteratedDeriv m (fun z' ↦ partialFst F (k, z')) z
  | 0, _, _, _, _ => by simp
  | m + 1, hF, k, z, hk => by
    have hΩ : IsOpen (I ×ˢ (Set.univ : Set ℝ)) := hI.prod isOpen_univ
    have hSnd : ContDiffOn ℝ (m + 1 : ℕ) (partialSnd F) (I ×ˢ Set.univ) :=
      contDiffOn_partialSnd hF hΩ
    have hF2 : ContDiffOn ℝ 2 F (I ×ˢ Set.univ) :=
      hF.of_le (by exact_mod_cast (by omega : 2 ≤ m + 1 + 1))
    rw [Function.iterate_succ_apply, partialFst_partialSnd_iterate_eq hI m hSnd hk,
      iteratedDeriv_succ']
    refine congrArg (iteratedDeriv m · z) (funext fun z' ↦ ?_)
    rw [partialFst_partialSnd_eq_partialSnd_partialFst hΩ hF2 ⟨hk, Set.mem_univ z'⟩,
      partialSnd_def]

end PeriodicCalculus

/-! ### 2. Fourth-Order GNLS Standing-Wave Reduction `(1.22)`–`(1.23)` and `(2.1)`–`(2.5)` -/

section GNLS4Reduction

/-- Residual of the time-dependent fourth-order GNLS PDE `(1.22)` / `(2.1)`. -/
noncomputable def gnlsTimeDependentPDE (β₂ β₄ γ : ℝ) (Ψ : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  deriv (fun s ↦ Ψ x s) t -
    (Complex.I * (γ : ℂ) * ((‖Ψ x t‖ ^ 2 : ℝ) : ℂ) * Ψ x t -
      (1 / 2 : ℂ) * Complex.I * (β₂ : ℂ) * iteratedDeriv 2 (fun y ↦ Ψ y t) x +
      Complex.I * ((β₄ / 24 : ℝ) : ℂ) * iteratedDeriv 4 (fun y ↦ Ψ y t) x)

theorem gnlsTimeDependentPDE_def (β₂ β₄ γ : ℝ) (Ψ : ℝ → ℝ → ℂ) :
    gnlsTimeDependentPDE β₂ β₄ γ Ψ = fun x t ↦
      deriv (fun s ↦ Ψ x s) t -
        (Complex.I * (γ : ℂ) * ((‖Ψ x t‖ ^ 2 : ℝ) : ℂ) * Ψ x t -
          (1 / 2 : ℂ) * Complex.I * (β₂ : ℂ) * iteratedDeriv 2 (fun y ↦ Ψ y t) x +
          Complex.I * ((β₄ / 24 : ℝ) : ℂ) * iteratedDeriv 4 (fun y ↦ Ψ y t) x) := by rfl

@[simp] theorem gnlsTimeDependentPDE_apply (β₂ β₄ γ : ℝ) (Ψ : ℝ → ℝ → ℂ) (x t : ℝ) :
    gnlsTimeDependentPDE β₂ β₄ γ Ψ x t =
      deriv (fun s ↦ Ψ x s) t -
        (Complex.I * (γ : ℂ) * ((‖Ψ x t‖ : ℂ) ^ 2) * Ψ x t -
          2⁻¹ * Complex.I * (β₂ : ℂ) * iteratedDeriv 2 (fun y ↦ Ψ y t) x +
          Complex.I * ((β₄ : ℂ) / 24) * iteratedDeriv 4 (fun y ↦ Ψ y t) x) := by
  rw [gnlsTimeDependentPDE_def]
  simp only [one_div, Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_ofNat]

/-- Steady real standing-wave ODE residual `(2.2)`. -/
noncomputable def gnlsSteadyResidual (β₂ β₄ μ γ : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  (β₄ / 24 : ℝ) * iteratedDeriv 4 u x - (β₂ / 2 : ℝ) * iteratedDeriv 2 u x -
    μ * u x + γ * u x ^ 3

theorem gnlsSteadyResidual_def (β₂ β₄ μ γ : ℝ) (u : ℝ → ℝ) :
    gnlsSteadyResidual β₂ β₄ μ γ u = fun x ↦
      (β₄ / 24 : ℝ) * iteratedDeriv 4 u x - (β₂ / 2 : ℝ) * iteratedDeriv 2 u x -
        μ * u x + γ * u x ^ 3 := by rfl

@[simp] theorem gnlsSteadyResidual_apply (β₂ β₄ μ γ : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    gnlsSteadyResidual β₂ β₄ μ γ u x =
      β₄ / 24 * iteratedDeriv 4 u x - β₂ / 2 * iteratedDeriv 2 u x -
        μ * u x + γ * u x ^ 3 := by
  rw [gnlsSteadyResidual_def]

/-- Steady GNLS potential `V(u) = -12 (μ / β₄) u² + 6 (γ / β₄) u⁴` from `(1.23)`. -/
noncomputable def gnlsPotential (β₄ μ γ u : ℝ) : ℝ :=
  -12 * (μ / β₄) * u ^ 2 + 6 * (γ / β₄) * u ^ 4

theorem gnlsPotential_def (β₄ μ γ : ℝ) :
    gnlsPotential β₄ μ γ = fun u ↦ -12 * (μ / β₄) * u ^ 2 + 6 * (γ / β₄) * u ^ 4 := by rfl

@[simp] theorem gnlsPotential_apply (β₄ μ γ u : ℝ) :
    gnlsPotential β₄ μ γ u = -(12 * (μ * β₄⁻¹) * u ^ 2) + 6 * (γ * β₄⁻¹) * u ^ 4 := by
  rw [gnlsPotential_def]; simp only [div_eq_mul_inv, neg_mul]

/-- Derivative of `gnlsPotential β₄ μ γ` is `-24 (μ / β₄) u + 24 (γ / β₄) u³`. -/
theorem hasDerivAt_gnlsPotential (β₄ μ γ u : ℝ) :
    HasDerivAt (gnlsPotential β₄ μ γ) (-24 * (μ / β₄) * u + 24 * (γ / β₄) * u ^ 3) u := by
  have h := ((hasDerivAt_pow 2 u).const_mul (-12 * (μ / β₄))).add
    ((hasDerivAt_pow 4 u).const_mul (6 * (γ / β₄)))
  refine h.congr_deriv ?_; ring

private lemma iteratedDeriv_ofReal_mul_const (u : ℝ → ℝ) (c : ℂ) :
    ∀ (n : ℕ) {x : ℝ}, ContDiffAt ℝ n u x →
      iteratedDeriv n (fun y ↦ (u y : ℂ) * c) x = ((iteratedDeriv n u x : ℝ) : ℂ) * c
  | 0, _, _ => by simp
  | n + 1, x, hu => by
    have hfun : (fun y ↦ iteratedDeriv n (fun w ↦ (u w : ℂ) * c) y) =ᶠ[𝓝 x]
        fun y ↦ ((iteratedDeriv n u y : ℝ) : ℂ) * c :=
      (hu.of_le (by exact_mod_cast Nat.le_succ n)).eventually (by simp) |>.mono fun y hy ↦
        iteratedDeriv_ofReal_mul_const u c n hy
    have hd := hasDerivAt_iteratedDeriv_of_lt hu (Nat.lt_succ_self n)
    have hcd := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hd).mul_const c
    rw [iteratedDeriv_succ, hfun.deriv_eq]; exact hcd.deriv

/-- Standing-wave reduction `(2.1)` ↔ `(2.2)`: `Ψ(x, t) = u(x) exp(i μ t)` solves the
time-dependent GNLS4 PDE iff `u` solves the steady ODE `(2.2)`. -/
theorem gnlsStandingWave_iff {β₂ β₄ μ γ x t : ℝ} {u : ℝ → ℝ} {Ψ : ℝ → ℝ → ℂ}
    (hu : ContDiffAt ℝ 4 u x)
    (hΨ : ∀ y s, Ψ y s = (u y : ℂ) * Complex.exp (Complex.I * (μ : ℂ) * (s : ℂ))) :
    gnlsTimeDependentPDE β₂ β₄ γ Ψ x t = 0 ↔ gnlsSteadyResidual β₂ β₄ μ γ u x = 0 := by
  have hΨ' : Ψ = fun (y s : ℝ) ↦ (u y : ℂ) * Complex.exp (Complex.I * (μ : ℂ) * (s : ℂ)) :=
    funext fun y ↦ funext fun s ↦ hΨ y s
  subst hΨ'
  have ht : HasDerivAt (fun s : ℝ ↦ (u x : ℂ) * Complex.exp (Complex.I * (μ : ℂ) * (s : ℂ)))
      ((u x : ℂ) * (Complex.I * (μ : ℂ) * Complex.exp (Complex.I * (μ : ℂ) * (t : ℂ)))) t := by
    have harg : HasDerivAt (fun s : ℝ ↦ Complex.I * (μ : ℂ) * (s : ℂ))
        (Complex.I * (μ : ℂ)) t := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).const_mul
        (Complex.I * (μ : ℂ))
    simpa [mul_comm] using harg.cexp.const_mul (u x : ℂ)
  have hd2 := iteratedDeriv_ofReal_mul_const u (Complex.exp (Complex.I * (μ : ℂ) * (t : ℂ))) 2
    (hu.of_le (by norm_num))
  have hd4 := iteratedDeriv_ofReal_mul_const u (Complex.exp (Complex.I * (μ : ℂ) * (t : ℂ))) 4 hu
  have hnorm : ‖(u x : ℂ) * Complex.exp (Complex.I * (μ : ℂ) * (t : ℂ))‖ ^ 2 = u x ^ 2 := by
    have hexp : ‖Complex.exp (Complex.I * (μ : ℂ) * (t : ℂ))‖ = 1 := by
      rw [show Complex.I * (μ : ℂ) * (t : ℂ) = ((μ * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, hexp, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hpde : gnlsTimeDependentPDE β₂ β₄ γ
      (fun (y s : ℝ) ↦ (u y : ℂ) * Complex.exp (Complex.I * (μ : ℂ) * (s : ℂ))) x t =
      -Complex.I * Complex.exp (Complex.I * (μ : ℂ) * (t : ℂ)) *
        (gnlsSteadyResidual β₂ β₄ μ γ u x : ℂ) := by
    rw [gnlsTimeDependentPDE_def, gnlsSteadyResidual_def]; dsimp only
    rw [ht.deriv, hd2, hd4, hnorm]; push_cast; ring
  have hne1 : (-Complex.I : ℂ) ≠ 0 := neg_ne_zero.2 Complex.I_ne_zero
  have hne2 : Complex.exp (Complex.I * (μ : ℂ) * (t : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  rw [hpde, mul_eq_zero, or_iff_right (mul_ne_zero hne1 hne2), Complex.ofReal_eq_zero]

/-- Equivalence between steady GNLS4 `(2.2)` and `fourthOrderResidual` `(1.23)` when `β₄ ≠ 0`. -/
theorem gnlsSteadyResidual_eq_zero_iff_fourthOrderResidual {β₂ β₄ μ γ : ℝ} (hβ₄ : β₄ ≠ 0)
    (u : ℝ → ℝ) (x : ℝ) :
    gnlsSteadyResidual β₂ β₄ μ γ u x = 0 ↔
      fourthOrderResidual (-12 * β₂ / β₄)
        (fun v ↦ -24 * (μ / β₄) * v + 24 * (γ / β₄) * v ^ 3) u x = 0 := by
  have hid : gnlsSteadyResidual β₂ β₄ μ γ u x = (β₄ / 24) *
      fourthOrderResidual (-12 * β₂ / β₄)
        (fun v ↦ -24 * (μ / β₄) * v + 24 * (γ / β₄) * v ^ 3) u x := by
    rw [gnlsSteadyResidual_def, fourthOrderResidual_def]; field_simp; ring
  rw [hid, mul_eq_zero, or_iff_right (div_ne_zero hβ₄ (by norm_num))]

/-- Rescaling `(2.2)` at `β₄ = -1, μ = γ = 1` via `x = 24 ^ (-(1/4 : ℝ)) * y` to the cubic
Swift–Hohenberg equation `(2.3)` with `σ = β₂ √6`. -/
theorem gnls_rescaling_cubic_SH {β₂ y : ℝ} {u : ℝ → ℝ}
    (hu : ContDiffAt ℝ 4 u ((24 : ℝ) ^ (-(1 / 4 : ℝ)) * y)) :
    fourthOrderResidual (β₂ * Real.sqrt 6) (fun v ↦ v - v ^ 3)
        (fun t ↦ u ((24 : ℝ) ^ (-(1 / 4 : ℝ)) * t)) y =
      -gnlsSteadyResidual β₂ (-1) 1 1 u ((24 : ℝ) ^ (-(1 / 4 : ℝ)) * y) := by
  set c : ℝ := (24 : ℝ) ^ (-(1 / 4 : ℝ))
  have hc4 : c ^ 4 = 1 / 24 := by
    change ((24 : ℝ) ^ (-(1 / 4 : ℝ))) ^ (4 : ℕ) = 1 / 24
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hc2 : Real.sqrt 6 * c ^ 2 = 1 / 2 := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num), ← pow_mul, show 2 * 2 = 4 from by rfl, hc4]
    norm_num
  have hd2 := iteratedDeriv_comp_mul_at c 2 (hu.of_le (by norm_num))
  have hd4 := iteratedDeriv_comp_mul_at c 4 hu
  rw [fourthOrderResidual_def, hd4, hd2, gnlsSteadyResidual_def]
  linear_combination (iteratedDeriv 4 u (c * y)) * hc4 +
    β₂ * (iteratedDeriv 2 u (c * y)) * hc2

/-- Equivalence form of the cubic Swift–Hohenberg rescaling `(2.3)`. -/
theorem gnls_rescaling_cubic_SH_iff {β₂ y : ℝ} {u : ℝ → ℝ}
    (hu : ContDiffAt ℝ 4 u ((24 : ℝ) ^ (-(1 / 4 : ℝ)) * y)) :
    fourthOrderResidual (β₂ * Real.sqrt 6) (fun v ↦ v - v ^ 3)
        (fun t ↦ u ((24 : ℝ) ^ (-(1 / 4 : ℝ)) * t)) y = 0 ↔
      gnlsSteadyResidual β₂ (-1) 1 1 u ((24 : ℝ) ^ (-(1 / 4 : ℝ)) * y) = 0 := by
  rw [gnls_rescaling_cubic_SH hu, neg_eq_zero]

/-- Positive real root characterization `(2.5)`: for `0 < k`, `k⁴ - k² - 2 = 0 ↔ k = √2`. -/
theorem cubicSH_charEq_pos_iff {k : ℝ} (hk : 0 < k) :
    k ^ 4 - k ^ 2 - 2 = 0 ↔ k = Real.sqrt 2 := by
  have hfac : k ^ 4 - k ^ 2 - 2 = (k ^ 2 - 2) * (k ^ 2 + 1) := by ring
  have hpos : k ^ 2 + 1 ≠ 0 := by positivity
  rw [hfac, mul_eq_zero, or_iff_left hpos, sub_eq_zero]
  exact ⟨fun h ↦ by rw [← Real.sqrt_sq hk.le, h], fun h ↦ by rw [h, Real.sq_sqrt (by norm_num)]⟩

/-- Linearized normal mode evaluation at `u = ±1` (`V''(±1) = -2`) yielding `k⁴ - k² - 2`. -/
theorem cubicSH_linearized_cos (k x : ℝ) :
    fourthOrderResidual 1 (fun v ↦ -2 * v) (fun t ↦ Real.cos (k * t)) x =
      (k ^ 4 - k ^ 2 - 2) * Real.cos (k * x) := by
  have hd2 := iteratedDeriv_comp_mul_at k 2 (x := x) Real.contDiff_cos.contDiffAt
  have hd4 := iteratedDeriv_comp_mul_at k 4 (x := x) Real.contDiff_cos.contDiffAt
  have hc2 : ∀ z, iteratedDeriv 2 Real.cos z = -Real.cos z := fun z ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv Real.cos = fun w ↦ -Real.sin w from
      funext fun _ ↦ Real.deriv_cos]
    exact (Real.hasDerivAt_sin z).neg.deriv
  have hc4 : iteratedDeriv 4 Real.cos (k * x) = Real.cos (k * x) := by
    rw [iteratedDeriv_four_eq Real.cos, show iteratedDeriv 2 Real.cos = fun w ↦ -Real.cos w from
      funext hc2, iteratedDeriv_succ, iteratedDeriv_one]
    have h1 : deriv (fun w ↦ -Real.cos w) = Real.sin := funext fun w ↦ by simp
    rw [h1, Real.deriv_sin]
  rw [fourthOrderResidual_def, hd4, hd2, hc4, hc2]; ring

end GNLS4Reduction

/-! ### 3. Rescaled Periodic Orbits, Action, Averaged Lagrangian, and Lemma 3.1 -/

section PeriodicOrbitsAndLemma31

/-- Rescaled fourth-order ODE residual `(3.2)`: `k⁴ û_{zzzz} + σ k² û_{zz} + V'(û)`. -/
noncomputable def rescaledFourthOrderResidual (σ : ℝ) (V' : ℝ → ℝ) (k : ℝ)
    (û : ℝ → ℝ) (z : ℝ) : ℝ :=
  k ^ 4 * iteratedDeriv 4 û z + σ * k ^ 2 * iteratedDeriv 2 û z + V' (û z)

theorem rescaledFourthOrderResidual_def (σ : ℝ) (V' : ℝ → ℝ) (k : ℝ) (û : ℝ → ℝ) :
    rescaledFourthOrderResidual σ V' k û = fun z ↦
      k ^ 4 * iteratedDeriv 4 û z + σ * k ^ 2 * iteratedDeriv 2 û z + V' (û z) := by rfl

@[simp] theorem rescaledFourthOrderResidual_apply (σ : ℝ) (V' : ℝ → ℝ) (k : ℝ)
    (û : ℝ → ℝ) (z : ℝ) :
    rescaledFourthOrderResidual σ V' k û z =
      k ^ 4 * iteratedDeriv 4 û z + σ * k ^ 2 * iteratedDeriv 2 û z + V' (û z) := by rfl

/-- Evaluates `fourthOrderResidual` on `x ↦ û (k * x)` in terms of
`rescaledFourthOrderResidual`. -/
theorem fourthOrderResidual_comp_mul (σ : ℝ) (V' : ℝ → ℝ) (k : ℝ) {û : ℝ → ℝ} {x : ℝ}
    (hû : ContDiffAt ℝ 4 û (k * x)) :
    fourthOrderResidual σ V' (fun y ↦ û (k * y)) x =
      rescaledFourthOrderResidual σ V' k û (k * x) := by
  have hd2 := iteratedDeriv_comp_mul_at k 2 (hû.of_le (by norm_num))
  have hd4 := iteratedDeriv_comp_mul_at k 4 hû
  rw [fourthOrderResidual_def, rescaledFourthOrderResidual_def, hd4, hd2]; ring

/-- For `k ≠ 0`, `û` solves `(3.2)` at `z` iff `x ↦ û (k * x)` solves `(1.1)` at `z / k`. -/
theorem rescaledFourthOrderResidual_eq_zero_iff {σ : ℝ} {V' : ℝ → ℝ} {k : ℝ} (hk : k ≠ 0)
    {û : ℝ → ℝ} {z : ℝ} (hû : ContDiffAt ℝ 4 û z) :
    rescaledFourthOrderResidual σ V' k û z = 0 ↔
      fourthOrderResidual σ V' (fun x ↦ û (k * x)) (z / k) = 0 := by
  have hkz : k * (z / k) = z := mul_div_cancel₀ z hk
  rw [fourthOrderResidual_comp_mul σ V' k (hkz.symm ▸ hû), hkz]

/-- Rescaled spatial Hamiltonian `(3.2b)` / `(3.7)`:
`k⁴ û_z û_{zzz} - (1/2) k⁴ û_{zz}² + (1/2) σ k² û_z² + V(û)`. -/
noncomputable def periodicHamiltonian (σ : ℝ) (V : ℝ → ℝ) (k : ℝ) (û : ℝ → ℝ) (z : ℝ) : ℝ :=
  k ^ 4 * deriv û z * iteratedDeriv 3 û z - (1 / 2 : ℝ) * k ^ 4 * iteratedDeriv 2 û z ^ 2 +
    (1 / 2 : ℝ) * σ * k ^ 2 * deriv û z ^ 2 + V (û z)

theorem periodicHamiltonian_def (σ : ℝ) (V : ℝ → ℝ) (k : ℝ) (û : ℝ → ℝ) :
    periodicHamiltonian σ V k û = fun z ↦
      k ^ 4 * deriv û z * iteratedDeriv 3 û z - (1 / 2 : ℝ) * k ^ 4 * iteratedDeriv 2 û z ^ 2 +
        (1 / 2 : ℝ) * σ * k ^ 2 * deriv û z ^ 2 + V (û z) := by rfl

@[simp] theorem periodicHamiltonian_apply (σ : ℝ) (V : ℝ → ℝ) (k : ℝ) (û : ℝ → ℝ) (z : ℝ) :
    periodicHamiltonian σ V k û z =
      k ^ 4 * deriv û z * iteratedDeriv 3 û z - 2⁻¹ * k ^ 4 * iteratedDeriv 2 û z ^ 2 +
        2⁻¹ * σ * k ^ 2 * deriv û z ^ 2 + V (û z) := by
  rw [periodicHamiltonian_def]; simp only [one_div]

/-- Evaluates `fourthOrderHamiltonian` on `x ↦ û (k * x)` as `periodicHamiltonian`. -/
theorem fourthOrderHamiltonian_comp_mul (σ : ℝ) (V : ℝ → ℝ) (k : ℝ) {û : ℝ → ℝ} {x : ℝ}
    (hû : ContDiffAt ℝ 3 û (k * x)) :
    fourthOrderHamiltonian σ V (fun y ↦ û (k * y)) x =
      periodicHamiltonian σ V k û (k * x) := by
  have hd1 := iteratedDeriv_comp_mul_at k 1 (hû.of_le (by norm_num))
  have hd2 := iteratedDeriv_comp_mul_at k 2 (hû.of_le (by norm_num))
  have hd3 := iteratedDeriv_comp_mul_at k 3 hû
  simp only [iteratedDeriv_one, pow_one] at hd1
  rw [fourthOrderHamiltonian_def, periodicHamiltonian_def, hd1, hd2, hd3]; ring

/-- Spatial derivative `dH/dz = û_z * rescaledFourthOrderResidual`. -/
theorem hasDerivAt_periodicHamiltonian {σ : ℝ} {V V' : ℝ → ℝ} {k : ℝ} {û : ℝ → ℝ} {z : ℝ}
    (hû : ContDiffAt ℝ 4 û z) (hV : HasDerivAt V (V' (û z)) (û z)) :
    HasDerivAt (periodicHamiltonian σ V k û)
      (deriv û z * rescaledFourthOrderResidual σ V' k û z) z := by
  have hd0 : HasDerivAt û (deriv û z) z := by
    simpa [iteratedDeriv_zero, iteratedDeriv_one] using
      hasDerivAt_iteratedDeriv_of_lt (k := 0) (n := 4) hû (by omega)
  have hd1 : HasDerivAt (deriv û) (iteratedDeriv 2 û z) z := by
    simpa [iteratedDeriv_one] using hasDerivAt_iteratedDeriv_of_lt (k := 1) (n := 4) hû (by omega)
  have hd2 := hasDerivAt_iteratedDeriv_of_lt (k := 2) (n := 4) hû (by omega)
  have hd3 := hasDerivAt_iteratedDeriv_of_lt (k := 3) (n := 4) hû (by omega)
  convert ((((hd1.const_mul (k ^ 4)).mul hd3).sub
    ((hd2.pow 2).const_mul ((1 / 2 : ℝ) * k ^ 4))).add
    ((hd1.pow 2).const_mul ((1 / 2 : ℝ) * σ * k ^ 2))).add (hV.comp z hd0) using 1
  · funext w; rw [periodicHamiltonian_def]
    dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Function.comp_apply]
  · rw [rescaledFourthOrderResidual_def]; ring

/-- Conservation of `periodicHamiltonian` in `z` along solutions of `(3.2)`. -/
theorem periodicHamiltonian_eq_of_rescaledResidual_eq_zero {σ : ℝ} {V V' : ℝ → ℝ} {k : ℝ}
    {û : ℝ → ℝ} {s : Set ℝ} (hs : IsPreconnected s) (hû : ∀ z ∈ s, ContDiffAt ℝ 4 û z)
    (hV : ∀ z ∈ s, HasDerivAt V (V' (û z)) (û z))
    (hres : ∀ z ∈ s, rescaledFourthOrderResidual σ V' k û z = 0) {z₀ z : ℝ}
    (hz₀ : z₀ ∈ s) (hz : z ∈ s) :
    periodicHamiltonian σ V k û z = periodicHamiltonian σ V k û z₀ := by
  have hd : ∀ w ∈ s, HasDerivWithinAt (periodicHamiltonian σ V k û) 0 s w := fun w hw ↦ by
    have h1 := (hasDerivAt_periodicHamiltonian (σ := σ) (k := k) (hû w hw)
      (hV w hw)).hasDerivWithinAt (s := s)
    rwa [hres w hw, mul_zero] at h1
  simpa [sub_eq_zero] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := periodicHamiltonian σ V k û) (f' := fun _ ↦ (0 : ℝ)) (C := 0) hd
    (fun _ _ ↦ by simp) (isPreconnected_iff_ordConnected.1 hs).convex hz₀ hz

/-- Averaged periodic Hamiltonian `(3.7)`:
`(1/(2π)) ∫₀^{2π} (-(3/2) k⁴ û_{zz}² + (1/2) σ k² û_z² + V(û)) dz`. -/
noncomputable def avgPeriodicHamiltonian (σ : ℝ) (V : ℝ → ℝ) (k : ℝ) (û : ℝ → ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ z in (0 : ℝ)..(2 * Real.pi),
    (-(3 / 2 : ℝ) * k ^ 4 * iteratedDeriv 2 û z ^ 2 +
      (1 / 2 : ℝ) * σ * k ^ 2 * deriv û z ^ 2 + V (û z))

theorem avgPeriodicHamiltonian_def (σ : ℝ) (V : ℝ → ℝ) (k : ℝ) :
    avgPeriodicHamiltonian σ V k = fun û ↦ (1 / (2 * Real.pi)) * ∫ z in (0 : ℝ)..(2 * Real.pi),
      (-(3 / 2 : ℝ) * k ^ 4 * iteratedDeriv 2 û z ^ 2 +
        (1 / 2 : ℝ) * σ * k ^ 2 * deriv û z ^ 2 + V (û z)) := by rfl

@[simp] theorem avgPeriodicHamiltonian_apply (σ : ℝ) (V : ℝ → ℝ) (k : ℝ) (û : ℝ → ℝ) :
    avgPeriodicHamiltonian σ V k û = Real.pi⁻¹ * 2⁻¹ * ∫ z in (0 : ℝ)..(2 * Real.pi),
      (-(3 / 2 * k ^ 4 * iteratedDeriv 2 û z ^ 2) +
        2⁻¹ * σ * k ^ 2 * deriv û z ^ 2 + V (û z)) := by
  rw [avgPeriodicHamiltonian_def]; simp only [one_div, mul_inv_rev, neg_mul]

private lemma intervalIntegral_deriv_mul_iteratedDeriv3 {û : ℝ → ℝ}
    (hper : Function.Periodic û (2 * Real.pi)) (hû : ContDiff ℝ 3 û) :
    ∫ z in (0 : ℝ)..(2 * Real.pi), deriv û z * iteratedDeriv 3 û z =
      -∫ z in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 2 û z ^ 2 := by
  have h1 : ContDiff ℝ 1 (deriv û) := by
    simpa [iteratedDeriv_one] using
      contDiff_iteratedDeriv_of_le (k := 1) (m := 1) (hû.of_le (by norm_num))
  have h := intervalIntegral_mul_iteratedDeriv_succ_periodic (k := 2)
    (by simpa [iteratedDeriv_one] using periodic_iteratedDeriv hper 1) hper h1 hû
  simpa [iteratedDeriv_succ, iteratedDeriv_one, sq] using h

/-- Averaging `periodicHamiltonian` over `[0, 2π]` yields `avgPeriodicHamiltonian` by IBP. -/
theorem avgPeriodicHamiltonian_eq_avg_periodicHamiltonian {σ : ℝ} {V : ℝ → ℝ} {k : ℝ}
    {û : ℝ → ℝ} (hper : Function.Periodic û (2 * Real.pi)) (hû : ContDiff ℝ 3 û)
    (hVc : Continuous (fun z ↦ V (û z))) :
    avgPeriodicHamiltonian σ V k û =
      (1 / (2 * Real.pi)) * ∫ z in (0 : ℝ)..(2 * Real.pi), periodicHamiltonian σ V k û z := by
  have h1c : Continuous (deriv û) := hû.continuous_deriv (by norm_num)
  have h2c : Continuous (iteratedDeriv 2 û) := hû.continuous_iteratedDeriv 2 (by norm_num)
  let tail : ℝ → ℝ := fun z ↦ -(1 / 2 : ℝ) * k ^ 4 * iteratedDeriv 2 û z ^ 2 +
    (1 / 2 : ℝ) * σ * k ^ 2 * deriv û z ^ 2 + V (û z)
  have htail : IntervalIntegrable tail volume 0 (2 * Real.pi) :=
    (((continuous_const.mul (h2c.pow 2)).add
      (continuous_const.mul (h1c.pow 2))).add hVc).intervalIntegrable _ _
  have hi2n : IntervalIntegrable (fun z ↦ -(k ^ 4 * iteratedDeriv 2 û z ^ 2))
      volume 0 (2 * Real.pi) := (continuous_const.mul (h2c.pow 2)).neg.intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun z ↦ k ^ 4 * (deriv û z * iteratedDeriv 3 û z))
      volume 0 (2 * Real.pi) :=
    (continuous_const.mul (h1c.mul (hû.continuous_iteratedDeriv 3 le_rfl))).intervalIntegrable _ _
  rw [avgPeriodicHamiltonian_def, periodicHamiltonian_def]; dsimp only
  rw [show (fun z ↦ -(3 / 2 : ℝ) * k ^ 4 * iteratedDeriv 2 û z ^ 2 +
        (1 / 2 : ℝ) * σ * k ^ 2 * deriv û z ^ 2 + V (û z)) =
      fun z ↦ -(k ^ 4 * iteratedDeriv 2 û z ^ 2) + tail z from
        funext fun z ↦ by dsimp [tail]; ring,
    show (fun z ↦ k ^ 4 * deriv û z * iteratedDeriv 3 û z -
        (1 / 2 : ℝ) * k ^ 4 * iteratedDeriv 2 û z ^ 2 +
        (1 / 2 : ℝ) * σ * k ^ 2 * deriv û z ^ 2 + V (û z)) =
      fun z ↦ k ^ 4 * (deriv û z * iteratedDeriv 3 û z) + tail z from
        funext fun z ↦ by dsimp [tail]; ring,
    intervalIntegral.integral_add hi2n htail, intervalIntegral.integral_add hi3 htail,
    intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral_deriv_mul_iteratedDeriv3 hper hû,
    mul_neg]

/-- On `2π`-periodic solutions of `(3.2)`, `avgPeriodicHamiltonian` equals `periodicHamiltonian`
at any point `z₀`. -/
theorem avgPeriodicHamiltonian_eq_periodicHamiltonian {σ : ℝ} {V V' : ℝ → ℝ} {k : ℝ}
    {û : ℝ → ℝ} (hper : Function.Periodic û (2 * Real.pi)) (hû : ContDiff ℝ 4 û)
    (hV : ∀ y, HasDerivAt V (V' y) y)
    (hres : ∀ z, rescaledFourthOrderResidual σ V' k û z = 0) (z₀ : ℝ) :
    avgPeriodicHamiltonian σ V k û = periodicHamiltonian σ V k û z₀ := by
  have hVc : Continuous (fun z ↦ V (û z)) :=
    (continuous_iff_continuousAt.2 fun y ↦ (hV y).continuousAt).comp hû.continuous
  rw [avgPeriodicHamiltonian_eq_avg_periodicHamiltonian hper (hû.of_le (by norm_num)) hVc]
  have hconst : ∀ z ∈ [[(0 : ℝ), 2 * Real.pi]],
      periodicHamiltonian σ V k û z = periodicHamiltonian σ V k û z₀ := fun z _ ↦
    periodicHamiltonian_eq_of_rescaledResidual_eq_zero isPreconnected_univ
      (fun w _ ↦ hû.contDiffAt) (fun w _ ↦ hV (û w)) (fun w _ ↦ hres w)
      (Set.mem_univ z₀) (Set.mem_univ z)
  rw [intervalIntegral.integral_congr hconst, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul]
  field_simp [Real.two_pi_pos.ne']

/-- Action `(3.5)` / `(A-1)` evaluated on a `2π`-periodic state:
`A(k) = (1/(2π)) ∫₀^{2π} (σ k û_z² - 2 k³ û_{zz}²) dz`. -/
noncomputable def periodicAction (σ k : ℝ) (û : ℝ → ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ z in (0 : ℝ)..(2 * Real.pi),
    (σ * k * deriv û z ^ 2 - 2 * k ^ 3 * iteratedDeriv 2 û z ^ 2)

theorem periodicAction_def (σ k : ℝ) :
    periodicAction σ k = fun û ↦ (1 / (2 * Real.pi)) * ∫ z in (0 : ℝ)..(2 * Real.pi),
      (σ * k * deriv û z ^ 2 - 2 * k ^ 3 * iteratedDeriv 2 û z ^ 2) := by rfl

@[simp] theorem periodicAction_apply (σ k : ℝ) (û : ℝ → ℝ) :
    periodicAction σ k û = Real.pi⁻¹ * 2⁻¹ * ∫ z in (0 : ℝ)..(2 * Real.pi),
      (σ * k * deriv û z ^ 2 - 2 * k ^ 3 * iteratedDeriv 2 û z ^ 2) := by
  rw [periodicAction_def, one_div, mul_inv_rev]

/-- Sign-reversal symmetry `û ↦ -û` of `periodicAction` for symmetric states. -/
theorem periodicAction_neg (σ k : ℝ) (û : ℝ → ℝ) :
    periodicAction σ k (-û) = periodicAction σ k û := by
  simp only [periodicAction_apply]
  exact congrArg (Real.pi⁻¹ * 2⁻¹ * ·) (intervalIntegral.integral_congr fun z _ ↦ by
    rw [deriv.neg, iteratedDeriv_neg 2 û z]; ring)

/-- Inner-product formula `(A-1')`: `A(k) = σ k ⟪û_z, û_z⟫ - 2 k³ ⟪û_{zz}, û_{zz}⟫`. -/
theorem periodicAction_eq_periodicInnerProd {σ k : ℝ} {û : ℝ → ℝ}
    (h1 : IntervalIntegrable (fun z ↦ deriv û z ^ 2) volume 0 (2 * Real.pi))
    (h2 : IntervalIntegrable (fun z ↦ iteratedDeriv 2 û z ^ 2) volume 0 (2 * Real.pi)) :
    periodicAction σ k û =
      σ * k * periodicInnerProd (deriv û) (deriv û) -
        2 * k ^ 3 * periodicInnerProd (iteratedDeriv 2 û) (iteratedDeriv 2 û) := by
  simp only [periodicAction_apply, periodicInnerProd_apply]
  rw [intervalIntegral.integral_sub (h1.const_mul _) (h2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  simp_rw [← sq]; ring

/-- Evaluating `ensembleAction` on the periodic ensemble `u(x, s) = û (k * x + s)` over
`s ∈ [0, 2π]` recovers `2π * periodicAction σ k û`. -/
theorem integral_ensembleAction_comp_affine_eq {σ k : ℝ} {û : ℝ → ℝ}
    (hper : Function.Periodic û (2 * Real.pi)) (hû : ContDiff ℝ 3 û) (x : ℝ) :
    ∫ s in (0 : ℝ)..(2 * Real.pi),
        ensembleAction σ (fun x' s' ↦ û (k * x' + s')) x s =
      2 * Real.pi * periodicAction σ k û := by
  have hx1 : ∀ s, deriv (fun x' ↦ û (k * x' + s)) x = k * deriv û (k * x + s) := fun s ↦ by
    simpa [iteratedDeriv_one, smul_eq_mul] using
      iteratedDeriv_comp_affine_at k s 1 (hû.of_le (by norm_num)).contDiffAt
  have hx2 : ∀ s', iteratedDeriv 2 (fun x' ↦ û (k * x' + s')) x =
      k ^ 2 * iteratedDeriv 2 û (k * x + s') := fun s' ↦ by
    simpa [smul_eq_mul] using
      iteratedDeriv_comp_affine_at k s' 2 (hû.of_le (by norm_num)).contDiffAt
  have hx3 : ∀ s, iteratedDeriv 3 (fun x' ↦ û (k * x' + s)) x =
      k ^ 3 * iteratedDeriv 3 û (k * x + s) := fun s ↦ by
    simpa [smul_eq_mul] using iteratedDeriv_comp_affine_at k s 3 hû.contDiffAt
  have hs0 : ∀ s, deriv (fun s' ↦ û (k * x + s')) s = deriv û (k * x + s) := fun s ↦ by
    rw [show (fun s' ↦ û (k * x + s')) = fun s' ↦ û (1 * s' + k * x) from
      funext fun s' ↦ by rw [one_mul, add_comm] ]
    simpa [iteratedDeriv_one, smul_eq_mul, add_comm] using
      iteratedDeriv_comp_affine_at 1 (k * x) 1 (hû.of_le (m := 1) (by norm_num)).contDiffAt
  have hs2 : ∀ s, deriv (fun s' ↦ iteratedDeriv 2 (fun x' ↦ û (k * x' + s')) x) s =
      k ^ 2 * iteratedDeriv 3 û (k * x + s) := fun s ↦ by
    simp_rw [hx2]
    have haff : HasDerivAt (fun s' ↦ k * x + s') 1 s := (hasDerivAt_id s).const_add (k * x)
    simpa only [Function.comp_def, mul_one] using
      ((hasDerivAt_iteratedDeriv_of_lt (k := 2) (n := 3) (hû.contDiffAt (x := k * x + s))
        (by omega)).comp s haff |>.const_mul (k ^ 2)).deriv
  have heq : (fun s ↦ ensembleAction σ (fun x' s' ↦ û (k * x' + s')) x s) =
      fun s ↦ 2 * k ^ 3 * (deriv û (k * x + s) * iteratedDeriv 3 û (k * x + s)) +
        σ * k * deriv û (k * x + s) ^ 2 := funext fun s ↦ by
    rw [ensembleAction_def, hx3, hs0, hx1, hs2]; ring
  rw [heq]
  let f : ℝ → ℝ := fun z ↦ 2 * k ^ 3 * (deriv û z * iteratedDeriv 3 û z) + σ * k * deriv û z ^ 2
  have hfper : Function.Periodic f (2 * Real.pi) := fun z ↦ by
    dsimp [f]
    have p1 := periodic_iteratedDeriv hper 1 z; rw [iteratedDeriv_one] at p1
    rw [p1, periodic_iteratedDeriv hper 3 z]
  have hshift : ∫ s in (0 : ℝ)..(2 * Real.pi), f (k * x + s) =
      ∫ z in (0 : ℝ)..(2 * Real.pi), f z := by
    rw [show (fun s ↦ f (k * x + s)) = fun s ↦ f (s + k * x) from
        funext fun s ↦ congrArg f (add_comm _ _),
      intervalIntegral.integral_comp_add_right]
    simpa [zero_add, add_comm] using hfper.intervalIntegral_add_eq (k * x) 0
  have h1c := hû.continuous_deriv (by norm_num)
  have hi1 := ((h1c.mul (hû.continuous_iteratedDeriv 3 le_rfl)).const_mul
    (2 * k ^ 3)).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
  have hi2 := ((h1c.pow 2).const_mul (σ * k)).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
  have hiA2 := (((hû.continuous_iteratedDeriv 2 (by norm_num)).pow 2).const_mul
    (2 * k ^ 3)).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
  dsimp only [Pi.mul_apply, Pi.pow_apply] at hi1 hi2 hiA2
  change ∫ s in (0 : ℝ)..(2 * Real.pi), f (k * x + s) = _
  rw [hshift]; dsimp [f]
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral_deriv_mul_iteratedDeriv3 hper hû,
    periodicAction_apply, intervalIntegral.integral_sub hi2 hiA2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  field_simp [Real.two_pi_pos.ne']; ring

/-- Averaged Lagrangian `(3.6)`:
`(1/(2π)) ∫₀^{2π} (k⁴ û_z û_{zzz} + (1/2) k⁴ û_{zz}² + (1/2) σ k² û_z² - V(û)) dz`. -/
noncomputable def avgPeriodicLagrangian (σ : ℝ) (V : ℝ → ℝ) (k : ℝ) (û : ℝ → ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ z in (0 : ℝ)..(2 * Real.pi),
    (k ^ 4 * deriv û z * iteratedDeriv 3 û z + (1 / 2 : ℝ) * k ^ 4 * iteratedDeriv 2 û z ^ 2 +
      (1 / 2 : ℝ) * σ * k ^ 2 * deriv û z ^ 2 - V (û z))

theorem avgPeriodicLagrangian_def (σ : ℝ) (V : ℝ → ℝ) (k : ℝ) :
    avgPeriodicLagrangian σ V k = fun û ↦ (1 / (2 * Real.pi)) * ∫ z in (0 : ℝ)..(2 * Real.pi),
      (k ^ 4 * deriv û z * iteratedDeriv 3 û z + (1 / 2 : ℝ) * k ^ 4 * iteratedDeriv 2 û z ^ 2 +
        (1 / 2 : ℝ) * σ * k ^ 2 * deriv û z ^ 2 - V (û z)) := by rfl

@[simp] theorem avgPeriodicLagrangian_apply (σ : ℝ) (V : ℝ → ℝ) (k : ℝ) (û : ℝ → ℝ) :
    avgPeriodicLagrangian σ V k û = Real.pi⁻¹ * 2⁻¹ * ∫ z in (0 : ℝ)..(2 * Real.pi),
      (k ^ 4 * deriv û z * iteratedDeriv 3 û z + 2⁻¹ * k ^ 4 * iteratedDeriv 2 û z ^ 2 +
        2⁻¹ * σ * k ^ 2 * deriv û z ^ 2 - V (û z)) := by
  rw [avgPeriodicLagrangian_def]; simp only [one_div, mul_inv_rev]

/-- Integration-by-parts reduction of `avgPeriodicLagrangian` eliminating `û_{zzz}`. -/
theorem avgPeriodicLagrangian_eq_ibp {σ : ℝ} {V : ℝ → ℝ} {k : ℝ} {û : ℝ → ℝ}
    (hper : Function.Periodic û (2 * Real.pi)) (hû : ContDiff ℝ 3 û)
    (hVc : Continuous (fun z ↦ V (û z))) :
    avgPeriodicLagrangian σ V k û = (1 / (2 * Real.pi)) * ∫ z in (0 : ℝ)..(2 * Real.pi),
      (-(1 / 2 : ℝ) * k ^ 4 * iteratedDeriv 2 û z ^ 2 +
        (1 / 2 : ℝ) * σ * k ^ 2 * deriv û z ^ 2 - V (û z)) := by
  have h1c : Continuous (deriv û) := hû.continuous_deriv (by norm_num)
  have h2c : Continuous (iteratedDeriv 2 û) := hû.continuous_iteratedDeriv 2 (by norm_num)
  let tail : ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * k ^ 4 * iteratedDeriv 2 û z ^ 2 +
    (1 / 2 : ℝ) * σ * k ^ 2 * deriv û z ^ 2 - V (û z)
  have htail : IntervalIntegrable tail volume 0 (2 * Real.pi) :=
    (((continuous_const.mul (h2c.pow 2)).add
      (continuous_const.mul (h1c.pow 2))).sub hVc).intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun z ↦ k ^ 4 * (deriv û z * iteratedDeriv 3 û z))
      volume 0 (2 * Real.pi) :=
    (continuous_const.mul (h1c.mul (hû.continuous_iteratedDeriv 3 le_rfl))).intervalIntegrable _ _
  have hi2n : IntervalIntegrable (fun z ↦ -(k ^ 4 * iteratedDeriv 2 û z ^ 2))
      volume 0 (2 * Real.pi) := (continuous_const.mul (h2c.pow 2)).neg.intervalIntegrable _ _
  rw [avgPeriodicLagrangian_def]; dsimp only
  rw [show (fun z ↦ k ^ 4 * deriv û z * iteratedDeriv 3 û z +
        (1 / 2 : ℝ) * k ^ 4 * iteratedDeriv 2 û z ^ 2 +
        (1 / 2 : ℝ) * σ * k ^ 2 * deriv û z ^ 2 - V (û z)) =
      fun z ↦ k ^ 4 * (deriv û z * iteratedDeriv 3 û z) + tail z from
        funext fun z ↦ by dsimp [tail]; ring,
    show (fun z ↦ -(1 / 2 : ℝ) * k ^ 4 * iteratedDeriv 2 û z ^ 2 +
        (1 / 2 : ℝ) * σ * k ^ 2 * deriv û z ^ 2 - V (û z)) =
      fun z ↦ -(k ^ 4 * iteratedDeriv 2 û z ^ 2) + tail z from
        funext fun z ↦ by dsimp [tail]; ring,
    intervalIntegral.integral_add hi3 htail, intervalIntegral.integral_add hi2n htail,
    intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral_deriv_mul_iteratedDeriv3 hper hû,
    mul_neg]

/-- Legendre-type identity `H̄ + L̄ = k * A` for any `2π`-periodic `C³` function. -/
theorem avgPeriodicHamiltonian_add_avgPeriodicLagrangian {σ : ℝ} {V : ℝ → ℝ} {k : ℝ}
    {û : ℝ → ℝ} (hper : Function.Periodic û (2 * Real.pi)) (hû : ContDiff ℝ 3 û)
    (hVc : Continuous (fun z ↦ V (û z))) :
    avgPeriodicHamiltonian σ V k û + avgPeriodicLagrangian σ V k û =
      k * periodicAction σ k û := by
  have h1c : Continuous (deriv û) := hû.continuous_deriv (by norm_num)
  have h2c : Continuous (iteratedDeriv 2 û) := hû.continuous_iteratedDeriv 2 (by norm_num)
  have hiH : IntervalIntegrable (fun z ↦ -(3 / 2 : ℝ) * k ^ 4 * iteratedDeriv 2 û z ^ 2 +
      (1 / 2 : ℝ) * σ * k ^ 2 * deriv û z ^ 2 + V (û z)) volume 0 (2 * Real.pi) :=
    (((continuous_const.mul (h2c.pow 2)).add
      (continuous_const.mul (h1c.pow 2))).add hVc).intervalIntegrable _ _
  have hiL : IntervalIntegrable (fun z ↦ -(1 / 2 : ℝ) * k ^ 4 * iteratedDeriv 2 û z ^ 2 +
      (1 / 2 : ℝ) * σ * k ^ 2 * deriv û z ^ 2 - V (û z)) volume 0 (2 * Real.pi) :=
    (((continuous_const.mul (h2c.pow 2)).add
      (continuous_const.mul (h1c.pow 2))).sub hVc).intervalIntegrable _ _
  rw [avgPeriodicLagrangian_eq_ibp hper hû hVc, avgPeriodicHamiltonian_def, periodicAction_def]
  dsimp only
  rw [← mul_add, ← intervalIntegral.integral_add hiH hiL,
    show (fun z ↦ (-(3 / 2 : ℝ) * k ^ 4 * iteratedDeriv 2 û z ^ 2 +
        (1 / 2 : ℝ) * σ * k ^ 2 * deriv û z ^ 2 + V (û z)) +
      (-(1 / 2 : ℝ) * k ^ 4 * iteratedDeriv 2 û z ^ 2 +
        (1 / 2 : ℝ) * σ * k ^ 2 * deriv û z ^ 2 - V (û z))) =
      fun z ↦ k * (σ * k * deriv û z ^ 2 - 2 * k ^ 3 * iteratedDeriv 2 û z ^ 2) from
        funext fun z ↦ by ring,
    intervalIntegral.integral_const_mul]
  ring

private lemma contDiffOn_jets3 {I : Set ℝ} (hI : IsOpen I) {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 3 F (I ×ˢ Set.univ)) :
    ContDiffOn ℝ 2 (partialSnd F) (I ×ˢ Set.univ) ∧
      ContDiffOn ℝ 1 (partialSnd^[2] F) (I ×ˢ Set.univ) :=
  ⟨contDiffOn_partialSnd_iterate (n := 2) (m := 3) 1 (hI.prod isOpen_univ) hF (by norm_num),
    contDiffOn_partialSnd_iterate (n := 1) (m := 3) 2 (hI.prod isOpen_univ) hF (by norm_num)⟩

private lemma hasDerivAt_action_aux {σ : ℝ} {û : ℝ → ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hu : ContDiffOn ℝ 3 (Function.uncurry û) (I ×ˢ Set.univ)) {k : ℝ} (hk : k ∈ I) :
    HasDerivAt (fun k' ↦ periodicAction σ k' (û k'))
      ((1 / (2 * Real.pi)) * ∫ z in (0 : ℝ)..(2 * Real.pi),
        (σ * partialSnd (Function.uncurry û) (k, z) ^ 2 +
          2 * σ * k * partialSnd (Function.uncurry û) (k, z) *
            partialFst (partialSnd (Function.uncurry û)) (k, z) -
          6 * k ^ 2 * partialSnd^[2] (Function.uncurry û) (k, z) ^ 2 -
          4 * k ^ 3 * partialSnd^[2] (Function.uncurry û) (k, z) *
            partialFst (partialSnd^[2] (Function.uncurry û)) (k, z))) k := by
  let Ω := I ×ˢ (Set.univ : Set ℝ)
  have hΩ : IsOpen Ω := hI.prod isOpen_univ
  let F := Function.uncurry û
  obtain ⟨huz, huzz⟩ := contDiffOn_jets3 hI hu
  let G : ℝ × ℝ → ℝ := fun p ↦ σ * p.1 * partialSnd F p ^ 2 - 2 * p.1 ^ 3 * partialSnd^[2] F p ^ 2
  have hG : ContDiffOn ℝ 1 G Ω :=
    (((contDiffOn_const.mul contDiffOn_fst).mul ((huz.of_le (by norm_num)).pow 2)).sub
      ((contDiffOn_const.mul (contDiffOn_fst.pow 3)).mul (huzz.pow 2)))
  have hGeq : (fun k' ↦ periodicAction σ k' (û k')) =
      fun k' ↦ (1 / (2 * Real.pi)) * ∫ z in (0 : ℝ)..(2 * Real.pi), G (k', z) :=
    funext fun k' ↦ by
      rw [periodicAction_def]; dsimp only
      refine congrArg ((1 / (2 * Real.pi)) * ·) (intervalIntegral.integral_congr fun z _ ↦ ?_)
      have e1 := partialSnd_iterate_uncurry û 1 k' z
      simp only [Function.iterate_one, iteratedDeriv_one] at e1
      rw [← e1, ← partialSnd_iterate_uncurry û 2 k' z]
  rw [hGeq]
  refine hasDerivAt_avg_intervalIntegral_partialFst hI hk hG ?_
  refine congrArg ((1 / (2 * Real.pi)) * ·) (intervalIntegral.integral_congr fun z _ ↦ ?_)
  have hkz : (k, z) ∈ Ω := ⟨hk, Set.mem_univ z⟩
  have hdf1 := (contDiffOn_differentiableAt_fst huz hΩ (by norm_num) hkz).hasDerivAt
  have hdf2 := (contDiffOn_differentiableAt_fst huzz hΩ le_rfl hkz).hasDerivAt
  have hd : HasDerivAt (fun x ↦ G (x, z))
      (σ * partialSnd F (k, z) ^ 2 +
        2 * σ * k * partialSnd F (k, z) * partialFst (partialSnd F) (k, z) -
        6 * k ^ 2 * partialSnd^[2] F (k, z) ^ 2 -
        4 * k ^ 3 * partialSnd^[2] F (k, z) * partialFst (partialSnd^[2] F) (k, z)) k := by
    have h1 := ((hasDerivAt_id k).const_mul σ).fun_mul (hdf1.fun_pow 2)
    have h2 := (((hasDerivAt_id k).fun_pow 3).const_mul (2 : ℝ)).fun_mul (hdf2.fun_pow 2)
    refine (h1.fun_sub h2).congr_deriv ?_; simp only [partialFst_def, id_eq]; ring
  change _ = partialFst G (k, z)
  rw [partialFst_def G (k, z), hd.deriv]

private lemma ibp_rescaledODE_variation {σ : ℝ} {V' : ℝ → ℝ} {k : ℝ} {û : ℝ → ℝ → ℝ}
    {I : Set ℝ} (hI : IsOpen I) (hk : k ∈ I)
    (hu : ContDiffOn ℝ 4 (Function.uncurry û) (I ×ˢ Set.univ)) (hV' : Continuous V')
    (hper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi))
    (hres : ∀ z, rescaledFourthOrderResidual σ V' k (û k) z = 0) :
    ∫ z in (0 : ℝ)..(2 * Real.pi),
      (k ^ 4 * iteratedDeriv 2 (û k) z *
          iteratedDeriv 2 (fun w ↦ partialFst (Function.uncurry û) (k, w)) z -
        σ * k ^ 2 * deriv (û k) z * deriv (fun w ↦ partialFst (Function.uncurry û) (k, w)) z +
        V' (û k z) * partialFst (Function.uncurry û) (k, z)) = 0 := by
  let Ω := I ×ˢ (Set.univ : Set ℝ)
  have hΩ : IsOpen Ω := hI.prod isOpen_univ
  let F := Function.uncurry û
  have hslice : ContDiff ℝ 4 (û k) := contDiff_slice_fst hk hu
  have huk : ContDiff ℝ 2 (fun z ↦ partialFst F (k, z)) :=
    contDiff_slice_fst hk (contDiffOn_partialFst_iterate (n := 2) (m := 4) 1 hΩ hu (by norm_num))
  have huk_per := partialFst_periodic_of_periodic hI hk hper
  have hibp2 : ∫ z in (0 : ℝ)..(2 * Real.pi),
      iteratedDeriv 2 (û k) z * iteratedDeriv 2 (fun w ↦ partialFst F (k, w)) z =
      ∫ z in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 4 (û k) z * partialFst F (k, z) := by
    have h := intervalIntegral_mul_iteratedDeriv2_periodic
      (periodic_iteratedDeriv (hper k hk) 2) huk_per
      (contDiff_iteratedDeriv_of_le (k := 2) (m := 2) hslice) huk
    rwa [← iteratedDeriv_four_eq (û k)] at h
  have hibp1 : ∫ z in (0 : ℝ)..(2 * Real.pi),
      deriv (û k) z * deriv (fun w ↦ partialFst F (k, w)) z =
      -∫ z in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 2 (û k) z * partialFst F (k, z) := by
    have h1 := contDiff_iteratedDeriv_of_le (k := 1) (m := 2) (hslice.of_le (by norm_num))
    have h := intervalIntegral_mul_deriv_periodic
      (by simpa [iteratedDeriv_one] using periodic_iteratedDeriv (hper k hk) 1) huk_per
      (fun z _ ↦ (by simpa [iteratedDeriv_one] using h1.differentiable (by norm_num) z))
      (fun z _ ↦ huk.differentiable (by norm_num) z)
      (by simpa [iteratedDeriv_one] using (h1.continuous_deriv (by norm_num)).continuousOn)
      (huk.continuous_deriv (by norm_num)).continuousOn
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using h
  have hcontE1 : Continuous fun z ↦
      k ^ 4 * iteratedDeriv 2 (û k) z * iteratedDeriv 2 (fun w ↦ partialFst F (k, w)) z :=
    (continuous_const.mul (hslice.continuous_iteratedDeriv 2 (by norm_num))).mul
      (huk.continuous_iteratedDeriv 2 le_rfl)
  have hcontE2 : Continuous fun z ↦
      σ * k ^ 2 * deriv (û k) z * deriv (fun w ↦ partialFst F (k, w)) z :=
    (continuous_const.mul (hslice.continuous_deriv (by norm_num))).mul
      (huk.continuous_deriv (by norm_num))
  have hcontE12 : Continuous fun z ↦
      k ^ 4 * iteratedDeriv 2 (û k) z * iteratedDeriv 2 (fun w ↦ partialFst F (k, w)) z -
        σ * k ^ 2 * deriv (û k) z * deriv (fun w ↦ partialFst F (k, w)) z :=
    hcontE1.sub hcontE2
  have hcontE3 : Continuous fun z ↦ V' (û k z) * partialFst F (k, z) :=
    (hV'.comp hslice.continuous).mul huk.continuous
  rw [intervalIntegral.integral_add (hcontE12.intervalIntegrable 0 (2 * Real.pi))
      (hcontE3.intervalIntegrable 0 (2 * Real.pi)),
    intervalIntegral.integral_sub (hcontE1.intervalIntegrable 0 (2 * Real.pi))
      (hcontE2.intervalIntegrable 0 (2 * Real.pi))]
  simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
  rw [hibp2, hibp1]; simp_rw [mul_neg, sub_neg_eq_add]; rw [← mul_assoc σ (k ^ 2)]
  have hi4 := (((hslice.continuous_iteratedDeriv 4 le_rfl).mul huk.continuous).const_mul
    (k ^ 4)).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
  have hi2 := (((hslice.continuous_iteratedDeriv 2 (by norm_num)).mul
    huk.continuous).const_mul (σ * k ^ 2)).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
  dsimp only [Pi.mul_apply] at hi4 hi2
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hi4 hi2,
    ← intervalIntegral.integral_add (hi4.add hi2) (hcontE3.intervalIntegrable 0 (2 * Real.pi))]
  trans ∫ _ in (0 : ℝ)..(2 * Real.pi), (0 : ℝ)
  · refine intervalIntegral.integral_congr fun z _ ↦ ?_
    have hz := hres z; rw [rescaledFourthOrderResidual_def] at hz
    linear_combination partialFst F (k, z) * hz
  · exact intervalIntegral.integral_zero

/-- Differentiating the averaged Lagrangian gives the action: `d/dk L̄(k) = A(k)` (`(3.6)`). -/
theorem hasDerivAt_avgPeriodicLagrangian_eq_periodicAction {σ : ℝ} {V V' : ℝ → ℝ} {û : ℝ → ℝ → ℝ}
    {I : Set ℝ} (hI : IsOpen I) {k : ℝ} (hk : k ∈ I)
    (hu : ContDiffOn ℝ 4 (Function.uncurry û) (I ×ˢ Set.univ))
    (hV : ∀ y, HasDerivAt V (V' y) y) (hV' : Continuous V')
    (hper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi))
    (hres : ∀ z, rescaledFourthOrderResidual σ V' k (û k) z = 0) :
    HasDerivAt (fun k' ↦ avgPeriodicLagrangian σ V k' (û k')) (periodicAction σ k (û k)) k := by
  let Ω := I ×ˢ (Set.univ : Set ℝ); have hΩ : IsOpen Ω := hI.prod isOpen_univ
  let F := Function.uncurry û
  obtain ⟨huz, huzz⟩ := contDiffOn_jets3 hI (hu.of_le (by norm_num))
  have hV1 : ContDiff ℝ 1 V := contDiff_one_of_hasDerivAt hV hV'
  let G : ℝ × ℝ → ℝ := fun p ↦ -(1 / 2 : ℝ) * p.1 ^ 4 * partialSnd^[2] F p ^ 2 +
    (1 / 2 : ℝ) * σ * p.1 ^ 2 * partialSnd F p ^ 2 - V (F p)
  have hG : ContDiffOn ℝ 1 G Ω :=
    (((contDiffOn_const.mul (contDiffOn_fst.pow 4)).mul (huzz.pow 2)).add
      ((contDiffOn_const.mul (contDiffOn_fst.pow 2)).mul ((huz.of_le (by norm_num)).pow 2))).sub
      (hV1.contDiffOn.comp (hu.of_le (by norm_num)) fun _ _ ↦ Set.mem_univ _)
  have hGeq : (fun k' ↦ avgPeriodicLagrangian σ V k' (û k')) =ᶠ[𝓝 k]
      fun k' ↦ (1 / (2 * Real.pi)) * ∫ z in (0 : ℝ)..(2 * Real.pi), G (k', z) := by
    filter_upwards [hI.mem_nhds hk] with k' hk'
    have hslice := contDiff_slice_fst hk' hu
    rw [avgPeriodicLagrangian_eq_ibp (hper k' hk') (hslice.of_le (by norm_num))
      (hV1.continuous.comp hslice.continuous)]
    refine congrArg ((1 / (2 * Real.pi)) * ·) (intervalIntegral.integral_congr fun z _ ↦ ?_)
    have e1 := partialSnd_iterate_uncurry û 1 k' z
    simp only [Function.iterate_one, iteratedDeriv_one] at e1
    rw [← e1, ← partialSnd_iterate_uncurry û 2 k' z]; rfl
  have hGderiv : HasDerivAt
      (fun k' ↦ (1 / (2 * Real.pi)) * ∫ z in (0 : ℝ)..(2 * Real.pi), G (k', z))
      (periodicAction σ k (û k)) k := by
    refine hasDerivAt_avg_intervalIntegral_partialFst hI hk hG ?_
    have hslice := contDiff_slice_fst hk hu
    have huk : ContDiff ℝ 2 (fun z ↦ partialFst F (k, z)) := contDiff_slice_fst hk
      (contDiffOn_partialFst_iterate (n := 2) (m := 4) 1 hΩ hu (by norm_num))
    have hpf : ∀ z, partialFst G (k, z) =
        (σ * k * deriv (û k) z ^ 2 - 2 * k ^ 3 * iteratedDeriv 2 (û k) z ^ 2) -
          (k ^ 4 * iteratedDeriv 2 (û k) z * iteratedDeriv 2 (fun w ↦ partialFst F (k, w)) z -
            σ * k ^ 2 * deriv (û k) z * deriv (fun w ↦ partialFst F (k, w)) z +
            V' (û k z) * partialFst F (k, z)) := fun z ↦ by
      have hkz : (k, z) ∈ Ω := ⟨hk, Set.mem_univ z⟩
      have hdf0 := (contDiffOn_differentiableAt_fst
        (hu.of_le (m := 1) (by norm_num)) hΩ le_rfl hkz).hasDerivAt
      have hdf1 := (contDiffOn_differentiableAt_fst huz hΩ (by norm_num) hkz).hasDerivAt
      have hdf2 := (contDiffOn_differentiableAt_fst huzz hΩ le_rfl hkz).hasDerivAt
      have hd : HasDerivAt (fun x ↦ G (x, z))
          (-(1 / 2 : ℝ) * (4 * k ^ 3) * partialSnd^[2] F (k, z) ^ 2 -
            k ^ 4 * partialSnd^[2] F (k, z) * partialFst (partialSnd^[2] F) (k, z) +
            σ * k * partialSnd F (k, z) ^ 2 +
            σ * k ^ 2 * partialSnd F (k, z) * partialFst (partialSnd F) (k, z) -
            V' (F (k, z)) * partialFst F (k, z)) k := by
        refine (((((hasDerivAt_id k).fun_pow 4).const_mul (-(1 / 2 : ℝ))).fun_mul
          (hdf2.fun_pow 2)).fun_add ((((hasDerivAt_id k).fun_pow 2).const_mul
            ((1 / 2 : ℝ) * σ)).fun_mul (hdf1.fun_pow 2))).fun_sub
          ((hV (F (k, z))).comp k hdf0) |>.congr_deriv ?_
        simp only [partialFst_def, id_eq]; ring
      change partialFst G (k, z) = _
      rw [partialFst_def G (k, z), hd.deriv]
      have e1 := partialSnd_iterate_uncurry û 1 k z
      simp only [Function.iterate_one, iteratedDeriv_one] at e1
      have c1 := partialFst_partialSnd_iterate_eq hI 1 (hu.of_le (by norm_num)) hk (z := z)
      simp only [Function.iterate_one, iteratedDeriv_one] at c1
      rw [e1, partialSnd_iterate_uncurry û 2 k z, c1,
        partialFst_partialSnd_iterate_eq hI 2 (hu.of_le (by norm_num)) hk (z := z)]
      dsimp [F]; ring
    simp_rw [hpf]
    have hcontA : Continuous fun z ↦
        σ * k * deriv (û k) z ^ 2 - 2 * k ^ 3 * iteratedDeriv 2 (û k) z ^ 2 :=
      (continuous_const.mul ((hslice.continuous_deriv (by norm_num)).pow 2)).sub
        (continuous_const.mul ((hslice.continuous_iteratedDeriv 2 (by norm_num)).pow 2))
    have hcontE : Continuous fun z ↦
        k ^ 4 * iteratedDeriv 2 (û k) z * iteratedDeriv 2 (fun w ↦ partialFst F (k, w)) z -
          σ * k ^ 2 * deriv (û k) z * deriv (fun w ↦ partialFst F (k, w)) z +
          V' (û k z) * partialFst F (k, z) :=
      (((continuous_const.mul (hslice.continuous_iteratedDeriv 2 (by norm_num))).mul
          (huk.continuous_iteratedDeriv 2 le_rfl)).sub
        ((continuous_const.mul (hslice.continuous_deriv (by norm_num))).mul
          (huk.continuous_deriv (by norm_num)))).add
        ((hV'.comp hslice.continuous).mul huk.continuous)
    rw [intervalIntegral.integral_sub (hcontA.intervalIntegrable 0 (2 * Real.pi))
        (hcontE.intervalIntegrable 0 (2 * Real.pi)),
      ibp_rescaledODE_variation hI hk hu hV' hper hres, sub_zero, periodicAction_def]
  exact hGderiv.congr_of_eventuallyEq hGeq

/-- **Lemma 3.1 (`\label{lemma-Hk}`, `(3.8)`)**: Along a smooth family of `2π`-periodic solutions
of `(3.2)`, `H_k = k * A_k` for `avgPeriodicHamiltonian`. -/
theorem hasDerivAt_avgPeriodicHamiltonian_eq_mul_action {σ : ℝ} {V V' : ℝ → ℝ} {û : ℝ → ℝ → ℝ}
    {I : Set ℝ} (hI : IsOpen I) {k : ℝ} (hk : k ∈ I)
    (hu : ContDiffOn ℝ 4 (Function.uncurry û) (I ×ˢ Set.univ))
    (hV : ∀ y, HasDerivAt V (V' y) y) (hV' : Continuous V')
    (hper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi))
    (hres : ∀ z, rescaledFourthOrderResidual σ V' k (û k) z = 0) :
    HasDerivAt (fun k' ↦ avgPeriodicHamiltonian σ V k' (û k'))
      (k * deriv (fun k' ↦ periodicAction σ k' (û k')) k) k := by
  have hVc : Continuous V := (contDiff_one_of_hasDerivAt hV hV').continuous
  have hdA :=
    (hasDerivAt_action_aux (σ := σ) hI (hu.of_le (by norm_num)) hk).differentiableAt.hasDerivAt
  have hdL := hasDerivAt_avgPeriodicLagrangian_eq_periodicAction hI hk hu hV hV' hper hres
  have hdK := ((hasDerivAt_id k).fun_mul hdA).fun_sub hdL
  have heq : (fun k' ↦ avgPeriodicHamiltonian σ V k' (û k')) =ᶠ[𝓝 k]
      fun k' ↦ k' * periodicAction σ k' (û k') - avgPeriodicLagrangian σ V k' (û k') := by
    filter_upwards [hI.mem_nhds hk] with k' hk'
    have hs := contDiff_slice_fst hk' hu
    linarith [avgPeriodicHamiltonian_add_avgPeriodicLagrangian (σ := σ) (k := k') (hper k' hk')
      (hs.of_le (by norm_num)) (hVc.comp hs.continuous)]
  refine (hdK.congr_of_eventuallyEq heq).congr_deriv ?_
  dsimp only [id_eq]; ring

private lemma avgPeriodicHamiltonian_eventuallyEq {σ : ℝ} {V V' : ℝ → ℝ} {û : ℝ → ℝ → ℝ}
    {I : Set ℝ} (hI : IsOpen I) {k : ℝ} (hk : k ∈ I)
    (hu : ContDiffOn ℝ 4 (Function.uncurry û) (I ×ˢ Set.univ))
    (hV : ∀ y, HasDerivAt V (V' y) y) (hper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi))
    (hres : ∀ k' ∈ I, ∀ z, rescaledFourthOrderResidual σ V' k' (û k') z = 0) (z₀ : ℝ) :
    (fun k' ↦ avgPeriodicHamiltonian σ V k' (û k')) =ᶠ[𝓝 k]
      fun k' ↦ periodicHamiltonian σ V k' (û k') z₀ := by
  filter_upwards [hI.mem_nhds hk] with k' hk'
  exact avgPeriodicHamiltonian_eq_periodicHamiltonian (hper k' hk')
    (contDiff_slice_fst hk' hu) hV (hres k' hk') z₀

/-- Pointwise Hamiltonian version of Lemma 3.1: `d/dk H(û(k)(z₀)) = k * A_k`. -/
theorem hasDerivAt_periodicHamiltonian_eq_mul_action {σ : ℝ} {V V' : ℝ → ℝ} {û : ℝ → ℝ → ℝ}
    {I : Set ℝ} (hI : IsOpen I) {k : ℝ} (hk : k ∈ I)
    (hu : ContDiffOn ℝ 4 (Function.uncurry û) (I ×ˢ Set.univ))
    (hV : ∀ y, HasDerivAt V (V' y) y) (hV' : Continuous V')
    (hper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi))
    (hres : ∀ k' ∈ I, ∀ z, rescaledFourthOrderResidual σ V' k' (û k') z = 0) (z₀ : ℝ) :
    HasDerivAt (fun k' ↦ periodicHamiltonian σ V k' (û k') z₀)
      (k * deriv (fun k' ↦ periodicAction σ k' (û k')) k) k :=
  (hasDerivAt_avgPeriodicHamiltonian_eq_mul_action hI hk hu hV hV' hper
    (hres k hk)).congr_of_eventuallyEq
      (avgPeriodicHamiltonian_eventuallyEq hI hk hu hV hper hres z₀).symm

/-- Differentiability of `deriv (fun k' ↦ periodicAction σ k' (û k'))` on `I` for `C^4`
families. -/
theorem differentiableAt_deriv_periodicAction {σ : ℝ} {û : ℝ → ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) {k : ℝ} (hk : k ∈ I)
    (hu : ContDiffOn ℝ 4 (Function.uncurry û) (I ×ˢ Set.univ)) :
    DifferentiableAt ℝ (deriv (fun k' ↦ periodicAction σ k' (û k'))) k := by
  let Ω := I ×ˢ (Set.univ : Set ℝ); have hΩ : IsOpen Ω := hI.prod isOpen_univ
  let F := Function.uncurry û
  have huz := contDiffOn_partialSnd_iterate (n := 3) (m := 4) 1 hΩ hu (by norm_num)
  have huzz := contDiffOn_partialSnd_iterate (n := 2) (m := 4) 2 hΩ hu (by norm_num)
  have huzk := contDiffOn_partialFst_iterate (n := 2) (m := 3) 1 hΩ huz (by norm_num)
  have huzzk := contDiffOn_partialFst_iterate (n := 1) (m := 2) 1 hΩ huzz (by norm_num)
  let G₁ : ℝ × ℝ → ℝ := fun p ↦ σ * partialSnd F p ^ 2 +
    2 * σ * p.1 * partialSnd F p * partialFst (partialSnd F) p -
    6 * p.1 ^ 2 * partialSnd^[2] F p ^ 2 -
    4 * p.1 ^ 3 * partialSnd^[2] F p * partialFst (partialSnd^[2] F) p
  have hG₁ : ContDiffOn ℝ 1 G₁ Ω :=
    ((((contDiffOn_const.mul ((huz.of_le (by norm_num)).pow 2)).add
      (((contDiffOn_const.mul contDiffOn_fst).mul (huz.of_le (by norm_num))).mul
        (huzk.of_le (by norm_num)))).sub
      ((contDiffOn_const.mul (contDiffOn_fst.pow 2)).mul ((huzz.of_le (by norm_num)).pow 2))).sub
      (((contDiffOn_const.mul (contDiffOn_fst.pow 3)).mul (huzz.of_le (by norm_num))).mul huzzk))
  have heq : deriv (fun k' ↦ periodicAction σ k' (û k')) =ᶠ[𝓝 k]
      fun k' ↦ (1 / (2 * Real.pi)) * ∫ z in (0 : ℝ)..(2 * Real.pi), G₁ (k', z) := by
    filter_upwards [hI.mem_nhds hk] with k' hk'
    exact (hasDerivAt_action_aux (σ := σ) hI (hu.of_le (by norm_num)) hk').deriv
  exact (hasDerivAt_avg_intervalIntegral hI hk hG₁ rfl).differentiableAt.congr_of_eventuallyEq heq

/-- Second-derivative formula `(3.9b)`: `H_{kk} = A_k + k * A_{kk}` for
`avgPeriodicHamiltonian`. -/
theorem secondDeriv_avgPeriodicHamiltonian_eq {σ : ℝ} {V V' : ℝ → ℝ} {û : ℝ → ℝ → ℝ}
    {I : Set ℝ} (hI : IsOpen I) {k : ℝ} (hk : k ∈ I)
    (hu : ContDiffOn ℝ 4 (Function.uncurry û) (I ×ˢ Set.univ))
    (hV : ∀ y, HasDerivAt V (V' y) y) (hV' : Continuous V')
    (hper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi))
    (hres : ∀ k' ∈ I, ∀ z, rescaledFourthOrderResidual σ V' k' (û k') z = 0) :
    HasDerivAt (deriv (fun k' ↦ avgPeriodicHamiltonian σ V k' (û k')))
      (deriv (fun k' ↦ periodicAction σ k' (û k')) k +
        k * deriv (deriv (fun k' ↦ periodicAction σ k' (û k'))) k) k := by
  have heq : deriv (fun k' ↦ avgPeriodicHamiltonian σ V k' (û k')) =ᶠ[𝓝 k]
      fun k' ↦ k' * deriv (fun k'' ↦ periodicAction σ k'' (û k'')) k' := by
    filter_upwards [hI.mem_nhds hk] with k' hk'
    exact (hasDerivAt_avgPeriodicHamiltonian_eq_mul_action hI hk' hu hV hV' hper
      (hres k' hk')).deriv
  simpa using ((hasDerivAt_id k).fun_mul
    (differentiableAt_deriv_periodicAction (σ := σ) hI hk hu).hasDerivAt
    ).congr_of_eventuallyEq heq

/-- Second-derivative formula `(3.9b)`: `H_{kk} = A_k + k * A_{kk}` for `periodicHamiltonian`. -/
theorem secondDeriv_periodicHamiltonian_eq {σ : ℝ} {V V' : ℝ → ℝ} {û : ℝ → ℝ → ℝ}
    {I : Set ℝ} (hI : IsOpen I) {k : ℝ} (hk : k ∈ I)
    (hu : ContDiffOn ℝ 4 (Function.uncurry û) (I ×ˢ Set.univ))
    (hV : ∀ y, HasDerivAt V (V' y) y) (hV' : Continuous V')
    (hper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi))
    (hres : ∀ k' ∈ I, ∀ z, rescaledFourthOrderResidual σ V' k' (û k') z = 0) (z₀ : ℝ) :
    HasDerivAt (deriv (fun k' ↦ periodicHamiltonian σ V k' (û k') z₀))
      (deriv (fun k' ↦ periodicAction σ k' (û k')) k +
        k * deriv (deriv (fun k' ↦ periodicAction σ k' (û k'))) k) k :=
  (secondDeriv_avgPeriodicHamiltonian_eq hI hk hu hV hV' hper hres).congr_of_eventuallyEq
    (avgPeriodicHamiltonian_eventuallyEq hI hk hu hV hper hres z₀).deriv.symm

/-- For `k ≠ 0`, critical points of `avgPeriodicHamiltonian` coincide with those of `A`. -/
theorem crit_avgPeriodicHamiltonian_iff_crit_periodicAction {σ : ℝ} {V V' : ℝ → ℝ}
    {û : ℝ → ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) {k : ℝ} (hk : k ∈ I) (hk0 : k ≠ 0)
    (hu : ContDiffOn ℝ 4 (Function.uncurry û) (I ×ˢ Set.univ))
    (hV : ∀ y, HasDerivAt V (V' y) y) (hV' : Continuous V')
    (hper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi))
    (hres : ∀ z, rescaledFourthOrderResidual σ V' k (û k) z = 0) :
    deriv (fun k' ↦ avgPeriodicHamiltonian σ V k' (û k')) k = 0 ↔
      deriv (fun k' ↦ periodicAction σ k' (û k')) k = 0 := by
  rw [(hasDerivAt_avgPeriodicHamiltonian_eq_mul_action hI hk hu hV hV' hper hres).deriv,
    mul_eq_zero, or_iff_right hk0]

/-- For `k ≠ 0`, critical points of `periodicHamiltonian` coincide with those of `A`. -/
theorem crit_periodicHamiltonian_iff_crit_periodicAction {σ : ℝ} {V V' : ℝ → ℝ}
    {û : ℝ → ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) {k : ℝ} (hk : k ∈ I) (hk0 : k ≠ 0)
    (hu : ContDiffOn ℝ 4 (Function.uncurry û) (I ×ˢ Set.univ))
    (hV : ∀ y, HasDerivAt V (V' y) y) (hV' : Continuous V')
    (hper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi))
    (hres : ∀ k' ∈ I, ∀ z, rescaledFourthOrderResidual σ V' k' (û k') z = 0) (z₀ : ℝ) :
    deriv (fun k' ↦ periodicHamiltonian σ V k' (û k') z₀) k = 0 ↔
      deriv (fun k' ↦ periodicAction σ k' (û k')) k = 0 := by
  rw [(hasDerivAt_periodicHamiltonian_eq_mul_action hI hk hu hV hV' hper hres z₀).deriv,
    mul_eq_zero, or_iff_right hk0]

/-- When `k ≠ 0` and `A_k = 0`, `H_{kk} = 0 ↔ A_{kk} = 0` (`avgPeriodicHamiltonian`). -/
theorem secondDeriv_avgPeriodicHamiltonian_eq_zero_iff {σ : ℝ} {V V' : ℝ → ℝ} {û : ℝ → ℝ → ℝ}
    {I : Set ℝ} (hI : IsOpen I) {k : ℝ} (hk : k ∈ I) (hk0 : k ≠ 0)
    (hu : ContDiffOn ℝ 4 (Function.uncurry û) (I ×ˢ Set.univ))
    (hV : ∀ y, HasDerivAt V (V' y) y) (hV' : Continuous V')
    (hper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi))
    (hres : ∀ k' ∈ I, ∀ z, rescaledFourthOrderResidual σ V' k' (û k') z = 0)
    (hAk : deriv (fun k' ↦ periodicAction σ k' (û k')) k = 0) :
    deriv (deriv (fun k' ↦ avgPeriodicHamiltonian σ V k' (û k'))) k = 0 ↔
      deriv (deriv (fun k' ↦ periodicAction σ k' (û k'))) k = 0 := by
  rw [(secondDeriv_avgPeriodicHamiltonian_eq hI hk hu hV hV' hper hres).deriv, hAk, zero_add,
    mul_eq_zero, or_iff_right hk0]

/-- When `k ≠ 0` and `A_k = 0`, `H_{kk} = 0 ↔ A_{kk} = 0` (`periodicHamiltonian`). -/
theorem secondDeriv_periodicHamiltonian_eq_zero_iff {σ : ℝ} {V V' : ℝ → ℝ} {û : ℝ → ℝ → ℝ}
    {I : Set ℝ} (hI : IsOpen I) {k : ℝ} (hk : k ∈ I) (hk0 : k ≠ 0)
    (hu : ContDiffOn ℝ 4 (Function.uncurry û) (I ×ˢ Set.univ))
    (hV : ∀ y, HasDerivAt V (V' y) y) (hV' : Continuous V')
    (hper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi))
    (hres : ∀ k' ∈ I, ∀ z, rescaledFourthOrderResidual σ V' k' (û k') z = 0) (z₀ : ℝ)
    (hAk : deriv (fun k' ↦ periodicAction σ k' (û k')) k = 0) :
    deriv (deriv (fun k' ↦ periodicHamiltonian σ V k' (û k') z₀)) k = 0 ↔
      deriv (deriv (fun k' ↦ periodicAction σ k' (û k'))) k = 0 := by
  rw [(secondDeriv_periodicHamiltonian_eq hI hk hu hV hV' hper hres z₀).deriv, hAk, zero_add,
    mul_eq_zero, or_iff_right hk0]

/-! #### Section 2.1 Displayed Action Discrepancy (Case 1, `Heteroclinics_BLRS_2025.tex:665`) -/

/-- Literal displayed action formula from Section 2.1 (`Heteroclinics_BLRS_2025.tex:665`),
missing the factor `2` in `- 2 k³ û_{zz}²`. -/
noncomputable def literalGNLSAction (σ k : ℝ) (û : ℝ → ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ z in (0 : ℝ)..(2 * Real.pi),
    (σ * k * deriv û z ^ 2 - k ^ 3 * iteratedDeriv 2 û z ^ 2)

theorem literalGNLSAction_def (σ k : ℝ) :
    literalGNLSAction σ k = fun û ↦ (1 / (2 * Real.pi)) * ∫ z in (0 : ℝ)..(2 * Real.pi),
      (σ * k * deriv û z ^ 2 - k ^ 3 * iteratedDeriv 2 û z ^ 2) := by rfl

@[simp] theorem literalGNLSAction_apply (σ k : ℝ) (û : ℝ → ℝ) :
    literalGNLSAction σ k û = Real.pi⁻¹ * 2⁻¹ * ∫ z in (0 : ℝ)..(2 * Real.pi),
      (σ * k * deriv û z ^ 2 - k ^ 3 * iteratedDeriv 2 û z ^ 2) := by
  rw [literalGNLSAction_def, one_div, mul_inv_rev]

/-- Exact difference between the literal Section 2.1 action display and `periodicAction`. -/
theorem literalGNLSAction_sub_periodicAction {σ k : ℝ} {û : ℝ → ℝ}
    (h1 : IntervalIntegrable (fun z ↦ deriv û z ^ 2) volume 0 (2 * Real.pi))
    (h2 : IntervalIntegrable (fun z ↦ iteratedDeriv 2 û z ^ 2) volume 0 (2 * Real.pi)) :
    literalGNLSAction σ k û - periodicAction σ k û =
      k ^ 3 * periodicInnerProd (iteratedDeriv 2 û) (iteratedDeriv 2 û) := by
  simp only [literalGNLSAction_apply, periodicAction_apply, periodicInnerProd_apply]
  rw [intervalIntegral.integral_sub (h1.const_mul _) (h2.const_mul _),
    intervalIntegral.integral_sub (h1.const_mul _) (h2.const_mul _)]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [show (fun z ↦ iteratedDeriv 2 û z * iteratedDeriv 2 û z) =
    fun z ↦ iteratedDeriv 2 û z ^ 2 from funext fun z ↦ by ring]; ring

/-- Concrete Case-1 witness (`û = Real.cos`, `σ = 1`, `k = 1`):
`literalGNLSAction ≠ periodicAction`. -/
theorem literalGNLSAction_cos_ne_periodicAction :
    literalGNLSAction 1 1 Real.cos ≠ periodicAction 1 1 Real.cos := by
  have hdcos : deriv Real.cos = fun w ↦ -Real.sin w := funext fun _ ↦ Real.deriv_cos
  have hc2 : iteratedDeriv 2 Real.cos = fun z ↦ -Real.cos z := funext fun z ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hdcos]; exact (Real.hasDerivAt_sin z).neg.deriv
  have h1 : IntervalIntegrable (fun z ↦ deriv Real.cos z ^ 2) volume 0 (2 * Real.pi) := by
    rw [hdcos]; exact ((Real.continuous_sin.neg).pow 2).intervalIntegrable _ _
  have h2 :
      IntervalIntegrable (fun z ↦ iteratedDeriv 2 Real.cos z ^ 2) volume 0 (2 * Real.pi) := by
    rw [hc2]; exact ((Real.continuous_cos.neg).pow 2).intervalIntegrable _ _
  have hdiff := literalGNLSAction_sub_periodicAction (σ := 1) (k := 1) (û := Real.cos) h1 h2
  have hip : periodicInnerProd (iteratedDeriv 2 Real.cos) (iteratedDeriv 2 Real.cos) = 1 / 2 := by
    rw [periodicInnerProd_apply]
    simp_rw [show ∀ z, iteratedDeriv 2 Real.cos z * iteratedDeriv 2 Real.cos z = Real.cos z ^ 2
        from fun z ↦ by rw [hc2]; ring,
      integral_cos_sq, Real.sin_zero, Real.sin_two_pi, mul_zero, sub_zero, zero_add]
    field_simp [Real.pi_ne_zero]
  intro heq; rw [heq, sub_self, one_pow, one_mul, hip] at hdiff; norm_num at hdiff

/-- Along any smooth solution family with `k ≠ 0` and nonvanishing derivative of
`k' ↦ k'³ ⟪û_{zz}, û_{zz}⟫`, Lemma 3.1 fails for `literalGNLSAction`
(`avgPeriodicHamiltonian`). -/
theorem deriv_avgPeriodicHamiltonian_ne_mul_deriv_literalGNLSAction {σ : ℝ} {V V' : ℝ → ℝ}
    {û : ℝ → ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) {k : ℝ} (hk : k ∈ I) (hk0 : k ≠ 0)
    (hu : ContDiffOn ℝ 4 (Function.uncurry û) (I ×ˢ Set.univ))
    (hV : ∀ y, HasDerivAt V (V' y) y) (hV' : Continuous V')
    (hper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi))
    (hres : ∀ z, rescaledFourthOrderResidual σ V' k (û k) z = 0)
    (hD : deriv (fun k' ↦
      k' ^ 3 * periodicInnerProd (iteratedDeriv 2 (û k')) (iteratedDeriv 2 (û k'))) k ≠ 0) :
    deriv (fun k' ↦ avgPeriodicHamiltonian σ V k' (û k')) k ≠
      k * deriv (fun k' ↦ literalGNLSAction σ k' (û k')) k := by
  let Ω := I ×ˢ (Set.univ : Set ℝ); have hΩ : IsOpen Ω := hI.prod isOpen_univ
  let F := Function.uncurry û
  let D : ℝ → ℝ := fun k' ↦
    k' ^ 3 * periodicInnerProd (iteratedDeriv 2 (û k')) (iteratedDeriv 2 (û k'))
  have hD_eq : D = fun k' ↦
      (1 / (2 * Real.pi)) * ∫ z in (0 : ℝ)..(2 * Real.pi),
        (k' ^ 3 * partialSnd^[2] F (k', z) ^ 2) := funext fun k' ↦ by
    dsimp [D]
    rw [periodicInnerProd_apply, mul_left_comm (k' ^ 3), ← intervalIntegral.integral_const_mul,
      one_div, mul_inv_rev]
    refine congrArg (Real.pi⁻¹ * 2⁻¹ * ·) (intervalIntegral.integral_congr fun z _ ↦ ?_)
    rw [← partialSnd_iterate_uncurry û 2 k' z, ← sq]; rfl
  have hdD : DifferentiableAt ℝ D k := by
    rw [hD_eq]
    have huzz := contDiffOn_partialSnd_iterate (n := 2) (m := 4) 2 hΩ hu (by norm_num)
    exact (hasDerivAt_avg_intervalIntegral hI hk
      ((contDiffOn_fst.pow 3).mul ((huzz.of_le (by norm_num)).pow 2)) rfl).differentiableAt
  have hdA :=
    (hasDerivAt_action_aux (σ := σ) hI (hu.of_le (by norm_num)) hk).differentiableAt.hasDerivAt
  have heqL : (fun k' ↦ literalGNLSAction σ k' (û k')) =ᶠ[𝓝 k]
      fun k' ↦ periodicAction σ k' (û k') + D k' := by
    filter_upwards [hI.mem_nhds hk] with k' hk'
    have hs : ContDiff ℝ 4 (û k') := contDiff_slice_fst hk' hu
    dsimp [D]
    linarith [literalGNLSAction_sub_periodicAction (σ := σ) (k := k')
      ((hs.continuous_deriv (by norm_num)).pow 2 |>.intervalIntegrable _ _)
      ((hs.continuous_iteratedDeriv 2 (by norm_num)).pow 2 |>.intervalIntegrable _ _)]
  have hdL : HasDerivAt (fun k' ↦ literalGNLSAction σ k' (û k'))
      (deriv (fun k' ↦ periodicAction σ k' (û k')) k + deriv D k) k :=
    (hdA.fun_add hdD.hasDerivAt).congr_of_eventuallyEq heqL
  intro heq
  rw [(hasDerivAt_avgPeriodicHamiltonian_eq_mul_action hI hk hu hV hV' hper hres).deriv,
    hdL.deriv] at heq
  exact (mul_ne_zero hk0 hD) (by linarith)

/-- Pointwise Hamiltonian version of Lemma 3.1 failure for `literalGNLSAction`. -/
theorem deriv_periodicHamiltonian_ne_mul_deriv_literalGNLSAction {σ : ℝ} {V V' : ℝ → ℝ}
    {û : ℝ → ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) {k : ℝ} (hk : k ∈ I) (hk0 : k ≠ 0)
    (hu : ContDiffOn ℝ 4 (Function.uncurry û) (I ×ˢ Set.univ))
    (hV : ∀ y, HasDerivAt V (V' y) y) (hV' : Continuous V')
    (hper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi))
    (hres : ∀ k' ∈ I, ∀ z, rescaledFourthOrderResidual σ V' k' (û k') z = 0) (z₀ : ℝ)
    (hD : deriv (fun k' ↦
      k' ^ 3 * periodicInnerProd (iteratedDeriv 2 (û k')) (iteratedDeriv 2 (û k'))) k ≠ 0) :
    deriv (fun k' ↦ periodicHamiltonian σ V k' (û k') z₀) k ≠
      k * deriv (fun k' ↦ literalGNLSAction σ k' (û k')) k := by
  rw [← (avgPeriodicHamiltonian_eventuallyEq hI hk hu hV hper hres z₀).deriv_eq]
  exact deriv_avgPeriodicHamiltonian_ne_mul_deriv_literalGNLSAction hI hk hk0 hu hV hV' hper
    (hres k hk) hD

end PeriodicOrbitsAndLemma31

end Papers.arxiv_2602_05680
