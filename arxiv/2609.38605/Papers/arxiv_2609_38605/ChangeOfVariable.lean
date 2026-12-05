module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Bellorin, "Quasi-Einstein metrics
   from Horava gravity", arXiv:2609.38605 (v1), https://arxiv.org/abs/2609.38605. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_38605.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Hessian.ChainRule

/-!
# Logarithmic Lapse Change of Variable (Section 2, Eqs. (2.14)–(2.16))

This module formalizes the logarithmic change of variable $N = e^{-f}$ and its inverse
$f = -\log N$ on a smooth Riemannian manifold $(M, g)$ from Section 2 of Jorge Bellorín's
preprint *"Quasi-Einstein metrics from Hořava gravity"* (`arXiv:2609.38605v1`):

1. **Regularity and inversion identities**: pointwise and functional inversion between
   $N = e^{-f}$ and $f = -\log N$ (for $N > 0$), $\mathbb{Z}/2$ sign invariance
   $-\log(-N) = -\log N$, and `ContMDiffAt` / `ContMDiff` preservation.
2. **First- and second-order Riemannian calculus**: gradient, differential, squared gradient norm,
   Hessian, and Laplace–Beltrami formulas for $N = e^{-f}$ and for $f = -\log N$ (valid for any
   nowhere-vanishing $N$, regardless of sign, since `Real.hasDerivAt_log` holds on $\{0\}^c$).
3. **Reduced equation equivalences**: pointwise equivalence between the lapse Helmholtz equation
   `LapseHelmholtzEq` (Eq. (2.10)) and the logarithmic potential equation `PotentialLaplaceEq`
   (Eq. (2.16)), transformation of the reduced Hamiltonian equation `ReducedHamiltonianEq`
   (Eq. (2.12)), and equivalence between the reduced static-orthogonal metric equation
   `ReducedMetricEq` (Eq. (2.13)) and the $m$-Bakry–Émery quasi-Einstein equation (Eq. (2.14)) with
   $m = (1 - \alpha/\beta)^{-1}$ (Eq. (2.15)) when $\beta \ne 0$, $\alpha \ne \beta$, together with
   the $\alpha = \beta$ steady gradient Ricci soliton boundary $\mathrm{Ric}_f = 0$ and the
   $\Lambda = 0$ ($\gamma = 0$) vanishing $m$-Bakry–Émery specialization.

All results in this module use only standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2609.38605».exp_neg_neg_log_eq_self`,
  `Papers.«arxiv-2609.38605».exp_neg_neg_log_eq`,
  `Papers.«arxiv-2609.38605».neg_log_exp_neg_eq_self`,
  `Papers.«arxiv-2609.38605».neg_log_exp_neg_eq`,
  `Papers.«arxiv-2609.38605».neg_log_neg_eq_neg_log`: inversion and $\mathbb{Z}/2$ sign-invariance
  identities for $N = e^{-f}$ and $f = -\log N$.
- `Papers.«arxiv-2609.38605».contMDiffAt_exp_neg`, `Papers.«arxiv-2609.38605».contMDiff_exp_neg`,
  `Papers.«arxiv-2609.38605».contMDiffAt_neg_log`, `Papers.«arxiv-2609.38605».contMDiff_neg_log`:
  pointwise and global $C^n$ regularity under $N = e^{-f}$ and $f = -\log N$.
- `Papers.«arxiv-2609.38605».mgradient_exp_neg`, `Papers.«arxiv-2609.38605».mvfderiv_exp_neg`,
  `Papers.«arxiv-2609.38605».norm_sq_mgradient_exp_neg`,
  `Papers.«arxiv-2609.38605».hessian_exp_neg`,
  `Papers.«arxiv-2609.38605».laplaceBeltrami_exp_neg`: gradient, differential, squared gradient
  norm, Hessian, and Laplace–Beltrami formulas for $e^{-f}$.
- `Papers.«arxiv-2609.38605».mgradient_neg_log`, `Papers.«arxiv-2609.38605».mvfderiv_neg_log`,
  `Papers.«arxiv-2609.38605».norm_sq_mgradient_neg_log`,
  `Papers.«arxiv-2609.38605».hessian_neg_log`,
  `Papers.«arxiv-2609.38605».laplaceBeltrami_neg_log`: gradient, differential, squared gradient
  norm, Hessian, and Laplace–Beltrami formulas for $-\log N$.
- `Papers.«arxiv-2609.38605».lapseHelmholtzEq_exp_neg_iff`,
  `Papers.«arxiv-2609.38605».lapseHelmholtzEq_iff_potentialLaplaceEq_neg_log`,
  `Papers.«arxiv-2609.38605».reducedHamiltonianEq_exp_neg_iff`,
  `Papers.«arxiv-2609.38605».reducedHamiltonianEq_neg_log_iff`: equivalence between Eqs. (2.10)
  and (2.16) and Hamiltonian transformation for Eq. (2.12).
- `Papers.«arxiv-2609.38605».reducedMetricEq_exp_neg_iff_bakryEmeryRicciDim`,
  `Papers.«arxiv-2609.38605».reducedMetricEq_neg_log_iff_bakryEmeryRicciDim`: equivalence between
  Eq. (2.13) and the $m$-Bakry–Émery quasi-Einstein equation (2.14).
- `Papers.«arxiv-2609.38605».reducedMetricEq_exp_neg_iff_bakryEmeryRicci_of_eq`,
  `Papers.«arxiv-2609.38605».reducedMetricEq_neg_log_iff_bakryEmeryRicci_of_eq`: $\alpha = \beta$
  steady soliton equivalence $\mathrm{Ric}_f = 0$.

## Source correspondence

- `\label{quasiEinstein}` (`quasiEinstein.tex:201-206`, Eq. (2.14)):
  `reducedMetricEq_exp_neg_iff`, `reducedMetricEq_neg_log_iff`,
  `reducedMetricEq_exp_neg_iff_bakryEmeryRicciDim`,
  `reducedMetricEq_neg_log_iff_bakryEmeryRicciDim`,
  `reducedMetricEq_exp_neg_iff_bakryEmeryRicci_of_eq`,
  `reducedMetricEq_neg_log_iff_bakryEmeryRicci_of_eq`
- `\label{m}` (`quasiEinstein.tex:207-211`, Eq. (2.15)):
  `inv_horavaDimParam`, `horavaDimParam_ne_zero`
- `\label{eqf}` (`quasiEinstein.tex:214-218`, Eq. (2.16)):
  `lapseHelmholtzEq_exp_neg_iff`, `lapseHelmholtzEq_iff_potentialLaplaceEq_neg_log`
- `\label{hamiltonianfin}` (`quasiEinstein.tex:189-191`, Eq. (2.12)):
  `reducedHamiltonianEq_exp_neg_iff`, `reducedHamiltonianEq_neg_log_iff`
- Vanishing $\Lambda = 0$ remark (`quasiEinstein.tex:212`):
  `reducedMetricEq_exp_neg_zero_gamma_iff`, `reducedMetricEq_neg_log_zero_gamma_iff`

## Formalization notes

None for the pointwise calculus and equation equivalences formalized here when $\beta \ne 0$ and
$\alpha \ne \beta$ (the $\alpha = \beta$ steady gradient Ricci soliton boundary is separated
explicitly; positivity $0 < m$, i.e., $\alpha / \beta < 1$, is enforced by `IsQuasiEinstein` in
`Defs.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2609_38605

open Bundle CovariantDerivative TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold

/-! ### 1. Regularity and inversion identities for $N = e^{-f}$ and $f = -\log N$ -/

section InversionAndRegularity

/-- Pointwise inversion $e^{-(-\log N(x))} = N(x)$ whenever $N(x) > 0$. -/
theorem exp_neg_neg_log_eq_self {M : Type*} {N : M → ℝ} {x : M} (hN : 0 < N x) :
    Real.exp (-(-Real.log (N x))) = N x := by
  rw [neg_neg, Real.exp_log hN]

/-- Functional inversion $y \mapsto e^{-(-\log N(y))} = N$ when $N > 0$ everywhere on $M$. -/
theorem exp_neg_neg_log_eq {M : Type*} {N : M → ℝ} (hN : ∀ y, 0 < N y) :
    (fun y ↦ Real.exp (-(-Real.log (N y)))) = N :=
  funext fun y ↦ exp_neg_neg_log_eq_self (hN y)

/-- Pointwise inversion $-\log(e^{-f(x)}) = f(x)$ for any real-valued function $f$. -/
theorem neg_log_exp_neg_eq_self {M : Type*} (f : M → ℝ) (x : M) :
    -Real.log (Real.exp (-f x)) = f x := by
  rw [Real.log_exp, neg_neg]

/-- Functional inversion $y \mapsto -\log(e^{-f(y)}) = f$. -/
theorem neg_log_exp_neg_eq {M : Type*} (f : M → ℝ) :
    (fun y ↦ -Real.log (Real.exp (-f y))) = f :=
  funext (neg_log_exp_neg_eq_self f)

/-- $\mathbb{Z}/2$ sign invariance of the logarithmic potential: $-\log(-N(x)) = -\log(N(x))$. -/
theorem neg_log_neg_eq_neg_log {M : Type*} (N : M → ℝ) (x : M) :
    -Real.log (-N x) = -Real.log (N x) := by
  rw [Real.log_neg_eq_log]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- If $f$ is $C^n$ at $x$, then $e^{-f}$ is $C^n$ at $x$. -/
theorem contMDiffAt_exp_neg {n : ℕ∞ω} {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) n f x) :
    ContMDiffAt I 𝓘(ℝ) n (fun y ↦ Real.exp (-f y)) x :=
  Real.contDiff_exp.comp_contMDiffAt hf.neg

/-- If $f$ is $C^n$ on $M$, then $e^{-f}$ is $C^n$ on $M$. -/
theorem contMDiff_exp_neg {n : ℕ∞ω} {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) n f) :
    ContMDiff I 𝓘(ℝ) n (fun y ↦ Real.exp (-f y)) :=
  fun x ↦ contMDiffAt_exp_neg I (hf x)

/-- If $N$ is $C^n$ at $x$ and $N(x) \ne 0$, then $-\log N$ is $C^n$ at $x$. -/
theorem contMDiffAt_neg_log {n : ℕ∞ω} {N : M → ℝ} {x : M} (hN : ContMDiffAt I 𝓘(ℝ) n N x)
    (hNz : N x ≠ 0) :
    ContMDiffAt I 𝓘(ℝ) n (fun y ↦ -Real.log (N y)) x :=
  (((Real.contDiffAt_log (n := n)).2 hNz).contMDiffAt.comp x hN).neg

/-- If $N$ is $C^n$ and nowhere vanishing on $M$, then $-\log N$ is $C^n$ on $M$. -/
theorem contMDiff_neg_log {n : ℕ∞ω} {N : M → ℝ} (hN : ContMDiff I 𝓘(ℝ) n N)
    (hNz : ∀ y, N y ≠ 0) :
    ContMDiff I 𝓘(ℝ) n (fun y ↦ -Real.log (N y)) :=
  fun x ↦ contMDiffAt_neg_log I (hN x) (hNz x)

end InversionAndRegularity

/-! ### 2. First- and second-order Riemannian calculus for $N = e^{-f}$ -/

section ExpNegCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

private theorem deriv_exp_neg (t : ℝ) :
    deriv (fun s : ℝ ↦ Real.exp (-s)) t = -Real.exp (-t) := by
  have h : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
    (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
  simpa using h.deriv

private theorem deriv_deriv_exp_neg (t : ℝ) :
    deriv (deriv (fun s : ℝ ↦ Real.exp (-s))) t = Real.exp (-t) := by
  have hfun : deriv (fun s : ℝ ↦ Real.exp (-s)) = fun s ↦ -Real.exp (-s) :=
    funext deriv_exp_neg
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
  rw [hfun, show (fun s : ℝ ↦ -Real.exp (-s)) = -(fun s : ℝ ↦ Real.exp (-s)) from rfl,
    deriv.neg, h1.deriv, neg_neg]

/-- Gradient of $e^{-f}$ at a differentiability point: $\nabla(e^{-f}) = -e^{-f}\nabla f$. -/
theorem mgradient_exp_neg {f : M → ℝ} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ) f x) :
    mgradient I (fun y ↦ Real.exp (-f y)) x = (-Real.exp (-f x)) • mgradient I f x := by
  have h := mgradient_comp_hasDerivAt (f := -f) (Real.hasDerivAt_exp ((-f) x)) hf.neg
  simpa only [Function.comp_def, Pi.neg_apply, mgradient_neg, smul_neg, neg_smul] using h

/-- Differential of $e^{-f}$ at a differentiability point: $d(e^{-f})_x(u) = -e^{-f(x)}df_x(u)$.
-/
theorem mvfderiv_exp_neg {f : M → ℝ} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ) f x)
    (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ Real.exp (-f y)) x u = -Real.exp (-f x) * mvfderiv I f x u := by
  rw [← inner_mgradient, mgradient_exp_neg I hf, real_inner_smul_left, inner_mgradient]

/-- Squared gradient norm of $e^{-f}$: $|\nabla(e^{-f})|^2 = e^{-2f}|\nabla f|^2$. -/
theorem norm_sq_mgradient_exp_neg {f : M → ℝ} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ) f x) :
    ‖mgradient I (fun y ↦ Real.exp (-f y)) x‖ ^ 2 =
      Real.exp (-f x) ^ 2 * ‖mgradient I f x‖ ^ 2 := by
  rw [mgradient_exp_neg I hf, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_pos (Real.exp_pos (-f x)), mul_pow]

section SecondOrder

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Hessian of $e^{-f}$ at a $C^2$ point:
$\nabla_{ij}(e^{-f}) = e^{-f}(\nabla_i f\,\nabla_j f - \nabla_{ij} f)$. -/
theorem hessian_exp_neg {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (u v : TangentSpace I x) :
    hessian I (fun y ↦ Real.exp (-f y)) x u v =
      Real.exp (-f x) * (mvfderiv I f x u * mvfderiv I f x v - hessian I f x u v) := by
  have hh : ContDiffAt ℝ 2 (fun s : ℝ ↦ Real.exp (-s)) (f x) :=
    ((Real.contDiff_exp (n := 2)).comp contDiff_neg).contDiffAt
  have hc := hessian_comp (I := I) hh hf u v
  rw [deriv_exp_neg, deriv_deriv_exp_neg] at hc
  change hessian I (fun y ↦ Real.exp (-f y)) x u v = _ at hc
  rw [hc]
  ring

/-- Laplace–Beltrami operator of $e^{-f}$ for a $C^2$ potential:
$\Delta(e^{-f}) = e^{-f}(|\nabla f|^2 - \Delta f)$. -/
theorem laplaceBeltrami_exp_neg {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) (x : M) :
    laplaceBeltrami I (fun y ↦ Real.exp (-f y)) x =
      Real.exp (-f x) * (‖mgradient I f x‖ ^ 2 - laplaceBeltrami I f x) := by
  have hh : ContDiffOn ℝ 2 (fun s : ℝ ↦ Real.exp (-s)) Set.univ :=
    (Real.contDiff_exp.comp contDiff_neg).contDiffOn
  have hc := laplaceBeltrami_comp I isOpen_univ hh hf (fun _ ↦ Set.mem_univ _) x
  rw [deriv_exp_neg, deriv_deriv_exp_neg] at hc
  change laplaceBeltrami I (fun y ↦ Real.exp (-f y)) x = _ at hc
  rw [hc]
  ring

end SecondOrder

end ExpNegCalculus

/-! ### 3. First- and second-order Riemannian calculus for $f = -\log N$ -/

section NegLogCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

private theorem deriv_neg_log (t : ℝ) :
    deriv (fun s : ℝ ↦ -Real.log s) t = -t⁻¹ := by
  rw [show (fun s : ℝ ↦ -Real.log s) = -Real.log from rfl, deriv.neg, Real.deriv_log]

private theorem deriv_deriv_neg_log (t : ℝ) :
    deriv (deriv (fun s : ℝ ↦ -Real.log s)) t = (t ^ 2)⁻¹ := by
  have hfun : deriv (fun s : ℝ ↦ -Real.log s) = fun s : ℝ ↦ -s⁻¹ :=
    funext deriv_neg_log
  rw [hfun, show (fun s : ℝ ↦ -s⁻¹) = -(fun s : ℝ ↦ s⁻¹) from rfl, deriv.neg, deriv_inv, neg_neg]

/-- Gradient of $-\log N$ at a differentiability point: $\nabla(-\log N) = -N^{-1}\nabla N$. -/
theorem mgradient_neg_log {N : M → ℝ} {x : M} (hN : MDifferentiableAt I 𝓘(ℝ) N x) :
    mgradient I (fun y ↦ -Real.log (N y)) x = (-(N x)⁻¹) • mgradient I N x := by
  have h : mgradient I (-(fun y ↦ Real.log (N y))) x = -(mgradient I (fun y ↦ Real.log (N y)) x) :=
    mgradient_neg
  change mgradient I (fun y ↦ -Real.log (N y)) x = _ at h
  rw [h, mgradient_log hN, ← neg_smul]

/-- Differential of $-\log N$ at a differentiability point:
$d(-\log N)_x(u) = -N(x)^{-1}\,dN_x(u)$. -/
theorem mvfderiv_neg_log {N : M → ℝ} {x : M} (hN : MDifferentiableAt I 𝓘(ℝ) N x)
    (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ -Real.log (N y)) x u = -(N x)⁻¹ * mvfderiv I N x u := by
  rw [← inner_mgradient, mgradient_neg_log I hN, real_inner_smul_left, inner_mgradient]

/-- Squared gradient norm of $-\log N$: $|\nabla(-\log N)|^2 = N^{-2}|\nabla N|^2$. -/
theorem norm_sq_mgradient_neg_log {N : M → ℝ} {x : M} (hN : MDifferentiableAt I 𝓘(ℝ) N x) :
    ‖mgradient I (fun y ↦ -Real.log (N y)) x‖ ^ 2 =
      (N x ^ 2)⁻¹ * ‖mgradient I N x‖ ^ 2 := by
  rw [mgradient_neg_log I hN, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq, inv_pow]

section SecondOrder

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Hessian of $-\log N$ at a $C^2$ nonvanishing point:
$\nabla_{ij}(-\log N) = -N^{-1}\nabla_{ij} N + N^{-2}\nabla_i N\,\nabla_j N$. -/
theorem hessian_neg_log {N : M → ℝ} {x : M} (hN : ContMDiffAt I 𝓘(ℝ) 2 N x)
    (hNz : N x ≠ 0) (u v : TangentSpace I x) :
    hessian I (fun y ↦ -Real.log (N y)) x u v =
      -(N x)⁻¹ * hessian I N x u v + (N x ^ 2)⁻¹ * (mvfderiv I N x u * mvfderiv I N x v) := by
  have hh : ContDiffAt ℝ 2 (fun s : ℝ ↦ -Real.log s) (N x) :=
    ((Real.contDiffAt_log (n := 2)).2 hNz).neg
  have hc := hessian_comp (I := I) hh hN u v
  rw [deriv_neg_log, deriv_deriv_neg_log] at hc
  change hessian I (fun y ↦ -Real.log (N y)) x u v = _ at hc
  rw [hc]
  ring

/-- Laplace–Beltrami operator of $-\log N$ for a nowhere-vanishing $C^2$ lapse function:
$\Delta(-\log N) = -N^{-1}\Delta N + N^{-2}|\nabla N|^2$. -/
theorem laplaceBeltrami_neg_log {N : M → ℝ} (hN : ContMDiff I 𝓘(ℝ) 2 N)
    (hNz : ∀ y, N y ≠ 0) (x : M) :
    laplaceBeltrami I (fun y ↦ -Real.log (N y)) x =
      -(N x)⁻¹ * laplaceBeltrami I N x + (N x ^ 2)⁻¹ * ‖mgradient I N x‖ ^ 2 := by
  have hlog : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ Real.log (N y)) :=
    fun y ↦ ((Real.contDiffAt_log (n := 2)).2 (hNz y)).contMDiffAt.comp y (hN y)
  have hneg : laplaceBeltrami I (-(fun y ↦ Real.log (N y))) x =
      -laplaceBeltrami I (fun y ↦ Real.log (N y)) x :=
    laplaceBeltrami_neg I hlog x
  change laplaceBeltrami I (fun y ↦ -Real.log (N y)) x = _ at hneg
  rw [hneg, laplaceBeltrami_log I hN hNz x]
  ring

end SecondOrder

end NegLogCalculus

/-! ### 4. Equivalence of Eqs. (2.10) and (2.16) and Hamiltonian transformation (2.12) -/

section PotentialEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Forward equivalence between the lapse Helmholtz equation and the potential Laplace equation**
under $N = e^{-f}$: for a $C^2$ potential $f$, $\Delta(e^{-f}) = -\gamma e^{-f}$ holds at $x$ if
and only if $\Delta f - |\nabla f|^2 = \gamma$ at $x$. -/
theorem lapseHelmholtzEq_exp_neg_iff {γ : ℝ} {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) (x : M) :
    LapseHelmholtzEq I γ (fun y ↦ Real.exp (-f y)) x ↔ PotentialLaplaceEq I γ f x := by
  rw [lapseHelmholtzEq_iff, potentialLaplaceEq_iff, laplaceBeltrami_exp_neg I hf x]
  have hexp : Real.exp (-f x) ≠ 0 := (Real.exp_pos (-f x)).ne'
  constructor
  · intro h
    have hmul : Real.exp (-f x) * (‖mgradient I f x‖ ^ 2 - laplaceBeltrami I f x) =
        Real.exp (-f x) * (-γ) := by
      rw [h]; ring
    have hsub := mul_left_cancel₀ hexp hmul
    linarith
  · intro h
    have hsub : ‖mgradient I f x‖ ^ 2 - laplaceBeltrami I f x = -γ := by linarith
    rw [hsub]
    ring

/-- **Inverse equivalence between the lapse Helmholtz equation and the potential Laplace equation**
under $f = -\log N$: for a nowhere-vanishing $C^2$ lapse $N$, $\Delta N = -\gamma N$ holds at $x$
if and only if $f = -\log N$ satisfies $\Delta f - |\nabla f|^2 = \gamma$ at $x$. -/
theorem lapseHelmholtzEq_iff_potentialLaplaceEq_neg_log {γ : ℝ} {N : M → ℝ}
    (hN : ContMDiff I 𝓘(ℝ) 2 N) (hNz : ∀ y, N y ≠ 0) (x : M) :
    LapseHelmholtzEq I γ N x ↔ PotentialLaplaceEq I γ (fun y ↦ -Real.log (N y)) x := by
  rw [lapseHelmholtzEq_iff, potentialLaplaceEq_iff, laplaceBeltrami_neg_log I hN hNz x,
    norm_sq_mgradient_neg_log I (hN.mdifferentiable (by simp) x)]
  have hcancel :
      -(N x)⁻¹ * laplaceBeltrami I N x + (N x ^ 2)⁻¹ * ‖mgradient I N x‖ ^ 2 -
        (N x ^ 2)⁻¹ * ‖mgradient I N x‖ ^ 2 =
      -(N x)⁻¹ * laplaceBeltrami I N x := by
    ring
  rw [hcancel]
  have hnx : -(N x)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (hNz x))
  constructor
  · intro h
    rw [h]
    field_simp [hNz x]
  · intro h
    have hmul : -(N x)⁻¹ * laplaceBeltrami I N x = -(N x)⁻¹ * (-γ * N x) := by
      rw [h]
      field_simp [hNz x]
    exact mul_left_cancel₀ hnx hmul

variable [T2Space M]

/-- Transformation of the reduced Hamiltonian equation `ReducedHamiltonianEq` under $N = e^{-f}$:
$\beta R + \alpha |\nabla f|^2 = -(3\alpha - 2\beta)\gamma$. -/
theorem reducedHamiltonianEq_exp_neg_iff {α β γ : ℝ} {f : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) :
    ReducedHamiltonianEq I α β γ (fun y ↦ Real.exp (-f y)) x ↔
      β * (leviCivitaConnection I M).scalarCurvature x + α * ‖mgradient I f x‖ ^ 2 =
        -(3 * α - 2 * β) * γ := by
  rw [reducedHamiltonianEq_iff, norm_sq_mgradient_exp_neg I hf]
  have hne : Real.exp (-f x) ≠ 0 := (Real.exp_pos (-f x)).ne'
  have hmul : (Real.exp (-f x) ^ 2)⁻¹ * (Real.exp (-f x) ^ 2 * ‖mgradient I f x‖ ^ 2) =
      ‖mgradient I f x‖ ^ 2 := by
    field_simp [hne]
  rw [mul_assoc α, hmul]

/-- Transformation of the reduced Hamiltonian equation `ReducedHamiltonianEq` under
$f = -\log N$: $\beta R + \alpha |\nabla f|^2 = -(3\alpha - 2\beta)\gamma$. -/
theorem reducedHamiltonianEq_neg_log_iff {α β γ : ℝ} {N : M → ℝ} {x : M}
    (hN : MDifferentiableAt I 𝓘(ℝ) N x) :
    ReducedHamiltonianEq I α β γ N x ↔
      β * (leviCivitaConnection I M).scalarCurvature x +
          α * ‖mgradient I (fun y ↦ -Real.log (N y)) x‖ ^ 2 =
        -(3 * α - 2 * β) * γ := by
  rw [reducedHamiltonianEq_iff, norm_sq_mgradient_neg_log I hN, mul_assoc α]

end PotentialEquation

/-! ### 5. Equivalence of Eqs. (2.13) and (2.14) and $\alpha = \beta$ soliton limit -/

section QuasiEinsteinEquation

/-- Reciprocal of the Hořava Bakry–Émery dimension parameter: $m^{-1} = 1 - \alpha/\beta$. -/
theorem inv_horavaDimParam (α β : ℝ) : (horavaDimParam α β)⁻¹ = 1 - α / β := by
  rw [horavaDimParam_def, inv_inv]

/-- When $\beta \ne 0$ and $\alpha \ne \beta$, the parameter $m = (1 - \alpha/\beta)^{-1}$ is
nonzero. -/
theorem horavaDimParam_ne_zero {α β : ℝ} (hβ : β ≠ 0) (hαβ : α ≠ β) :
    horavaDimParam α β ≠ 0 := by
  rw [horavaDimParam_def]
  refine inv_ne_zero ?_
  intro h
  have hdiv : α / β = 1 := by linarith
  exact hαβ ((div_eq_one_iff_eq hβ).mp hdiv)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Intermediate algebraic form of the reduced metric equation `ReducedMetricEq` under
$N = e^{-f}$, valid for all coupling constants $\alpha, \beta, \gamma \in \mathbb{R}$ without
dividing by $\beta$ or $\alpha - \beta$. -/
theorem reducedMetricEq_exp_neg_iff {α β γ : ℝ} {f : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (u v : TangentSpace I x) :
    ReducedMetricEq I α β γ (fun y ↦ Real.exp (-f y)) x u v ↔
      β * ((leviCivitaConnection I M).ricciTensor x u v + hessian I f x u v) +
        (α - β) * (mvfderiv I f x u * mvfderiv I f x v) = -(α - β) * γ * inner ℝ u v := by
  have hfd : MDifferentiableAt I 𝓘(ℝ) f x := hf.mdifferentiableAt (by norm_num)
  rw [reducedMetricEq_iff]
  dsimp only
  rw [hessian_exp_neg I hf u v, mvfderiv_exp_neg I hfd u, mvfderiv_exp_neg I hfd v]
  have hne : Real.exp (-f x) ≠ 0 := (Real.exp_pos (-f x)).ne'
  have hlhs :
      β * (leviCivitaConnection I M).ricciTensor x u v -
          β * (Real.exp (-f x))⁻¹ *
            (Real.exp (-f x) * (mvfderiv I f x u * mvfderiv I f x v - hessian I f x u v)) +
          α * (Real.exp (-f x) ^ 2)⁻¹ *
            (-Real.exp (-f x) * mvfderiv I f x u * (-Real.exp (-f x) * mvfderiv I f x v)) =
        β * ((leviCivitaConnection I M).ricciTensor x u v + hessian I f x u v) +
          (α - β) * (mvfderiv I f x u * mvfderiv I f x v) := by
    field_simp [hne]
    ring
  rw [hlhs]

/-- Intermediate algebraic form of the reduced metric equation `ReducedMetricEq` under
$f = -\log N$ at a $C^2$ nonvanishing point $x$, valid for all $\alpha, \beta, \gamma \in
\mathbb{R}$. -/
theorem reducedMetricEq_neg_log_iff {α β γ : ℝ} {N : M → ℝ} {x : M}
    (hN : ContMDiffAt I 𝓘(ℝ) 2 N x) (hNz : N x ≠ 0) (u v : TangentSpace I x) :
    ReducedMetricEq I α β γ N x u v ↔
      let f := fun y ↦ -Real.log (N y)
      β * ((leviCivitaConnection I M).ricciTensor x u v + hessian I f x u v) +
        (α - β) * (mvfderiv I f x u * mvfderiv I f x v) = -(α - β) * γ * inner ℝ u v := by
  have hNd : MDifferentiableAt I 𝓘(ℝ) N x := hN.mdifferentiableAt (by norm_num)
  dsimp only
  rw [reducedMetricEq_iff]
  dsimp only
  rw [hessian_neg_log I hN hNz u v, mvfderiv_neg_log I hNd u, mvfderiv_neg_log I hNd v]
  have hlhs :
      β * ((leviCivitaConnection I M).ricciTensor x u v +
            (-(N x)⁻¹ * hessian I N x u v +
              (N x ^ 2)⁻¹ * (mvfderiv I N x u * mvfderiv I N x v))) +
          (α - β) * (-(N x)⁻¹ * mvfderiv I N x u * (-(N x)⁻¹ * mvfderiv I N x v)) =
        β * (leviCivitaConnection I M).ricciTensor x u v - β * (N x)⁻¹ * hessian I N x u v +
          α * (N x ^ 2)⁻¹ * (mvfderiv I N x u * mvfderiv I N x v) := by
    have hinv : (N x)⁻¹ * (N x)⁻¹ = (N x ^ 2)⁻¹ := by
      rw [← sq, inv_pow]
    calc
      β * ((leviCivitaConnection I M).ricciTensor x u v +
            (-(N x)⁻¹ * hessian I N x u v +
              (N x ^ 2)⁻¹ * (mvfderiv I N x u * mvfderiv I N x v))) +
          (α - β) * (-(N x)⁻¹ * mvfderiv I N x u * (-(N x)⁻¹ * mvfderiv I N x v))
        = β * ((leviCivitaConnection I M).ricciTensor x u v +
            (-(N x)⁻¹ * hessian I N x u v +
              (N x ^ 2)⁻¹ * (mvfderiv I N x u * mvfderiv I N x v))) +
          (α - β) * (((N x)⁻¹ * (N x)⁻¹) * (mvfderiv I N x u * mvfderiv I N x v)) := by ring
      _ = β * (leviCivitaConnection I M).ricciTensor x u v - β * (N x)⁻¹ * hessian I N x u v +
          α * (N x ^ 2)⁻¹ * (mvfderiv I N x u * mvfderiv I N x v) := by
          rw [hinv]; ring
  rw [hlhs]

private theorem mul_bakryEmeryRicciDim_eq {α β : ℝ} (hβ : β ≠ 0) (hαβ : α ≠ β)
    (f : M → ℝ) (x : M) (u v : TangentSpace I x) :
    β * bakryEmeryRicciDim I f (horavaDimParam α β) x u v =
      β * ((leviCivitaConnection I M).ricciTensor x u v + hessian I f x u v) +
        (α - β) * (mvfderiv I f x u * mvfderiv I f x v) := by
  have hm : horavaDimParam α β ≠ 0 := horavaDimParam_ne_zero hβ hαβ
  rw [bakryEmeryRicciDim_apply, bakryEmeryRicci_apply, inv_horavaDimParam]
  field_simp [hβ, hm]
  ring

private theorem mul_div_horavaDimParam_eq {α β γ : ℝ} (hβ : β ≠ 0) (hαβ : α ≠ β) (r : ℝ) :
    β * ((γ / horavaDimParam α β) * r) = -(α - β) * γ * r := by
  have hm : horavaDimParam α β ≠ 0 := horavaDimParam_ne_zero hβ hαβ
  rw [div_eq_mul_inv, inv_horavaDimParam]
  field_simp [hβ, hm]
  ring

/-- **Forward equivalence between the reduced metric equation and the $m$-Bakry–Émery
quasi-Einstein equation** under $N = e^{-f}$, for $\beta \ne 0$ and $\alpha \ne \beta$:
`ReducedMetricEq` holds at $(x, u, v)$ if and only if
$\mathrm{Ric}_f^m(u, v) = (\gamma / m)\langle u, v\rangle$ with $m = (1 - \alpha/\beta)^{-1}$. -/
theorem reducedMetricEq_exp_neg_iff_bakryEmeryRicciDim {α β γ : ℝ} {f : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hβ : β ≠ 0) (hαβ : α ≠ β) (u v : TangentSpace I x) :
    ReducedMetricEq I α β γ (fun y ↦ Real.exp (-f y)) x u v ↔
      bakryEmeryRicciDim I f (horavaDimParam α β) x u v =
        (γ / horavaDimParam α β) * inner ℝ u v := by
  rw [reducedMetricEq_exp_neg_iff I hf u v, ← mul_bakryEmeryRicciDim_eq I hβ hαβ f x u v,
    ← mul_div_horavaDimParam_eq hβ hαβ (inner ℝ u v), mul_right_inj' hβ]

/-- **Inverse equivalence between the reduced metric equation and the $m$-Bakry–Émery
quasi-Einstein equation** under $f = -\log N$, for $\beta \ne 0$, $\alpha \ne \beta$, and
$N(x) \ne 0$. -/
theorem reducedMetricEq_neg_log_iff_bakryEmeryRicciDim {α β γ : ℝ} {N : M → ℝ} {x : M}
    (hN : ContMDiffAt I 𝓘(ℝ) 2 N x) (hNz : N x ≠ 0) (hβ : β ≠ 0) (hαβ : α ≠ β)
    (u v : TangentSpace I x) :
    ReducedMetricEq I α β γ N x u v ↔
      bakryEmeryRicciDim I (fun y ↦ -Real.log (N y)) (horavaDimParam α β) x u v =
        (γ / horavaDimParam α β) * inner ℝ u v := by
  rw [reducedMetricEq_neg_log_iff I hN hNz u v]
  dsimp only
  rw [← mul_bakryEmeryRicciDim_eq I hβ hαβ (fun y ↦ -Real.log (N y)) x u v,
    ← mul_div_horavaDimParam_eq hβ hαβ (inner ℝ u v), mul_right_inj' hβ]

/-- **Boundary equivalence at $\alpha = \beta$ ($m = \infty$ steady gradient Ricci soliton limit)**
under $N = e^{-f}$: when $\alpha = \beta \ne 0$, `ReducedMetricEq` holds at $(x, u, v)$ if and
only if $\mathrm{Ric}_f(u, v) = \mathrm{Ric}(u, v) + \mathrm{Hess}\,f(u, v) = 0$. -/
theorem reducedMetricEq_exp_neg_iff_bakryEmeryRicci_of_eq {α β γ : ℝ} {f : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hαβ : α = β) (hβ : β ≠ 0) (u v : TangentSpace I x) :
    ReducedMetricEq I α β γ (fun y ↦ Real.exp (-f y)) x u v ↔
      bakryEmeryRicci I f x u v = 0 := by
  rw [reducedMetricEq_exp_neg_iff I hf u v, hαβ, sub_self, zero_mul, add_zero, neg_zero, zero_mul,
    zero_mul, mul_eq_zero, or_iff_right hβ, bakryEmeryRicci_apply]

/-- **Boundary equivalence at $\alpha = \beta$ ($m = \infty$ steady gradient Ricci soliton limit)**
under $f = -\log N$: when $\alpha = \beta \ne 0$ and $N(x) \ne 0$, `ReducedMetricEq` holds at
$(x, u, v)$ if and only if $\mathrm{Ric}_{-\log N}(u, v) = 0$. -/
theorem reducedMetricEq_neg_log_iff_bakryEmeryRicci_of_eq {α β γ : ℝ} {N : M → ℝ} {x : M}
    (hN : ContMDiffAt I 𝓘(ℝ) 2 N x) (hNz : N x ≠ 0) (hαβ : α = β) (hβ : β ≠ 0)
    (u v : TangentSpace I x) :
    ReducedMetricEq I α β γ N x u v ↔
      bakryEmeryRicci I (fun y ↦ -Real.log (N y)) x u v = 0 := by
  rw [reducedMetricEq_neg_log_iff I hN hNz u v, hαβ]
  dsimp only
  rw [sub_self, zero_mul, add_zero, neg_zero, zero_mul, zero_mul, mul_eq_zero, or_iff_right hβ,
    bakryEmeryRicci_apply]

/-- Vanishing cosmological parameter ($\gamma = 0$) specialization under $N = e^{-f}$:
`ReducedMetricEq` forces the $m$-Bakry–Émery Ricci tensor $\mathrm{Ric}_f^m$ to vanish at
$(x, u, v)$. -/
theorem reducedMetricEq_exp_neg_zero_gamma_iff {α β : ℝ} {f : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hβ : β ≠ 0) (hαβ : α ≠ β) (u v : TangentSpace I x) :
    ReducedMetricEq I α β 0 (fun y ↦ Real.exp (-f y)) x u v ↔
      bakryEmeryRicciDim I f (horavaDimParam α β) x u v = 0 := by
  rw [reducedMetricEq_exp_neg_iff_bakryEmeryRicciDim I hf hβ hαβ u v, zero_div, zero_mul]

/-- Vanishing cosmological parameter ($\gamma = 0$) specialization under $f = -\log N$:
`ReducedMetricEq` forces $\mathrm{Ric}_{-\log N}^m$ to vanish at $(x, u, v)$. -/
theorem reducedMetricEq_neg_log_zero_gamma_iff {α β : ℝ} {N : M → ℝ} {x : M}
    (hN : ContMDiffAt I 𝓘(ℝ) 2 N x) (hNz : N x ≠ 0) (hβ : β ≠ 0) (hαβ : α ≠ β)
    (u v : TangentSpace I x) :
    ReducedMetricEq I α β 0 N x u v ↔
      bakryEmeryRicciDim I (fun y ↦ -Real.log (N y)) (horavaDimParam α β) x u v = 0 := by
  rw [reducedMetricEq_neg_log_iff_bakryEmeryRicciDim I hN hNz hβ hαβ u v, zero_div, zero_mul]

end QuasiEinsteinEquation

end Papers.arxiv_2609_38605
