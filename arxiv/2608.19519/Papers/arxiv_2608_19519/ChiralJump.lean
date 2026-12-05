module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parameshwar R. Pasnoori, "Beyond
   Integrability Preserving Renormalization-Group Protocol in Non-Hermitian Hamiltonians with
   Time-Dependent Interaction Strengths", arXiv:2608.19519 (v1),
   https://arxiv.org/abs/2608.19519v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19519.ElectronSymmetry
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Chiral Transport PDE and Distributional Jump Condition

Formalization of the moving-coordinate chiral transport PDE and the weak distributional
$\delta(x)$ Rankine–Hugoniot jump equivalence from Parameshwar R. Pasnoori, *Beyond Integrability
Preserving Renormalization-Group Protocol in Non-Hermitian Hamiltonians with Time-Dependent
Interaction Strengths*, `arXiv:2608.19519v1` (`main.tex:169-186`), under standard Lean axioms.

## Main declarations

- `movingCoord`, `movingCoord_def`, `movingCoord_apply`, `movingCoordCLM`,
  `movingCoordCLM_apply`, `movingCoordCLM_characteristic`, `hasDerivAt_chiralCharacteristic`,
  `fderiv_chiralWave_characteristic`, `chiralTransportPDE_of_differentiableAt`,
  `antisymmetrize_movingCoord`, `chiralTransportPDE_antisymmetrize`: moving chiral characteristic
  coordinates $z_j = x_j - t$, vanishing of the chiral derivative
  $\partial_t + \sum_{j=1}^N \partial_{x_j}$ on functions of $z$, and compatibility with fermionic
  antisymmetrization (`main.tex:169-176`).
- `piecewiseChiralWave`, `piecewiseChiralWave_def`, `piecewiseChiralWave_apply`,
  `piecewiseChiralWave_of_neg`, `piecewiseChiralWave_of_nonneg`, `partialT`, `partialT_def`,
  `partialT_apply`, `partialX`, `partialX_def`, `partialX_apply`: one-particle piecewise chiral
  amplitude across the impurity at $x = 0$ and test-function partial derivatives.
- `distributional_chiral_jump_split`, `distributional_chiral_jump`, `weakSchrodingerResidual`,
  `weakSchrodingerResidual_def`, `weak_schrodinger_eq_integral_identity`,
  `weak_schrodinger_eq_iff_jump`: weak distributional $\delta(x)$ chiral jump identity and
  pointwise Rankine–Hugoniot jump equivalence (`main.tex:169-186`).

## Source correspondence

Corresponds to `main.tex:169-186` of
`arXiv:2608.19519v1`.

## Formalization Notes

None for this module; see `README.md#formalization-notes` for paper-wide errata.
-/

public section

namespace Papers.arxiv_2608_19519

open MeasureTheory

section ChiralTransportPDE

/-- Moving chiral characteristic coordinates $z_j = x_j - t$. -/
def movingCoord {N : ℕ} (x : Fin N → ℝ) (t : ℝ) : Fin N → ℝ :=
  fun j ↦ x j - t

/-- Definitional expansion of `movingCoord`. -/
theorem movingCoord_def {N : ℕ} (x : Fin N → ℝ) (t : ℝ) :
    movingCoord x t = fun j ↦ x j - t := by
  rfl

/-- Pointwise evaluation of `movingCoord`. -/
@[simp]
theorem movingCoord_apply {N : ℕ} (x : Fin N → ℝ) (t : ℝ) (j : Fin N) :
    movingCoord x t j = x j - t := by
  rfl

/-- The moving coordinate map `(x, t) ↦ (fun j ↦ x j - t)` as a continuous `ℝ`-linear map. -/
noncomputable def movingCoordCLM (N : ℕ) : ((Fin N → ℝ) × ℝ) →L[ℝ] (Fin N → ℝ) :=
  ContinuousLinearMap.fst ℝ (Fin N → ℝ) ℝ -
    (ContinuousLinearMap.pi fun _ : Fin N ↦ ContinuousLinearMap.snd ℝ (Fin N → ℝ) ℝ)

/-- Pointwise evaluation of `movingCoordCLM`. -/
@[simp]
theorem movingCoordCLM_apply {N : ℕ} (p : (Fin N → ℝ) × ℝ) :
    movingCoordCLM N p = movingCoord p.1 p.2 := by
  rfl

/-- The chiral characteristic vector `((fun _ ↦ 1), 1)` lies in the kernel of `movingCoordCLM`. -/
theorem movingCoordCLM_characteristic (N : ℕ) :
    movingCoordCLM N (fun _ ↦ (1 : ℝ), (1 : ℝ)) = 0 := by
  ext j
  simp

/-- Along the chiral characteristic ray $s \mapsto (x + s \mathbf{1}, t + s)$, any function of the
moving coordinates $x_j - t$ is constant, so its $s$-derivative vanishes identically. -/
theorem hasDerivAt_chiralCharacteristic {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Fin N → ℝ) → E) (x : Fin N → ℝ) (t s₀ : ℝ) :
    HasDerivAt (fun s ↦ f (fun j ↦ (x j + s) - (t + s))) 0 s₀ := by
  have hconst : (fun s : ℝ ↦ f (fun j ↦ (x j + s) - (t + s))) =
      fun _ ↦ f (movingCoord x t) := by
    funext s; congr 1; funext j; rw [movingCoord_apply]; ring
  rw [hconst]
  exact hasDerivAt_const s₀ (f (movingCoord x t))

/-- The directional Fréchet derivative of $(x, t) \mapsto f(x_1 - t, \dots, x_N - t)$ along the
chiral characteristic vector $(\mathbf{1}, 1)$ vanishes whenever $f$ is differentiable at
`movingCoord x t`. -/
theorem fderiv_chiralWave_characteristic {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin N → ℝ) → E} {x : Fin N → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f (movingCoord x t)) :
    fderiv ℝ (fun p : (Fin N → ℝ) × ℝ ↦ f (movingCoord p.1 p.2)) (x, t)
      (fun _ ↦ (1 : ℝ), (1 : ℝ)) = 0 := by
  have hcomp :
      HasFDerivAt (fun p : (Fin N → ℝ) × ℝ ↦ f (movingCoord p.1 p.2))
        ((fderiv ℝ f (movingCoord x t)).comp (movingCoordCLM N)) (x, t) :=
    hf.hasFDerivAt.comp (x, t) (movingCoordCLM N).hasFDerivAt
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, movingCoordCLM_characteristic, map_zero]

/-- **Chiral Transport PDE**: every differentiable amplitude $f(x_1 - t, \dots, x_N - t)$ solves
$(\partial_t + \sum_{j=1}^N \partial_{x_j}) f(x - t \mathbf{1}) = 0$. -/
theorem chiralTransportPDE_of_differentiableAt {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin N → ℝ) → E} {x : Fin N → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f (movingCoord x t)) :
    deriv (fun s ↦ f (movingCoord x s)) t +
      ∑ j : Fin N, deriv (fun r ↦ f (movingCoord (Function.update x j r) t)) (x j) = 0 := by
  have hF : HasFDerivAt f (fderiv ℝ f (movingCoord x t)) (movingCoord x t) := hf.hasFDerivAt
  have ht_path : HasDerivAt (fun s : ℝ ↦ movingCoord x s) (fun _ ↦ (-1 : ℝ)) t := by
    rw [hasDerivAt_pi]
    exact fun j ↦ by simpa only [movingCoord_apply] using (hasDerivAt_id' t).const_sub (x j)
  have ht : HasDerivAt (fun s ↦ f (movingCoord x s))
      (fderiv ℝ f (movingCoord x t) (fun _ ↦ (-1 : ℝ))) t :=
    hF.comp_hasDerivAt t ht_path
  have hx : ∀ j : Fin N,
      HasDerivAt (fun r ↦ f (movingCoord (Function.update x j r) t))
        (fderiv ℝ f (movingCoord x t) (Pi.single j (1 : ℝ))) (x j) := by
    intro j
    have hpath : HasDerivAt (fun r : ℝ ↦ movingCoord (Function.update x j r) t)
        (Pi.single j (1 : ℝ)) (x j) := by
      rw [hasDerivAt_pi]
      intro k
      by_cases hkj : k = j
      · subst hkj
        simpa only [movingCoord_apply, Function.update_self, Pi.single_eq_same] using
          (hasDerivAt_id' (x k)).sub_const t
      · have hconst : (fun r : ℝ ↦ movingCoord (Function.update x j r) t k) =
            fun _ ↦ x k - t := funext fun r ↦ by
          simp [movingCoord_apply, Function.update_of_ne hkj]
        rw [hconst, Pi.single_eq_of_ne hkj]
        exact hasDerivAt_const (x j) (x k - t)
    have hF' : HasFDerivAt f (fderiv ℝ f (movingCoord x t))
        (movingCoord (Function.update x j (x j)) t) := by rwa [Function.update_eq_self]
    exact hF'.comp_hasDerivAt (x j) hpath
  rw [ht.deriv]
  have hxsum :
      ∑ j : Fin N, deriv (fun r ↦ f (movingCoord (Function.update x j r) t)) (x j) =
        ∑ j : Fin N, fderiv ℝ f (movingCoord x t) (Pi.single j (1 : ℝ)) :=
    Finset.sum_congr rfl fun j _ ↦ (hx j).deriv
  have hones : (∑ j : Fin N, Pi.single j (1 : ℝ)) = fun _ ↦ (1 : ℝ) := by ext k; simp
  have hzero : (fun _ : Fin N ↦ (-1 : ℝ)) + (fun _ ↦ (1 : ℝ)) = 0 := by ext k; simp
  rw [hxsum, ← map_sum, hones, ← map_add, hzero, map_zero]

/-- Antisymmetrization commutes with shifting by moving coordinates. -/
theorem antisymmetrize_movingCoord {N : ℕ}
    (f : (Fin N → ℝ) → QuantumInformation.QubitSpace (N + 1)) (x : Fin N → ℝ) (t : ℝ) :
    antisymmetrize (fun y ↦ f (movingCoord y t)) x = antisymmetrize f (movingCoord x t) := by
  simp only [antisymmetrize_apply, wavefunctionPermAction_apply, movingCoord_def]

/-- **Antisymmetrized Chiral Transport PDE**: if $f$ is differentiable at all permuted moving
coordinates, then $\mathcal{A}(f(\cdot - t\mathbf{1}))$ solves the chiral transport equation
$(\partial_t + \sum_{j=1}^N \partial_{x_j}) \mathcal{A}F = 0$. -/
theorem chiralTransportPDE_antisymmetrize {N : ℕ}
    {f : (Fin N → ℝ) → QuantumInformation.QubitSpace (N + 1)} {x : Fin N → ℝ} {t : ℝ}
    (hf : ∀ π : Equiv.Perm (Fin N), DifferentiableAt ℝ f (fun j ↦ x (π j) - t)) :
    deriv (fun s ↦ antisymmetrize (fun y ↦ f (movingCoord y s)) x) t +
      ∑ j : Fin N,
        deriv (fun r ↦ antisymmetrize (fun y ↦ f (movingCoord y t))
          (Function.update x j r)) (x j) = 0 := by
  have heq_t : (fun s ↦ antisymmetrize (fun y ↦ f (movingCoord y s)) x) =
      fun s ↦ antisymmetrize f (movingCoord x s) :=
    funext fun s ↦ antisymmetrize_movingCoord f x s
  have heq_x : ∀ j : Fin N,
      (fun r ↦ antisymmetrize (fun y ↦ f (movingCoord y t)) (Function.update x j r)) =
        fun r ↦ antisymmetrize f (movingCoord (Function.update x j r) t) :=
    fun j ↦ funext fun r ↦ antisymmetrize_movingCoord f (Function.update x j r) t
  rw [heq_t]
  simp_rw [heq_x]
  refine chiralTransportPDE_of_differentiableAt (f := antisymmetrize f) ?_
  have hperm_diff : ∀ π : Equiv.Perm (Fin N),
      DifferentiableAt ℝ
        (fun z : Fin N → ℝ ↦
          (Equiv.Perm.sign π : ℂ) •
            QuantumInformation.sitePermOp (electronSitePerm π) (f (fun j ↦ z (π j))))
        (movingCoord x t) := by
    intro π
    let Lπ : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
      ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.proj (π j)
    have hLpt : Lπ (movingCoord x t) = fun j ↦ x (π j) - t := by
      ext j; simp [Lπ, movingCoord_apply]
    have hfπ : DifferentiableAt ℝ (fun z : Fin N → ℝ ↦ f (Lπ z)) (movingCoord x t) :=
      (hLpt ▸ hf π).comp (movingCoord x t) Lπ.differentiableAt
    have hLπ_eq : (fun z : Fin N → ℝ ↦ f (Lπ z)) = fun z ↦ f (fun j ↦ z (π j)) := rfl
    have hcomp1 : DifferentiableAt ℝ (fun z : Fin N → ℝ ↦ f (fun j ↦ z (π j)))
        (movingCoord x t) := by rwa [hLπ_eq] at hfπ
    let Uπ : QuantumInformation.QubitSpace (N + 1) →L[ℝ]
        QuantumInformation.QubitSpace (N + 1) :=
      (QuantumInformation.sitePermLinearIsometryEquiv
        (electronSitePerm π)).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
    have hcomp2 := Uπ.differentiableAt.comp (movingCoord x t) hcomp1
    have hUπ_eq :
        (⇑Uπ ∘ fun z : Fin N → ℝ ↦ f (fun j ↦ z (π j))) =
          fun z ↦ QuantumInformation.sitePermOp (electronSitePerm π) (f (fun j ↦ z (π j))) :=
      funext fun z ↦ by simp [Uπ]
    rw [hUπ_eq] at hcomp2
    let Sπ : QuantumInformation.QubitSpace (N + 1) →L[ℝ]
        QuantumInformation.QubitSpace (N + 1) :=
      ((Equiv.Perm.sign π : ℂ) • ContinuousLinearMap.id ℂ _).restrictScalars ℝ
    exact Sπ.differentiableAt.comp (movingCoord x t) hcomp2
  have hsum_diff : DifferentiableAt ℝ
      (fun z ↦ ∑ π : Equiv.Perm (Fin N),
        (Equiv.Perm.sign π : ℂ) • wavefunctionPermAction π f z) (movingCoord x t) := by
    simpa only [wavefunctionPermAction_apply] using
      DifferentiableAt.fun_sum fun π _ ↦ hperm_diff π
  let Sc : QuantumInformation.QubitSpace (N + 1) →L[ℝ]
      QuantumInformation.QubitSpace (N + 1) :=
    ((1 / (Nat.factorial N : ℂ)) • ContinuousLinearMap.id ℂ _).restrictScalars ℝ
  have hres := Sc.differentiableAt.comp (movingCoord x t) hsum_diff
  rwa [antisymmetrize_def]

end ChiralTransportPDE

section DistributionalJump

/-- One-particle piecewise chiral wavefunction with impurity at $x = 0$:
`fL (x - t)` on the left ($x < 0$) and `fR (x - t)` on the right ($x \ge 0$). -/
noncomputable def piecewiseChiralWave (fL fR : ℝ → QuantumInformation.QubitSpace 2)
    (x t : ℝ) : QuantumInformation.QubitSpace 2 :=
  if x < 0 then fL (x - t) else fR (x - t)

/-- Function-level definitional expansion of `piecewiseChiralWave`. -/
theorem piecewiseChiralWave_def (fL fR : ℝ → QuantumInformation.QubitSpace 2) :
    piecewiseChiralWave fL fR = fun x t ↦ if x < 0 then fL (x - t) else fR (x - t) := by
  rfl

/-- Pointwise evaluation of `piecewiseChiralWave`. -/
@[simp]
theorem piecewiseChiralWave_apply (fL fR : ℝ → QuantumInformation.QubitSpace 2) (x t : ℝ) :
    piecewiseChiralWave fL fR x t = if x < 0 then fL (x - t) else fR (x - t) := by
  rfl

/-- Left branch of `piecewiseChiralWave` for `x < 0`. -/
theorem piecewiseChiralWave_of_neg (fL fR : ℝ → QuantumInformation.QubitSpace 2)
    {x : ℝ} (hx : x < 0) (t : ℝ) :
    piecewiseChiralWave fL fR x t = fL (x - t) := by
  rw [piecewiseChiralWave_apply]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- Right branch of `piecewiseChiralWave` for `0 ≤ x`. -/
theorem piecewiseChiralWave_of_nonneg (fL fR : ℝ → QuantumInformation.QubitSpace 2)
    {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    piecewiseChiralWave fL fR x t = fR (x - t) := by
  rw [piecewiseChiralWave_apply]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)

/-- Time partial derivative $\partial_t \varphi(x, t)$. -/
noncomputable def partialT (φ : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  deriv (φ x) t

/-- Spatial partial derivative $\partial_x \varphi(x, t)$. -/
noncomputable def partialX (φ : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  deriv (fun y ↦ φ y t) x

/-- Definitional expansion of `partialT`. -/
theorem partialT_def (φ : ℝ → ℝ → ℂ) :
    partialT φ = fun x t ↦ deriv (φ x) t := by
  rfl

/-- Pointwise evaluation of `partialT`. -/
@[simp]
theorem partialT_apply (φ : ℝ → ℝ → ℂ) (x t : ℝ) :
    partialT φ x t = deriv (φ x) t := by
  rfl

/-- Definitional expansion of `partialX`. -/
theorem partialX_def (φ : ℝ → ℝ → ℂ) :
    partialX φ = fun x t ↦ deriv (fun y ↦ φ y t) x := by
  rfl

/-- Pointwise evaluation of `partialX`. -/
@[simp]
theorem partialX_apply (φ : ℝ → ℝ → ℂ) (x t : ℝ) :
    partialX φ x t = deriv (fun y ↦ φ y t) x := by
  rfl

private lemma hasDerivAt_partialX_of_contDiff {φ : ℝ → ℝ → ℂ}
    (hφ : ContDiff ℝ 1 (Function.uncurry φ)) (x t : ℝ) :
    HasDerivAt (fun y ↦ φ y t)
      (fderiv ℝ (Function.uncurry φ) (x, t) ((1 : ℝ), (0 : ℝ))) x := by
  have hF := (hφ.differentiable one_ne_zero (x, t)).hasFDerivAt
  have hpath : HasDerivAt (fun y : ℝ ↦ (y, t)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
  exact hF.comp_hasDerivAt x hpath

private lemma hasDerivAt_partialT_of_contDiff {φ : ℝ → ℝ → ℂ}
    (hφ : ContDiff ℝ 1 (Function.uncurry φ)) (x t : ℝ) :
    HasDerivAt (φ x) (fderiv ℝ (Function.uncurry φ) (x, t) ((0 : ℝ), (1 : ℝ))) t := by
  have hF := (hφ.differentiable one_ne_zero (x, t)).hasFDerivAt
  have hpath : HasDerivAt (fun s : ℝ ↦ (x, s)) ((0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  exact hF.comp_hasDerivAt t hpath

private lemma continuous_partialX_of_contDiff {φ : ℝ → ℝ → ℂ}
    (hφ : ContDiff ℝ 1 (Function.uncurry φ)) :
    Continuous (fun p : ℝ × ℝ ↦ partialX φ p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ partialX φ p.1 p.2) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry φ) p ((1 : ℝ), (0 : ℝ)) := by
    funext p
    rw [partialX_apply, (hasDerivAt_partialX_of_contDiff hφ p.1 p.2).deriv]
  rw [heq]
  exact (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma continuous_partialT_of_contDiff {φ : ℝ → ℝ → ℂ}
    (hφ : ContDiff ℝ 1 (Function.uncurry φ)) :
    Continuous (fun p : ℝ × ℝ ↦ partialT φ p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ partialT φ p.1 p.2) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry φ) p ((0 : ℝ), (1 : ℝ)) := by
    funext p
    rw [partialT_apply, (hasDerivAt_partialT_of_contDiff hφ p.1 p.2).deriv]
  rw [heq]
  exact (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma continuous_deriv_of_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ 1 f) : Continuous (deriv f) := by
  have heq : deriv f = fun z ↦ fderiv ℝ f z (1 : ℝ) := by
    funext z
    have hF := (hf.differentiable one_ne_zero z).hasFDerivAt
    exact hF.hasDerivAt.deriv
  rw [heq]
  exact (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma hasDerivAt_x_smul_chiral {φ : ℝ → ℝ → ℂ}
    (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    {f : ℝ → QuantumInformation.QubitSpace 2} (hf : ContDiff ℝ 1 f) (x t : ℝ) :
    HasDerivAt (fun y ↦ φ y t • f (y - t))
      (partialX φ x t • f (x - t) + φ x t • deriv f (x - t)) x := by
  have h1 : HasDerivAt (fun y ↦ φ y t) (partialX φ x t) x := by
    rw [partialX_apply, (hasDerivAt_partialX_of_contDiff hφ x t).deriv]
    exact hasDerivAt_partialX_of_contDiff hφ x t
  have h2 : HasDerivAt (fun y ↦ f (y - t)) (deriv f (x - t)) x := by
    have hf' := (hf.differentiable one_ne_zero (x - t)).hasDerivAt
    have hsub : HasDerivAt (fun y : ℝ ↦ y - t) 1 x := (hasDerivAt_id' x).sub_const t
    simpa using! hf'.scomp x hsub
  simpa [add_comm] using! h1.fun_smul h2

private lemma hasDerivAt_t_smul_chiral {φ : ℝ → ℝ → ℂ}
    (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    {f : ℝ → QuantumInformation.QubitSpace 2} (hf : ContDiff ℝ 1 f) (x t : ℝ) :
    HasDerivAt (fun s ↦ φ x s • f (x - s))
      (partialT φ x t • f (x - t) - φ x t • deriv f (x - t)) t := by
  have h1 : HasDerivAt (φ x) (partialT φ x t) t := by
    rw [partialT_apply, (hasDerivAt_partialT_of_contDiff hφ x t).deriv]
    exact hasDerivAt_partialT_of_contDiff hφ x t
  have h2 : HasDerivAt (fun s ↦ f (x - s)) (-deriv f (x - t)) t := by
    have hf' := (hf.differentiable one_ne_zero (x - t)).hasDerivAt
    have hsub : HasDerivAt (fun s : ℝ ↦ x - s) (-1) t := (hasDerivAt_id' t).const_sub x
    simpa using! hf'.scomp t hsub
  simpa [sub_eq_add_neg, smul_neg, add_comm] using! h1.fun_smul h2

private lemma chiral_ibp_single_branch
    {φ : ℝ → ℝ → ℂ} (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    {f : ℝ → QuantumInformation.QubitSpace 2} (hf : ContDiff ℝ 1 f)
    {a b T : ℝ} (hT : ∀ x, φ x (-T) = 0 ∧ φ x T = 0) :
    ∫ t in (-T)..T, ∫ x in a..b, (partialT φ x t + partialX φ x t) • f (x - t) =
      ∫ t in (-T)..T, (φ b t • f (b - t) - φ a t • f (a - t)) := by
  let gT : ℝ → ℝ → QuantumInformation.QubitSpace 2 :=
    fun t x ↦ partialT φ x t • f (x - t) - φ x t • deriv f (x - t)
  let gX : ℝ → ℝ → QuantumInformation.QubitSpace 2 :=
    fun t x ↦ partialX φ x t • f (x - t) + φ x t • deriv f (x - t)
  have hφ_cont : Continuous (Function.uncurry φ) := hφ.continuous
  have hf_cont : Continuous f := hf.continuous
  have hf'_cont : Continuous (deriv f) := continuous_deriv_of_contDiff hf
  have hpT_cont : Continuous (fun p : ℝ × ℝ ↦ partialT φ p.1 p.2) :=
    continuous_partialT_of_contDiff hφ
  have hpX_cont : Continuous (fun p : ℝ × ℝ ↦ partialX φ p.1 p.2) :=
    continuous_partialX_of_contDiff hφ
  have hgT_cont : Continuous (Function.uncurry gT) := by
    have h1 : Continuous (fun p : ℝ × ℝ ↦
        partialT φ p.2 p.1 • f (p.2 - p.1)) :=
      (hpT_cont.comp continuous_swap).smul
        (hf_cont.comp (continuous_snd.sub continuous_fst))
    have h2 : Continuous (fun p : ℝ × ℝ ↦
        φ p.2 p.1 • deriv f (p.2 - p.1)) :=
      (hφ_cont.comp continuous_swap).smul
        (hf'_cont.comp (continuous_snd.sub continuous_fst))
    exact h1.sub h2
  have hgX_cont : Continuous (Function.uncurry gX) := by
    have h1 : Continuous (fun p : ℝ × ℝ ↦
        partialX φ p.2 p.1 • f (p.2 - p.1)) :=
      (hpX_cont.comp continuous_swap).smul
        (hf_cont.comp (continuous_snd.sub continuous_fst))
    have h2 : Continuous (fun p : ℝ × ℝ ↦
        φ p.2 p.1 • deriv f (p.2 - p.1)) :=
      (hφ_cont.comp continuous_swap).smul
        (hf'_cont.comp (continuous_snd.sub continuous_fst))
    exact h1.add h2
  have hsplit_inner : ∀ t : ℝ,
      ∫ x in a..b, (partialT φ x t + partialX φ x t) • f (x - t) =
        (∫ x in a..b, gT t x) + ∫ x in a..b, gX t x := by
    intro t
    have hsum_eq :
        (fun x ↦ (partialT φ x t + partialX φ x t) • f (x - t)) =
          fun x ↦ gT t x + gX t x := funext fun x ↦ by simp only [gT, gX, add_smul]; abel
    have hT_int : IntervalIntegrable (gT t) volume a b :=
      (hgT_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b
    have hX_int : IntervalIntegrable (gX t) volume a b :=
      (hgX_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b
    rw [hsum_eq, intervalIntegral.integral_add hT_int hX_int]
  simp_rw [hsplit_inner]
  have houterT_int : IntervalIntegrable (fun t ↦ ∫ x in a..b, gT t x) volume (-T) T :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hgT_cont a b).intervalIntegrable (-T) T
  have houterX_int : IntervalIntegrable (fun t ↦ ∫ x in a..b, gX t x) volume (-T) T :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hgX_cont a b).intervalIntegrable (-T) T
  rw [intervalIntegral.integral_add houterT_int houterX_int]
  have hT_zero : ∫ t in (-T)..T, ∫ x in a..b, gT t x = 0 := by
    have hcompact : IsCompact (Set.uIcc (-T) T ×ˢ Set.uIcc a b) :=
      isCompact_uIcc.prod isCompact_uIcc
    have hon : IntegrableOn (Function.uncurry gT) (Set.uIoc (-T) T ×ˢ Set.uIoc a b) :=
      (hgT_cont.continuousOn.integrableOn_compact hcompact).mono_set
        (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
    rw [intervalIntegral_intervalIntegral_swap hon]
    have hinner_zero : ∀ x : ℝ, ∫ t in (-T)..T, gT t x = 0 := by
      intro x
      have hint : IntervalIntegrable (fun t ↦ gT t x) volume (-T) T :=
        (hgT_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable (-T) T
      have hderiv : ∀ t ∈ Set.uIcc (-T) T,
          HasDerivAt (fun s ↦ φ x s • f (x - s)) (gT t x) t :=
        fun t _ ↦ hasDerivAt_t_smul_chiral hφ hf x t
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
        (hT x).1, (hT x).2, zero_smul, zero_smul, sub_zero]
    simp [hinner_zero]
  have hX_eval : ∀ t : ℝ,
      ∫ x in a..b, gX t x = φ b t • f (b - t) - φ a t • f (a - t) := by
    intro t
    have hint : IntervalIntegrable (gX t) volume a b :=
      (hgX_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b
    have hderiv : ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun y ↦ φ y t • f (y - t)) (gX t x) x :=
      fun x _ ↦ hasDerivAt_x_smul_chiral hφ hf x t
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hT_zero, zero_add]
  exact intervalIntegral.integral_congr fun t _ ↦ hX_eval t

/-- **Exact split distributional chiral jump identity**: integrating
$(\partial_t + \partial_x)\varphi$ against left and right $C^1$ chiral waves on
$[-M, 0] \times [-T, T]$ and $[0, M] \times [-T, T]$ yields the boundary jump at $x = 0$:
$$-\int_{-T}^T \varphi(0, t)\big(f_R(-t) - f_L(-t)\big)\,dt.$$ -/
theorem distributional_chiral_jump_split
    {fL fR : ℝ → QuantumInformation.QubitSpace 2} (hfL : ContDiff ℝ 1 fL)
    (hfR : ContDiff ℝ 1 fR) {φ : ℝ → ℝ → ℂ} (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    {M T : ℝ} (hφX : ∀ t, φ (-M) t = 0 ∧ φ M t = 0)
    (hφT : ∀ x, φ x (-T) = 0 ∧ φ x T = 0) :
    ∫ t in (-T)..T,
        ((∫ x in (-M)..0, (partialT φ x t + partialX φ x t) • fL (x - t)) +
          (∫ x in (0 : ℝ)..M,
            (partialT φ x t + partialX φ x t) • fR (x - t))) =
      -∫ t in (-T)..T, φ 0 t • (fR (-t) - fL (-t)) := by
  have hL := chiral_ibp_single_branch hφ hfL (a := -M) (b := 0) hφT
  have hR := chiral_ibp_single_branch hφ hfR (a := (0 : ℝ)) (b := M) hφT
  have hL_bd : ∀ t : ℝ, φ 0 t • fL (0 - t) - φ (-M) t • fL (-M - t) = φ 0 t • fL (-t) :=
    fun t ↦ by rw [(hφX t).1, zero_smul, sub_zero, zero_sub]
  have hR_bd : ∀ t : ℝ, φ M t • fR (M - t) - φ 0 t • fR (0 - t) = -(φ 0 t • fR (-t)) :=
    fun t ↦ by rw [(hφX t).2, zero_smul, zero_sub, zero_sub]
  have hcontL : Continuous (fun t ↦ ∫ x in (-M)..0,
      (partialT φ x t + partialX φ x t) • fL (x - t)) := by
    have hcont : Continuous (fun p : ℝ × ℝ ↦
        (partialT φ p.2 p.1 + partialX φ p.2 p.1) • fL (p.2 - p.1)) :=
      ((continuous_partialT_of_contDiff hφ).comp continuous_swap |>.add
        ((continuous_partialX_of_contDiff hφ).comp continuous_swap)).smul
        (hfL.continuous.comp (continuous_snd.sub continuous_fst))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont (-M) 0
  have hcontR : Continuous (fun t ↦ ∫ x in (0 : ℝ)..M,
      (partialT φ x t + partialX φ x t) • fR (x - t)) := by
    have hcont : Continuous (fun p : ℝ × ℝ ↦
        (partialT φ p.2 p.1 + partialX φ p.2 p.1) • fR (p.2 - p.1)) :=
      ((continuous_partialT_of_contDiff hφ).comp continuous_swap |>.add
        ((continuous_partialX_of_contDiff hφ).comp continuous_swap)).smul
        (hfR.continuous.comp (continuous_snd.sub continuous_fst))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont 0 M
  rw [intervalIntegral.integral_add (hcontL.intervalIntegrable (-T) T)
    (hcontR.intervalIntegrable (-T) T), hL, hR]
  have hL' : ∫ t in (-T)..T, (φ 0 t • fL (0 - t) - φ (-M) t • fL (-M - t)) =
      ∫ t in (-T)..T, φ 0 t • fL (-t) := intervalIntegral.integral_congr fun t _ ↦ hL_bd t
  have hR' : ∫ t in (-T)..T, (φ M t • fR (M - t) - φ 0 t • fR (0 - t)) =
      ∫ t in (-T)..T, -(φ 0 t • fR (-t)) := intervalIntegral.integral_congr fun t _ ↦ hR_bd t
  rw [hL', hR']
  have hφ_t : Continuous (fun t ↦ φ 0 t) :=
    hφ.continuous.comp (continuous_const.prodMk continuous_id)
  have hintL : IntervalIntegrable (fun t ↦ φ 0 t • fL (-t)) volume (-T) T :=
    (hφ_t.smul (hfL.continuous.comp continuous_neg)).intervalIntegrable (-T) T
  have hintR : IntervalIntegrable (fun t ↦ -(φ 0 t • fR (-t))) volume (-T) T :=
    (hφ_t.smul (hfR.continuous.comp continuous_neg)).neg.intervalIntegrable (-T) T
  rw [← intervalIntegral.integral_add hintL hintR, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [smul_sub]
  abel

private lemma integral_piecewiseChiralWave_split
    {fL fR : ℝ → QuantumInformation.QubitSpace 2} (hfL : ContDiff ℝ 1 fL)
    (hfR : ContDiff ℝ 1 fR) {φ : ℝ → ℝ → ℂ} (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    {M : ℝ} (hM : 0 < M) (t : ℝ) :
    ∫ x in (-M)..M,
        (partialT φ x t + partialX φ x t) • piecewiseChiralWave fL fR x t =
      (∫ x in (-M)..0, (partialT φ x t + partialX φ x t) • fL (x - t)) +
        (∫ x in (0 : ℝ)..M, (partialT φ x t + partialX φ x t) • fR (x - t)) := by
  have hp_cont : Continuous (fun x ↦ partialT φ x t + partialX φ x t) :=
    ((continuous_partialT_of_contDiff hφ).comp (continuous_id.prodMk continuous_const)).add
      ((continuous_partialX_of_contDiff hφ).comp (continuous_id.prodMk continuous_const))
  have hcontL : Continuous (fun x ↦ (partialT φ x t + partialX φ x t) • fL (x - t)) :=
    hp_cont.smul (hfL.continuous.comp (continuous_id.sub continuous_const))
  have hcontR : Continuous (fun x ↦ (partialT φ x t + partialX φ x t) • fR (x - t)) :=
    hp_cont.smul (hfR.continuous.comp (continuous_id.sub continuous_const))
  have haeL : ∀ᵐ x ∂volume.restrict (Set.uIoc (-M) 0),
      (partialT φ x t + partialX φ x t) • piecewiseChiralWave fL fR x t =
        (partialT φ x t + partialX φ x t) • fL (x - t) := by
    have hlt_ae : ∀ᵐ x ∂volume.restrict (Set.uIoc (-M) 0), x < 0 := by
      rw [Set.uIoc_of_le (neg_nonpos.mpr hM.le), ae_restrict_iff' measurableSet_Ioc]
      have hne0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := ae_iff.mpr (by simp)
      filter_upwards [hne0] with x hx hmem
      exact lt_of_le_of_ne hmem.2 hx
    filter_upwards [hlt_ae] with x hx
    rw [piecewiseChiralWave_of_neg fL fR hx t]
  have heqR : Set.EqOn
      (fun x ↦ (partialT φ x t + partialX φ x t) • piecewiseChiralWave fL fR x t)
      (fun x ↦ (partialT φ x t + partialX φ x t) • fR (x - t))
      (Set.uIcc (0 : ℝ) M) := by
    intro x hx
    rw [Set.uIcc_of_le hM.le] at hx
    dsimp only
    rw [piecewiseChiralWave_of_nonneg fL fR hx.1 t]
  have hintL : IntervalIntegrable
      (fun x ↦ (partialT φ x t + partialX φ x t) • piecewiseChiralWave fL fR x t)
      volume (-M) 0 :=
    (hcontL.intervalIntegrable (-M) 0).congr_ae (haeL.mono fun _ h ↦ h.symm)
  have hintR : IntervalIntegrable
      (fun x ↦ (partialT φ x t + partialX φ x t) • piecewiseChiralWave fL fR x t)
      volume 0 M :=
    (hcontR.intervalIntegrable 0 M).congr
      (fun x hx ↦ (heqR (Set.uIoc_subset_uIcc hx)).symm)
  rw [← intervalIntegral.integral_add_adjacent_intervals hintL hintR]
  congr 1
  · exact intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict haeL)
  · exact intervalIntegral.integral_congr heqR

/-- **Distributional $\delta(x)$ chiral jump identity** for `piecewiseChiralWave`:
$$-\int_{-T}^T \int_{-M}^M (\partial_t \varphi + \partial_x \varphi)\,\Psi(x, t)\,dx\,dt
  = \int_{-T}^T \varphi(0, t)\big(f_R(-t) - f_L(-t)\big)\,dt.$$ -/
theorem distributional_chiral_jump
    {fL fR : ℝ → QuantumInformation.QubitSpace 2} (hfL : ContDiff ℝ 1 fL)
    (hfR : ContDiff ℝ 1 fR) {φ : ℝ → ℝ → ℂ} (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    {M T : ℝ} (hM : 0 < M) (hφX : ∀ t, φ (-M) t = 0 ∧ φ M t = 0)
    (hφT : ∀ x, φ x (-T) = 0 ∧ φ x T = 0) :
    -∫ t in (-T)..T,
        ∫ x in (-M)..M,
          (partialT φ x t + partialX φ x t) • piecewiseChiralWave fL fR x t =
      ∫ t in (-T)..T, φ 0 t • (fR (-t) - fL (-t)) := by
  have hcongr :
      ∫ t in (-T)..T,
          ∫ x in (-M)..M,
            (partialT φ x t + partialX φ x t) • piecewiseChiralWave fL fR x t =
        ∫ t in (-T)..T,
          ((∫ x in (-M)..0, (partialT φ x t + partialX φ x t) • fL (x - t)) +
            (∫ x in (0 : ℝ)..M, (partialT φ x t + partialX φ x t) • fR (x - t))) :=
    intervalIntegral.integral_congr fun t _ ↦
      integral_piecewiseChiralWave_split hfL hfR hφ hM t
  rw [hcongr, distributional_chiral_jump_split hfL hfR hφ hφX hφT, neg_neg]

/-- Weak Schrödinger residual pairing `-i(∂_t + ∂_x) Ψ + λ(t) δ(x) H_{1,0} Ψ` (with
symmetric point regularization $\Psi(0, t) = \frac{1}{2}(f_R(-t) + f_L(-t))$) against a test
function `φ` on `[-M, M] × [-T, T]`. -/
noncomputable def weakSchrodingerResidual
    (fL fR : ℝ → QuantumInformation.QubitSpace 2) (lam : ℝ → ℂ) (M T : ℝ)
    (φ : ℝ → ℝ → ℂ) : QuantumInformation.QubitSpace 2 :=
  Complex.I • (∫ t in (-T)..T,
    ∫ x in (-M)..M, (partialT φ x t + partialX φ x t) • piecewiseChiralWave fL fR x t) +
    ∫ t in (-T)..T,
      φ 0 t • ((lam t / 2) • QuantumInformation.heisenbergSpinOp (1 : Fin 2) 0)
        (fR (-t) + fL (-t))

/-- Definitional expansion of `weakSchrodingerResidual`. -/
theorem weakSchrodingerResidual_def
    (fL fR : ℝ → QuantumInformation.QubitSpace 2) (lam : ℝ → ℂ) (M T : ℝ)
    (φ : ℝ → ℝ → ℂ) :
    weakSchrodingerResidual fL fR lam M T φ =
      Complex.I • (∫ t in (-T)..T,
        ∫ x in (-M)..M, (partialT φ x t + partialX φ x t) • piecewiseChiralWave fL fR x t) +
        ∫ t in (-T)..T,
          φ 0 t • ((lam t / 2) • QuantumInformation.heisenbergSpinOp (1 : Fin 2) 0)
            (fR (-t) + fL (-t)) := by
  rfl

/-- Exact reduction of `weakSchrodingerResidual` to a boundary line integral along $x = 0$. -/
theorem weak_schrodinger_eq_integral_identity
    {fL fR : ℝ → QuantumInformation.QubitSpace 2} (hfL : ContDiff ℝ 1 fL)
    (hfR : ContDiff ℝ 1 fR) {lam : ℝ → ℂ} (hlam : Continuous lam)
    {φ : ℝ → ℝ → ℂ} (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    {M T : ℝ} (hM : 0 < M) (hφX : ∀ t, φ (-M) t = 0 ∧ φ M t = 0)
    (hφT : ∀ x, φ x (-T) = 0 ∧ φ x T = 0) :
    weakSchrodingerResidual fL fR lam M T φ =
      ∫ t in (-T)..T,
        φ 0 t • (-Complex.I • (fR (-t) - fL (-t)) +
          ((lam t / 2) • QuantumInformation.heisenbergSpinOp (1 : Fin 2) 0)
            (fR (-t) + fL (-t))) := by
  rw [weakSchrodingerResidual_def]
  have hjump :
      ∫ t in (-T)..T,
          ∫ x in (-M)..M,
            (partialT φ x t + partialX φ x t) • piecewiseChiralWave fL fR x t =
        -∫ t in (-T)..T, φ 0 t • (fR (-t) - fL (-t)) := by
    simpa using congrArg Neg.neg (distributional_chiral_jump hfL hfR hφ hM hφX hφT)
  rw [hjump, smul_neg, ← intervalIntegral.integral_smul]
  have hφ0_cont : Continuous (fun t ↦ φ 0 t) :=
    hφ.continuous.comp (continuous_const.prodMk continuous_id)
  have hint1 : IntervalIntegrable
      (fun t ↦ -(Complex.I • (φ 0 t • (fR (-t) - fL (-t))))) volume (-T) T :=
    (((hφ0_cont.smul ((hfR.continuous.comp continuous_neg).sub
      (hfL.continuous.comp continuous_neg))).const_smul Complex.I).neg).intervalIntegrable (-T) T
  let H10 : QuantumInformation.QubitSpace 2 →L[ℝ] QuantumInformation.QubitSpace 2 :=
    (QuantumInformation.heisenbergSpinOp (1 : Fin 2) 0).toContinuousLinearMap.restrictScalars ℝ
  have hH_cont : Continuous (fun t ↦
      ((lam t / 2) • QuantumInformation.heisenbergSpinOp (1 : Fin 2) 0)
        (fR (-t) + fL (-t))) := by
    have heq : (fun t ↦
        ((lam t / 2) • QuantumInformation.heisenbergSpinOp (1 : Fin 2) 0)
          (fR (-t) + fL (-t))) =
        fun t ↦ (lam t / 2) • H10 (fR (-t) + fL (-t)) := funext fun _ ↦ rfl
    rw [heq]
    exact (hlam.div_const 2).smul
      (H10.continuous.comp ((hfR.continuous.comp continuous_neg).add
        (hfL.continuous.comp continuous_neg)))
  have hint2 : IntervalIntegrable
      (fun t ↦ φ 0 t • ((lam t / 2) • QuantumInformation.heisenbergSpinOp (1 : Fin 2) 0)
        (fR (-t) + fL (-t))) volume (-T) T :=
    (hφ0_cont.smul hH_cont).intervalIntegrable (-T) T
  rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_add hint1 hint2]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [smul_add, smul_comm Complex.I (φ 0 t), neg_smul, smul_neg]

/-- **Rankine–Hugoniot Point-Interaction Equivalence**: for $C^1$ chiral amplitudes $f_L, f_R$ and
continuous coupling $\lambda(t)$, the weak Schrödinger residual vanishes for all compactly
supported $C^1$ test functions $\varphi$ if and only if the pointwise jump condition
$$-i\big(f_R(-t) - f_L(-t)\big) + \frac{\lambda(t)}{2} H_{1,0}\big(f_R(-t) + f_L(-t)\big) = 0$$
holds for all $t \in \mathbb{R}$. -/
theorem weak_schrodinger_eq_iff_jump
    {fL fR : ℝ → QuantumInformation.QubitSpace 2} (hfL : ContDiff ℝ 1 fL)
    (hfR : ContDiff ℝ 1 fR) {lam : ℝ → ℂ} (hlam : Continuous lam) :
    (∀ M T : ℝ, 0 < M → 0 < T → ∀ φ : ℝ → ℝ → ℂ,
      ContDiff ℝ 1 (Function.uncurry φ) →
      (∀ t, φ (-M) t = 0 ∧ φ M t = 0) →
      (∀ x, φ x (-T) = 0 ∧ φ x T = 0) →
      weakSchrodingerResidual fL fR lam M T φ = 0) ↔
    (∀ t : ℝ,
      -Complex.I • (fR (-t) - fL (-t)) +
        ((lam t / 2) • QuantumInformation.heisenbergSpinOp (1 : Fin 2) 0)
          (fR (-t) + fL (-t)) = 0) := by
  constructor
  · intro hweak t₀
    by_contra hne
    let G : ℝ → QuantumInformation.QubitSpace 2 := fun t ↦
      -Complex.I • (fR (-t) - fL (-t)) +
        ((lam t / 2) • QuantumInformation.heisenbergSpinOp (1 : Fin 2) 0)
          (fR (-t) + fL (-t))
    let H10 : QuantumInformation.QubitSpace 2 →L[ℝ] QuantumInformation.QubitSpace 2 :=
      (QuantumInformation.heisenbergSpinOp (1 : Fin 2) 0).toContinuousLinearMap.restrictScalars ℝ
    have hG_cont : Continuous G := by
      have h1 : Continuous (fun t ↦ -Complex.I • (fR (-t) - fL (-t))) :=
        ((hfR.continuous.comp continuous_neg).sub
          (hfL.continuous.comp continuous_neg)).const_smul (-Complex.I)
      have h2 : Continuous (fun t ↦ (lam t / 2) • H10 (fR (-t) + fL (-t))) :=
        (hlam.div_const 2).smul
          (H10.continuous.comp ((hfR.continuous.comp continuous_neg).add
            (hfL.continuous.comp continuous_neg)))
      exact h1.add h2
    let v : QuantumInformation.QubitSpace 2 := G t₀
    let L : QuantumInformation.QubitSpace 2 →L[ℝ] ℝ :=
      Complex.reCLM.comp ((innerSL ℂ v).restrictScalars ℝ)
    have hL_cont : Continuous (fun t ↦ L (G t)) := L.continuous.comp hG_cont
    have hL_pos : 0 < L (G t₀) := by
      change 0 < (inner ℂ v v).re
      rw [inner_self_eq_norm_sq_to_K]
      have hv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hne
      simpa [← Complex.ofReal_pow] using sq_pos_of_ne_zero hv
    obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
      Metric.continuousAt_iff.mp hL_cont.continuousAt (L (G t₀) / 2) (half_pos hL_pos)
    let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
    let η : ContDiffBump t₀ := ⟨δ / 2, δ, half_pos hδ_pos, half_lt_self hδ_pos⟩
    let M : ℝ := 3
    let T : ℝ := |t₀| + δ + 1
    let φ : ℝ → ℝ → ℂ := fun x t ↦ ((χ x * η t : ℝ) : ℂ)
    have hM_pos : 0 < M := by norm_num
    have hT_pos : 0 < T := by positivity
    have hφ_c1 : ContDiff ℝ 1 (Function.uncurry φ) := by
      have hreal : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ χ p.1 * η p.2) :=
        (χ.contDiff.comp contDiff_fst).mul (η.contDiff.comp contDiff_snd)
      exact Complex.ofRealCLM.contDiff.comp hreal
    have hφX : ∀ t, φ (-M) t = 0 ∧ φ M t = 0 := fun t ↦ by
      have hm1 : χ (-M) = 0 := χ.zero_of_le_dist (by simp [χ, M]; norm_num)
      have hm2 : χ M = 0 := χ.zero_of_le_dist (by simp [χ, M]; norm_num)
      simp [φ, hm1, hm2]
    have hφT : ∀ x, φ x (-T) = 0 ∧ φ x T = 0 := fun x ↦ by
      have ht1 : η (-T) = 0 := η.zero_of_le_dist (by
        rw [Real.dist_eq, abs_of_neg
          (by dsimp only [T]; linarith [abs_nonneg t₀, neg_le_abs t₀])]
        dsimp only [T]; linarith [neg_le_abs t₀])
      have ht2 : η T = 0 := η.zero_of_le_dist (by
        rw [Real.dist_eq, abs_of_nonneg (by dsimp only [T]; linarith [le_abs_self t₀])]
        dsimp only [T]; linarith [le_abs_self t₀])
      simp [φ, ht1, ht2]
    have hzero := hweak M T hM_pos hT_pos φ hφ_c1 hφX hφT
    rw [weak_schrodinger_eq_integral_identity hfL hfR hlam hφ_c1 hM_pos hφX hφT] at hzero
    have hχ0 : χ 0 = 1 := χ.one_of_mem_closedBall (by simp [χ])
    have hint_eq :
        ∫ t in (-T)..T, φ 0 t • G t = ∫ t in (-T)..T, (η t : ℂ) • G t :=
      intervalIntegral.integral_congr fun t _ ↦ by simp [φ, hχ0]
    rw [hint_eq] at hzero
    have hL_zero : L (∫ t in (-T)..T, (η t : ℂ) • G t) = 0 := by rw [hzero, map_zero]
    have hintG : IntervalIntegrable (fun t ↦ (η t : ℂ) • G t) volume (-T) T :=
      ((Complex.continuous_ofReal.comp η.continuous).smul hG_cont).intervalIntegrable (-T) T
    rw [← L.intervalIntegral_comp_comm hintG] at hL_zero
    have hL_simpl : ∀ t : ℝ, L ((η t : ℂ) • G t) = η t * L (G t) := fun t ↦ by
      have hsmul : (η t : ℂ) • G t = η t • G t := rfl
      rw [hsmul, map_smul, smul_eq_mul]
    simp_rw [hL_simpl] at hL_zero
    have hpos : 0 < ∫ t in (-T)..T, η t * L (G t) := by
      refine intervalIntegral.integral_pos (by linarith)
        (η.continuous.mul hL_cont).continuousOn ?_ ?_
      · intro t _
        by_cases ht : dist t t₀ < η.rOut
        · have hdist := hδ_ball ht
          rw [Real.dist_eq, abs_lt] at hdist
          exact mul_nonneg η.nonneg (by linarith)
        · rw [η.zero_of_le_dist (not_lt.mp ht), zero_mul]
      · refine ⟨t₀, ⟨by dsimp only [T]; linarith [neg_le_abs t₀],
            by dsimp only [T]; linarith [le_abs_self t₀]⟩, ?_⟩
        have hη0 : η t₀ = 1 :=
          η.one_of_mem_closedBall (Metric.mem_closedBall_self η.rIn_pos.le)
        rw [hη0, one_mul]
        exact hL_pos
    linarith
  · intro hpt M T hM _ φ hφ hφX hφT
    rw [weak_schrodinger_eq_integral_identity hfL hfR hlam hφ hM hφX hφT]
    have hzero : ∫ t in (-T)..T,
        φ 0 t • (-Complex.I • (fR (-t) - fL (-t)) +
          ((lam t / 2) • QuantumInformation.heisenbergSpinOp (1 : Fin 2) 0)
            (fR (-t) + fL (-t))) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun t _ ↦ by rw [hpt t, smul_zero]]
      simp
    exact hzero

end DistributionalJump

end Papers.arxiv_2608_19519
