module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Dell'Accio, F. Di Tommaso, R. Lammirato,
   F. Larosa, "Scattered data interpolation on the torus by compactly supported multinode
   Shepard operators", arXiv:2609.02259, https://arxiv.org/abs/2609.02259v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_02259/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import PaperLib.NumericalAnalysis.Approximation.Shepard.MeshPacking
public import PaperLib.NumericalAnalysis.FiniteElement.SimplicialLagrange

import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finsupp.Weight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Multinode Shepard Interpolation on the Torus

This module defines the embedded torus in $\mathbb{R}^3$, its periodic parameter domain
$\mathbb{T}^2 = (\mathbb{R}/2\pi\mathbb{Z})^2$ and smooth parametrization, the quartic defining
polynomial, the degree-$d$ polynomial restriction space and reduced monomial basis set, local
Vandermonde matrices and unisolvent local polynomial interpolants, and both the global and
compactly supported multinode Shepard operators on the torus.

## Main declarations

* `Papers.arxiv_2609_02259.torusSet`, `Papers.arxiv_2609_02259.Torus`: standard embedded torus
  $\mathcal{T}_{R,r} \subset \mathbb{R}^3$.
* `Papers.arxiv_2609_02259.torusQuartic`: quartic defining polynomial $F_{R,r}(x,y,z)$.
* `Papers.arxiv_2609_02259.PeriodicTorus`, `Papers.arxiv_2609_02259.torusParamRaw`,
  `Papers.arxiv_2609_02259.torusParam`: periodic parameter domain $\mathbb{T}^2$ and toroidal
  parametrization $\Phi : \mathbb{T}^2 \to \mathcal{T}_{R,r}$.
* `Papers.arxiv_2609_02259.ambientPolySpace`, `Papers.arxiv_2609_02259.torusPolySpace`,
  `Papers.arxiv_2609_02259.reducedExponentFinset`, `Papers.arxiv_2609_02259.reducedPolySpan`,
  `Papers.arxiv_2609_02259.torusDimFormula`: polynomial restriction space
  $\mathcal{H}_d(\mathcal{T})$, reduced monomial exponents $\mathcal{B}_d$, and dimension formula
  $m_d$.
* `Papers.arxiv_2609_02259.IsTorusUnisolvent`, `Papers.arxiv_2609_02259.torusVandermonde`,
  `Papers.arxiv_2609_02259.localTorusInterp`: unisolvency, Vandermonde matrices, and local
  polynomial interpolation $P_j[f]$ on $\mathcal{H}_d(\mathcal{T})$.
* `Papers.arxiv_2609_02259.globalShepardWeight`, `Papers.arxiv_2609_02259.globalShepardOp`,
  `Papers.arxiv_2609_02259.csmsUnnormWeight`, `Papers.arxiv_2609_02259.torusStencilSupport`,
  `Papers.arxiv_2609_02259.torusActiveStencils`, `Papers.arxiv_2609_02259.csmsWeight`,
  `Papers.arxiv_2609_02259.csmsOperator`, `Papers.arxiv_2609_02259.torusSupportRadius`,
  `Papers.arxiv_2609_02259.torusFillDist`, `Papers.arxiv_2609_02259.maxSupportRadius`,
  `Papers.arxiv_2609_02259.localLebesgueFactor`: global and compactly supported multinode Shepard
  operators, support geometry, fill distance, maximal support radius $\rho_h$, and local stability
  factor $\Lambda_h$.

## Source correspondence

* `paper.tex` (`arXiv:2609.02259`):
  `\label{sec:prelim}`,
  `\label{eq:Lambda-h}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_02259

open Set Function Matrix
open scoped BigOperators Topology

/-! ### 1. Embedded Torus, Quartic Equation, and Periodic Parametrization -/

/-- The standard embedded torus $\mathcal{T}_{R,r} \subset \mathbb{R}^3$ with major radius $R$
and minor radius $r$, defined by $(\sqrt{x^2 + y^2} - R)^2 + z^2 = r^2$. -/
def torusSet (R r : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | (Real.sqrt (p 0 ^ 2 + p 1 ^ 2) - R) ^ 2 + p 2 ^ 2 = r ^ 2}

theorem torusSet_def (R r : ℝ) :
    torusSet R r = {p | (Real.sqrt (p 0 ^ 2 + p 1 ^ 2) - R) ^ 2 + p 2 ^ 2 = r ^ 2} := by rfl

@[simp, grind =]
theorem mem_torusSet_iff {R r : ℝ} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ torusSet R r ↔ (Real.sqrt (p 0 ^ 2 + p 1 ^ 2) - R) ^ 2 + p 2 ^ 2 = r ^ 2 := by rfl

/-- Type carrier for the embedded torus $\mathcal{T}_{R,r} \subset \mathbb{R}^3$, inheriting the
ambient Euclidean subspace metric and topology. -/
abbrev Torus (R r : ℝ) : Type := ↥(torusSet R r)

/-- Closedness of the embedded torus $\mathcal{T}_{R,r}$ in $\mathbb{R}^3$. -/
theorem isClosed_torusSet (R r : ℝ) : IsClosed (torusSet R r) := by
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦
      (Real.sqrt (p 0 ^ 2 + p 1 ^ 2) - R) ^ 2 + p 2 ^ 2) := by
    have c0 : Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 0) :=
      (EuclideanSpace.proj 0).continuous
    have c1 : Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 1) :=
      (EuclideanSpace.proj 1).continuous
    have c2 : Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 2) :=
      (EuclideanSpace.proj 2).continuous
    fun_prop
  exact isClosed_eq hcont continuous_const

/-- Pointwise norm bound $\|p\|_2 \le R + r$ for every point $p \in \mathcal{T}_{R,r}$ when
$0 \le r$ and $0 \le R$. -/
theorem norm_le_of_mem_torusSet {R r : ℝ} (hR : 0 ≤ R) (hr : 0 ≤ r)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ torusSet R r) : ‖p‖ ≤ R + r := by
  rw [mem_torusSet_iff] at hp
  set ρ := Real.sqrt (p 0 ^ 2 + p 1 ^ 2)
  have hρ_sq : ρ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := Real.sq_sqrt (by positivity)
  have hρ_le : ρ ≤ R + r := by
    have h1 : (ρ - R) ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg (p 2)]
    have h2 : |ρ - R| ≤ |r| := sq_le_sq.mp h1
    rw [abs_of_nonneg hr] at h2
    linarith [(le_abs_self (ρ - R)).trans h2]
  have hsum : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 ≤ (R + r) ^ 2 := by
    have hid : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = (ρ - R) ^ 2 + p 2 ^ 2 + 2 * R * ρ - R ^ 2 := by
      linarith [hρ_sq]
    nlinarith [hp, hρ_le]
  rw [EuclideanSpace.norm_eq]
  have hfin : (∑ i : Fin 3, ‖p i‖ ^ 2) = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
    simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  rw [hfin]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsum⟩

/-- Compactness of the embedded torus $\mathcal{T}_{R,r}$ for $0 \le R$ and $0 \le r$. -/
theorem isCompact_torusSet {R r : ℝ} (hR : 0 ≤ R) (hr : 0 ≤ r) : IsCompact (torusSet R r) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_torusSet R r) ?_
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨R + r, fun p hp ↦ ?_⟩
  simpa [Metric.mem_closedBall, dist_zero_right] using norm_le_of_mem_torusSet hR hr hp

/-- Compactness of `Torus R r` for $0 < r < R$. -/
theorem compactSpace_torus {R r : ℝ} (hRr : r < R) (hr : 0 < r) : CompactSpace (Torus R r) :=
  isCompact_iff_compactSpace.mp (isCompact_torusSet (by linarith) hr.le)

/-- Quartic polynomial $F_{R,r}(x,y,z) = (x^2 + y^2 + z^2 + R^2 - r^2)^2 - 4 R^2 (x^2 + y^2)$
defining the embedded torus in $\mathbb{R}^3$. -/
noncomputable def torusQuartic (R r : ℝ) : MvPolynomial (Fin 3) ℝ :=
  (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2 +
      MvPolynomial.C (R ^ 2 - r ^ 2)) ^ 2 -
    MvPolynomial.C (4 * R ^ 2) * (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2)

theorem torusQuartic_def (R r : ℝ) :
    torusQuartic R r =
      (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2 +
          MvPolynomial.C (R ^ 2 - r ^ 2)) ^ 2 -
        MvPolynomial.C (4 * R ^ 2) * (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) := by rfl

@[simp]
theorem eval_torusQuartic (R r : ℝ) (v : Fin 3 → ℝ) :
    MvPolynomial.eval v (torusQuartic R r) =
      (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + (R ^ 2 - r ^ 2)) ^ 2 - 4 * R ^ 2 * (v 0 ^ 2 + v 1 ^ 2) := by
  simp [torusQuartic_def]

/-- The flat periodic parameter domain $\mathbb{T}^2 = (\mathbb{R} / 2\pi\mathbb{Z})^2$ equipped
with the $\ell^2$ product metric of `AddCircle (2 * Real.pi)`. -/
abbrev PeriodicTorus : Type := PiLp 2 (fun _ : Fin 2 ↦ AddCircle (2 * Real.pi))

/-- Quotient projection $\mathbb{R}^2 \to \mathbb{T}^2$ sending $(\theta, \phi)$ to its
$2\pi$-periodic class in `PeriodicTorus`. -/
noncomputable def periodicQuot (u : EuclideanSpace ℝ (Fin 2)) : PeriodicTorus :=
  WithLp.toLp 2 (fun i ↦ (u i : AddCircle (2 * Real.pi)))

theorem periodicQuot_def (u : EuclideanSpace ℝ (Fin 2)) :
    periodicQuot u = WithLp.toLp 2 (fun i ↦ (u i : AddCircle (2 * Real.pi))) := by rfl

@[simp]
theorem periodicQuot_apply (u : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (periodicQuot u) i = (u i : AddCircle (2 * Real.pi)) := by rfl

/-- The flat periodic Euclidean distance $d_{\mathrm{per}}$ on $\mathbb{T}^2$. -/
noncomputable def periodicDist (p q : PeriodicTorus) : ℝ := dist p q

theorem periodicDist_def (p q : PeriodicTorus) : periodicDist p q = dist p q := by rfl

@[simp]
theorem periodicDist_eq_dist (p q : PeriodicTorus) : periodicDist p q = dist p q := by rfl

/-- The ambient Euclidean distance $d_E(P, Q) = \|P - Q\|_2$ inherited by $\mathcal{T}_{R,r}$
from $\mathbb{R}^3$. -/
noncomputable def ambientDist {R r : ℝ} (P Q : Torus R r) : ℝ := dist P Q

theorem ambientDist_def {R r : ℝ} (P Q : Torus R r) : ambientDist P Q = dist P Q := by rfl

@[simp]
theorem ambientDist_eq_dist {R r : ℝ} (P Q : Torus R r) : ambientDist P Q = dist P Q := by rfl

theorem ambientDist_eq_norm_sub {R r : ℝ} (P Q : Torus R r) :
    ambientDist P Q = ‖(P : EuclideanSpace ℝ (Fin 3)) - Q‖ := Subtype.dist_eq P Q

/-- Raw $2\pi$-periodic toroidal parametrization $\Phi_{\mathrm{raw}} : \mathbb{R}^2 \to
\mathbb{R}^3$, $(\theta,\phi) \mapsto ((R + r\cos\theta)\cos\phi, (R + r\cos\theta)\sin\phi,
r\sin\theta)$. -/
noncomputable def torusParamRaw (R r : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![(R + r * Real.cos (u 0)) * Real.cos (u 1),
      (R + r * Real.cos (u 0)) * Real.sin (u 1),
      r * Real.sin (u 0)]

theorem torusParamRaw_def (R r : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    torusParamRaw R r u =
      WithLp.toLp 2
        ![(R + r * Real.cos (u 0)) * Real.cos (u 1),
          (R + r * Real.cos (u 0)) * Real.sin (u 1),
          r * Real.sin (u 0)] := by rfl

@[simp]
theorem torusParamRaw_apply_zero (R r : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    torusParamRaw R r u 0 = (R + r * Real.cos (u 0)) * Real.cos (u 1) := by rfl

@[simp]
theorem torusParamRaw_apply_one (R r : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    torusParamRaw R r u 1 = (R + r * Real.cos (u 0)) * Real.sin (u 1) := by rfl

@[simp]
theorem torusParamRaw_apply_two (R r : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    torusParamRaw R r u 2 = r * Real.sin (u 0) := by rfl

/-- Every point in the image of `torusParamRaw R r` lies on `torusSet R r` whenever
$0 \le r \le R$. -/
theorem torusParamRaw_mem_torusSet {R r : ℝ} (hRr : r ≤ R) (hr : 0 ≤ r)
    (u : EuclideanSpace ℝ (Fin 2)) : torusParamRaw R r u ∈ torusSet R r := by
  rw [mem_torusSet_iff, torusParamRaw_apply_zero, torusParamRaw_apply_one, torusParamRaw_apply_two]
  have hrad_nonneg : 0 ≤ R + r * Real.cos (u 0) := by
    nlinarith [Real.neg_one_le_cos (u 0)]
  have hxy : ((R + r * Real.cos (u 0)) * Real.cos (u 1)) ^ 2 +
      ((R + r * Real.cos (u 0)) * Real.sin (u 1)) ^ 2 = (R + r * Real.cos (u 0)) ^ 2 := by
    calc ((R + r * Real.cos (u 0)) * Real.cos (u 1)) ^ 2 +
          ((R + r * Real.cos (u 0)) * Real.sin (u 1)) ^ 2
        = (R + r * Real.cos (u 0)) ^ 2 * (Real.cos (u 1) ^ 2 + Real.sin (u 1) ^ 2) := by ring
      _ = (R + r * Real.cos (u 0)) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  rw [hxy, Real.sqrt_sq hrad_nonneg]
  calc (R + r * Real.cos (u 0) - R) ^ 2 + (r * Real.sin (u 0)) ^ 2
      = r ^ 2 * (Real.cos (u 0) ^ 2 + Real.sin (u 0) ^ 2) := by ring
    _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- Cosine descended to `AddCircle (2 * Real.pi)` via $2\pi$-periodicity. -/
noncomputable def cosAddCircle (θ : AddCircle (2 * Real.pi)) : ℝ :=
  Quotient.liftOn θ Real.cos fun a b hab ↦ by
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.leftRel_apply.mp hab)
    have hb : b = a + n * (2 * Real.pi) := by rw [zsmul_eq_mul] at hn; linarith
    rw [hb, Real.cos_add_int_mul_two_pi]

/-- Sine descended to `AddCircle (2 * Real.pi)` via $2\pi$-periodicity. -/
noncomputable def sinAddCircle (θ : AddCircle (2 * Real.pi)) : ℝ :=
  Quotient.liftOn θ Real.sin fun a b hab ↦ by
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.leftRel_apply.mp hab)
    have hb : b = a + n * (2 * Real.pi) := by rw [zsmul_eq_mul] at hn; linarith
    rw [hb, Real.sin_add_int_mul_two_pi]

@[simp]
theorem cosAddCircle_coe (t : ℝ) : cosAddCircle (t : AddCircle (2 * Real.pi)) = Real.cos t := by
  rfl

@[simp]
theorem sinAddCircle_coe (t : ℝ) : sinAddCircle (t : AddCircle (2 * Real.pi)) = Real.sin t := by
  rfl

/-- Ambient vector form of the descended toroidal parametrization $\Phi : \mathbb{T}^2 \to
\mathbb{R}^3$. -/
noncomputable def torusParamVec (R r : ℝ) (p : PeriodicTorus) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![(R + r * cosAddCircle (p 0)) * cosAddCircle (p 1),
      (R + r * cosAddCircle (p 0)) * sinAddCircle (p 1),
      r * sinAddCircle (p 0)]

theorem torusParamVec_def (R r : ℝ) (p : PeriodicTorus) :
    torusParamVec R r p =
      WithLp.toLp 2
        ![(R + r * cosAddCircle (p 0)) * cosAddCircle (p 1),
          (R + r * cosAddCircle (p 0)) * sinAddCircle (p 1),
          r * sinAddCircle (p 0)] := by rfl

@[simp]
theorem torusParamVec_periodicQuot (R r : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    torusParamVec R r (periodicQuot u) = torusParamRaw R r u := by rfl

theorem torusParamVec_mem_torusSet {R r : ℝ} (hRr : r ≤ R) (hr : 0 ≤ r) (p : PeriodicTorus) :
    torusParamVec R r p ∈ torusSet R r := by
  obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective (p 0)
  obtain ⟨φ, hφ⟩ := QuotientAddGroup.mk_surjective (p 1)
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![θ, φ]
  have hp : p = periodicQuot u := by
    ext i
    fin_cases i
    · simpa [u, periodicQuot_apply] using hθ.symm
    · simpa [u, periodicQuot_apply] using hφ.symm
  rw [hp, torusParamVec_periodicQuot]
  exact torusParamRaw_mem_torusSet hRr hr u

/-- Smooth periodic parametrization $\Phi : \mathbb{T}^2 \to \mathcal{T}_{R,r}$ descended to the
quotient torus for $0 \le r \le R$. -/
noncomputable def torusParam {R r : ℝ} (hRr : r ≤ R) (hr : 0 ≤ r) (p : PeriodicTorus) :
    Torus R r :=
  ⟨torusParamVec R r p, torusParamVec_mem_torusSet hRr hr p⟩

theorem torusParam_def {R r : ℝ} (hRr : r ≤ R) (hr : 0 ≤ r) (p : PeriodicTorus) :
    torusParam hRr hr p = ⟨torusParamVec R r p, torusParamVec_mem_torusSet hRr hr p⟩ := by rfl

@[simp]
theorem coe_torusParam {R r : ℝ} (hRr : r ≤ R) (hr : 0 ≤ r) (p : PeriodicTorus) :
    (torusParam hRr hr p : EuclideanSpace ℝ (Fin 3)) = torusParamVec R r p := by rfl

theorem coe_torusParam_periodicQuot {R r : ℝ} (hRr : r ≤ R) (hr : 0 ≤ r)
    (u : EuclideanSpace ℝ (Fin 2)) :
    (torusParam hRr hr (periodicQuot u) : EuclideanSpace ℝ (Fin 3)) = torusParamRaw R r u := by
  rfl

/-- Raw parametrization valued in `Torus R r` for $0 \le r \le R$, used to pull back functions
$f : \mathcal{T}_{R,r} \to \mathbb{R}$ to $2\pi$-periodic functions on $\mathbb{R}^2$. -/
noncomputable def torusParamLift {R r : ℝ} (hRr : r ≤ R) (hr : 0 ≤ r)
    (u : EuclideanSpace ℝ (Fin 2)) : Torus R r :=
  ⟨torusParamRaw R r u, torusParamRaw_mem_torusSet hRr hr u⟩

theorem torusParamLift_def {R r : ℝ} (hRr : r ≤ R) (hr : 0 ≤ r) (u : EuclideanSpace ℝ (Fin 2)) :
    torusParamLift hRr hr u = ⟨torusParamRaw R r u, torusParamRaw_mem_torusSet hRr hr u⟩ := by rfl

@[simp]
theorem coe_torusParamLift {R r : ℝ} (hRr : r ≤ R) (hr : 0 ≤ r) (u : EuclideanSpace ℝ (Fin 2)) :
    (torusParamLift hRr hr u : EuclideanSpace ℝ (Fin 3)) = torusParamRaw R r u := by rfl

@[simp]
theorem torusParam_periodicQuot {R r : ℝ} (hRr : r ≤ R) (hr : 0 ≤ r)
    (u : EuclideanSpace ℝ (Fin 2)) :
    torusParam hRr hr (periodicQuot u) = torusParamLift hRr hr u := by rfl

/-- Nonemptiness of `Torus R r` for $0 \le r \le R$. -/
theorem nonempty_torus {R r : ℝ} (hRr : r ≤ R) (hr : 0 ≤ r) : Nonempty (Torus R r) :=
  ⟨torusParamLift hRr hr 0⟩

/-! ### 2. Polynomial Restriction Spaces and Reduced Monomial Basis Set -/

/-- Space $\mathcal{P}_d(\mathbb{R}^3)$ of trivariate real polynomials of total degree at most
$d$. -/
noncomputable def ambientPolySpace (d : ℕ) : Submodule ℝ (MvPolynomial (Fin 3) ℝ) :=
  MvPolynomial.restrictTotalDegree (Fin 3) ℝ d

theorem ambientPolySpace_def (d : ℕ) :
    ambientPolySpace d = MvPolynomial.restrictTotalDegree (Fin 3) ℝ d := by rfl

@[simp, grind =]
theorem mem_ambientPolySpace_iff {d : ℕ} {p : MvPolynomial (Fin 3) ℝ} :
    p ∈ ambientPolySpace d ↔ p.totalDegree ≤ d :=
  MvPolynomial.mem_restrictTotalDegree (Fin 3) d p

/-- Linear restriction map $\mathbb{R}[x,y,z] \to (\mathcal{T}_{R,r} \to \mathbb{R})$ evaluating a
trivariate polynomial on the embedded torus. -/
noncomputable def torusEvalLM (R r : ℝ) : MvPolynomial (Fin 3) ℝ →ₗ[ℝ] (Torus R r → ℝ) where
  toFun p x := MvPolynomial.eval (WithLp.ofLp (x : EuclideanSpace ℝ (Fin 3))) p
  map_add' p q := by ext x; simp
  map_smul' c p := by ext x; simp [Algebra.smul_def]

theorem torusEvalLM_def (R r : ℝ) (p : MvPolynomial (Fin 3) ℝ) (x : Torus R r) :
    torusEvalLM R r p x = MvPolynomial.eval (WithLp.ofLp (x : EuclideanSpace ℝ (Fin 3))) p := by
  rfl

@[simp, grind =]
theorem torusEvalLM_apply (R r : ℝ) (p : MvPolynomial (Fin 3) ℝ) (x : Torus R r) :
    torusEvalLM R r p x = MvPolynomial.eval (WithLp.ofLp (x : EuclideanSpace ℝ (Fin 3))) p := by
  rfl

/-- Polynomial restriction space $\mathcal{H}_d(\mathcal{T}) = \{p|_{\mathcal{T}} : p \in
\mathcal{P}_d(\mathbb{R}^3)\}$ of degree at most $d$ on $\mathcal{T}_{R,r}$. -/
noncomputable def torusPolySpace (R r : ℝ) (d : ℕ) : Submodule ℝ (Torus R r → ℝ) :=
  (ambientPolySpace d).map (torusEvalLM R r)

theorem torusPolySpace_def (R r : ℝ) (d : ℕ) :
    torusPolySpace R r d = (ambientPolySpace d).map (torusEvalLM R r) := by rfl

@[simp, grind =]
theorem mem_torusPolySpace_iff {R r : ℝ} {d : ℕ} {f : Torus R r → ℝ} :
    f ∈ torusPolySpace R r d ↔
      ∃ p : MvPolynomial (Fin 3) ℝ, p.totalDegree ≤ d ∧ torusEvalLM R r p = f := by
  simp [torusPolySpace_def, mem_ambientPolySpace_iff]

/-- Evaluating any trivariate polynomial on `Torus R r` yields a continuous function. -/
theorem continuous_torusEvalLM (R r : ℝ) (p : MvPolynomial (Fin 3) ℝ) :
    Continuous (torusEvalLM R r p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have heq : torusEvalLM R r (MvPolynomial.C a) = fun _ ↦ a := by ext x; simp
    rw [heq]; exact continuous_const
  | add p q hp hq =>
    rw [map_add]; exact hp.add hq
  | mul_X p i hp =>
    have heq : torusEvalLM R r (p * MvPolynomial.X i) =
        fun x : Torus R r ↦ torusEvalLM R r p x * (x : EuclideanSpace ℝ (Fin 3)) i := by
      ext x; simp
    rw [heq]
    exact hp.mul ((EuclideanSpace.proj i).continuous.comp continuous_subtype_val)

/-- Every polynomial function in $\mathcal{H}_d(\mathcal{T})$ is continuous on `Torus R r`. -/
theorem continuous_of_mem_torusPolySpace {R r : ℝ} {d : ℕ} {f : Torus R r → ℝ}
    (hf : f ∈ torusPolySpace R r d) : Continuous f := by
  obtain ⟨p, -, rfl⟩ := mem_torusPolySpace_iff.mp hf
  exact continuous_torusEvalLM R r p

/-- Finite set of Gröbner-reduced multi-indices $\{(i,j,k) \in \mathbb{N}^3 : i \le 3,\;
i + j + k \le d\}$ indexing the reduced monomial basis $\mathcal{B}_d$. -/
noncomputable def reducedExponentFinset (d : ℕ) : Finset (Fin 3 →₀ ℕ) :=
  ((Finset.range (d + 1)).biUnion ((Finset.univ : Finset (Fin 3)).finsuppAntidiag ·)).filter
    (fun α ↦ α 0 ≤ 3)

theorem reducedExponentFinset_def (d : ℕ) :
    reducedExponentFinset d =
      ((Finset.range (d + 1)).biUnion ((Finset.univ : Finset (Fin 3)).finsuppAntidiag ·)).filter
        (fun α ↦ α 0 ≤ 3) := by rfl

@[simp, grind =]
theorem mem_reducedExponentFinset_iff {d : ℕ} {α : Fin 3 →₀ ℕ} :
    α ∈ reducedExponentFinset d ↔ α 0 ≤ 3 ∧ α.degree ≤ d := by
  simp only [reducedExponentFinset_def, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range,
    Finset.mem_finsuppAntidiag]
  rw [Finsupp.degree_eq_sum]
  have hsupp : α.support ⊆ Finset.univ := Finset.subset_univ _
  constructor
  · rintro ⟨⟨k, hk, hk_eq, -⟩, h0⟩
    refine ⟨h0, ?_⟩
    have hk' : k ≤ d := Nat.lt_succ_iff.mp hk
    exact hk_eq.le.trans hk'
  · rintro ⟨h0, hdeg⟩
    exact ⟨⟨Finset.univ.sum ⇑α, Nat.lt_succ_of_le hdeg, rfl, hsupp⟩, h0⟩

/-- Ambient monomial $x^{\alpha_0} y^{\alpha_1} z^{\alpha_2}$ associated with an exponent vector
$\alpha : \mathrm{Fin}\,3 \to_0 \mathbb{N}$. -/
noncomputable def torusMonomial (α : Fin 3 →₀ ℕ) : MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.monomial α 1

theorem torusMonomial_def (α : Fin 3 →₀ ℕ) :
    torusMonomial α = MvPolynomial.monomial α 1 := by rfl

@[simp]
theorem eval_torusMonomial (α : Fin 3 →₀ ℕ) (v : Fin 3 → ℝ) :
    MvPolynomial.eval v (torusMonomial α) = v 0 ^ α 0 * v 1 ^ α 1 * v 2 ^ α 2 := by
  rw [torusMonomial_def, MvPolynomial.eval_monomial, one_mul,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]

/-- Ambient subspace $\mathcal{R}_d = \mathrm{span}(\mathcal{B}_d) \subset
\mathcal{P}_d(\mathbb{R}^3)$ of polynomials of total degree at most $d$ containing no monomial
divisible by $x^4$. -/
noncomputable def reducedPolySpan (d : ℕ) : Submodule ℝ (MvPolynomial (Fin 3) ℝ) :=
  Submodule.span ℝ (torusMonomial '' (reducedExponentFinset d : Set (Fin 3 →₀ ℕ)))

theorem reducedPolySpan_def (d : ℕ) :
    reducedPolySpan d =
      Submodule.span ℝ (torusMonomial '' (reducedExponentFinset d : Set (Fin 3 →₀ ℕ))) := by rfl

/-- Explicit dimension formula $m_d = \dim \mathcal{H}_d(\mathcal{T})$ equal to $\binom{d+3}{3}$
for $0 \le d \le 3$ and $2(d^2 + 1)$ for $d \ge 4$. -/
def torusDimFormula (d : ℕ) : ℕ :=
  if d ≤ 3 then (d + 3).choose 3 else 2 * (d ^ 2 + 1)

theorem torusDimFormula_def (d : ℕ) :
    torusDimFormula d = if d ≤ 3 then (d + 3).choose 3 else 2 * (d ^ 2 + 1) := by rfl

@[simp]
theorem torusDimFormula_of_le_three {d : ℕ} (hd : d ≤ 3) :
    torusDimFormula d = (d + 3).choose 3 := by
  simp [torusDimFormula_def, hd]

@[simp]
theorem torusDimFormula_of_four_le {d : ℕ} (hd : 4 ≤ d) :
    torusDimFormula d = 2 * (d ^ 2 + 1) := by
  have hnot : ¬ d ≤ 3 := by omega
  simp [torusDimFormula_def, hnot]

/-! ### 3. Unisolvency, Vandermonde Matrices, and Local Toroidal Interpolation -/

/-- Point-evaluation linear functional $f \mapsto f(x)$ on functions $\mathcal{T}_{R,r} \to
\mathbb{R}$. -/
def torusPointEvalLM {R r : ℝ} (x : Torus R r) : (Torus R r → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.proj x

theorem torusPointEvalLM_def {R r : ℝ} (x : Torus R r) :
    torusPointEvalLM x = LinearMap.proj x := by rfl

@[simp, grind =]
theorem torusPointEvalLM_apply {R r : ℝ} (x : Torus R r) (f : Torus R r → ℝ) :
    torusPointEvalLM x f = f x := by rfl

/-- Unisolvency of a finite node set $\sigma \subset \mathcal{T}_{R,r}$ for interpolation in
$\mathcal{H}_d(\mathcal{T})$, defined via `Submodule.IsUnisolvent`. -/
abbrev IsTorusUnisolvent (R r : ℝ) (d : ℕ) (σ : Finset (Torus R r)) : Prop :=
  (torusPolySpace R r d).IsUnisolvent (fun y : σ ↦ torusPointEvalLM y.1)

theorem isTorusUnisolvent_def (R r : ℝ) (d : ℕ) (σ : Finset (Torus R r)) :
    IsTorusUnisolvent R r d σ =
      (torusPolySpace R r d).IsUnisolvent (fun y : σ ↦ torusPointEvalLM y.1) := by rfl

theorem isTorusUnisolvent_iff {R r : ℝ} {d : ℕ} {σ : Finset (Torus R r)} :
    IsTorusUnisolvent R r d σ ↔
      (torusPolySpace R r d).IsUnisolvent (fun y : σ ↦ torusPointEvalLM y.1) := by rfl

/-- Vandermonde matrix $V_{i,k} = \beta_k(x_i)$ associated with an indexed node tuple `ξ` on
$\mathcal{T}_{R,r}$ and an indexed function family `β`. -/
def torusVandermonde {R r : ℝ} {ιΞ ιB : Type*} (ξ : ιΞ → Torus R r)
    (β : ιB → (Torus R r → ℝ)) : Matrix ιΞ ιB ℝ :=
  Matrix.of fun i k ↦ β k (ξ i)

theorem torusVandermonde_def {R r : ℝ} {ιΞ ιB : Type*} (ξ : ιΞ → Torus R r)
    (β : ιB → (Torus R r → ℝ)) :
    torusVandermonde ξ β = Matrix.of fun i k ↦ β k (ξ i) := by rfl

@[simp, grind =]
theorem torusVandermonde_apply {R r : ℝ} {ιΞ ιB : Type*} (ξ : ιΞ → Torus R r)
    (β : ιB → (Torus R r → ℝ)) (i : ιΞ) (k : ιB) :
    torusVandermonde ξ β i k = β k (ξ i) := by rfl

/-- Local degree-$d$ polynomial interpolant $P_\sigma[f] \in \mathcal{H}_d(\mathcal{T})$ on a
stencil $\sigma \subset \mathcal{T}_{R,r}$, returning the unique nodal interpolant when $\sigma$ is
unisolvent and `0` otherwise. -/
noncomputable def localTorusInterp (R r : ℝ) (d : ℕ) (σ : Finset (Torus R r))
    (f : Torus R r → ℝ) : Torus R r → ℝ := by
  classical
  exact if h : IsTorusUnisolvent R r d σ then Submodule.IsUnisolvent.nodalInterpolant h f else 0

theorem localTorusInterp_def (R r : ℝ) (d : ℕ) (σ : Finset (Torus R r)) (f : Torus R r → ℝ) :
    localTorusInterp R r d σ f =
      (by classical
        exact if h : IsTorusUnisolvent R r d σ then
          Submodule.IsUnisolvent.nodalInterpolant h f
        else 0) := by rfl

theorem localTorusInterp_of_unisolvent {R r : ℝ} {d : ℕ} {σ : Finset (Torus R r)}
    (h : IsTorusUnisolvent R r d σ) (f : Torus R r → ℝ) :
    localTorusInterp R r d σ f = Submodule.IsUnisolvent.nodalInterpolant h f := by
  classical simp [localTorusInterp_def, h]

theorem localTorusInterp_of_not_unisolvent {R r : ℝ} {d : ℕ} {σ : Finset (Torus R r)}
    (h : ¬ IsTorusUnisolvent R r d σ) (f : Torus R r → ℝ) :
    localTorusInterp R r d σ f = 0 := by
  classical simp [localTorusInterp_def, h]

theorem localTorusInterp_mem (R r : ℝ) (d : ℕ) (σ : Finset (Torus R r)) (f : Torus R r → ℝ) :
    localTorusInterp R r d σ f ∈ torusPolySpace R r d := by
  by_cases h : IsTorusUnisolvent R r d σ
  · rw [localTorusInterp_of_unisolvent h]
    exact Submodule.IsUnisolvent.nodalInterpolant_mem h f
  · rw [localTorusInterp_of_not_unisolvent h]
    exact Submodule.zero_mem _

@[simp]
theorem localTorusInterp_apply_of_mem {R r : ℝ} {d : ℕ} {σ : Finset (Torus R r)}
    (h : IsTorusUnisolvent R r d σ) (f : Torus R r → ℝ) {y : Torus R r} (hy : y ∈ σ) :
    localTorusInterp R r d σ f y = f y := by
  rw [localTorusInterp_of_unisolvent h]
  exact Submodule.IsUnisolvent.apply_nodalInterpolant h f ⟨y, hy⟩

theorem localTorusInterp_eq_self_of_mem {R r : ℝ} {d : ℕ} {σ : Finset (Torus R r)}
    (h : IsTorusUnisolvent R r d σ) {p : Torus R r → ℝ} (hp : p ∈ torusPolySpace R r d) :
    localTorusInterp R r d σ p = p := by
  rw [localTorusInterp_of_unisolvent h]
  exact Submodule.IsUnisolvent.nodalInterpolant_of_mem h hp

@[simp]
theorem localTorusInterp_add (R r : ℝ) (d : ℕ) (σ : Finset (Torus R r))
    (f g : Torus R r → ℝ) :
    localTorusInterp R r d σ (f + g) = localTorusInterp R r d σ f + localTorusInterp R r d σ g := by
  by_cases h : IsTorusUnisolvent R r d σ <;>
    simp [localTorusInterp_of_unisolvent, localTorusInterp_of_not_unisolvent, h]

@[simp]
theorem localTorusInterp_sub (R r : ℝ) (d : ℕ) (σ : Finset (Torus R r))
    (f g : Torus R r → ℝ) :
    localTorusInterp R r d σ (f - g) = localTorusInterp R r d σ f - localTorusInterp R r d σ g := by
  by_cases h : IsTorusUnisolvent R r d σ <;>
    simp [localTorusInterp_of_unisolvent, localTorusInterp_of_not_unisolvent, h]

@[simp]
theorem localTorusInterp_smul (R r : ℝ) (d : ℕ) (σ : Finset (Torus R r))
    (c : ℝ) (f : Torus R r → ℝ) :
    localTorusInterp R r d σ (c • f) = c • localTorusInterp R r d σ f := by
  by_cases h : IsTorusUnisolvent R r d σ <;>
    simp [localTorusInterp_of_unisolvent, localTorusInterp_of_not_unisolvent, h]

theorem localTorusInterp_eq_sum_nodalBasis {R r : ℝ} {d : ℕ} {σ : Finset (Torus R r)}
    (h : IsTorusUnisolvent R r d σ) (f : Torus R r → ℝ) (x : Torus R r) :
    localTorusInterp R r d σ f x =
      ∑ k : σ, f k.1 * (Submodule.IsUnisolvent.nodalBasis h k : Torus R r → ℝ) x := by
  rw [localTorusInterp_of_unisolvent h, Submodule.IsUnisolvent.nodalInterpolant_def]
  simp [Finset.sum_apply, torusPointEvalLM_apply]

/-- Pointwise Lebesgue sum $\sum_{k=1}^{m_d} |\ell_{j_k}(x)|$ of the Lagrange fundamental
polynomials associated with a unisolvent stencil $\sigma \subset \mathcal{T}_{R,r}$. -/
noncomputable def stencilLebesgueSum {R r : ℝ} {d : ℕ} {σ : Finset (Torus R r)}
    (h : IsTorusUnisolvent R r d σ) (x : Torus R r) : ℝ :=
  ∑ k : σ, |(Submodule.IsUnisolvent.nodalBasis h k : Torus R r → ℝ) x|

theorem stencilLebesgueSum_def {R r : ℝ} {d : ℕ} {σ : Finset (Torus R r)}
    (h : IsTorusUnisolvent R r d σ) (x : Torus R r) :
    stencilLebesgueSum h x =
      ∑ k : σ, |(Submodule.IsUnisolvent.nodalBasis h k : Torus R r → ℝ) x| := by rfl

/-! ### 4. Global and Compactly Supported Multinode Shepard Operators -/

/-- Multinode distance product $D_j(x) = \prod_{y \in \sigma} d(x, y)$ associated with a distance
function `distFn` and a stencil $\sigma \subset \mathcal{T}_{R,r}$. -/
noncomputable def multinodeDistProd {R r : ℝ} (distFn : Torus R r → Torus R r → ℝ)
    (σ : Finset (Torus R r)) (x : Torus R r) : ℝ :=
  ∏ y ∈ σ, distFn x y

theorem multinodeDistProd_def {R r : ℝ} (distFn : Torus R r → Torus R r → ℝ)
    (σ : Finset (Torus R r)) (x : Torus R r) :
    multinodeDistProd distFn σ x = ∏ y ∈ σ, distFn x y := by rfl

/-- Global multinode Shepard weight $W_{\mu,j}(x) = D_j(x)^{-\mu} / \sum_k D_k(x)^{-\mu}$
evaluated at off-node points. -/
noncomputable def globalShepardWeight {R r : ℝ} {κ : Type*} [Fintype κ]
    (distFn : Torus R r → Torus R r → ℝ) (σ : κ → Finset (Torus R r)) (μ : ℝ) (j : κ)
    (x : Torus R r) : ℝ :=
  (multinodeDistProd distFn (σ j) x) ^ (-μ) /
    ∑ k : κ, (multinodeDistProd distFn (σ k) x) ^ (-μ)

theorem globalShepardWeight_def {R r : ℝ} {κ : Type*} [Fintype κ]
    (distFn : Torus R r → Torus R r → ℝ) (σ : κ → Finset (Torus R r)) (μ : ℝ) (j : κ)
    (x : Torus R r) :
    globalShepardWeight distFn σ μ j x =
      (multinodeDistProd distFn (σ j) x) ^ (-μ) /
        ∑ k : κ, (multinodeDistProd distFn (σ k) x) ^ (-μ) := by rfl

/-- Global multinode Shepard operator $\mathcal{M}_\mu[f]$ on $\mathcal{T}_{R,r}$, returning
$f(x_i)$ at interpolation nodes $x_i \in X$ and $\sum_j W_{\mu,j}(x) P_j[f](x)$ on
$\mathcal{T}_{R,r} \setminus X$. -/
noncomputable def globalShepardOp {R r : ℝ} {κ : Type*} [Fintype κ]
    (distFn : Torus R r → Torus R r → ℝ) (d : ℕ) (X : Finset (Torus R r))
    (σ : κ → Finset (Torus R r)) (μ : ℝ) (f : Torus R r → ℝ) (x : Torus R r) : ℝ := by
  classical
  exact if x ∈ X then f x else
    ∑ j : κ, globalShepardWeight distFn σ μ j x * localTorusInterp R r d (σ j) f x

theorem globalShepardOp_def {R r : ℝ} {κ : Type*} [Fintype κ]
    (distFn : Torus R r → Torus R r → ℝ) (d : ℕ) (X : Finset (Torus R r))
    (σ : κ → Finset (Torus R r)) (μ : ℝ) (f : Torus R r → ℝ) (x : Torus R r) :
    globalShepardOp distFn d X σ μ f x =
      (by classical exact if x ∈ X then f x else
        ∑ j : κ, globalShepardWeight distFn σ μ j x * localTorusInterp R r d (σ j) f x) := by rfl

/-- Unnormalized compactly supported multinode function
$\omega_{\mu,j}(x) = \prod_{y \in \sigma_j} (d_E(x, y)^{-1} - R_j^{-1})_+^\mu$ on
$\mathcal{T}_{R,r}$. -/
noncomputable def csmsUnnormWeight {R r : ℝ} (σ : Finset (Torus R r)) (Rj μ : ℝ)
    (x : Torus R r) : ℝ :=
  ∏ y ∈ σ, (max ((ambientDist x y)⁻¹ - Rj⁻¹) 0) ^ μ

theorem csmsUnnormWeight_def {R r : ℝ} (σ : Finset (Torus R r)) (Rj μ : ℝ) (x : Torus R r) :
    csmsUnnormWeight σ Rj μ x = ∏ y ∈ σ, (max ((ambientDist x y)⁻¹ - Rj⁻¹) 0) ^ μ := by rfl

/-- Closed toroidal support $C_j = \bigcap_{y \in \sigma_j} \{\xi \in \mathcal{T}_{R,r} :
d_E(\xi, y) \le R_j\}$ of the $j$-th compact multinode function. -/
def torusStencilSupport {R r : ℝ} (σ : Finset (Torus R r)) (Rj : ℝ) : Set (Torus R r) :=
  ⋂ y ∈ σ, {ξ : Torus R r | ambientDist ξ y ≤ Rj}

theorem torusStencilSupport_def {R r : ℝ} (σ : Finset (Torus R r)) (Rj : ℝ) :
    torusStencilSupport σ Rj = ⋂ y ∈ σ, {ξ : Torus R r | ambientDist ξ y ≤ Rj} := by rfl

@[simp, grind =]
theorem mem_torusStencilSupport_iff {R r : ℝ} {σ : Finset (Torus R r)} {Rj : ℝ}
    {ξ : Torus R r} :
    ξ ∈ torusStencilSupport σ Rj ↔ ∀ y ∈ σ, ambientDist ξ y ≤ Rj := by
  simp [torusStencilSupport_def]

/-- Active stencil index set $J_x = \{j : x \in \mathrm{int}_{\mathcal{T}}(C_j)\}$ at an
evaluation point $x \in \mathcal{T}_{R,r}$. -/
noncomputable def torusActiveStencils {R r : ℝ} {κ : Type*} [Fintype κ]
    (σ : κ → Finset (Torus R r)) (rad : κ → ℝ) (x : Torus R r) : Finset κ := by
  classical
  exact Finset.univ.filter fun j ↦ x ∈ interior (torusStencilSupport (σ j) (rad j))

theorem torusActiveStencils_def {R r : ℝ} {κ : Type*} [Fintype κ]
    (σ : κ → Finset (Torus R r)) (rad : κ → ℝ) (x : Torus R r) :
    torusActiveStencils σ rad x =
      (by classical exact Finset.univ.filter fun j ↦
        x ∈ interior (torusStencilSupport (σ j) (rad j))) := by rfl

@[simp, grind =]
theorem mem_torusActiveStencils_iff {R r : ℝ} {κ : Type*} [Fintype κ]
    {σ : κ → Finset (Torus R r)} {rad : κ → ℝ} {x : Torus R r} {j : κ} :
    j ∈ torusActiveStencils σ rad x ↔ x ∈ interior (torusStencilSupport (σ j) (rad j)) := by
  classical simp [torusActiveStencils_def]

/-- Normalized compactly supported multinode Shepard weight
$\widetilde{W}_{\mu,j}(x) = \omega_{\mu,j}(x) / \sum_{k \in J_x} \omega_{\mu,k}(x)$ for
$j \in J_x$, and `0` for $j \notin J_x$. -/
noncomputable def csmsWeight {R r : ℝ} {κ : Type*} [Fintype κ]
    (σ : κ → Finset (Torus R r)) (rad : κ → ℝ) (μ : ℝ) (j : κ) (x : Torus R r) : ℝ := by
  classical
  exact if j ∈ torusActiveStencils σ rad x then
    csmsUnnormWeight (σ j) (rad j) μ x /
      ∑ k ∈ torusActiveStencils σ rad x, csmsUnnormWeight (σ k) (rad k) μ x
  else 0

theorem csmsWeight_def {R r : ℝ} {κ : Type*} [Fintype κ]
    (σ : κ → Finset (Torus R r)) (rad : κ → ℝ) (μ : ℝ) (j : κ) (x : Torus R r) :
    csmsWeight σ rad μ j x =
      (by classical exact if j ∈ torusActiveStencils σ rad x then
        csmsUnnormWeight (σ j) (rad j) μ x /
          ∑ k ∈ torusActiveStencils σ rad x, csmsUnnormWeight (σ k) (rad k) μ x
      else 0) := by rfl

theorem csmsWeight_of_mem_active {R r : ℝ} {κ : Type*} [Fintype κ]
    {σ : κ → Finset (Torus R r)} {rad : κ → ℝ} (μ : ℝ) {j : κ} {x : Torus R r}
    (hj : j ∈ torusActiveStencils σ rad x) :
    csmsWeight σ rad μ j x =
      csmsUnnormWeight (σ j) (rad j) μ x /
        ∑ k ∈ torusActiveStencils σ rad x, csmsUnnormWeight (σ k) (rad k) μ x := by
  classical simp [csmsWeight_def, hj]

theorem csmsWeight_of_not_mem_active {R r : ℝ} {κ : Type*} [Fintype κ]
    {σ : κ → Finset (Torus R r)} {rad : κ → ℝ} (μ : ℝ) {j : κ} {x : Torus R r}
    (hj : j ∉ torusActiveStencils σ rad x) :
    csmsWeight σ rad μ j x = 0 := by
  classical simp [csmsWeight_def, hj]

/-- Compactly supported multinode Shepard (CSMS) operator $\widetilde{\mathcal{M}}_\mu[f]$ on the
torus $\mathcal{T}_{R,r}$. -/
noncomputable def csmsOperator {R r : ℝ} {κ : Type*} [Fintype κ]
    (d : ℕ) (X : Finset (Torus R r)) (σ : κ → Finset (Torus R r)) (rad : κ → ℝ) (μ : ℝ)
    (f : Torus R r → ℝ) (x : Torus R r) : ℝ := by
  classical
  exact if x ∈ X then f x else
    ∑ j ∈ torusActiveStencils σ rad x,
      csmsWeight σ rad μ j x * localTorusInterp R r d (σ j) f x

theorem csmsOperator_def {R r : ℝ} {κ : Type*} [Fintype κ]
    (d : ℕ) (X : Finset (Torus R r)) (σ : κ → Finset (Torus R r)) (rad : κ → ℝ) (μ : ℝ)
    (f : Torus R r → ℝ) (x : Torus R r) :
    csmsOperator d X σ rad μ f x =
      (by classical exact if x ∈ X then f x else
        ∑ j ∈ torusActiveStencils σ rad x,
          csmsWeight σ rad μ j x * localTorusInterp R r d (σ j) f x) := by rfl

@[simp]
theorem csmsOperator_of_mem {R r : ℝ} {κ : Type*} [Fintype κ]
    (d : ℕ) {X : Finset (Torus R r)} (σ : κ → Finset (Torus R r)) (rad : κ → ℝ) (μ : ℝ)
    (f : Torus R r → ℝ) {x : Torus R r} (hx : x ∈ X) :
    csmsOperator d X σ rad μ f x = f x := by
  classical simp [csmsOperator_def, hx]

theorem csmsOperator_of_not_mem {R r : ℝ} {κ : Type*} [Fintype κ]
    (d : ℕ) {X : Finset (Torus R r)} (σ : κ → Finset (Torus R r)) (rad : κ → ℝ) (μ : ℝ)
    (f : Torus R r → ℝ) {x : Torus R r} (hx : x ∉ X) :
    csmsOperator d X σ rad μ f x =
      ∑ j ∈ torusActiveStencils σ rad x,
        csmsWeight σ rad μ j x * localTorusInterp R r d (σ j) f x := by
  classical simp [csmsOperator_def, hx]

/-- Ambient Euclidean diameter $\mathrm{diam}_E(\sigma) = \max_{x, y \in \sigma} d_E(x, y)$ of a
stencil $\sigma \subset \mathcal{T}_{R,r}$. -/
noncomputable def torusStencilDiam {R r : ℝ} (σ : Finset (Torus R r)) : ℝ :=
  Metric.diam (σ : Set (Torus R r))

theorem torusStencilDiam_def {R r : ℝ} (σ : Finset (Torus R r)) :
    torusStencilDiam σ = Metric.diam (σ : Set (Torus R r)) := by rfl

/-- Practical support radius $R_j = \mathrm{diam}_E(\sigma_j) + H$ associated with a stencil
$\sigma_j$ and an upper fill-distance bound $H > 0$. -/
noncomputable def torusSupportRadius {R r : ℝ} (H : ℝ) (σ : Finset (Torus R r)) : ℝ :=
  torusStencilDiam σ + H

theorem torusSupportRadius_def {R r : ℝ} (H : ℝ) (σ : Finset (Torus R r)) :
    torusSupportRadius H σ = torusStencilDiam σ + H := by rfl

/-- Fill distance $h_{X,\mathcal{T}} = \sup_{x \in \mathcal{T}} \min_{x_i \in X} d_E(x, x_i)$ of a
node set $X \subset \mathcal{T}_{R,r}$, defined via `Metric.fillDistance`. -/
noncomputable def torusFillDist {R r : ℝ} (X : Finset (Torus R r)) : ℝ :=
  Metric.fillDistance (X : Set (Torus R r)) (Set.univ : Set (Torus R r))

theorem torusFillDist_def {R r : ℝ} (X : Finset (Torus R r)) :
    torusFillDist X = Metric.fillDistance (X : Set (Torus R r)) (Set.univ : Set (Torus R r)) := by
  rfl

/-- Maximal support radius $\rho_h = \max_{1 \le j \le L_h} R_{j,h}$ of a stencil family. -/
noncomputable def maxSupportRadius {κ : Type*} (rad : κ → ℝ) : ℝ :=
  sSup (Set.range rad)

theorem maxSupportRadius_def {κ : Type*} (rad : κ → ℝ) :
    maxSupportRadius rad = sSup (Set.range rad) := by rfl

/-- Local stability factor
$\Lambda_h = \sup_{x \in \mathcal{T}} \max_{j \in J_{x,h}} \sum_{k=1}^{m_d} |\ell_{j_k,h}(x)|$
of a unisolvent stencil family on $\mathcal{T}_{R,r}$. -/
noncomputable def localLebesgueFactor {R r : ℝ} {κ : Type*} [Fintype κ] {d : ℕ}
    {σ : κ → Finset (Torus R r)} (huni : ∀ j, IsTorusUnisolvent R r d (σ j)) (rad : κ → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ (x : Torus R r) (j : κ),
    j ∈ torusActiveStencils σ rad x ∧ v = stencilLebesgueSum (huni j) x}

theorem localLebesgueFactor_def {R r : ℝ} {κ : Type*} [Fintype κ] {d : ℕ}
    {σ : κ → Finset (Torus R r)} (huni : ∀ j, IsTorusUnisolvent R r d (σ j)) (rad : κ → ℝ) :
    localLebesgueFactor huni rad =
      sSup {v : ℝ | ∃ (x : Torus R r) (j : κ),
        j ∈ torusActiveStencils σ rad x ∧ v = stencilLebesgueSum (huni j) x} := by rfl

/-- Uniform supremum norm $\|g\|_{L^\infty(\mathcal{T})} = \sup_{x \in \mathcal{T}} |g(x)|$ on
$\mathcal{T}_{R,r}$, reusing `Shepard.supNormOn`. -/
noncomputable def torusLInfNorm {R r : ℝ} (g : Torus R r → ℝ) : ℝ :=
  Shepard.supNormOn (Set.univ : Set (Torus R r)) g

theorem torusLInfNorm_def {R r : ℝ} (g : Torus R r → ℝ) :
    torusLInfNorm g = Shepard.supNormOn (Set.univ : Set (Torus R r)) g := by rfl

end Papers.arxiv_2609_02259
