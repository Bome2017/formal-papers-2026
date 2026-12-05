module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri N. Berdinsky, "Henstock--Kurzweil
   Gauge Integral in the Non--Gaussian Regime: A Machine--Verified Construction",
   arXiv:2609.10793 (v1), https://arxiv.org/abs/2609.10793. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.BoxIntegral.Basic
public import Mathlib.Analysis.BoxIntegral.Partition.Measure
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import PaperLib.Analysis.BoxIntegral.Hierarchy
import Mathlib.Analysis.BoxIntegral.Integrability
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Cylindrical Henstock–Kurzweil Gauge Integration and the Fundamental Gaussian Equality

This module formalizes the mathematical preliminaries on cylindrical intervals, gauges,
$\delta$-fine cylindrical partitions, Cousin's lemma, Henstock–Kurzweil (HK) gauge integration,
Lebesgue compatibility, and the finite-dimensional Gaussian gauge integral and two-point function
from Section 2 of Yuri N. Berdinsky, *"Henstock–Kurzweil Gauge Integral in the Non–Gaussian
Regime: A Machine–Verified Construction"*, `arXiv:2609.10793v1`. All results are proved
completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2609.10793».cylindricalCoord`, `Papers.«arxiv-2609.10793».cylindricalLift`,
  `Papers.«arxiv-2609.10793».CylindricalInterval`,
  `Papers.«arxiv-2609.10793».CylindricalInterval.ofBox`: finite-rank orthonormal coordinate
  projections and cylindrical intervals $I = \{\varphi \in \mathcal{H} : P\varphi \in J\}$ on a
  real Hilbert space $\mathcal{H}$, together with elementary base volume and the canonical
  coordinate-box constructor on $\mathbb{R}^n$.
- `Papers.«arxiv-2609.10793».Gauge`,
  `Papers.«arxiv-2609.10793».TaggedCylindricalPartition`,
  `Papers.«arxiv-2609.10793».TaggedCylindricalPartition.IsDeltaFine`,
  `Papers.«arxiv-2609.10793».exists_isDeltaFine_taggedCylindricalPartition`,
  `Papers.«arxiv-2609.10793».exists_isDeltaFine_euclidean`: gauges $\delta : \mathcal{H} \to
  (0, \infty)$, Henstock tagged cylindrical partitions, Euclidean $\delta$-fineness, and
  Cousin's lemma guaranteeing $\delta$-fine partitions for every gauge.
- `Papers.«arxiv-2609.10793».HasBoxHKIntegral`,
  `Papers.«arxiv-2609.10793».hasBoxHKIntegral_iff_henstock`,
  `Papers.«arxiv-2609.10793».hasBoxHKIntegral_iff_cylindrical`,
  `Papers.«arxiv-2609.10793».hasBoxHKIntegral_of_integrableOn`,
  `Papers.«arxiv-2609.10793».hasBoxHKIntegral_iff_integrableOn_of_nonneg`: Henstock–Kurzweil
  box integration, its exact $\varepsilon$-$\delta$ Riemann-sum characterizations over both
  sup-norm and Euclidean $\delta$-fine cylindrical partitions, and Lebesgue compatibility on
  bounded boxes.
- `Papers.«arxiv-2609.10793».cubeBox`,
  `Papers.«arxiv-2609.10793».HasImproperHKIntegral`,
  `Papers.«arxiv-2609.10793».hasImproperHKIntegral_of_integrable`: improper full-space HK
  integration on $\mathbb{R}^n$ via cube exhaustion $(-R, R]^n$, uniqueness, linearity, and
  agreement with the Lebesgue integral for integrable functionals.
- `Papers.«arxiv-2609.10793».gaussianQuadraticAction`,
  `Papers.«arxiv-2609.10793».gaussianPartitionValue`,
  `Papers.«arxiv-2609.10793».integrable_exp_neg_gaussianQuadraticAction`,
  `Papers.«arxiv-2609.10793».integral_exp_neg_gaussianQuadraticAction`,
  `Papers.«arxiv-2609.10793».hasImproperHKIntegral_gaussianQuadraticAction`,
  `Papers.«arxiv-2609.10793».integral_mul_exp_neg_gaussianQuadraticAction`,
  `Papers.«arxiv-2609.10793».hasImproperHKIntegral_mul_gaussianQuadraticAction`,
  `Papers.«arxiv-2609.10793».exists_nondegenerate_cylindricalGauge_witness`: the free quadratic
  action $\frac{1}{2}\varphi^T A\varphi$, partition value $(2\pi)^{n/2}(\det A)^{-1/2}$, Bochner
  and HK Gaussian partition function identities, free-field two-point correlation identity, and
  an explicit non-diagonal $2 \times 2$ positive-definite and rank-1 cylindrical witness.

## Source correspondence

Corresponds to `HkNonGaussian_en.tex` (`arXiv:2609.10793v1`),
Section 2 (`\label{sec:prelim}`, lines 301–407):
- Section 2.2, Definition 2.1 (lines 327–335): `CylindricalInterval`,
  `CylindricalInterval.coord`, `CylindricalInterval.toSet`, `CylindricalInterval.baseVolume`,
  `CylindricalInterval.ofBox`.
- Section 2.2, Definition 2.2 & Cousin's lemma (lines 337–358): `Gauge`,
  `TaggedCylindricalPartition`, `TaggedCylindricalPartition.IsDeltaFine`,
  `exists_isDeltaFine_taggedCylindricalPartition`, `exists_isDeltaFine_euclidean`.
- Section 2.2, Definition 2.3 & Remark 2.4 (`\label{rem:compat}`, lines 345–369):
  `HasBoxHKIntegral`, `hasBoxHKIntegral_iff_cylindrical`,
  `hasBoxHKIntegral_of_integrableOn`, `hasBoxHKIntegral_iff_integrableOn_of_nonneg`,
  `HasImproperHKIntegral`, `hasImproperHKIntegral_of_integrable`.
- Section 2.3, Theorem 2.5 (`\label{thm:gauss}`, lines 371–398) & Remark 2.6 (lines 399–406):
  `gaussianQuadraticAction`, `gaussianPartitionValue`, `gaussianPartitionValue_eq_sqrt`,
  `gaussianPartitionValue_eq_prod_eigenvalues`, `integrable_exp_neg_gaussianQuadraticAction`,
  `integral_exp_neg_gaussianQuadraticAction`, `hasImproperHKIntegral_gaussianQuadraticAction`,
  `integral_mul_exp_neg_gaussianQuadraticAction`,
  `hasImproperHKIntegral_mul_gaussianQuadraticAction`.

## Formalization notes

See `Papers/arxiv-2609.10793/README.md` (`## Formalization Notes`) for Section 2.2 closed-box vs.
half-open tag convention for Cousin's lemma, verified by `strictHalfOpenTag_cousin_counterexample`
in `InfluenceFunctional.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_10793

open MeasureTheory Set Filter Finset
open scoped BigOperators NNReal Topology

/-! ### Cylindrical intervals and finite-rank coordinate projections -/

/-- Finite-rank coordinate map `P : H → (Fin k → ℝ)` associated with a family of `k` vectors
`e : Fin k → H` in a real inner product space, sending `φ` to `r ↦ ⟪e r, φ⟫_ℝ`. -/
def cylindricalCoord {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {k : ℕ}
    (e : Fin k → H) (φ : H) : Fin k → ℝ :=
  fun r ↦ @inner ℝ H _ (e r) φ

theorem cylindricalCoord_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {k : ℕ}
    (e : Fin k → H) :
    cylindricalCoord e = fun φ r ↦ @inner ℝ H _ (e r) φ := by
  rfl

@[simp]
theorem cylindricalCoord_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {k : ℕ}
    (e : Fin k → H) (φ : H) (r : Fin k) :
    cylindricalCoord e φ r = @inner ℝ H _ (e r) φ := by
  rfl

/-- Isometric synthesis map `(Fin k → ℝ) → H` sending coordinates `x` to `∑ r, x r • e r`. -/
def cylindricalLift {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {k : ℕ}
    (e : Fin k → H) (x : Fin k → ℝ) : H :=
  ∑ r : Fin k, x r • e r

theorem cylindricalLift_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {k : ℕ}
    (e : Fin k → H) :
    cylindricalLift e = fun x ↦ ∑ r : Fin k, x r • e r := by
  rfl

@[simp]
theorem cylindricalLift_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {k : ℕ}
    (e : Fin k → H) (x : Fin k → ℝ) :
    cylindricalLift e x = ∑ r : Fin k, x r • e r := by
  rfl

/-- For an orthonormal family `e`, `cylindricalCoord e` is a left inverse to
`cylindricalLift e`. -/
theorem cylindricalCoord_cylindricalLift {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {k : ℕ} {e : Fin k → H} (he : Orthonormal ℝ e) (x : Fin k → ℝ) :
    cylindricalCoord e (cylindricalLift e x) = x := by
  ext r
  simp only [cylindricalCoord_apply, cylindricalLift_apply, inner_sum, inner_smul_right]
  have horth : ∀ s : Fin k, @inner ℝ H _ (e r) (e s) = if r = s then 1 else 0 := by
    intro s
    by_cases hrs : r = s
    · subst hrs
      simp [he.1 r]
    · simp [hrs, he.2 hrs]
  simp [horth]

/-- On `EuclideanSpace ℝ (Fin n)`, the coordinate projection along the standard orthonormal basis
`EuclideanSpace.basisFun (Fin n) ℝ` recovers the underlying tuple `WithLp.ofLp φ`. -/
@[simp]
theorem cylindricalCoord_basisFun {n : ℕ} (φ : EuclideanSpace ℝ (Fin n)) :
    cylindricalCoord (EuclideanSpace.basisFun (Fin n) ℝ) φ = WithLp.ofLp φ := by
  ext r
  rw [cylindricalCoord_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  simp

/-- On `EuclideanSpace ℝ (Fin n)`, lifting a tuple along `EuclideanSpace.basisFun (Fin n) ℝ`
produces `WithLp.toLp 2 x`. -/
theorem cylindricalLift_basisFun {n : ℕ} (x : Fin n → ℝ) :
    cylindricalLift (EuclideanSpace.basisFun (Fin n) ℝ) x = WithLp.toLp 2 x := by
  ext r
  simp [cylindricalLift_apply, EuclideanSpace.basisFun_apply, Pi.single_apply]

/-- A cylindrical interval on a real Hilbert space `H` of finite coordinate rank `rank`,
determined by an orthonormal family `e : Fin rank → H` and a bounded half-open base box
`base = ∏_{r=1}^{rank} (a_r, b_r]` in `ℝ^{rank}`. -/
structure CylindricalInterval (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  /-- Number of constrained orthonormal coordinates. -/
  rank : ℕ
  /-- Orthonormal coordinate vectors in `H`. -/
  e : Fin rank → H
  /-- Orthonormality of the coordinate vectors `e`. -/
  orthonormal_e : Orthonormal ℝ e
  /-- Half-open bounded base box `∏_r (a_r, b_r]` in `ℝ^{rank}`. -/
  base : BoxIntegral.Box (Fin rank)

namespace CylindricalInterval

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Coordinate projection `H → (Fin I.rank → ℝ)` of a cylindrical interval `I`. -/
def coord (I : CylindricalInterval H) (φ : H) : Fin I.rank → ℝ :=
  cylindricalCoord I.e φ

theorem coord_def (I : CylindricalInterval H) :
    I.coord = cylindricalCoord I.e := by
  rfl

@[simp]
theorem coord_apply (I : CylindricalInterval H) (φ : H) (r : Fin I.rank) :
    I.coord φ r = @inner ℝ H _ (I.e r) φ := by
  rfl

/-- Half-open cylindrical subset `{φ ∈ H | I.coord φ ∈ I.base}` in `H`. -/
def toSet (I : CylindricalInterval H) : Set H :=
  {φ | I.coord φ ∈ (I.base : Set (Fin I.rank → ℝ))}

theorem toSet_def (I : CylindricalInterval H) :
    I.toSet = {φ | I.coord φ ∈ (I.base : Set (Fin I.rank → ℝ))} := by
  rfl

@[simp]
theorem mem_toSet_iff (I : CylindricalInterval H) (φ : H) :
    φ ∈ I.toSet ↔ I.coord φ ∈ (I.base : Set (Fin I.rank → ℝ)) := by
  rfl

/-- Closed cylindrical subset `{φ ∈ H | I.coord φ ∈ Box.Icc I.base}` in `H`. -/
def closedSet (I : CylindricalInterval H) : Set H :=
  {φ | I.coord φ ∈ BoxIntegral.Box.Icc I.base}

theorem closedSet_def (I : CylindricalInterval H) :
    I.closedSet = {φ | I.coord φ ∈ BoxIntegral.Box.Icc I.base} := by
  rfl

@[simp]
theorem mem_closedSet_iff (I : CylindricalInterval H) (φ : H) :
    φ ∈ I.closedSet ↔ I.coord φ ∈ BoxIntegral.Box.Icc I.base := by
  rfl

theorem toSet_subset_closedSet (I : CylindricalInterval H) :
    I.toSet ⊆ I.closedSet := by
  intro _ hφ
  rw [mem_toSet_iff] at hφ
  rw [mem_closedSet_iff]
  exact BoxIntegral.Box.coe_subset_Icc hφ

/-- Elementary volume `∏_r (b_r - a_r)` of the base box of a cylindrical interval. -/
def baseVolume (I : CylindricalInterval H) : ℝ :=
  ∏ r : Fin I.rank, (I.base.upper r - I.base.lower r)

theorem baseVolume_def (I : CylindricalInterval H) :
    I.baseVolume = ∏ r : Fin I.rank, (I.base.upper r - I.base.lower r) := by
  rfl

theorem baseVolume_pos (I : CylindricalInterval H) : 0 < I.baseVolume := by
  rw [baseVolume_def]
  exact Finset.prod_pos fun r _ ↦ sub_pos.mpr (I.base.lower_lt_upper r)

theorem baseVolume_eq_volume_real (I : CylindricalInterval H) :
    I.baseVolume = (MeasureTheory.volume : Measure (Fin I.rank → ℝ)).real I.base := by
  rw [baseVolume_def, MeasureTheory.measureReal_def, BoxIntegral.Box.volume_apply']

/-- Canonical full-rank cylindrical interval on `EuclideanSpace ℝ (Fin n)` associated with a
coordinate box `B : BoxIntegral.Box (Fin n)` via the standard orthonormal basis. -/
@[expose]
def ofBox {n : ℕ} (B : BoxIntegral.Box (Fin n)) :
    CylindricalInterval (EuclideanSpace ℝ (Fin n)) where
  rank := n
  e := EuclideanSpace.basisFun (Fin n) ℝ
  orthonormal_e := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal
  base := B

@[simp]
theorem ofBox_rank {n : ℕ} (B : BoxIntegral.Box (Fin n)) :
    (ofBox B).rank = n :=
  rfl

@[simp]
theorem ofBox_base {n : ℕ} (B : BoxIntegral.Box (Fin n)) :
    (ofBox B).base = B :=
  rfl

@[simp]
theorem ofBox_coord {n : ℕ} (B : BoxIntegral.Box (Fin n)) (φ : EuclideanSpace ℝ (Fin n)) :
    (ofBox B).coord φ = WithLp.ofLp φ := by
  rw [coord_def]
  exact cylindricalCoord_basisFun φ

theorem mem_ofBox_toSet_iff {n : ℕ} (B : BoxIntegral.Box (Fin n)) (φ : EuclideanSpace ℝ (Fin n)) :
    φ ∈ (ofBox B).toSet ↔ WithLp.ofLp φ ∈ (B : Set (Fin n → ℝ)) := by
  rw [mem_toSet_iff, ofBox_coord, ofBox_base]
  rfl

@[simp]
theorem ofBox_baseVolume {n : ℕ} (B : BoxIntegral.Box (Fin n)) :
    (ofBox B).baseVolume = ∏ r : Fin n, (B.upper r - B.lower r) := by
  rw [baseVolume_def, ofBox_base]
  rfl

end CylindricalInterval

/-! ### Gauges, tagged cylindrical partitions, Euclidean $\delta$-fineness, and Cousin's lemma -/

/-- A gauge on a space `X` is a strictly positive function `δ : X → (0, ∞)`. -/
abbrev Gauge (X : Type*) := X → Set.Ioi (0 : ℝ)

/-- Positivity of the value of a gauge `δ` at any point `x`. -/
theorem Gauge.pos {X : Type*} (δ : Gauge X) (x : X) : 0 < (δ x : ℝ) :=
  (δ x).2

/-- Norm comparison between sup-norm on `Fin k → ℝ` and Euclidean norm on
`EuclideanSpace ℝ (Fin k)`: the sup-norm never exceeds the Euclidean norm. -/
private theorem pi_norm_le_euclidean_norm {k : ℕ} (z : Fin k → ℝ) :
    ‖z‖ ≤ ‖WithLp.toLp 2 z‖ := by
  refine pi_norm_le_iff_of_nonneg (norm_nonneg (WithLp.toLp 2 z)) |>.mpr fun i ↦ ?_
  rw [EuclideanSpace.norm_eq]
  have hle : ‖z i‖ ^ 2 ≤ ∑ j : Fin k, ‖z j‖ ^ 2 :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖z j‖) (Finset.mem_univ i)
  calc
    ‖z i‖ = Real.sqrt (‖z i‖ ^ 2) := (Real.sqrt_sq (norm_nonneg (z i))).symm
    _ ≤ Real.sqrt (∑ j : Fin k, ‖z j‖ ^ 2) := Real.sqrt_le_sqrt hle

/-- Norm comparison between Euclidean norm on `EuclideanSpace ℝ (Fin k)` and sup-norm on
`Fin k → ℝ`: `‖WithLp.toLp 2 z‖ ≤ √(k + 1) * ‖z‖` uniformly in `k : ℕ`. -/
private theorem euclidean_norm_le_sqrt_succ_mul_pi_norm {k : ℕ} (z : Fin k → ℝ) :
    ‖WithLp.toLp 2 z‖ ≤ Real.sqrt ((k : ℝ) + 1) * ‖z‖ := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq (norm_nonneg z),
    ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
  refine Real.sqrt_le_sqrt ?_
  calc
    ∑ i : Fin k, ‖z i‖ ^ 2 ≤ ∑ _i : Fin k, ‖z‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact sq_le_sq' (by linarith [norm_le_pi_norm z i, norm_nonneg (z i)])
        (norm_le_pi_norm z i)
    _ = (k : ℝ) * ‖z‖ ^ 2 := by simp
    _ ≤ ((k : ℝ) + 1) * ‖z‖ ^ 2 := by nlinarith [sq_nonneg ‖z‖]

/-- A Henstock tagged cylindrical partition of `{φ ∈ H | cylindricalCoord e φ ∈ I₀}` into finitely
many pairwise disjoint cylindrical subintervals `{φ ∈ H | cylindricalCoord e φ ∈ J}` (`J ∈ boxes`)
with tags `tag J ∈ H` whose coordinate projections lie in the closed subboxes `Box.Icc J`. -/
structure TaggedCylindricalPartition {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {k : ℕ} (e : Fin k → H) (I₀ : BoxIntegral.Box (Fin k)) where
  /-- Finite pairwise disjoint prepartition of the base box `I₀`. -/
  prepartition : BoxIntegral.Prepartition I₀
  /-- The base subboxes cover all of `I₀`. -/
  isPartition : prepartition.IsPartition
  /-- Tag `φ_J ∈ H` assigned to each subbox `J`. -/
  tag : BoxIntegral.Box (Fin k) → H
  /-- Henstock tag condition: `cylindricalCoord e (tag J) ∈ Box.Icc J` for every `J ∈ boxes`. -/
  tag_mem_closedBase :
    ∀ J ∈ prepartition, cylindricalCoord e (tag J) ∈ BoxIntegral.Box.Icc J

namespace TaggedCylindricalPartition

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {k : ℕ} {e : Fin k → H} {I₀ : BoxIntegral.Box (Fin k)}

/-- A tagged cylindrical partition `P` is `δ`-fine if for every subbox `J` of `P`, its closed base
`Box.Icc J` is contained in the open Euclidean ball of radius `δ (P.tag J)` centered at
`cylindricalCoord e (P.tag J)` in `ℝ^k`. -/
def IsDeltaFine (P : TaggedCylindricalPartition e I₀) (δ : Gauge H) : Prop :=
  ∀ J ∈ P.prepartition, ∀ y ∈ BoxIntegral.Box.Icc J,
    ‖WithLp.toLp 2 y - WithLp.toLp 2 (cylindricalCoord e (P.tag J))‖ < (δ (P.tag J) : ℝ)

theorem isDeltaFine_def (P : TaggedCylindricalPartition e I₀) (δ : Gauge H) :
    P.IsDeltaFine δ ↔
      ∀ J ∈ P.prepartition, ∀ y ∈ BoxIntegral.Box.Icc J,
        ‖WithLp.toLp 2 y - WithLp.toLp 2 (cylindricalCoord e (P.tag J))‖ < (δ (P.tag J) : ℝ) := by
  rfl

/-- If `P` is Euclidean `δ`-fine, then every `y ∈ Box.Icc J` also lies in the open `ℓ^∞` ball
`Metric.ball (cylindricalCoord e (P.tag J)) (δ (P.tag J))` on `Fin k → ℝ`. -/
theorem mem_ball_of_isDeltaFine {P : TaggedCylindricalPartition e I₀} {δ : Gauge H}
    (hP : P.IsDeltaFine δ) {J : BoxIntegral.Box (Fin k)} (hJ : J ∈ P.prepartition)
    {y : Fin k → ℝ} (hy : y ∈ BoxIntegral.Box.Icc J) :
    y ∈ Metric.ball (cylindricalCoord e (P.tag J)) (δ (P.tag J) : ℝ) := by
  rw [isDeltaFine_def] at hP
  rw [Metric.mem_ball, dist_eq_norm]
  calc
    ‖y - cylindricalCoord e (P.tag J)‖
      ≤ ‖WithLp.toLp 2 (y - cylindricalCoord e (P.tag J))‖ :=
      pi_norm_le_euclidean_norm _
    _ = ‖WithLp.toLp 2 y - WithLp.toLp 2 (cylindricalCoord e (P.tag J))‖ := rfl
    _ < (δ (P.tag J) : ℝ) := hP J hJ y hy

/-- Cylindrical Riemann sum `∑_J F(φ_J) μ(J)` of a functional `F : H → ℝ` over `P`. -/
def riemannSum (P : TaggedCylindricalPartition e I₀) (F : H → ℝ) : ℝ :=
  ∑ J ∈ P.prepartition.boxes, F (P.tag J) * ∏ r : Fin k, (J.upper r - J.lower r)

theorem riemannSum_def (P : TaggedCylindricalPartition e I₀) (F : H → ℝ) :
    P.riemannSum F =
      ∑ J ∈ P.prepartition.boxes, F (P.tag J) * ∏ r : Fin k, (J.upper r - J.lower r) := by
  rfl

/-- Projection of a `TaggedCylindricalPartition` to a `BoxIntegral.TaggedPrepartition I₀`. -/
def toTaggedPrepartition (P : TaggedCylindricalPartition e I₀) :
    BoxIntegral.TaggedPrepartition I₀ where
  toPrepartition := P.prepartition
  tag J :=
    @ite _ (J ∈ P.prepartition) (Classical.propDecidable _)
      (cylindricalCoord e (P.tag J)) I₀.upper
  tag_mem_Icc J := by
    classical
    split_ifs with hJ
    · exact BoxIntegral.Box.le_iff_Icc.mp (P.prepartition.le_of_mem' J hJ)
        (P.tag_mem_closedBase J hJ)
    · exact I₀.upper_mem_Icc

@[simp]
theorem toTaggedPrepartition_boxes (P : TaggedCylindricalPartition e I₀) :
    P.toTaggedPrepartition.boxes = P.prepartition.boxes := by
  rfl

@[simp]
theorem mem_toTaggedPrepartition_iff (P : TaggedCylindricalPartition e I₀)
    (J : BoxIntegral.Box (Fin k)) :
    J ∈ P.toTaggedPrepartition ↔ J ∈ P.prepartition := by
  rfl

theorem toTaggedPrepartition_tag_of_mem (P : TaggedCylindricalPartition e I₀)
    {J : BoxIntegral.Box (Fin k)} (hJ : J ∈ P.prepartition) :
    P.toTaggedPrepartition.tag J = cylindricalCoord e (P.tag J) := by
  classical
  dsimp only [toTaggedPrepartition]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hJ h

theorem toTaggedPrepartition_isPartition (P : TaggedCylindricalPartition e I₀) :
    P.toTaggedPrepartition.IsPartition := by
  exact P.isPartition

theorem toTaggedPrepartition_isHenstock (P : TaggedCylindricalPartition e I₀) :
    P.toTaggedPrepartition.IsHenstock := by
  intro J hJ
  have hmem : J ∈ P.prepartition := hJ
  rw [toTaggedPrepartition_tag_of_mem P hmem]
  exact P.tag_mem_closedBase J hmem

/-- For a cylindrical functional `F = f ∘ cylindricalCoord e`, the cylindrical Riemann sum over
`P` agrees identically with Mathlib's `BoxIntegral.integralSum` over `P.toTaggedPrepartition`. -/
theorem riemannSum_comp_coord (P : TaggedCylindricalPartition e I₀) (f : (Fin k → ℝ) → ℝ) :
    P.riemannSum (fun φ ↦ f (cylindricalCoord e φ)) =
      BoxIntegral.integralSum f BoxIntegral.BoxAdditiveMap.volume P.toTaggedPrepartition := by
  rw [riemannSum_def, BoxIntegral.integralSum, toTaggedPrepartition_boxes]
  refine Finset.sum_congr rfl fun J hJ ↦ ?_
  have hmem : J ∈ P.prepartition := hJ
  rw [toTaggedPrepartition_tag_of_mem P hmem, BoxIntegral.BoxAdditiveMap.volume_apply,
    smul_eq_mul, mul_comm]

/-- Lifting a Henstock `BoxIntegral.TaggedPrepartition I₀` along an orthonormal system `e` yields
a `TaggedCylindricalPartition e I₀`. -/
def ofTaggedPrepartition (he : Orthonormal ℝ e) (π : BoxIntegral.TaggedPrepartition I₀)
    (hπp : π.IsPartition) (hπH : π.IsHenstock) :
    TaggedCylindricalPartition e I₀ where
  prepartition := π.toPrepartition
  isPartition := hπp
  tag J := cylindricalLift e (π.tag J)
  tag_mem_closedBase J hJ := by
    rw [cylindricalCoord_cylindricalLift he]
    exact hπH J hJ

@[simp]
theorem riemannSum_ofTaggedPrepartition (he : Orthonormal ℝ e)
    (π : BoxIntegral.TaggedPrepartition I₀) (hπp : π.IsPartition) (hπH : π.IsHenstock)
    (F : H → ℝ) :
    (ofTaggedPrepartition he π hπp hπH).riemannSum F =
      BoxIntegral.integralSum (fun x ↦ F (cylindricalLift e x))
        BoxIntegral.BoxAdditiveMap.volume π := by
  rw [riemannSum_def, BoxIntegral.integralSum]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [BoxIntegral.BoxAdditiveMap.volume_apply, smul_eq_mul, mul_comm]
  rfl

end TaggedCylindricalPartition

/-- Scaled coordinate gauge `(δ (cylindricalLift e x)) / (2 * √(k + 1))` used to transfer
sup-norm subordination to strict Euclidean `δ`-fineness. -/
private def scaledCoordGauge {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {k : ℕ}
    (e : Fin k → H) (δ : Gauge H) : Gauge (Fin k → ℝ) :=
  fun x ↦
    ⟨(δ (cylindricalLift e x) : ℝ) / (2 * Real.sqrt ((k : ℝ) + 1)),
      div_pos (δ.pos _) (mul_pos zero_lt_two (Real.sqrt_pos.mpr (by positivity)))⟩

private theorem isDeltaFine_ofTaggedPrepartition_scaledCoordGauge {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {k : ℕ} {e : Fin k → H}
    (he : Orthonormal ℝ e) {I₀ : BoxIntegral.Box (Fin k)} (δ : Gauge H)
    {π : BoxIntegral.TaggedPrepartition I₀} (hπp : π.IsPartition) (hπH : π.IsHenstock)
    (hsub : π.IsSubordinate (scaledCoordGauge e δ)) :
    (TaggedCylindricalPartition.ofTaggedPrepartition he π hπp hπH).IsDeltaFine δ := by
  rw [TaggedCylindricalPartition.isDeltaFine_def]
  intro J hJ y hy
  have hmem : y ∈ Metric.closedBall (π.tag J) (scaledCoordGauge e δ (π.tag J) : ℝ) :=
    hsub J hJ hy
  rw [Metric.mem_closedBall, dist_eq_norm] at hmem
  dsimp only [scaledCoordGauge] at hmem
  have hcoord :
      cylindricalCoord e
        ((TaggedCylindricalPartition.ofTaggedPrepartition he π hπp hπH).tag J) = π.tag J :=
    cylindricalCoord_cylindricalLift he (π.tag J)
  rw [hcoord]
  have hsqrt_pos : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hδpos : 0 < (δ (cylindricalLift e (π.tag J)) : ℝ) := δ.pos _
  calc
    ‖WithLp.toLp 2 y - WithLp.toLp 2 (π.tag J)‖
      = ‖WithLp.toLp 2 (y - π.tag J)‖ := rfl
    _ ≤ Real.sqrt ((k : ℝ) + 1) * ‖y - π.tag J‖ :=
      euclidean_norm_le_sqrt_succ_mul_pi_norm (y - π.tag J)
    _ ≤ Real.sqrt ((k : ℝ) + 1) *
          ((δ (cylindricalLift e (π.tag J)) : ℝ) / (2 * Real.sqrt ((k : ℝ) + 1))) := by
      gcongr
    _ = (δ (cylindricalLift e (π.tag J)) : ℝ) / 2 := by
      have hne : Real.sqrt ((k : ℝ) + 1) ≠ 0 := hsqrt_pos.ne'
      field_simp [hne]
    _ < (δ (cylindricalLift e (π.tag J)) : ℝ) := half_lt_self hδpos

/-- **Cousin's lemma for cylindrical partitions**: for any real Hilbert space `H`, any orthonormal
system `e : Fin k → H`, any bounded base box `I₀ : BoxIntegral.Box (Fin k)`, and any gauge
`δ : Gauge H`, there exists a `δ`-fine Henstock tagged cylindrical partition of `I₀`. -/
theorem exists_isDeltaFine_taggedCylindricalPartition {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {k : ℕ} {e : Fin k → H} (he : Orthonormal ℝ e)
    (I₀ : BoxIntegral.Box (Fin k)) (δ : Gauge H) :
    ∃ P : TaggedCylindricalPartition e I₀, P.IsDeltaFine δ := by
  obtain ⟨π, hbase, hπp⟩ :=
    BoxIntegral.IntegrationParams.exists_memBaseSet_isPartition
      BoxIntegral.IntegrationParams.Henstock I₀ le_rfl (scaledCoordGauge e δ)
  have hπH : π.IsHenstock := hbase.isHenstock rfl
  exact ⟨TaggedCylindricalPartition.ofTaggedPrepartition he π hπp hπH,
    isDeltaFine_ofTaggedPrepartition_scaledCoordGauge he δ hπp hπH hbase.isSubordinate⟩

/-- **Cousin's lemma on Euclidean space**: on `EuclideanSpace ℝ (Fin k)`, every gauge `δ` admits a
`δ`-fine Henstock tagged cylindrical partition of any coordinate box `I₀`. -/
theorem exists_isDeltaFine_euclidean {k : ℕ} (I₀ : BoxIntegral.Box (Fin k))
    (δ : Gauge (EuclideanSpace ℝ (Fin k))) :
    ∃ P : TaggedCylindricalPartition (EuclideanSpace.basisFun (Fin k) ℝ) I₀,
      P.IsDeltaFine δ :=
  exists_isDeltaFine_taggedCylindricalPartition
    (EuclideanSpace.basisFun (Fin k) ℝ).orthonormal I₀ δ

/-! ### Henstock–Kurzweil box integral, $\varepsilon$-$\delta$ theory, and Lebesgue agreement -/

/-- A function `F : (Fin n → ℝ) → ℝ` has Henstock–Kurzweil box integral `Z` over a bounded box
`B` when its Riemann sums converge to `Z` along the Henstock gauge filter with respect to
elementary box volume. -/
def HasBoxHKIntegral {n : ℕ} (B : BoxIntegral.Box (Fin n)) (F : (Fin n → ℝ) → ℝ) (Z : ℝ) :
    Prop :=
  BoxIntegral.HasIntegral B BoxIntegral.IntegrationParams.Henstock F
    BoxIntegral.BoxAdditiveMap.volume Z

theorem hasBoxHKIntegral_def {n : ℕ} (B : BoxIntegral.Box (Fin n)) (F : (Fin n → ℝ) → ℝ)
    (Z : ℝ) :
    HasBoxHKIntegral B F Z ↔
      BoxIntegral.HasIntegral B BoxIntegral.IntegrationParams.Henstock F
        BoxIntegral.BoxAdditiveMap.volume Z := by
  rfl

private theorem memBaseSet_henstock_iff {n : ℕ} {B : BoxIntegral.Box (Fin n)} {c : ℝ≥0}
    {r : Gauge (Fin n → ℝ)} {π : BoxIntegral.TaggedPrepartition B} :
    BoxIntegral.IntegrationParams.Henstock.MemBaseSet B c r π ↔
      π.IsSubordinate r ∧ π.IsHenstock := by
  constructor
  · intro h
    exact ⟨h.isSubordinate, h.isHenstock rfl⟩
  · rintro ⟨hsub, hH⟩
    exact ⟨hsub, fun _ ↦ hH, fun h ↦ absurd h Bool.false_ne_true,
      fun h ↦ absurd h Bool.false_ne_true⟩

/-- Characterization of `HasBoxHKIntegral` in terms of `ε`-`δ` Riemann sums over Henstock tagged
partitions subordinate to a gauge `δ` on `Fin n → ℝ`. -/
theorem hasBoxHKIntegral_iff_henstock {n : ℕ} (B : BoxIntegral.Box (Fin n))
    (F : (Fin n → ℝ) → ℝ) (Z : ℝ) :
    HasBoxHKIntegral B F Z ↔
      ∀ ε > 0, ∃ δ : Gauge (Fin n → ℝ),
        ∀ π : BoxIntegral.TaggedPrepartition B,
          π.IsPartition → π.IsHenstock → π.IsSubordinate δ →
            |∑ J ∈ π.boxes, F (π.tag J) * (∏ r : Fin n, (J.upper r - J.lower r)) - Z| < ε := by
  rw [hasBoxHKIntegral_def, BoxIntegral.hasIntegral_iff]
  constructor
  · intro h ε hε
    obtain ⟨r, _, hr⟩ := h (ε / 2) (half_pos hε)
    refine ⟨r 0, fun π hπp hπH hsub ↦ ?_⟩
    have hmem : BoxIntegral.IntegrationParams.Henstock.MemBaseSet B 0 (r 0) π :=
      memBaseSet_henstock_iff.mpr ⟨hsub, hπH⟩
    have hdist := hr 0 π hmem hπp
    rw [Real.dist_eq] at hdist
    have hsum :
        BoxIntegral.integralSum F BoxIntegral.BoxAdditiveMap.volume π =
          ∑ J ∈ π.boxes, F (π.tag J) * (∏ r : Fin n, (J.upper r - J.lower r)) := by
      unfold BoxIntegral.integralSum
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      rw [BoxIntegral.BoxAdditiveMap.volume_apply, smul_eq_mul, mul_comm]
    rw [← hsum]
    exact lt_of_le_of_lt hdist (half_lt_self hε)
  · intro h ε hε
    obtain ⟨δ, hδ⟩ := h ε hε
    refine ⟨fun _ ↦ δ,
      fun _ ↦ BoxIntegral.IntegrationParams.Henstock.rCond_of_bRiemann_eq_false rfl,
      fun c π hmem hπp ↦ ?_⟩
    obtain ⟨hsub, hπH⟩ := memBaseSet_henstock_iff.mp hmem
    rw [Real.dist_eq]
    have hsum :
        BoxIntegral.integralSum F BoxIntegral.BoxAdditiveMap.volume π =
          ∑ J ∈ π.boxes, F (π.tag J) * (∏ r : Fin n, (J.upper r - J.lower r)) := by
      unfold BoxIntegral.integralSum
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      rw [BoxIntegral.BoxAdditiveMap.volume_apply, smul_eq_mul, mul_comm]
    rw [hsum]
    exact (hδ π hπp hπH hsub).le

/-- Exact `ε`-`δ` characterization of `HasBoxHKIntegral B F Z` over Euclidean `δ`-fine tagged
cylindrical partitions on `EuclideanSpace ℝ (Fin n)`, matching `|∑_J F(φ_J) μ(J) - Z| < ε`. -/
theorem hasBoxHKIntegral_iff_cylindrical {n : ℕ} (B : BoxIntegral.Box (Fin n))
    (F : (Fin n → ℝ) → ℝ) (Z : ℝ) :
    HasBoxHKIntegral B F Z ↔
      ∀ ε > 0, ∃ δ : Gauge (EuclideanSpace ℝ (Fin n)),
        ∀ P : TaggedCylindricalPartition (EuclideanSpace.basisFun (Fin n) ℝ) B,
          P.IsDeltaFine δ →
            |P.riemannSum (fun φ ↦ F (WithLp.ofLp φ)) - Z| < ε := by
  rw [hasBoxHKIntegral_def, BoxIntegral.hasIntegral_iff]
  constructor
  · intro h ε hε
    obtain ⟨r, _, hr⟩ := h (ε / 2) (half_pos hε)
    refine ⟨fun φ ↦ r 0 (WithLp.ofLp φ), fun P hP ↦ ?_⟩
    have hsub : P.toTaggedPrepartition.IsSubordinate (r 0) := by
      intro J hJ y hy
      have hmem : J ∈ P.prepartition := (P.mem_toTaggedPrepartition_iff J).mp hJ
      have hball := P.mem_ball_of_isDeltaFine hP hmem hy
      rw [P.toTaggedPrepartition_tag_of_mem hmem]
      have htag :
          (r 0 (cylindricalCoord (EuclideanSpace.basisFun (Fin n) ℝ) (P.tag J)) : ℝ) =
            (r 0 (WithLp.ofLp (P.tag J)) : ℝ) := by
        rw [cylindricalCoord_basisFun]
      exact Metric.ball_subset_closedBall (htag.symm ▸ hball)
    have hbase : BoxIntegral.IntegrationParams.Henstock.MemBaseSet B 0 (r 0)
        P.toTaggedPrepartition :=
      memBaseSet_henstock_iff.mpr ⟨hsub, P.toTaggedPrepartition_isHenstock⟩
    have hdist := hr 0 P.toTaggedPrepartition hbase P.toTaggedPrepartition_isPartition
    rw [Real.dist_eq] at hdist
    have hsum :
        P.riemannSum (fun φ ↦ F (WithLp.ofLp φ)) =
          BoxIntegral.integralSum F BoxIntegral.BoxAdditiveMap.volume P.toTaggedPrepartition := by
      have hfun : (fun φ : EuclideanSpace ℝ (Fin n) ↦ F (WithLp.ofLp φ)) =
          fun φ ↦ F (cylindricalCoord (EuclideanSpace.basisFun (Fin n) ℝ) φ) := by
        ext φ
        rw [cylindricalCoord_basisFun]
      rw [hfun, P.riemannSum_comp_coord]
    rw [hsum]
    exact lt_of_le_of_lt hdist (half_lt_self hε)
  · intro h ε hε
    obtain ⟨δ, hδ⟩ := h ε hε
    let r₀ : Gauge (Fin n → ℝ) := scaledCoordGauge (EuclideanSpace.basisFun (Fin n) ℝ) δ
    refine ⟨fun _ ↦ r₀,
      fun _ ↦ BoxIntegral.IntegrationParams.Henstock.rCond_of_bRiemann_eq_false rfl,
      fun c π hmem hπp ↦ ?_⟩
    obtain ⟨hsub, hπH⟩ := memBaseSet_henstock_iff.mp hmem
    let horth := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal
    let P := TaggedCylindricalPartition.ofTaggedPrepartition horth π hπp hπH
    have hfine : P.IsDeltaFine δ :=
      isDeltaFine_ofTaggedPrepartition_scaledCoordGauge horth δ hπp hπH hsub
    have hlt := hδ P hfine
    have hsum :
        P.riemannSum (fun φ ↦ F (WithLp.ofLp φ)) =
          BoxIntegral.integralSum F BoxIntegral.BoxAdditiveMap.volume π := by
      rw [TaggedCylindricalPartition.riemannSum_ofTaggedPrepartition]
      congr 1
      ext x
      rw [cylindricalLift_basisFun]
    rw [Real.dist_eq, ← hsum]
    exact hlt.le

/-- **Compatibility with Lebesgue on bounded boxes**: every Lebesgue-integrable function on `B` is
Henstock–Kurzweil integrable on `B` with the same integral value. -/
theorem hasBoxHKIntegral_of_integrableOn {n : ℕ} {B : BoxIntegral.Box (Fin n)}
    {F : (Fin n → ℝ) → ℝ} (hF : MeasureTheory.IntegrableOn F B MeasureTheory.volume) :
    HasBoxHKIntegral B F (∫ x in B, F x) := by
  rw [hasBoxHKIntegral_def]
  exact hF.hasBoxIntegral BoxIntegral.IntegrationParams.Henstock rfl

/-- **Nonnegative equivalence on bounded boxes**: for an a.e.-measurable function `F` that is
nonnegative on `Box.Icc B`, Henstock–Kurzweil integrability with value `Z` is equivalent to
Lebesgue integrability on `B` with set integral `Z`. -/
theorem hasBoxHKIntegral_iff_integrableOn_of_nonneg {n : ℕ} {B : BoxIntegral.Box (Fin n)}
    {F : (Fin n → ℝ) → ℝ}
    (hmeas : AEMeasurable F (MeasureTheory.volume.restrict B))
    (hF0 : ∀ x ∈ BoxIntegral.Box.Icc B, 0 ≤ F x) {Z : ℝ} :
    HasBoxHKIntegral B F Z ↔
      MeasureTheory.IntegrableOn F B MeasureTheory.volume ∧ (∫ x in B, F x) = Z := by
  rw [hasBoxHKIntegral_def]
  exact BoxIntegral.hasIntegral_iff_integrableOn_of_nonneg
    (l := BoxIntegral.IntegrationParams.Henstock) rfl hmeas hF0

/-! ### Improper full-space Henstock–Kurzweil integration on $\mathbb{R}^n$ -/

/-- Centered half-open cube `(-R, R]^n` in `Fin n → ℝ` for `R > 0`. -/
def cubeBox (n : ℕ) (R : ℝ) (hR : 0 < R) : BoxIntegral.Box (Fin n) where
  lower := fun _ ↦ -R
  upper := fun _ ↦ R
  lower_lt_upper := fun _ ↦ by linarith

@[simp]
theorem cubeBox_lower (n : ℕ) (R : ℝ) (hR : 0 < R) (i : Fin n) :
    (cubeBox n R hR).lower i = -R := by
  rfl

@[simp]
theorem cubeBox_upper (n : ℕ) (R : ℝ) (hR : 0 < R) (i : Fin n) :
    (cubeBox n R hR).upper i = R := by
  rfl

theorem mem_cubeBox_iff {n : ℕ} {R : ℝ} (hR : 0 < R) (x : Fin n → ℝ) :
    x ∈ (cubeBox n R hR : Set (Fin n → ℝ)) ↔ ∀ i : Fin n, -R < x i ∧ x i ≤ R := by
  rw [BoxIntegral.Box.mem_coe, BoxIntegral.Box.mem_def]
  simp [cubeBox_lower, cubeBox_upper]

theorem cubeBox_subset_cubeBox {n : ℕ} {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hle : R₁ ≤ R₂) :
    (cubeBox n R₁ hR₁ : Set (Fin n → ℝ)) ⊆ (cubeBox n R₂ hR₂ : Set (Fin n → ℝ)) := by
  intro x hx
  rw [mem_cubeBox_iff] at hx ⊢
  intro i
  obtain ⟨hl, hu⟩ := hx i
  exact ⟨by linarith, by linarith⟩

/-- Improper full-space Henstock–Kurzweil integrability on `ℝ^n`: `F : (Fin n → ℝ) → ℝ` is
Henstock–Kurzweil integrable on every cube `(-R, R]^n` (`R > 0`) and its box HK integrals tend to
`Z` as `R → ∞`. -/
def HasImproperHKIntegral {n : ℕ} (F : (Fin n → ℝ) → ℝ) (Z : ℝ) : Prop :=
  (∀ (R : ℝ) (hR : 0 < R),
    BoxIntegral.Integrable (cubeBox n R hR) BoxIntegral.IntegrationParams.Henstock F
      BoxIntegral.BoxAdditiveMap.volume) ∧
    Filter.Tendsto
      (fun R : ℝ ↦
        if hR : 0 < R then
          BoxIntegral.integral (cubeBox n R hR) BoxIntegral.IntegrationParams.Henstock F
            BoxIntegral.BoxAdditiveMap.volume
        else 0)
      Filter.atTop (nhds Z)

theorem hasImproperHKIntegral_def {n : ℕ} (F : (Fin n → ℝ) → ℝ) (Z : ℝ) :
    HasImproperHKIntegral F Z =
      ((∀ (R : ℝ) (hR : 0 < R),
        BoxIntegral.Integrable (cubeBox n R hR) BoxIntegral.IntegrationParams.Henstock F
          BoxIntegral.BoxAdditiveMap.volume) ∧
        Filter.Tendsto
          (fun R : ℝ ↦
            if hR : 0 < R then
              BoxIntegral.integral (cubeBox n R hR) BoxIntegral.IntegrationParams.Henstock F
                BoxIntegral.BoxAdditiveMap.volume
            else 0)
          Filter.atTop (nhds Z)) := by
  rfl

theorem hasImproperHKIntegral_iff {n : ℕ} {F : (Fin n → ℝ) → ℝ} {Z : ℝ} :
    HasImproperHKIntegral F Z ↔
      (∀ (R : ℝ) (hR : 0 < R),
        BoxIntegral.Integrable (cubeBox n R hR) BoxIntegral.IntegrationParams.Henstock F
          BoxIntegral.BoxAdditiveMap.volume) ∧
        Filter.Tendsto
          (fun R : ℝ ↦
            if hR : 0 < R then
              BoxIntegral.integral (cubeBox n R hR) BoxIntegral.IntegrationParams.Henstock F
                BoxIntegral.BoxAdditiveMap.volume
            else 0)
          Filter.atTop (nhds Z) := by
  rfl

/-- Uniqueness of the improper full-space Henstock–Kurzweil integral. -/
theorem HasImproperHKIntegral.unique {n : ℕ} {F : (Fin n → ℝ) → ℝ} {Z₁ Z₂ : ℝ}
    (h₁ : HasImproperHKIntegral F Z₁) (h₂ : HasImproperHKIntegral F Z₂) :
    Z₁ = Z₂ := by
  rw [hasImproperHKIntegral_iff] at h₁ h₂
  exact tendsto_nhds_unique h₁.2 h₂.2

/-- Additivity of the improper full-space Henstock–Kurzweil integral. -/
theorem HasImproperHKIntegral.add {n : ℕ} {F₁ F₂ : (Fin n → ℝ) → ℝ} {Z₁ Z₂ : ℝ}
    (h₁ : HasImproperHKIntegral F₁ Z₁) (h₂ : HasImproperHKIntegral F₂ Z₂) :
    HasImproperHKIntegral (fun x ↦ F₁ x + F₂ x) (Z₁ + Z₂) := by
  rw [hasImproperHKIntegral_iff] at h₁ h₂ ⊢
  refine ⟨fun R hR ↦ ((h₁.1 R hR).hasIntegral.add (h₂.1 R hR).hasIntegral).integrable, ?_⟩
  refine (h₁.2.add h₂.2).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
  split_ifs with h
  · exact (((h₁.1 R h).hasIntegral.add (h₂.1 R h).hasIntegral).integral_eq).symm
  · exact absurd hR h

/-- Scalar homogeneity of the improper full-space Henstock–Kurzweil integral. -/
theorem HasImproperHKIntegral.const_mul {n : ℕ} {F : (Fin n → ℝ) → ℝ} {Z : ℝ} (c : ℝ)
    (h : HasImproperHKIntegral F Z) :
    HasImproperHKIntegral (fun x ↦ c * F x) (c * Z) := by
  rw [hasImproperHKIntegral_iff] at h ⊢
  have hsmul : ∀ (R : ℝ) (hR : 0 < R),
      BoxIntegral.HasIntegral (cubeBox n R hR) BoxIntegral.IntegrationParams.Henstock
        (fun x ↦ c * F x) BoxIntegral.BoxAdditiveMap.volume
        (c * BoxIntegral.integral (cubeBox n R hR) BoxIntegral.IntegrationParams.Henstock F
          BoxIntegral.BoxAdditiveMap.volume) := by
    intro R hR
    simpa only [Pi.smul_def, smul_eq_mul] using (h.1 R hR).hasIntegral.smul c
  refine ⟨fun R hR ↦ (hsmul R hR).integrable, ?_⟩
  refine (h.2.const_mul c).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
  split_ifs with hpos
  · exact (hsmul R hpos).integral_eq.symm
  · exact absurd hR hpos

/-- **Compatibility with Lebesgue on all of `ℝ^n`**: every Lebesgue-integrable functional
`F : (Fin n → ℝ) → ℝ` has improper Henstock–Kurzweil integral equal to its Bochner integral
`∫ x, F x`. -/
theorem hasImproperHKIntegral_of_integrable {n : ℕ} {F : (Fin n → ℝ) → ℝ}
    (hF : MeasureTheory.Integrable F MeasureTheory.volume) :
    HasImproperHKIntegral F (∫ x, F x) := by
  rw [hasImproperHKIntegral_iff]
  have hbox : ∀ (R : ℝ) (hR : 0 < R),
      BoxIntegral.HasIntegral (cubeBox n R hR) BoxIntegral.IntegrationParams.Henstock F
        BoxIntegral.BoxAdditiveMap.volume (∫ x in cubeBox n R hR, F x) :=
    fun R hR ↦ hF.integrableOn.hasBoxIntegral BoxIntegral.IntegrationParams.Henstock rfl
  refine ⟨fun R hR ↦ (hbox R hR).integrable, ?_⟩
  let S : ℝ → Set (Fin n → ℝ) :=
    fun R ↦ if hR : 0 < R then (cubeBox n R hR : Set (Fin n → ℝ)) else ∅
  have hS_meas : ∀ R : ℝ, MeasurableSet (S R) := by
    intro R
    dsimp only [S]
    split_ifs with hR
    · exact (cubeBox n R hR).measurableSet_coe
    · exact MeasurableSet.empty
  have hS_mono : Monotone S := by
    intro R₁ R₂ hle
    dsimp only [S]
    split_ifs with h₁ h₂
    · exact cubeBox_subset_cubeBox h₁ h₂ hle
    · exfalso
      linarith
    · exact Set.empty_subset _
    · exact Set.Subset.rfl
  have hS_iUnion : (⋃ R : ℝ, S R) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    refine ⟨‖x‖ + 1, ?_⟩
    have hpos : 0 < ‖x‖ + 1 := by positivity
    dsimp only [S]
    rw [dite_eq_left_of_eq_true (eq_true hpos), mem_cubeBox_iff]
    intro i
    have hxi : |x i| ≤ ‖x‖ := Real.norm_eq_abs (x i) ▸ norm_le_pi_norm x i
    rw [abs_le] at hxi
    exact ⟨by linarith, by linarith⟩
  have htend := MeasureTheory.tendsto_setIntegral_of_monotone hS_meas hS_mono hF.integrableOn
  rw [hS_iUnion, Measure.restrict_univ] at htend
  refine htend.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
  dsimp only [S]
  split_ifs with hpos
  · exact (hbox R hpos).integral_eq.symm
  · exact absurd hR hpos

/-! ### The fundamental Gaussian equality and free-field two-point function -/

/-- The free-field Euclidean quadratic action `S_0(φ) = (1 / 2) φ^T A φ` on `ℝ^n`. -/
def gaussianQuadraticAction {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (φ : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct φ (A.mulVec φ)

theorem gaussianQuadraticAction_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    gaussianQuadraticAction A = fun φ ↦ (1 / 2 : ℝ) * dotProduct φ (A.mulVec φ) := by
  rfl

@[simp]
theorem gaussianQuadraticAction_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (φ : Fin n → ℝ) :
    gaussianQuadraticAction A φ = (1 / 2 : ℝ) * dotProduct φ (A.mulVec φ) := by
  rfl

/-- The Gaussian partition value `(2π)^{n/2} (det A)^{-1/2}` of an `n × n` matrix `A`. -/
def gaussianPartitionValue {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (2 * Real.pi) ^ ((n : ℝ) / 2) * (Matrix.det A) ^ (-(1 / 2 : ℝ))

theorem gaussianPartitionValue_def {n : ℕ} :
    @gaussianPartitionValue n =
      fun A ↦ (2 * Real.pi) ^ ((n : ℝ) / 2) * (Matrix.det A) ^ (-(1 / 2 : ℝ)) := by
  rfl

@[simp]
theorem gaussianPartitionValue_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    gaussianPartitionValue A =
      (2 * Real.pi) ^ ((n : ℝ) / 2) * (Matrix.det A) ^ (-(1 / 2 : ℝ)) := by
  rfl

/-- Algebraic equivalence `(2π)^{n/2} (det A)^{-1/2} = (√(2π))^n / √(det A)` for `det A > 0`. -/
theorem gaussianPartitionValue_eq_sqrt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hdet : 0 < A.det) :
    gaussianPartitionValue A = Real.sqrt (2 * Real.pi) ^ n / Real.sqrt A.det := by
  rw [gaussianPartitionValue_apply]
  have hpi : (2 * Real.pi) ^ ((n : ℝ) / 2) = Real.sqrt (2 * Real.pi) ^ n := by
    rw [show ((n : ℝ) / 2) = (1 / 2 : ℝ) * (n : ℝ) by ring,
      Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi), Real.rpow_natCast,
      Real.sqrt_eq_rpow]
  have hdet' : A.det ^ (-(1 / 2 : ℝ)) = (Real.sqrt A.det)⁻¹ := by
    rw [Real.rpow_neg hdet.le, Real.sqrt_eq_rpow]
  rw [hpi, hdet', div_eq_mul_inv]

private theorem posDef_det_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    0 < A.det := by
  rw [hA.isHermitian.det_eq_prod_eigenvalues]
  exact Finset.prod_pos fun i _ ↦ hA.eigenvalues_pos i

/-- Strict positivity of `gaussianPartitionValue A` for positive definite `A`. -/
theorem gaussianPartitionValue_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    0 < gaussianPartitionValue A := by
  have hdet : 0 < A.det := posDef_det_pos hA
  rw [gaussianPartitionValue_eq_sqrt A hdet]
  exact div_pos (pow_pos (Real.sqrt_pos.mpr (by positivity)) n) (Real.sqrt_pos.mpr hdet)

/-- Spectral product identity `(2π)^{n/2} (det A)^{-1/2} = ∏_i √(2π / ω_i)` in terms of the
eigenvalues `ω_i` of a symmetric positive definite matrix `A`. -/
theorem gaussianPartitionValue_eq_prod_eigenvalues {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.PosDef) :
    gaussianPartitionValue A =
      ∏ i : Fin n, Real.sqrt (2 * Real.pi / hA.isHermitian.eigenvalues i) := by
  have hdet_eq : A.det = ∏ i : Fin n, hA.isHermitian.eigenvalues i :=
    hA.isHermitian.det_eq_prod_eigenvalues
  rw [gaussianPartitionValue_eq_sqrt A (posDef_det_pos hA), hdet_eq]
  have hprod_pos : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ hA.isHermitian.eigenvalues i :=
    fun i _ ↦ (hA.eigenvalues_pos i).le
  have hsqrt_prod :
      Real.sqrt (∏ i : Fin n, hA.isHermitian.eigenvalues i) =
        ∏ i : Fin n, Real.sqrt (hA.isHermitian.eigenvalues i) := by
    simp_rw [Real.sqrt_eq_rpow]
    exact (Real.finsetProd_rpow Finset.univ _ hprod_pos (1 / 2 : ℝ)).symm
  have hnum :
      Real.sqrt (2 * Real.pi) ^ n = ∏ _i : Fin n, Real.sqrt (2 * Real.pi) := by
    rw [Finset.prod_const, Finset.card_fin]
  rw [hsqrt_prod, hnum, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Real.sqrt_div (by positivity)]

private theorem eigenvectorUnitary_orthogonal {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) :
    let U : Matrix (Fin n) (Fin n) ℝ := hA.eigenvectorUnitary
    U * U.transpose = 1 ∧ U.transpose * U = 1 ∧
      A = U * Matrix.diagonal hA.eigenvalues * U.transpose := by
  intro U
  have hmul : U * U.transpose = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have htmul : U.transpose * U = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * U.transpose := by
    have h := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    simpa only [U, RCLike.ofReal_real_eq_id, Function.id_comp, Unitary.coe_star,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  exact ⟨hmul, htmul, hspec⟩

/-- Orthogonal linear map `y ↦ U y` defined by the eigenvector matrix `U` of `hA.isHermitian`
is measure-preserving and a measurable embedding on `Fin n → ℝ`. -/
private theorem measurePreserving_eigenvectorUnitary {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.PosDef) :
    MeasureTheory.MeasurePreserving
        (fun y : Fin n → ℝ ↦
          (hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ).mulVec y)
        MeasureTheory.volume MeasureTheory.volume ∧
      MeasurableEmbedding
        (fun y : Fin n → ℝ ↦
          (hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ).mulVec y) := by
  let U : Matrix (Fin n) (Fin n) ℝ := hA.isHermitian.eigenvectorUnitary
  obtain ⟨hU_mul, hU_tmul, _⟩ := eigenvectorUnitary_orthogonal hA.isHermitian
  have hdet_sq : U.det * U.det = 1 := by
    have h1 := congr_arg Matrix.det hU_mul
    simpa [Matrix.det_mul, Matrix.det_transpose] using h1
  have hdet_abs : |U.det| = 1 := by
    rcases mul_self_eq_one_iff.mp hdet_sq with h | h <;> simp [h]
  have hdet_ne : LinearMap.det (Matrix.toLin' U) ≠ 0 := by
    rw [LinearMap.det_toLin']
    intro h0
    rw [h0, abs_zero] at hdet_abs
    exact zero_ne_one hdet_abs
  have hcont : Continuous (fun y : Fin n → ℝ ↦ U.mulVec y) :=
    continuous_const.matrix_mulVec continuous_id'
  have hinj : Function.Injective (fun y : Fin n → ℝ ↦ U.mulVec y) := by
    intro x y hxy
    have hxy' := congr_arg (fun z ↦ U.transpose.mulVec z) hxy
    dsimp only at hxy'
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hU_tmul,
      Matrix.one_mulVec, Matrix.one_mulVec] at hxy'
    exact hxy'
  have hemb : MeasurableEmbedding (fun y : Fin n → ℝ ↦ U.mulVec y) :=
    hcont.measurableEmbedding hinj
  refine ⟨⟨hcont.measurable, ?_⟩, hemb⟩
  ext s hs
  rw [Measure.map_apply hcont.measurable hs]
  have hfun : (fun y : Fin n → ℝ ↦ U.mulVec y) = ⇑(Matrix.toLin' U) := by
    ext y i
    simp [Matrix.toLin'_apply]
  have hhaar := MeasureTheory.Measure.addHaar_preimage_linearMap
    (μ := (MeasureTheory.volume : Measure (Fin n → ℝ))) hdet_ne s
  rw [hfun, hhaar]
  simp [LinearMap.det_toLin', hdet_abs]

/-- Diagonalization of the quadratic form `φ^T A φ` in the orthonormal eigenbasis of `A`. -/
private theorem eigen_quadratic_form {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef)
    (y : Fin n → ℝ) :
    let U : Matrix (Fin n) (Fin n) ℝ := hA.isHermitian.eigenvectorUnitary
    dotProduct (U.mulVec y) (A.mulVec (U.mulVec y)) =
      ∑ i : Fin n, hA.isHermitian.eigenvalues i * (y i) ^ 2 := by
  intro U
  let lam : Fin n → ℝ := hA.isHermitian.eigenvalues
  obtain ⟨_, hU_tmul, hspec⟩ := eigenvectorUnitary_orthogonal hA.isHermitian
  have hdiag : U.transpose * A * U = Matrix.diagonal lam := by
    calc
      U.transpose * A * U
        = U.transpose * (U * Matrix.diagonal lam * U.transpose) * U :=
          congr_arg (fun M ↦ U.transpose * M * U) hspec
      _ = (U.transpose * U) * Matrix.diagonal lam * (U.transpose * U) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal lam := by
          rw [hU_tmul, Matrix.one_mul, Matrix.mul_one]
  calc
    dotProduct (U.mulVec y) (A.mulVec (U.mulVec y))
      = dotProduct y ((U.transpose * A * U).mulVec y) := by
        simp [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, Matrix.mul_assoc]
    _ = dotProduct y ((Matrix.diagonal lam).mulVec y) := by
        rw [hdiag]
    _ = ∑ i : Fin n, lam i * (y i) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec_diagonal]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring

/-- Lebesgue integrability of `φ ↦ exp(-S_0(φ))` on `ℝ^n` for symmetric positive definite `A`. -/
theorem integrable_exp_neg_gaussianQuadraticAction {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.PosDef) :
    MeasureTheory.Integrable (fun φ : Fin n → ℝ ↦ Real.exp (-gaussianQuadraticAction A φ)) := by
  obtain ⟨hmp, hemb⟩ := measurePreserving_eigenvectorUnitary A hA
  rw [← hmp.integrable_comp_emb hemb]
  have hdiag_int :
      MeasureTheory.Integrable
        (fun y : Fin n → ℝ ↦
          ∏ i : Fin n, Real.exp (-(hA.isHermitian.eigenvalues i / 2) * (y i) ^ 2)) := by
    refine MeasureTheory.Integrable.fintype_prod
      (f := fun i t ↦ Real.exp (-(hA.isHermitian.eigenvalues i / 2) * t ^ 2))
      (μ := fun _ ↦ MeasureTheory.volume) fun i ↦ ?_
    exact integrable_exp_neg_mul_sq (half_pos (hA.eigenvalues_pos i))
  refine hdiag_int.congr (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only [Function.comp_def]
  rw [gaussianQuadraticAction_apply, eigen_quadratic_form A hA y, ← Real.exp_sum]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **Fundamental Gaussian equality (Bochner form)**: for any symmetric positive definite `n × n`
matrix `A`, `∫ φ, exp(-(1/2) φ^T A φ) = (2π)^{n/2} (det A)^{-1/2}`. -/
theorem integral_exp_neg_gaussianQuadraticAction {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.PosDef) :
    (∫ φ : Fin n → ℝ, Real.exp (-gaussianQuadraticAction A φ)) = gaussianPartitionValue A := by
  obtain ⟨hmp, hemb⟩ := measurePreserving_eigenvectorUnitary A hA
  rw [← hmp.integral_comp hemb]
  have hcongr :
      (fun y : Fin n → ℝ ↦
        Real.exp (-gaussianQuadraticAction A
          ((hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ).mulVec y))) =
        fun y : Fin n → ℝ ↦
          ∏ i : Fin n, Real.exp (-(hA.isHermitian.eigenvalues i / 2) * (y i) ^ 2) := by
    ext y
    rw [gaussianQuadraticAction_apply, eigen_quadratic_form A hA y, ← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hcongr,
    MeasureTheory.integral_fin_nat_prod_volume_eq_prod
      (fun i (t : ℝ) ↦ Real.exp (-(hA.isHermitian.eigenvalues i / 2) * t ^ 2)),
    gaussianPartitionValue_eq_prod_eigenvalues A hA]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [integral_gaussian (hA.isHermitian.eigenvalues i / 2)]
  congr 1
  have hpos : hA.isHermitian.eigenvalues i ≠ 0 := (hA.eigenvalues_pos i).ne'
  field_simp [hpos]

/-- **Fundamental Gaussian equality (Henstock–Kurzweil gauge form)**: for any symmetric positive
definite `n × n` matrix `A`, `φ ↦ exp(-(1/2) φ^T A φ)` has improper full-space Henstock–Kurzweil
integral `(2π)^{n/2} (det A)^{-1/2}`. -/
theorem hasImproperHKIntegral_gaussianQuadraticAction {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.PosDef) :
    HasImproperHKIntegral
      (fun φ : Fin n → ℝ ↦ Real.exp (-gaussianQuadraticAction A φ))
      (gaussianPartitionValue A) := by
  rw [← integral_exp_neg_gaussianQuadraticAction A hA]
  exact hasImproperHKIntegral_of_integrable (integrable_exp_neg_gaussianQuadraticAction A hA)

/-! ### Free-field two-point correlation function -/

/-- One-dimensional Gaussian second moment `∫ t, t^2 exp(-b t^2) = √(π / b) / (2 b)` for `b > 0`. -/
private theorem integral_sq_mul_gaussian {b : ℝ} (hb : 0 < b) :
    (∫ t : ℝ, t ^ 2 * Real.exp (-b * t ^ 2)) = Real.sqrt (Real.pi / b) / (2 * b) := by
  have hpos : (∫ t in Set.Ioi (0 : ℝ), t ^ 2 * Real.exp (-b * t ^ 2)) =
      Real.sqrt (Real.pi / b) / (4 * b) := by
    have hgamma := integral_rpow_mul_exp_neg_mul_rpow (p := (2 : ℝ)) (q := (2 : ℝ)) (b := b)
      (by norm_num) (by norm_num) hb
    have hcongr :
        ∫ t in Set.Ioi (0 : ℝ), t ^ 2 * Real.exp (-b * t ^ 2) =
          ∫ t in Set.Ioi (0 : ℝ), t ^ (2 : ℝ) * Real.exp (-b * t ^ (2 : ℝ)) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [Real.rpow_two]
    rw [hcongr, hgamma]
    have h32 : (2 + 1 : ℝ) / 2 = 1 / 2 + 1 := by ring
    rw [h32, Real.Gamma_add_one (by positivity), Real.Gamma_one_half_eq]
    have hbpow : b ^ (-(2 + 1 : ℝ) / 2) = (b * Real.sqrt b)⁻¹ := by
      rw [show -(2 + 1 : ℝ) / 2 = -((3 / 2 : ℝ)) by ring, Real.rpow_neg hb.le]
      congr 1
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by ring, Real.rpow_add hb, Real.rpow_one,
        Real.sqrt_eq_rpow]
    rw [hbpow, Real.sqrt_div Real.pi_pos.le]
    field_simp [hb.ne', (Real.sqrt_pos.mpr hb).ne']
    ring
  have hint_all : MeasureTheory.Integrable (fun t : ℝ ↦ t ^ 2 * Real.exp (-b * t ^ 2)) := by
    have hrpow := integrable_rpow_mul_exp_neg_mul_sq hb (s := (2 : ℝ)) (by norm_num)
    exact hrpow.congr (Filter.Eventually.of_forall fun t ↦ by dsimp only; rw [Real.rpow_two])
  have hneg : (∫ t in Set.Iic (0 : ℝ), t ^ 2 * Real.exp (-b * t ^ 2)) =
      Real.sqrt (Real.pi / b) / (4 * b) := by
    rw [← hpos, ← neg_zero, ← integral_comp_neg_Iic]
    simp
  have hunion : (Set.Iic (0 : ℝ) ∪ Set.Ioi (0 : ℝ)) = Set.univ := Set.Iic_union_Ioi
  calc
    (∫ t : ℝ, t ^ 2 * Real.exp (-b * t ^ 2))
      = ∫ t in Set.Iic (0 : ℝ) ∪ Set.Ioi (0 : ℝ), t ^ 2 * Real.exp (-b * t ^ 2) := by
        rw [hunion, Measure.restrict_univ]
    _ = (∫ t in Set.Iic (0 : ℝ), t ^ 2 * Real.exp (-b * t ^ 2)) +
          (∫ t in Set.Ioi (0 : ℝ), t ^ 2 * Real.exp (-b * t ^ 2)) :=
        MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
          hint_all.integrableOn hint_all.integrableOn
    _ = Real.sqrt (Real.pi / b) / (2 * b) := by
        rw [hneg, hpos]
        ring

/-- Diagonal Gaussian moment integrability on `Fin n → ℝ`. -/
private theorem integrable_gaussian_diag_moment {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i, 0 < d i)
    (a c : Fin n) :
    MeasureTheory.Integrable
      (fun y : Fin n → ℝ ↦ y a * y c * Real.exp (-(1 / 2 : ℝ) * ∑ i, d i * (y i) ^ 2)) := by
  let factor : Fin n → ℝ → ℝ := fun i t ↦
    (if i = a then t else 1) * (if i = c then t else 1) * Real.exp (-(d i / 2) * t ^ 2)
  have hprod : MeasureTheory.Integrable (fun y : Fin n → ℝ ↦ ∏ i : Fin n, factor i (y i)) := by
    refine MeasureTheory.Integrable.fintype_prod
      (f := factor) (μ := fun _ ↦ MeasureTheory.volume) fun i ↦ ?_
    dsimp only [factor]
    by_cases hia : i = a
    · by_cases hic : i = c
      · have hf : (fun t : ℝ ↦
            (if i = a then t else 1) * (if i = c then t else 1) *
              Real.exp (-(d i / 2) * t ^ 2)) =
            fun t ↦ t ^ (2 : ℝ) * Real.exp (-(d i / 2) * t ^ 2) := by
          ext t
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hia h,
            ite_eq_left_iff.mpr fun h ↦ absurd hic h, Real.rpow_two, sq]
        rw [hf]
        exact integrable_rpow_mul_exp_neg_mul_sq (half_pos (hd i)) (by norm_num)
      · have hf : (fun t : ℝ ↦
            (if i = a then t else 1) * (if i = c then t else 1) *
              Real.exp (-(d i / 2) * t ^ 2)) =
            fun t ↦ t * Real.exp (-(d i / 2) * t ^ 2) := by
          ext t
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hia h,
            ite_eq_right_iff.mpr fun h ↦ absurd h hic, mul_one]
        rw [hf]
        exact integrable_mul_exp_neg_mul_sq (half_pos (hd i))
    · by_cases hic : i = c
      · have hf : (fun t : ℝ ↦
            (if i = a then t else 1) * (if i = c then t else 1) *
              Real.exp (-(d i / 2) * t ^ 2)) =
            fun t ↦ t * Real.exp (-(d i / 2) * t ^ 2) := by
          ext t
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hia,
            ite_eq_left_iff.mpr fun h ↦ absurd hic h, one_mul]
        rw [hf]
        exact integrable_mul_exp_neg_mul_sq (half_pos (hd i))
      · have hf : (fun t : ℝ ↦
            (if i = a then t else 1) * (if i = c then t else 1) *
              Real.exp (-(d i / 2) * t ^ 2)) =
            fun t ↦ Real.exp (-(d i / 2) * t ^ 2) := by
          ext t
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hia,
            ite_eq_right_iff.mpr fun h ↦ absurd h hic, mul_one, one_mul]
        rw [hf]
        exact integrable_exp_neg_mul_sq (half_pos (hd i))
  refine hprod.congr (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only [factor]
  simp only [Finset.prod_mul_distrib, ← Real.exp_sum]
  have ha : (∏ i : Fin n, if i = a then y i else 1) = y a := by simp
  have hc : (∏ i : Fin n, if i = c then y i else 1) = y c := by simp
  rw [ha, hc]
  congr 1
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Diagonal Gaussian second moment: `∫ y_a y_c exp(-1/2 ∑ d_i y_i^2)` vanishes for `a ≠ c` and
equals `(d_a)⁻¹ ∏_i √(2π / d_i)` for `a = c`. -/
private theorem integral_gaussian_diag_moment {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i, 0 < d i)
    (a c : Fin n) :
    (∫ y : Fin n → ℝ, y a * y c * Real.exp (-(1 / 2 : ℝ) * ∑ i, d i * (y i) ^ 2)) =
      (if a = c then (d a)⁻¹ else 0) * ∏ i : Fin n, Real.sqrt (2 * Real.pi / d i) := by
  let factor : Fin n → ℝ → ℝ := fun i t ↦
    (if i = a then t else 1) * (if i = c then t else 1) * Real.exp (-(d i / 2) * t ^ 2)
  have hcongr :
      (fun y : Fin n → ℝ ↦ y a * y c * Real.exp (-(1 / 2 : ℝ) * ∑ i, d i * (y i) ^ 2)) =
        fun y : Fin n → ℝ ↦ ∏ i : Fin n, factor i (y i) := by
    ext y
    dsimp only [factor]
    simp only [Finset.prod_mul_distrib, ← Real.exp_sum]
    have ha : (∏ i : Fin n, if i = a then y i else 1) = y a := by simp
    have hc : (∏ i : Fin n, if i = c then y i else 1) = y c := by simp
    rw [ha, hc]
    congr 1
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hcongr, MeasureTheory.integral_fin_nat_prod_volume_eq_prod factor]
  by_cases hac : a = c
  · subst hac
    simp only [↓reduceIte]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
    have hdiag : (∫ t : ℝ, factor a t) = (d a)⁻¹ * Real.sqrt (2 * Real.pi / d a) := by
      have hf : (fun t : ℝ ↦ factor a t) =
          fun t ↦ t ^ 2 * Real.exp (-(d a / 2) * t ^ 2) := by
        ext t
        simp [factor, sq]
      rw [hf, integral_sq_mul_gaussian (half_pos (hd a))]
      have hda : d a ≠ 0 := (hd a).ne'
      have h1 : Real.pi / (d a / 2) = 2 * Real.pi / d a := by field_simp [hda]
      have h2 : 2 * (d a / 2) = d a := by ring
      rw [h1, h2, div_eq_inv_mul]
    have hoff : ∀ i ∈ Finset.univ.erase a,
        (∫ t : ℝ, factor i t) = Real.sqrt (2 * Real.pi / d i) := by
      intro i hi
      have hia : i ≠ a := Finset.ne_of_mem_erase hi
      have hf : (fun t : ℝ ↦ factor i t) = fun t ↦ Real.exp (-(d i / 2) * t ^ 2) := by
        ext t
        simp [factor, hia]
      rw [hf, integral_gaussian (d i / 2)]
      congr 1
      have hdi : d i ≠ 0 := (hd i).ne'
      field_simp [hdi]
    rw [hdiag, Finset.prod_congr rfl hoff, mul_assoc]
    congr 1
    exact Finset.mul_prod_erase Finset.univ (fun i ↦ Real.sqrt (2 * Real.pi / d i))
      (Finset.mem_univ a)
  · simp only [hac, ↓reduceIte, zero_mul]
    refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
    have hf : (fun t : ℝ ↦ factor a t) = fun t ↦ t * Real.exp (-(d a / 2) * t ^ 2) := by
      ext t
      simp [factor, hac]
    rw [hf]
    have hodd : (∫ t : ℝ, t * Real.exp (-(d a / 2) * t ^ 2)) =
        -(∫ t : ℝ, t * Real.exp (-(d a / 2) * t ^ 2)) := by
      calc
        (∫ t : ℝ, t * Real.exp (-(d a / 2) * t ^ 2))
          = ∫ t : ℝ, (-t) * Real.exp (-(d a / 2) * (-t) ^ 2) :=
            (MeasureTheory.integral_neg_eq_self _ volume).symm
        _ = ∫ t : ℝ, -(t * Real.exp (-(d a / 2) * t ^ 2)) := by simp [neg_mul]
        _ = -(∫ t : ℝ, t * Real.exp (-(d a / 2) * t ^ 2)) := MeasureTheory.integral_neg _
    linarith

/-- Spectral representation `(A⁻¹)_{kl} = ∑_a U_{ka} U_{la} / ω_a` for symmetric positive definite
`A`. -/
private theorem eigen_inv_entry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef)
    (k l : Fin n) :
    (∑ a : Fin n,
      (hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) k a *
        (hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) l a *
        (hA.isHermitian.eigenvalues a)⁻¹) = A⁻¹ k l := by
  let U : Matrix (Fin n) (Fin n) ℝ := hA.isHermitian.eigenvectorUnitary
  let lam : Fin n → ℝ := hA.isHermitian.eigenvalues
  obtain ⟨hU_mul, hU_tmul, hspec⟩ := eigenvectorUnitary_orthogonal hA.isHermitian
  have hinv : A⁻¹ = U * Matrix.diagonal (fun a ↦ (lam a)⁻¹) * U.transpose := by
    refine Matrix.inv_eq_right_inv ?_
    calc
      A * (U * Matrix.diagonal (fun a ↦ (lam a)⁻¹) * U.transpose)
        = (U * Matrix.diagonal lam * U.transpose) *
            (U * Matrix.diagonal (fun a ↦ (lam a)⁻¹) * U.transpose) :=
          congr_arg (fun M ↦ M * (U * Matrix.diagonal (fun a ↦ (lam a)⁻¹) * U.transpose)) hspec
      _ = U * Matrix.diagonal lam * (U.transpose * U) *
            Matrix.diagonal (fun a ↦ (lam a)⁻¹) * U.transpose := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal lam * Matrix.diagonal (fun a ↦ (lam a)⁻¹)) * U.transpose := by
          rw [hU_tmul, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = U * 1 * U.transpose := by
          rw [Matrix.diagonal_mul_diagonal]
          have h1 : Matrix.diagonal (fun a ↦ lam a * (lam a)⁻¹) = 1 := by
            rw [← Matrix.diagonal_one]
            congr 1
            ext a
            exact mul_inv_cancel₀ (hA.eigenvalues_pos a).ne'
          rw [h1]
      _ = 1 := by rw [Matrix.mul_one, hU_mul]
  rw [hinv]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single a]
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    ring
  · intro b _ hba
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hba, mul_zero]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

private theorem two_point_eigen_expansion {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.PosDef) (k l : Fin n) (y : Fin n → ℝ) :
    let U : Matrix (Fin n) (Fin n) ℝ := hA.isHermitian.eigenvectorUnitary
    let lam : Fin n → ℝ := hA.isHermitian.eigenvalues
    (U.mulVec y) k * (U.mulVec y) l * Real.exp (-gaussianQuadraticAction A (U.mulVec y)) =
      ∑ a : Fin n, ∑ b : Fin n,
        (U k a * U l b) *
          (y a * y b * Real.exp (-(1 / 2 : ℝ) * ∑ i, lam i * (y i) ^ 2)) := by
  intro U lam
  have hexp :
      Real.exp (-gaussianQuadraticAction A (U.mulVec y)) =
        Real.exp (-(1 / 2 : ℝ) * ∑ i, lam i * (y i) ^ 2) := by
    rw [gaussianQuadraticAction_apply, eigen_quadratic_form A hA y, neg_mul]
  rw [hexp]
  set E := Real.exp (-(1 / 2 : ℝ) * ∑ i, lam i * (y i) ^ 2)
  have hk : (U.mulVec y) k = ∑ a : Fin n, U k a * y a := by
    rw [Matrix.mulVec, dotProduct]
  have hl : (U.mulVec y) l = ∑ b : Fin n, U l b * y b := by
    rw [Matrix.mulVec, dotProduct]
  rw [hk, hl, Finset.sum_mul Finset.univ, Finset.sum_mul Finset.univ]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum Finset.univ, Finset.sum_mul Finset.univ]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- Lebesgue integrability of the two-point integrand `φ ↦ φ_k φ_l exp(-S_0(φ))` for symmetric
positive definite `A`. -/
theorem integrable_mul_exp_neg_gaussianQuadraticAction {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.PosDef) (k l : Fin n) :
    MeasureTheory.Integrable
      (fun φ : Fin n → ℝ ↦ φ k * φ l * Real.exp (-gaussianQuadraticAction A φ)) := by
  obtain ⟨hmp, hemb⟩ := measurePreserving_eigenvectorUnitary A hA
  rw [← hmp.integrable_comp_emb hemb]
  let U : Matrix (Fin n) (Fin n) ℝ := hA.isHermitian.eigenvectorUnitary
  let lam : Fin n → ℝ := hA.isHermitian.eigenvalues
  have hsum_int :
      MeasureTheory.Integrable
        (fun y : Fin n → ℝ ↦
          ∑ a : Fin n, ∑ b : Fin n,
            (U k a * U l b) *
              (y a * y b * Real.exp (-(1 / 2 : ℝ) * ∑ i, lam i * (y i) ^ 2))) := by
    refine MeasureTheory.integrable_finsetSum Finset.univ fun a _ ↦ ?_
    refine MeasureTheory.integrable_finsetSum Finset.univ fun b _ ↦ ?_
    exact (integrable_gaussian_diag_moment lam hA.eigenvalues_pos a b).const_mul (U k a * U l b)
  refine hsum_int.congr (Filter.Eventually.of_forall fun y ↦ ?_)
  exact (two_point_eigen_expansion A hA k l y).symm

/-- **Free-field two-point function (Bochner form)**: for any symmetric positive definite `n × n`
matrix `A`, `∫ φ, φ_k φ_l exp(-(1/2) φ^T A φ) = Z_0 (A⁻¹)_{kl}`. -/
theorem integral_mul_exp_neg_gaussianQuadraticAction {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.PosDef) (k l : Fin n) :
    (∫ φ : Fin n → ℝ, φ k * φ l * Real.exp (-gaussianQuadraticAction A φ)) =
      gaussianPartitionValue A * A⁻¹ k l := by
  obtain ⟨hmp, hemb⟩ := measurePreserving_eigenvectorUnitary A hA
  rw [← hmp.integral_comp hemb]
  let U : Matrix (Fin n) (Fin n) ℝ := hA.isHermitian.eigenvectorUnitary
  let lam : Fin n → ℝ := hA.isHermitian.eigenvalues
  have hcongr :
      (fun y : Fin n → ℝ ↦
        (U.mulVec y) k * (U.mulVec y) l * Real.exp (-gaussianQuadraticAction A (U.mulVec y))) =
        fun y : Fin n → ℝ ↦
          ∑ a : Fin n, ∑ b : Fin n,
            (U k a * U l b) *
              (y a * y b * Real.exp (-(1 / 2 : ℝ) * ∑ i, lam i * (y i) ^ 2)) := by
    ext y
    exact two_point_eigen_expansion A hA k l y
  change (∫ y : Fin n → ℝ,
      (U.mulVec y) k * (U.mulVec y) l * Real.exp (-gaussianQuadraticAction A (U.mulVec y))) =
    gaussianPartitionValue A * A⁻¹ k l
  rw [hcongr, MeasureTheory.integral_finsetSum Finset.univ]
  · have hinner : ∀ a : Fin n,
        (∫ y : Fin n → ℝ,
          ∑ b : Fin n,
            (U k a * U l b) *
              (y a * y b * Real.exp (-(1 / 2 : ℝ) * ∑ i, lam i * (y i) ^ 2))) =
          (U k a * U l a * (lam a)⁻¹) *
            ∏ i : Fin n, Real.sqrt (2 * Real.pi / lam i) := by
      intro a
      rw [MeasureTheory.integral_finsetSum Finset.univ]
      · rw [Finset.sum_eq_single a]
        · rw [MeasureTheory.integral_const_mul,
            integral_gaussian_diag_moment lam hA.eigenvalues_pos a a,
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          ring
        · intro b _ hba
          rw [MeasureTheory.integral_const_mul,
            integral_gaussian_diag_moment lam hA.eigenvalues_pos a b,
            ite_eq_right_iff.mpr fun hab ↦ absurd hab.symm hba, zero_mul, mul_zero]
        · intro ha
          exact absurd (Finset.mem_univ a) ha
      · intro b _
        exact (integrable_gaussian_diag_moment lam hA.eigenvalues_pos a b).const_mul _
    have hsum_eq :
        (∑ a : Fin n,
          ∫ y : Fin n → ℝ,
            ∑ b : Fin n,
              (U k a * U l b) *
                (y a * y b * Real.exp (-(1 / 2 : ℝ) * ∑ i, lam i * (y i) ^ 2))) =
          (∑ a : Fin n, U k a * U l a * (lam a)⁻¹) *
            ∏ i : Fin n, Real.sqrt (2 * Real.pi / lam i) := by
      rw [Finset.sum_mul Finset.univ]
      exact Finset.sum_congr rfl fun a _ ↦ hinner a
    rw [hsum_eq, eigen_inv_entry A hA k l,
      ← gaussianPartitionValue_eq_prod_eigenvalues A hA, mul_comm]
  · intro a _
    refine MeasureTheory.integrable_finsetSum Finset.univ fun b _ ↦ ?_
    exact (integrable_gaussian_diag_moment lam hA.eigenvalues_pos a b).const_mul _

/-- **Free-field two-point function (Henstock–Kurzweil gauge form)**: for any symmetric positive
definite `n × n` matrix `A`, `φ ↦ φ_k φ_l exp(-(1/2) φ^T A φ)` has improper full-space
Henstock–Kurzweil integral `Z_0 (A⁻¹)_{kl}`. -/
theorem hasImproperHKIntegral_mul_gaussianQuadraticAction {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) (k l : Fin n) :
    HasImproperHKIntegral
      (fun φ : Fin n → ℝ ↦ φ k * φ l * Real.exp (-gaussianQuadraticAction A φ))
      (gaussianPartitionValue A * A⁻¹ k l) := by
  rw [← integral_mul_exp_neg_gaussianQuadraticAction A hA k l]
  exact hasImproperHKIntegral_of_integrable
    (integrable_mul_exp_neg_gaussianQuadraticAction A hA k l)

/-- Concrete non-degenerate intended-domain witness for cylindrical gauge integration and Gaussian
functional integrals:
1. On `EuclideanSpace ℝ (Fin 2)`, a rank-1 cylindrical interval `I` (rank `1 < 2`,
   `0 < I.baseVolume`) and a non-constant gauge `δ` admit a `δ`-fine Henstock tagged cylindrical
   partition `P`.
2. For the non-diagonal symmetric positive-definite `2 × 2` matrix `A = !![2, 1; 1, 2]`
   (`A 0 1 ≠ 0`), `A.PosDef` holds, `0 < gaussianPartitionValue A`, and both the Gaussian partition
   function and the off-diagonal two-point correlation function (`k = 0, l = 1`) admit improper
   full-space Henstock–Kurzweil gauge integrals matching `(2π)^{2/2} (det A)^{-1/2}` and
   `Z_0 (A⁻¹)_{01}`. -/
theorem exists_nondegenerate_cylindricalGauge_witness :
    (∃ (I : CylindricalInterval (EuclideanSpace ℝ (Fin 2)))
        (δ : Gauge (EuclideanSpace ℝ (Fin 2)))
        (P : TaggedCylindricalPartition I.e I.base),
      I.rank = 1 ∧ 0 < I.baseVolume ∧ P.IsDeltaFine δ) ∧
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.PosDef ∧
      A 0 1 ≠ 0 ∧
      0 < gaussianPartitionValue A ∧
      HasImproperHKIntegral
        (fun φ : Fin 2 → ℝ ↦ Real.exp (-gaussianQuadraticAction A φ))
        (gaussianPartitionValue A) ∧
      HasImproperHKIntegral
        (fun φ : Fin 2 → ℝ ↦ φ 0 * φ 1 * Real.exp (-gaussianQuadraticAction A φ))
        (gaussianPartitionValue A * A⁻¹ 0 1)) := by
  let e : Fin 1 → EuclideanSpace ℝ (Fin 2) :=
    fun _ ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have he : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i
    fin_cases j
    simp [e]
  let B : BoxIntegral.Box (Fin 1) :=
    { lower := fun _ ↦ -1
      upper := fun _ ↦ 2
      lower_lt_upper := fun _ ↦ by norm_num }
  let I : CylindricalInterval (EuclideanSpace ℝ (Fin 2)) := ⟨1, e, he, B⟩
  let δ : Gauge (EuclideanSpace ℝ (Fin 2)) :=
    fun φ ↦ ⟨(1 : ℝ) / (1 + ‖φ‖ ^ 2), (by positivity : (0 : ℝ) < 1 / (1 + ‖φ‖ ^ 2))⟩
  obtain ⟨P, hP⟩ := exists_isDeltaFine_taggedCylindricalPartition he B δ
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![(2 : ℝ), 1; 1, 2]
  have hHerm : A.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hPos : ∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < star x ⬝ᵥ A.mulVec x := by
    intro x hx
    have hquad : star x ⬝ᵥ A.mulVec x = (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
      simp [A, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hquad]
    by_contra hle
    push Not at hle
    have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
    have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
    exact hx (funext fun i ↦ by fin_cases i <;> assumption)
  have hA : A.PosDef := Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hHerm, hPos⟩
  refine ⟨⟨I, δ, P, rfl, I.baseVolume_pos, hP⟩, ⟨A, hA, ?_, gaussianPartitionValue_pos hA,
    hasImproperHKIntegral_gaussianQuadraticAction A hA,
    hasImproperHKIntegral_mul_gaussianQuadraticAction A hA 0 1⟩⟩
  norm_num [A]

end Papers.arxiv_2609_10793
