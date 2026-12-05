module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael C. H. Choi, Youjia Wang, "Spectral
   partitioning for $k$-block averaging kernels of finite Markov chains", arXiv:2608.21466 (v1),
   https://arxiv.org/abs/2608.21466. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.GibbsAveraging
public import PaperLib.Probability.MarkovChain.RelaxationTime
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Preliminaries: Reversible Kernels, Gibbs Projections, and Spectral Relaxation

Foundational definitions and identities from Section 2 (`\label{sec:preliminaries}`) of
`arXiv:2608.21466v1`, built on canonical `Mathlib` and `PaperLib` carriers:

1. **Weighted $\ell^2(\pi)$ geometry and rank-one operators**: isometric embedding `sqrtMul` into
   `EuclideanSpace ℝ X`, centered subspace $\ell^2_0(\pi)$ (`centeredSubspace`), rank-one
   operator `rankOneOp` ($u \otimes_\pi v$), and orthogonal projection correspondence.
2. **Partition Gibbs kernels and centered projections**: `gibbsKernelOfPart` ($G_{\mathcal O}$)
   and `centeredGibbs` ($Q_{\mathcal O} = G_{\mathcal O} - \Pi$) for `O : Finpartition univ`,
   including symmetry, idempotence, exact ranks, `trace_stationaryProj`, and block-constant
   subspace `centeredBlockSubspace`.
3. **Normalized cuts and weighted Frobenius objective**: `kernelFlow` ($\mathcal Q_B$),
   `ncut` ($\mathrm{Ncut}_B(\mathcal O)$), the general trace-cut identity `eq:general-trace-cut`,
   and the Frobenius objective `frobeniusObj` ($F(\mathcal O)$) with its trace (`eq:F-trace`) and
   normalized-cut (`eq:F-cut`) identities.
4. **Eigenvalues on $\ell^2_0(\pi)$ (`\label{subsec:spectralrelax}`)**: monotone nondecreasing
   eigenvalues `signedEigVal` ($\lambda_j$) of $P$ and `sqEigVal` ($\eta_j = \xi_j^2$) of
   $P^2$ on $\ell^2_0(\pi)$, `IsEigenbasisFor`, and eigenbasis inner-product expansions.

## Source correspondence (`arXiv:2608.21466v1`)

* `\label{eq:centered-subspace}`, `(u \otimes_\pi v)`: `centeredSubspace`, `rankOneOp`.
* `\label{eq:QO-VO}`: `gibbsKernelOfPart`, `centeredGibbs`, `centeredBlockSubspace`.
* `\label{eq:general-flow}`, `\label{eq:general-trace-cut}`: `kernelFlow`, `ncut`,
  `trace_centeredGibbs_mul_eq_sub_ncut`.
* `\label{eq:F-definition}`, `\label{eq:F-trace}`, `\label{eq:F-cut}`: `frobeniusObj`,
  `frobeniusObj_eq_trace`, `frobeniusObj_eq_ncut`.
-/

public section

open scoped BigOperators Matrix RealInnerProductSpace
open Finset Matrix ProbabilityTheory

namespace Papers.arxiv_2608_21466

/-! ### 1. Weighted $\ell^2(\pi)$ Geometry and Rank-One Operators -/

section WeightedL2Base

variable {X : Type*}

/-- Coordinatewise $\sqrt{\pi}$-embedding from `X → ℝ` into `EuclideanSpace ℝ X`,
mapping $\ell^2(\pi)$ isometrically onto Euclidean space. -/
noncomputable def sqrtMul (π : X → ℝ) (f : X → ℝ) : EuclideanSpace ℝ X :=
  WithLp.toLp 2 (fun x ↦ √(π x) * f x)

lemma sqrtMul_def (π f : X → ℝ) :
    sqrtMul π f = WithLp.toLp 2 (fun x ↦ √(π x) * f x) := by rfl

@[simp, grind =]
lemma sqrtMul_apply (π f : X → ℝ) (x : X) : sqrtMul π f x = √(π x) * f x := by rfl

/-- Linear map version of `sqrtMul`. -/
noncomputable def sqrtMulLin (π : X → ℝ) : (X → ℝ) →ₗ[ℝ] EuclideanSpace ℝ X where
  toFun := sqrtMul π
  map_add' f g := by ext x; simp [mul_add]
  map_smul' c f := by
    ext x
    simp only [RingHom.id_apply, PiLp.smul_apply, sqrtMul_apply, Pi.smul_apply, smul_eq_mul]
    ring

lemma sqrtMulLin_def (π : X → ℝ) :
    (sqrtMulLin π : (X → ℝ) → EuclideanSpace ℝ X) = sqrtMul π := by rfl

@[simp]
lemma sqrtMulLin_apply (π f : X → ℝ) : sqrtMulLin π f = sqrtMul π f := by rfl

/-- Inverse of `sqrtMul` when `∀ x, 0 < π x`: `v x / √(π x)`. -/
noncomputable def sqrtDiv (π : X → ℝ) (v : EuclideanSpace ℝ X) (x : X) : ℝ :=
  v x / √(π x)

lemma sqrtDiv_def (π : X → ℝ) (v : EuclideanSpace ℝ X) :
    sqrtDiv π v = fun x ↦ v x / √(π x) := by rfl

@[simp, grind =]
lemma sqrtDiv_apply (π : X → ℝ) (v : EuclideanSpace ℝ X) (x : X) :
    sqrtDiv π v x = v x / √(π x) := by rfl

@[simp]
lemma sqrtMul_sqrtDiv {π : X → ℝ} (hπ : ∀ x, 0 < π x) (v : EuclideanSpace ℝ X) :
    sqrtMul π (sqrtDiv π v) = v := by
  ext x
  simp [mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hπ x)).ne']

@[simp]
lemma sqrtDiv_sqrtMul {π : X → ℝ} (hπ : ∀ x, 0 < π x) (f : X → ℝ) :
    sqrtDiv π (sqrtMul π f) = f := by
  ext x
  simp [mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (hπ x)).ne']

lemma sqrtMul_eq_sqrtVec (π : X → ℝ) : sqrtMul π (fun _ ↦ 1) = sqrtVec π := by
  ext x; simp

/-- Rank-one operator matrix $(u \otimes_\pi v)$ on $\ell^2(\pi)$, defined by
$(u \otimes_\pi v)_{x,y} = u(x)\,\pi(y)\,v(y)$, so
$(u \otimes_\pi v) f = \langle v, f \rangle_\pi u$. -/
def rankOneOp (π u v : X → ℝ) : Matrix X X ℝ :=
  Matrix.of fun x y ↦ u x * (π y * v y)

lemma rankOneOp_def (π u v : X → ℝ) :
    rankOneOp π u v = Matrix.of fun x y ↦ u x * (π y * v y) := by rfl

@[simp, grind =]
lemma rankOneOp_apply (π u v : X → ℝ) (x y : X) :
    rankOneOp π u v x y = u x * (π y * v y) := by rfl

lemma rankOneOp_self_isReversible (π u : X → ℝ) :
    IsReversibleMeasure (rankOneOp π u u) π := fun x y ↦ by
  simp only [rankOneOp_apply]; ring

end WeightedL2Base

section WeightedL2Geometry

variable {X : Type*} [Fintype X]

lemma inner_sqrtMul_eq_l2Inner {π : X → ℝ} (hπ : ∀ x, 0 ≤ π x) (f g : X → ℝ) :
    ⟪sqrtMul π f, sqrtMul π g⟫ = l2Inner π f g := by
  rw [sqrtMul_def]
  exact (l2Inner_eq_inner_mul_sqrt hπ f g).symm

lemma norm_sq_sqrtMul {π : X → ℝ} (hπ : ∀ x, 0 ≤ π x) (f : X → ℝ) :
    ‖sqrtMul π f‖ ^ 2 = l2Inner π f f := by
  rw [← real_inner_self_eq_norm_sq, inner_sqrtMul_eq_l2Inner hπ f f]

lemma inner_sqrtDiv_eq_l2Inner {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    (u v : EuclideanSpace ℝ X) :
    l2Inner π (sqrtDiv π u) (sqrtDiv π v) = ⟪u, v⟫ := by
  rw [← inner_sqrtMul_eq_l2Inner (fun x ↦ (hπ x).le), sqrtMul_sqrtDiv hπ,
    sqrtMul_sqrtDiv hπ]

lemma l2Inner_sum_left {ι : Type*} (π : X → ℝ) (s : Finset ι) (f : ι → X → ℝ)
    (g : X → ℝ) :
    l2Inner π (∑ i ∈ s, f i) g = ∑ i ∈ s, l2Inner π (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l2Inner_def]
  | @insert a s ha ih => simp [Finset.sum_insert ha, l2Inner_add_left, ih]

lemma l2Inner_sum_right {ι : Type*} (π : X → ℝ) (f : X → ℝ) (s : Finset ι)
    (g : ι → X → ℝ) :
    l2Inner π f (∑ i ∈ s, g i) = ∑ i ∈ s, l2Inner π f (g i) := by
  rw [l2Inner_comm, l2Inner_sum_left]
  exact sum_congr rfl fun i _ ↦ l2Inner_comm π (g i) f

lemma l2Inner_sum_smul_left {ι : Type*} (π : X → ℝ) (s : Finset ι) (c : ι → ℝ)
    (f : ι → X → ℝ) (g : X → ℝ) :
    l2Inner π (∑ i ∈ s, c i • f i) g = ∑ i ∈ s, c i * l2Inner π (f i) g := by
  rw [l2Inner_sum_left]
  exact sum_congr rfl fun i _ ↦ l2Inner_smul_left π (c i) (f i) g

lemma l2Inner_sum_smul_right {ι : Type*} (π : X → ℝ) (f : X → ℝ) (s : Finset ι) (c : ι → ℝ)
    (g : ι → X → ℝ) :
    l2Inner π f (∑ i ∈ s, c i • g i) = ∑ i ∈ s, c i * l2Inner π f (g i) := by
  rw [l2Inner_sum_right]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [l2Inner_comm, l2Inner_smul_left, l2Inner_comm]

lemma sqrtMul_mulVec [DecidableEq X] {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    (M : Matrix X X ℝ) (f : X → ℝ) :
    sqrtMul π (M *ᵥ f) = (symmetrizedMarkov M π).toEuclideanLin (sqrtMul π f) := by
  ext x
  simp only [sqrtMul_apply, toLpLin_apply, Matrix.mulVec, dotProduct,
    symmetrizedMarkov_apply, mul_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  have hsy : √(π y) ≠ 0 := (Real.sqrt_pos.mpr (hπ y)).ne'
  field_simp [hsy]

lemma sqrtDiv_toEuclideanLin [DecidableEq X] {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    (M : Matrix X X ℝ) (v : EuclideanSpace ℝ X) :
    sqrtDiv π ((symmetrizedMarkov M π).toEuclideanLin v) = M *ᵥ sqrtDiv π v := by
  have h : (symmetrizedMarkov M π).toEuclideanLin v = sqrtMul π (M *ᵥ sqrtDiv π v) := by
    rw [sqrtMul_mulVec hπ, sqrtMul_sqrtDiv hπ]
  rw [h, sqrtDiv_sqrtMul hπ]

lemma symmetrizedMarkov_mul {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    (A B : Matrix X X ℝ) :
    symmetrizedMarkov (A * B) π = symmetrizedMarkov A π * symmetrizedMarkov B π := by
  ext x y
  simp only [symmetrizedMarkov_apply, Matrix.mul_apply]
  trans ∑ z : X, (√(π x) * A x z / √(π z)) * (√(π z) * B z y / √(π y))
  · rw [mul_sum, sum_div]
    refine sum_congr rfl fun z _ ↦ ?_
    have hsz : √(π z) ≠ 0 := (Real.sqrt_pos.mpr (hπ z)).ne'
    field_simp [hsz]
  · rfl

private lemma toEuclideanLin_symmetrizedMarkov_mul [DecidableEq X] {π : X → ℝ}
    (hπ : ∀ x, 0 < π x) (A B : Matrix X X ℝ) :
    (symmetrizedMarkov (A * B) π).toEuclideanLin =
      (symmetrizedMarkov A π).toEuclideanLin ∘ₗ (symmetrizedMarkov B π).toEuclideanLin := by
  rw [symmetrizedMarkov_mul hπ, Matrix.toLpLin_mul]

/-- The $\pi$-centered subspace $\ell^2_0(\pi) = \{f \in \ell^2(\pi) : \langle f, \mathbf{1}
\rangle_\pi = 0\}$. -/
def centeredSubspace (π : X → ℝ) : Submodule ℝ (X → ℝ) where
  carrier := {f : X → ℝ | l2Inner π f (fun _ ↦ 1) = 0}
  add_mem' {f g} hf hg := by
    change l2Inner π (f + g) (fun _ ↦ 1) = 0
    rw [l2Inner_add_left, hf, hg, add_zero]
  zero_mem' := by
    change l2Inner π 0 (fun _ ↦ 1) = 0
    simp [l2Inner_def]
  smul_mem' c f hf := by
    change l2Inner π (c • f) (fun _ ↦ 1) = 0
    rw [l2Inner_smul_left, hf, mul_zero]

@[simp, grind =]
lemma mem_centeredSubspace_iff (π f : X → ℝ) :
    f ∈ centeredSubspace π ↔ l2Inner π f (fun _ ↦ 1) = 0 := by rfl

lemma sqrtMul_mem_meanZeroSubmodule_iff {π : X → ℝ} (hπ : ∀ x, 0 ≤ π x) (f : X → ℝ) :
    sqrtMul π f ∈ meanZeroSubmodule π ↔ f ∈ centeredSubspace π := by
  rw [mem_centeredSubspace_iff, sqrtMul_def]
  exact mem_meanZeroSubmodule_mul_sqrt_iff hπ f

lemma sqrtDiv_mem_centeredSubspace_iff {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    (v : EuclideanSpace ℝ X) :
    sqrtDiv π v ∈ centeredSubspace π ↔ v ∈ meanZeroSubmodule π := by
  rw [← sqrtMul_mem_meanZeroSubmodule_iff (fun x ↦ (hπ x).le), sqrtMul_sqrtDiv hπ]

lemma stationaryProj_mulVec_eq_zero_iff [Nonempty X] {π : X → ℝ} (f : X → ℝ) :
    stationaryProj π *ᵥ f = 0 ↔ f ∈ centeredSubspace π := by
  rw [mem_centeredSubspace_iff, l2Inner_def]
  constructor
  · intro h
    have h0 := congrFun h (Classical.arbitrary X)
    rw [stationaryProj_mulVec, Pi.zero_apply] at h0
    simpa [mul_one] using h0
  · intro h
    ext x
    rw [stationaryProj_mulVec, Pi.zero_apply]
    simpa [mul_one] using h

lemma rankOneOp_mulVec (π u v f : X → ℝ) :
    rankOneOp π u v *ᵥ f = l2Inner π v f • u := by
  ext x
  simp only [Matrix.mulVec, dotProduct, rankOneOp_apply, l2Inner_def, Pi.smul_apply,
    smul_eq_mul, mul_assoc, ← mul_sum]
  ring

lemma trace_rankOneOp_mul (π u v : X → ℝ) (B : Matrix X X ℝ) :
    (rankOneOp π u v * B).trace = l2Inner π v (B *ᵥ u) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, rankOneOp_apply,
    l2Inner_def, Matrix.mulVec, dotProduct]
  rw [sum_comm]
  refine sum_congr rfl fun y _ ↦ ?_
  simp only [mul_sum]
  exact sum_congr rfl fun x _ ↦ by ring

lemma trace_mul_rankOneOp (π u v : X → ℝ) (B : Matrix X X ℝ) :
    (B * rankOneOp π u v).trace = l2Inner π v (B *ᵥ u) := by
  rw [Matrix.trace_mul_comm, trace_rankOneOp_mul]

lemma rankOneOp_self_mul_self {π u : X → ℝ} (hu : l2Inner π u u = 1) :
    rankOneOp π u u * rankOneOp π u u = rankOneOp π u u := by
  ext x y
  simp only [Matrix.mul_apply, rankOneOp_apply]
  have hsum : (∑ z : X, u x * (π z * u z) * (u z * (π y * u y))) =
      u x * (π y * u y) * l2Inner π u u := by
    rw [l2Inner_def, mul_sum]
    exact sum_congr rfl fun z _ ↦ by ring
  rw [hsum, hu, mul_one]

/-- Trace of the product of two matrices equals the trace of their symmetrized matrices when
$\pi > 0$. -/
lemma trace_symmetrizedMarkov_mul {π : X → ℝ} (hπ : ∀ x, 0 < π x)
    (A B : Matrix X X ℝ) :
    (symmetrizedMarkov A π * symmetrizedMarkov B π).trace = (A * B).trace := by
  rw [← symmetrizedMarkov_mul hπ]
  simp only [Matrix.trace, Matrix.diag_apply, symmetrizedMarkov_apply]
  refine sum_congr rfl fun x _ ↦ ?_
  have hsx : √(π x) ≠ 0 := (Real.sqrt_pos.mpr (hπ x)).ne'
  field_simp [hsx]

end WeightedL2Geometry

/-- A symmetric idempotent linear operator on a finite-dimensional inner product space equals
orthogonal projection onto its range. -/
lemma isSymmetric_idemp_eq_starProjection {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {T : E →ₗ[ℝ] E}
    (hSymm : T.IsSymmetric) (hIdemp : T ∘ₗ T = T) :
    T = (LinearMap.range T).starProjection.toLinearMap := by
  ext x
  have hmem : T x ∈ LinearMap.range T := ⟨x, rfl⟩
  have horth : x - T x ∈ (LinearMap.range T)ᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨y, rfl⟩
    have hTT : T (T y) = T y := congrArg (fun L : E →ₗ[ℝ] E ↦ L y) hIdemp
    rw [inner_sub_right, ← hSymm (T y) x, hTT, sub_self]
  exact (Submodule.starProjection_eq_self_iff.mpr hmem).symm.trans <| by
    have h0 := (Submodule.starProjection_apply_eq_zero_iff (K := LinearMap.range T)).mpr horth
    have := congrArg (fun v ↦ (LinearMap.range T).starProjection (T x) + v) h0
    simpa [← map_add] using this.symm

/-! ### 2. Partition Gibbs Kernels, Centered Projections, and Trace-Cut Identities -/

section PartitionAndFrobenius

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Gibbs averaging kernel $G_{\mathcal O}$ associated with a partition
`O : Finpartition (Finset.univ : Finset X)` and weights `π`. -/
noncomputable def gibbsKernelOfPart (π : X → ℝ)
    (O : Finpartition (Finset.univ : Finset X)) : Matrix X X ℝ :=
  gibbsKernel π O.part

lemma gibbsKernelOfPart_def (π : X → ℝ) (O : Finpartition (Finset.univ : Finset X)) :
    gibbsKernelOfPart π O = gibbsKernel π O.part := by rfl

@[simp, grind =]
lemma gibbsKernelOfPart_apply (π : X → ℝ) (O : Finpartition (Finset.univ : Finset X))
    (x y : X) :
    gibbsKernelOfPart π O x y =
      if O.part y = O.part x then π y / ∑ z ∈ O.part x, π z else 0 := by
  simp only [gibbsKernelOfPart_def, gibbsKernel_apply, blockMass_def]
  have hbm : (∑ z : X, if O.part z = O.part x then π z else 0) =
      ∑ z ∈ O.part x, π z := by
    rw [← sum_filter]
    refine sum_congr (by
      ext z
      simp only [mem_filter, mem_univ, true_and]
      exact O.part_eq_iff_mem (O.part_mem.mpr (mem_univ x))) fun _ _ ↦ rfl
  rw [hbm]

lemma blockMass_part_eq_sum (π : X → ℝ) (O : Finpartition (Finset.univ : Finset X))
    {B : Finset X} (hB : B ∈ O.parts) :
    blockMass π O.part B = ∑ x ∈ B, π x := by
  rw [blockMass_def, ← sum_filter]
  refine sum_congr (by ext x; simp [O.part_eq_iff_mem hB]) fun _ _ ↦ rfl

private def partSubtypeMap (O : Finpartition (Finset.univ : Finset X)) (x : X) : O.parts :=
  ⟨O.part x, O.part_mem.mpr (mem_univ x)⟩

private lemma partSubtypeMap_surj (O : Finpartition (Finset.univ : Finset X)) :
    Function.Surjective (partSubtypeMap O) := fun ⟨B, hB⟩ ↦ by
  obtain ⟨x, hx⟩ := O.nonempty_of_mem_parts hB
  exact ⟨x, Subtype.ext (O.part_eq_of_mem hB hx)⟩

private lemma gibbsKernelOfPart_eq_partSubtypeMap (π : X → ℝ)
    (O : Finpartition (Finset.univ : Finset X)) :
    gibbsKernelOfPart π O = gibbsKernel π (partSubtypeMap O) := by
  ext x y
  simp only [gibbsKernelOfPart_def, gibbsKernel_apply, blockMass_def, partSubtypeMap,
    Subtype.mk.injEq]

/-- Centered Gibbs projection $Q_{\mathcal O} := G_{\mathcal O} - \Pi$. -/
noncomputable def centeredGibbs (π : X → ℝ)
    (O : Finpartition (Finset.univ : Finset X)) : Matrix X X ℝ :=
  gibbsKernelOfPart π O - stationaryProj π

lemma centeredGibbs_def (π : X → ℝ) (O : Finpartition (Finset.univ : Finset X)) :
    centeredGibbs π O = gibbsKernelOfPart π O - stationaryProj π := by rfl

@[simp, grind =]
lemma centeredGibbs_apply (π : X → ℝ) (O : Finpartition (Finset.univ : Finset X)) (x y : X) :
    centeredGibbs π O x y = gibbsKernelOfPart π O x y - π y := by rfl

/-- Centered block-constant subspace $\mathcal V_{\mathcal O} = \{f \in \ell^2_0(\pi) :
f \text{ is constant on every block } O_i\}$. -/
def centeredBlockSubspace (π : X → ℝ)
    (O : Finpartition (Finset.univ : Finset X)) : Submodule ℝ (X → ℝ) where
  carrier := {f : X → ℝ | f ∈ centeredSubspace π ∧ ∀ x y, O.part x = O.part y → f x = f y}
  add_mem' {f g} hf hg := ⟨(centeredSubspace π).add_mem hf.1 hg.1, fun x y hxy ↦ by
    simp only [Pi.add_apply, hf.2 x y hxy, hg.2 x y hxy]⟩
  zero_mem' := ⟨(centeredSubspace π).zero_mem, fun _ _ _ ↦ rfl⟩
  smul_mem' c f hf := ⟨(centeredSubspace π).smul_mem c hf.1, fun x y hxy ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, hf.2 x y hxy]⟩

@[simp, grind =]
lemma mem_centeredBlockSubspace_iff (π : X → ℝ)
    (O : Finpartition (Finset.univ : Finset X)) (f : X → ℝ) :
    f ∈ centeredBlockSubspace π O ↔
      f ∈ centeredSubspace π ∧ ∀ x y, O.part x = O.part y → f x = f y := by rfl

/-- Orthogonal projection of a partition's centered block-constant subspace in `EuclideanSpace`. -/
noncomputable def centeredBlockEuclidSubspace (π : X → ℝ)
    (O : Finpartition (Finset.univ : Finset X)) : Submodule ℝ (EuclideanSpace ℝ X) :=
  LinearMap.range (symmetrizedMarkov (centeredGibbs π O) π).toEuclideanLin

lemma centeredBlockEuclidSubspace_def (π : X → ℝ)
    (O : Finpartition (Finset.univ : Finset X)) :
    centeredBlockEuclidSubspace π O =
      LinearMap.range (symmetrizedMarkov (centeredGibbs π O) π).toEuclideanLin := by rfl

lemma isReversibleMeasure_gibbsKernelOfPart (π : X → ℝ)
    (O : Finpartition (Finset.univ : Finset X)) :
    IsReversibleMeasure (gibbsKernelOfPart π O) π :=
  isReversibleMeasure_gibbsKernel π O.part

lemma isReversibleMeasure_centeredGibbs (π : X → ℝ)
    (O : Finpartition (Finset.univ : Finset X)) :
    IsReversibleMeasure (centeredGibbs π O) π := by
  intro x y
  simp only [centeredGibbs_apply, mul_sub]
  rw [isReversibleMeasure_gibbsKernelOfPart π O x y, mul_comm (π x) (π y)]

section GibbsProps

lemma isStochasticMatrix_gibbsKernelOfPart {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x)
    (O : Finpartition (Finset.univ : Finset X)) :
    IsStochasticMatrix (gibbsKernelOfPart π O) :=
  isStochasticMatrix_gibbsKernel hπ_pos O.part

lemma isStationaryMeasure_gibbsKernelOfPart {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x)
    (O : Finpartition (Finset.univ : Finset X)) :
    IsStationaryMeasure (gibbsKernelOfPart π O) π :=
  isStationaryMeasure_gibbsKernel hπ_pos O.part

lemma gibbsKernelOfPart_mul_self {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x)
    (O : Finpartition (Finset.univ : Finset X)) :
    gibbsKernelOfPart π O * gibbsKernelOfPart π O = gibbsKernelOfPart π O :=
  gibbsKernel_mul_self hπ_pos O.part

lemma gibbsKernelOfPart_mul_stationaryProj {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x)
    (O : Finpartition (Finset.univ : Finset X)) :
    gibbsKernelOfPart π O * stationaryProj π = stationaryProj π :=
  gibbsKernel_mul_stationaryProj hπ_pos O.part

lemma stationaryProj_mul_gibbsKernelOfPart {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x)
    (O : Finpartition (Finset.univ : Finset X)) :
    stationaryProj π * gibbsKernelOfPart π O = stationaryProj π :=
  stationaryProj_mul_gibbsKernel hπ_pos O.part

lemma centeredGibbs_mul_self {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x)
    (O : Finpartition (Finset.univ : Finset X)) (hπ : IsProbDist π) :
    centeredGibbs π O * centeredGibbs π O = centeredGibbs π O := by
  rw [centeredGibbs_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
    gibbsKernelOfPart_mul_self hπ_pos O, gibbsKernelOfPart_mul_stationaryProj hπ_pos O,
    stationaryProj_mul_gibbsKernelOfPart hπ_pos O, stationaryProj_mul_self hπ.sum_eq_one]
  abel

lemma centeredGibbs_mul_stationaryProj {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x)
    (O : Finpartition (Finset.univ : Finset X)) (hπ : IsProbDist π) :
    centeredGibbs π O * stationaryProj π = 0 := by
  rw [centeredGibbs_def, Matrix.sub_mul, gibbsKernelOfPart_mul_stationaryProj hπ_pos O,
    stationaryProj_mul_self hπ.sum_eq_one, sub_self]

lemma stationaryProj_mul_centeredGibbs {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x)
    (O : Finpartition (Finset.univ : Finset X)) (hπ : IsProbDist π) :
    stationaryProj π * centeredGibbs π O = 0 := by
  rw [centeredGibbs_def, Matrix.mul_sub, stationaryProj_mul_gibbsKernelOfPart hπ_pos O,
    stationaryProj_mul_self hπ.sum_eq_one, sub_self]

lemma rank_gibbsKernelOfPart {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x)
    (O : Finpartition (Finset.univ : Finset X)) :
    (gibbsKernelOfPart π O).rank = O.parts.card := by
  rw [gibbsKernelOfPart_eq_partSubtypeMap]
  simpa using rank_gibbsKernel hπ_pos (partSubtypeMap_surj O)

lemma rank_centeredGibbs {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x)
    (O : Finpartition (Finset.univ : Finset X)) (hπ : IsProbDist π) :
    (centeredGibbs π O).rank = O.parts.card - 1 := by
  rw [centeredGibbs_def, gibbsKernelOfPart_eq_partSubtypeMap]
  simpa using rank_gibbsKernel_sub_stationaryProj hπ hπ_pos (partSubtypeMap_surj O)

lemma trace_gibbsKernelOfPart {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x)
    (O : Finpartition (Finset.univ : Finset X)) :
    (gibbsKernelOfPart π O).trace = O.parts.card := by
  simp only [Matrix.trace, Matrix.diag_apply, gibbsKernelOfPart_apply, ↓reduceIte]
  have hfib := Finset.sum_fiberwise_of_maps_to (s := (univ : Finset X)) (t := O.parts)
    (g := O.part) (f := fun x ↦ π x / ∑ z ∈ O.part x, π z)
    (fun x _ ↦ O.part_mem.mpr (mem_univ x))
  rw [← hfib]
  trans ∑ B ∈ O.parts, (1 : ℝ)
  · refine sum_congr rfl fun B hB ↦ ?_
    have hsum : ∑ x ∈ univ.filter (fun x ↦ O.part x = B), π x / ∑ z ∈ O.part x, π z =
        ∑ x ∈ B, π x / ∑ z ∈ B, π z := by
      refine sum_congr (by ext x; simp [O.part_eq_iff_mem hB]) fun x hx ↦ ?_
      rw [O.part_eq_of_mem hB hx]
    rw [hsum, ← sum_div, div_self]
    obtain ⟨x₀, hx₀⟩ := O.nonempty_of_mem_parts hB
    exact (lt_of_lt_of_le (hπ_pos x₀)
      (single_le_sum (fun z _ ↦ (hπ_pos z).le) hx₀)).ne'
  · simp

omit [DecidableEq X] in
lemma trace_stationaryProj {π : X → ℝ} (hπ : IsProbDist π) : (stationaryProj π).trace = 1 := by
  simp [Matrix.trace, stationaryProj_apply, hπ.sum_eq_one]

lemma trace_centeredGibbs {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x)
    (O : Finpartition (Finset.univ : Finset X)) (hπ : IsProbDist π) :
    (centeredGibbs π O).trace = (O.parts.card : ℝ) - 1 := by
  rw [centeredGibbs_def, Matrix.trace_sub, trace_gibbsKernelOfPart hπ_pos O,
    trace_stationaryProj hπ]

lemma centeredGibbs_mulVec_mem {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x)
    (O : Finpartition (Finset.univ : Finset X)) (hπ : IsProbDist π) (f : X → ℝ) :
    centeredGibbs π O *ᵥ f ∈ centeredBlockSubspace π O := by
  rw [mem_centeredBlockSubspace_iff, mem_centeredSubspace_iff, l2Inner_def]
  constructor
  · have : ∑ x : X, π x * ((centeredGibbs π O *ᵥ f) x * 1) =
        ∑ x : X, π x * (centeredGibbs π O *ᵥ f) x :=
      sum_congr rfl fun x _ ↦ by ring
    rw [this]
    have hstat : ∑ x : X, π x * (gibbsKernelOfPart π O *ᵥ f) x = ∑ x : X, π x * f x := by
      have h1 := l2Inner_gibbsKernel_mulVec π O.part f (fun _ ↦ 1)
      have hG1 : gibbsKernel π O.part *ᵥ (fun _ : X ↦ (1 : ℝ)) = fun _ ↦ 1 :=
        gibbsKernel_mulVec_of_block_const hπ_pos O.part fun _ _ _ ↦ rfl
      rw [hG1] at h1
      simpa [l2Inner_def, gibbsKernelOfPart_def] using h1
    simp only [centeredGibbs_def, Matrix.sub_mulVec, Pi.sub_apply, mul_sub, sum_sub_distrib,
      stationaryProj_mulVec, ← sum_mul, hπ.sum_eq_one, one_mul, hstat, sub_self]
  · intro x y hxy
    simp only [centeredGibbs_def, Matrix.sub_mulVec, Pi.sub_apply, stationaryProj_mulVec,
      gibbsKernelOfPart_def, gibbsKernel_mulVec_eq_of_eq π O.part f hxy]

lemma centeredGibbs_mulVec_eq_self_iff {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x)
    (O : Finpartition (Finset.univ : Finset X)) (hπ : IsProbDist π) {f : X → ℝ} :
    centeredGibbs π O *ᵥ f = f ↔ f ∈ centeredBlockSubspace π O := by
  constructor
  · intro hf
    rw [← hf]
    exact centeredGibbs_mulVec_mem hπ_pos O hπ f
  · rintro ⟨hf_cent, hf_const⟩
    rw [centeredGibbs_def, Matrix.sub_mulVec, gibbsKernelOfPart_def,
      gibbsKernel_mulVec_of_block_const hπ_pos O.part hf_const]
    ext x
    have h0 : ∑ y : X, π y * f y = 0 := by
      simpa [mem_centeredSubspace_iff, l2Inner_def] using hf_cent
    simp [stationaryProj_mulVec, h0]

lemma mem_centeredBlockEuclidSubspace_iff {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x)
    (O : Finpartition (Finset.univ : Finset X)) (hπ : IsProbDist π)
    (v : EuclideanSpace ℝ X) :
    v ∈ centeredBlockEuclidSubspace π O ↔ sqrtDiv π v ∈ centeredBlockSubspace π O := by
  rw [centeredBlockEuclidSubspace_def, LinearMap.mem_range]
  constructor
  · rintro ⟨w, hw⟩
    rw [← hw, sqrtDiv_toEuclideanLin hπ_pos]
    exact centeredGibbs_mulVec_mem hπ_pos O hπ _
  · intro hv
    refine ⟨v, ?_⟩
    calc (symmetrizedMarkov (centeredGibbs π O) π).toEuclideanLin v
        = (symmetrizedMarkov (centeredGibbs π O) π).toEuclideanLin
            (sqrtMul π (sqrtDiv π v)) := by rw [sqrtMul_sqrtDiv hπ_pos]
      _ = sqrtMul π (centeredGibbs π O *ᵥ sqrtDiv π v) := by rw [sqrtMul_mulVec hπ_pos]
      _ = sqrtMul π (sqrtDiv π v) := by
          rw [(centeredGibbs_mulVec_eq_self_iff hπ_pos O hπ).mpr hv]
      _ = v := sqrtMul_sqrtDiv hπ_pos v

lemma toEuclideanLin_symmetrizedMarkov_centeredGibbs {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x)
    (O : Finpartition (Finset.univ : Finset X)) (hπ : IsProbDist π) :
    (symmetrizedMarkov (centeredGibbs π O) π).toEuclideanLin =
      (centeredBlockEuclidSubspace π O).starProjection.toLinearMap := by
  refine isSymmetric_idemp_eq_starProjection ?_ ?_
  · exact isSymmetric_toEuclideanLin_iff.mpr
      (isHermitian_iff_isSymm.mpr (isSymm_symmetrizedMarkov (isReversibleMeasure_centeredGibbs π O)
        hπ_pos))
  · rw [← toEuclideanLin_symmetrizedMarkov_mul hπ_pos, centeredGibbs_mul_self hπ_pos O hπ]

lemma centeredBlockEuclidSubspace_le_meanZeroSubmodule {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x)
    (O : Finpartition (Finset.univ : Finset X)) (hπ : IsProbDist π) :
    centeredBlockEuclidSubspace π O ≤ meanZeroSubmodule π := by
  intro v hv
  rw [mem_centeredBlockEuclidSubspace_iff hπ_pos O hπ] at hv
  exact (sqrtDiv_mem_centeredSubspace_iff hπ_pos v).mp hv.1

lemma finrank_centeredBlockEuclidSubspace {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x)
    (O : Finpartition (Finset.univ : Finset X)) (hπ : IsProbDist π) :
    Module.finrank ℝ (centeredBlockEuclidSubspace π O) = O.parts.card - 1 := by
  let d1 : Matrix X X ℝ := diagonal (fun x ↦ √(π x))
  let d2 : Matrix X X ℝ := diagonal (fun x ↦ (√(π x))⁻¹)
  have hmul : d2 * d1 = 1 := by
    rw [diagonal_mul_diagonal, show (fun x ↦ (√(π x))⁻¹ * √(π x)) = fun _ ↦ 1 from
      funext fun x ↦ inv_mul_cancel₀ (Real.sqrt_pos.mpr (hπ_pos x)).ne', diagonal_one]
  have hmul' : d1 * d2 = 1 := by
    rw [diagonal_mul_diagonal, show (fun x ↦ √(π x) * (√(π x))⁻¹) = fun _ ↦ 1 from
      funext fun x ↦ mul_inv_cancel₀ (Real.sqrt_pos.mpr (hπ_pos x)).ne', diagonal_one]
  let e1 : (X → ℝ) ≃ₗ[ℝ] (X → ℝ) :=
    { toFun := d1.mulVecLin
      invFun := d2.mulVecLin
      map_add' := d1.mulVecLin.map_add
      map_smul' := d1.mulVecLin.map_smul
      left_inv := fun v ↦ by
        change d2 *ᵥ (d1 *ᵥ v) = v
        rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
      right_inv := fun v ↦ by
        change d1 *ᵥ (d2 *ᵥ v) = v
        rw [Matrix.mulVec_mulVec, hmul', Matrix.one_mulVec] }
  have hrange : LinearMap.range (symmetrizedMarkov (centeredGibbs π O) π).mulVecLin =
      Submodule.map e1.toLinearMap (LinearMap.range (centeredGibbs π O).mulVecLin) := by
    rw [symmetrizedMarkov_eq_diagonal_mul_diagonal]
    ext w
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Submodule.mem_map,
      LinearEquiv.coe_coe]
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨centeredGibbs π O *ᵥ (d2 *ᵥ y), ⟨d2 *ᵥ y, rfl⟩, ?_⟩
      change d1 *ᵥ (centeredGibbs π O *ᵥ (d2 *ᵥ y)) = _
      simp only [d1, d2, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      refine ⟨d1 *ᵥ z, ?_⟩
      change (d1 * centeredGibbs π O * d2) *ᵥ (d1 *ᵥ z) =
        d1 *ᵥ (centeredGibbs π O *ᵥ z)
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hmul, Matrix.mul_one,
        ← Matrix.mulVec_mulVec]
  have hrange_eq :
      centeredBlockEuclidSubspace π O =
        Submodule.map (WithLp.linearEquiv 2 ℝ (X → ℝ)).symm.toLinearMap
          (LinearMap.range (symmetrizedMarkov (centeredGibbs π O) π).mulVecLin) := by
    ext v
    simp only [centeredBlockEuclidSubspace_def, LinearMap.mem_range, toLpLin_apply,
      Submodule.mem_map, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨symmetrizedMarkov (centeredGibbs π O) π *ᵥ w.ofLp, ⟨w.ofLp, rfl⟩, hw⟩
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨WithLp.toLp 2 u, rfl⟩
  rw [hrange_eq, LinearEquiv.finrank_map_eq, hrange, LinearEquiv.finrank_map_eq,
    ← Matrix.rank, rank_centeredGibbs hπ_pos O hπ]

end GibbsProps

/-! ### 3. Edge Flow, Normalized Cut, and Weighted Frobenius Objective -/

omit [Fintype X] [DecidableEq X] in
/-- Stationary flow $\mathcal Q_B(A, D) = \sum_{x \in A} \sum_{y \in D} \pi(x) B(x, y)$
from $A$ to $D$ for an arbitrary kernel/matrix $B$. -/
def kernelFlow (π : X → ℝ) (B : Matrix X X ℝ) (A D : Finset X) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ D, π x * B x y

omit [Fintype X] [DecidableEq X] in
lemma kernelFlow_def (π : X → ℝ) (B : Matrix X X ℝ) (A D : Finset X) :
    kernelFlow π B A D = ∑ x ∈ A, ∑ y ∈ D, π x * B x y := by rfl

lemma kernelFlow_eq_edgeFlow [MeasurableSpace X] [MeasurableSingletonClass X]
    {π : X → ℝ} (hπ : IsProbDist π) {B : Matrix X X ℝ} (hB : IsStochasticMatrix B)
    (A D : Finset X) :
    kernelFlow π B A D =
      (stochasticMatrixKernel B hB.nonneg hB.row_sum).edgeFlow
        (probVecMeasure π hπ.nonneg hπ.sum_eq_one) (A : Set X) (D : Set X) := by
  rw [Kernel.edgeFlow_def, kernelFlow_def]
  have hpt (x : X) :
      (∑ y : X, if x ∈ A then (if y ∈ D then π x * B x y else 0) else 0) =
        if x ∈ A then ∑ y ∈ D, π x * B x y else 0 := by
    by_cases hx : x ∈ A <;> simp [hx]
  have h1 : ∑ x ∈ A, ∑ y ∈ D, π x * B x y =
      ∑ x : X, ∑ y : X, if x ∈ A then (if y ∈ D then π x * B x y else 0) else 0 := by
    symm
    simp_rw [hpt, Finset.sum_ite_mem, Finset.univ_inter]
  rw [h1]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ D
  · simp only [hx, hy, ↓reduceIte, Set.indicator_of_mem, Finset.mem_coe]
    rw [probVecMeasure_real_singleton, MeasureTheory.Measure.real_def,
      stochasticMatrixKernel_apply_singleton, ENNReal.toReal_ofReal (hB.nonneg x y)]
  · simp [hx, hy]
  · simp [hx, hy]
  · simp [hx, hy]

/-- Multiway normalized cut $\mathrm{Ncut}_B(\mathcal O) = \sum_{O_i \in \mathcal O}
\mathcal Q_B(O_i, O_i^c) / \pi(O_i)$. -/
noncomputable def ncut (π : X → ℝ) (B : Matrix X X ℝ)
    (O : Finpartition (Finset.univ : Finset X)) : ℝ :=
  ∑ A ∈ O.parts, kernelFlow π B A Aᶜ / ∑ x ∈ A, π x

lemma ncut_def (π : X → ℝ) (B : Matrix X X ℝ)
    (O : Finpartition (Finset.univ : Finset X)) :
    ncut π B O = ∑ A ∈ O.parts, kernelFlow π B A Aᶜ / ∑ x ∈ A, π x := by rfl

lemma trace_gibbsKernelOfPart_mul (π : X → ℝ)
    (B : Matrix X X ℝ) (O : Finpartition (Finset.univ : Finset X)) :
    (gibbsKernelOfPart π O * B).trace =
      ∑ A ∈ O.parts, kernelFlow π B A A / ∑ x ∈ A, π x := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, gibbsKernelOfPart_apply]
  have hfib := Finset.sum_fiberwise_of_maps_to (s := (univ : Finset X)) (t := O.parts)
    (g := O.part)
    (f := fun x ↦ ∑ y : X, (if O.part y = O.part x then π y / ∑ z ∈ O.part x, π z else 0) * B y x)
    (fun x _ ↦ O.part_mem.mpr (mem_univ x))
  rw [← hfib]
  refine sum_congr rfl fun A hA ↦ ?_
  have hX : ∑ x ∈ univ.filter (fun x ↦ O.part x = A),
        ∑ y : X, (if O.part y = O.part x then π y / ∑ z ∈ O.part x, π z else 0) * B y x =
      ∑ x ∈ A, ∑ y ∈ A, (π y / ∑ z ∈ A, π z) * B y x := by
    refine sum_congr (by ext x; simp [O.part_eq_iff_mem hA]) fun x hx ↦ ?_
    rw [O.part_eq_of_mem hA hx]
    have hfilt : univ.filter (fun y ↦ O.part y = A) = A := by
      ext y; simp [O.part_eq_iff_mem hA]
    trans ∑ y ∈ univ, if O.part y = A then (π y / ∑ z ∈ A, π z) * B y x else 0
    · refine sum_congr rfl fun y _ ↦ by split_ifs <;> ring
    · rw [← sum_filter, hfilt]
  rw [hX, sum_comm, kernelFlow_def, sum_div]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [sum_div]
  exact sum_congr rfl fun x _ ↦ by ring

/-- General trace-cut identity (`eq:general-trace-cut`): if $B \mathbf{1} = c \mathbf{1}$ and
$\mathcal O$ has $k$ blocks, then $\mathrm{Tr}(Q_{\mathcal O} B) = c (k - 1) -
\mathrm{Ncut}_B(\mathcal O)$. -/
theorem trace_centeredGibbs_mul_eq_sub_ncut {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {B : Matrix X X ℝ} {c : ℝ}
    (hB_row : ∀ x : X, ∑ y : X, B x y = c)
    (O : Finpartition (Finset.univ : Finset X)) :
    (centeredGibbs π O * B).trace =
      c * ((O.parts.card : ℝ) - 1) - ncut π B O := by
  have hG : (gibbsKernelOfPart π O * B).trace =
      c * (O.parts.card : ℝ) - ncut π B O := by
    rw [trace_gibbsKernelOfPart_mul π B O, ncut_def]
    have hsplit (A : Finset X) (hA : A ∈ O.parts) :
        kernelFlow π B A A / ∑ z ∈ A, π z =
          c - kernelFlow π B A Aᶜ / ∑ z ∈ A, π z := by
      have htot : kernelFlow π B A A + kernelFlow π B A Aᶜ = c * ∑ x ∈ A, π x := by
        simp only [kernelFlow_def, ← sum_add_distrib]
        calc ∑ x ∈ A, (∑ y ∈ A, π x * B x y + ∑ y ∈ Aᶜ, π x * B x y)
            = ∑ x ∈ A, ∑ y : X, π x * B x y :=
              sum_congr rfl fun x _ ↦ sum_add_sum_compl A (fun y ↦ π x * B x y)
          _ = ∑ x ∈ A, π x * c := sum_congr rfl fun x _ ↦ by rw [← mul_sum, hB_row x]
          _ = c * ∑ x ∈ A, π x := by rw [← sum_mul, mul_comm]
      obtain ⟨x₀, hx₀⟩ := O.nonempty_of_mem_parts hA
      have hA_pos : ∑ z ∈ A, π z ≠ 0 :=
        (lt_of_lt_of_le (hπ_pos x₀)
          (single_le_sum (fun z _ ↦ (hπ_pos z).le) hx₀)).ne'
      field_simp [hA_pos]
      linarith [htot]
    trans ∑ A ∈ O.parts, (c - kernelFlow π B A Aᶜ / ∑ x ∈ A, π x)
    · exact sum_congr rfl fun A hA ↦ hsplit A hA
    · simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_comm (O.parts.card : ℝ) c]
  have hPi : (stationaryProj π * B).trace = c := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, stationaryProj_apply]
    rw [sum_comm]
    calc ∑ y : X, ∑ x : X, π y * B y x = ∑ y : X, π y * c :=
          sum_congr rfl fun y _ ↦ by rw [← mul_sum, hB_row y]
      _ = c * ∑ y : X, π y := by rw [← sum_mul, mul_comm]
      _ = c := by rw [hπ.sum_eq_one, mul_one]
  rw [centeredGibbs_def, Matrix.sub_mul, Matrix.trace_sub, hG, hPi]
  ring

/-- The one-step squared weighted Frobenius objective
$F(\mathcal O) = \|G_{\mathcal O} P - \Pi\|_{F,\pi}^2$. -/
noncomputable def frobeniusObj (P : Matrix X X ℝ) (π : X → ℝ)
    (O : Finpartition (Finset.univ : Finset X)) : ℝ :=
  weightedFrobeniusNormSq π (gibbsKernelOfPart π O * P - stationaryProj π)

lemma frobeniusObj_def (P : Matrix X X ℝ) (π : X → ℝ)
    (O : Finpartition (Finset.univ : Finset X)) :
    frobeniusObj P π O =
      weightedFrobeniusNormSq π (gibbsKernelOfPart π O * P - stationaryProj π) := by rfl

lemma frobeniusObj_nonneg (P : Matrix X X ℝ) {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x)
    (O : Finpartition (Finset.univ : Finset X)) :
    0 ≤ frobeniusObj P π O :=
  weightedFrobeniusNormSq_nonneg hπ_pos _

omit [DecidableEq X] in
lemma weightedFrobeniusNormSq_weightedAdjoint {π : X → ℝ} (hπ : ∀ x, π x ≠ 0)
    (A : Matrix X X ℝ) :
    weightedFrobeniusNormSq π (weightedAdjoint π A) = weightedFrobeniusNormSq π A := by
  rw [weightedFrobeniusNormSq_eq_sum, weightedFrobeniusNormSq_eq_sum, sum_comm]
  refine sum_congr rfl fun y _ ↦ sum_congr rfl fun x _ ↦ ?_
  rw [weightedAdjoint_apply]
  field_simp [hπ x, hπ y]

/-- Adjoint symmetry of the Frobenius objective:
$F(\mathcal O) = \|P G_{\mathcal O} - \Pi\|_{F,\pi}^2$. -/
lemma frobeniusObj_eq_adjoint_side {P : Matrix X X ℝ} {π : X → ℝ}
    (hrev : IsReversibleMeasure P π) (hπ_pos : ∀ x, 0 < π x)
    (O : Finpartition (Finset.univ : Finset X)) :
    frobeniusObj P π O =
      weightedFrobeniusNormSq π (P * gibbsKernelOfPart π O - stationaryProj π) := by
  have hne : ∀ x, π x ≠ 0 := fun x ↦ (hπ_pos x).ne'
  have hP_adj := (isReversibleMeasure_iff_weightedAdjoint_eq hπ_pos P).mp hrev
  have hG_adj := (isReversibleMeasure_iff_weightedAdjoint_eq hπ_pos _).mp
    (isReversibleMeasure_gibbsKernelOfPart π O)
  have hadj_mul :
      weightedAdjoint π (gibbsKernelOfPart π O * P) = P * gibbsKernelOfPart π O := by
    rw [weightedAdjoint_mul hne, hP_adj, hG_adj]
  have hadj : weightedAdjoint π (gibbsKernelOfPart π O * P - stationaryProj π) =
      P * gibbsKernelOfPart π O - stationaryProj π := by
    ext x y
    simp only [weightedAdjoint_apply, Matrix.sub_apply]
    have h1 : (π y / π x) * (gibbsKernelOfPart π O * P) y x =
        (P * gibbsKernelOfPart π O) x y := by
      have h := congrFun (congrFun hadj_mul x) y
      simpa [weightedAdjoint_apply] using h
    have h2 : (π y / π x) * stationaryProj π y x = stationaryProj π x y := by
      simp [stationaryProj_apply, div_mul_cancel₀ _ (hne x)]
    linarith [show (π y / π x) * ((gibbsKernelOfPart π O * P) y x - stationaryProj π y x) =
      (π y / π x) * (gibbsKernelOfPart π O * P) y x -
        (π y / π x) * stationaryProj π y x by ring]
  rw [frobeniusObj_def, ← weightedFrobeniusNormSq_weightedAdjoint hne, hadj]

/-- Trace identity (`eq:F-trace`): $F(\mathcal O) = \mathrm{Tr}((G_{\mathcal O} - \Pi) P^2)$. -/
theorem frobeniusObj_eq_trace {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    (O : Finpartition (Finset.univ : Finset X)) :
    frobeniusObj P π O = (centeredGibbs π O * (P ^ 2)).trace := by
  have hne : ∀ x, π x ≠ 0 := fun x ↦ (hπ_pos x).ne'
  have hstat := hrev.isStationaryMeasure hP
  have hPi_P : stationaryProj π * P = stationaryProj π :=
    stationaryProj_mul_of_invariant fun y ↦ by
      have hy := congrFun ((isStationaryMeasure_iff P π).mp hstat) y
      simpa [Matrix.vecMul, dotProduct] using hy
  have hGP_Pi : gibbsKernelOfPart π O * P - stationaryProj π = centeredGibbs π O * P := by
    rw [centeredGibbs_def, Matrix.sub_mul, hPi_P]
  have hQ_adj : weightedAdjoint π (centeredGibbs π O) = centeredGibbs π O :=
    (isReversibleMeasure_iff_weightedAdjoint_eq hπ_pos _).mp (isReversibleMeasure_centeredGibbs π O)
  have hP_adj : weightedAdjoint π P = P :=
    (isReversibleMeasure_iff_weightedAdjoint_eq hπ_pos P).mp hrev
  rw [frobeniusObj_def, hGP_Pi, weightedFrobeniusNormSq_def,
    weightedFrobeniusInner_eq_trace_weightedAdjoint_mul,
    weightedAdjoint_mul hne, hP_adj, hQ_adj]
  calc (P * centeredGibbs π O * (centeredGibbs π O * P)).trace
      = (P * (centeredGibbs π O * centeredGibbs π O) * P).trace := by
        simp only [Matrix.mul_assoc]
    _ = (P * (centeredGibbs π O * P)).trace := by
        rw [centeredGibbs_mul_self hπ_pos O hπ, Matrix.mul_assoc]
    _ = ((centeredGibbs π O * P) * P).trace :=
        Matrix.trace_mul_comm P (centeredGibbs π O * P)
    _ = (centeredGibbs π O * (P ^ 2)).trace := by rw [sq, Matrix.mul_assoc]

/-- Cut identity (`eq:F-cut`): $F(\mathcal O) = k - 1 - \mathrm{Ncut}_{P^2}(\mathcal O)$. -/
theorem frobeniusObj_eq_ncut {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    (O : Finpartition (Finset.univ : Finset X)) :
    frobeniusObj P π O = ((O.parts.card : ℝ) - 1) - ncut π (P ^ 2) O := by
  rw [frobeniusObj_eq_trace hP hrev hπ hπ_pos O,
    trace_centeredGibbs_mul_eq_sub_ncut hπ hπ_pos (hP.pow 2).row_sum O, one_mul]

/-! ### 4. Eigenvalues on $\ell^2_0(\pi)$ and the Spectral Relaxation -/

section Eigenvalues

/-- Nondecreasingly ordered eigenvalues $-1 < \lambda_1 \le \cdots \le \lambda_{n-1} < 1$ of
$P$ on $\ell^2_0(\pi)$ (0-indexed over `Fin (Fintype.card X - 1)`). -/
noncomputable def signedEigVal {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    (j : Fin (Fintype.card X - 1)) : ℝ :=
  meanZeroEigenvalues hP hrev hπ_pos
    (Fin.cast (by have := finrank_meanZeroSubmodule hπ; omega) j.rev)

lemma signedEigVal_def {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    (j : Fin (Fintype.card X - 1)) :
    signedEigVal hP hrev hπ hπ_pos j =
      meanZeroEigenvalues hP hrev hπ_pos
        (Fin.cast (by have := finrank_meanZeroSubmodule hπ; omega) j.rev) := by rfl

/-- $\pi$-orthonormal eigenfunctions of $P$ on $\ell^2_0(\pi)$ corresponding to `signedEigVal`. -/
noncomputable def signedEigFun {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    (j : Fin (Fintype.card X - 1)) : X → ℝ :=
  sqrtDiv π (meanZeroEigenvectorBasis hP hrev hπ_pos
    (Fin.cast (by have := finrank_meanZeroSubmodule hπ; omega) j.rev) : EuclideanSpace ℝ X)

lemma signedEigFun_def {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    (j : Fin (Fintype.card X - 1)) :
    signedEigFun hP hrev hπ hπ_pos j =
      sqrtDiv π (meanZeroEigenvectorBasis hP hrev hπ_pos
        (Fin.cast (by have := finrank_meanZeroSubmodule hπ; omega) j.rev) :
          EuclideanSpace ℝ X) := by rfl

lemma monotone_signedEigVal {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) :
    Monotone (signedEigVal hP hrev hπ hπ_pos) := by
  intro i j hij
  exact (isSymmetric_symmetrizedMarkovRestrict hP hrev hπ_pos).eigenvalues_antitone rfl
    (Fin.rev_le_rev.mpr hij)

lemma abs_signedEigVal_le_one {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) (j : Fin (Fintype.card X - 1)) :
    |signedEigVal hP hrev hπ hπ_pos j| ≤ 1 :=
  abs_meanZeroEigenvalues_le_one hP hrev hπ hπ_pos _

lemma abs_signedEigVal_lt_one_of_isPrimitive {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) (hPrim : P.IsPrimitive)
    (j : Fin (Fintype.card X - 1)) :
    |signedEigVal hP hrev hπ hπ_pos j| < 1 :=
  (abs_meanZeroEigenvalues_le_secondEigenvalueAbs hP hrev hπ hπ_pos _).trans_lt
    (secondEigenvalueAbs_lt_one_of_isPrimitive hP hPrim)

lemma signedEigFun_mem_centeredSubspace {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) (j : Fin (Fintype.card X - 1)) :
    signedEigFun hP hrev hπ hπ_pos j ∈ centeredSubspace π := by
  rw [signedEigFun_def, sqrtDiv_mem_centeredSubspace_iff hπ_pos]
  exact (meanZeroEigenvectorBasis hP hrev hπ_pos _).2

lemma l2Inner_signedEigFun {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    (i j : Fin (Fintype.card X - 1)) :
    l2Inner π (signedEigFun hP hrev hπ hπ_pos i) (signedEigFun hP hrev hπ hπ_pos j) =
      if i = j then 1 else 0 := by
  rw [signedEigFun_def, signedEigFun_def, inner_sqrtDiv_eq_l2Inner hπ_pos]
  have hdim : Fintype.card X - 1 = Module.finrank ℝ (meanZeroSubmodule π) := by
    have := finrank_meanZeroSubmodule hπ; omega
  have h := orthonormal_iff_ite.mp (meanZeroEigenvectorBasis hP hrev hπ_pos).orthonormal
    (Fin.cast hdim i.rev) (Fin.cast hdim j.rev)
  have heq : (Fin.cast hdim i.rev = Fin.cast hdim j.rev) ↔ i = j :=
    (Fin.cast_inj hdim).trans Fin.rev_inj
  simpa only [Submodule.coe_inner, heq] using h

lemma mulVec_signedEigFun {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) (j : Fin (Fintype.card X - 1)) :
    P *ᵥ signedEigFun hP hrev hπ hπ_pos j =
      signedEigVal hP hrev hπ hπ_pos j • signedEigFun hP hrev hπ hπ_pos j := by
  let k : Fin (Module.finrank ℝ (meanZeroSubmodule π)) :=
    Fin.cast (by have := finrank_meanZeroSubmodule hπ; omega) j.rev
  let v : EuclideanSpace ℝ X := (meanZeroEigenvectorBasis hP hrev hπ_pos k : EuclideanSpace ℝ X)
  have hmul : symmetrizedMarkov P π *ᵥ v.ofLp = meanZeroEigenvalues hP hrev hπ_pos k • v.ofLp :=
    mulVec_meanZeroEigenvectorBasis hP hrev hπ_pos k
  have hlin : (symmetrizedMarkov P π).toEuclideanLin v =
      meanZeroEigenvalues hP hrev hπ_pos k • v := by
    ext x
    simpa [toLpLin_apply] using congrFun hmul x
  have hs := congrArg (sqrtDiv π) hlin
  rw [sqrtDiv_toEuclideanLin hπ_pos] at hs
  have hscale : sqrtDiv π (meanZeroEigenvalues hP hrev hπ_pos k • v) =
      meanZeroEigenvalues hP hrev hπ_pos k • sqrtDiv π v := by
    ext x; simp only [sqrtDiv_apply, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hscale] at hs
  simpa only [signedEigFun_def, signedEigVal_def, k, v] using hs

/-- Canonical permutation sorting `(signedEigVal)^2` in nondecreasing order. -/
noncomputable def sqSortPerm {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) :
    Equiv.Perm (Fin (Fintype.card X - 1)) :=
  Tuple.sort (fun j ↦ (signedEigVal hP hrev hπ hπ_pos j) ^ 2)

lemma sqSortPerm_def {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) :
    sqSortPerm hP hrev hπ hπ_pos =
      Tuple.sort (fun j ↦ (signedEigVal hP hrev hπ hπ_pos j) ^ 2) := by rfl

/-- Nondecreasingly ordered eigenvalues $0 \le \eta_1 \le \cdots \le \eta_{n-1} < 1$ of $P^2$
on $\ell^2_0(\pi)$. -/
noncomputable def sqEigVal {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    (j : Fin (Fintype.card X - 1)) : ℝ :=
  (signedEigVal hP hrev hπ hπ_pos (sqSortPerm hP hrev hπ hπ_pos j)) ^ 2

lemma sqEigVal_def {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    (j : Fin (Fintype.card X - 1)) :
    sqEigVal hP hrev hπ hπ_pos j =
      (signedEigVal hP hrev hπ hπ_pos (sqSortPerm hP hrev hπ hπ_pos j)) ^ 2 := by rfl

/-- Signed eigenvalue $\xi_j$ of $P$ associated with `sqEigFun j`, satisfying
$\xi_j^2 = \eta_j$. -/
noncomputable def sqEigValSigned {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    (j : Fin (Fintype.card X - 1)) : ℝ :=
  signedEigVal hP hrev hπ hπ_pos (sqSortPerm hP hrev hπ hπ_pos j)

lemma sqEigValSigned_def {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    (j : Fin (Fintype.card X - 1)) :
    sqEigValSigned hP hrev hπ hπ_pos j =
      signedEigVal hP hrev hπ hπ_pos (sqSortPerm hP hrev hπ hπ_pos j) := by rfl

/-- Simultaneous $\pi$-orthonormal eigenfunctions of $P$ and $P^2$ on $\ell^2_0(\pi)$
ordered by nondecreasing `sqEigVal`. -/
noncomputable def sqEigFun {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    (j : Fin (Fintype.card X - 1)) : X → ℝ :=
  signedEigFun hP hrev hπ hπ_pos (sqSortPerm hP hrev hπ hπ_pos j)

lemma sqEigFun_def {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    (j : Fin (Fintype.card X - 1)) :
    sqEigFun hP hrev hπ hπ_pos j =
      signedEigFun hP hrev hπ hπ_pos (sqSortPerm hP hrev hπ hπ_pos j) := by rfl

lemma sqEigVal_eq_sq_signed {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) (j : Fin (Fintype.card X - 1)) :
    sqEigVal hP hrev hπ hπ_pos j = (sqEigValSigned hP hrev hπ hπ_pos j) ^ 2 := by
  rw [sqEigVal_def, sqEigValSigned_def]

lemma monotone_sqEigVal {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) :
    Monotone (sqEigVal hP hrev hπ hπ_pos) :=
  Tuple.monotone_sort (fun j ↦ (signedEigVal hP hrev hπ hπ_pos j) ^ 2)

lemma sqEigVal_nonneg {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) (j : Fin (Fintype.card X - 1)) :
    0 ≤ sqEigVal hP hrev hπ hπ_pos j := by
  rw [sqEigVal_eq_sq_signed]
  exact sq_nonneg _

lemma sqEigVal_le_one {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) (j : Fin (Fintype.card X - 1)) :
    sqEigVal hP hrev hπ hπ_pos j ≤ 1 := by
  have h := abs_signedEigVal_le_one hP hrev hπ hπ_pos (sqSortPerm hP hrev hπ hπ_pos j)
  rw [← sqEigValSigned_def] at h
  rw [sqEigVal_eq_sq_signed, ← sq_abs]
  nlinarith [abs_nonneg (sqEigValSigned hP hrev hπ hπ_pos j)]

lemma sqEigVal_lt_one_of_isPrimitive {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) (hPrim : P.IsPrimitive)
    (j : Fin (Fintype.card X - 1)) :
    sqEigVal hP hrev hπ hπ_pos j < 1 := by
  have h := abs_signedEigVal_lt_one_of_isPrimitive hP hrev hπ hπ_pos hPrim
    (sqSortPerm hP hrev hπ hπ_pos j)
  rw [← sqEigValSigned_def] at h
  rw [sqEigVal_eq_sq_signed, ← sq_abs]
  nlinarith [abs_nonneg (sqEigValSigned hP hrev hπ hπ_pos j)]

lemma sqEigFun_mem_centeredSubspace {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) (j : Fin (Fintype.card X - 1)) :
    sqEigFun hP hrev hπ hπ_pos j ∈ centeredSubspace π := by
  rw [sqEigFun_def]
  exact signedEigFun_mem_centeredSubspace hP hrev hπ hπ_pos _

lemma l2Inner_sqEigFun {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    (i j : Fin (Fintype.card X - 1)) :
    l2Inner π (sqEigFun hP hrev hπ hπ_pos i) (sqEigFun hP hrev hπ hπ_pos j) =
      if i = j then 1 else 0 := by
  rw [sqEigFun_def, sqEigFun_def]
  simpa only [Equiv.apply_eq_iff_eq] using
    l2Inner_signedEigFun hP hrev hπ hπ_pos
      (sqSortPerm hP hrev hπ hπ_pos i) (sqSortPerm hP hrev hπ hπ_pos j)

lemma mulVec_sqEigFun {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) (j : Fin (Fintype.card X - 1)) :
    P *ᵥ sqEigFun hP hrev hπ hπ_pos j =
      sqEigValSigned hP hrev hπ hπ_pos j • sqEigFun hP hrev hπ hπ_pos j := by
  rw [sqEigFun_def, sqEigValSigned_def]
  exact mulVec_signedEigFun hP hrev hπ hπ_pos _

lemma sq_mulVec_sqEigFun {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) (j : Fin (Fintype.card X - 1)) :
    (P ^ 2) *ᵥ sqEigFun hP hrev hπ hπ_pos j =
      sqEigVal hP hrev hπ hπ_pos j • sqEigFun hP hrev hπ hπ_pos j := by
  rw [sq, ← Matrix.mulVec_mulVec, mulVec_sqEigFun hP hrev hπ hπ_pos j,
    Matrix.mulVec_smul, mulVec_sqEigFun hP hrev hπ hπ_pos j, smul_smul,
    ← sq, ← sqEigVal_eq_sq_signed]

omit [DecidableEq X] in
/-- Predicate asserting that `u` is a $\pi$-orthonormal eigenbasis of `B` on $\ell^2_0(\pi)$
with eigenvalue list `μ`. -/
def IsEigenbasisFor (B : Matrix X X ℝ) (π : X → ℝ)
    (μ : Fin (Fintype.card X - 1) → ℝ)
    (u : Fin (Fintype.card X - 1) → X → ℝ) : Prop :=
  (∀ j, u j ∈ centeredSubspace π) ∧
    (∀ i j, l2Inner π (u i) (u j) = if i = j then 1 else 0) ∧
    (∀ j, B *ᵥ u j = μ j • u j)

omit [DecidableEq X] in
lemma isEigenbasisFor_def (B : Matrix X X ℝ) (π : X → ℝ)
    (μ : Fin (Fintype.card X - 1) → ℝ)
    (u : Fin (Fintype.card X - 1) → X → ℝ) :
    IsEigenbasisFor B π μ u =
      ((∀ j, u j ∈ centeredSubspace π) ∧
        (∀ i j, l2Inner π (u i) (u j) = if i = j then 1 else 0) ∧
        (∀ j, B *ᵥ u j = μ j • u j)) := by rfl

lemma isEigenbasisFor_signedEigFun {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) :
    IsEigenbasisFor P π (signedEigVal hP hrev hπ hπ_pos)
      (signedEigFun hP hrev hπ hπ_pos) := by
  rw [isEigenbasisFor_def]
  exact ⟨signedEigFun_mem_centeredSubspace hP hrev hπ hπ_pos,
    l2Inner_signedEigFun hP hrev hπ hπ_pos,
    mulVec_signedEigFun hP hrev hπ hπ_pos⟩

lemma isEigenbasisFor_sqEigFun {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) :
    IsEigenbasisFor (P ^ 2) π (sqEigVal hP hrev hπ hπ_pos)
      (sqEigFun hP hrev hπ hπ_pos) := by
  rw [isEigenbasisFor_def]
  exact ⟨sqEigFun_mem_centeredSubspace hP hrev hπ hπ_pos,
    l2Inner_sqEigFun hP hrev hπ hπ_pos,
    sq_mulVec_sqEigFun hP hrev hπ hπ_pos⟩

omit [DecidableEq X] in
lemma orthonormal_sqrtMul_of_isEigenbasisFor {B : Matrix X X ℝ} {π : X → ℝ}
    (hπ_pos : ∀ x, 0 < π x) {μ : Fin (Fintype.card X - 1) → ℝ}
    {u : Fin (Fintype.card X - 1) → X → ℝ}
    (hu : IsEigenbasisFor B π μ u) :
    Orthonormal ℝ (fun j ↦ (⟨sqrtMul π (u j),
      (sqrtMul_mem_meanZeroSubmodule_iff (fun x ↦ (hπ_pos x).le) (u j)).mpr
        (((isEigenbasisFor_def B π μ u).mp hu).1 j)⟩ : meanZeroSubmodule π)) := by
  rw [orthonormal_iff_ite]
  intro i j
  change ⟪sqrtMul π (u i), sqrtMul π (u j)⟫ = if i = j then 1 else 0
  rw [inner_sqrtMul_eq_l2Inner (fun x ↦ (hπ_pos x).le)]
  exact ((isEigenbasisFor_def B π μ u).mp hu).2.1 i j

omit [DecidableEq X] in
/-- Orthonormal basis of `meanZeroSubmodule π` induced by a $\pi$-orthonormal eigenbasis `u`. -/
noncomputable def eigenOrthonormalBasis {B : Matrix X X ℝ} {π : X → ℝ}
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {μ : Fin (Fintype.card X - 1) → ℝ} {u : Fin (Fintype.card X - 1) → X → ℝ}
    (hu : IsEigenbasisFor B π μ u) :
    OrthonormalBasis (Fin (Fintype.card X - 1)) ℝ (meanZeroSubmodule π) :=
  OrthonormalBasis.mk (orthonormal_sqrtMul_of_isEigenbasisFor hπ_pos hu)
    (Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card
        (orthonormal_sqrtMul_of_isEigenbasisFor hπ_pos hu).linearIndependent,
        Fintype.card_fin]
      have := finrank_meanZeroSubmodule hπ; omega)).ge

omit [DecidableEq X] in
lemma eigenOrthonormalBasis_apply {B : Matrix X X ℝ} {π : X → ℝ}
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {μ : Fin (Fintype.card X - 1) → ℝ} {u : Fin (Fintype.card X - 1) → X → ℝ}
    (hu : IsEigenbasisFor B π μ u) (j : Fin (Fintype.card X - 1)) :
    (eigenOrthonormalBasis hπ hπ_pos hu j : EuclideanSpace ℝ X) = sqrtMul π (u j) := by
  have hcoe := congrFun (OrthonormalBasis.coe_mk
    (orthonormal_sqrtMul_of_isEigenbasisFor hπ_pos hu)
    (Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card
        (orthonormal_sqrtMul_of_isEigenbasisFor hπ_pos hu).linearIndependent,
        Fintype.card_fin]
      have := finrank_meanZeroSubmodule hπ; omega)).ge) j
  exact congrArg (fun v : meanZeroSubmodule π ↦ (v : EuclideanSpace ℝ X)) hcoe

omit [DecidableEq X] in
lemma l2Inner_eq_sum_eigenbasis {B : Matrix X X ℝ} {π : X → ℝ}
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {μ : Fin (Fintype.card X - 1) → ℝ} {u : Fin (Fintype.card X - 1) → X → ℝ}
    (hu : IsEigenbasisFor B π μ u) {f g : X → ℝ}
    (hf : f ∈ centeredSubspace π) (hg : g ∈ centeredSubspace π) :
    l2Inner π f g = ∑ j : Fin (Fintype.card X - 1), l2Inner π f (u j) * l2Inner π g (u j) := by
  let b := eigenOrthonormalBasis hπ hπ_pos hu
  let vf : meanZeroSubmodule π :=
    ⟨sqrtMul π f, (sqrtMul_mem_meanZeroSubmodule_iff (fun x ↦ (hπ_pos x).le) f).mpr hf⟩
  let vg : meanZeroSubmodule π :=
    ⟨sqrtMul π g, (sqrtMul_mem_meanZeroSubmodule_iff (fun x ↦ (hπ_pos x).le) g).mpr hg⟩
  have hre := b.sum_inner_mul_inner vf vg
  rw [← inner_sqrtMul_eq_l2Inner (fun x ↦ (hπ_pos x).le) f g]
  change ⟪(vf : EuclideanSpace ℝ X), (vg : EuclideanSpace ℝ X)⟫ = _
  rw [show ⟪(vf : EuclideanSpace ℝ X), (vg : EuclideanSpace ℝ X)⟫ = ⟪vf, vg⟫ from rfl, ← hre]
  refine sum_congr rfl fun j _ ↦ ?_
  have h1 : ⟪vf, b j⟫ = l2Inner π f (u j) := by
    change ⟪sqrtMul π f, (b j : EuclideanSpace ℝ X)⟫ = _
    rw [eigenOrthonormalBasis_apply hπ hπ_pos hu j,
      inner_sqrtMul_eq_l2Inner (fun x ↦ (hπ_pos x).le)]
  have h2 : ⟪b j, vg⟫ = l2Inner π g (u j) := by
    change ⟪(b j : EuclideanSpace ℝ X), sqrtMul π g⟫ = _
    rw [eigenOrthonormalBasis_apply hπ hπ_pos hu j, real_inner_comm,
      inner_sqrtMul_eq_l2Inner (fun x ↦ (hπ_pos x).le)]
  rw [h1, h2]

omit [DecidableEq X] in
lemma centeredSubspace_eq_sum_eigenbasis {B : Matrix X X ℝ} {π : X → ℝ}
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {μ : Fin (Fintype.card X - 1) → ℝ} {u : Fin (Fintype.card X - 1) → X → ℝ}
    (hu : IsEigenbasisFor B π μ u) {f : X → ℝ} (hf : f ∈ centeredSubspace π) :
    f = ∑ j : Fin (Fintype.card X - 1), l2Inner π f (u j) • u j := by
  let b := eigenOrthonormalBasis hπ hπ_pos hu
  let vf : meanZeroSubmodule π :=
    ⟨sqrtMul π f, (sqrtMul_mem_meanZeroSubmodule_iff (fun x ↦ (hπ_pos x).le) f).mpr hf⟩
  have hrepr := b.sum_repr' vf
  have hcoe : (∑ j, ⟪b j, vf⟫ • (b j : EuclideanSpace ℝ X)) = sqrtMul π f := by
    have := congrArg (fun w : meanZeroSubmodule π ↦ (w : EuclideanSpace ℝ X)) hrepr
    simpa [Submodule.coe_sum, Submodule.coe_smul] using this
  have hmul : sqrtMul π (∑ j, l2Inner π f (u j) • u j) = sqrtMul π f := by
    calc sqrtMul π (∑ j, l2Inner π f (u j) • u j)
        = sqrtMulLin π (∑ j, l2Inner π f (u j) • u j) := rfl
      _ = ∑ j, l2Inner π f (u j) • sqrtMul π (u j) := by
          simp only [map_sum, map_smul, sqrtMulLin_apply]
      _ = ∑ j, ⟪b j, vf⟫ • (b j : EuclideanSpace ℝ X) := by
          refine sum_congr rfl fun j _ ↦ ?_
          have h1 : ⟪b j, vf⟫ = l2Inner π f (u j) := by
            change ⟪(b j : EuclideanSpace ℝ X), sqrtMul π f⟫ = _
            rw [eigenOrthonormalBasis_apply hπ hπ_pos hu j, real_inner_comm,
              inner_sqrtMul_eq_l2Inner (fun x ↦ (hπ_pos x).le)]
          rw [h1, eigenOrthonormalBasis_apply hπ hπ_pos hu j]
      _ = sqrtMul π f := hcoe
  simpa [sqrtDiv_sqrtMul hπ_pos] using congrArg (sqrtDiv π) hmul.symm

omit [DecidableEq X] in
lemma mulVec_eq_sum_eigenbasis {B : Matrix X X ℝ} {π : X → ℝ}
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {μ : Fin (Fintype.card X - 1) → ℝ} {u : Fin (Fintype.card X - 1) → X → ℝ}
    (hu : IsEigenbasisFor B π μ u) {f : X → ℝ} (hf : f ∈ centeredSubspace π) :
    B *ᵥ f = ∑ j : Fin (Fintype.card X - 1), (μ j * l2Inner π f (u j)) • u j := by
  have hmu := ((isEigenbasisFor_def B π μ u).mp hu).2.2
  conv_lhs => rw [centeredSubspace_eq_sum_eigenbasis hπ hπ_pos hu hf]
  rw [Matrix.mulVec_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mulVec_smul, hmu j, smul_smul, mul_comm (l2Inner π f (u j)) (μ j)]

omit [DecidableEq X] in
lemma mulVec_mem_centeredSubspace_of_isEigenbasisFor {B : Matrix X X ℝ} {π : X → ℝ}
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {μ : Fin (Fintype.card X - 1) → ℝ} {u : Fin (Fintype.card X - 1) → X → ℝ}
    (hu : IsEigenbasisFor B π μ u) {f : X → ℝ} (hf : f ∈ centeredSubspace π) :
    B *ᵥ f ∈ centeredSubspace π := by
  rw [mulVec_eq_sum_eigenbasis hπ hπ_pos hu hf]
  exact Submodule.sum_mem _ fun j _ ↦
    (centeredSubspace π).smul_mem _ (((isEigenbasisFor_def B π μ u).mp hu).1 j)

omit [DecidableEq X] in
lemma l2Inner_mulVec_eq_sum_eigenbasis {B : Matrix X X ℝ} {π : X → ℝ}
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {μ : Fin (Fintype.card X - 1) → ℝ} {u : Fin (Fintype.card X - 1) → X → ℝ}
    (hu : IsEigenbasisFor B π μ u) {f g : X → ℝ}
    (hf : f ∈ centeredSubspace π) (hg : g ∈ centeredSubspace π) :
    l2Inner π f (B *ᵥ g) =
      ∑ j : Fin (Fintype.card X - 1), μ j * (l2Inner π f (u j) * l2Inner π g (u j)) := by
  have hB_cent := mulVec_mem_centeredSubspace_of_isEigenbasisFor hπ hπ_pos hu hg
  rw [l2Inner_eq_sum_eigenbasis hπ hπ_pos hu hf hB_cent]
  refine sum_congr rfl fun j _ ↦ ?_
  have hinner : l2Inner π (B *ᵥ g) (u j) = μ j * l2Inner π g (u j) := by
    rw [mulVec_eq_sum_eigenbasis hπ hπ_pos hu hg, l2Inner_sum_smul_left]
    have hortho := ((isEigenbasisFor_def B π μ u).mp hu).2.1
    simp only [hortho, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
  rw [hinner, mul_left_comm]

omit [DecidableEq X] in
lemma l2Inner_self_mulVec_eq_sum_eigenbasis {B : Matrix X X ℝ} {π : X → ℝ}
    (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {μ : Fin (Fintype.card X - 1) → ℝ} {u : Fin (Fintype.card X - 1) → X → ℝ}
    (hu : IsEigenbasisFor B π μ u) {f : X → ℝ} (hf : f ∈ centeredSubspace π) :
    l2Inner π f (B *ᵥ f) =
      ∑ j : Fin (Fintype.card X - 1), μ j * (l2Inner π f (u j)) ^ 2 := by
  rw [l2Inner_mulVec_eq_sum_eigenbasis hπ hπ_pos hu hf hf]
  refine sum_congr rfl fun j _ ↦ by ring

end Eigenvalues

end PartitionAndFrobenius

end Papers.arxiv_2608_21466


