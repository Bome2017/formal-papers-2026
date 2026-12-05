module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. G. Patel, "A Class of algebras admitting
   infinitely many norm topologies", arXiv:2602.16404, https://arxiv.org/abs/2602.16404v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Normed.Unbundled.AlgebraNorm

import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Non-Unital Algebra Norms, Square Subalgebras, and Perturbed Norms

This module formalizes the foundational algebra-norm infrastructure, square subalgebra,
discontinuous square annihilation property (DSAP), and linear-functional norm perturbations from
J. G. Patel, *A Class of algebras admitting infinitely many norm topologies* (`arXiv:2602.16404v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_16404.squareSubmodule` and `Papers.arxiv_2602_16404.squareSubalgebra`:
  the span $\mathcal{A}^2 = \mathrm{span}\{ab : a, b \in \mathcal{A}\}$ as a submodule and as a
  non-unital subalgebra.
* `Papers.arxiv_2602_16404.NonUnitalAlgebraNorm`: bundled submultiplicative norms on not
  necessarily unital algebras over a seminormed commutative ring, extending `RingNorm` and
  `Seminorm`, together with `NonUnitalAlgebraNorm.ofNormedSpace`,
  `NonUnitalAlgebraNorm.equivAlgebraNorm`, `NonUnitalAlgebraNorm.max`,
  `NonUnitalAlgebraNorm.finsetSup`, induced metric/uniform/topological structures, and
  `NonUnitalAlgebraNorm.IsComplete`.
* `Papers.arxiv_2602_16404.NonUnitalAlgebraNorm.Dominates`,
  `Papers.arxiv_2602_16404.NonUnitalAlgebraNorm.SameTopology`, and
  `Papers.arxiv_2602_16404.AlgebraNormClass`: norm dominance, topological equivalence of algebra
  norms, equivalence with mutual dominance over nontrivially normed fields, invariance of
  completeness under topological equivalence, and the quotient type of equivalence classes of
  algebra norms.
* `Papers.arxiv_2602_16404.HasDSAP`: the discontinuous square annihilation property for complex
  normed algebras.
* `Papers.arxiv_2602_16404.perturbedAlgebraNorm` and
  `Papers.arxiv_2602_16404.continuous_iff_sameTopology_perturbedAlgebraNorm`: the perturbed
  algebra norm $p(a) = \|a\| + |\varphi(a)|$ associated to a linear functional annihilating
  $\mathcal{A}^2$, and the equivalence between continuity of $\varphi$ and topological equivalence
  of $p$ with $\|\cdot\|$.

## Source correspondence

* Section 1 (preliminaries on $\mathcal{A}^2$, submultiplicative algebra norms, and topological
  equivalence of norms): `squareSubmodule`, `squareSubalgebra`, `NonUnitalAlgebraNorm`,
  `NonUnitalAlgebraNorm.Dominates`, `NonUnitalAlgebraNorm.SameTopology`, `AlgebraNormClass`.
* Section 2, Definition 2.1: `HasDSAP`, `not_hasDSAP_of_squareSubmodule_eq_top`.
* Section 2, Lemma 2.3(1): `perturbedAlgebraNorm`, `perturbedAlgebraNorm_apply`.
* Section 2, Lemma 2.3(2): `continuous_iff_sameTopology_perturbedAlgebraNorm`.

## Formalization Notes

None in the scope of this module; see `README.md#formalization-notes`.
-/

public section

open Filter Set
open scoped Topology Uniformity NNReal

namespace Papers.arxiv_2602_16404

/-! ### Square submodule and square subalgebra -/

section SquareSubmodule

variable (R A : Type*) [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]

/-- The square submodule $\mathcal{A}^2 = \mathrm{span}_R \{a b : a, b \in \mathcal{A}\}$ generated
by all pairwise products in a non-unital algebra. -/
def squareSubmodule : Submodule R A :=
  Submodule.span R {x : A | ∃ a b : A, a * b = x}

theorem squareSubmodule_def :
    squareSubmodule R A = Submodule.span R {x : A | ∃ a b : A, a * b = x} := by
  rfl

variable {R A}

/-- Every product of two elements in `A` belongs to `squareSubmodule R A`. -/
theorem mul_mem_squareSubmodule (a b : A) : a * b ∈ squareSubmodule R A :=
  Submodule.subset_span ⟨a, b, rfl⟩

/-- A submodule contains `squareSubmodule R A` if and only if it contains all products `a * b`. -/
@[simp, grind =]
theorem squareSubmodule_le_iff {M : Submodule R A} :
    squareSubmodule R A ≤ M ↔ ∀ a b : A, a * b ∈ M := by
  rw [squareSubmodule_def, Submodule.span_le]
  constructor
  · intro h a b
    exact h ⟨a, b, rfl⟩
  · rintro h _ ⟨a, b, rfl⟩
    exact h a b

/-- A linear map annihilates `squareSubmodule R A` if and only if it vanishes on every product
`a * b`. -/
@[grind =]
theorem squareSubmodule_le_ker_iff {M : Type*} [AddCommMonoid M] [Module R M] {φ : A →ₗ[R] M} :
    squareSubmodule R A ≤ LinearMap.ker φ ↔ ∀ a b : A, φ (a * b) = 0 := by
  simp only [squareSubmodule_le_iff, LinearMap.mem_ker]

end SquareSubmodule

section SquareSubalgebra

/-- Left multiplication by any element of `A` preserves `squareSubmodule R A`. -/
theorem mul_left_mem_squareSubmodule {R A : Type*} [CommSemiring R] [NonUnitalSemiring A]
    [Module R A] [SMulCommClass R A A] {y : A} (a : A) (hy : y ∈ squareSubmodule R A) :
    a * y ∈ squareSubmodule R A := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨b, c, rfl⟩
    rw [← mul_assoc]
    exact mul_mem_squareSubmodule (a * b) c
  | zero =>
    rw [mul_zero]
    exact Submodule.zero_mem _
  | add x z _ _ hx hz =>
    rw [mul_add]
    exact Submodule.add_mem _ hx hz
  | smul r x _ hx =>
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ r hx

/-- Right multiplication by any element of `A` preserves `squareSubmodule R A`. -/
theorem mul_right_mem_squareSubmodule {R A : Type*} [CommSemiring R] [NonUnitalSemiring A]
    [Module R A] [IsScalarTower R A A] {y : A} (hy : y ∈ squareSubmodule R A) (a : A) :
    y * a ∈ squareSubmodule R A := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨b, c, rfl⟩
    rw [mul_assoc]
    exact mul_mem_squareSubmodule b (c * a)
  | zero =>
    rw [zero_mul]
    exact Submodule.zero_mem _
  | add x z _ _ hx hz =>
    rw [add_mul]
    exact Submodule.add_mem _ hx hz
  | smul r x _ hx =>
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ r hx

/-- The square $\mathcal{A}^2 = \mathrm{span}_R \{a b : a, b \in \mathcal{A}\}$ as a non-unital
subalgebra of `A`. -/
def squareSubalgebra (R A : Type*) [CommSemiring R] [NonUnitalSemiring A] [Module R A]
    [IsScalarTower R A A] : NonUnitalSubalgebra R A where
  carrier := squareSubmodule R A
  add_mem' hx hy := (squareSubmodule R A).add_mem hx hy
  zero_mem' := (squareSubmodule R A).zero_mem
  mul_mem' hx _ := mul_right_mem_squareSubmodule hx _
  smul_mem' r _ hx := (squareSubmodule R A).smul_mem r hx

section SquareSubalgebraAPI

variable {R A : Type*} [CommSemiring R] [NonUnitalSemiring A] [Module R A]
  [IsScalarTower R A A]

@[simp, grind =]
theorem mem_squareSubalgebra_iff {x : A} :
    x ∈ squareSubalgebra R A ↔ x ∈ squareSubmodule R A := by
  rfl

@[simp]
theorem coe_squareSubalgebra :
    (squareSubalgebra R A : Set A) = (squareSubmodule R A : Set A) := by
  rfl

@[simp]
theorem toSubmodule_squareSubalgebra :
    NonUnitalSubalgebra.toSubmodule (squareSubalgebra R A) = squareSubmodule R A := by
  rfl

end SquareSubalgebraAPI

end SquareSubalgebra

/-! ### Bundled non-unital algebra norms -/

/-- A submultiplicative algebra norm on a not necessarily unital `𝕜`-algebra `A`, extending both
`RingNorm A` and `Seminorm 𝕜 A`. -/
structure NonUnitalAlgebraNorm (𝕜 : Type*) [SeminormedCommRing 𝕜]
    (A : Type*) [NonUnitalRing A] [Module 𝕜 A] extends RingNorm A, Seminorm 𝕜 A

attribute [nolint docBlame] NonUnitalAlgebraNorm.toRingNorm NonUnitalAlgebraNorm.toSeminorm

namespace NonUnitalAlgebraNorm

section Basic

variable {𝕜 A : Type*} [SeminormedCommRing 𝕜] [NonUnitalRing A] [Module 𝕜 A]

@[macro_inline]
instance instFunLike : FunLike (NonUnitalAlgebraNorm 𝕜 A) A ℝ where
  coe f := f.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr
    ext a
    exact congr_fun h a

instance instRingNormClass : RingNormClass (NonUnitalAlgebraNorm 𝕜 A) A ℝ where
  map_zero f := f.map_zero'
  map_add_le_add f := f.add_le'
  map_mul_le_mul f := f.mul_le'
  map_neg_eq_map f := f.neg'
  eq_zero_of_map_eq_zero f := f.eq_zero_of_map_eq_zero' _

instance instAddGroupNormClass : AddGroupNormClass (NonUnitalAlgebraNorm 𝕜 A) A ℝ :=
  inferInstance

instance instSeminormClass : SeminormClass (NonUnitalAlgebraNorm 𝕜 A) 𝕜 A where
  map_zero f := f.map_zero'
  map_add_le_add f := f.add_le'
  map_neg_eq_map f := f.neg'
  map_smul_eq_mul f := f.smul'

@[simp]
theorem toRingNorm_apply (p : NonUnitalAlgebraNorm 𝕜 A) (a : A) :
    p.toRingNorm a = p a := by
  rfl

@[simp]
theorem toSeminorm_apply (p : NonUnitalAlgebraNorm 𝕜 A) (a : A) :
    p.toSeminorm a = p a := by
  rfl

@[simp]
theorem coe_toSeminorm (p : NonUnitalAlgebraNorm 𝕜 A) :
    (p.toSeminorm : A → ℝ) = p := by
  rfl

@[simp]
theorem coe_toRingNorm (p : NonUnitalAlgebraNorm 𝕜 A) :
    (p.toRingNorm : A → ℝ) = p := by
  rfl

@[ext]
theorem ext {p q : NonUnitalAlgebraNorm 𝕜 A} (h : ∀ a : A, p a = q a) : p = q :=
  DFunLike.ext p q h

@[simp]
theorem map_zero (p : NonUnitalAlgebraNorm 𝕜 A) : p 0 = 0 :=
  ZeroHomClass.map_zero p

theorem apply_nonneg (p : NonUnitalAlgebraNorm 𝕜 A) (a : A) : 0 ≤ p a :=
  NonnegHomClass.apply_nonneg p a

theorem map_add_le_add (p : NonUnitalAlgebraNorm 𝕜 A) (a b : A) :
    p (a + b) ≤ p a + p b :=
  SubadditiveHomClass.map_add_le_add p a b

theorem map_neg_eq_map (p : NonUnitalAlgebraNorm 𝕜 A) (a : A) :
    p (-a) = p a :=
  AddGroupSeminormClass.map_neg_eq_map p a

theorem map_sub_le_add (p : NonUnitalAlgebraNorm 𝕜 A) (a b : A) :
    p (a - b) ≤ p a + p b := by
  rw [sub_eq_add_neg, ← p.map_neg_eq_map b]
  exact p.map_add_le_add a (-b)

@[simp]
theorem map_smul_eq_mul (p : NonUnitalAlgebraNorm 𝕜 A) (c : 𝕜) (a : A) :
    p (c • a) = ‖c‖ * p a :=
  SeminormClass.map_smul_eq_mul p c a

theorem map_mul_le_mul (p : NonUnitalAlgebraNorm 𝕜 A) (a b : A) :
    p (a * b) ≤ p a * p b :=
  SubmultiplicativeHomClass.map_mul_le_mul p a b

theorem eq_zero_of_map_eq_zero (p : NonUnitalAlgebraNorm 𝕜 A) {a : A}
    (ha : p a = 0) : a = 0 :=
  AddGroupNormClass.eq_zero_of_map_eq_zero p ha

@[simp, grind =]
theorem apply_eq_zero_iff (p : NonUnitalAlgebraNorm 𝕜 A) {a : A} :
    p a = 0 ↔ a = 0 :=
  ⟨p.eq_zero_of_map_eq_zero, fun h ↦ h ▸ p.map_zero⟩

@[simp, grind =]
theorem apply_pos_iff (p : NonUnitalAlgebraNorm 𝕜 A) {a : A} :
    0 < p a ↔ a ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (p.apply_nonneg a), ne_comm, ne_eq, p.apply_eq_zero_iff]

end Basic

section ConstructorsAndEquiv

/-- The ambient norm of a normed algebra packaged as a `NonUnitalAlgebraNorm`. -/
def ofNormedSpace (𝕜 A : Type*) [NormedField 𝕜] [NonUnitalNormedRing A] [NormedSpace 𝕜 A] :
    NonUnitalAlgebraNorm 𝕜 A where
  toFun := norm
  map_zero' := norm_zero
  add_le' := norm_add_le
  neg' := norm_neg
  mul_le' := norm_mul_le
  eq_zero_of_map_eq_zero' _ := norm_eq_zero.mp
  smul' := norm_smul

@[simp, grind =]
theorem ofNormedSpace_apply {𝕜 A : Type*} [NormedField 𝕜] [NonUnitalNormedRing A]
    [NormedSpace 𝕜 A] (a : A) :
    ofNormedSpace 𝕜 A a = ‖a‖ := by
  rfl

@[simp]
theorem toSeminorm_ofNormedSpace (𝕜 A : Type*) [NormedField 𝕜] [NonUnitalNormedRing A]
    [NormedSpace 𝕜 A] :
    (ofNormedSpace 𝕜 A).toSeminorm = normSeminorm 𝕜 A := by
  ext a
  simp

/-- On a unital `𝕜`-algebra `A`, `NonUnitalAlgebraNorm 𝕜 A` is canonically equivalent to Mathlib's
`AlgebraNorm 𝕜 A`. -/
def equivAlgebraNorm (𝕜 A : Type*) [SeminormedCommRing 𝕜] [Ring A] [Algebra 𝕜 A] :
    NonUnitalAlgebraNorm 𝕜 A ≃ AlgebraNorm 𝕜 A where
  toFun p :=
    { toRingNorm := p.toRingNorm
      smul' := p.smul' }
  invFun q :=
    { toRingNorm := q.toRingNorm
      smul' := q.smul' }
  left_inv p := by ext; rfl
  right_inv q := by ext; rfl

@[simp, grind =]
theorem equivAlgebraNorm_apply {𝕜 A : Type*} [SeminormedCommRing 𝕜] [Ring A] [Algebra 𝕜 A]
    (p : NonUnitalAlgebraNorm 𝕜 A) (a : A) :
    equivAlgebraNorm 𝕜 A p a = p a := by
  rfl

@[simp, grind =]
theorem equivAlgebraNorm_symm_apply {𝕜 A : Type*} [SeminormedCommRing 𝕜] [Ring A] [Algebra 𝕜 A]
    (q : AlgebraNorm 𝕜 A) (a : A) :
    (equivAlgebraNorm 𝕜 A).symm q a = q a := by
  rfl

end ConstructorsAndEquiv

/-! ### Induced metric, uniform, topological, and completeness structures -/

section InducedStructures

section General

variable {𝕜 A : Type*} [SeminormedCommRing 𝕜] [NonUnitalRing A] [Module 𝕜 A]

/-- The `NormedAddCommGroup` structure on `A` induced by a `NonUnitalAlgebraNorm`. -/
@[instance_reducible]
def toNormedAddCommGroup (p : NonUnitalAlgebraNorm 𝕜 A) : NormedAddCommGroup A :=
  p.toAddGroupNorm.toNormedAddCommGroup

/-- The `NonUnitalNormedRing` structure on `A` induced by a `NonUnitalAlgebraNorm`. -/
@[instance_reducible]
def toNonUnitalNormedRing (p : NonUnitalAlgebraNorm 𝕜 A) : NonUnitalNormedRing A where
  __ := ‹NonUnitalRing A›
  __ := p.toNormedAddCommGroup
  norm_mul_le a b := p.map_mul_le_mul a b

/-- The `MetricSpace` structure on `A` induced by a `NonUnitalAlgebraNorm`. -/
@[instance_reducible]
def toMetricSpace (p : NonUnitalAlgebraNorm 𝕜 A) : MetricSpace A :=
  p.toNormedAddCommGroup.toMetricSpace

/-- The `UniformSpace` structure on `A` induced by a `NonUnitalAlgebraNorm`. -/
@[instance_reducible]
def toUniformSpace (p : NonUnitalAlgebraNorm 𝕜 A) : UniformSpace A :=
  p.toMetricSpace.toUniformSpace

/-- The `TopologicalSpace` structure on `A` induced by a `NonUnitalAlgebraNorm`. -/
@[instance_reducible]
def toTopologicalSpace (p : NonUnitalAlgebraNorm 𝕜 A) : TopologicalSpace A :=
  p.toUniformSpace.toTopologicalSpace

/-- A `NonUnitalAlgebraNorm` is complete if `A` is complete with respect to its induced uniform
structure. -/
def IsComplete (p : NonUnitalAlgebraNorm 𝕜 A) : Prop :=
  @CompleteSpace A p.toUniformSpace

theorem isComplete_def (p : NonUnitalAlgebraNorm 𝕜 A) :
    p.IsComplete ↔ @CompleteSpace A p.toUniformSpace := by
  rfl

private theorem nhds_toTopologicalSpace_hasBasis (p : NonUnitalAlgebraNorm 𝕜 A) (x : A) :
    (@nhds A p.toTopologicalSpace x).HasBasis (fun ε : ℝ ↦ 0 < ε)
      (fun ε : ℝ ↦ {y : A | p (y - x) < ε}) := by
  let _ : NormedAddCommGroup A := p.toNormedAddCommGroup
  have hball : Metric.ball x = fun ε : ℝ ↦ {y : A | p (y - x) < ε} := by
    ext ε y; change dist y x < ε ↔ p (y - x) < ε; rw [dist_eq_norm]; rfl
  change (𝓝 x).HasBasis (fun ε : ℝ ↦ 0 < ε) (fun ε : ℝ ↦ {y : A | p (y - x) < ε})
  rw [← hball]; exact Metric.nhds_basis_ball

private theorem uniformity_toUniformSpace_hasBasis (p : NonUnitalAlgebraNorm 𝕜 A) :
    (@uniformity A p.toUniformSpace).HasBasis (fun ε : ℝ ↦ 0 < ε)
      (fun ε : ℝ ↦ {xy : A × A | p (xy.1 - xy.2) < ε}) := by
  let _ : NormedAddCommGroup A := p.toNormedAddCommGroup
  have hnorm : ∀ z : A, ‖z‖ = p z := fun _ ↦ rfl
  have hent : ∀ ε : ℝ, {xy : A × A | dist xy.1 xy.2 < ε} = {xy : A × A | p (xy.1 - xy.2) < ε} := by
    intro ε; ext xy; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, dist_eq_norm, hnorm]
  change (𝓤 A).HasBasis (fun ε : ℝ ↦ 0 < ε) (fun ε : ℝ ↦ {xy : A × A | p (xy.1 - xy.2) < ε})
  simpa only [hent] using Metric.uniformity_basis_dist (α := A)

/-- Sequential Cauchy characterization of completeness for a `NonUnitalAlgebraNorm`. -/
theorem isComplete_iff_seq (p : NonUnitalAlgebraNorm 𝕜 A) :
    p.IsComplete ↔
      ∀ u : ℕ → A,
        (∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, p (u m - u n) < ε) →
        ∃ x : A, Tendsto (fun n ↦ p (u n - x)) atTop (𝓝 0) := by
  let _ : NormedAddCommGroup A := p.toNormedAddCommGroup
  have hnorm : ∀ z : A, ‖z‖ = p z := fun _ ↦ rfl
  rw [isComplete_def]
  change CompleteSpace A ↔ _
  constructor
  · intro hcomp u hu
    have hcauchy : CauchySeq u := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      rcases hu ε hε with ⟨N, hN⟩
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [dist_eq_norm, hnorm]
      exact hN m hm n hn
    rcases cauchySeq_tendsto_of_complete hcauchy with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    have hx' := tendsto_iff_norm_sub_tendsto_zero.mp hx
    have hfun : (fun n ↦ ‖u n - x‖) = (fun n ↦ p (u n - x)) := funext fun n ↦ hnorm (u n - x)
    rwa [← hfun]
  · intro hseq
    refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
    rw [Metric.cauchySeq_iff] at hu
    have hu_p : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, p (u m - u n) < ε := by
      intro ε hε
      rcases hu ε hε with ⟨N, hN⟩
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hmn := hN m hm n hn
      rwa [dist_eq_norm, hnorm] at hmn
    rcases hseq u hu_p with ⟨x, hx⟩
    refine ⟨x, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
    have hfun : (fun n ↦ ‖u n - x‖) = (fun n ↦ p (u n - x)) := funext fun n ↦ hnorm (u n - x)
    rwa [hfun]

end General

section OfNormedSpace

variable {𝕜 A : Type*} [NormedField 𝕜] [NonUnitalNormedRing A] [NormedSpace 𝕜 A]

/-- The uniform structure induced by `ofNormedSpace 𝕜 A` coincides with the ambient uniform
structure on `A`. -/
@[simp]
theorem toUniformSpace_ofNormedSpace :
    (ofNormedSpace 𝕜 A).toUniformSpace = (inferInstance : UniformSpace A) := by
  apply UniformSpace.ext
  rw [(ofNormedSpace 𝕜 A).uniformity_toUniformSpace_hasBasis.eq_of_same_basis]
  have hent : ∀ ε : ℝ,
      {xy : A × A | dist xy.1 xy.2 < ε} = {xy : A × A | ofNormedSpace 𝕜 A (xy.1 - xy.2) < ε} := by
    intro ε
    ext xy
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, dist_eq_norm, ofNormedSpace_apply]
  simpa only [hent] using Metric.uniformity_basis_dist (α := A)

/-- The topological structure induced by `ofNormedSpace 𝕜 A` coincides with the ambient topology on
`A`. -/
@[simp]
theorem toTopologicalSpace_ofNormedSpace :
    (ofNormedSpace 𝕜 A).toTopologicalSpace = (inferInstance : TopologicalSpace A) := by
  change (ofNormedSpace 𝕜 A).toUniformSpace.toTopologicalSpace =
    (inferInstance : UniformSpace A).toTopologicalSpace
  rw [toUniformSpace_ofNormedSpace]

/-- `ofNormedSpace 𝕜 A` is complete if and only if `A` is a complete normed algebra. -/
@[simp, grind =]
theorem isComplete_ofNormedSpace_iff :
    (ofNormedSpace 𝕜 A).IsComplete ↔ CompleteSpace A := by
  rw [isComplete_def, toUniformSpace_ofNormedSpace]

end OfNormedSpace

end InducedStructures

/-! ### Pointwise maximum and finite supremum of algebra norms -/

section LatticeOps

variable {𝕜 A : Type*} [SeminormedCommRing 𝕜] [NonUnitalRing A] [Module 𝕜 A]

/-- The pointwise maximum of two `NonUnitalAlgebraNorm`s is a `NonUnitalAlgebraNorm`. -/
def max (p q : NonUnitalAlgebraNorm 𝕜 A) : NonUnitalAlgebraNorm 𝕜 A where
  toFun a := Max.max (p a) (q a)
  map_zero' := by simp
  add_le' a b := max_le
    ((p.map_add_le_add a b).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((q.map_add_le_add a b).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
  neg' a := by simp
  mul_le' a b := max_le
    ((p.map_mul_le_mul a b).trans <|
      mul_le_mul (le_max_left _ _) (le_max_left _ _) (p.apply_nonneg b)
        ((p.apply_nonneg a).trans (le_max_left _ _)))
    ((q.map_mul_le_mul a b).trans <|
      mul_le_mul (le_max_right _ _) (le_max_right _ _) (q.apply_nonneg b)
        ((q.apply_nonneg a).trans (le_max_right _ _)))
  eq_zero_of_map_eq_zero' a ha := by
    have hpa : p a ≤ 0 := (le_max_left (p a) (q a)).trans_eq ha
    exact p.eq_zero_of_map_eq_zero (le_antisymm hpa (p.apply_nonneg a))
  smul' c a := by
    simp only [p.map_smul_eq_mul, q.map_smul_eq_mul, mul_max_of_nonneg _ _ (norm_nonneg c)]

@[simp, grind =]
theorem max_apply (p q : NonUnitalAlgebraNorm 𝕜 A) (a : A) :
    p.max q a = Max.max (p a) (q a) := by
  rfl

/-- The pointwise supremum of a nonempty finite family of `NonUnitalAlgebraNorm`s is a
`NonUnitalAlgebraNorm`. -/
def finsetSup {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → NonUnitalAlgebraNorm 𝕜 A) :
    NonUnitalAlgebraNorm 𝕜 A where
  toFun a := s.sup' hs (fun i ↦ f i a)
  map_zero' := by simp
  add_le' a b := by
    refine Finset.sup'_le hs _ fun i hi ↦ ?_
    exact ((f i).map_add_le_add a b).trans
      (add_le_add (Finset.le_sup' (fun j ↦ f j a) hi) (Finset.le_sup' (fun j ↦ f j b) hi))
  neg' a := by simp
  mul_le' a b := by
    refine Finset.sup'_le hs _ fun i hi ↦ ?_
    have hia : f i a ≤ s.sup' hs (fun j ↦ f j a) := Finset.le_sup' (fun j ↦ f j a) hi
    have hib : f i b ≤ s.sup' hs (fun j ↦ f j b) := Finset.le_sup' (fun j ↦ f j b) hi
    exact ((f i).map_mul_le_mul a b).trans <|
      mul_le_mul hia hib ((f i).apply_nonneg b) (((f i).apply_nonneg a).trans hia)
  eq_zero_of_map_eq_zero' a ha := by
    rcases hs with ⟨i₀, hi₀⟩
    have hi₀_le : f i₀ a ≤ 0 := (Finset.le_sup' (fun j ↦ f j a) hi₀).trans_eq ha
    exact (f i₀).eq_zero_of_map_eq_zero (le_antisymm hi₀_le ((f i₀).apply_nonneg a))
  smul' c a := by
    apply le_antisymm
    · refine Finset.sup'_le hs _ fun i hi ↦ ?_
      rw [(f i).map_smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j ↦ f j a) hi) (norm_nonneg c)
    · rcases Finset.exists_mem_eq_sup' hs (fun j ↦ f j a) with ⟨i, hi, hsup⟩
      rw [hsup, ← (f i).map_smul_eq_mul]
      exact Finset.le_sup' (fun j ↦ f j (c • a)) hi

@[simp, grind =]
theorem finsetSup_apply {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → NonUnitalAlgebraNorm 𝕜 A) (a : A) :
    finsetSup s hs f a = s.sup' hs (fun i ↦ f i a) := by
  rfl

theorem le_finsetSup_apply {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (f : ι → NonUnitalAlgebraNorm 𝕜 A) {i : ι} (hi : i ∈ s) (a : A) :
    f i a ≤ finsetSup s hs f a := by
  rw [finsetSup_apply]
  exact Finset.le_sup' (fun j ↦ f j a) hi

end LatticeOps

/-! ### Norm dominance and topological equivalence -/

section DominanceAndTopology

section General

variable {𝕜 A : Type*} [SeminormedCommRing 𝕜] [NonUnitalRing A] [Module 𝕜 A]

/-- `p.Dominates q` means that `p` is bounded by a positive scalar multiple of `q`, i.e., there
exists `C > 0` such that `p a ≤ C * q a` for all `a : A` (so the `q`-topology is finer than the
`p`-topology). -/
def Dominates (p q : NonUnitalAlgebraNorm 𝕜 A) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ a : A, p a ≤ C * q a

theorem dominates_def (p q : NonUnitalAlgebraNorm 𝕜 A) :
    p.Dominates q ↔ ∃ C : ℝ, 0 < C ∧ ∀ a : A, p a ≤ C * q a := by
  rfl

theorem Dominates.refl (p : NonUnitalAlgebraNorm 𝕜 A) : p.Dominates p :=
  ⟨1, one_pos, fun a ↦ by simp⟩

theorem Dominates.trans {p q r : NonUnitalAlgebraNorm 𝕜 A}
    (hpq : p.Dominates q) (hqr : q.Dominates r) : p.Dominates r := by
  rcases hpq with ⟨C₁, hC₁, h₁⟩
  rcases hqr with ⟨C₂, hC₂, h₂⟩
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun a ↦ ?_⟩
  calc
    p a ≤ C₁ * q a := h₁ a
    _ ≤ C₁ * (C₂ * r a) := mul_le_mul_of_nonneg_left (h₂ a) hC₁.le
    _ = (C₁ * C₂) * r a := (mul_assoc C₁ C₂ (r a)).symm

/-- Criterion refuting `p.Dominates q` via elements violating every positive bound `C`. -/
theorem not_dominates_of_forall_exists_lt {p q : NonUnitalAlgebraNorm 𝕜 A}
    (h : ∀ C : ℝ, 0 < C → ∃ a : A, C * q a < p a) : ¬ p.Dominates q := by
  rintro ⟨C, hC, hle⟩
  rcases h C hC with ⟨a, ha⟩
  exact (hle a).not_gt ha

/-- Two algebra norms `p` and `q` are topologically equivalent (`p.SameTopology q`) when they
induce the exact same metric topology on `A`. -/
def SameTopology (p q : NonUnitalAlgebraNorm 𝕜 A) : Prop :=
  p.toTopologicalSpace = q.toTopologicalSpace

theorem sameTopology_def (p q : NonUnitalAlgebraNorm 𝕜 A) :
    p.SameTopology q ↔ p.toTopologicalSpace = q.toTopologicalSpace := by
  rfl

theorem SameTopology.refl (p : NonUnitalAlgebraNorm 𝕜 A) : p.SameTopology p :=
  Eq.refl p.toTopologicalSpace

@[symm]
theorem SameTopology.symm {p q : NonUnitalAlgebraNorm 𝕜 A} (h : p.SameTopology q) :
    q.SameTopology p :=
  Eq.symm h

theorem SameTopology.trans {p q r : NonUnitalAlgebraNorm 𝕜 A}
    (hpq : p.SameTopology q) (hqr : q.SameTopology r) : p.SameTopology r :=
  Eq.trans hpq hqr

end General

/-- Equivalence relation on `NonUnitalAlgebraNorm 𝕜 A` identifying norms with the same induced
topology. -/
def setoid (𝕜 A : Type*) [SeminormedCommRing 𝕜] [NonUnitalRing A] [Module 𝕜 A] :
    Setoid (NonUnitalAlgebraNorm 𝕜 A) where
  r := SameTopology
  iseqv := ⟨SameTopology.refl, SameTopology.symm, SameTopology.trans⟩

section NontriviallyNormedField

variable {𝕜 A : Type*} [NontriviallyNormedField 𝕜] [NonUnitalRing A] [Module 𝕜 A]

/-- Over a nontrivially normed field, the `q`-topology is finer than the `p`-topology
(`q.toTopologicalSpace ≤ p.toTopologicalSpace`) if and only if `p.Dominates q`. -/
theorem toTopologicalSpace_le_iff_dominates {p q : NonUnitalAlgebraNorm 𝕜 A} :
    q.toTopologicalSpace ≤ p.toTopologicalSpace ↔ p.Dominates q := by
  constructor
  · intro hle
    have hnhds : @nhds A q.toTopologicalSpace 0 ≤ @nhds A p.toTopologicalSpace 0 :=
      nhds_mono hle
    have hp1 : {y : A | p (y - 0) < 1} ∈ @nhds A p.toTopologicalSpace 0 :=
      (p.nhds_toTopologicalSpace_hasBasis 0).mem_of_mem zero_lt_one
    have hq_mem : {y : A | p (y - 0) < 1} ∈ @nhds A q.toTopologicalSpace 0 := hnhds hp1
    rcases (q.nhds_toTopologicalSpace_hasBasis 0).mem_iff.mp hq_mem with ⟨δ, hδ, hsub⟩
    rcases NormedField.exists_one_lt_norm 𝕜 with ⟨c, hc⟩
    have hc_pos : 0 < ‖c‖ := zero_lt_one.trans hc
    refine ⟨‖c‖ / δ, div_pos hc_pos hδ, fun a ↦ ?_⟩
    by_cases ha : q a = 0
    · rw [q.apply_eq_zero_iff.mp ha, p.map_zero, q.map_zero, mul_zero]
    · have ha' : q.toSeminorm a ≠ 0 := by
        rwa [toSeminorm_apply]
      have hshell :=
        Seminorm.bound_of_shell q.toSeminorm p.toSeminorm hδ hc (C := ‖c‖ / δ)
          (fun x hlow hhigh ↦ ?_) ha'
      · simpa only [toSeminorm_apply] using hshell
      · rw [toSeminorm_apply] at hlow hhigh ⊢
        have hx_mem : x ∈ {y : A | q (y - 0) < δ} := by
          simpa only [Set.mem_ofPred_eq, sub_zero] using hhigh
        have hpx : p x < 1 := by
          simpa only [Set.mem_ofPred_eq, sub_zero] using hsub hx_mem
        have h1 : 1 ≤ ‖c‖ / δ * q x := by
          rw [div_mul_eq_mul_div, one_le_div hδ]
          rwa [div_le_iff₀ hc_pos, mul_comm] at hlow
        exact hpx.le.trans h1
  · rintro ⟨C, hC, hdom⟩
    rw [le_iff_nhds]
    intro x
    rw [(q.nhds_toTopologicalSpace_hasBasis x).le_basis_iff
      (p.nhds_toTopologicalSpace_hasBasis x)]
    intro ε hε
    refine ⟨ε / C, div_pos hε hC, fun y hy ↦ ?_⟩
    have hy' : q (y - x) < ε / C := hy
    calc
      p (y - x) ≤ C * q (y - x) := hdom (y - x)
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hy' hC
      _ = ε := mul_div_cancel₀ ε hC.ne'

/-- Over a nontrivially normed field, two algebra norms induce the same topology if and only if
each dominates the other. -/
theorem sameTopology_iff_dominates {p q : NonUnitalAlgebraNorm 𝕜 A} :
    p.SameTopology q ↔ p.Dominates q ∧ q.Dominates p := by
  rw [sameTopology_def, le_antisymm_iff, and_comm,
    toTopologicalSpace_le_iff_dominates, toTopologicalSpace_le_iff_dominates]

private theorem isComplete_of_dominates {p q : NonUnitalAlgebraNorm 𝕜 A}
    (hpq : p.Dominates q) (hqp : q.Dominates p) (hp : p.IsComplete) :
    q.IsComplete := by
  rcases hpq with ⟨C₁, hC₁, hpq⟩
  rcases hqp with ⟨C₂, hC₂, hqp⟩
  rw [isComplete_iff_seq] at hp ⊢
  intro u hu
  have hu_p : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, p (u m - u n) < ε := by
    intro ε hε
    rcases hu (ε / C₁) (div_pos hε hC₁) with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    calc
      p (u m - u n) ≤ C₁ * q (u m - u n) := hpq (u m - u n)
      _ < C₁ * (ε / C₁) := mul_lt_mul_of_pos_left (hN m hm n hn) hC₁
      _ = ε := mul_div_cancel₀ ε hC₁.ne'
  rcases hp u hu_p with ⟨x, hx⟩
  refine ⟨x, ?_⟩
  have htop : Tendsto (fun n : ℕ ↦ C₂ * p (u n - x)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hx.const_mul C₂
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop
    (fun n ↦ q.apply_nonneg (u n - x)) (fun n ↦ hqp (u n - x))

/-- Completeness of an algebra norm over a nontrivially normed field is invariant under topological
equivalence. -/
theorem SameTopology.isComplete_iff {p q : NonUnitalAlgebraNorm 𝕜 A}
    (h : p.SameTopology q) : p.IsComplete ↔ q.IsComplete := by
  rcases sameTopology_iff_dominates.mp h with ⟨hpq, hqp⟩
  exact ⟨isComplete_of_dominates hpq hqp, isComplete_of_dominates hqp hpq⟩

end NontriviallyNormedField

end DominanceAndTopology

end NonUnitalAlgebraNorm

/-! ### Equivalence classes of algebra norms -/

section AlgebraNormClass

/-- The quotient of `NonUnitalAlgebraNorm 𝕜 A` by topological equivalence (`SameTopology`). -/
def AlgebraNormClass (𝕜 A : Type*) [SeminormedCommRing 𝕜] [NonUnitalRing A] [Module 𝕜 A] :
    Type _ :=
  Quotient (NonUnitalAlgebraNorm.setoid 𝕜 A)

namespace NonUnitalAlgebraNorm

variable {𝕜 A : Type*} [SeminormedCommRing 𝕜] [NonUnitalRing A] [Module 𝕜 A]

/-- The topological equivalence class of a `NonUnitalAlgebraNorm`. -/
def toClass (p : NonUnitalAlgebraNorm 𝕜 A) : AlgebraNormClass 𝕜 A :=
  Quotient.mk (NonUnitalAlgebraNorm.setoid 𝕜 A) p

/-- Two algebra norms represent the same `AlgebraNormClass` if and only if they induce the same
topology. -/
@[simp, grind =]
theorem toClass_eq_iff {p q : NonUnitalAlgebraNorm 𝕜 A} :
    p.toClass = q.toClass ↔ p.SameTopology q :=
  Quotient.eq (r := NonUnitalAlgebraNorm.setoid 𝕜 A)

/-- Every `AlgebraNormClass` has a representative `NonUnitalAlgebraNorm`. -/
theorem exists_rep_toClass (c : AlgebraNormClass 𝕜 A) :
    ∃ p : NonUnitalAlgebraNorm 𝕜 A, p.toClass = c :=
  Quotient.exists_rep c

/-- Induction principle for `AlgebraNormClass`. -/
@[elab_as_elim]
theorem inductionOn_toClass {motive : AlgebraNormClass 𝕜 A → Prop} (c : AlgebraNormClass 𝕜 A)
    (h : ∀ p : NonUnitalAlgebraNorm 𝕜 A, motive p.toClass) : motive c :=
  Quotient.inductionOn c h

/-- Map an `AlgebraNormClass` along a topology-preserving map of algebra norms. -/
def mapClass {B : Type*} [NonUnitalRing B] [Module 𝕜 B]
    (f : NonUnitalAlgebraNorm 𝕜 A → NonUnitalAlgebraNorm 𝕜 B)
    (hf : ∀ p q : NonUnitalAlgebraNorm 𝕜 A,
      p.SameTopology q → (f p).SameTopology (f q)) :
    AlgebraNormClass 𝕜 A → AlgebraNormClass 𝕜 B :=
  Quotient.map f hf

@[simp, grind =]
theorem mapClass_toClass {B : Type*} [NonUnitalRing B] [Module 𝕜 B]
    (f : NonUnitalAlgebraNorm 𝕜 A → NonUnitalAlgebraNorm 𝕜 B)
    (hf : ∀ p q : NonUnitalAlgebraNorm 𝕜 A,
      p.SameTopology q → (f p).SameTopology (f q))
    (p : NonUnitalAlgebraNorm 𝕜 A) :
    mapClass f hf p.toClass = (f p).toClass :=
  Quotient.map_mk f hf p

end NonUnitalAlgebraNorm

end AlgebraNormClass

/-! ### Discontinuous square annihilation property and perturbed algebra norms -/

section DSAPAndPerturbedNorm

/-- A complex normed algebra `A` has the discontinuous square annihilation property (DSAP) if it
admits a discontinuous linear functional `φ : A →ₗ[ℂ] ℂ` vanishing on $\mathcal{A}^2$. -/
def HasDSAP (A : Type*) [NonUnitalNormedRing A] [NormedSpace ℂ A] : Prop :=
  ∃ φ : A →ₗ[ℂ] ℂ, ¬ Continuous φ ∧ squareSubmodule ℂ A ≤ LinearMap.ker φ

theorem hasDSAP_def (A : Type*) [NonUnitalNormedRing A] [NormedSpace ℂ A] :
    HasDSAP A ↔ ∃ φ : A →ₗ[ℂ] ℂ, ¬ Continuous φ ∧ squareSubmodule ℂ A ≤ LinearMap.ker φ := by
  rfl

@[simp, grind =]
theorem hasDSAP_iff {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] :
    HasDSAP A ↔ ∃ φ : A →ₗ[ℂ] ℂ, ¬ Continuous φ ∧ ∀ a b : A, φ (a * b) = 0 := by
  simp only [hasDSAP_def, squareSubmodule_le_ker_iff]

/-- If $\mathcal{A}^2 = \mathcal{A}$, every linear functional annihilating $\mathcal{A}^2$ is
identically zero and hence continuous, so `A` cannot have DSAP. -/
theorem not_hasDSAP_of_squareSubmodule_eq_top {A : Type*} [NonUnitalNormedRing A]
    [NormedSpace ℂ A] (h : squareSubmodule ℂ A = ⊤) : ¬ HasDSAP A := by
  rintro ⟨φ, hcont, hker⟩
  rw [h, top_le_iff, LinearMap.ker_eq_top] at hker
  subst hker
  exact hcont continuous_zero

/-- Given a linear functional `φ : A →ₗ[ℂ] ℂ` vanishing on $\mathcal{A}^2$, the perturbed map
$p(a) = \|a\| + \|\varphi(a)\|$ is a submultiplicative algebra norm on `A`. -/
noncomputable def perturbedAlgebraNorm {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    (φ : A →ₗ[ℂ] ℂ) (hφ : squareSubmodule ℂ A ≤ LinearMap.ker φ) :
    NonUnitalAlgebraNorm ℂ A where
  toFun a := ‖a‖ + ‖φ a‖
  map_zero' := by simp
  add_le' a b := by
    calc
      ‖a + b‖ + ‖φ (a + b)‖ = ‖a + b‖ + ‖φ a + φ b‖ := by rw [map_add]
      _ ≤ (‖a‖ + ‖b‖) + (‖φ a‖ + ‖φ b‖) := add_le_add (norm_add_le a b) (norm_add_le (φ a) (φ b))
      _ = (‖a‖ + ‖φ a‖) + (‖b‖ + ‖φ b‖) := by ring
  neg' a := by simp
  mul_le' a b := by
    have hab : φ (a * b) = 0 := hφ (mul_mem_squareSubmodule a b)
    rw [hab, norm_zero, add_zero]
    calc
      ‖a * b‖ ≤ ‖a‖ * ‖b‖ := norm_mul_le a b
      _ ≤ (‖a‖ + ‖φ a‖) * (‖b‖ + ‖φ b‖) := by
        refine mul_le_mul (le_add_of_nonneg_right (norm_nonneg _))
          (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg b) ?_
        positivity
  eq_zero_of_map_eq_zero' a ha := by
    have hnorm : ‖a‖ ≤ 0 := (le_add_of_nonneg_right (norm_nonneg (φ a))).trans_eq ha
    exact norm_le_zero_iff.mp hnorm
  smul' c a := by
    rw [map_smul, norm_smul, norm_smul, mul_add]

theorem perturbedAlgebraNorm_def {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    (φ : A →ₗ[ℂ] ℂ) (hφ : squareSubmodule ℂ A ≤ LinearMap.ker φ) :
    (perturbedAlgebraNorm φ hφ : A → ℝ) = fun a ↦ ‖a‖ + ‖φ a‖ := by
  rfl

@[simp, grind =]
theorem perturbedAlgebraNorm_apply {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    (φ : A →ₗ[ℂ] ℂ) (hφ : squareSubmodule ℂ A ≤ LinearMap.ker φ) (a : A) :
    perturbedAlgebraNorm φ hφ a = ‖a‖ + ‖φ a‖ := by
  rfl

/-- For any linear functional `φ : A →ₗ[ℂ] ℂ` vanishing on $\mathcal{A}^2$, `φ` is continuous if
and only if `perturbedAlgebraNorm φ hφ` induces the same topology as the ambient norm on `A`. -/
theorem continuous_iff_sameTopology_perturbedAlgebraNorm {A : Type*} [NonUnitalNormedRing A]
    [NormedSpace ℂ A] (φ : A →ₗ[ℂ] ℂ) (hφ : squareSubmodule ℂ A ≤ LinearMap.ker φ) :
    Continuous φ ↔
      (perturbedAlgebraNorm φ hφ).SameTopology (NonUnitalAlgebraNorm.ofNormedSpace ℂ A) := by
  rw [NonUnitalAlgebraNorm.sameTopology_iff_dominates]
  constructor
  · intro hcont
    let Φ : A →L[ℂ] ℂ := { toLinearMap := φ, cont := hcont }
    refine ⟨⟨1 + ‖Φ‖, by positivity, fun a ↦ ?_⟩, ⟨1, one_pos, fun a ↦ ?_⟩⟩
    · simp only [perturbedAlgebraNorm_apply, NonUnitalAlgebraNorm.ofNormedSpace_apply]
      have hbound : ‖φ a‖ ≤ ‖Φ‖ * ‖a‖ := Φ.le_opNorm a
      linarith
    · simp only [perturbedAlgebraNorm_apply, NonUnitalAlgebraNorm.ofNormedSpace_apply, one_mul]
      exact le_add_of_nonneg_right (norm_nonneg (φ a))
  · rintro ⟨⟨C, _, hdom⟩, _⟩
    exact (φ.mkContinuous C fun a ↦ by
      have ha := hdom a
      simp only [perturbedAlgebraNorm_apply, NonUnitalAlgebraNorm.ofNormedSpace_apply] at ha
      linarith [norm_nonneg a]).continuous

end DSAPAndPerturbedNorm

end Papers.arxiv_2602_16404
