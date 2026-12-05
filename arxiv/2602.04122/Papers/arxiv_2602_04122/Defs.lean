/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhou Wei, He-Yi Liu, Bo Zeng, "New Outer
   Approximation Algorithms for Nonsmooth Convex MINLP Problems", arXiv:2602.04122,
   https://arxiv.org/abs/2602.04122. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2602_04122/README.md.
-/

public import Papers.arxiv_2602_04122.Preliminaries
public import TauCeti.Analysis.Convex.Polyhedron.Basic

/-!
# Problem Formulations and Outer Approximation Definitions (`arXiv:2602.04122v1`)

This module defines the canonical mathematical formulations of the nonsmooth convex MINLP problem
`(P)`, nonlinear subproblems `NLP(y)`, feasibility subproblems `F(y_l)` and `F(y_l)'`, Slater
qualification `(A1)`, KKT systems, scaling parameters `Π_j` and `ρ_j`, MILP master programs, and
relaxed master programs `MP(T^k, S^k)` from Section 3 of `arXiv:2602.04122v1`.

All definitions live in `namespace Papers.arxiv_2602_04122` inside a plain non-`@[expose]`
`public section` backed by `_def`, `@[simp]` `_iff`/`_apply`, and basic domain lemmas.

## Main declarations

- `Papers.arxiv_2602_04122.isIntegralVec`, `Papers.arxiv_2602_04122.intSubset`: integer
  lattice restriction `Y ∩ ℤ^p`.
- `Papers.arxiv_2602_04122.IsMINLPStanding`, `Papers.arxiv_2602_04122.minlpFeasibleSet`,
  `Papers.arxiv_2602_04122.IsMINLPOptimal`, `Papers.arxiv_2602_04122.minlpOptVal`: convex
  MINLP `(P)`.
- `Papers.arxiv_2602_04122.nlpFeasibleSet`, `Papers.arxiv_2602_04122.IsNLPOptimal`,
  `Papers.arxiv_2602_04122.feasibleYSet`, `Papers.arxiv_2602_04122.infeasibleYSet`,
  `Papers.arxiv_2602_04122.HasMINLPSlater`: nonlinear subproblems `NLP(y)`, partition `(T, S)`,
  and Slater CQ `(A1)`.
- `Papers.arxiv_2602_04122.activeIndices`, `Papers.arxiv_2602_04122.inactiveIndices`,
  `Papers.arxiv_2602_04122.posPartIndices`, `Papers.arxiv_2602_04122.negPartIndices`,
  `Papers.arxiv_2602_04122.IsFeasiblePartialKKT`, `Papers.arxiv_2602_04122.IsFeasibleKKT`,
  `Papers.arxiv_2602_04122.IsInfeasibleKKT`: active index sets and KKT systems.
- `Papers.arxiv_2602_04122.piSet`, `Papers.arxiv_2602_04122.piParam`,
  `Papers.arxiv_2602_04122.upsilonSet`, `Papers.arxiv_2602_04122.upsilonParam`,
  `Papers.arxiv_2602_04122.rhoParam`: scaling parameters `Π_j`, `Υ_i`, and `ρ_j`.
- `Papers.arxiv_2602_04122.feasMILPSet`, `Papers.arxiv_2602_04122.IsFeasMILPOptimal`,
  `Papers.arxiv_2602_04122.feasMILPOptVal`, `Papers.arxiv_2602_04122.mpSet`,
  `Papers.arxiv_2602_04122.IsMPOptimal`, `Papers.arxiv_2602_04122.mpOptVal`,
  `Papers.arxiv_2602_04122.relaxedMPSet`, `Papers.arxiv_2602_04122.ubdVal`: MILP master
  programs and relaxations.

## Source correspondence

Formalizes problem setups and parameters across Sections 3.1–3.4 of
`New_OA_for_convex_MINLP-WLZ-v1.tex` (`arXiv:2602.04122v1`):
`(3.1-251030)`–`(3.6-251030)`, `(3.21-251030)`–`(3.25-251030)`, `(3.11-251031)`–`(3.17-251030)`,
`(3.28-251030)`, and `(4.1a)`.

## Formalization Notes

See `README.md#formalization-notes` for missing finiteness of `Y ∩ ℤ^p`, `Π_k ≥ 0` in
`\eqref{3.33-251030}`, and `T^k = ∅` unboundedness in `MP(T^k, S^k)`.
-/

public section

open Filter Set TauCeti Optimization VariationalAnalysis
open scoped Topology InnerProductSpace Pointwise

namespace Papers.arxiv_2602_04122

/-! ### 1. Integer Lattice and Convex MINLP `(P)` -/

/-- Predicate asserting that every coordinate of `y ∈ ℝ^p` is an integer (`y ∈ ℤ^p`). -/
def isIntegralVec {p : ℕ} (y : EuclideanSpace ℝ (Fin p)) : Prop :=
  ∀ k : Fin p, ∃ z : ℤ, y k = (z : ℝ)

lemma isIntegralVec_def {p : ℕ} (y : EuclideanSpace ℝ (Fin p)) :
    isIntegralVec y ↔ ∀ k : Fin p, ∃ z : ℤ, y k = (z : ℝ) :=
  Iff.rfl

@[simp]
lemma isIntegralVec_iff {p : ℕ} {y : EuclideanSpace ℝ (Fin p)} :
    isIntegralVec y ↔ ∀ k : Fin p, ∃ z : ℤ, y k = (z : ℝ) :=
  Iff.rfl

/-- Discrete integer restriction `Y ∩ ℤ^p` of `Y ⊆ ℝ^p`. -/
def intSubset {p : ℕ} (Y : Set (EuclideanSpace ℝ (Fin p))) :
    Set (EuclideanSpace ℝ (Fin p)) :=
  {y ∈ Y | isIntegralVec y}

lemma intSubset_def {p : ℕ} (Y : Set (EuclideanSpace ℝ (Fin p))) :
    intSubset Y = {y ∈ Y | isIntegralVec y} := by
  rfl

@[simp]
lemma mem_intSubset_iff {p : ℕ} {Y : Set (EuclideanSpace ℝ (Fin p))}
    {y : EuclideanSpace ℝ (Fin p)} :
    y ∈ intSubset Y ↔ y ∈ Y ∧ isIntegralVec y :=
  Iff.rfl

/-- Standing assumptions of problem `(P)` (Section 3, `\eqref{3.1-251030}`): `f, g_i` are globally
continuous convex functions on `ℝ^n × ℝ^p`, `X ⊆ ℝ^n` is nonempty bounded polyhedral, and `Y ⊆ ℝ^p`
is polyhedral. -/
def IsMINLPStanding {n p m : ℕ} (f : JointSpace n p → ℝ) (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Y : Set (EuclideanSpace ℝ (Fin p))) : Prop :=
  ConvexOn ℝ Set.univ f ∧
  Continuous f ∧
  (∀ i : Fin m, ConvexOn ℝ Set.univ (g i)) ∧
  (∀ i : Fin m, Continuous (g i)) ∧
  IsConvexPolyhedron X ∧
  X.Nonempty ∧
  Bornology.IsBounded X ∧
  IsConvexPolyhedron Y

lemma isMINLPStanding_def {n p m : ℕ} (f : JointSpace n p → ℝ) (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Y : Set (EuclideanSpace ℝ (Fin p))) :
    IsMINLPStanding f g X Y ↔
      ConvexOn ℝ Set.univ f ∧
      Continuous f ∧
      (∀ i : Fin m, ConvexOn ℝ Set.univ (g i)) ∧
      (∀ i : Fin m, Continuous (g i)) ∧
      IsConvexPolyhedron X ∧
      X.Nonempty ∧
      Bornology.IsBounded X ∧
      IsConvexPolyhedron Y :=
  Iff.rfl

@[simp]
lemma isMINLPStanding_iff {n p m : ℕ} {f : JointSpace n p → ℝ} {g : Fin m → JointSpace n p → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Y : Set (EuclideanSpace ℝ (Fin p))} :
    IsMINLPStanding f g X Y ↔
      ConvexOn ℝ Set.univ f ∧
      Continuous f ∧
      (∀ i : Fin m, ConvexOn ℝ Set.univ (g i)) ∧
      (∀ i : Fin m, Continuous (g i)) ∧
      IsConvexPolyhedron X ∧
      X.Nonempty ∧
      Bornology.IsBounded X ∧
      IsConvexPolyhedron Y :=
  Iff.rfl

lemma IsMINLPStanding.convex_X {n p m : ℕ} {f : JointSpace n p → ℝ}
    {g : Fin m → JointSpace n p → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Y : Set (EuclideanSpace ℝ (Fin p))} (h : IsMINLPStanding f g X Y) :
    Convex ℝ X :=
  h.2.2.2.2.1.convex

lemma IsMINLPStanding.isClosed_X {n p m : ℕ} {f : JointSpace n p → ℝ}
    {g : Fin m → JointSpace n p → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Y : Set (EuclideanSpace ℝ (Fin p))} (h : IsMINLPStanding f g X Y) :
    IsClosed X :=
  h.2.2.2.2.1.isClosed

lemma IsMINLPStanding.isCompact_X {n p m : ℕ} {f : JointSpace n p → ℝ}
    {g : Fin m → JointSpace n p → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Y : Set (EuclideanSpace ℝ (Fin p))} (h : IsMINLPStanding f g X Y) :
    IsCompact X :=
  Metric.isCompact_of_isClosed_isBounded h.isClosed_X h.2.2.2.2.2.2.1

lemma IsMINLPStanding.convex_slice_f {n p m : ℕ} {f : JointSpace n p → ℝ}
    {g : Fin m → JointSpace n p → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Y : Set (EuclideanSpace ℝ (Fin p))} (h : IsMINLPStanding f g X Y)
    (y : EuclideanSpace ℝ (Fin p)) :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin n) ↦ f (WithLp.toLp 2 (x, y))) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  have heq : WithLp.toLp 2 (a • x₁ + b • x₂, y) =
      a • WithLp.toLp 2 (x₁, y) + b • WithLp.toLp 2 (x₂, y) := by
    apply (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).injective
    simp only [map_add, map_smul, WithLp.prodContinuousLinearEquiv_apply]
    ext <;> simp [← add_smul, hab]
  dsimp only
  rw [heq]
  exact h.1.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

lemma IsMINLPStanding.continuous_slice_f {n p m : ℕ} {f : JointSpace n p → ℝ}
    {g : Fin m → JointSpace n p → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Y : Set (EuclideanSpace ℝ (Fin p))} (h : IsMINLPStanding f g X Y)
    (y : EuclideanSpace ℝ (Fin p)) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ f (WithLp.toLp 2 (x, y))) := by
  have hcont_pair : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (x, y)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  exact h.2.1.comp hcont_pair

lemma IsMINLPStanding.convex_slice_g {n p m : ℕ} {f : JointSpace n p → ℝ}
    {g : Fin m → JointSpace n p → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Y : Set (EuclideanSpace ℝ (Fin p))} (h : IsMINLPStanding f g X Y)
    (i : Fin m) (y : EuclideanSpace ℝ (Fin p)) :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin n) ↦ g i (WithLp.toLp 2 (x, y))) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  have heq : WithLp.toLp 2 (a • x₁ + b • x₂, y) =
      a • WithLp.toLp 2 (x₁, y) + b • WithLp.toLp 2 (x₂, y) := by
    apply (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).injective
    simp only [map_add, map_smul, WithLp.prodContinuousLinearEquiv_apply]
    ext <;> simp [← add_smul, hab]
  dsimp only
  rw [heq]
  exact (h.2.2.1 i).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

lemma IsMINLPStanding.continuous_slice_g {n p m : ℕ} {f : JointSpace n p → ℝ}
    {g : Fin m → JointSpace n p → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Y : Set (EuclideanSpace ℝ (Fin p))} (h : IsMINLPStanding f g X Y)
    (i : Fin m) (y : EuclideanSpace ℝ (Fin p)) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ g i (WithLp.toLp 2 (x, y))) := by
  have hcont_pair : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (x, y)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  exact (h.2.2.2.1 i).comp hcont_pair

/-- Feasible set of problem `(P)` (`\eqref{3.1-251030}`). -/
def minlpFeasibleSet {n p m : ℕ} (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Y : Set (EuclideanSpace ℝ (Fin p))) :
    Set (JointSpace n p) :=
  {z | z.fst ∈ X ∧ z.snd ∈ intSubset Y ∧ ∀ i : Fin m, g i z ≤ 0}

lemma minlpFeasibleSet_def {n p m : ℕ} (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Y : Set (EuclideanSpace ℝ (Fin p))) :
    minlpFeasibleSet g X Y = {z | z.fst ∈ X ∧ z.snd ∈ intSubset Y ∧ ∀ i : Fin m, g i z ≤ 0} := by
  rfl

@[simp]
lemma mem_minlpFeasibleSet_iff {n p m : ℕ} {g : Fin m → JointSpace n p → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Y : Set (EuclideanSpace ℝ (Fin p))}
    {z : JointSpace n p} :
    z ∈ minlpFeasibleSet g X Y ↔ z.fst ∈ X ∧ z.snd ∈ intSubset Y ∧ ∀ i : Fin m, g i z ≤ 0 :=
  Iff.rfl

/-- Optimality predicate for `(x, y)` in problem `(P)`. -/
def IsMINLPOptimal {n p m : ℕ} (f : JointSpace n p → ℝ) (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Y : Set (EuclideanSpace ℝ (Fin p)))
    (z : JointSpace n p) : Prop :=
  z ∈ minlpFeasibleSet g X Y ∧ IsMinOn f (minlpFeasibleSet g X Y) z

lemma isMINLPOptimal_def {n p m : ℕ} (f : JointSpace n p → ℝ) (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Y : Set (EuclideanSpace ℝ (Fin p)))
    (z : JointSpace n p) :
    IsMINLPOptimal f g X Y z ↔
      z ∈ minlpFeasibleSet g X Y ∧ IsMinOn f (minlpFeasibleSet g X Y) z :=
  Iff.rfl

@[simp]
lemma isMINLPOptimal_iff {n p m : ℕ} {f : JointSpace n p → ℝ} {g : Fin m → JointSpace n p → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Y : Set (EuclideanSpace ℝ (Fin p))}
    {z : JointSpace n p} :
    IsMINLPOptimal f g X Y z ↔
      z ∈ minlpFeasibleSet g X Y ∧ IsMinOn f (minlpFeasibleSet g X Y) z :=
  Iff.rfl

/-- Extended-real optimal value of `(P)` (`⊤` when infeasible). -/
noncomputable def minlpOptVal {n p m : ℕ} (f : JointSpace n p → ℝ)
    (g : Fin m → JointSpace n p → ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (Y : Set (EuclideanSpace ℝ (Fin p))) : EReal :=
  ⨅ z ∈ minlpFeasibleSet g X Y, (f z : EReal)

lemma minlpOptVal_def {n p m : ℕ} (f : JointSpace n p → ℝ) (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Y : Set (EuclideanSpace ℝ (Fin p))) :
    minlpOptVal f g X Y = ⨅ z ∈ minlpFeasibleSet g X Y, (f z : EReal) := by
  rfl

lemma minlpOptVal_le {n p m : ℕ} (f : JointSpace n p → ℝ) (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Y : Set (EuclideanSpace ℝ (Fin p)))
    {z : JointSpace n p} (hz : z ∈ minlpFeasibleSet g X Y) :
    minlpOptVal f g X Y ≤ (f z : EReal) :=
  iInf₂_le z hz

lemma le_minlpOptVal_iff {n p m : ℕ} {f : JointSpace n p → ℝ} {g : Fin m → JointSpace n p → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Y : Set (EuclideanSpace ℝ (Fin p))} {c : EReal} :
    c ≤ minlpOptVal f g X Y ↔ ∀ z ∈ minlpFeasibleSet g X Y, c ≤ (f z : EReal) :=
  le_iInf₂_iff

lemma minlpOptVal_eq_coe_of_isMINLPOptimal {n p m : ℕ} {f : JointSpace n p → ℝ}
    {g : Fin m → JointSpace n p → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Y : Set (EuclideanSpace ℝ (Fin p))} {z : JointSpace n p}
    (hz : IsMINLPOptimal f g X Y z) :
    minlpOptVal f g X Y = (f z : EReal) :=
  le_antisymm (minlpOptVal_le f g X Y hz.1)
    (le_minlpOptVal_iff.2 fun _ hw ↦ EReal.coe_le_coe_iff.2 (hz.2 hw))

/-! ### 2. Subproblems `NLP(y)`, Partition `(T, S)`, and Slater Condition `(A1)` -/

/-- Feasible set of the nonlinear subproblem `NLP(y)` (`\eqref{3.2-251030}`). -/
def nlpFeasibleSet {n p m : ℕ} (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (y : EuclideanSpace ℝ (Fin p)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ X | ∀ i : Fin m, g i (WithLp.toLp 2 (x, y)) ≤ 0}

lemma nlpFeasibleSet_def {n p m : ℕ} (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (y : EuclideanSpace ℝ (Fin p)) :
    nlpFeasibleSet g X y = {x ∈ X | ∀ i : Fin m, g i (WithLp.toLp 2 (x, y)) ≤ 0} := by
  rfl

@[simp]
lemma mem_nlpFeasibleSet_iff {n p m : ℕ} {g : Fin m → JointSpace n p → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin p)}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ nlpFeasibleSet g X y ↔ x ∈ X ∧ ∀ i : Fin m, g i (WithLp.toLp 2 (x, y)) ≤ 0 :=
  Iff.rfl

lemma nlpFeasibleSet_eq_ineqFeasibleSet {n p m : ℕ} (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (y : EuclideanSpace ℝ (Fin p)) :
    nlpFeasibleSet g X y = ineqFeasibleSet X (fun i x ↦ g i (WithLp.toLp 2 (x, y))) := by
  ext x
  simp [nlpFeasibleSet_def, mem_ineqFeasibleSet_iff]

/-- Optimality predicate for `x` solving subproblem `NLP(y)` (`\eqref{3.2-251030}`). -/
def IsNLPOptimal {n p m : ℕ} (f : JointSpace n p → ℝ) (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (y : EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  x ∈ nlpFeasibleSet g X y ∧
    IsMinOn (fun u ↦ f (WithLp.toLp 2 (u, y))) (nlpFeasibleSet g X y) x

lemma isNLPOptimal_def {n p m : ℕ} (f : JointSpace n p → ℝ) (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (y : EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin n)) :
    IsNLPOptimal f g X y x ↔
      x ∈ nlpFeasibleSet g X y ∧
        IsMinOn (fun u ↦ f (WithLp.toLp 2 (u, y))) (nlpFeasibleSet g X y) x :=
  Iff.rfl

@[simp]
lemma isNLPOptimal_iff {n p m : ℕ} {f : JointSpace n p → ℝ} {g : Fin m → JointSpace n p → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin p)}
    {x : EuclideanSpace ℝ (Fin n)} :
    IsNLPOptimal f g X y x ↔
      x ∈ nlpFeasibleSet g X y ∧
        IsMinOn (fun u ↦ f (WithLp.toLp 2 (u, y))) (nlpFeasibleSet g X y) x :=
  Iff.rfl

/-- Set `T` of integer points `y ∈ Y ∩ ℤ^p` for which `NLP(y)` is feasible
(`\eqref{3.3-251030}`). -/
def feasibleYSet {n p m : ℕ} (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Y : Set (EuclideanSpace ℝ (Fin p))) :
    Set (EuclideanSpace ℝ (Fin p)) :=
  {y ∈ intSubset Y | (nlpFeasibleSet g X y).Nonempty}

lemma feasibleYSet_def {n p m : ℕ} (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Y : Set (EuclideanSpace ℝ (Fin p))) :
    feasibleYSet g X Y = {y ∈ intSubset Y | (nlpFeasibleSet g X y).Nonempty} := by
  rfl

@[simp]
lemma mem_feasibleYSet_iff {n p m : ℕ} {g : Fin m → JointSpace n p → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Y : Set (EuclideanSpace ℝ (Fin p))}
    {y : EuclideanSpace ℝ (Fin p)} :
    y ∈ feasibleYSet g X Y ↔ y ∈ intSubset Y ∧ (nlpFeasibleSet g X y).Nonempty :=
  Iff.rfl

/-- Set `S` of integer points `y ∈ Y ∩ ℤ^p` for which `NLP(y)` is infeasible
(`\eqref{3.3-251030}`). -/
def infeasibleYSet {n p m : ℕ} (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Y : Set (EuclideanSpace ℝ (Fin p))) :
    Set (EuclideanSpace ℝ (Fin p)) :=
  {y ∈ intSubset Y | ¬(nlpFeasibleSet g X y).Nonempty}

lemma infeasibleYSet_def {n p m : ℕ} (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Y : Set (EuclideanSpace ℝ (Fin p))) :
    infeasibleYSet g X Y = {y ∈ intSubset Y | ¬(nlpFeasibleSet g X y).Nonempty} := by
  rfl

@[simp]
lemma mem_infeasibleYSet_iff {n p m : ℕ} {g : Fin m → JointSpace n p → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Y : Set (EuclideanSpace ℝ (Fin p))}
    {y : EuclideanSpace ℝ (Fin p)} :
    y ∈ infeasibleYSet g X Y ↔ y ∈ intSubset Y ∧ ¬(nlpFeasibleSet g X y).Nonempty :=
  Iff.rfl

lemma feasibleYSet_union_infeasibleYSet {n p m : ℕ} (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Y : Set (EuclideanSpace ℝ (Fin p))) :
    feasibleYSet g X Y ∪ infeasibleYSet g X Y = intSubset Y := by
  ext y; simp only [Set.mem_union, mem_feasibleYSet_iff, mem_infeasibleYSet_iff]; tauto

lemma disjoint_feasibleYSet_infeasibleYSet {n p m : ℕ} (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Y : Set (EuclideanSpace ℝ (Fin p))) :
    Disjoint (feasibleYSet g X Y) (infeasibleYSet g X Y) := by
  rw [Set.disjoint_left]
  rintro y ⟨_, hne⟩ ⟨_, hn⟩
  exact hn hne

/-- Assumption `(A1)` (Slater constraint qualification for every feasible `y ∈ T`,
lines 435–437). -/
def HasMINLPSlater {n p m : ℕ} (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Y : Set (EuclideanSpace ℝ (Fin p))) : Prop :=
  ∀ y ∈ feasibleYSet g X Y, HasSlaterCondition X (fun i x ↦ g i (WithLp.toLp 2 (x, y)))

lemma hasMINLPSlater_def {n p m : ℕ} (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Y : Set (EuclideanSpace ℝ (Fin p))) :
    HasMINLPSlater g X Y ↔
      ∀ y ∈ feasibleYSet g X Y, HasSlaterCondition X (fun i x ↦ g i (WithLp.toLp 2 (x, y))) :=
  Iff.rfl

@[simp]
lemma hasMINLPSlater_iff {n p m : ℕ} {g : Fin m → JointSpace n p → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Y : Set (EuclideanSpace ℝ (Fin p))} :
    HasMINLPSlater g X Y ↔
      ∀ y ∈ feasibleYSet g X Y, HasSlaterCondition X (fun i x ↦ g i (WithLp.toLp 2 (x, y))) :=
  Iff.rfl

/-! ### 3. Index Partitions and KKT Systems -/

/-- Active constraint index set `I(x)` (`\eqref{3.4a}` / `\eqref{3.13-251030}`). -/
noncomputable def activeIndices {n p m : ℕ} (g : Fin m → JointSpace n p → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin p)) : Finset (Fin m) :=
  Finset.univ.filter fun i ↦ g i (WithLp.toLp 2 (x, y)) = 0

lemma activeIndices_def {n p m : ℕ} (g : Fin m → JointSpace n p → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin p)) :
    activeIndices g x y = Finset.univ.filter fun i ↦ g i (WithLp.toLp 2 (x, y)) = 0 := by
  rfl

@[simp]
lemma mem_activeIndices_iff {n p m : ℕ} {g : Fin m → JointSpace n p → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin p)} {i : Fin m} :
    i ∈ activeIndices g x y ↔ g i (WithLp.toLp 2 (x, y)) = 0 := by
  simp [activeIndices_def]

/-- Inactive constraint index set `J(x) := {1, …, m} \ I(x)` (`\eqref{3.21-251030}`). -/
noncomputable def inactiveIndices {n p m : ℕ} (g : Fin m → JointSpace n p → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin p)) : Finset (Fin m) :=
  Finset.univ \ activeIndices g x y

lemma inactiveIndices_def {n p m : ℕ} (g : Fin m → JointSpace n p → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin p)) :
    inactiveIndices g x y = Finset.univ \ activeIndices g x y := by
  rfl

@[simp]
lemma mem_inactiveIndices_iff {n p m : ℕ} {g : Fin m → JointSpace n p → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin p)} {i : Fin m} :
    i ∈ inactiveIndices g x y ↔ g i (WithLp.toLp 2 (x, y)) ≠ 0 := by
  simp [inactiveIndices_def]

/-- Strictly negative constraint index set `I^<(x)` (`\eqref{3.13-251030}`). -/
noncomputable def negPartIndices {n p m : ℕ} (g : Fin m → JointSpace n p → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin p)) : Finset (Fin m) :=
  Finset.univ.filter fun i ↦ g i (WithLp.toLp 2 (x, y)) < 0

lemma negPartIndices_def {n p m : ℕ} (g : Fin m → JointSpace n p → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin p)) :
    negPartIndices g x y = Finset.univ.filter fun i ↦ g i (WithLp.toLp 2 (x, y)) < 0 := by
  rfl

@[simp]
lemma mem_negPartIndices_iff {n p m : ℕ} {g : Fin m → JointSpace n p → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin p)} {i : Fin m} :
    i ∈ negPartIndices g x y ↔ g i (WithLp.toLp 2 (x, y)) < 0 := by
  simp [negPartIndices_def]

/-- Strictly positive (violated) constraint index set `I^>(x)` (`\eqref{3.13-251030}`). -/
noncomputable def posPartIndices {n p m : ℕ} (g : Fin m → JointSpace n p → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin p)) : Finset (Fin m) :=
  Finset.univ.filter fun i ↦ 0 < g i (WithLp.toLp 2 (x, y))

lemma posPartIndices_def {n p m : ℕ} (g : Fin m → JointSpace n p → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin p)) :
    posPartIndices g x y = Finset.univ.filter fun i ↦ 0 < g i (WithLp.toLp 2 (x, y)) := by
  rfl

@[simp]
lemma mem_posPartIndices_iff {n p m : ℕ} {g : Fin m → JointSpace n p → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin p)} {i : Fin m} :
    i ∈ posPartIndices g x y ↔ 0 < g i (WithLp.toLp 2 (x, y)) := by
  simp [posPartIndices_def]

/-- Partial-subgradient KKT condition (`\eqref{3.4-251030}`–`\eqref{3.5-251030}`) at a solution
`x` of feasible subproblem `NLP(y)`. -/
def IsFeasiblePartialKKT {n p m : ℕ} (f : JointSpace n p → ℝ) (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin p)) (lam : Fin m → ℝ) (alpha : EuclideanSpace ℝ (Fin n))
    (xi : Fin m → EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ i : Fin m, 0 ≤ lam i) ∧
  (∀ i : Fin m, lam i * g i (WithLp.toLp 2 (x, y)) = 0) ∧
  alpha ∈ subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
    (fun z ↦ (f (WithLp.toLp 2 (z, y)) : EReal)) x ∧
  (∀ i : Fin m, xi i ∈ subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
    (fun z ↦ (g i (WithLp.toLp 2 (z, y)) : EReal)) x) ∧
  -(alpha + ∑ i : Fin m, lam i • xi i) ∈ normalCone X x

lemma isFeasiblePartialKKT_def {n p m : ℕ} (f : JointSpace n p → ℝ)
    (g : Fin m → JointSpace n p → ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin p)) (lam : Fin m → ℝ)
    (alpha : EuclideanSpace ℝ (Fin n)) (xi : Fin m → EuclideanSpace ℝ (Fin n)) :
    IsFeasiblePartialKKT f g X x y lam alpha xi ↔
      (∀ i : Fin m, 0 ≤ lam i) ∧
      (∀ i : Fin m, lam i * g i (WithLp.toLp 2 (x, y)) = 0) ∧
      alpha ∈ subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (f (WithLp.toLp 2 (z, y)) : EReal)) x ∧
      (∀ i : Fin m, xi i ∈ subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (g i (WithLp.toLp 2 (z, y)) : EReal)) x) ∧
      -(alpha + ∑ i : Fin m, lam i • xi i) ∈ normalCone X x :=
  Iff.rfl

@[simp]
lemma isFeasiblePartialKKT_iff {n p m : ℕ} {f : JointSpace n p → ℝ}
    {g : Fin m → JointSpace n p → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin p)} {lam : Fin m → ℝ}
    {alpha : EuclideanSpace ℝ (Fin n)} {xi : Fin m → EuclideanSpace ℝ (Fin n)} :
    IsFeasiblePartialKKT f g X x y lam alpha xi ↔
      (∀ i : Fin m, 0 ≤ lam i) ∧
      (∀ i : Fin m, lam i * g i (WithLp.toLp 2 (x, y)) = 0) ∧
      alpha ∈ subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (f (WithLp.toLp 2 (z, y)) : EReal)) x ∧
      (∀ i : Fin m, xi i ∈ subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (g i (WithLp.toLp 2 (z, y)) : EReal)) x) ∧
      -(alpha + ∑ i : Fin m, lam i • xi i) ∈ normalCone X x :=
  Iff.rfl

/-- Lifted joint-subgradient KKT condition (`\eqref{3.5-251030}`–`\eqref{3.6-251030}`) at a
solution `x` of `NLP(y)`. -/
def IsFeasibleKKT {n p m : ℕ} (f : JointSpace n p → ℝ) (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin p)) (lam : Fin m → ℝ) (alpha : EuclideanSpace ℝ (Fin n))
    (beta : EuclideanSpace ℝ (Fin p)) (xi : Fin m → EuclideanSpace ℝ (Fin n))
    (eta : Fin m → EuclideanSpace ℝ (Fin p)) : Prop :=
  (∀ i : Fin m, 0 ≤ lam i) ∧
  (∀ i : Fin m, lam i * g i (WithLp.toLp 2 (x, y)) = 0) ∧
  -(alpha + ∑ i : Fin m, lam i • xi i) ∈ normalCone X x ∧
  WithLp.toLp 2 (alpha, beta) ∈ subdifferential (innerₗ (JointSpace n p))
    (fun z ↦ (f z : EReal)) (WithLp.toLp 2 (x, y)) ∧
  ∀ i : Fin m, WithLp.toLp 2 (xi i, eta i) ∈
    subdifferential (innerₗ (JointSpace n p)) (fun z ↦ (g i z : EReal)) (WithLp.toLp 2 (x, y))

lemma isFeasibleKKT_def {n p m : ℕ} (f : JointSpace n p → ℝ) (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin p)) (lam : Fin m → ℝ) (alpha : EuclideanSpace ℝ (Fin n))
    (beta : EuclideanSpace ℝ (Fin p)) (xi : Fin m → EuclideanSpace ℝ (Fin n))
    (eta : Fin m → EuclideanSpace ℝ (Fin p)) :
    IsFeasibleKKT f g X x y lam alpha beta xi eta ↔
      (∀ i : Fin m, 0 ≤ lam i) ∧
      (∀ i : Fin m, lam i * g i (WithLp.toLp 2 (x, y)) = 0) ∧
      -(alpha + ∑ i : Fin m, lam i • xi i) ∈ normalCone X x ∧
      WithLp.toLp 2 (alpha, beta) ∈ subdifferential (innerₗ (JointSpace n p))
        (fun z ↦ (f z : EReal)) (WithLp.toLp 2 (x, y)) ∧
      ∀ i : Fin m, WithLp.toLp 2 (xi i, eta i) ∈
        subdifferential (innerₗ (JointSpace n p)) (fun z ↦ (g i z : EReal))
          (WithLp.toLp 2 (x, y)) :=
  Iff.rfl

@[simp]
lemma isFeasibleKKT_iff {n p m : ℕ} {f : JointSpace n p → ℝ} {g : Fin m → JointSpace n p → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin p)} {lam : Fin m → ℝ} {alpha : EuclideanSpace ℝ (Fin n)}
    {beta : EuclideanSpace ℝ (Fin p)} {xi : Fin m → EuclideanSpace ℝ (Fin n)}
    {eta : Fin m → EuclideanSpace ℝ (Fin p)} :
    IsFeasibleKKT f g X x y lam alpha beta xi eta ↔
      (∀ i : Fin m, 0 ≤ lam i) ∧
      (∀ i : Fin m, lam i * g i (WithLp.toLp 2 (x, y)) = 0) ∧
      -(alpha + ∑ i : Fin m, lam i • xi i) ∈ normalCone X x ∧
      WithLp.toLp 2 (alpha, beta) ∈ subdifferential (innerₗ (JointSpace n p))
        (fun z ↦ (f z : EReal)) (WithLp.toLp 2 (x, y)) ∧
      ∀ i : Fin m, WithLp.toLp 2 (xi i, eta i) ∈
        subdifferential (innerₗ (JointSpace n p)) (fun z ↦ (g i z : EReal))
          (WithLp.toLp 2 (x, y)) :=
  Iff.rfl

/-! ### 4. Parameters `Π_j`, `Υ_i`, `ρ_j` and Feasibility Subproblem `F(y_l)` -/

/-- Set of linear-cut directional values defining `Π_j` (`\eqref{3.23-251030}`). -/
def piSet {n p m : ℕ} (g : Fin m → JointSpace n p → ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (Y : Set (EuclideanSpace ℝ (Fin p))) (xJ : EuclideanSpace ℝ (Fin n))
    (yJ : EuclideanSpace ℝ (Fin p)) (xi : Fin m → EuclideanSpace ℝ (Fin n))
    (eta : Fin m → EuclideanSpace ℝ (Fin p)) : Set ℝ :=
  {v : ℝ | ∃ i ∈ inactiveIndices g xJ yJ, ∃ x ∈ X, ∃ y ∈ intSubset Y,
    v = ⟪WithLp.toLp 2 (xi i, eta i), WithLp.toLp 2 (x - xJ, y - yJ)⟫_ℝ}

lemma piSet_def {n p m : ℕ} (g : Fin m → JointSpace n p → ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (Y : Set (EuclideanSpace ℝ (Fin p))) (xJ : EuclideanSpace ℝ (Fin n))
    (yJ : EuclideanSpace ℝ (Fin p)) (xi : Fin m → EuclideanSpace ℝ (Fin n))
    (eta : Fin m → EuclideanSpace ℝ (Fin p)) :
    piSet g X Y xJ yJ xi eta =
      {v : ℝ | ∃ i ∈ inactiveIndices g xJ yJ, ∃ x ∈ X, ∃ y ∈ intSubset Y,
        v = ⟪WithLp.toLp 2 (xi i, eta i), WithLp.toLp 2 (x - xJ, y - yJ)⟫_ℝ} := by
  rfl

@[simp]
lemma mem_piSet_iff {n p m : ℕ} {g : Fin m → JointSpace n p → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Y : Set (EuclideanSpace ℝ (Fin p))}
    {xJ : EuclideanSpace ℝ (Fin n)} {yJ : EuclideanSpace ℝ (Fin p)}
    {xi : Fin m → EuclideanSpace ℝ (Fin n)} {eta : Fin m → EuclideanSpace ℝ (Fin p)} {v : ℝ} :
    v ∈ piSet g X Y xJ yJ xi eta ↔
      ∃ i ∈ inactiveIndices g xJ yJ, ∃ x ∈ X, ∃ y ∈ intSubset Y,
        v = ⟪WithLp.toLp 2 (xi i, eta i), WithLp.toLp 2 (x - xJ, y - yJ)⟫_ℝ :=
  Iff.rfl

/-- Parameter `Π_j := sup_{i ∈ J(x_j), (x, y) ∈ X × (Y ∩ ℤ^p)} ⟨(ξ_{j,i}, η_{j,i}),
(x - x_j, y - y_j)⟩` (`\eqref{3.23-251030}`). Well-defined as a maximum whenever `X` is compact
nonempty, `Y ∩ ℤ^p` is finite nonempty, and `J(x_j)` is nonempty. -/
noncomputable def piParam {n p m : ℕ} (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Y : Set (EuclideanSpace ℝ (Fin p)))
    (xJ : EuclideanSpace ℝ (Fin n)) (yJ : EuclideanSpace ℝ (Fin p))
    (xi : Fin m → EuclideanSpace ℝ (Fin n)) (eta : Fin m → EuclideanSpace ℝ (Fin p)) : ℝ :=
  sSup (piSet g X Y xJ yJ xi eta)

lemma piParam_def {n p m : ℕ} (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Y : Set (EuclideanSpace ℝ (Fin p)))
    (xJ : EuclideanSpace ℝ (Fin n)) (yJ : EuclideanSpace ℝ (Fin p))
    (xi : Fin m → EuclideanSpace ℝ (Fin n)) (eta : Fin m → EuclideanSpace ℝ (Fin p)) :
    piParam g X Y xJ yJ xi eta = sSup (piSet g X Y xJ yJ xi eta) := by
  rfl

/-- Value set for the convex-hull relaxation `P_i` (`\eqref{3.15-260126}`). -/
def upsilonSet {n p m : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (Y : Set (EuclideanSpace ℝ (Fin p))) (xJ : EuclideanSpace ℝ (Fin n))
    (yJ : EuclideanSpace ℝ (Fin p)) (xi : Fin m → EuclideanSpace ℝ (Fin n))
    (eta : Fin m → EuclideanSpace ℝ (Fin p)) (i : Fin m) : Set ℝ :=
  {v : ℝ | ∃ x ∈ X, ∃ y ∈ convexHull ℝ (intSubset Y),
    v = ⟪WithLp.toLp 2 (xi i, eta i), WithLp.toLp 2 (x - xJ, y - yJ)⟫_ℝ}

lemma upsilonSet_def {n p m : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (Y : Set (EuclideanSpace ℝ (Fin p))) (xJ : EuclideanSpace ℝ (Fin n))
    (yJ : EuclideanSpace ℝ (Fin p)) (xi : Fin m → EuclideanSpace ℝ (Fin n))
    (eta : Fin m → EuclideanSpace ℝ (Fin p)) (i : Fin m) :
    upsilonSet X Y xJ yJ xi eta i =
      {v : ℝ | ∃ x ∈ X, ∃ y ∈ convexHull ℝ (intSubset Y),
        v = ⟪WithLp.toLp 2 (xi i, eta i), WithLp.toLp 2 (x - xJ, y - yJ)⟫_ℝ} := by
  rfl

@[simp]
lemma mem_upsilonSet_iff {n p m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Y : Set (EuclideanSpace ℝ (Fin p))} {xJ : EuclideanSpace ℝ (Fin n)}
    {yJ : EuclideanSpace ℝ (Fin p)} {xi : Fin m → EuclideanSpace ℝ (Fin n)}
    {eta : Fin m → EuclideanSpace ℝ (Fin p)} {i : Fin m} {v : ℝ} :
    v ∈ upsilonSet X Y xJ yJ xi eta i ↔
      ∃ x ∈ X, ∃ y ∈ convexHull ℝ (intSubset Y),
        v = ⟪WithLp.toLp 2 (xi i, eta i), WithLp.toLp 2 (x - xJ, y - yJ)⟫_ℝ :=
  Iff.rfl

/-- Optimal value `Υ_i` of the convex-hull program `P_i` (`\eqref{3.15-260126}`). -/
noncomputable def upsilonParam {n p m : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (Y : Set (EuclideanSpace ℝ (Fin p))) (xJ : EuclideanSpace ℝ (Fin n))
    (yJ : EuclideanSpace ℝ (Fin p)) (xi : Fin m → EuclideanSpace ℝ (Fin n))
    (eta : Fin m → EuclideanSpace ℝ (Fin p)) (i : Fin m) : ℝ :=
  sSup (upsilonSet X Y xJ yJ xi eta i)

lemma upsilonParam_def {n p m : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (Y : Set (EuclideanSpace ℝ (Fin p))) (xJ : EuclideanSpace ℝ (Fin n))
    (yJ : EuclideanSpace ℝ (Fin p)) (xi : Fin m → EuclideanSpace ℝ (Fin n))
    (eta : Fin m → EuclideanSpace ℝ (Fin p)) (i : Fin m) :
    upsilonParam X Y xJ yJ xi eta i = sSup (upsilonSet X Y xJ yJ xi eta i) := by
  rfl

/-- Scaling parameter `ρ_j > 0` (`\eqref{3.24-251030}`): equal to
`-max_{i ∈ J(x_j)} g_i(x_j, y_j) / Π_j` when `J(x_j)` is nonempty and `Π_j > 0`, and `1`
otherwise. -/
noncomputable def rhoParam {n p m : ℕ} (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Y : Set (EuclideanSpace ℝ (Fin p)))
    (xJ : EuclideanSpace ℝ (Fin n)) (yJ : EuclideanSpace ℝ (Fin p))
    (xi : Fin m → EuclideanSpace ℝ (Fin n)) (eta : Fin m → EuclideanSpace ℝ (Fin p)) : ℝ :=
  let J := inactiveIndices g xJ yJ
  let piVal := piParam g X Y xJ yJ xi eta
  if hJ : J.Nonempty ∧ 0 < piVal then
    (-(J.sup' hJ.1 fun i ↦ g i (WithLp.toLp 2 (xJ, yJ)))) / piVal
  else 1

lemma rhoParam_def {n p m : ℕ} (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Y : Set (EuclideanSpace ℝ (Fin p)))
    (xJ : EuclideanSpace ℝ (Fin n)) (yJ : EuclideanSpace ℝ (Fin p))
    (xi : Fin m → EuclideanSpace ℝ (Fin n)) (eta : Fin m → EuclideanSpace ℝ (Fin p)) :
    rhoParam g X Y xJ yJ xi eta =
      let J := inactiveIndices g xJ yJ
      let piVal := piParam g X Y xJ yJ xi eta
      if hJ : J.Nonempty ∧ 0 < piVal then
        (-(J.sup' hJ.1 fun i ↦ g i (WithLp.toLp 2 (xJ, yJ)))) / piVal
      else 1 := by
  rfl

/-- Feasible set of the slack feasibility program `F(y_l)` (`\eqref{3.11-251031}`). -/
def feasSlackSet {n p m : ℕ} (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (yL : EuclideanSpace ℝ (Fin p)) :
    Set (EuclideanSpace ℝ (Fin n) × (Fin m → ℝ)) :=
  {p | p.1 ∈ X ∧ ∀ i : Fin m, g i (WithLp.toLp 2 (p.1, yL)) ≤ p.2 i ∧ 0 ≤ p.2 i}

lemma feasSlackSet_def {n p m : ℕ} (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (yL : EuclideanSpace ℝ (Fin p)) :
    feasSlackSet g X yL =
      {p | p.1 ∈ X ∧ ∀ i : Fin m, g i (WithLp.toLp 2 (p.1, yL)) ≤ p.2 i ∧ 0 ≤ p.2 i} := by
  rfl

@[simp]
lemma mem_feasSlackSet_iff {n p m : ℕ} {g : Fin m → JointSpace n p → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {yL : EuclideanSpace ℝ (Fin p)}
    {q : EuclideanSpace ℝ (Fin n) × (Fin m → ℝ)} :
    q ∈ feasSlackSet g X yL ↔
      q.1 ∈ X ∧ ∀ i : Fin m, g i (WithLp.toLp 2 (q.1, yL)) ≤ q.2 i ∧ 0 ≤ q.2 i :=
  Iff.rfl

/-- Penalty objective `∑ i, max (g_i(x, y_l)) 0` of `F(y_l)'` (lines 687–697). -/
def infeasPenaltyObj {n p m : ℕ} (g : Fin m → JointSpace n p → ℝ)
    (yL : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin m, max (g i (WithLp.toLp 2 (x, yL))) 0

lemma infeasPenaltyObj_def {n p m : ℕ} (g : Fin m → JointSpace n p → ℝ)
    (yL : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin n)) :
    infeasPenaltyObj g yL x = ∑ i : Fin m, max (g i (WithLp.toLp 2 (x, yL))) 0 := by
  rfl

@[simp]
lemma infeasPenaltyObj_apply {n p m : ℕ} (g : Fin m → JointSpace n p → ℝ)
    (yL : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin n)) :
    infeasPenaltyObj g yL x = ∑ i : Fin m, max (g i (WithLp.toLp 2 (x, yL))) 0 := by
  rfl

/-- Optimality predicate for `x_l ∈ X` solving `F(y_l)'` (lines 687–697). -/
def IsInfeasOpt {n p m : ℕ} (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (yL : EuclideanSpace ℝ (Fin p))
    (xL : EuclideanSpace ℝ (Fin n)) : Prop :=
  xL ∈ X ∧ IsMinOn (infeasPenaltyObj g yL) X xL

lemma isInfeasOpt_def {n p m : ℕ} (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (yL : EuclideanSpace ℝ (Fin p))
    (xL : EuclideanSpace ℝ (Fin n)) :
    IsInfeasOpt g X yL xL ↔ xL ∈ X ∧ IsMinOn (infeasPenaltyObj g yL) X xL :=
  Iff.rfl

@[simp]
lemma isInfeasOpt_iff {n p m : ℕ} {g : Fin m → JointSpace n p → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {yL : EuclideanSpace ℝ (Fin p)}
    {xL : EuclideanSpace ℝ (Fin n)} :
    IsInfeasOpt g X yL xL ↔ xL ∈ X ∧ IsMinOn (infeasPenaltyObj g yL) X xL :=
  Iff.rfl

/-- KKT conditions (`\eqref{3.16-201031}`, `\eqref{3.16-251030}`, `\eqref{3.17-251030}`) at a
minimizer `x_l ∈ X` of `F(y_l)'`. -/
def IsInfeasibleKKT {n p m : ℕ} (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (xL : EuclideanSpace ℝ (Fin n))
    (yL : EuclideanSpace ℝ (Fin p)) (lam : Fin m → ℝ)
    (xi : Fin m → EuclideanSpace ℝ (Fin n)) (eta : Fin m → EuclideanSpace ℝ (Fin p)) : Prop :=
  (∀ i : Fin m, g i (WithLp.toLp 2 (xL, yL)) < 0 → lam i = 0) ∧
  (∀ i : Fin m, 0 < g i (WithLp.toLp 2 (xL, yL)) → lam i = 1) ∧
  (∀ i : Fin m, g i (WithLp.toLp 2 (xL, yL)) = 0 → lam i ∈ Set.Icc (0 : ℝ) 1) ∧
  -(∑ i : Fin m, lam i • xi i) ∈ normalCone X xL ∧
  ∀ i : Fin m, WithLp.toLp 2 (xi i, eta i) ∈
    subdifferential (innerₗ (JointSpace n p)) (fun z ↦ (g i z : EReal)) (WithLp.toLp 2 (xL, yL))

lemma isInfeasibleKKT_def {n p m : ℕ} (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (xL : EuclideanSpace ℝ (Fin n))
    (yL : EuclideanSpace ℝ (Fin p)) (lam : Fin m → ℝ)
    (xi : Fin m → EuclideanSpace ℝ (Fin n)) (eta : Fin m → EuclideanSpace ℝ (Fin p)) :
    IsInfeasibleKKT g X xL yL lam xi eta ↔
      (∀ i : Fin m, g i (WithLp.toLp 2 (xL, yL)) < 0 → lam i = 0) ∧
      (∀ i : Fin m, 0 < g i (WithLp.toLp 2 (xL, yL)) → lam i = 1) ∧
      (∀ i : Fin m, g i (WithLp.toLp 2 (xL, yL)) = 0 → lam i ∈ Set.Icc (0 : ℝ) 1) ∧
      -(∑ i : Fin m, lam i • xi i) ∈ normalCone X xL ∧
      ∀ i : Fin m, WithLp.toLp 2 (xi i, eta i) ∈
        subdifferential (innerₗ (JointSpace n p)) (fun z ↦ (g i z : EReal))
          (WithLp.toLp 2 (xL, yL)) :=
  Iff.rfl

@[simp]
lemma isInfeasibleKKT_iff {n p m : ℕ} {g : Fin m → JointSpace n p → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {xL : EuclideanSpace ℝ (Fin n)}
    {yL : EuclideanSpace ℝ (Fin p)} {lam : Fin m → ℝ}
    {xi : Fin m → EuclideanSpace ℝ (Fin n)} {eta : Fin m → EuclideanSpace ℝ (Fin p)} :
    IsInfeasibleKKT g X xL yL lam xi eta ↔
      (∀ i : Fin m, g i (WithLp.toLp 2 (xL, yL)) < 0 → lam i = 0) ∧
      (∀ i : Fin m, 0 < g i (WithLp.toLp 2 (xL, yL)) → lam i = 1) ∧
      (∀ i : Fin m, g i (WithLp.toLp 2 (xL, yL)) = 0 → lam i ∈ Set.Icc (0 : ℝ) 1) ∧
      -(∑ i : Fin m, lam i • xi i) ∈ normalCone X xL ∧
      ∀ i : Fin m, WithLp.toLp 2 (xi i, eta i) ∈
        subdifferential (innerₗ (JointSpace n p)) (fun z ↦ (g i z : EReal))
          (WithLp.toLp 2 (xL, yL)) :=
  Iff.rfl

/-! ### 5. Master Programs `(3.25-251030)`, `(MP)` `(3.28-251030)`, and `MP(T^k, S^k)` `(4.1a)` -/

/-- Feasible set of the feasible-branch MILP reformulation (`\eqref{3.25-251030}`). -/
def feasMILPSet {n p m : ℕ} (f : JointSpace n p → ℝ) (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Y : Set (EuclideanSpace ℝ (Fin p)))
    (xT : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (alpha : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (beta : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (xi : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin n))
    (eta : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin p))
    (rho : EuclideanSpace ℝ (Fin p) → ℝ) :
    Set (JointSpace n p × ℝ) :=
  {q | q.1.fst ∈ X ∧ q.1.snd ∈ feasibleYSet g X Y ∧
    (∀ yJ ∈ feasibleYSet g X Y,
      f (WithLp.toLp 2 (xT yJ, yJ)) +
        ⟪WithLp.toLp 2 (alpha yJ, beta yJ),
          WithLp.toLp 2 (q.1.fst - xT yJ, q.1.snd - yJ)⟫_ℝ ≤ q.2) ∧
    (∀ yJ ∈ feasibleYSet g X Y, ∀ i : Fin m,
      g i (WithLp.toLp 2 (xT yJ, yJ)) +
        rho yJ * ⟪WithLp.toLp 2 (xi yJ i, eta yJ i),
          WithLp.toLp 2 (q.1.fst - xT yJ, q.1.snd - yJ)⟫_ℝ ≤ 0)}

lemma feasMILPSet_def {n p m : ℕ} (f : JointSpace n p → ℝ) (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Y : Set (EuclideanSpace ℝ (Fin p)))
    (xT : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (alpha : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (beta : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (xi : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin n))
    (eta : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin p))
    (rho : EuclideanSpace ℝ (Fin p) → ℝ) :
    feasMILPSet f g X Y xT alpha beta xi eta rho =
      {q | q.1.fst ∈ X ∧ q.1.snd ∈ feasibleYSet g X Y ∧
        (∀ yJ ∈ feasibleYSet g X Y,
          f (WithLp.toLp 2 (xT yJ, yJ)) +
            ⟪WithLp.toLp 2 (alpha yJ, beta yJ),
              WithLp.toLp 2 (q.1.fst - xT yJ, q.1.snd - yJ)⟫_ℝ ≤ q.2) ∧
        (∀ yJ ∈ feasibleYSet g X Y, ∀ i : Fin m,
          g i (WithLp.toLp 2 (xT yJ, yJ)) +
            rho yJ * ⟪WithLp.toLp 2 (xi yJ i, eta yJ i),
              WithLp.toLp 2 (q.1.fst - xT yJ, q.1.snd - yJ)⟫_ℝ ≤ 0)} := by
  rfl

@[simp]
lemma mem_feasMILPSet_iff {n p m : ℕ} {f : JointSpace n p → ℝ} {g : Fin m → JointSpace n p → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Y : Set (EuclideanSpace ℝ (Fin p))}
    {xT : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    {alpha : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    {beta : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {xi : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin n)}
    {eta : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin p)}
    {rho : EuclideanSpace ℝ (Fin p) → ℝ} {q : JointSpace n p × ℝ} :
    q ∈ feasMILPSet f g X Y xT alpha beta xi eta rho ↔
      q.1.fst ∈ X ∧ q.1.snd ∈ feasibleYSet g X Y ∧
        (∀ yJ ∈ feasibleYSet g X Y,
          f (WithLp.toLp 2 (xT yJ, yJ)) +
            ⟪WithLp.toLp 2 (alpha yJ, beta yJ),
              WithLp.toLp 2 (q.1.fst - xT yJ, q.1.snd - yJ)⟫_ℝ ≤ q.2) ∧
        (∀ yJ ∈ feasibleYSet g X Y, ∀ i : Fin m,
          g i (WithLp.toLp 2 (xT yJ, yJ)) +
            rho yJ * ⟪WithLp.toLp 2 (xi yJ i, eta yJ i),
              WithLp.toLp 2 (q.1.fst - xT yJ, q.1.snd - yJ)⟫_ℝ ≤ 0) :=
  Iff.rfl

/-- Optimality predicate for `(x, y, θ)` in `\eqref{3.25-251030}`. -/
def IsFeasMILPOptimal {n p m : ℕ} (f : JointSpace n p → ℝ) (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Y : Set (EuclideanSpace ℝ (Fin p)))
    (xT : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (alpha : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (beta : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (xi : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin n))
    (eta : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin p))
    (rho : EuclideanSpace ℝ (Fin p) → ℝ) (q : JointSpace n p × ℝ) : Prop :=
  q ∈ feasMILPSet f g X Y xT alpha beta xi eta rho ∧
    IsMinOn Prod.snd (feasMILPSet f g X Y xT alpha beta xi eta rho) q

lemma isFeasMILPOptimal_def {n p m : ℕ} (f : JointSpace n p → ℝ) (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Y : Set (EuclideanSpace ℝ (Fin p)))
    (xT : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (alpha : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (beta : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (xi : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin n))
    (eta : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin p))
    (rho : EuclideanSpace ℝ (Fin p) → ℝ) (q : JointSpace n p × ℝ) :
    IsFeasMILPOptimal f g X Y xT alpha beta xi eta rho q ↔
      q ∈ feasMILPSet f g X Y xT alpha beta xi eta rho ∧
        IsMinOn Prod.snd (feasMILPSet f g X Y xT alpha beta xi eta rho) q :=
  Iff.rfl

@[simp]
lemma isFeasMILPOptimal_iff {n p m : ℕ} {f : JointSpace n p → ℝ} {g : Fin m → JointSpace n p → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Y : Set (EuclideanSpace ℝ (Fin p))}
    {xT : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    {alpha : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    {beta : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {xi : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin n)}
    {eta : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin p)}
    {rho : EuclideanSpace ℝ (Fin p) → ℝ} {q : JointSpace n p × ℝ} :
    IsFeasMILPOptimal f g X Y xT alpha beta xi eta rho q ↔
      q ∈ feasMILPSet f g X Y xT alpha beta xi eta rho ∧
        IsMinOn Prod.snd (feasMILPSet f g X Y xT alpha beta xi eta rho) q :=
  Iff.rfl

/-- Extended-real optimal value of `\eqref{3.25-251030}`. -/
noncomputable def feasMILPOptVal {n p m : ℕ} (f : JointSpace n p → ℝ)
    (g : Fin m → JointSpace n p → ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (Y : Set (EuclideanSpace ℝ (Fin p)))
    (xT : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (alpha : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (beta : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (xi : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin n))
    (eta : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin p))
    (rho : EuclideanSpace ℝ (Fin p) → ℝ) : EReal :=
  ⨅ q ∈ feasMILPSet f g X Y xT alpha beta xi eta rho, (q.2 : EReal)

lemma feasMILPOptVal_def {n p m : ℕ} (f : JointSpace n p → ℝ) (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Y : Set (EuclideanSpace ℝ (Fin p)))
    (xT : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (alpha : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (beta : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (xi : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin n))
    (eta : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin p))
    (rho : EuclideanSpace ℝ (Fin p) → ℝ) :
    feasMILPOptVal f g X Y xT alpha beta xi eta rho =
      ⨅ q ∈ feasMILPSet f g X Y xT alpha beta xi eta rho, (q.2 : EReal) := by
  rfl

lemma feasMILPOptVal_eq_coe_of_optimal {n p m : ℕ} {f : JointSpace n p → ℝ}
    {g : Fin m → JointSpace n p → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Y : Set (EuclideanSpace ℝ (Fin p))}
    {xT : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    {alpha : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    {beta : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {xi : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin n)}
    {eta : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin p)}
    {rho : EuclideanSpace ℝ (Fin p) → ℝ} {q : JointSpace n p × ℝ}
    (hq : IsFeasMILPOptimal f g X Y xT alpha beta xi eta rho q) :
    feasMILPOptVal f g X Y xT alpha beta xi eta rho = (q.2 : EReal) :=
  le_antisymm (iInf₂_le q hq.1) (le_iInf₂_iff.2 fun _ hr ↦ EReal.coe_le_coe_iff.2 (hq.2 hr))

/-- Feasible set of the full master MILP `(MP)` (`\eqref{3.28-251030}`). -/
def mpSet {n p m : ℕ} (f : JointSpace n p → ℝ) (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Y : Set (EuclideanSpace ℝ (Fin p)))
    (xT : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (alpha : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (beta : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (xiT : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin n))
    (etaT : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin p))
    (rho : EuclideanSpace ℝ (Fin p) → ℝ)
    (xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (xiS : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin n))
    (etaS : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin p)) :
    Set (JointSpace n p × ℝ) :=
  {q | q.1.fst ∈ X ∧ q.1.snd ∈ intSubset Y ∧
    (∀ yJ ∈ feasibleYSet g X Y,
      f (WithLp.toLp 2 (xT yJ, yJ)) +
        ⟪WithLp.toLp 2 (alpha yJ, beta yJ),
          WithLp.toLp 2 (q.1.fst - xT yJ, q.1.snd - yJ)⟫_ℝ ≤ q.2) ∧
    (∀ yJ ∈ feasibleYSet g X Y, ∀ i : Fin m,
      g i (WithLp.toLp 2 (xT yJ, yJ)) +
        rho yJ * ⟪WithLp.toLp 2 (xiT yJ i, etaT yJ i),
          WithLp.toLp 2 (q.1.fst - xT yJ, q.1.snd - yJ)⟫_ℝ ≤ 0) ∧
    (∀ yL ∈ infeasibleYSet g X Y, ∀ i : Fin m,
      g i (WithLp.toLp 2 (xS yL, yL)) +
        ⟪WithLp.toLp 2 (xiS yL i, etaS yL i),
          WithLp.toLp 2 (q.1.fst - xS yL, q.1.snd - yL)⟫_ℝ ≤ 0)}

lemma mpSet_def {n p m : ℕ} (f : JointSpace n p → ℝ) (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Y : Set (EuclideanSpace ℝ (Fin p)))
    (xT : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (alpha : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (beta : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (xiT : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin n))
    (etaT : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin p))
    (rho : EuclideanSpace ℝ (Fin p) → ℝ)
    (xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (xiS : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin n))
    (etaS : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin p)) :
    mpSet f g X Y xT alpha beta xiT etaT rho xS xiS etaS =
      {q | q.1.fst ∈ X ∧ q.1.snd ∈ intSubset Y ∧
        (∀ yJ ∈ feasibleYSet g X Y,
          f (WithLp.toLp 2 (xT yJ, yJ)) +
            ⟪WithLp.toLp 2 (alpha yJ, beta yJ),
              WithLp.toLp 2 (q.1.fst - xT yJ, q.1.snd - yJ)⟫_ℝ ≤ q.2) ∧
        (∀ yJ ∈ feasibleYSet g X Y, ∀ i : Fin m,
          g i (WithLp.toLp 2 (xT yJ, yJ)) +
            rho yJ * ⟪WithLp.toLp 2 (xiT yJ i, etaT yJ i),
              WithLp.toLp 2 (q.1.fst - xT yJ, q.1.snd - yJ)⟫_ℝ ≤ 0) ∧
        (∀ yL ∈ infeasibleYSet g X Y, ∀ i : Fin m,
          g i (WithLp.toLp 2 (xS yL, yL)) +
            ⟪WithLp.toLp 2 (xiS yL i, etaS yL i),
              WithLp.toLp 2 (q.1.fst - xS yL, q.1.snd - yL)⟫_ℝ ≤ 0)} := by
  rfl

@[simp]
lemma mem_mpSet_iff {n p m : ℕ} {f : JointSpace n p → ℝ} {g : Fin m → JointSpace n p → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Y : Set (EuclideanSpace ℝ (Fin p))}
    {xT : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    {alpha : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    {beta : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {xiT : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin n)}
    {etaT : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin p)}
    {rho : EuclideanSpace ℝ (Fin p) → ℝ}
    {xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    {xiS : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin n)}
    {etaS : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin p)}
    {q : JointSpace n p × ℝ} :
    q ∈ mpSet f g X Y xT alpha beta xiT etaT rho xS xiS etaS ↔
      q.1.fst ∈ X ∧ q.1.snd ∈ intSubset Y ∧
        (∀ yJ ∈ feasibleYSet g X Y,
          f (WithLp.toLp 2 (xT yJ, yJ)) +
            ⟪WithLp.toLp 2 (alpha yJ, beta yJ),
              WithLp.toLp 2 (q.1.fst - xT yJ, q.1.snd - yJ)⟫_ℝ ≤ q.2) ∧
        (∀ yJ ∈ feasibleYSet g X Y, ∀ i : Fin m,
          g i (WithLp.toLp 2 (xT yJ, yJ)) +
            rho yJ * ⟪WithLp.toLp 2 (xiT yJ i, etaT yJ i),
              WithLp.toLp 2 (q.1.fst - xT yJ, q.1.snd - yJ)⟫_ℝ ≤ 0) ∧
        (∀ yL ∈ infeasibleYSet g X Y, ∀ i : Fin m,
          g i (WithLp.toLp 2 (xS yL, yL)) +
            ⟪WithLp.toLp 2 (xiS yL i, etaS yL i),
              WithLp.toLp 2 (q.1.fst - xS yL, q.1.snd - yL)⟫_ℝ ≤ 0) :=
  Iff.rfl

/-- Optimality predicate for `(x, y, θ)` in `(MP)` (`\eqref{3.28-251030}`). -/
def IsMPOptimal {n p m : ℕ} (f : JointSpace n p → ℝ) (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Y : Set (EuclideanSpace ℝ (Fin p)))
    (xT : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (alpha : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (beta : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (xiT : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin n))
    (etaT : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin p))
    (rho : EuclideanSpace ℝ (Fin p) → ℝ)
    (xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (xiS : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin n))
    (etaS : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin p))
    (q : JointSpace n p × ℝ) : Prop :=
  q ∈ mpSet f g X Y xT alpha beta xiT etaT rho xS xiS etaS ∧
    IsMinOn Prod.snd (mpSet f g X Y xT alpha beta xiT etaT rho xS xiS etaS) q

lemma isMPOptimal_def {n p m : ℕ} (f : JointSpace n p → ℝ) (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Y : Set (EuclideanSpace ℝ (Fin p)))
    (xT : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (alpha : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (beta : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (xiT : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin n))
    (etaT : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin p))
    (rho : EuclideanSpace ℝ (Fin p) → ℝ)
    (xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (xiS : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin n))
    (etaS : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin p))
    (q : JointSpace n p × ℝ) :
    IsMPOptimal f g X Y xT alpha beta xiT etaT rho xS xiS etaS q ↔
      q ∈ mpSet f g X Y xT alpha beta xiT etaT rho xS xiS etaS ∧
        IsMinOn Prod.snd (mpSet f g X Y xT alpha beta xiT etaT rho xS xiS etaS) q :=
  Iff.rfl

@[simp]
lemma isMPOptimal_iff {n p m : ℕ} {f : JointSpace n p → ℝ} {g : Fin m → JointSpace n p → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Y : Set (EuclideanSpace ℝ (Fin p))}
    {xT : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    {alpha : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    {beta : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {xiT : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin n)}
    {etaT : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin p)}
    {rho : EuclideanSpace ℝ (Fin p) → ℝ}
    {xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    {xiS : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin n)}
    {etaS : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin p)}
    {q : JointSpace n p × ℝ} :
    IsMPOptimal f g X Y xT alpha beta xiT etaT rho xS xiS etaS q ↔
      q ∈ mpSet f g X Y xT alpha beta xiT etaT rho xS xiS etaS ∧
        IsMinOn Prod.snd (mpSet f g X Y xT alpha beta xiT etaT rho xS xiS etaS) q :=
  Iff.rfl

/-- Extended-real optimal value of `(MP)` (`\eqref{3.28-251030}`). -/
noncomputable def mpOptVal {n p m : ℕ} (f : JointSpace n p → ℝ) (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Y : Set (EuclideanSpace ℝ (Fin p)))
    (xT : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (alpha : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (beta : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (xiT : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin n))
    (etaT : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin p))
    (rho : EuclideanSpace ℝ (Fin p) → ℝ)
    (xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (xiS : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin n))
    (etaS : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin p)) : EReal :=
  ⨅ q ∈ mpSet f g X Y xT alpha beta xiT etaT rho xS xiS etaS, (q.2 : EReal)

lemma mpOptVal_def {n p m : ℕ} (f : JointSpace n p → ℝ) (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Y : Set (EuclideanSpace ℝ (Fin p)))
    (xT : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (alpha : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (beta : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (xiT : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin n))
    (etaT : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin p))
    (rho : EuclideanSpace ℝ (Fin p) → ℝ)
    (xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (xiS : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin n))
    (etaS : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin p)) :
    mpOptVal f g X Y xT alpha beta xiT etaT rho xS xiS etaS =
      ⨅ q ∈ mpSet f g X Y xT alpha beta xiT etaT rho xS xiS etaS, (q.2 : EReal) := by
  rfl

lemma mpOptVal_eq_coe_of_optimal {n p m : ℕ} {f : JointSpace n p → ℝ}
    {g : Fin m → JointSpace n p → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Y : Set (EuclideanSpace ℝ (Fin p))}
    {xT : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    {alpha : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    {beta : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {xiT : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin n)}
    {etaT : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin p)}
    {rho : EuclideanSpace ℝ (Fin p) → ℝ}
    {xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    {xiS : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin n)}
    {etaS : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin p)}
    {q : JointSpace n p × ℝ}
    (hq : IsMPOptimal f g X Y xT alpha beta xiT etaT rho xS xiS etaS q) :
    mpOptVal f g X Y xT alpha beta xiT etaT rho xS xiS etaS = (q.2 : EReal) :=
  le_antisymm (iInf₂_le q hq.1) (le_iInf₂_iff.2 fun _ hr ↦ EReal.coe_le_coe_iff.2 (hq.2 hr))

/-- Upper bound `UBD^k := min {f(x_j, y_j) : y_j ∈ T^k}` (equal to `⊤` when `T^k = ∅`, line 894). -/
noncomputable def ubdVal {n p : ℕ} (f : JointSpace n p → ℝ)
    (xT : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (Tk : Finset (EuclideanSpace ℝ (Fin p))) : EReal :=
  ⨅ yJ ∈ Tk, (f (WithLp.toLp 2 (xT yJ, yJ)) : EReal)

lemma ubdVal_def {n p : ℕ} (f : JointSpace n p → ℝ)
    (xT : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (Tk : Finset (EuclideanSpace ℝ (Fin p))) :
    ubdVal f xT Tk = ⨅ yJ ∈ Tk, (f (WithLp.toLp 2 (xT yJ, yJ)) : EReal) := by
  rfl

lemma ubdVal_empty {n p : ℕ} (f : JointSpace n p → ℝ)
    (xT : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)) :
    ubdVal f xT ∅ = ⊤ := by
  simp [ubdVal_def]

lemma ubdVal_le {n p : ℕ} (f : JointSpace n p → ℝ)
    (xT : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    {Tk : Finset (EuclideanSpace ℝ (Fin p))} {yJ : EuclideanSpace ℝ (Fin p)} (hy : yJ ∈ Tk) :
    ubdVal f xT Tk ≤ (f (WithLp.toLp 2 (xT yJ, yJ)) : EReal) :=
  iInf₂_le yJ hy

lemma lt_ubdVal_iff {n p : ℕ} {f : JointSpace n p → ℝ}
    {xT : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    {Tk : Finset (EuclideanSpace ℝ (Fin p))} {θ : ℝ} :
    (θ : EReal) < ubdVal f xT Tk ↔
      ∀ yJ ∈ Tk, θ < f (WithLp.toLp 2 (xT yJ, yJ)) := by
  constructor
  · intro h yJ hyJ
    exact EReal.coe_lt_coe_iff.1 (lt_of_lt_of_le h (ubdVal_le f xT hyJ))
  · intro h
    by_cases hne : Tk.Nonempty
    · obtain ⟨y₀, hy₀, hmin⟩ := Tk.exists_min_image (fun yJ ↦ f (WithLp.toLp 2 (xT yJ, yJ))) hne
      have hle : (f (WithLp.toLp 2 (xT y₀, y₀)) : EReal) ≤ ubdVal f xT Tk := by
        rw [ubdVal_def]
        exact le_iInf₂_iff.2 fun y hy ↦ EReal.coe_le_coe_iff.2 (hmin y hy)
      exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 (h y₀ hy₀)) hle
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne, ubdVal_empty]
      exact EReal.coe_lt_top θ

/-- Feasible set of the relaxed master program `MP(T^k, S^k)` (`\eqref{4.1a}`). -/
def relaxedMPSet {n p m : ℕ} (f : JointSpace n p → ℝ) (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Y : Set (EuclideanSpace ℝ (Fin p)))
    (Tk Sk : Finset (EuclideanSpace ℝ (Fin p)))
    (xT : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (alpha : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (beta : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (xiT : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin n))
    (etaT : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin p))
    (rho : EuclideanSpace ℝ (Fin p) → ℝ)
    (xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (xiS : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin n))
    (etaS : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin p)) :
    Set (JointSpace n p × ℝ) :=
  {q | q.1.fst ∈ X ∧ q.1.snd ∈ intSubset Y ∧
    (q.2 : EReal) < ubdVal f xT Tk ∧
    (∀ yJ ∈ Tk,
      f (WithLp.toLp 2 (xT yJ, yJ)) +
        ⟪WithLp.toLp 2 (alpha yJ, beta yJ),
          WithLp.toLp 2 (q.1.fst - xT yJ, q.1.snd - yJ)⟫_ℝ ≤ q.2) ∧
    (∀ yJ ∈ Tk, ∀ i : Fin m,
      g i (WithLp.toLp 2 (xT yJ, yJ)) +
        rho yJ * ⟪WithLp.toLp 2 (xiT yJ i, etaT yJ i),
          WithLp.toLp 2 (q.1.fst - xT yJ, q.1.snd - yJ)⟫_ℝ ≤ 0) ∧
    (∀ yL ∈ Sk, ∀ i : Fin m,
      g i (WithLp.toLp 2 (xS yL, yL)) +
        ⟪WithLp.toLp 2 (xiS yL i, etaS yL i),
          WithLp.toLp 2 (q.1.fst - xS yL, q.1.snd - yL)⟫_ℝ ≤ 0)}

lemma relaxedMPSet_def {n p m : ℕ} (f : JointSpace n p → ℝ) (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Y : Set (EuclideanSpace ℝ (Fin p)))
    (Tk Sk : Finset (EuclideanSpace ℝ (Fin p)))
    (xT : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (alpha : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (beta : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (xiT : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin n))
    (etaT : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin p))
    (rho : EuclideanSpace ℝ (Fin p) → ℝ)
    (xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (xiS : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin n))
    (etaS : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin p)) :
    relaxedMPSet f g X Y Tk Sk xT alpha beta xiT etaT rho xS xiS etaS =
      {q | q.1.fst ∈ X ∧ q.1.snd ∈ intSubset Y ∧
        (q.2 : EReal) < ubdVal f xT Tk ∧
        (∀ yJ ∈ Tk,
          f (WithLp.toLp 2 (xT yJ, yJ)) +
            ⟪WithLp.toLp 2 (alpha yJ, beta yJ),
              WithLp.toLp 2 (q.1.fst - xT yJ, q.1.snd - yJ)⟫_ℝ ≤ q.2) ∧
        (∀ yJ ∈ Tk, ∀ i : Fin m,
          g i (WithLp.toLp 2 (xT yJ, yJ)) +
            rho yJ * ⟪WithLp.toLp 2 (xiT yJ i, etaT yJ i),
              WithLp.toLp 2 (q.1.fst - xT yJ, q.1.snd - yJ)⟫_ℝ ≤ 0) ∧
        (∀ yL ∈ Sk, ∀ i : Fin m,
          g i (WithLp.toLp 2 (xS yL, yL)) +
            ⟪WithLp.toLp 2 (xiS yL i, etaS yL i),
              WithLp.toLp 2 (q.1.fst - xS yL, q.1.snd - yL)⟫_ℝ ≤ 0)} := by
  rfl

@[simp]
lemma mem_relaxedMPSet_iff {n p m : ℕ} {f : JointSpace n p → ℝ} {g : Fin m → JointSpace n p → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Y : Set (EuclideanSpace ℝ (Fin p))}
    {Tk Sk : Finset (EuclideanSpace ℝ (Fin p))}
    {xT : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    {alpha : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    {beta : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {xiT : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin n)}
    {etaT : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin p)}
    {rho : EuclideanSpace ℝ (Fin p) → ℝ}
    {xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    {xiS : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin n)}
    {etaS : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin p)}
    {q : JointSpace n p × ℝ} :
    q ∈ relaxedMPSet f g X Y Tk Sk xT alpha beta xiT etaT rho xS xiS etaS ↔
      q.1.fst ∈ X ∧ q.1.snd ∈ intSubset Y ∧
        (q.2 : EReal) < ubdVal f xT Tk ∧
        (∀ yJ ∈ Tk,
          f (WithLp.toLp 2 (xT yJ, yJ)) +
            ⟪WithLp.toLp 2 (alpha yJ, beta yJ),
              WithLp.toLp 2 (q.1.fst - xT yJ, q.1.snd - yJ)⟫_ℝ ≤ q.2) ∧
        (∀ yJ ∈ Tk, ∀ i : Fin m,
          g i (WithLp.toLp 2 (xT yJ, yJ)) +
            rho yJ * ⟪WithLp.toLp 2 (xiT yJ i, etaT yJ i),
              WithLp.toLp 2 (q.1.fst - xT yJ, q.1.snd - yJ)⟫_ℝ ≤ 0) ∧
        (∀ yL ∈ Sk, ∀ i : Fin m,
          g i (WithLp.toLp 2 (xS yL, yL)) +
            ⟪WithLp.toLp 2 (xiS yL i, etaS yL i),
              WithLp.toLp 2 (q.1.fst - xS yL, q.1.snd - yL)⟫_ℝ ≤ 0) :=
  Iff.rfl

end Papers.arxiv_2602_04122
