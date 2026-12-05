module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Trélat, Matteo Pouillat, "ZFLean: a
   framework for set-level mathematics in Lean", arXiv:2604.24195,
   https://arxiv.org/abs/2604.24195. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24195.Pairs

/-!
# A Relational Calculus in ZFC

This module formalizes Section 3 (`sec:rel`) of Vincent Trélat and Matteo Pouillat, "ZFLean: a
framework for set-level mathematics in Lean" (`arXiv:2604.24195`).

## Main definitions

* `Papers.arxiv_2604_24195.relId`: identity relation $\mathds{1}_A$ on a set $A$.
* `Papers.arxiv_2604_24195.relConverse`: converse relation $R^{-1} \subseteq B \times A$.
* `Papers.arxiv_2604_24195.relComp`: relational composition $S \circ R \subseteq A \times C$.
* `Papers.arxiv_2604_24195.relDom`, `relRange`, `relImage`: domain, range, and image of a
  relation.
* `Papers.arxiv_2604_24195.IsPFunc`, `IsInjective`, `IsSurjective`, `IsBijective`: functional,
  injective, surjective, and bijective predicates on ZFC sets.
* `Papers.arxiv_2604_24195.fapply`: noncomputable application of a partial function to an element
  of its domain.
* `Papers.arxiv_2604_24195.zlambda`: set-level $\lambda$-abstraction
  $\{(x, y) \in A \times B \mid y = e(x)\}$.

## Main results

* Associativity, identity, converse involution, and image-composition laws of the relational
  calculus (`relComp_assoc`, `relComp_relId_left`, `relComp_relId_right`,
  `relConverse_relConverse`, `relConverse_relComp`, `relImage_relComp`).
* Closure and simplification lemmas from Section 3 (`subset_prod_inv`, `isPFunc_relId`,
  `isFunc_relComp`, `relImage_empty`, `relRange_relId`, `relImage_converse_self_of_bijective`).
* Theorem `thm:lambda`: `lambda_spec`, `lambda_ext_iff` (together with
  `lambda_ext_iff_counterexample` showing necessity of codomain closure), `fapply_lambda`, and
  `lambda_eta`.
* Example `ex:func-ext`: `isFunc_ext_iff` proved by $\eta$-expansion and $\lambda$-extensionality.
-/

public section

namespace Papers.arxiv_2604_24195

open scoped ZFSet

universe u

/-! ### Basic Relational Operations (`def:rel-basic`, `def:dom-range-image`) -/

/-- Identity relation $\mathds{1}_A = \{ x \in A \times A \mid \pi_1(x) = \pi_2(x) \}$
(`def:rel-basic`). -/
noncomputable def relId (A : ZFSet.{u}) : ZFSet.{u} :=
  (A.prod A).sep fun x ↦ fst x = snd x

/-- Converse relation $R^{-1} \subseteq B \times A$ of a relation $R \subseteq A \times B$
(`def:rel-basic`). -/
def relConverse (A B R : ZFSet.{u}) : ZFSet.{u} :=
  (B.prod A).sep fun z ↦ ∃ x ∈ A, ∃ y ∈ B, z = y.pair x ∧ x.pair y ∈ R

/-- Relational composition $S \circ R \subseteq A \times C$ for $R \subseteq A \times B$ and
$S \subseteq B \times C$ (`def:rel-basic`). -/
def relComp (A B C S R : ZFSet.{u}) : ZFSet.{u} :=
  (A.prod C).sep fun w ↦
    ∃ x ∈ A, ∃ z ∈ C, w = x.pair z ∧ ∃ y ∈ B, x.pair y ∈ R ∧ y.pair z ∈ S

/-- Domain $\mathsf{Dom}(R) = \{ x \in A \mid \exists y \in B, (x, y) \in R \}$
(`def:dom-range-image`). -/
def relDom (A B R : ZFSet.{u}) : ZFSet.{u} :=
  A.sep fun x ↦ ∃ y ∈ B, x.pair y ∈ R

/-- Range $\mathsf{Range}(R) = \{ y \in B \mid \exists x \in \mathsf{Dom}(R), (x, y) \in R \}$
(`def:dom-range-image`). -/
def relRange (A B R : ZFSet.{u}) : ZFSet.{u} :=
  B.sep fun y ↦ ∃ x ∈ relDom A B R, x.pair y ∈ R

/-- Image $R[X] = \{ y \in B \mid \exists x \in X, (x, y) \in R \}$ (`def:dom-range-image`). -/
def relImage (B R X : ZFSet.{u}) : ZFSet.{u} :=
  B.sep fun y ↦ ∃ x ∈ X, x.pair y ∈ R

/-- Membership of a pair in `relId A`. -/
theorem pair_mem_relId_iff {A x y : ZFSet.{u}} :
    x.pair y ∈ relId A ↔ x ∈ A ∧ x = y := by
  simp only [relId, ZFSet.mem_sep, ZFSet.pair_mem_prod, fst_pair, snd_pair]
  constructor
  · rintro ⟨⟨hx, _⟩, hxy⟩
    exact ⟨hx, hxy⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨⟨hx, hx⟩, rfl⟩

/-- Membership of an arbitrary set in `relId A`. -/
theorem mem_relId_iff {A z : ZFSet.{u}} :
    z ∈ relId A ↔ ∃ x ∈ A, z = x.pair x := by
  constructor
  · intro hz
    have hprod : z ∈ A.prod A := (ZFSet.mem_sep.mp hz).1
    have hfst : fst z ∈ A := fst_mem_of_mem_prod hprod
    have heq : fst z = snd z := (ZFSet.mem_sep.mp hz).2
    refine ⟨fst z, hfst, ?_⟩
    calc z = (fst z).pair (snd z) := pair_eta hprod
      _ = (fst z).pair (fst z) := by rw [heq]
  · rintro ⟨x, hx, rfl⟩
    exact pair_mem_relId_iff.mpr ⟨hx, rfl⟩

/-- The identity relation on `A` is a subset of `A × A`. -/
theorem relId_subset_prod (A : ZFSet.{u}) : relId A ⊆ A.prod A :=
  ZFSet.sep_subset

/-- Membership of a pair in `relConverse A B R`. -/
theorem pair_mem_relConverse_iff {A B R y x : ZFSet.{u}} :
    y.pair x ∈ relConverse A B R ↔ x ∈ A ∧ y ∈ B ∧ x.pair y ∈ R := by
  simp only [relConverse, ZFSet.mem_sep, ZFSet.pair_mem_prod, ZFSet.pair_inj]
  constructor
  · rintro ⟨⟨hy, hx⟩, x', _, y', _, ⟨rfl, rfl⟩, hxy⟩
    exact ⟨hx, hy, hxy⟩
  · rintro ⟨hx, hy, hxy⟩
    exact ⟨⟨hy, hx⟩, x, hx, y, hy, ⟨rfl, rfl⟩, hxy⟩

/-- The converse of a relation is a relation (`lst:automation-layer-thm`: `subset_prod_inv`). -/
theorem subset_prod_inv {R A B : ZFSet.{u}} : relConverse A B R ⊆ B.prod A :=
  ZFSet.sep_subset

/-- Converse is an involution on relations $R \subseteq A \times B$. -/
theorem relConverse_relConverse {A B R : ZFSet.{u}} (hR : R ⊆ A.prod B) :
    relConverse B A (relConverse A B R) = R := by
  ext z
  constructor
  · intro hz
    have hprod : z ∈ A.prod B := subset_prod_inv hz
    obtain ⟨x, _, y, _, rfl⟩ := ZFSet.mem_prod.mp hprod
    exact (pair_mem_relConverse_iff.mp (pair_mem_relConverse_iff.mp hz).2.2).2.2
  · intro hz
    obtain ⟨x, hx, y, hy, rfl⟩ := ZFSet.mem_prod.mp (hR hz)
    exact pair_mem_relConverse_iff.mpr ⟨hy, hx, pair_mem_relConverse_iff.mpr ⟨hx, hy, hz⟩⟩

/-- Converse of the identity relation is itself. -/
@[simp]
theorem relConverse_relId (A : ZFSet.{u}) : relConverse A A (relId A) = relId A := by
  ext z
  constructor
  · intro hz
    obtain ⟨y, hy, x, _, rfl⟩ := ZFSet.mem_prod.mp (subset_prod_inv hz)
    have hxy := pair_mem_relId_iff.mp (pair_mem_relConverse_iff.mp hz).2.2
    exact pair_mem_relId_iff.mpr ⟨hy, hxy.2.symm⟩
  · intro hz
    obtain ⟨x, hx, rfl⟩ := mem_relId_iff.mp hz
    exact pair_mem_relConverse_iff.mpr ⟨hx, hx, pair_mem_relId_iff.mpr ⟨hx, rfl⟩⟩

/-- Membership of a pair in `relComp A B C S R`. -/
theorem pair_mem_relComp_iff {A B C S R x z : ZFSet.{u}} :
    x.pair z ∈ relComp A B C S R ↔
      x ∈ A ∧ z ∈ C ∧ ∃ y ∈ B, x.pair y ∈ R ∧ y.pair z ∈ S := by
  simp only [relComp, ZFSet.mem_sep, ZFSet.pair_mem_prod, ZFSet.pair_inj]
  constructor
  · rintro ⟨⟨hx, hz⟩, x', _, z', _, ⟨rfl, rfl⟩, hy⟩
    exact ⟨hx, hz, hy⟩
  · rintro ⟨hx, hz, hy⟩
    exact ⟨⟨hx, hz⟩, x, hx, z, hz, ⟨rfl, rfl⟩, hy⟩

/-- Relational composition lands in `A × C`. -/
theorem relComp_subset_prod {A B C S R : ZFSet.{u}} :
    relComp A B C S R ⊆ A.prod C :=
  ZFSet.sep_subset

/-- Associativity of relational composition. -/
theorem relComp_assoc {A B C D T S R : ZFSet.{u}} :
    relComp A C D T (relComp A B C S R) = relComp A B D (relComp B C D T S) R := by
  ext w
  constructor
  · intro hw
    obtain ⟨x, hx, u, hu, rfl⟩ := ZFSet.mem_prod.mp (relComp_subset_prod hw)
    obtain ⟨_, _, z, hz, hxz, hzu⟩ := pair_mem_relComp_iff.mp hw
    obtain ⟨_, _, y, hy, hxy, hyz⟩ := pair_mem_relComp_iff.mp hxz
    exact pair_mem_relComp_iff.mpr
      ⟨hx, hu, y, hy, hxy, pair_mem_relComp_iff.mpr ⟨hy, hu, z, hz, hyz, hzu⟩⟩
  · intro hw
    obtain ⟨x, hx, u, hu, rfl⟩ := ZFSet.mem_prod.mp (relComp_subset_prod hw)
    obtain ⟨_, _, y, hy, hxy, hyu⟩ := pair_mem_relComp_iff.mp hw
    obtain ⟨_, _, z, hz, hyz, hzu⟩ := pair_mem_relComp_iff.mp hyu
    exact pair_mem_relComp_iff.mpr
      ⟨hx, hu, z, hz, pair_mem_relComp_iff.mpr ⟨hx, hz, y, hy, hxy, hyz⟩, hzu⟩

/-- Right identity law for relational composition. -/
theorem relComp_relId_right {A B R : ZFSet.{u}} (hR : R ⊆ A.prod B) :
    relComp A A B R (relId A) = R := by
  ext w
  constructor
  · intro hw
    obtain ⟨x, _, y, _, rfl⟩ := ZFSet.mem_prod.mp (relComp_subset_prod hw)
    obtain ⟨_, _, z, _, hxz, hzy⟩ := pair_mem_relComp_iff.mp hw
    obtain ⟨_, rfl⟩ := pair_mem_relId_iff.mp hxz
    exact hzy
  · intro hw
    obtain ⟨x, hx, y, hy, rfl⟩ := ZFSet.mem_prod.mp (hR hw)
    exact pair_mem_relComp_iff.mpr ⟨hx, hy, x, hx, pair_mem_relId_iff.mpr ⟨hx, rfl⟩, hw⟩

/-- Left identity law for relational composition. -/
theorem relComp_relId_left {A B R : ZFSet.{u}} (hR : R ⊆ A.prod B) :
    relComp A B B (relId B) R = R := by
  ext w
  constructor
  · intro hw
    obtain ⟨x, _, y, _, rfl⟩ := ZFSet.mem_prod.mp (relComp_subset_prod hw)
    obtain ⟨_, _, z, _, hxz, hzy⟩ := pair_mem_relComp_iff.mp hw
    obtain ⟨_, rfl⟩ := pair_mem_relId_iff.mp hzy
    exact hxz
  · intro hw
    obtain ⟨x, hx, y, hy, rfl⟩ := ZFSet.mem_prod.mp (hR hw)
    exact pair_mem_relComp_iff.mpr ⟨hx, hy, y, hy, hw, pair_mem_relId_iff.mpr ⟨hy, rfl⟩⟩

/-- Converse reverses relational composition: $(S \circ R)^{-1} = R^{-1} \circ S^{-1}$. -/
theorem relConverse_relComp {A B C S R : ZFSet.{u}} :
    relConverse A C (relComp A B C S R) =
      relComp C B A (relConverse A B R) (relConverse B C S) := by
  ext w
  constructor
  · intro hw
    obtain ⟨z, hz, x, hx, rfl⟩ := ZFSet.mem_prod.mp (subset_prod_inv hw)
    obtain ⟨_, _, y, hy, hxy, hyz⟩ := pair_mem_relComp_iff.mp (pair_mem_relConverse_iff.mp hw).2.2
    exact pair_mem_relComp_iff.mpr
      ⟨hz, hx, y, hy, pair_mem_relConverse_iff.mpr ⟨hy, hz, hyz⟩,
        pair_mem_relConverse_iff.mpr ⟨hx, hy, hxy⟩⟩
  · intro hw
    obtain ⟨z, hz, x, hx, rfl⟩ := ZFSet.mem_prod.mp (relComp_subset_prod hw)
    obtain ⟨_, _, y, hy, hzy, hyx⟩ := pair_mem_relComp_iff.mp hw
    exact pair_mem_relConverse_iff.mpr
      ⟨hx, hz, pair_mem_relComp_iff.mpr
        ⟨hx, hz, y, hy, (pair_mem_relConverse_iff.mp hyx).2.2,
          (pair_mem_relConverse_iff.mp hzy).2.2⟩⟩

/-- Membership characterization of `relDom A B R`. -/
theorem mem_relDom_iff {A B R x : ZFSet.{u}} :
    x ∈ relDom A B R ↔ x ∈ A ∧ ∃ y ∈ B, x.pair y ∈ R :=
  ZFSet.mem_sep

/-- The domain of a relation on `A × B` is a subset of `A`. -/
theorem relDom_subset {A B R : ZFSet.{u}} : relDom A B R ⊆ A :=
  ZFSet.sep_subset

/-- Membership characterization of `relRange A B R`. -/
theorem mem_relRange_iff {A B R y : ZFSet.{u}} :
    y ∈ relRange A B R ↔ y ∈ B ∧ ∃ x ∈ A, x.pair y ∈ R := by
  simp only [relRange, ZFSet.mem_sep, mem_relDom_iff]
  constructor
  · rintro ⟨hy, x, ⟨hx, _⟩, hxy⟩
    exact ⟨hy, x, hx, hxy⟩
  · rintro ⟨hy, x, hx, hxy⟩
    exact ⟨hy, x, ⟨hx, y, hy, hxy⟩, hxy⟩

/-- The range of a relation on `A × B` is a subset of `B`. -/
theorem relRange_subset {A B R : ZFSet.{u}} : relRange A B R ⊆ B :=
  ZFSet.sep_subset

/-- Membership characterization of `relImage B R X`. -/
theorem mem_relImage_iff {B R X y : ZFSet.{u}} :
    y ∈ relImage B R X ↔ y ∈ B ∧ ∃ x ∈ X, x.pair y ∈ R :=
  ZFSet.mem_sep

/-- The image of a set under a relation lands in `B`. -/
theorem relImage_subset {B R X : ZFSet.{u}} : relImage B R X ⊆ B :=
  ZFSet.sep_subset

/-- Domain of the identity relation equals `A`. -/
@[simp]
theorem relDom_relId (A : ZFSet.{u}) : relDom A A (relId A) = A := by
  ext x
  simp only [mem_relDom_iff, pair_mem_relId_iff]
  exact ⟨And.left, fun hx ↦ ⟨hx, x, hx, hx, rfl⟩⟩

/-- Range of the identity relation equals `A` (`lst:simp-rules`: `range_Id`). -/
@[simp]
theorem relRange_relId (A : ZFSet.{u}) : relRange A A (relId A) = A := by
  ext y
  simp only [mem_relRange_iff, pair_mem_relId_iff]
  exact ⟨And.left, fun hy ↦ ⟨hy, y, hy, hy, rfl⟩⟩

/-- Image of the empty set is empty (`lst:simp-rules`: `Image_empty`). -/
@[simp]
theorem relImage_empty (B R : ZFSet.{u}) : relImage B R ∅ = ∅ := by
  ext y
  simp [mem_relImage_iff]

/-- Image of a subset under the identity relation is the subset itself. -/
theorem relImage_relId {A X : ZFSet.{u}} (hX : X ⊆ A) : relImage A (relId A) X = X := by
  ext y
  simp only [mem_relImage_iff, pair_mem_relId_iff]
  constructor
  · rintro ⟨_, x, hx, _, rfl⟩
    exact hx
  · intro hy
    exact ⟨hX hy, y, hy, hX hy, rfl⟩

/-- Image commutes with relational composition: $(S \circ R)[X] = S[R[X]]$ for $X \subseteq A$. -/
theorem relImage_relComp {A B C S R X : ZFSet.{u}} (hX : X ⊆ A) :
    relImage C (relComp A B C S R) X = relImage C S (relImage B R X) := by
  ext z
  simp only [mem_relImage_iff, pair_mem_relComp_iff]
  constructor
  · rintro ⟨hz, x, hx, _, _, y, hy, hxy, hyz⟩
    exact ⟨hz, y, ⟨hy, x, hx, hxy⟩, hyz⟩
  · rintro ⟨hz, y, ⟨hy, x, hx, hxy⟩, hyz⟩
    exact ⟨hz, x, hx, hX hx, hz, y, hy, hxy, hyz⟩

/-- Image preserves binary unions. -/
theorem relImage_union {B R X Y : ZFSet.{u}} :
    relImage B R (X ∪ Y) = relImage B R X ∪ relImage B R Y := by
  ext y
  simp only [mem_relImage_iff, ZFSet.mem_union]
  constructor
  · rintro ⟨hy, x, hx | hx, hxy⟩
    · exact Or.inl ⟨hy, x, hx, hxy⟩
    · exact Or.inr ⟨hy, x, hx, hxy⟩
  · rintro (⟨hy, x, hx, hxy⟩ | ⟨hy, x, hx, hxy⟩)
    · exact ⟨hy, x, Or.inl hx, hxy⟩
    · exact ⟨hy, x, Or.inr hx, hxy⟩

/-- Image is monotone with respect to subset inclusion. -/
theorem relImage_mono {B R X Y : ZFSet.{u}} (hXY : X ⊆ Y) :
    relImage B R X ⊆ relImage B R Y := by
  intro y hy
  obtain ⟨hyB, x, hx, hxy⟩ := mem_relImage_iff.mp hy
  exact mem_relImage_iff.mpr ⟨hyB, x, hXY hx, hxy⟩

/-- Domain of the converse relation equals the range of the original relation. -/
theorem relDom_relConverse (A B R : ZFSet.{u}) :
    relDom B A (relConverse A B R) = relRange A B R := by
  ext y
  simp only [mem_relDom_iff, mem_relRange_iff, pair_mem_relConverse_iff]
  constructor
  · rintro ⟨hy, x, hx, _, _, hxy⟩
    exact ⟨hy, x, hx, hxy⟩
  · rintro ⟨hy, x, hx, hxy⟩
    exact ⟨hy, x, hx, hx, hy, hxy⟩

/-- Range of the converse relation equals the domain of the original relation. -/
theorem relRange_relConverse (A B R : ZFSet.{u}) :
    relRange B A (relConverse A B R) = relDom A B R := by
  ext x
  simp only [mem_relRange_iff, mem_relDom_iff, pair_mem_relConverse_iff]
  constructor
  · rintro ⟨hx, y, hy, _, _, hxy⟩
    exact ⟨hx, y, hy, hxy⟩
  · rintro ⟨hx, y, hy, hxy⟩
    exact ⟨hx, y, hy, hx, hy, hxy⟩

/-! ### Partial Functions, Total Functions, and Injectivity/Surjectivity/Bijectivity -/

/-- A set `f` is a partial function from `A` to `B` when it is a functional relation
$f \subseteq A \times B$ (Section 3, Definition of partial functions). -/
def IsPFunc (f A B : ZFSet.{u}) : Prop :=
  f ⊆ A.prod B ∧ ∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ B, x.pair y ∈ f → x.pair z ∈ f → y = z

/-- Characterization of `IsPFunc`. -/
theorem isPFunc_iff {f A B : ZFSet.{u}} :
    IsPFunc f A B ↔
      f ⊆ A.prod B ∧ ∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ B, x.pair y ∈ f → x.pair z ∈ f → y = z :=
  Iff.rfl

/-- Constructor for `IsPFunc`. -/
theorem IsPFunc.mk {f A B : ZFSet.{u}} (hsub : f ⊆ A.prod B)
    (huniq : ∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ B, x.pair y ∈ f → x.pair z ∈ f → y = z) :
    IsPFunc f A B :=
  ⟨hsub, huniq⟩

/-- Underlying subset property of a partial function. -/
theorem IsPFunc.subset {f A B : ZFSet.{u}} (hf : IsPFunc f A B) : f ⊆ A.prod B :=
  hf.1

/-- Functionality (uniqueness of outputs) of a partial function. -/
theorem IsPFunc.unique {f A B : ZFSet.{u}} (hf : IsPFunc f A B)
    {x y z : ZFSet.{u}} (hx : x ∈ A) (hy : y ∈ B) (hz : z ∈ B)
    (hxy : x.pair y ∈ f) (hxz : x.pair z ∈ f) : y = z :=
  hf.2 x hx y hy z hz hxy hxz

/-- Every total function is a partial function. -/
theorem isPFunc_of_isFunc {A B f : ZFSet.{u}} (hf : A.IsFunc B f) : IsPFunc f A B := by
  refine ⟨hf.1, fun x hx y _ z _ hxy hxz ↦ ?_⟩
  obtain ⟨w, _, huniq⟩ := hf.2 x hx
  exact (huniq y hxy).trans (huniq z hxz).symm

/-- The domain of a total function from `A` to `B` is `A`. -/
theorem relDom_of_isFunc {A B f : ZFSet.{u}} (hf : A.IsFunc B f) : relDom A B f = A := by
  ext x
  simp only [mem_relDom_iff]
  refine ⟨And.left, fun hx ↦ ⟨hx, ?_⟩⟩
  obtain ⟨y, hy, _⟩ := hf.2 x hx
  exact ⟨y, (ZFSet.pair_mem_prod.mp (hf.1 hy)).2, hy⟩

/-- A set is a total function iff it is a partial function with domain equal to `A`. -/
theorem isFunc_iff_isPFunc_and_relDom {A B f : ZFSet.{u}} :
    A.IsFunc B f ↔ IsPFunc f A B ∧ relDom A B f = A := by
  constructor
  · intro hf
    exact ⟨isPFunc_of_isFunc hf, relDom_of_isFunc hf⟩
  · rintro ⟨hpf, hdom⟩
    refine ⟨hpf.1, fun x hx ↦ ?_⟩
    rw [← hdom] at hx
    obtain ⟨hxA, y, hyB, hxy⟩ := mem_relDom_iff.mp hx
    refine ⟨y, hxy, fun z hxz ↦ ?_⟩
    have hzB : z ∈ B := (ZFSet.pair_mem_prod.mp (hpf.1 hxz)).2
    exact hpf.2 x hxA z hzB y hyB hxz hxy

/-- The identity relation on `A` is a partial function
(`lst:automation-layer-thm`: `Id.IsPFunc`). -/
theorem isPFunc_relId (A : ZFSet.{u}) : IsPFunc (relId A) A A := by
  refine ⟨relId_subset_prod A, fun x _ y _ z _ hxy hxz ↦ ?_⟩
  rw [← (pair_mem_relId_iff.mp hxy).2, ← (pair_mem_relId_iff.mp hxz).2]

/-- The identity relation on `A` is a total function from `A` to `A` (`def:rel-basic`). -/
theorem isFunc_relId (A : ZFSet.{u}) : A.IsFunc A (relId A) :=
  isFunc_iff_isPFunc_and_relDom.mpr ⟨isPFunc_relId A, relDom_relId A⟩

/-- The identity relation belongs to $A^A$. -/
theorem relId_mem_funs (A : ZFSet.{u}) : relId A ∈ A.funs A :=
  ZFSet.mem_funs.mpr (isFunc_relId A)

/-- Composition of partial functions is a partial function. -/
theorem isPFunc_relComp {A B C g f : ZFSet.{u}} (hg : IsPFunc g B C) (hf : IsPFunc f A B) :
    IsPFunc (relComp A B C g f) A C := by
  refine ⟨relComp_subset_prod, fun x hx z₁ hz₁ z₂ hz₂ h₁ h₂ ↦ ?_⟩
  obtain ⟨_, _, y₁, hy₁, hxy₁, hy₁z₁⟩ := pair_mem_relComp_iff.mp h₁
  obtain ⟨_, _, y₂, hy₂, hxy₂, hy₂z₂⟩ := pair_mem_relComp_iff.mp h₂
  have hy : y₁ = y₂ := hf.2 x hx y₁ hy₁ y₂ hy₂ hxy₁ hxy₂
  subst hy
  exact hg.2 y₁ hy₁ z₁ hz₁ z₂ hz₂ hy₁z₁ hy₂z₂

/-- Composition of total functions is a total function
(`lst:automation-layer-thm`: `IsFunc_of_composition_IsFunc`). -/
theorem isFunc_relComp {g f A B C : ZFSet.{u}} (hg : B.IsFunc C g) (hf : A.IsFunc B f) :
    A.IsFunc C (relComp A B C g f) := by
  rw [isFunc_iff_isPFunc_and_relDom]
  refine ⟨isPFunc_relComp (isPFunc_of_isFunc hg) (isPFunc_of_isFunc hf), ?_⟩
  ext x
  simp only [mem_relDom_iff, pair_mem_relComp_iff]
  refine ⟨And.left, fun hx ↦ ⟨hx, ?_⟩⟩
  obtain ⟨y, hxy, _⟩ := hf.2 x hx
  have hyB : y ∈ B := (ZFSet.pair_mem_prod.mp (hf.1 hxy)).2
  obtain ⟨z, hyz, _⟩ := hg.2 y hyB
  have hzC : z ∈ C := (ZFSet.pair_mem_prod.mp (hg.1 hyz)).2
  exact ⟨z, hzC, hx, hzC, y, hyB, hxy, hyz⟩

/-- A total function `f` from `A` to `B` is injective. -/
def IsInjective (A B f : ZFSet.{u}) : Prop :=
  A.IsFunc B f ∧ ∀ x₁ ∈ A, ∀ x₂ ∈ A, ∀ y ∈ B, x₁.pair y ∈ f → x₂.pair y ∈ f → x₁ = x₂

/-- A total function `f` from `A` to `B` is surjective. -/
def IsSurjective (A B f : ZFSet.{u}) : Prop :=
  A.IsFunc B f ∧ ∀ y ∈ B, ∃ x ∈ A, x.pair y ∈ f

/-- A total function `f` from `A` to `B` is bijective. -/
def IsBijective (A B f : ZFSet.{u}) : Prop :=
  IsInjective A B f ∧ IsSurjective A B f

/-- Constructor for `IsInjective`. -/
theorem IsInjective.mk {A B f : ZFSet.{u}} (hf : A.IsFunc B f)
    (hinj : ∀ x₁ ∈ A, ∀ x₂ ∈ A, ∀ y ∈ B, x₁.pair y ∈ f → x₂.pair y ∈ f → x₁ = x₂) :
    IsInjective A B f :=
  ⟨hf, hinj⟩

/-- An injective function is a total function. -/
theorem IsInjective.isFunc {A B f : ZFSet.{u}} (hf : IsInjective A B f) : A.IsFunc B f :=
  hf.1

/-- Injectivity elimination for `IsInjective`. -/
theorem IsInjective.inj {A B f : ZFSet.{u}} (hf : IsInjective A B f)
    {x₁ x₂ y : ZFSet.{u}} (hx₁ : x₁ ∈ A) (hx₂ : x₂ ∈ A) (hy : y ∈ B)
    (h₁ : x₁.pair y ∈ f) (h₂ : x₂.pair y ∈ f) : x₁ = x₂ :=
  hf.2 x₁ hx₁ x₂ hx₂ y hy h₁ h₂

/-- Constructor for `IsSurjective`. -/
theorem IsSurjective.mk {A B f : ZFSet.{u}} (hf : A.IsFunc B f)
    (hsurj : ∀ y ∈ B, ∃ x ∈ A, x.pair y ∈ f) :
    IsSurjective A B f :=
  ⟨hf, hsurj⟩

/-- A surjective function is a total function. -/
theorem IsSurjective.isFunc {A B f : ZFSet.{u}} (hf : IsSurjective A B f) : A.IsFunc B f :=
  hf.1

/-- Surjectivity elimination for `IsSurjective`. -/
theorem IsSurjective.surj {A B f : ZFSet.{u}} (hf : IsSurjective A B f)
    {y : ZFSet.{u}} (hy : y ∈ B) : ∃ x ∈ A, x.pair y ∈ f :=
  hf.2 y hy

/-- Constructor for `IsBijective`. -/
theorem IsBijective.mk {A B f : ZFSet.{u}}
    (hinj : IsInjective A B f) (hsurj : IsSurjective A B f) :
    IsBijective A B f :=
  ⟨hinj, hsurj⟩

/-- Injectivity component of a bijection. -/
theorem IsBijective.injective {A B f : ZFSet.{u}} (hf : IsBijective A B f) : IsInjective A B f :=
  hf.1

/-- Surjectivity component of a bijection. -/
theorem IsBijective.surjective {A B f : ZFSet.{u}} (hf : IsBijective A B f) : IsSurjective A B f :=
  hf.2

/-- Surjectivity is equivalent to having range equal to the codomain. -/
theorem isSurjective_iff_relRange {A B f : ZFSet.{u}} :
    IsSurjective A B f ↔ A.IsFunc B f ∧ relRange A B f = B := by
  constructor
  · rintro ⟨hf, hsurj⟩
    refine ⟨hf, ?_⟩
    ext y
    simp only [mem_relRange_iff]
    exact ⟨And.left, fun hy ↦ ⟨hy, hsurj y hy⟩⟩
  · rintro ⟨hf, hrange⟩
    refine ⟨hf, fun y hy ↦ ?_⟩
    rw [← hrange] at hy
    exact (mem_relRange_iff.mp hy).2

/-- The identity relation on `A` is bijective (`def:rel-basic`). -/
theorem isBijective_relId (A : ZFSet.{u}) : IsBijective A A (relId A) := by
  refine ⟨⟨isFunc_relId A, fun x₁ _ x₂ _ y _ h₁ h₂ ↦ ?_⟩,
    ⟨isFunc_relId A, fun y hy ↦ ⟨y, hy, pair_mem_relId_iff.mpr ⟨hy, rfl⟩⟩⟩⟩
  rw [(pair_mem_relId_iff.mp h₁).2, (pair_mem_relId_iff.mp h₂).2]

/-- The converse of a bijective function is a bijective function in the reverse direction. -/
theorem isBijective_relConverse {A B f : ZFSet.{u}} (hf : IsBijective A B f) :
    IsBijective B A (relConverse A B f) := by
  have hfunc : B.IsFunc A (relConverse A B f) := by
    refine ⟨subset_prod_inv, fun y hy ↦ ?_⟩
    obtain ⟨x, hx, hxy⟩ := hf.2.2 y hy
    refine ⟨x, pair_mem_relConverse_iff.mpr ⟨hx, hy, hxy⟩, fun x' hx' ↦ ?_⟩
    obtain ⟨hx'A, _, hx'y⟩ := pair_mem_relConverse_iff.mp hx'
    exact hf.1.2 x' hx'A x hx y hy hx'y hxy
  refine ⟨⟨hfunc, fun y₁ hy₁ y₂ hy₂ x hx h₁ h₂ ↦ ?_⟩, ⟨hfunc, fun x hx ↦ ?_⟩⟩
  · have hpf := isPFunc_of_isFunc hf.1.1
    exact hpf.2 x hx y₁ hy₁ y₂ hy₂ (pair_mem_relConverse_iff.mp h₁).2.2
      (pair_mem_relConverse_iff.mp h₂).2.2
  · obtain ⟨y, hxy, _⟩ := hf.1.1.2 x hx
    have hyB : y ∈ B := (ZFSet.pair_mem_prod.mp (hf.1.1.1 hxy)).2
    exact ⟨y, hyB, pair_mem_relConverse_iff.mpr ⟨hx, hyB, hxy⟩⟩

/-- Composition of injective functions is injective. -/
theorem isInjective_relComp {A B C g f : ZFSet.{u}}
    (hg : IsInjective B C g) (hf : IsInjective A B f) :
    IsInjective A C (relComp A B C g f) := by
  refine ⟨isFunc_relComp hg.1 hf.1, fun x₁ hx₁ x₂ hx₂ z hz h₁ h₂ ↦ ?_⟩
  obtain ⟨_, _, y₁, hy₁, hxy₁, hy₁z⟩ := pair_mem_relComp_iff.mp h₁
  obtain ⟨_, _, y₂, hy₂, hxy₂, hy₂z⟩ := pair_mem_relComp_iff.mp h₂
  have hy : y₁ = y₂ := hg.2 y₁ hy₁ y₂ hy₂ z hz hy₁z hy₂z
  subst hy
  exact hf.2 x₁ hx₁ x₂ hx₂ y₁ hy₁ hxy₁ hxy₂

/-- Composition of surjective functions is surjective. -/
theorem isSurjective_relComp {A B C g f : ZFSet.{u}}
    (hg : IsSurjective B C g) (hf : IsSurjective A B f) :
    IsSurjective A C (relComp A B C g f) := by
  refine ⟨isFunc_relComp hg.1 hf.1, fun z hz ↦ ?_⟩
  obtain ⟨y, hy, hyz⟩ := hg.2 z hz
  obtain ⟨x, hx, hxy⟩ := hf.2 y hy
  exact ⟨x, hx, pair_mem_relComp_iff.mpr ⟨hx, hz, y, hy, hxy, hyz⟩⟩

/-- Composition of bijective functions is bijective. -/
theorem isBijective_relComp {A B C g f : ZFSet.{u}}
    (hg : IsBijective B C g) (hf : IsBijective A B f) :
    IsBijective A C (relComp A B C g f) :=
  ⟨isInjective_relComp hg.1 hf.1, isSurjective_relComp hg.2 hf.2⟩

/-- For an injective function `f : A → B` and $X \subseteq A$, $f^{-1}[f[X]] = X$. -/
theorem relImage_converse_self_of_injective {f A B X : ZFSet.{u}}
    (hf : IsInjective A B f) (hX : X ⊆ A) :
    relImage A (relConverse A B f) (relImage B f X) = X := by
  ext x
  simp only [mem_relImage_iff, pair_mem_relConverse_iff]
  constructor
  · rintro ⟨hxA, y, ⟨hyB, x', hx'X, hx'y⟩, _, _, hxy⟩
    have hx : x = x' := hf.2 x hxA x' (hX hx'X) y hyB hxy hx'y
    rwa [hx]
  · intro hxX
    have hxA : x ∈ A := hX hxX
    obtain ⟨y, hxy, _⟩ := hf.1.2 x hxA
    have hyB : y ∈ B := (ZFSet.pair_mem_prod.mp (hf.1.1 hxy)).2
    exact ⟨hxA, y, ⟨hyB, x, hxX, hxy⟩, hxA, hyB, hxy⟩

/-- For a bijective function `f : A → B` and $X \subseteq A$, $f^{-1}[f[X]] = X$
(`lst:simp-rules`: `Image_of_composition_inv_self_of_bijective`). -/
theorem relImage_converse_self_of_bijective {f A B X : ZFSet.{u}}
    (hf : IsBijective A B f) (hX : X ⊆ A) :
    relImage A (relConverse A B f) (relImage B f X) = X :=
  relImage_converse_self_of_injective hf.1 hX

/-- Left inverse identity for a bijective function: $f^{-1} \circ f = \mathds{1}_A$. -/
theorem relComp_converse_self_of_bijective {A B f : ZFSet.{u}} (hf : IsBijective A B f) :
    relComp A B A (relConverse A B f) f = relId A := by
  ext w
  constructor
  · intro hw
    obtain ⟨x, hx, x', hx', rfl⟩ := ZFSet.mem_prod.mp (relComp_subset_prod hw)
    obtain ⟨_, _, y, hy, hxy, hyx'⟩ := pair_mem_relComp_iff.mp hw
    have hx'y := (pair_mem_relConverse_iff.mp hyx').2.2
    exact pair_mem_relId_iff.mpr ⟨hx, hf.1.2 x hx x' hx' y hy hxy hx'y⟩
  · intro hw
    obtain ⟨x, hx, rfl⟩ := mem_relId_iff.mp hw
    obtain ⟨y, hxy, _⟩ := hf.1.1.2 x hx
    have hy : y ∈ B := (ZFSet.pair_mem_prod.mp (hf.1.1.1 hxy)).2
    exact pair_mem_relComp_iff.mpr
      ⟨hx, hx, y, hy, hxy, pair_mem_relConverse_iff.mpr ⟨hx, hy, hxy⟩⟩

/-- Right inverse identity for a bijective function: $f \circ f^{-1} = \mathds{1}_B$. -/
theorem relComp_self_converse_of_bijective {A B f : ZFSet.{u}} (hf : IsBijective A B f) :
    relComp B A B f (relConverse A B f) = relId B := by
  have h := relComp_converse_self_of_bijective (isBijective_relConverse hf)
  rwa [relConverse_relConverse hf.1.1.1] at h

/-! ### Function Application (`fapply`) -/

/-- For any partial function `f` and element `x ∈ Dom(f)`, there exists a unique `y ∈ B` such that
`(x, y) ∈ f` (Section 3.2: `IsPFunc.exists_unique_of_mem_dom`). -/
theorem IsPFunc.exists_unique_of_mem_dom {A B f : ZFSet.{u}} (hf : IsPFunc f A B)
    {x : ZFSet.{u}} (hx : x ∈ relDom A B f) :
    ∃! y, y ∈ B ∧ x.pair y ∈ f := by
  obtain ⟨hxA, y, hyB, hxy⟩ := mem_relDom_iff.mp hx
  exact ⟨y, ⟨hyB, hxy⟩, fun z ⟨hzB, hxz⟩ ↦ hf.2 x hxA z hzB y hyB hxz hxy⟩

/-- Noncomputable function application $\mathord{@}^{\mathsf{z}} f \langle x, h_x \rangle$ returning
the unique value in `B` associated to `x ∈ Dom(f)` by a partial function `f` (Section 3.2). -/
noncomputable def fapply {A B f : ZFSet.{u}} (hf : IsPFunc f A B)
    (x : {x : ZFSet.{u} // x ∈ relDom A B f}) : {y : ZFSet.{u} // y ∈ B} :=
  ⟨Classical.choose (hf.exists_unique_of_mem_dom x.2),
    (Classical.choose_spec (hf.exists_unique_of_mem_dom x.2)).1.1⟩

/-- The pair `(x, fapply hf x)` belongs to `f`. -/
theorem fapply_mem {A B f : ZFSet.{u}} (hf : IsPFunc f A B)
    (x : {x : ZFSet.{u} // x ∈ relDom A B f}) :
    x.1.pair (fapply hf x).1 ∈ f :=
  (Classical.choose_spec (hf.exists_unique_of_mem_dom x.2)).1.2

/-- Characterization of `fapply` by pair membership in `f`. -/
theorem fapply_eq_of_pair_mem {A B f : ZFSet.{u}} (hf : IsPFunc f A B)
    (x : {x : ZFSet.{u} // x ∈ relDom A B f}) {y : ZFSet.{u}} (hxy : x.1.pair y ∈ f) :
    (fapply hf x).1 = y := by
  have hyB : y ∈ B := (ZFSet.pair_mem_prod.mp (hf.1 hxy)).2
  exact ((Classical.choose_spec (hf.exists_unique_of_mem_dom x.2)).2 y ⟨hyB, hxy⟩).symm

/-- Value equality characterization for `fapply`. -/
theorem fapply_eq_iff {A B f : ZFSet.{u}} (hf : IsPFunc f A B)
    (x : {x : ZFSet.{u} // x ∈ relDom A B f}) {y : ZFSet.{u}} :
    (fapply hf x).1 = y ↔ x.1.pair y ∈ f :=
  ⟨fun h ↦ h ▸ fapply_mem hf x, fapply_eq_of_pair_mem hf x⟩

/-- Proof irrelevance for `fapply` with respect to both `hf` and `hx`. -/
theorem fapply_congr {A B f : ZFSet.{u}} (hf₁ hf₂ : IsPFunc f A B)
    {x₁ x₂ : ZFSet.{u}} (hx₁ : x₁ ∈ relDom A B f) (hx₂ : x₂ ∈ relDom A B f)
    (hx : x₁ = x₂) :
    fapply hf₁ ⟨x₁, hx₁⟩ = fapply hf₂ ⟨x₂, hx₂⟩ := by
  subst hx
  apply Subtype.ext
  exact fapply_eq_of_pair_mem hf₁ ⟨x₁, hx₁⟩ (fapply_mem hf₂ ⟨x₁, hx₂⟩)

/-- Application of the identity function returns the input (`fapply_Id`, Section 5.1). -/
@[simp]
theorem fapply_relId {A x : ZFSet.{u}} (hx : x ∈ A) :
    fapply (isPFunc_relId A) ⟨x, (relDom_relId A).symm ▸ hx⟩ = ⟨x, hx⟩ := by
  apply Subtype.ext
  exact fapply_eq_of_pair_mem (isPFunc_relId A) _ (pair_mem_relId_iff.mpr ⟨hx, rfl⟩)

/-- Evaluation commutes with functional composition (`fapply_composition`, Sections 3.2 & 5.1). -/
theorem fapply_relComp {g f A B C : ZFSet.{u}}
    (hg : B.IsFunc C g) (hf : A.IsFunc B f) {x : ZFSet.{u}} (hx : x ∈ A) :
    fapply (isPFunc_of_isFunc (isFunc_relComp hg hf))
      ⟨x, (relDom_of_isFunc (isFunc_relComp hg hf)).symm ▸ hx⟩ =
    fapply (isPFunc_of_isFunc hg)
      ⟨(fapply (isPFunc_of_isFunc hf) ⟨x, (relDom_of_isFunc hf).symm ▸ hx⟩).1,
        (relDom_of_isFunc hg).symm ▸
          (fapply (isPFunc_of_isFunc hf) ⟨x, (relDom_of_isFunc hf).symm ▸ hx⟩).2⟩ := by
  apply Subtype.ext
  set fx := fapply (isPFunc_of_isFunc hf) ⟨x, (relDom_of_isFunc hf).symm ▸ hx⟩
  set gfx := fapply (isPFunc_of_isFunc hg) ⟨fx.1, (relDom_of_isFunc hg).symm ▸ fx.2⟩
  apply fapply_eq_of_pair_mem
  exact pair_mem_relComp_iff.mpr
    ⟨hx, gfx.2, fx.1, fx.2, fapply_mem (isPFunc_of_isFunc hf) _,
      fapply_mem (isPFunc_of_isFunc hg) _⟩

/-- For any partial function `f` and `x ∈ Dom(f)`, `f[{x}] = {fapply hf x}` (Section 3.2). -/
theorem relImage_singleton_eq_singleton_fapply {A B f : ZFSet.{u}} (hf : IsPFunc f A B)
    (x : {x : ZFSet.{u} // x ∈ relDom A B f}) :
    relImage B f {x.1} = {(fapply hf x).1} := by
  ext y
  simp only [mem_relImage_iff, ZFSet.mem_singleton]
  constructor
  · rintro ⟨_, x', rfl, hxy⟩
    exact (fapply_eq_of_pair_mem hf x hxy).symm
  · rintro rfl
    exact ⟨(fapply hf x).2, x.1, rfl, fapply_mem hf x⟩

/-! ### $\lambda$-Abstraction, Theorem `thm:lambda`, and Example `ex:func-ext` -/

/-- Set-level $\lambda$-abstraction $\lambda^{\mathsf{z}} : A \to B \mid x \mapsto e(x)$, defined
as $\{(x, y) \in A \times B \mid y = e(x)\}$ (Section 3.2). -/
noncomputable def zlambda (A B : ZFSet.{u}) (e : ZFSet.{u} → ZFSet.{u}) : ZFSet.{u} :=
  (A.prod B).sep fun p ↦ snd p = e (fst p)

/-- Specification of $\lambda$-abstraction (`thm:lambda`: `lambda_spec`). -/
theorem lambda_spec {A B x y : ZFSet.{u}} {e : ZFSet.{u} → ZFSet.{u}} :
    x.pair y ∈ zlambda A B e ↔ x ∈ A ∧ y ∈ B ∧ y = e x := by
  simp only [zlambda, ZFSet.mem_sep, ZFSet.pair_mem_prod, fst_pair, snd_pair, and_assoc]

/-- Every $\lambda$-abstraction is a partial function from `A` to `B`. -/
theorem isPFunc_zlambda (A B : ZFSet.{u}) (e : ZFSet.{u} → ZFSet.{u}) :
    IsPFunc (zlambda A B e) A B := by
  refine ⟨ZFSet.sep_subset, fun x _ y _ z _ hxy hxz ↦ ?_⟩
  rw [(lambda_spec.mp hxy).2.2, (lambda_spec.mp hxz).2.2]

/-- Membership in the domain of a $\lambda$-abstraction. -/
theorem mem_relDom_zlambda_iff {A B x : ZFSet.{u}} {e : ZFSet.{u} → ZFSet.{u}} :
    x ∈ relDom A B (zlambda A B e) ↔ x ∈ A ∧ e x ∈ B := by
  simp only [mem_relDom_iff, lambda_spec]
  constructor
  · rintro ⟨hx, y, hy, _, _, rfl⟩
    exact ⟨hx, hy⟩
  · rintro ⟨hx, hex⟩
    exact ⟨hx, e x, hex, hx, hex, rfl⟩

/-- Domain of a total $\lambda$-abstraction equals `A`. -/
theorem relDom_zlambda {A B : ZFSet.{u}} {e : ZFSet.{u} → ZFSet.{u}}
    (he : ∀ x ∈ A, e x ∈ B) : relDom A B (zlambda A B e) = A := by
  ext x
  simp only [mem_relDom_zlambda_iff]
  exact ⟨And.left, fun hx ↦ ⟨hx, he x hx⟩⟩

/-- If `e` maps `A` into `B`, then `zlambda A B e` is a total function from `A` to `B`
(Section 3.2). -/
theorem isFunc_zlambda {A B : ZFSet.{u}} {e : ZFSet.{u} → ZFSet.{u}}
    (he : ∀ x ∈ A, e x ∈ B) : A.IsFunc B (zlambda A B e) :=
  isFunc_iff_isPFunc_and_relDom.mpr ⟨isPFunc_zlambda A B e, relDom_zlambda he⟩

/-- If `e` maps `A` into `B`, then `zlambda A B e ∈ B^A`. -/
theorem zlambda_mem_funs {A B : ZFSet.{u}} {e : ZFSet.{u} → ZFSet.{u}}
    (he : ∀ x ∈ A, e x ∈ B) : zlambda A B e ∈ A.funs B :=
  ZFSet.mem_funs.mpr (isFunc_zlambda he)

/-- Counterexample showing that the extensionality equivalence in Theorem `thm:lambda`
(`main.tex:691-694`) fails without the codomain-closure hypotheses
$\forall x \in A, e(x) \in B$ and $\forall x \in A, e'(x) \in B$, even for nonempty $A$ and $B$.
Here $A = B = \{\varnothing\}$, $e(x) = \{\varnothing\}$, and $e'(x) = \{\{\varnothing\}\}$, so
both $\lambda$-abstractions equal $\varnothing$ while $e(\varnothing) \neq e'(\varnothing)$. -/
theorem lambda_ext_iff_counterexample :
    ∃ (A B : ZFSet.{u}) (e e' : ZFSet.{u} → ZFSet.{u}),
      A.Nonempty ∧ B.Nonempty ∧
        zlambda A B e = zlambda A B e' ∧ ¬ (∀ x ∈ A, e x = e' x) := by
  refine ⟨{∅}, {∅}, fun _ ↦ {∅}, fun _ ↦ {{∅}},
    ZFSet.singleton_nonempty ∅, ZFSet.singleton_nonempty ∅, ?_, ?_⟩
  · have h1 : zlambda ({∅} : ZFSet.{u}) {∅} (fun _ ↦ {∅}) = ∅ := by
      ext p
      simp only [ZFSet.notMem_empty, iff_false]
      intro hp
      obtain ⟨x, _, y, hy, rfl⟩ := ZFSet.mem_prod.mp (ZFSet.sep_subset hp)
      have hye : y = {∅} := (lambda_spec.mp hp).2.2
      have hy0 : y = ∅ := ZFSet.mem_singleton.mp hy
      have h0 : (∅ : ZFSet.{u}) ∈ (∅ : ZFSet.{u}) := by
        have : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) := ZFSet.mem_singleton.mpr rfl
        rwa [← hye, hy0] at this
      exact ZFSet.notMem_empty ∅ h0
    have h2 : zlambda ({∅} : ZFSet.{u}) {∅} (fun _ ↦ {{∅}}) = ∅ := by
      ext p
      simp only [ZFSet.notMem_empty, iff_false]
      intro hp
      obtain ⟨x, _, y, hy, rfl⟩ := ZFSet.mem_prod.mp (ZFSet.sep_subset hp)
      have hye : y = {{∅}} := (lambda_spec.mp hp).2.2
      have hy0 : y = ∅ := ZFSet.mem_singleton.mp hy
      have h0 : ({∅} : ZFSet.{u}) ∈ (∅ : ZFSet.{u}) := by
        have : ({∅} : ZFSet.{u}) ∈ ({{∅}} : ZFSet.{u}) := ZFSet.mem_singleton.mpr rfl
        rwa [← hye, hy0] at this
      exact ZFSet.notMem_empty {∅} h0
    rw [h1, h2]
  · intro hall
    have heq : ({∅} : ZFSet.{u}) = {{∅}} := hall ∅ (ZFSet.mem_singleton.mpr rfl)
    have h0 : (∅ : ZFSet.{u}) = {∅} := by
      have : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) := ZFSet.mem_singleton.mpr rfl
      rw [heq] at this
      exact ZFSet.mem_singleton.mp this
    have hmem : (∅ : ZFSet.{u}) ∈ (∅ : ZFSet.{u}) := by
      have : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) := ZFSet.mem_singleton.mpr rfl
      rwa [← h0] at this
    exact ZFSet.notMem_empty ∅ hmem

/-- Extensionality for $\lambda$-abstractions (`thm:lambda`: `lambda_ext_iff`), under the sharp
codomain-closure hypothesis $\forall x \in A, e(x) \in B \lor e'(x) \in B$. -/
theorem lambda_ext_iff {A B : ZFSet.{u}} {e e' : ZFSet.{u} → ZFSet.{u}}
    (hclosed : ∀ x ∈ A, e x ∈ B ∨ e' x ∈ B) :
    zlambda A B e = zlambda A B e' ↔ ∀ x ∈ A, e x = e' x := by
  constructor
  · intro h x hx
    rcases hclosed x hx with he | he'
    · have hmem : x.pair (e x) ∈ zlambda A B e' := by
        rw [← h]
        exact lambda_spec.mpr ⟨hx, he, rfl⟩
      exact (lambda_spec.mp hmem).2.2
    · have hmem : x.pair (e' x) ∈ zlambda A B e := by
        rw [h]
        exact lambda_spec.mpr ⟨hx, he', rfl⟩
      exact (lambda_spec.mp hmem).2.2.symm
  · intro h
    ext p
    constructor
    · intro hp
      obtain ⟨x, hx, y, hy, rfl⟩ := ZFSet.mem_prod.mp (ZFSet.sep_subset hp)
      have hye := (lambda_spec.mp hp).2.2
      exact lambda_spec.mpr ⟨hx, hy, hye.trans (h x hx)⟩
    · intro hp
      obtain ⟨x, hx, y, hy, rfl⟩ := ZFSet.mem_prod.mp (ZFSet.sep_subset hp)
      have hye := (lambda_spec.mp hp).2.2
      exact lambda_spec.mpr ⟨hx, hy, hye.trans (h x hx).symm⟩

/-- $\beta$-reduction for $\lambda$-abstraction (`thm:lambda`: `fapply_lambda`). -/
theorem fapply_lambda {A B : ZFSet.{u}} {e : ZFSet.{u} → ZFSet.{u}}
    {x : ZFSet.{u}} (hx : x ∈ A) (hex : e x ∈ B) :
    (fapply (isPFunc_zlambda A B e) ⟨x, mem_relDom_zlambda_iff.mpr ⟨hx, hex⟩⟩).1 = e x :=
  fapply_eq_of_pair_mem (isPFunc_zlambda A B e) _ (lambda_spec.mpr ⟨hx, hex, rfl⟩)

/-- $\beta$-reduction in subtype form for a total $\lambda$-abstraction. -/
theorem fapply_lambda_total {A B : ZFSet.{u}} {e : ZFSet.{u} → ZFSet.{u}}
    (he : ∀ x ∈ A, e x ∈ B) {x : ZFSet.{u}} (hx : x ∈ A) :
    fapply (isPFunc_zlambda A B e) ⟨x, (relDom_zlambda he).symm ▸ hx⟩ = ⟨e x, he x hx⟩ := by
  apply Subtype.ext
  exact fapply_eq_of_pair_mem (isPFunc_zlambda A B e) _ (lambda_spec.mpr ⟨hx, he x hx, rfl⟩)

/-- $\eta$-expansion for a total function (`thm:lambda`: `lambda_eta`). -/
theorem lambda_eta {A B f : ZFSet.{u}} (hf : A.IsFunc B f) :
    f = zlambda A B fun x ↦
      let _ : Decidable (x ∈ A) := Classical.propDecidable _
      if hx : x ∈ A then
        (fapply (isPFunc_of_isFunc hf) ⟨x, (relDom_of_isFunc hf).symm ▸ hx⟩).1
      else ∅ := by
  ext p
  constructor
  · intro hp
    obtain ⟨x, hx, y, hy, rfl⟩ := ZFSet.mem_prod.mp (hf.1 hp)
    refine lambda_spec.mpr ⟨hx, hy, ?_⟩
    simp only [hx, ↓reduceDIte]
    exact (fapply_eq_of_pair_mem (isPFunc_of_isFunc hf) _ hp).symm
  · intro hp
    obtain ⟨x, hx, y, _, rfl⟩ := ZFSet.mem_prod.mp (ZFSet.sep_subset hp)
    have hye := (lambda_spec.mp hp).2.2
    simp only [hx, ↓reduceDIte] at hye
    rw [hye]
    exact fapply_mem (isPFunc_of_isFunc hf) _

/-- Extensionality for total functions (`ex:func-ext`: `is_func_ext_iff`), proved by
$\eta$-expansion and $\lambda$-extensionality as in Example 3.5. -/
theorem isFunc_ext_iff {A B f g : ZFSet.{u}} (hf : A.IsFunc B f) (hg : A.IsFunc B g) :
    f = g ↔
      ∀ (x : ZFSet.{u}) (hx : x ∈ A),
        fapply (isPFunc_of_isFunc hf) ⟨x, (relDom_of_isFunc hf).symm ▸ hx⟩ =
        fapply (isPFunc_of_isFunc hg) ⟨x, (relDom_of_isFunc hg).symm ▸ hx⟩ := by
  have hcl : ∀ x ∈ A,
      (let _ : Decidable (x ∈ A) := Classical.propDecidable _
       if hx : x ∈ A then
         (fapply (isPFunc_of_isFunc hf) ⟨x, (relDom_of_isFunc hf).symm ▸ hx⟩).1
       else ∅) ∈ B ∨
      (let _ : Decidable (x ∈ A) := Classical.propDecidable _
       if hx : x ∈ A then
         (fapply (isPFunc_of_isFunc hg) ⟨x, (relDom_of_isFunc hg).symm ▸ hx⟩).1
       else ∅) ∈ B := by
    intro x hx
    left
    simp only [hx, ↓reduceDIte]
    exact (fapply (isPFunc_of_isFunc hf) ⟨x, (relDom_of_isFunc hf).symm ▸ hx⟩).2
  conv_lhs => rw [lambda_eta hf, lambda_eta hg]
  rw [lambda_ext_iff hcl]
  constructor
  · intro h x hx
    apply Subtype.ext
    simpa only [hx, ↓reduceDIte] using h x hx
  · intro h x hx
    simp only [hx, ↓reduceDIte]
    exact congrArg Subtype.val (h x hx)

end Papers.arxiv_2604_24195

end
