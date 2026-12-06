module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Baris Basaran, "A Calculus of
   Apartness over Separoids: Effective Convex Representation, Stratified Conservativity, and the
   Complexity of Entailment", arXiv:2606.12676, https://arxiv.org/abs/2606.12676. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Fintype.Powerset
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Core Definitions for the Calculus of Apartness over Separoids

This module defines the fundamental combinatorial, geometric, and logical carriers for the
formalization of Alpay and Basaran, *A Calculus of Apartness over Separoids* (`arXiv:2606.12676`):

## Main definitions

* `DisjointPair`: the set `𝒟(E)` of disjoint pairs `(A, B)` of finite subsets of a site set `E`,
  with componentwise domination `dominates`, swap involution `swap`, vacuity/bilaterality, and the
  canonical three-state equivalence `disjointPairEquivFun : DisjointPair E ≃ (E → Fin 3)`.
* `Scene`: a finite family `(C_e)_{e ∈ E}` of nonempty compact convex bodies in `ℝ^d`, together
  with joint hulls `Scene.hull`, apartness `Scene.Apart`, and crossing `Scene.Cross`
  (Definition 2.1, `def:scene`).
* `margin` and `Scene.margin`: Euclidean separation margin in `ℝ≥0∞` (Definition 2.2, `def:margin`).
* `ApartnessSeparoid` and `AcyclicSeparoid`: apartness separoids satisfying `(A1)`–`(A3)` and
  acyclic separoids in the sense of Strausz (Definition 3.1, `def:as`).
* `closure`: the apartness-separoid closure operator `cl(Γ)` (Definition 3.4, `def:closure`).
* `Formula`, `EntailsSep`, `EntailsGeo`, `EntailsDim`: the propositional language `𝓛_E` and its
  separoid, geometric, and fixed-dimension consequence relations (Definition 3.9, `def:language`).
* `Scene.Realizes` and `geomDim`: realizability and geometric dimension `gd(Σ)` (Definition 4.1,
  `def:gd`).
* `simploid`: the `d`-dimensional simploid `σ^d` (Definition 4.15, `def:simploid`).
* `EnumCost` and `AccessModel`: finite apartness-separoid access models and step-cost tracking
  (Definition 3.6, `def:presentations`).
-/

public section

namespace Papers.arxiv_2606_12676

open scoped ENNReal

/-! ### Disjoint pairs `𝒟(E)` -/

/-- A disjoint pair `(A, B) ∈ 𝒟(E)` of finite subsets of a site type `E`. -/
@[ext]
structure DisjointPair (E : Type*) where
  /-- The left component `A ⊆ E`. -/
  left : Finset E
  /-- The right component `B ⊆ E`. -/
  right : Finset E
  /-- Disjointness `A ∩ B = ∅`. -/
  disjoint : Disjoint left right

namespace DisjointPair

variable {E : Type*}

instance [DecidableEq E] : DecidableEq (DisjointPair E) := fun p q ↦
  if h₁ : p.left = q.left then
    if h₂ : p.right = q.right then
      isTrue (DisjointPair.ext h₁ h₂)
    else
      isFalse fun h ↦ h₂ (congrArg DisjointPair.right h)
  else
    isFalse fun h ↦ h₁ (congrArg DisjointPair.left h)

/-- Swap the two components of a disjoint pair: `(A, B) ↦ (B, A)`. -/
@[expose] def swap (p : DisjointPair E) : DisjointPair E :=
  ⟨p.right, p.left, p.disjoint.symm⟩

@[simp] theorem swap_left (p : DisjointPair E) : p.swap.left = p.right := rfl

@[simp] theorem swap_right (p : DisjointPair E) : p.swap.right = p.left := rfl

@[simp] theorem swap_swap (p : DisjointPair E) : p.swap.swap = p := by
  cases p; ext <;> rfl

/-- The vacuous pair `(∅, B)`. -/
@[expose] def emptyLeft (B : Finset E) : DisjointPair E :=
  ⟨∅, B, Finset.disjoint_empty_left B⟩

/-- The vacuous pair `(A, ∅)`. -/
@[expose] def emptyRight (A : Finset E) : DisjointPair E :=
  ⟨A, ∅, Finset.disjoint_empty_right A⟩

@[simp] theorem emptyLeft_left (B : Finset E) : (emptyLeft B).left = ∅ := rfl
@[simp] theorem emptyLeft_right (B : Finset E) : (emptyLeft B).right = B := rfl
@[simp] theorem emptyRight_left (A : Finset E) : (emptyRight A).left = A := rfl
@[simp] theorem emptyRight_right (A : Finset E) : (emptyRight A).right = ∅ := rfl

/-- Componentwise domination `(A, B) ⊑ (A', B')`, i.e., `A ⊆ A'` and `B ⊆ B'`. -/
def dominates (p q : DisjointPair E) : Prop :=
  p.left ⊆ q.left ∧ p.right ⊆ q.right

instance [DecidableEq E] : DecidableRel (dominates (E := E)) := fun p q ↦
  inferInstanceAs (Decidable (p.left ⊆ q.left ∧ p.right ⊆ q.right))

theorem dominates_iff {p q : DisjointPair E} :
    p.dominates q ↔ p.left ⊆ q.left ∧ p.right ⊆ q.right := by rfl

theorem dominates_mk {p q : DisjointPair E}
    (hl : p.left ⊆ q.left) (hr : p.right ⊆ q.right) : p.dominates q :=
  ⟨hl, hr⟩

theorem dominates_left {p q : DisjointPair E} (h : p.dominates q) : p.left ⊆ q.left := h.1

theorem dominates_right {p q : DisjointPair E} (h : p.dominates q) : p.right ⊆ q.right := h.2

theorem dominates_refl (p : DisjointPair E) : p.dominates p :=
  ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩

theorem dominates_trans {p q r : DisjointPair E}
    (hpq : p.dominates q) (hqr : q.dominates r) : p.dominates r :=
  ⟨hpq.1.trans hqr.1, hpq.2.trans hqr.2⟩

theorem dominates_antisymm {p q : DisjointPair E}
    (hpq : p.dominates q) (hqp : q.dominates p) : p = q :=
  DisjointPair.ext (Finset.Subset.antisymm hpq.1 hqp.1) (Finset.Subset.antisymm hpq.2 hqp.2)

theorem dominates_swap_iff {p q : DisjointPair E} :
    p.swap.dominates q.swap ↔ p.dominates q :=
  ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₂, h₁⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₂, h₁⟩⟩

/-- Strict componentwise domination `(A, B) ⊏ (A', B')`. -/
def sdominates (p q : DisjointPair E) : Prop :=
  p.dominates q ∧ p ≠ q

/-- A disjoint pair is vacuous when either component is empty. -/
def IsVacuous (p : DisjointPair E) : Prop :=
  p.left = ∅ ∨ p.right = ∅

/-- A disjoint pair is bilateral when both components are nonempty. -/
def IsBilateral (p : DisjointPair E) : Prop :=
  p.left.Nonempty ∧ p.right.Nonempty

instance : DecidablePred (IsVacuous (E := E)) := fun p ↦
  decidable_of_iff (¬ p.left.Nonempty ∨ ¬ p.right.Nonempty) (by
    simp [IsVacuous, Finset.not_nonempty_iff_eq_empty])

instance : DecidablePred (IsBilateral (E := E)) := fun p ↦
  inferInstanceAs (Decidable (p.left.Nonempty ∧ p.right.Nonempty))

theorem isVacuous_iff {p : DisjointPair E} : p.IsVacuous ↔ p.left = ∅ ∨ p.right = ∅ := by rfl

theorem isBilateral_iff {p : DisjointPair E} :
    p.IsBilateral ↔ p.left.Nonempty ∧ p.right.Nonempty := by rfl

theorem isBilateral_iff_not_isVacuous {p : DisjointPair E} :
    p.IsBilateral ↔ ¬ p.IsVacuous := by
  simp [IsBilateral, IsVacuous, Finset.nonempty_iff_ne_empty, not_or]

theorem isVacuous_iff_not_isBilateral {p : DisjointPair E} :
    p.IsVacuous ↔ ¬ p.IsBilateral := by
  rw [isBilateral_iff_not_isVacuous, not_not]

@[simp] theorem isVacuous_swap {p : DisjointPair E} : p.swap.IsVacuous ↔ p.IsVacuous := by
  simp [IsVacuous, or_comm]

@[simp] theorem isBilateral_swap {p : DisjointPair E} : p.swap.IsBilateral ↔ p.IsBilateral := by
  simp [IsBilateral, and_comm]

theorem isVacuous_of_dominates {p q : DisjointPair E}
    (hq : q.IsVacuous) (h : p.dominates q) : p.IsVacuous := by
  rcases hq with hq | hq
  · exact Or.inl (Finset.subset_empty.mp (hq ▸ h.1))
  · exact Or.inr (Finset.subset_empty.mp (hq ▸ h.2))

theorem isBilateral_of_dominates {p q : DisjointPair E}
    (hp : p.IsBilateral) (h : p.dominates q) : q.IsBilateral :=
  ⟨hp.1.mono h.1, hp.2.mono h.2⟩

theorem swap_ne_self_of_isBilateral {p : DisjointPair E} (hp : p.IsBilateral) :
    p.swap ≠ p := by
  intro h
  have hlr : p.right = p.left := congrArg DisjointPair.left h
  obtain ⟨x, hx⟩ := hp.1
  exact Finset.disjoint_left.mp p.disjoint hx (hlr.symm ▸ hx)

/-- The support `supp(A, B) = A ∪ B` of a disjoint pair. -/
def support [DecidableEq E] (p : DisjointPair E) : Finset E :=
  p.left ∪ p.right

theorem support_eq_union [DecidableEq E] (p : DisjointPair E) :
    p.support = p.left ∪ p.right := by rfl

theorem mem_support_iff [DecidableEq E] {p : DisjointPair E} {e : E} :
    e ∈ p.support ↔ e ∈ p.left ∨ e ∈ p.right :=
  Finset.mem_union

@[simp] theorem support_swap [DecidableEq E] (p : DisjointPair E) :
    p.swap.support = p.support :=
  Finset.union_comm p.right p.left

/-- The unordered pair `{A, B}` associated with `(A, B) ∈ 𝒟(E)`. -/
@[expose] def toSym2 (p : DisjointPair E) : Sym2 (Finset E) :=
  s(p.left, p.right)

@[simp] theorem toSym2_swap (p : DisjointPair E) : p.swap.toSym2 = p.toSym2 :=
  Sym2.eq_swap (a := p.right) (b := p.left)

theorem toSym2_eq_iff {p q : DisjointPair E} :
    p.toSym2 = q.toSym2 ↔ p = q ∨ p = q.swap := by
  rw [toSym2, toSym2, Sym2.eq_iff]
  constructor
  · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact Or.inl (DisjointPair.ext h₁ h₂)
    · exact Or.inr (DisjointPair.ext h₁ h₂)
  · rintro (rfl | rfl)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

/-- The support `A ∪ B` of an unordered pair `s(A, B) : Sym2 (Finset E)`. -/
def sym2Support [DecidableEq E] : Sym2 (Finset E) → Finset E :=
  Sym2.lift ⟨fun A B ↦ A ∪ B, fun A B ↦ Finset.union_comm A B⟩

@[simp] theorem sym2Support_toSym2 [DecidableEq E] (p : DisjointPair E) :
    sym2Support p.toSym2 = p.support := by rfl

/-- Map a disjoint pair along an injection `f : E ↪ E'`. -/
def map {E' : Type*} (f : E ↪ E') (p : DisjointPair E) : DisjointPair E' :=
  ⟨p.left.map f, p.right.map f, Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp h₁
    obtain ⟨b, hb, hab⟩ := Finset.mem_map.mp h₂
    exact Finset.disjoint_left.mp p.disjoint ha (f.injective hab ▸ hb)⟩

@[simp] theorem map_left {E' : Type*} (f : E ↪ E') (p : DisjointPair E) :
    (p.map f).left = p.left.map f := by rfl

@[simp] theorem map_right {E' : Type*} (f : E ↪ E') (p : DisjointPair E) :
    (p.map f).right = p.right.map f := by rfl

@[simp] theorem map_swap {E' : Type*} (f : E ↪ E') (p : DisjointPair E) :
    (p.map f).swap = p.swap.map f := by rfl

theorem map_dominates_map_iff {E' : Type*} (f : E ↪ E') {p q : DisjointPair E} :
    (p.map f).dominates (q.map f) ↔ p.dominates q := by
  simp [dominates, Finset.map_subset_map]

/-- Three-state encoding of disjoint pairs: each site is placed on the left (`0`), on the right
(`1`), or left absent (`2`). -/
def equivFun [Fintype E] [DecidableEq E] : DisjointPair E ≃ (E → Fin 3) where
  toFun p e := if e ∈ p.left then 0 else if e ∈ p.right then 1 else 2
  invFun f :=
    ⟨Finset.univ.filter (fun e ↦ f e = 0), Finset.univ.filter (fun e ↦ f e = 1), by
      rw [Finset.disjoint_left]
      intro e h₀ h₁
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₀ h₁
      exact absurd (h₀.symm.trans h₁) (by decide)⟩
  left_inv p := by
    ext e
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h : e ∈ p.left
      · simp [h]
      · by_cases h' : e ∈ p.right <;> simp [h, h']
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h : e ∈ p.left
      · have h' : e ∉ p.right := Finset.disjoint_left.mp p.disjoint h
        simp [h, h']
      · by_cases h' : e ∈ p.right <;> simp [h, h']
  right_inv f := by
    ext e
    generalize hfe : f e = c
    fin_cases c <;> simp [hfe]

instance instFintype [Fintype E] [DecidableEq E] : Fintype (DisjointPair E) :=
  Fintype.ofEquiv (E → Fin 3) equivFun.symm

/-- `|𝒟(E)| = 3^{|E|}` (Definition 3.6 / Proposition 3.7). -/
theorem card_eq [Fintype E] [DecidableEq E] :
    Fintype.card (DisjointPair E) = 3 ^ Fintype.card E := by
  rw [Fintype.card_congr equivFun, Fintype.card_fun, Fintype.card_fin]

end DisjointPair

/-! ### Euclidean scenes and margins (Definitions 2.1 and 2.2) -/

/-- A scene `𝒞 = (d, (C_e)_{e ∈ E})` over a site type `E` (Definition 2.1, `def:scene`): each site
is assigned a nonempty compact convex body in `ℝ^d`. -/
@[ext]
structure Scene (E : Type*) (d : ℕ) where
  /-- The convex body `C_e ⊆ ℝ^d` attached to site `e`. -/
  body : E → Set (EuclideanSpace ℝ (Fin d))
  /-- Each body is nonempty. -/
  nonempty : ∀ e, (body e).Nonempty
  /-- Each body is compact. -/
  compact : ∀ e, IsCompact (body e)
  /-- Each body is convex. -/
  convex : ∀ e, Convex ℝ (body e)

namespace Scene

variable {E : Type*} {d : ℕ}

/-- The joint convex hull `K_𝒞(A) = conv(⋃_{a ∈ A} C_a)` of a finite set of sites
(Definition 2.1). -/
def hull (C : Scene E d) (A : Finset E) : Set (EuclideanSpace ℝ (Fin d)) :=
  convexHull ℝ (⋃ a ∈ A, C.body a)

@[simp] theorem hull_empty (C : Scene E d) : C.hull ∅ = ∅ :=
  show C.hull ∅ = ∅ by simp [hull]

theorem subset_hull (C : Scene E d) {A : Finset E} {a : E} (ha : a ∈ A) :
    C.body a ⊆ C.hull A :=
  (Set.subset_biUnion_of_mem ha).trans (subset_convexHull ℝ _)

theorem hull_mono (C : Scene E d) {A A' : Finset E} (h : A ⊆ A') :
    C.hull A ⊆ C.hull A' :=
  convexHull_mono (Set.biUnion_subset_biUnion_left fun _ hx ↦ h hx)

theorem hull_nonempty (C : Scene E d) {A : Finset E} (hA : A.Nonempty) :
    (C.hull A).Nonempty := by
  obtain ⟨a, ha⟩ := hA
  exact (C.nonempty a).mono (C.subset_hull ha)

theorem hull_convex (C : Scene E d) (A : Finset E) : Convex ℝ (C.hull A) :=
  convex_convexHull ℝ _

theorem hull_compact (C : Scene E d) (A : Finset E) : IsCompact (C.hull A) :=
  (A.finite_toSet.isCompact_biUnion fun a _ ↦ C.compact a).convexHull

theorem hull_singleton (C : Scene E d) (e : E) : C.hull {e} = C.body e := by
  simp [hull, (C.convex e).convexHull_eq]

theorem hull_subset_of_convex (C : Scene E d) {A : Finset E}
    {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : ∀ e ∈ A, C.body e ⊆ S) (hcv : Convex ℝ S) : C.hull A ⊆ S :=
  convexHull_min (Set.iUnion₂_subset hS) hcv

/-- The apartness relation `‡_𝒞` of a scene (Definition 2.1): disjoint hulls. -/
def Apart (C : Scene E d) (p : DisjointPair E) : Prop :=
  Disjoint (C.hull p.left) (C.hull p.right)

/-- The complementary crossing (Radon partition) relation `≬_𝒞` of a scene (Definition 2.1). -/
def Cross (C : Scene E d) (p : DisjointPair E) : Prop :=
  ¬ C.Apart p

theorem apart_iff_disjoint (C : Scene E d) (p : DisjointPair E) :
    C.Apart p ↔ Disjoint (C.hull p.left) (C.hull p.right) := by rfl

theorem cross_iff_not_apart (C : Scene E d) (p : DisjointPair E) :
    C.Cross p ↔ ¬ C.Apart p := by rfl

theorem apart_iff_inter_empty (C : Scene E d) (p : DisjointPair E) :
    C.Apart p ↔ C.hull p.left ∩ C.hull p.right = ∅ :=
  Set.disjoint_iff_inter_eq_empty (s := C.hull p.left) (t := C.hull p.right)

theorem cross_iff_inter_nonempty (C : Scene E d) (p : DisjointPair E) :
    C.Cross p ↔ (C.hull p.left ∩ C.hull p.right).Nonempty := by
  rw [Cross, C.apart_iff_inter_empty p, Set.nonempty_iff_ne_empty]

end Scene

/-- The Euclidean margin `μ(K, L) ∈ [0, ∞]` between two sets in `ℝ^d` (Definition 2.2,
`def:margin`). It equals `∞` (`⊤`) when either set is empty, and `min {‖x - y‖ : x ∈ K, y ∈ L}`
for nonempty compact sets. -/
noncomputable def margin {d : ℕ} (K L : Set (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  ⨅ x ∈ K, ⨅ y ∈ L, edist x y

theorem margin_le_edist {d : ℕ} {K L : Set (EuclideanSpace ℝ (Fin d))}
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ K) (hy : y ∈ L) :
    margin K L ≤ edist x y :=
  iInf₂_le_of_le x hx (iInf₂_le y hy)

theorem le_margin_iff {d : ℕ} {K L : Set (EuclideanSpace ℝ (Fin d))} {c : ℝ≥0∞} :
    c ≤ margin K L ↔ ∀ x ∈ K, ∀ y ∈ L, c ≤ edist x y := by
  simp [margin]

theorem margin_comm {d : ℕ} (K L : Set (EuclideanSpace ℝ (Fin d))) :
    margin K L = margin L K := by
  unfold margin
  rw [iInf₂_comm]
  exact iInf_congr fun y ↦ iInf_congr fun _ ↦ iInf_congr fun x ↦ iInf_congr fun _ ↦ edist_comm x y

@[simp] theorem margin_empty_left {d : ℕ} (L : Set (EuclideanSpace ℝ (Fin d))) :
    margin ∅ L = ⊤ := by
  simp [margin]

@[simp] theorem margin_empty_right {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) :
    margin K ∅ = ⊤ := by
  rw [margin_comm, margin_empty_left]

theorem margin_anti {d : ℕ} {K K' L L' : Set (EuclideanSpace ℝ (Fin d))}
    (hK : K' ⊆ K) (hL : L' ⊆ L) : margin K L ≤ margin K' L' := by
  unfold margin
  exact le_iInf₂ fun x hx ↦ le_iInf₂ fun y hy ↦ iInf₂_le_of_le x (hK hx) (iInf₂_le y (hL hy))

/-- The scene margin `μ_𝒞(A, B) = μ(K_𝒞(A), K_𝒞(B))` (Definition 2.2, `def:margin`). -/
noncomputable def Scene.margin {E : Type*} {d : ℕ} (C : Scene E d) (p : DisjointPair E) : ℝ≥0∞ :=
  _root_.Papers.arxiv_2606_12676.margin (C.hull p.left) (C.hull p.right)

theorem Scene.margin_eq {E : Type*} {d : ℕ} (C : Scene E d) (p : DisjointPair E) :
    C.margin p = _root_.Papers.arxiv_2606_12676.margin (C.hull p.left) (C.hull p.right) := by rfl

/-! ### Apartness separoids and acyclic separoids (Definition 3.1) -/

/-- An apartness separoid `Σ = (E, ‡)` over a site type `E` (Definition 3.1, `def:as`): a relation
on `𝒟(E)` satisfying symmetry `(A1)`, bilateral subsumption `(A2)`, and vacuity `(A3)`. -/
structure ApartnessSeparoid (E : Type*) where
  /-- The apartness relation `‡ ⊆ 𝒟(E)`. -/
  apartSet : Set (DisjointPair E)
  /-- `(A1)` Symmetry: `A ‡ B → B ‡ A`. -/
  symm : ∀ p, p ∈ apartSet → p.swap ∈ apartSet
  /-- `(A2)` Bilateral subsumption: `A ‡ B` and `(A', B') ⊑ (A, B)` imply `A' ‡ B'`. -/
  subsumption : ∀ {p q}, q ∈ apartSet → p.dominates q → p ∈ apartSet
  /-- `(A3)` Vacuity: `∅ ‡ B` for every `B ⊆ E`. -/
  vacuous_left : ∀ B : Finset E, DisjointPair.emptyLeft B ∈ apartSet

namespace ApartnessSeparoid

variable {E : Type*}

/-- Membership in the apartness relation `‡_Σ` (written `S.apart p`). -/
@[expose] def apart (S : ApartnessSeparoid E) (p : DisjointPair E) : Prop :=
  p ∈ S.apartSet

@[ext] theorem ext {S T : ApartnessSeparoid E}
    (h : ∀ p : DisjointPair E, S.apart p ↔ T.apart p) : S = T := by
  cases S; cases T; congr; ext p; exact h p

theorem apart_swap_iff (S : ApartnessSeparoid E) (p : DisjointPair E) :
    S.apart p.swap ↔ S.apart p :=
  ⟨fun h ↦ p.swap_swap ▸ S.symm p.swap h, S.symm p⟩

theorem apart_of_isVacuous (S : ApartnessSeparoid E) {p : DisjointPair E}
    (hp : p.IsVacuous) : S.apart p := by
  rcases hp with h | h
  · have heq : p = DisjointPair.emptyLeft p.right := DisjointPair.ext h rfl
    exact heq ▸ S.vacuous_left p.right
  · have heq : p.swap = DisjointPair.emptyLeft p.left := DisjointPair.ext h rfl
    exact (S.apart_swap_iff p).mp (heq ▸ S.vacuous_left p.left)

/-- The crossing (Radon partition) relation `≬_Σ = 𝒟(E) \ ‡` (Definition 3.1). -/
def Cross (S : ApartnessSeparoid E) (p : DisjointPair E) : Prop :=
  ¬ S.apart p

theorem cross_iff (S : ApartnessSeparoid E) (p : DisjointPair E) :
    S.Cross p ↔ ¬ S.apart p := by rfl

theorem isBilateral_of_cross (S : ApartnessSeparoid E) {p : DisjointPair E}
    (hp : S.Cross p) : p.IsBilateral :=
  DisjointPair.isBilateral_iff_not_isVacuous.mpr fun hv ↦ hp (S.apart_of_isVacuous hv)

theorem cross_swap_iff (S : ApartnessSeparoid E) (p : DisjointPair E) :
    S.Cross p.swap ↔ S.Cross p :=
  not_congr (S.apart_swap_iff p)

theorem cross_of_dominates (S : ApartnessSeparoid E) {p q : DisjointPair E}
    (hp : S.Cross p) (h : p.dominates q) : S.Cross q :=
  fun hq ↦ hp (S.subsumption hq h)

/-- A Radon partition is minimal if it is `⊑`-minimal among crossing pairs (Definition 3.1). -/
def IsMinimalRadon (S : ApartnessSeparoid E) (p : DisjointPair E) : Prop :=
  S.Cross p ∧ ∀ q, S.Cross q → q.dominates p → q = p

theorem isMinimalRadon_iff (S : ApartnessSeparoid E) (p : DisjointPair E) :
    S.IsMinimalRadon p ↔ S.Cross p ∧ ∀ q, S.Cross q → q.dominates p → q = p := by rfl

/-- A bilateral separation is maximal if it is `⊑`-maximal among bilateral separations
(Definition 3.1). -/
def IsMaximalBilateral (S : ApartnessSeparoid E) (p : DisjointPair E) : Prop :=
  p.IsBilateral ∧ S.apart p ∧ ∀ q, q.IsBilateral → S.apart q → p.dominates q → q = p

theorem isMaximalBilateral_iff (S : ApartnessSeparoid E) (p : DisjointPair E) :
    S.IsMaximalBilateral p ↔
      p.IsBilateral ∧ S.apart p ∧ ∀ q, q.IsBilateral → S.apart q → p.dominates q → q = p := by rfl

theorem isMinimalRadon_swap_iff (S : ApartnessSeparoid E) (p : DisjointPair E) :
    S.IsMinimalRadon p.swap ↔ S.IsMinimalRadon p := by
  constructor
  · rintro ⟨hc, hmin⟩
    refine ⟨(S.cross_swap_iff p).mp hc, fun q hqc hqp ↦ ?_⟩
    have hq := hmin q.swap ((S.cross_swap_iff q).mpr hqc)
      (DisjointPair.dominates_swap_iff.mpr hqp)
    simpa using congrArg DisjointPair.swap hq
  · rintro ⟨hc, hmin⟩
    refine ⟨(S.cross_swap_iff p).mpr hc, fun q hqc hqp ↦ ?_⟩
    have hq := hmin q.swap ((S.cross_swap_iff q).mpr hqc)
      (by simpa using DisjointPair.dominates_swap_iff.mpr hqp)
    simpa using congrArg DisjointPair.swap hq

theorem isMaximalBilateral_swap_iff (S : ApartnessSeparoid E) (p : DisjointPair E) :
    S.IsMaximalBilateral p.swap ↔ S.IsMaximalBilateral p := by
  constructor
  · rintro ⟨hb, ha, hmax⟩
    refine ⟨DisjointPair.isBilateral_swap.mp hb, (S.apart_swap_iff p).mp ha,
      fun q hqb hqa hpq ↦ ?_⟩
    have hq := hmax q.swap (DisjointPair.isBilateral_swap.mpr hqb)
      ((S.apart_swap_iff q).mpr hqa) (DisjointPair.dominates_swap_iff.mpr hpq)
    simpa using congrArg DisjointPair.swap hq
  · rintro ⟨hb, ha, hmax⟩
    refine ⟨DisjointPair.isBilateral_swap.mpr hb, (S.apart_swap_iff p).mpr ha,
      fun q hqb hqa hpq ↦ ?_⟩
    have hq := hmax q.swap (DisjointPair.isBilateral_swap.mpr hqb)
      ((S.apart_swap_iff q).mpr hqa) (by simpa using DisjointPair.dominates_swap_iff.mpr hpq)
    simpa using congrArg DisjointPair.swap hq

/-- The finite set of unordered maximal bilateral separations `M_Σ` (Definition 3.1). -/
noncomputable def maximalSeparations [Fintype E] [DecidableEq E]
    (S : ApartnessSeparoid E) : Finset (Sym2 (Finset E)) := by
  classical
  exact (Finset.univ.filter S.IsMaximalBilateral).image DisjointPair.toSym2

/-- The finite set of unordered minimal Radon partitions `R_Σ` (Definition 3.1). -/
noncomputable def minimalRadons [Fintype E] [DecidableEq E]
    (S : ApartnessSeparoid E) : Finset (Sym2 (Finset E)) := by
  classical
  exact (Finset.univ.filter S.IsMinimalRadon).image DisjointPair.toSym2

theorem mem_maximalSeparations_iff [Fintype E] [DecidableEq E]
    (S : ApartnessSeparoid E) {u : Sym2 (Finset E)} :
    u ∈ S.maximalSeparations ↔ ∃ p : DisjointPair E, S.IsMaximalBilateral p ∧ p.toSym2 = u := by
  classical
  exact show u ∈ S.maximalSeparations ↔ ∃ p : DisjointPair E, S.IsMaximalBilateral p ∧ p.toSym2 = u
    by simp [maximalSeparations]

theorem mem_minimalRadons_iff [Fintype E] [DecidableEq E]
    (S : ApartnessSeparoid E) {u : Sym2 (Finset E)} :
    u ∈ S.minimalRadons ↔ ∃ p : DisjointPair E, S.IsMinimalRadon p ∧ p.toSym2 = u := by
  classical
  exact show u ∈ S.minimalRadons ↔ ∃ p : DisjointPair E, S.IsMinimalRadon p ∧ p.toSym2 = u
    by simp [minimalRadons]

/-- The `d`-dimensional simploid `σ^d` on `Fin (d + 1)` in which every disjoint pair is apart
(Definition 4.15, `def:simploid`). -/
def simploid (d : ℕ) : ApartnessSeparoid (Fin (d + 1)) where
  apartSet := Set.univ
  symm _ _ := trivial
  subsumption _ _ := trivial
  vacuous_left _ := trivial

@[simp] theorem simploid_apart (d : ℕ) (p : DisjointPair (Fin (d + 1))) :
    (simploid d).apart p := by
  cases p; exact Set.mem_univ _

theorem simploid_not_cross (d : ℕ) (p : DisjointPair (Fin (d + 1))) :
    ¬ (simploid d).Cross p := fun h ↦ h (simploid_apart d p)

end ApartnessSeparoid

/-- An acyclic separoid `(E, †)` in the sense of Strausz (Section 3, `sec:separoids`). -/
structure AcyclicSeparoid (E : Type*) [Fintype E] where
  /-- The Radon-partition relation `† ⊆ 2^E × 2^E`. -/
  relSet : Set (Finset E × Finset E)
  /-- `(∘)` Symmetry: `A † B → B † A`. -/
  symm : ∀ A B, (A, B) ∈ relSet → (B, A) ∈ relSet
  /-- `(∘∘)` Disjointness: `A † B → A ∩ B = ∅`. -/
  disjoint : ∀ A B, (A, B) ∈ relSet → Disjoint A B
  /-- `(∘∘∘)` Monotonicity: `A † B` and `C ⊆ E \ A` imply `A † (B ∪ C)`. -/
  mono_right : ∀ A B C [DecidableEq E], (A, B) ∈ relSet → Disjoint A C → (A, B ∪ C) ∈ relSet
  /-- Acyclicity: `¬ (∅ † E)`. -/
  acyclic : (∅, Finset.univ) ∉ relSet

/-- Membership in the Radon-partition relation `†` (written `T.rel A B`). -/
@[expose] def AcyclicSeparoid.rel {E : Type*} [Fintype E]
    (T : AcyclicSeparoid E) (A B : Finset E) : Prop :=
  (A, B) ∈ T.relSet

@[ext] theorem AcyclicSeparoid.ext {E : Type*} [Fintype E] {S T : AcyclicSeparoid E}
    (h : ∀ A B : Finset E, S.rel A B ↔ T.rel A B) : S = T := by
  cases S; cases T; congr; ext ⟨A, B⟩; exact h A B

/-! ### Closure operator `cl(Γ)` (Definition 3.4) -/

/-- The apartness-separoid closure relation `cl(Γ) ⊆ 𝒟(E)` generated by `Γ ⊆ 𝒟(E)`
(Definition 3.4, `def:closure`). -/
def closureRel {E : Type*} (Γ : Set (DisjointPair E)) (p : DisjointPair E) : Prop :=
  p.IsVacuous ∨ ∃ q ∈ Γ, p.dominates q ∨ p.dominates q.swap

/-- The apartness separoid `Σ_Γ` with apartness relation `cl(Γ)` (Definition 3.4 / Lemma 3.5). -/
def closureSeparoid {E : Type*} (Γ : Set (DisjointPair E)) : ApartnessSeparoid E where
  apartSet := {p | closureRel Γ p}
  symm p hp := by
    rcases hp with hv | ⟨q, hq, h | h⟩
    · exact Or.inl (DisjointPair.isVacuous_swap.mpr hv)
    · exact Or.inr ⟨q, hq, Or.inr (DisjointPair.dominates_swap_iff.mpr h)⟩
    · exact Or.inr ⟨q, hq, Or.inl (by simpa using DisjointPair.dominates_swap_iff.mpr h)⟩
  subsumption {p q} hq hpq := by
    rcases hq with hv | ⟨r, hr, h | h⟩
    · exact Or.inl (DisjointPair.isVacuous_of_dominates hv hpq)
    · exact Or.inr ⟨r, hr, Or.inl (DisjointPair.dominates_trans hpq h)⟩
    · exact Or.inr ⟨r, hr, Or.inr (DisjointPair.dominates_trans hpq h)⟩
  vacuous_left B := Or.inl (Or.inl rfl)

theorem mem_closureSeparoid_iff {E : Type*} (Γ : Set (DisjointPair E)) (p : DisjointPair E) :
    (closureSeparoid Γ).apart p ↔
      p.IsVacuous ∨ ∃ q ∈ Γ, p.dominates q ∨ p.dominates q.swap := by rfl

/-! ### Language `𝓛_E` and consequence relations (Definition 3.9) -/

/-- Propositional formulas in the apartness language `𝓛_E` over atoms `⟨A ‡ B⟩` for
`(A, B) ∈ 𝒟(E)` (Definition 3.9, `def:language`). -/
inductive Formula (E : Type*) where
  /-- Atomic apartness assertion `⟨A ‡ B⟩`. -/
  | atom (p : DisjointPair E)
  /-- Classical negation `¬ φ`. -/
  | neg (φ : Formula E)
  /-- Conjunction `φ ∧ ψ`. -/
  | and (φ ψ : Formula E)
  /-- Disjunction `φ ∨ ψ`. -/
  | or (φ ψ : Formula E)
  /-- Material implication `φ → ψ`. -/
  | imp (φ ψ : Formula E)

namespace Formula

variable {E : Type*}

/-- Classical propositional evaluation of a formula under an atom valuation `v`. -/
@[expose] def eval (v : DisjointPair E → Prop) : Formula E → Prop
  | atom p => v p
  | neg φ => ¬ φ.eval v
  | and φ ψ => φ.eval v ∧ ψ.eval v
  | or φ ψ => φ.eval v ∨ ψ.eval v
  | imp φ ψ => φ.eval v → ψ.eval v

theorem eval_atom (v : DisjointPair E → Prop) (p : DisjointPair E) :
    (atom p).eval v ↔ v p := by rfl

theorem eval_neg (v : DisjointPair E → Prop) (φ : Formula E) :
    φ.neg.eval v ↔ ¬ φ.eval v := by rfl

theorem eval_and (v : DisjointPair E → Prop) (φ ψ : Formula E) :
    (φ.and ψ).eval v ↔ φ.eval v ∧ ψ.eval v := by rfl

theorem eval_or (v : DisjointPair E → Prop) (φ ψ : Formula E) :
    (φ.or ψ).eval v ↔ φ.eval v ∨ ψ.eval v := by rfl

theorem eval_imp (v : DisjointPair E → Prop) (φ ψ : Formula E) :
    (φ.imp ψ).eval v ↔ (φ.eval v → ψ.eval v) := by rfl

/-- Boolean evaluation of a formula under a Boolean atom valuation `v`. -/
@[expose] def evalBool (v : DisjointPair E → Bool) : Formula E → Bool
  | atom p => v p
  | neg φ => !φ.evalBool v
  | and φ ψ => φ.evalBool v && ψ.evalBool v
  | or φ ψ => φ.evalBool v || ψ.evalBool v
  | imp φ ψ => !φ.evalBool v || ψ.evalBool v

theorem evalBool_atom (v : DisjointPair E → Bool) (p : DisjointPair E) :
    (atom p).evalBool v = v p := rfl

theorem evalBool_neg (v : DisjointPair E → Bool) (φ : Formula E) :
    φ.neg.evalBool v = !φ.evalBool v := rfl

theorem evalBool_and (v : DisjointPair E → Bool) (φ ψ : Formula E) :
    (φ.and ψ).evalBool v = (φ.evalBool v && ψ.evalBool v) := rfl

theorem evalBool_or (v : DisjointPair E → Bool) (φ ψ : Formula E) :
    (φ.or ψ).evalBool v = (φ.evalBool v || ψ.evalBool v) := rfl

theorem evalBool_imp (v : DisjointPair E → Bool) (φ ψ : Formula E) :
    (φ.imp ψ).evalBool v = (!φ.evalBool v || ψ.evalBool v) := rfl

theorem evalBool_eq_true_iff (v : DisjointPair E → Bool) (φ : Formula E) :
    φ.evalBool v = true ↔ φ.eval (fun p ↦ v p = true) := by
  induction φ with
  | atom p => rfl
  | neg φ ih =>
    simp only [evalBool, eval, Bool.not_eq_true', ← ih]
    cases φ.evalBool v <;> simp
  | and φ ψ ih₁ ih₂ => simp [evalBool, eval, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [evalBool, eval, ih₁, ih₂]
  | imp φ ψ ih₁ ih₂ =>
    simp only [evalBool, eval, Bool.or_eq_true, Bool.not_eq_true', ← ih₁, ← ih₂]
    cases φ.evalBool v <;> cases ψ.evalBool v <;> simp

/-- Finite disjunction of a list of formulas, defaulting to a falsum `¬⟨∅ ‡ ∅⟩` on `[]`. -/
def bigOr : List (Formula E) → Formula E
  | [] => neg (atom (DisjointPair.emptyLeft ∅))
  | [φ] => φ
  | φ :: ψ :: rest => or φ (bigOr (ψ :: rest))

theorem eval_bigOr_of_ne_nil (v : DisjointPair E → Prop) {l : List (Formula E)} (hl : l ≠ []) :
    (bigOr l).eval v ↔ ∃ φ ∈ l, φ.eval v := by
  induction l with
  | nil => exact absurd rfl hl
  | cons φ rest ih =>
    cases rest with
    | nil => exact show (bigOr [φ]).eval v ↔ ∃ ψ ∈ [φ], ψ.eval v by simp [bigOr]
    | cons ψ tail =>
      simp only [bigOr, eval, ih (List.cons_ne_nil ψ tail), List.mem_cons, exists_eq_or_imp]

/-- Map a formula along an injection `f : E ↪ E'` of site alphabets (Remark 5.9). -/
def map {E' : Type*} (f : E ↪ E') : Formula E → Formula E'
  | atom p => atom (p.map f)
  | neg φ => neg (φ.map f)
  | and φ ψ => and (φ.map f) (ψ.map f)
  | or φ ψ => or (φ.map f) (ψ.map f)
  | imp φ ψ => imp (φ.map f) (ψ.map f)

@[simp] theorem map_atom {E' : Type*} (f : E ↪ E') (p : DisjointPair E) :
    (atom p).map f = atom (p.map f) := by rfl

@[simp] theorem map_neg {E' : Type*} (f : E ↪ E') (φ : Formula E) :
    φ.neg.map f = (φ.map f).neg := by rfl

@[simp] theorem map_and {E' : Type*} (f : E ↪ E') (φ ψ : Formula E) :
    (φ.and ψ).map f = (φ.map f).and (ψ.map f) := by rfl

@[simp] theorem map_or {E' : Type*} (f : E ↪ E') (φ ψ : Formula E) :
    (φ.or ψ).map f = (φ.map f).or (ψ.map f) := by rfl

@[simp] theorem map_imp {E' : Type*} (f : E ↪ E') (φ ψ : Formula E) :
    (φ.imp ψ).map f = (φ.map f).imp (ψ.map f) := by rfl

theorem eval_map {E' : Type*} (f : E ↪ E') (v : DisjointPair E' → Prop) (φ : Formula E) :
    (φ.map f).eval v ↔ φ.eval (fun p ↦ v (p.map f)) := by
  induction φ with
  | atom p => exact show v (p.map f) ↔ v (p.map f) from Iff.rfl
  | neg φ ih => simp [map, eval, ih]
  | and φ ψ ih₁ ih₂ => simp [map, eval, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [map, eval, ih₁, ih₂]
  | imp φ ψ ih₁ ih₂ => simp [map, eval, ih₁, ih₂]

end Formula

/-- Satisfaction `Σ ⊨ φ` of a formula in an apartness separoid (Definition 3.9). -/
def ApartnessSeparoid.Models {E : Type*} (S : ApartnessSeparoid E) (φ : Formula E) : Prop :=
  φ.eval S.apart

theorem ApartnessSeparoid.models_iff {E : Type*} (S : ApartnessSeparoid E) (φ : Formula E) :
    S.Models φ ↔ φ.eval S.apart := by rfl

/-- Satisfaction `𝒞 ⊨ φ` of a formula in a Euclidean scene (Definition 3.9). -/
def Scene.Models {E : Type*} {d : ℕ} (C : Scene E d) (φ : Formula E) : Prop :=
  φ.eval C.Apart

theorem Scene.models_iff {E : Type*} {d : ℕ} (C : Scene E d) (φ : Formula E) :
    C.Models φ ↔ φ.eval C.Apart := by rfl

/-- Separoid semantic consequence `Γ ⊨_sep φ` (Definition 3.9). -/
def EntailsSep {E : Type*} (Γ : Set (Formula E)) (φ : Formula E) : Prop :=
  ∀ S : ApartnessSeparoid E, (∀ γ ∈ Γ, S.Models γ) → S.Models φ

theorem entailsSep_iff {E : Type*} {Γ : Set (Formula E)} {φ : Formula E} :
    EntailsSep Γ φ ↔ ∀ S : ApartnessSeparoid E, (∀ γ ∈ Γ, S.Models γ) → S.Models φ := by rfl

/-- Geometric semantic consequence `Γ ⊨_geo φ` across all ambient dimensions (Definition 3.9). -/
def EntailsGeo {E : Type*} (Γ : Set (Formula E)) (φ : Formula E) : Prop :=
  ∀ (d : ℕ) (C : Scene E d), (∀ γ ∈ Γ, C.Models γ) → C.Models φ

theorem entailsGeo_iff {E : Type*} {Γ : Set (Formula E)} {φ : Formula E} :
    EntailsGeo Γ φ ↔ ∀ (d : ℕ) (C : Scene E d), (∀ γ ∈ Γ, C.Models γ) → C.Models φ := by rfl

/-- Fixed-dimension semantic consequence `Γ ⊨_d φ` over scenes in `ℝ^d` (Definition 3.9). -/
def EntailsDim {E : Type*} (d : ℕ) (Γ : Set (Formula E)) (φ : Formula E) : Prop :=
  ∀ C : Scene E d, (∀ γ ∈ Γ, C.Models γ) → C.Models φ

theorem entailsDim_iff {E : Type*} {d : ℕ} {Γ : Set (Formula E)} {φ : Formula E} :
    EntailsDim d Γ φ ↔ ∀ C : Scene E d, (∀ γ ∈ Γ, C.Models γ) → C.Models φ := by rfl

/-! ### Realizability and geometric dimension (Definition 4.1) -/

/-- A scene `𝒞` realizes an apartness separoid `Σ` when `‡_𝒞 = ‡_Σ` (Definition 4.1, `def:gd`). -/
def Scene.Realizes {E : Type*} {d : ℕ} (C : Scene E d) (S : ApartnessSeparoid E) : Prop :=
  ∀ p : DisjointPair E, C.Apart p ↔ S.apart p

theorem Scene.realizes_iff {E : Type*} {d : ℕ} (C : Scene E d) (S : ApartnessSeparoid E) :
    C.Realizes S ↔ ∀ p : DisjointPair E, C.Apart p ↔ S.apart p := by rfl

/-- The geometric dimension `gd(Σ)` of an apartness separoid: the least `d` such that some scene
in `ℝ^d` realizes `Σ` (Definition 4.1, `def:gd`). -/
noncomputable def geomDim {E : Type*} (S : ApartnessSeparoid E) : ℕ :=
  sInf {d : ℕ | ∃ C : Scene E d, C.Realizes S}

theorem geomDim_le_of_realizes {E : Type*} {d : ℕ} {S : ApartnessSeparoid E}
    {C : Scene E d} (hC : C.Realizes S) : geomDim S ≤ d :=
  Nat.sInf_le ⟨C, hC⟩

theorem le_geomDim_of_forall {E : Type*} {n : ℕ} {S : ApartnessSeparoid E}
    (hex : ∃ d, ∃ C : Scene E d, C.Realizes S)
    (h : ∀ d, (∃ C : Scene E d, C.Realizes S) → n ≤ d) : n ≤ geomDim S :=
  le_csInf hex h

/-! ### Finite access models and cost tracking (Definition 3.6) -/

/-- Resource usage of an enumeration run: number of table-entry reads or oracle queries
(`queries`) and number of set-comparison bit operations (`bitOps`). -/
structure EnumCost where
  /-- Number of table-entry reads or membership-oracle queries. -/
  queries : ℕ
  /-- Number of bit-vector set-comparison operations. -/
  bitOps : ℕ
  deriving DecidableEq

/-- The four finite access models of Definition 3.6 (`def:presentations`). -/
inductive AccessModel (E : Type*) where
  /-- Full truth table on `𝒟(E)`. -/
  | fullTable (table : DisjointPair E → Bool)
  /-- Positive generator list `G ⊆ 𝒟(E)` representing `cl(G)`. -/
  | generators (G : List (DisjointPair E))
  /-- Minimal-Radon presentation `R₀` of bilateral pairs. -/
  | minRadon (R₀ : List (DisjointPair E))
  /-- Membership oracle on `𝒟(E)`. -/
  | oracle (query : DisjointPair E → Bool)

attribute [nolint defsWithUnderscore]
  AcyclicSeparoid.rel
  AcyclicSeparoid.relSet
  ApartnessSeparoid.Cross
  ApartnessSeparoid.IsMaximalBilateral
  ApartnessSeparoid.IsMinimalRadon
  ApartnessSeparoid.Models
  ApartnessSeparoid.apart
  ApartnessSeparoid.apartSet
  ApartnessSeparoid.maximalSeparations
  ApartnessSeparoid.minimalRadons
  ApartnessSeparoid.simploid
  DisjointPair.IsBilateral
  DisjointPair.IsVacuous
  DisjointPair.dominates
  DisjointPair.emptyLeft
  DisjointPair.emptyRight
  DisjointPair.equivFun
  DisjointPair.instDecidableEq
  DisjointPair.instDecidablePredIsBilateral
  DisjointPair.instDecidablePredIsVacuous
  DisjointPair.instDecidableRelDominatesOfDecidableEq
  DisjointPair.instFintype
  DisjointPair.left
  DisjointPair.map
  DisjointPair.right
  DisjointPair.sdominates
  DisjointPair.support
  DisjointPair.swap
  DisjointPair.sym2Support
  DisjointPair.toSym2
  EntailsDim
  EntailsGeo
  EntailsSep
  EnumCost.bitOps
  EnumCost.queries
  Formula.bigOr
  Formula.eval
  Formula.evalBool
  Formula.map
  Scene.Apart
  Scene.Cross
  Scene.Models
  Scene.Realizes
  Scene.body
  Scene.hull
  Scene.margin
  closureRel
  closureSeparoid
  geomDim
  instDecidableEqEnumCost
  instDecidableEqEnumCost.decEq
  margin

end Papers.arxiv_2606_12676
