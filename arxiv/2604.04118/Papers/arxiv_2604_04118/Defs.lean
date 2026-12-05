module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishal Routh, Shuyang Bai, "Heavy Tailed
   Homogeneous Structural Causal Models", arXiv:2604.04118, https://arxiv.org/abs/2604.04118.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Probability.Cdf.Basic
public import PaperLib.Probability.Independence.IIDSample
public import PaperLib.Statistics.Causal.DSeparation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Probability.CDF

import Mathlib.Topology.Order.Compact

/-!
# Heavy-Tailed Homogeneous Structural Causal Models: Core Definitions

Foundational definitions and structural properties for Heavy-Tailed Homogeneous Structural
Causal Models (HT-HSCMs), Ancestral Impulse-Response (AIR) matrices, standardized AIR matrices,
and standardized Causal Tail Coefficients (CTCs) on finite directed acyclic graphs.

## Main declarations

- `Papers.arxiv_2604_04118.pa`, `Papers.arxiv_2604_04118.an`,
  `Papers.arxiv_2604_04118.An`, `Papers.arxiv_2604_04118.de`,
  `Papers.arxiv_2604_04118.De`, `Papers.arxiv_2604_04118.DirectedPath`: parent, strict/weak
  ancestor, strict/weak descendant sets, and positive-length directed paths on a digraph.
- `Papers.arxiv_2604_04118.IsRVPos`: positive regularly varying random variables of tail
  index `α > 0`.
- `Papers.arxiv_2604_04118.IsLocalStructuralFn`, `Papers.arxiv_2604_04118.IsCoordMono`,
  `Papers.arxiv_2604_04118.ancestralAgg`: local structural functions, coordinatewise
  monotonicity, and recursive ancestral aggregation maps along a DAG.
- `Papers.arxiv_2604_04118.HTHSCM`, `Papers.arxiv_2604_04118.HTHSCM.airMatrix`,
  `Papers.arxiv_2604_04118.HTHSCM.stdAirMatrix`, `Papers.arxiv_2604_04118.HTHSCM.stdCTC`,
  `Papers.arxiv_2604_04118.HTHSCM.stdCTCMatrix`: HT-HSCM carrier, AIR and standardized AIR
  matrices, and standardized CTCs.

## Source correspondence

- `main.tex`:
  - Section 2.1 (`pa`, `an`, `An`, `de`, `De`, directed paths): `pa`, `an`, `An`, `de`, `De`,
    `DirectedPath`.
  - Section 2.2 (`RV_+(\alpha)`): `IsRVPos`, `isRVPos_iff_exists_slowlyVarying`.
  - Definition  and Remark:
    `IsLocalStructuralFn`, `IsCoordMono`, `HTHSCM`.
  - Equation : `ancestralAgg`, `ancestralAgg_eq`,
    `HTHSCM.X_eq_ancestralAgg`.
  - Definition : `HTHSCM.airMatrix`.
  - Definition : `HTHSCM.stdAirMatrix`.
  - Definition : `HTHSCM.condTailExpectation`, `HTHSCM.stdCTC`,
    `HTHSCM.stdCTCMatrix`.

## Formalization Notes

- In Definition  (Property 5) and `main.tex` line 197, coordinate deletion
  monotonicity alone is not preserved under recursive composition along a DAG; `HTHSCM` includes
  coordinatewise monotonicity (`IsCoordMono`) so that `ancestralAgg` inherits Properties 1–5.
-/

public section

open Filter MeasureTheory ProbabilityTheory Relation Set
open scoped Asymptotics ENNReal NNReal Topology

namespace Papers.arxiv_2604_04118

/-! ### 1. Graph-Theoretic Notions on DAGs -/

section GraphNotions

variable {V : Type*}

/-- The parent set `pa(i) = {j ∈ V | j → i}` of a node `i` in a digraph `D`. -/
def pa (D : Digraph V) (i : V) : Set V := D.inNeighborSet i

@[simp] lemma mem_pa_iff {D : Digraph V} {i j : V} : j ∈ pa D i ↔ D.Adj j i := Iff.rfl

/-- The strict ancestor set `an(i) = {h ∈ V | h ⇝ i}` of nodes with a positive-length directed
path to `i`. -/
def an (D : Digraph V) (i : V) : Set V := {h : V | TransGen D.Adj h i}

@[simp] lemma mem_an_iff {D : Digraph V} {i h : V} : h ∈ an D i ↔ TransGen D.Adj h i := Iff.rfl

/-- The weak ancestor set `An(i) = an(i) ∪ {i}` of nodes reaching `i` in zero or more steps. -/
def An (D : Digraph V) (i : V) : Set V := D.ancestorSet {i}

@[simp] lemma mem_An_iff {D : Digraph V} {i h : V} : h ∈ An D i ↔ ReflTransGen D.Adj h i := by
  simp [An, Digraph.mem_ancestorSet_iff]

lemma self_mem_An (D : Digraph V) (i : V) : i ∈ An D i :=
  mem_An_iff.mpr ReflTransGen.refl

/-- The strict descendant set `de(j) = {i ∈ V | j ⇝ i}` of nodes reachable from `j` in one or
more steps. -/
def de (D : Digraph V) (j : V) : Set V := {i : V | TransGen D.Adj j i}

@[simp] lemma mem_de_iff {D : Digraph V} {j i : V} : i ∈ de D j ↔ TransGen D.Adj j i := Iff.rfl

/-- The weak descendant set `De(j) = de(j) ∪ {j}` of nodes reachable from `j` in zero or more
steps. -/
def De (D : Digraph V) (j : V) : Set V := D.descendantSet {j}

@[simp] lemma mem_De_iff {D : Digraph V} {j i : V} : i ∈ De D j ↔ ReflTransGen D.Adj j i := by
  simp [De, Digraph.mem_descendantSet_iff]

lemma self_mem_De (D : Digraph V) (j : V) : j ∈ De D j :=
  mem_De_iff.mpr ReflTransGen.refl

lemma mem_de_iff_mem_an {D : Digraph V} {j i : V} : i ∈ de D j ↔ j ∈ an D i := Iff.rfl

lemma mem_De_iff_mem_An {D : Digraph V} {j i : V} : i ∈ De D j ↔ j ∈ An D i := by
  simp [mem_De_iff, mem_An_iff]

lemma An_eq_insert_an (D : Digraph V) (i : V) : An D i = insert i (an D i) := by
  ext h
  simp only [mem_An_iff, mem_insert_iff, mem_an_iff, reflTransGen_iff_eq_or_transGen, eq_comm]

lemma De_eq_insert_de (D : Digraph V) (j : V) : De D j = insert j (de D j) := by
  ext i
  simp only [mem_De_iff, mem_insert_iff, mem_de_iff, reflTransGen_iff_eq_or_transGen, eq_comm]

lemma an_subset_An (D : Digraph V) (i : V) : an D i ⊆ An D i :=
  fun _ h ↦ mem_An_iff.mpr h.to_reflTransGen

lemma not_mem_an_self {D : Digraph V} (hD : D.IsAcyclic) (i : V) : i ∉ an D i :=
  hD.not_transGen_self i

lemma mem_an_iff_mem_An_and_ne {D : Digraph V} (hD : D.IsAcyclic) {h i : V} :
    h ∈ an D i ↔ h ∈ An D i ∧ h ≠ i := by
  rw [An_eq_insert_an, mem_insert_iff]
  constructor
  · intro hh; exact ⟨Or.inr hh, fun heq ↦ not_mem_an_self hD i (heq ▸ hh)⟩
  · rintro ⟨rfl | hh, hne⟩
    · exact (hne rfl).elim
    · exact hh

lemma An_subset_An_of_mem_An {D : Digraph V} {u i : V} (hu : u ∈ An D i) : An D u ⊆ An D i :=
  fun _ hv ↦ mem_An_iff.mpr ((mem_An_iff.mp hv).trans (mem_An_iff.mp hu))

lemma An_subset_An_of_adj {D : Digraph V} {u i : V} (hui : D.Adj u i) : An D u ⊆ An D i :=
  An_subset_An_of_mem_An (mem_An_iff.mpr (ReflTransGen.single hui))

lemma mem_an_of_adj {D : Digraph V} {u i : V} (hui : D.Adj u i) : u ∈ an D i :=
  TransGen.single hui

lemma An_eq_insert_biUnion_pa (D : Digraph V) (i : V) :
    An D i = insert i (⋃ u ∈ pa D i, An D u) := by
  ext h
  simp only [mem_An_iff, mem_insert_iff, mem_iUnion, mem_pa_iff, exists_prop]
  constructor
  · intro hh
    rcases reflTransGen_iff_eq_or_transGen.mp hh with rfl | htrans
    · exact Or.inl rfl
    · obtain ⟨u, hhu, hui⟩ := TransGen.tail'_iff.mp htrans
      exact Or.inr ⟨u, hui, hhu⟩
  · rintro (rfl | ⟨u, hui, hhu⟩)
    · exact ReflTransGen.refl
    · exact hhu.tail hui

lemma An_inter_eq_of_mem_An {D : Digraph V} {j i : V} (hj : j ∈ An D i) :
    An D i ∩ An D j = An D j :=
  inter_eq_right.mpr (An_subset_An_of_mem_An hj)

/-- A directed path of length `s ≥ 1` from `j` to `i` in `D`, represented as a nonempty
`TauCeti.ArrowWalk`. -/
structure DirectedPath (D : Digraph V) (j i : V) where
  /-- Underlying quiver walk from `j` to `i`. -/
  walk : TauCeti.ArrowWalk D.AdjHom j i
  /-- Positive-length requirement (`s ∈ ℤ_+`). -/
  length_pos : 0 < walk.length

/-- Auxiliary edge extractor along a `TauCeti.ArrowWalk`. -/
def arrowWalkEdges {D : Digraph V} {u v : V} (p : TauCeti.ArrowWalk D.AdjHom u v) :
    List (V × V) := by
  induction p with
  | nil => exact []
  | @cons b c q _ ih => exact ih ++ [(b, c)]

/-- The list of directed edges `(u, v)` traversed by a directed path. -/
def DirectedPath.edgeList {D : Digraph V} {j i : V} (p : DirectedPath D j i) : List (V × V) :=
  arrowWalkEdges p.walk

lemma wellFounded_transGen_adj [Finite V] {D : Digraph V} (hD : D.IsAcyclic) :
    WellFounded (TransGen D.Adj) := by
  have : IsStrictOrder V (TransGen D.Adj) := hD.isStrictOrder_transGen
  exact Finite.wellFounded_of_trans_of_irrefl (TransGen D.Adj)

lemma an_ssubset_an_of_mem_an {D : Digraph V} (hD : D.IsAcyclic) {h j : V} (hh : h ∈ an D j) :
    an D h ⊂ an D j := by
  refine ⟨fun k hk ↦ mem_an_iff.mpr ((mem_an_iff.mp hk).trans (mem_an_iff.mp hh)), fun hsub ↦ ?_⟩
  exact not_mem_an_self hD h (hsub hh)

/-- Finite set of strict ancestors of `i` when `V` is finite. -/
noncomputable def anFinset [Fintype V] (D : Digraph V) (i : V) : Finset V := by
  classical exact Finset.univ.filter (· ∈ an D i)

@[simp] lemma mem_anFinset_iff [Fintype V] {D : Digraph V} {i h : V} :
    h ∈ anFinset D i ↔ h ∈ an D i := by
  classical simp [anFinset]

/-- Finite set of weak ancestors of `i` when `V` is finite. -/
noncomputable def AnFinset [Fintype V] (D : Digraph V) (i : V) : Finset V := by
  classical exact Finset.univ.filter (· ∈ An D i)

@[simp] lemma mem_AnFinset_iff [Fintype V] {D : Digraph V} {i h : V} :
    h ∈ AnFinset D i ↔ h ∈ An D i := by
  classical simp [AnFinset]

lemma card_anFinset_lt_of_mem_an [Fintype V] {D : Digraph V} (hD : D.IsAcyclic) {h j : V}
    (hh : h ∈ an D j) :
    (anFinset D h).card < (anFinset D j).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun k hk ↦ mem_anFinset_iff.mpr ((an_ssubset_an_of_mem_an hD hh).1
    (mem_anFinset_iff.mp hk)), fun heq ↦ ?_⟩
  have hset : an D h = an D j := by
    ext k; rw [← mem_anFinset_iff, ← mem_anFinset_iff, heq]
  exact (an_ssubset_an_of_mem_an hD hh).2 (hset ▸ subset_rfl)

end GraphNotions

/-! ### 2. Regularly Varying Random Variables -/

section RegularVariation

/-- A non-negative random variable `X` on `(Ω, μ)` is regularly varying at `+∞` with tail index
`α > 0` (`RV_+(α)`) if `x ↦ μ.real {ω | x < X ω}` is regularly varying of index `-α`. -/
def IsRVPos {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ) (α : ℝ) : Prop :=
  0 < α ∧ Measurable X ∧ (∀ ω, 0 ≤ X ω) ∧
    Asymptotics.IsRegularlyVarying (fun x ↦ μ.real {ω | x < X ω}) (-α)

lemma IsRVPos.alpha_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {α : ℝ}
    (h : IsRVPos μ X α) : 0 < α := h.1

lemma IsRVPos.measurable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {α : ℝ}
    (h : IsRVPos μ X α) : Measurable X := h.2.1

lemma IsRVPos.nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {α : ℝ}
    (h : IsRVPos μ X α) : ∀ ω, 0 ≤ X ω := h.2.2.1

lemma IsRVPos.isRegularlyVarying {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    {α : ℝ} (h : IsRVPos μ X α) :
    Asymptotics.IsRegularlyVarying (fun x ↦ μ.real {ω | x < X ω}) (-α) := h.2.2.2

lemma IsRVPos.mk {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {α : ℝ}
    (hα : 0 < α) (hmeas : Measurable X) (hnonneg : ∀ ω, 0 ≤ X ω)
    (hrv : Asymptotics.IsRegularlyVarying (fun x ↦ μ.real {ω | x < X ω}) (-α)) :
    IsRVPos μ X α := ⟨hα, hmeas, hnonneg, hrv⟩

/-- Equivalence with the slowly varying representation `ℙ(X > x) ~ ℓ(x) x^(-α)` (`ℓ ∈ RV_0`). -/
theorem isRVPos_iff_exists_slowlyVarying {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → ℝ) (α : ℝ) :
    IsRVPos μ X α ↔
      0 < α ∧ Measurable X ∧ (∀ ω, 0 ≤ X ω) ∧
      ∃ ℓ : ℝ → ℝ, Asymptotics.IsSlowlyVarying ℓ ∧
        (fun x ↦ μ.real {ω | x < X ω}) ~[atTop] (fun x ↦ ℓ x * x ^ (-α)) := by
  unfold IsRVPos
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [Asymptotics.isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul]
  constructor
  · intro hℓ
    refine ⟨fun x ↦ x ^ (- -α) * μ.real {ω | x < X ω}, hℓ, ?_⟩
    refine Filter.EventuallyEq.isEquivalent ((eventually_gt_atTop 0).mono fun x hx ↦ ?_)
    have hmul : x ^ (- -α) * x ^ (-α) = 1 := by
      rw [← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero]
    calc
      μ.real {ω | x < X ω}
          = (x ^ (- -α) * x ^ (-α)) * μ.real {ω | x < X ω} := by rw [hmul, one_mul]
      _ = (x ^ (- -α) * μ.real {ω | x < X ω}) * x ^ (-α) := by ring
  · rintro ⟨ℓ, hℓ, hsim⟩
    have h_eq : (fun x ↦ x ^ (- -α) * μ.real {ω | x < X ω}) ~[atTop] ℓ := by
      have h1 : (fun x ↦ x ^ (- -α) * μ.real {ω | x < X ω}) ~[atTop]
          (fun x ↦ x ^ (- -α) * (ℓ x * x ^ (-α))) :=
        Asymptotics.IsEquivalent.mul Asymptotics.IsEquivalent.refl hsim
      refine h1.trans (Filter.EventuallyEq.isEquivalent
        ((eventually_gt_atTop 0).mono fun x hx ↦ ?_))
      have hmul : x ^ (- -α) * x ^ (-α) = 1 := by
        rw [← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero]
      calc
        x ^ (- -α) * (ℓ x * x ^ (-α))
            = ℓ x * (x ^ (- -α) * x ^ (-α)) := by ring
        _ = ℓ x := by rw [hmul, mul_one]
    exact hℓ.of_isEquivalent h_eq

end RegularVariation

/-! ### 3. Local Structural Functions and Ancestral Aggregation -/

section StructuralFunctions

/-- Properties 1–5 of a local structural function `f : ℝ₊^ι × ℝ₊ → ℝ₊` in an HT-HSCM:
non-negativity (encoded in codomain `ℝ≥0`), vanishing only at the origin, continuity,
1-homogeneity, and coordinate deletion monotonicity. -/
structure IsLocalStructuralFn {ι : Type*} (f : (ι → ℝ≥0) → ℝ≥0 → ℝ≥0) : Prop where
  /-- Vanishing only at the origin (`f(x, z) = 0 ↔ (x, z) = (0, 0)`). -/
  vanish_iff_zero : ∀ x z, f x z = 0 ↔ x = 0 ∧ z = 0
  /-- Joint continuity on `ℝ₊^ι × ℝ₊`. -/
  continuous : Continuous (fun p : (ι → ℝ≥0) × ℝ≥0 ↦ f p.1 p.2)
  /-- Positive homogeneity of degree 1 (`f(c x, c z) = c f(x, z)`). -/
  homogeneous : ∀ (c : ℝ≥0) x z, f (c • x) (c * z) = c * f x z
  /-- Coordinate deletion monotonicity on nonempty subsets of coordinates. -/
  coordDeletionMono : ∀ [DecidableEq ι] (x : ι → ℝ≥0) (z : ℝ≥0) (J : Finset ι) (keepNoise : Bool),
    (J.Nonempty ∨ keepNoise = true) →
      f (fun i ↦ if i ∈ J then x i else 0) (if keepNoise then z else 0) ≤ f x z

/-- Coordinatewise monotonicity on `ℝ₊^ι × ℝ₊`. -/
def IsCoordMono {ι : Type*} (f : (ι → ℝ≥0) → ℝ≥0 → ℝ≥0) : Prop :=
  ∀ ⦃x₁ x₂ : ι → ℝ≥0⦄ ⦃z₁ z₂ : ℝ≥0⦄, x₁ ≤ x₂ → z₁ ≤ z₂ → f x₁ z₁ ≤ f x₂ z₂

lemma IsCoordMono.of_le {ι : Type*} {f : (ι → ℝ≥0) → ℝ≥0 → ℝ≥0}
    (h : ∀ x₁ x₂ z₁ z₂, x₁ ≤ x₂ → z₁ ≤ z₂ → f x₁ z₁ ≤ f x₂ z₂) : IsCoordMono f :=
  fun _ _ _ _ hx hz ↦ h _ _ _ _ hx hz

lemma IsCoordMono.le_of_le {ι : Type*} {f : (ι → ℝ≥0) → ℝ≥0 → ℝ≥0} (hf : IsCoordMono f)
    {x₁ x₂ : ι → ℝ≥0} {z₁ z₂ : ℝ≥0} (hx : x₁ ≤ x₂) (hz : z₁ ≤ z₂) : f x₁ z₁ ≤ f x₂ z₂ :=
  hf hx hz

lemma IsCoordMono.coordDeletionMono {ι : Type*} [DecidableEq ι] {f : (ι → ℝ≥0) → ℝ≥0 → ℝ≥0}
    (hf : IsCoordMono f) (x : ι → ℝ≥0) (z : ℝ≥0) (J : Finset ι) (keepNoise : Bool)
    (_ : J.Nonempty ∨ keepNoise = true) :
    f (fun i ↦ if i ∈ J then x i else 0) (if keepNoise then z else 0) ≤ f x z := by
  apply hf
  · intro i
    by_cases hi : i ∈ J <;> simp [hi]
  · cases keepNoise <;> simp

/-- Recursive ancestral aggregation map `F_{An(i)} : ℝ₊^{An(i)} → ℝ₊` obtained by substituting
the local structural equations along the DAG `D`. -/
noncomputable def ancestralAgg {V : Type*} [Finite V] {D : Digraph V} (hD : D.IsAcyclic)
    (f : ∀ i : V, (pa D i → ℝ≥0) → ℝ≥0 → ℝ≥0) (i : V) : (An D i → ℝ≥0) → ℝ≥0 :=
  (wellFounded_transGen_adj hD).fix
    (fun (v : V) (rec : ∀ u : V, TransGen D.Adj u v → (An D u → ℝ≥0) → ℝ≥0)
      (e : An D v → ℝ≥0) ↦
      f v (fun u ↦ rec u.1 (mem_an_of_adj u.2)
        (fun k ↦ e ⟨k.1, An_subset_An_of_adj (mem_pa_iff.mp u.2) k.2⟩))
        (e ⟨v, self_mem_An D v⟩)) i

theorem ancestralAgg_eq {V : Type*} [Finite V] {D : Digraph V} (hD : D.IsAcyclic)
    (f : ∀ i : V, (pa D i → ℝ≥0) → ℝ≥0 → ℝ≥0) (i : V) (e : An D i → ℝ≥0) :
    ancestralAgg hD f i e =
      f i (fun u ↦ ancestralAgg hD f u.1
        (fun k ↦ e ⟨k.1, An_subset_An_of_adj (mem_pa_iff.mp u.2) k.2⟩))
        (e ⟨i, self_mem_An D i⟩) := by
  unfold ancestralAgg
  rw [WellFounded.fix_eq]

section AncestralProps

variable {V : Type*} [Finite V] {D : Digraph V} (hD : D.IsAcyclic)
  {f : ∀ i : V, (pa D i → ℝ≥0) → ℝ≥0 → ℝ≥0}

theorem ancestralAgg_vanish_iff_zero (hf : ∀ i, IsLocalStructuralFn (f i)) (i : V)
    (e : An D i → ℝ≥0) :
    ancestralAgg hD f i e = 0 ↔ e = 0 := by
  induction i using (wellFounded_transGen_adj hD).induction with
  | h v ih =>
    rw [ancestralAgg_eq, (hf v).vanish_iff_zero]
    constructor
    · rintro ⟨hpa, hself⟩
      funext ⟨k, hk⟩
      simp only [Pi.zero_apply]
      have hk' : k ∈ insert v (⋃ u ∈ pa D v, An D u) := by
        rwa [← An_eq_insert_biUnion_pa]
      rcases mem_insert_iff.mp hk' with rfl | hmem
      · exact hself
      · simp only [mem_iUnion, exists_prop] at hmem
        obtain ⟨u, hu, hku⟩ := hmem
        have h0 := congr_fun hpa ⟨u, hu⟩
        simp only [Pi.zero_apply] at h0
        have he0 := (ih u (mem_an_of_adj hu) _).mp h0
        exact congr_fun he0 ⟨k, hku⟩
    · rintro rfl
      refine ⟨?_, rfl⟩
      funext ⟨u, hu⟩
      simp only [Pi.zero_apply]
      exact (ih u (mem_an_of_adj hu) 0).mpr rfl

theorem ancestralAgg_continuous (hf : ∀ i, IsLocalStructuralFn (f i)) (i : V) :
    Continuous (ancestralAgg hD f i) := by
  induction i using (wellFounded_transGen_adj hD).induction with
  | h v ih =>
    have heq : ancestralAgg hD f v =
        fun e ↦ f v (fun u ↦ ancestralAgg hD f u.1
          (fun k ↦ e ⟨k.1, An_subset_An_of_adj (mem_pa_iff.mp u.2) k.2⟩))
          (e ⟨v, self_mem_An D v⟩) := funext (ancestralAgg_eq hD f v)
    rw [heq]
    have h1 : Continuous (fun e : An D v → ℝ≥0 ↦
        (fun u : pa D v ↦ ancestralAgg hD f u.1
          (fun k ↦ e ⟨k.1, An_subset_An_of_adj (mem_pa_iff.mp u.2) k.2⟩))) :=
      continuous_pi fun u ↦ (ih u.1 (mem_an_of_adj u.2)).comp
        (continuous_pi fun k ↦ continuous_apply _)
    exact (hf v).continuous.comp (h1.prodMk (continuous_apply _))

theorem ancestralAgg_homogeneous (hf : ∀ i, IsLocalStructuralFn (f i)) (i : V)
    (c : ℝ≥0) (e : An D i → ℝ≥0) :
    ancestralAgg hD f i (c • e) = c * ancestralAgg hD f i e := by
  induction i using (wellFounded_transGen_adj hD).induction with
  | h v ih =>
    rw [ancestralAgg_eq, ancestralAgg_eq]
    have hpa : (fun u : pa D v ↦ ancestralAgg hD f u.1
        (fun k ↦ (c • e) ⟨k.1, An_subset_An_of_adj (mem_pa_iff.mp u.2) k.2⟩)) =
        c • (fun u : pa D v ↦ ancestralAgg hD f u.1
          (fun k ↦ e ⟨k.1, An_subset_An_of_adj (mem_pa_iff.mp u.2) k.2⟩)) := by
      funext u
      exact ih u.1 (mem_an_of_adj u.2) _
    rw [hpa, Pi.smul_apply, smul_eq_mul, (hf v).homogeneous]

theorem ancestralAgg_coordMono (hmono : ∀ i, IsCoordMono (f i)) (i : V)
    {e₁ e₂ : An D i → ℝ≥0} (hle : e₁ ≤ e₂) :
    ancestralAgg hD f i e₁ ≤ ancestralAgg hD f i e₂ := by
  induction i using (wellFounded_transGen_adj hD).induction with
  | h v ih =>
    rw [ancestralAgg_eq, ancestralAgg_eq]
    apply hmono
    · intro u
      exact ih u.1 (mem_an_of_adj u.2)
        fun k ↦ hle ⟨k.1, An_subset_An_of_adj (mem_pa_iff.mp u.2) k.2⟩
    · exact hle ⟨v, self_mem_An D v⟩

theorem ancestralAgg_coordDeletionMono [DecidableEq V] (hmono : ∀ i, IsCoordMono (f i))
    (i : V) (e : An D i → ℝ≥0) (J : Finset (An D i)) :
    ancestralAgg hD f i (fun k ↦ if k ∈ J then e k else 0) ≤ ancestralAgg hD f i e := by
  apply ancestralAgg_coordMono hD hmono
  intro k
  by_cases hk : k ∈ J <;> simp [hk]

theorem ancestralAgg_ge_single_mul [DecidableEq V] (hf : ∀ i, IsLocalStructuralFn (f i))
    (hmono : ∀ i, IsCoordMono (f i)) (i : V) (e : An D i → ℝ≥0) (h : An D i) :
    e h * ancestralAgg hD f i (Pi.single h 1) ≤ ancestralAgg hD f i e := by
  calc
    e h * ancestralAgg hD f i (Pi.single h 1)
        = ancestralAgg hD f i (e h • Pi.single h 1) :=
          (ancestralAgg_homogeneous hD hf i (e h) (Pi.single h 1)).symm
    _ = ancestralAgg hD f i (fun k ↦ if k ∈ ({h} : Finset (An D i)) then e k else 0) := by
          congr 1; funext k
          by_cases hk : k = h
          · subst hk; simp
          · simp [hk, Pi.single_eq_of_ne]
    _ ≤ ancestralAgg hD f i e :=
          ancestralAgg_coordDeletionMono hD hmono i e {h}

end AncestralProps

end StructuralFunctions

/-! ### 4. Heavy-Tailed Homogeneous Structural Causal Model (HT-HSCM) -/

section ModelDefs

/-- A Heavy-Tailed Homogeneous Structural Causal Model (HT-HSCM) on a finite DAG `D` with vertex
type `V` and probability space `(Ω, μ)` (Definition ). -/
structure HTHSCM (V : Type*) [Fintype V] [DecidableEq V] (Ω : Type*) [MeasurableSpace Ω]
    (μ : Measure Ω) where
  /-- Underlying directed acyclic graph `D = (V, E)`. -/
  D : Digraph V
  /-- Acyclicity of `D`. -/
  acyclic : D.IsAcyclic
  /-- Nonemptiness of the vertex set (`d ∈ ℤ_+`). -/
  nonempty : Nonempty V
  /-- Tail index `α > 0` of the driving noise variables. -/
  α : ℝ
  /-- Positivity of the tail index `α`. -/
  α_pos : 0 < α
  /-- Common marginal law of the driving noise variables. -/
  noiseLaw : Measure ℝ
  /-- Non-negative driving noise variables `ε_1, …, ε_d`. -/
  ε : V → Ω → ℝ≥0
  /-- The noise variables `ε_1, …, ε_d` are i.i.d. with law `noiseLaw`. -/
  iid_ε : ProbabilityTheory.IsIIDSample (fun i ω ↦ (ε i ω : ℝ)) noiseLaw μ
  /-- Each noise variable `ε_i` is regularly varying with index `α`. -/
  rv_ε : ∀ i, IsRVPos μ (fun ω ↦ (ε i ω : ℝ)) α
  /-- Local structural equations `f_{pa(i)} : ℝ₊^{|pa(i)|} × ℝ₊ → ℝ₊`. -/
  f : ∀ i : V, (pa D i → ℝ≥0) → ℝ≥0 → ℝ≥0
  /-- Properties 1–5 of each local structural function `f_{pa(i)}`. -/
  local_fn : ∀ i, IsLocalStructuralFn (f i)
  /-- Coordinatewise monotonicity of each `f_{pa(i)}`, ensuring inheritance by `F_{An(i)}`. -/
  local_coordMono : ∀ i, IsCoordMono (f i)
  /-- Endogenous structural variables `X_1, …, X_d`. -/
  X : V → Ω → ℝ≥0
  /-- Recursive structural assignments `X_i = f_{pa(i)}(X_{pa(i)}, ε_i)`. -/
  structural_eq : ∀ i ω, X i ω = f i (fun u ↦ X u.1 ω) (ε i ω)
  /-- Continuity of the marginal cumulative distribution function `G_i` of each `X_i`. -/
  continuous_cdf : ∀ i, Continuous (ProbabilityTheory.cdf (μ.map fun ω ↦ (X i ω : ℝ)))

namespace HTHSCM

section Basic

variable {V : Type*} [Fintype V] [DecidableEq V] {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω}

theorem isProbabilityMeasure (M : HTHSCM V Ω μ) : IsProbabilityMeasure μ := by
  have := M.nonempty
  exact M.iid_ε.isProbabilityMeasure_left

/-- Representation `X_i = F_{An(i)}(ε_{An(i)})`. -/
theorem X_eq_ancestralAgg (M : HTHSCM V Ω μ) (i : V) (ω : Ω) :
    M.X i ω = ancestralAgg M.acyclic M.f i (fun h ↦ M.ε h.1 ω) := by
  induction i using (wellFounded_transGen_adj M.acyclic).induction with
  | h v ih =>
    rw [M.structural_eq, ancestralAgg_eq]
    congr 1
    funext u
    exact ih u.1 (mem_an_of_adj u.2)

theorem measurable_ε (M : HTHSCM V Ω μ) (i : V) : Measurable (fun ω ↦ (M.ε i ω : ℝ)) :=
  M.iid_ε.measurable i

theorem measurable_X (M : HTHSCM V Ω μ) (i : V) : Measurable (fun ω ↦ (M.X i ω : ℝ)) := by
  have hcomp : (fun ω ↦ (M.X i ω : ℝ)) =
      fun ω ↦ ((ancestralAgg M.acyclic M.f i (fun h ↦ M.ε h.1 ω) : ℝ≥0) : ℝ) := by
    ext ω; rw [M.X_eq_ancestralAgg]
  rw [hcomp]
  refine NNReal.continuous_coe.measurable.comp
    ((ancestralAgg_continuous M.acyclic M.local_fn i).measurable.comp ?_)
  exact measurable_pi_iff.mpr fun h ↦ (M.measurable_ε h.1).subtype_mk

theorem isProbabilityMeasure_map_X (M : HTHSCM V Ω μ) (i : V) :
    IsProbabilityMeasure (μ.map fun ω ↦ (M.X i ω : ℝ)) := by
  have := M.isProbabilityMeasure
  exact ⟨by
    rw [Measure.map_apply_of_aemeasurable (M.measurable_X i).aemeasurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

/-- The Ancestral Impulse-Response (AIR) matrix `F ∈ ℝ^{V × V}` (Definition ). -/
noncomputable def airMatrix (M : HTHSCM V Ω μ) (h i : V) : ℝ :=
  by
    classical
    exact if hh : h ∈ An M.D i then
      (ancestralAgg M.acyclic M.f i (Pi.single ⟨h, hh⟩ 1) : ℝ)
    else
      0

lemma airMatrix_of_mem_An (M : HTHSCM V Ω μ) {h i : V} (hh : h ∈ An M.D i) :
    M.airMatrix h i = (ancestralAgg M.acyclic M.f i (Pi.single ⟨h, hh⟩ 1) : ℝ) := by
  classical
  unfold airMatrix
  split_ifs
  rfl

@[simp] lemma airMatrix_of_not_mem_An (M : HTHSCM V Ω μ) {h i : V} (hh : h ∉ An M.D i) :
    M.airMatrix h i = 0 := by
  classical
  unfold airMatrix
  split_ifs
  rfl

lemma airMatrix_nonneg (M : HTHSCM V Ω μ) (h i : V) : 0 ≤ M.airMatrix h i := by
  classical
  unfold airMatrix
  split_ifs
  · exact NNReal.coe_nonneg _
  · exact le_rfl

lemma airMatrix_pos_of_mem_An (M : HTHSCM V Ω μ) {h i : V} (hh : h ∈ An M.D i) :
    0 < M.airMatrix h i := by
  rw [M.airMatrix_of_mem_An hh, NNReal.coe_pos, pos_iff_ne_zero, ne_eq,
    ancestralAgg_vanish_iff_zero M.acyclic M.local_fn]
  intro hzero
  have h1 := congr_fun hzero ⟨h, hh⟩
  simp at h1

theorem airMatrix_pos_iff_mem_An (M : HTHSCM V Ω μ) {h i : V} :
    0 < M.airMatrix h i ↔ h ∈ An M.D i := by
  constructor
  · intro hpos
    by_contra hnot
    rw [M.airMatrix_of_not_mem_An hnot] at hpos
    exact lt_irrefl 0 hpos
  · exact M.airMatrix_pos_of_mem_An

lemma airMatrix_self_pos (M : HTHSCM V Ω μ) (i : V) : 0 < M.airMatrix i i :=
  M.airMatrix_pos_of_mem_An (self_mem_An M.D i)

theorem airMatrix_mul_le_X (M : HTHSCM V Ω μ) {h i : V} (hh : h ∈ An M.D i) (ω : Ω) :
    M.airMatrix h i * (M.ε h ω : ℝ) ≤ (M.X i ω : ℝ) := by
  rw [M.airMatrix_of_mem_An hh, M.X_eq_ancestralAgg, mul_comm]
  exact_mod_cast ancestralAgg_ge_single_mul M.acyclic M.local_fn M.local_coordMono i
    (fun k ↦ M.ε k.1 ω) ⟨h, hh⟩

/-- Column-wise `α`-norm `(∑_{k ∈ An(i)} F_{ki}^α)^{1/α}` of the AIR matrix. -/
noncomputable def airColNorm (M : HTHSCM V Ω μ) (i : V) : ℝ :=
  (∑ k : V, M.airMatrix k i ^ M.α) ^ (1 / M.α)

lemma sum_airMatrix_rpow_eq_finset_An (M : HTHSCM V Ω μ) (i : V) :
    ∑ k : V, M.airMatrix k i ^ M.α = ∑ k ∈ AnFinset M.D i, M.airMatrix k i ^ M.α := by
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
  rw [mem_AnFinset_iff] at hk
  rw [M.airMatrix_of_not_mem_An hk, Real.zero_rpow M.α_pos.ne']

lemma sum_airMatrix_rpow_pos (M : HTHSCM V Ω μ) (i : V) : 0 < ∑ k : V, M.airMatrix k i ^ M.α := by
  refine Finset.sum_pos' (fun k _ ↦ Real.rpow_nonneg (M.airMatrix_nonneg k i) M.α)
    ⟨i, Finset.mem_univ i, Real.rpow_pos_of_pos (M.airMatrix_self_pos i) M.α⟩

lemma airColNorm_pos (M : HTHSCM V Ω μ) (i : V) : 0 < M.airColNorm i :=
  Real.rpow_pos_of_pos (M.sum_airMatrix_rpow_pos i) _

/-- The standardized AIR matrix `F̃ ∈ ℝ^{V × V}` (Definition ). -/
noncomputable def stdAirMatrix (M : HTHSCM V Ω μ) (h i : V) : ℝ :=
  M.airMatrix h i / M.airColNorm i

lemma stdAirMatrix_def (M : HTHSCM V Ω μ) (h i : V) :
    M.stdAirMatrix h i = M.airMatrix h i / M.airColNorm i := by
  unfold stdAirMatrix; rfl

lemma stdAirMatrix_nonneg (M : HTHSCM V Ω μ) (h i : V) : 0 ≤ M.stdAirMatrix h i :=
  div_nonneg (M.airMatrix_nonneg h i) (M.airColNorm_pos i).le

@[simp] lemma stdAirMatrix_of_not_mem_An (M : HTHSCM V Ω μ) {h i : V} (hh : h ∉ An M.D i) :
    M.stdAirMatrix h i = 0 := by
  simp [stdAirMatrix_def, M.airMatrix_of_not_mem_An hh]

theorem stdAirMatrix_pos_iff_mem_An (M : HTHSCM V Ω μ) {h i : V} :
    0 < M.stdAirMatrix h i ↔ h ∈ An M.D i := by
  rw [stdAirMatrix_def, div_pos_iff_of_pos_right (M.airColNorm_pos i), M.airMatrix_pos_iff_mem_An]

theorem stdAirMatrix_rpow_eq_div (M : HTHSCM V Ω μ) (h i : V) :
    M.stdAirMatrix h i ^ M.α = M.airMatrix h i ^ M.α / ∑ k : V, M.airMatrix k i ^ M.α := by
  rw [stdAirMatrix_def, Real.div_rpow (M.airMatrix_nonneg h i) (M.airColNorm_pos i).le, airColNorm,
    ← Real.rpow_mul (M.sum_airMatrix_rpow_pos i).le, one_div_mul_cancel M.α_pos.ne', Real.rpow_one]

theorem sum_stdAirMatrix_rpow_univ (M : HTHSCM V Ω μ) (i : V) :
    ∑ h : V, M.stdAirMatrix h i ^ M.α = 1 := by
  simp_rw [M.stdAirMatrix_rpow_eq_div]
  rw [← Finset.sum_div, div_self (M.sum_airMatrix_rpow_pos i).ne']

theorem sum_stdAirMatrix_rpow_An (M : HTHSCM V Ω μ) (i : V) :
    ∑ h ∈ AnFinset M.D i, M.stdAirMatrix h i ^ M.α = 1 := by
  rw [← M.sum_stdAirMatrix_rpow_univ i]
  refine Finset.sum_subset (Finset.subset_univ _) fun h _ hh ↦ ?_
  rw [mem_AnFinset_iff] at hh
  rw [M.stdAirMatrix_of_not_mem_An hh, Real.zero_rpow M.α_pos.ne']

/-- Pre-limit conditional expectation `𝔼[2 G_i(X_i) - 1 | X_j > x]` at threshold `x`. -/
noncomputable def condTailExpectation (M : HTHSCM V Ω μ) (j i : V) (x : ℝ) : ℝ :=
  (∫ ω in {ω | x < (M.X j ω : ℝ)},
    (2 * ProbabilityTheory.cdf (μ.map fun ω' ↦ (M.X i ω' : ℝ)) (M.X i ω : ℝ) - 1) ∂μ) /
    μ.real {ω | x < (M.X j ω : ℝ)}

lemma condTailExpectation_def (M : HTHSCM V Ω μ) (j i : V) (x : ℝ) :
    M.condTailExpectation j i x =
      (∫ ω in {ω | x < (M.X j ω : ℝ)},
        (2 * ProbabilityTheory.cdf (μ.map fun ω' ↦ (M.X i ω' : ℝ)) (M.X i ω : ℝ) - 1) ∂μ) /
        μ.real {ω | x < (M.X j ω : ℝ)} := by
  rw [condTailExpectation]

/-- The standardized Causal Tail Coefficient `Γ*_{ji}` (Definition ). -/
noncomputable def stdCTC (M : HTHSCM V Ω μ) (j i : V) : ℝ :=
  limUnder atTop (M.condTailExpectation j i)

lemma stdCTC_def (M : HTHSCM V Ω μ) (j i : V) :
    M.stdCTC j i = limUnder atTop (M.condTailExpectation j i) := by
  rw [stdCTC]

/-- The standardized Causal Tail Coefficient matrix `Γ* ∈ ℝ^{V × V}`. -/
noncomputable def stdCTCMatrix (M : HTHSCM V Ω μ) : Matrix V V ℝ :=
  Matrix.of M.stdCTC

@[simp] lemma stdCTCMatrix_apply (M : HTHSCM V Ω μ) (j i : V) :
    M.stdCTCMatrix j i = M.stdCTC j i := by
  rw [stdCTCMatrix, Matrix.of_apply]

end Basic

end HTHSCM

end ModelDefs

end Papers.arxiv_2604_04118
