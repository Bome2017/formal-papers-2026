module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joscha Henheik, Marius Lemm, Tom Wessel,
   "Response theory at low temperature for weakly interacting quantum spin systems",
   arXiv:2610.25249 (v1), https://arxiv.org/abs/2610.25249. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_25249.WeaklyInteractingDuhamel
public import Mathlib.Data.Fintype.Pi

import PaperLib.Probability.StatisticalMechanics.PolymerExpansion

/-!
# Space-Time Polymers and Multi-Slice Cluster Expansion

This module builds the space-time polymer graph, cluster tree-sum bounds, and multi-slice
operator norm bounds underlying the proof of uniform exponential local indistinguishability
(`\cite[Theorem~2.3]{AHLW25}`) and Theorem 4.1 of Henheik–Lemm–Wessel
(`arXiv:2610.25249v1`) under standard Lean axioms:

- **Space-time polymer graph & cluster tree-sum bounds (`SpaceTimePolymers`)**:
  defines space-time cells `(m, x)` (interaction centers) and `(m, z)` (excited sites) across `M`
  imaginary-time slices with cyclic nearest-neighbor time adjacency `|m - m'|_M ≤ 1`, uniform
  degree bounds independent of `Λ` and `M`, polymer diameter bounds, and exponential tree-sum
  bounds via `ProbabilityTheory.connectedFinset_weight_sum_le`.
- **Multi-slice cluster expansion & polymer bounds (`MultiSliceClusterExpansion`)**:
  decomposes `e^{-\beta H_0^Y}` into compatible collections of connected space-time polymers
  and establishes exponential bounds on `polymerWeight` and `polymerKernel`.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_25249

open Complex Finset Matrix NormedSpace SimpleGraph TauCeti.QuantumSpin
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder

/-! ### 1. Space-Time Cells, Cyclic Time Adjacency, and Polymer Degree Bounds -/

section SpaceTimePolymers

/-- Elementary space-time cell on `M` imaginary-time slices over `Λ`: `Sum.inl (m, x)` represents
an interaction cluster center at slice `m` and site `x`, while `Sum.inr (m, z)` represents an
excited on-site factor at slice `m` and site `z`. -/
abbrev SpaceTimeCell {D : ℕ} (Λ : Finset (Fin D → ℤ)) (M : ℕ) :=
  (Fin M × Λ) ⊕ (Fin M × Λ)

/-- Imaginary-time slice index `m ∈ Fin M` of a space-time cell. -/
def cellTime {D M : ℕ} {Λ : Finset (Fin D → ℤ)} (c : SpaceTimeCell Λ M) : Fin M :=
  Sum.elim Prod.fst Prod.fst c

@[simp] theorem cellTime_inl {D M : ℕ} {Λ : Finset (Fin D → ℤ)} (p : Fin M × Λ) :
    cellTime (Sum.inl p : SpaceTimeCell Λ M) = p.1 := by unfold cellTime; rfl

@[simp] theorem cellTime_inr {D M : ℕ} {Λ : Finset (Fin D → ℤ)} (p : Fin M × Λ) :
    cellTime (Sum.inr p : SpaceTimeCell Λ M) = p.1 := by unfold cellTime; rfl

/-- Spatial support of a space-time cell: `B_R(x)` for an interaction cell and `{z}` for an
excited-site cell. -/
def cellSupp {D : ℕ} (Λ : Finset (Fin D → ℤ)) (R : ℕ) {M : ℕ}
    (c : SpaceTimeCell Λ M) : Finset Λ :=
  Sum.elim (fun p => graphBall (latticeInducedGraph Λ) (R : ℝ) p.2) (fun p => {p.2}) c

@[simp] theorem cellSupp_inl {D : ℕ} (Λ : Finset (Fin D → ℤ)) (R : ℕ) {M : ℕ} (p : Fin M × Λ) :
    cellSupp Λ R (Sum.inl p : SpaceTimeCell Λ M) =
      graphBall (latticeInducedGraph Λ) (R : ℝ) p.2 := by unfold cellSupp; rfl

@[simp] theorem cellSupp_inr {D : ℕ} (Λ : Finset (Fin D → ℤ)) (R : ℕ) {M : ℕ} (p : Fin M × Λ) :
    cellSupp Λ R (Sum.inr p : SpaceTimeCell Λ M) = {p.2} := by unfold cellSupp; rfl

/-- Spatial support union `⋃_{c ∈ γ} cellSupp c` of a space-time polymer `γ`. -/
def polymerSupp {D : ℕ} (Λ : Finset (Fin D → ℤ)) (R : ℕ) {M : ℕ}
    (γ : Finset (SpaceTimeCell Λ M)) : Finset Λ :=
  γ.biUnion (cellSupp Λ R)

theorem polymerSupp_def {D : ℕ} (Λ : Finset (Fin D → ℤ)) (R : ℕ) {M : ℕ}
    (γ : Finset (SpaceTimeCell Λ M)) :
    polymerSupp Λ R γ = γ.biUnion (cellSupp Λ R) := by unfold polymerSupp; rfl

/-- All space-time cells on `M` slices whose spatial support lies inside `Y ⊆ Λ`. -/
def validCells {D : ℕ} (Λ : Finset (Fin D → ℤ)) (R M : ℕ) (Y : Finset Λ) :
    Finset (SpaceTimeCell Λ M) :=
  ((Finset.univ : Finset (Fin M)) ×ˢ bulkSites Λ R Y).image Sum.inl ∪
    ((Finset.univ : Finset (Fin M)) ×ˢ Y).image Sum.inr

theorem validCells_def {D : ℕ} (Λ : Finset (Fin D → ℤ)) (R M : ℕ) (Y : Finset Λ) :
    validCells Λ R M Y =
      ((Finset.univ : Finset (Fin M)) ×ˢ bulkSites Λ R Y).image Sum.inl ∪
        ((Finset.univ : Finset (Fin M)) ×ˢ Y).image Sum.inr := by unfold validCells; rfl

/-- Cyclic nearest-neighbor adjacency on `Fin M` (`|m₁ - m₂|_M ≤ 1`). -/
def cyclicTimeAdj (M : ℕ) (m₁ m₂ : Fin M) : Prop :=
  m₁ = m₂ ∨ (m₁.1 + 1) % M = m₂.1 ∨ (m₂.1 + 1) % M = m₁.1

theorem cyclicTimeAdj_def (M : ℕ) (m₁ m₂ : Fin M) :
    cyclicTimeAdj M m₁ m₂ ↔
      m₁ = m₂ ∨ (m₁.1 + 1) % M = m₂.1 ∨ (m₂.1 + 1) % M = m₁.1 := by
  unfold cyclicTimeAdj; rfl

instance instDecidableCyclicTimeAdj (M : ℕ) : DecidableRel (cyclicTimeAdj M) :=
  Classical.decRel _

instance instSymmCyclicTimeAdj (M : ℕ) : Std.Symm (cyclicTimeAdj M) where
  symm _ _ h := h.elim (fun e => Or.inl e.symm) fun h' => Or.inr h'.symm

/-- Two space-time cells are incompatible iff their spatial supports intersect and their time
slices are cyclically adjacent. -/
def cellIncompat {D : ℕ} (Λ : Finset (Fin D → ℤ)) (R M : ℕ)
    (c₁ c₂ : SpaceTimeCell Λ M) : Prop :=
  ¬ Disjoint (cellSupp Λ R c₁) (cellSupp Λ R c₂) ∧ cyclicTimeAdj M (cellTime c₁) (cellTime c₂)

theorem cellIncompat_def {D : ℕ} (Λ : Finset (Fin D → ℤ)) (R M : ℕ)
    (c₁ c₂ : SpaceTimeCell Λ M) :
    cellIncompat Λ R M c₁ c₂ ↔
      ¬ Disjoint (cellSupp Λ R c₁) (cellSupp Λ R c₂) ∧
        cyclicTimeAdj M (cellTime c₁) (cellTime c₂) := by
  unfold cellIncompat; rfl

instance instDecidableCellIncompat {D : ℕ} (Λ : Finset (Fin D → ℤ)) (R M : ℕ) :
    DecidableRel (cellIncompat Λ R M) :=
  Classical.decRel _

instance instSymmCellIncompat {D : ℕ} (Λ : Finset (Fin D → ℤ)) (R M : ℕ) :
    Std.Symm (cellIncompat Λ R M) where
  symm _ _ h := ⟨fun hd => h.1 hd.symm, (instSymmCyclicTimeAdj M).symm _ _ h.2⟩

/-- Two space-time polymers are incompatible iff they contain a pair of incompatible cells. -/
def polymerIncompat {D : ℕ} (Λ : Finset (Fin D → ℤ)) (R M : ℕ)
    (γ₁ γ₂ : Finset (SpaceTimeCell Λ M)) : Prop :=
  ∃ c₁ ∈ γ₁, ∃ c₂ ∈ γ₂, cellIncompat Λ R M c₁ c₂

theorem polymerIncompat_def {D : ℕ} (Λ : Finset (Fin D → ℤ)) (R M : ℕ)
    (γ₁ γ₂ : Finset (SpaceTimeCell Λ M)) :
    polymerIncompat Λ R M γ₁ γ₂ ↔ ∃ c₁ ∈ γ₁, ∃ c₂ ∈ γ₂, cellIncompat Λ R M c₁ c₂ := by
  unfold polymerIncompat; rfl

instance instDecidablePolymerIncompat {D : ℕ} (Λ : Finset (Fin D → ℤ)) (R M : ℕ) :
    DecidableRel (polymerIncompat Λ R M) :=
  Classical.decRel _

instance instSymmPolymerIncompat {D : ℕ} (Λ : Finset (Fin D → ℤ)) (R M : ℕ) :
    Std.Symm (polymerIncompat Λ R M) where
  symm _ _ := fun ⟨c₁, h₁, c₂, h₂, hc⟩ =>
    ⟨c₂, h₂, c₁, h₁, (instSymmCellIncompat Λ R M).symm _ _ hc⟩

/-- A polymer touches the observable insertion boundary of `X` at time `0` (between slices `M - 1`
and `0`) iff some cell of `γ` lies at time `0` or `M - 1` and spatially overlaps `X`. -/
def touchesBoundary {D : ℕ} (Λ : Finset (Fin D → ℤ)) (R : ℕ) {M : ℕ} (hM : 0 < M)
    (X : Finset Λ) (γ : Finset (SpaceTimeCell Λ M)) : Prop :=
  ∃ c ∈ γ,
    (cellTime c = ⟨0, hM⟩ ∨ cellTime c = ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩) ∧
    ¬ Disjoint (cellSupp Λ R c) X

theorem touchesBoundary_def {D : ℕ} (Λ : Finset (Fin D → ℤ)) (R : ℕ) {M : ℕ} (hM : 0 < M)
    (X : Finset Λ) (γ : Finset (SpaceTimeCell Λ M)) :
    touchesBoundary Λ R hM X γ ↔
      ∃ c ∈ γ,
        (cellTime c = ⟨0, hM⟩ ∨ cellTime c = ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩) ∧
        ¬ Disjoint (cellSupp Λ R c) X := by
  unfold touchesBoundary; rfl

instance instDecidableTouchesBoundary {D : ℕ} (Λ : Finset (Fin D → ℤ)) (R : ℕ)
    {M : ℕ} (hM : 0 < M) (X : Finset Λ) : DecidablePred (touchesBoundary Λ R hM X) :=
  Classical.decPred _

/-- Every space-time cell has nonempty spatial support. -/
theorem cellSupp_nonempty {D : ℕ} (Λ : Finset (Fin D → ℤ)) (R : ℕ) {M : ℕ}
    (c : SpaceTimeCell Λ M) : (cellSupp Λ R c).Nonempty := by
  cases c with
  | inl p => exact ⟨p.2, self_mem_graphBall (latticeInducedGraph Λ) (Nat.cast_nonneg R) p.2⟩
  | inr p => exact ⟨p.2, Finset.mem_singleton_self p.2⟩

/-- The graph diameter of every cell support is at most `2 R`. -/
theorem finsetDiam_cellSupp_le {D : ℕ} {Λ : Finset (Fin D → ℤ)}
    (hΛ : IsConnectedSubgraph (SimpleGraph.intLatticeGraph D) Λ) (R : ℕ) {M : ℕ}
    (c : SpaceTimeCell Λ M) :
    finsetDiam (latticeInducedGraph Λ) (cellSupp Λ R c) ≤ 2 * (R : ℝ) := by
  cases c with
  | inl p =>
    rw [cellSupp_inl]
    refine le_of_eq_of_le (QuantumSpin.subsetDiam_def _ _) ?_
    have hle : ((graphBall (latticeInducedGraph Λ) (R : ℝ) p.2 ×ˢ
        graphBall (latticeInducedGraph Λ) (R : ℝ) p.2).sup
          fun q : Λ × Λ => (latticeInducedGraph Λ).dist q.1 q.2) ≤ 2 * R := by
      refine Finset.sup_le fun q hq => ?_
      rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
      rw [QuantumSpin.mem_graphBall_iff] at hq1 hq2
      have hd1 : (latticeInducedGraph Λ).dist p.2 q.1 ≤ R := Nat.cast_le.mp hq1
      have hd2 : (latticeInducedGraph Λ).dist p.2 q.2 ≤ R := Nat.cast_le.mp hq2
      have htri : (latticeInducedGraph Λ).dist q.1 q.2 ≤
          (latticeInducedGraph Λ).dist q.1 p.2 + (latticeInducedGraph Λ).dist p.2 q.2 :=
        hΛ.dist_triangle (u := q.1) (v := p.2) (w := q.2)
      rw [SimpleGraph.dist_comm (u := q.1) (v := p.2)] at htri
      omega
    exact (Nat.cast_le.mpr hle).trans_eq (by push_cast; ring)
  | inr p =>
    rw [cellSupp_inr]
    refine le_of_eq_of_le (QuantumSpin.subsetDiam_def _ _) ?_
    have h0 : (({p.2} : Finset Λ) ×ˢ ({p.2} : Finset Λ)).sup
        (fun q : Λ × Λ => (latticeInducedGraph Λ).dist q.1 q.2) = 0 := by
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun q hq => ?_)
      rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
      rw [Finset.mem_singleton] at hq1 hq2
      rw [hq1, hq2]; simp
    rw [h0, Nat.cast_zero]; positivity

/-- The graph diameter of a connected space-time polymer support is at most `2 R |γ|`. -/
theorem finsetDiam_polymerSupp_le {D : ℕ} {Λ : Finset (Fin D → ℤ)}
    (hΛ : IsConnectedSubgraph (SimpleGraph.intLatticeGraph D) Λ) (R : ℕ) {M : ℕ}
    {γ : Finset (SpaceTimeCell Λ M)}
    (hconn : ((SimpleGraph.fromRel (cellIncompat Λ R M)).induce (γ : Set _)).Connected) :
    finsetDiam (latticeInducedGraph Λ) (polymerSupp Λ R γ) ≤ 2 * (R : ℝ) * (γ.card : ℝ) := by
  classical
  refine le_of_eq_of_le (QuantumSpin.subsetDiam_def _ _) ?_
  have hle : ((polymerSupp Λ R γ ×ˢ polymerSupp Λ R γ).sup
      fun q : Λ × Λ => (latticeInducedGraph Λ).dist q.1 q.2) ≤ 2 * R * γ.card := by
    refine Finset.sup_le fun q hq => ?_
    rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
    rcases Finset.mem_biUnion.mp hq1 with ⟨c₁, hc₁, hq1c⟩
    rcases Finset.mem_biUnion.mp hq2 with ⟨c₂, hc₂, hq2c⟩
    obtain ⟨w⟩ := hconn ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
    have hwalk : ∀ {a b : (γ : Set (SpaceTimeCell Λ M))}
        (p : ((SimpleGraph.fromRel (cellIncompat Λ R M)).induce (γ : Set _)).Walk a b)
        {u v : Λ}, u ∈ cellSupp Λ R a.1 → v ∈ cellSupp Λ R b.1 →
        (latticeInducedGraph Λ).dist u v ≤ 2 * R * (p.length + 1) := by
      intro a b p
      induction p with
      | nil =>
        intro u v hu hv
        have hd : ((latticeInducedGraph Λ).dist u v : ℝ) ≤ 2 * (R : ℝ) :=
          (QuantumSpin.dist_le_subsetDiam (latticeInducedGraph Λ) hu hv).trans
            (finsetDiam_cellSupp_le hΛ R _)
        have hd' : (latticeInducedGraph Λ).dist u v ≤ 2 * R := by exact_mod_cast hd
        simpa using hd'
      | @cons x y z hadj p' ih =>
        intro u v hu hv
        have hinc : cellIncompat Λ R M x.1 y.1 := by
          rcases (SimpleGraph.fromRel_adj _ x.1 y.1).mp hadj with ⟨_, h | h⟩
          · exact h
          · exact (instSymmCellIncompat Λ R M).symm _ _ h
        obtain ⟨w₀, hw₀⟩ := Finset.not_disjoint_iff.mp hinc.1
        have hd1 : ((latticeInducedGraph Λ).dist u w₀ : ℝ) ≤ 2 * (R : ℝ) :=
          (QuantumSpin.dist_le_subsetDiam (latticeInducedGraph Λ) hu hw₀.1).trans
            (finsetDiam_cellSupp_le hΛ R x.1)
        have hd1' : (latticeInducedGraph Λ).dist u w₀ ≤ 2 * R := by exact_mod_cast hd1
        have hd2 := ih hw₀.2 hv
        have htri : (latticeInducedGraph Λ).dist u v ≤
            (latticeInducedGraph Λ).dist u w₀ + (latticeInducedGraph Λ).dist w₀ v :=
          hΛ.dist_triangle (u := u) (v := w₀) (w := v)
        simp only [SimpleGraph.Walk.length_cons]
        nlinarith
    let p' := w.toPath
    have hp_len : p'.1.length + 1 ≤ γ.card := by
      have hlen := p'.2.length_lt
      have hcard_eq : Fintype.card (γ : Set (SpaceTimeCell Λ M)) = γ.card := by
        simp only [Finset.coe_sort_coe, Fintype.card_coe]
      omega
    have hd_w := hwalk p'.1 hq1c hq2c
    nlinarith
  calc (((polymerSupp Λ R γ ×ˢ polymerSupp Λ R γ).sup
          fun q : Λ × Λ => (latticeInducedGraph Λ).dist q.1 q.2 : ℕ) : ℝ)
      ≤ ((2 * R * γ.card : ℕ) : ℝ) := Nat.cast_le.mpr hle
    _ = 2 * (R : ℝ) * (γ.card : ℝ) := by push_cast; ring

/-- Uniform upper bound `2 (3 R)^D` on the cardinality of any range-`R` ball in `Λ ⊆ ℤ^D`. -/
def cellVolBound (D R : ℕ) : ℕ := 2 * (3 * R) ^ D

theorem cellVolBound_def (D R : ℕ) : cellVolBound D R = 2 * (3 * R) ^ D := by
  unfold cellVolBound; rfl

/-- Uniform upper bound on the incompatibility degree of any space-time cell. -/
def cellDegBound (D R : ℕ) : ℕ := 3 * cellVolBound D R * (1 + cellVolBound D R)

theorem cellDegBound_def (D R : ℕ) :
    cellDegBound D R = 3 * cellVolBound D R * (1 + cellVolBound D R) := by
  unfold cellDegBound; rfl

/-- Uniform cardinality bound `|cellSupp c| ≤ cellVolBound D R`. -/
theorem card_cellSupp_le {D : ℕ} (_hD : 1 ≤ D) {R : ℕ} (hR : 1 ≤ R)
    {Λ : Finset (Fin D → ℤ)}
    (hΛ : IsConnectedSubgraph (SimpleGraph.intLatticeGraph D) Λ) {M : ℕ}
    (c : SpaceTimeCell Λ M) :
    (cellSupp Λ R c).card ≤ cellVolBound D R := by
  cases c with
  | inl p =>
    rw [cellSupp_inl, cellVolBound_def]
    let box : Finset (Fin D → ℤ) :=
      Fintype.piFinset fun i : Fin D => Finset.Icc (p.2.1 i - (R : ℤ)) (p.2.1 i + (R : ℤ))
    have hmap_sub : (graphBall (latticeInducedGraph Λ) (R : ℝ) p.2).image Subtype.val ⊆ box := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
      rw [QuantumSpin.mem_graphBall_iff] at hy
      have hdist_le : (latticeInducedGraph Λ).dist p.2 y ≤ R := Nat.cast_le.mp hy
      rw [Fintype.mem_piFinset]; intro i; rw [Finset.mem_Icc]
      have hcoord : Int.natAbs (p.2.1 i - y.1 i) ≤ R :=
        (coord_natAbs_sub_le_dist hΛ p.2 y i).trans hdist_le
      have habs : |p.2.1 i - y.1 i| ≤ (R : ℤ) := by
        rw [Int.abs_eq_natAbs]; exact Int.ofNat_le.mpr hcoord
      have hbounds : -(R : ℤ) ≤ p.2.1 i - y.1 i ∧ p.2.1 i - y.1 i ≤ (R : ℤ) := abs_le.mp habs
      omega
    have hbox_card : box.card ≤ (3 * R) ^ D := by
      rw [Fintype.card_piFinset]
      have hside : ∀ i : Fin D, (Finset.Icc (p.2.1 i - (R : ℤ)) (p.2.1 i + (R : ℤ))).card ≤ 3 * R :=
        fun i => by simp only [Int.card_Icc]; omega
      calc ∏ i : Fin D, (Finset.Icc (p.2.1 i - (R : ℤ)) (p.2.1 i + (R : ℤ))).card
          ≤ ∏ _i : Fin D, (3 * R) := Finset.prod_le_prod fun i _ => hside i
        _ = (3 * R) ^ D := by simp
    have hinj : (graphBall (latticeInducedGraph Λ) (R : ℝ) p.2).card =
        ((graphBall (latticeInducedGraph Λ) (R : ℝ) p.2).image Subtype.val).card :=
      (Finset.card_image_of_injective _ Subtype.val_injective).symm
    have hle1 : (graphBall (latticeInducedGraph Λ) (R : ℝ) p.2).card ≤ (3 * R) ^ D := by
      rw [hinj]; exact (Finset.card_le_card hmap_sub).trans hbox_card
    omega
  | inr p =>
    rw [cellSupp_inr, cellVolBound_def, Finset.card_singleton]
    have h1 : 1 ≤ (3 * R) ^ D := Nat.one_le_pow D (3 * R) (by omega)
    omega

private lemma card_cyclicTimeAdj_le {M : ℕ} (hM : 0 < M) (m₁ : Fin M) :
    (Finset.univ.filter (cyclicTimeAdj M m₁)).card ≤ 3 := by
  let m_next : Fin M := ⟨(m₁.1 + 1) % M, Nat.mod_lt _ hM⟩
  let m_prev : Fin M := ⟨(m₁.1 + (M - 1)) % M, Nat.mod_lt _ hM⟩
  have hsub : Finset.univ.filter (cyclicTimeAdj M m₁) ⊆ {m₁, m_next, m_prev} := by
    intro m₂ hm₂
    have h := (Finset.mem_filter.mp hm₂).2
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases h with rfl | h1 | h2
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (Fin.ext h1.symm))
    · refine Or.inr (Or.inr (Fin.ext ?_))
      dsimp only [m_prev]
      have hm1 : m₁.1 < M := m₁.isLt; have hm2' : m₂.1 < M := m₂.isLt
      by_cases hwrap : m₂.1 + 1 < M
      · rw [Nat.mod_eq_of_lt hwrap] at h2
        have heq : m₁.1 + (M - 1) = m₂.1 + M := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hm2']
      · have hm2_eq : m₂.1 = M - 1 := by omega
        rw [hm2_eq, show M - 1 + 1 = M by omega, Nat.mod_self] at h2
        rw [← h2, zero_add, Nat.mod_eq_of_lt (by omega : M - 1 < M), hm2_eq]
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _)))

private lemma card_cellIncompat_le {D : ℕ} (hD : 1 ≤ D) {R : ℕ} (hR : 1 ≤ R)
    {Λ : Finset (Fin D → ℤ)}
    (hΛ : IsConnectedSubgraph (SimpleGraph.intLatticeGraph D) Λ) {M : ℕ} (hM : 0 < M)
    (c : SpaceTimeCell Λ M) :
    ((validCells Λ R M Finset.univ).filter (fun c' => c' ≠ c ∧ cellIncompat Λ R M c c')).card ≤
      cellDegBound D R := by
  let T_adj := Finset.univ.filter (cyclicTimeAdj M (cellTime c))
  let S_c := cellSupp Λ R c
  let cand := (T_adj ×ˢ S_c).biUnion fun p =>
    ({Sum.inr (p.1, p.2)} : Finset (SpaceTimeCell Λ M)) ∪
      (graphBall (latticeInducedGraph Λ) (R : ℝ) p.2).image fun x => Sum.inl (p.1, x)
  have hsub : (validCells Λ R M Finset.univ).filter
      (fun c' => c' ≠ c ∧ cellIncompat Λ R M c c') ⊆ cand := by
    intro c' hc'
    rcases Finset.mem_filter.mp hc' with ⟨_, _, hdisj, htime⟩
    obtain ⟨z, hz⟩ := Finset.not_disjoint_iff.mp hdisj
    refine Finset.mem_biUnion.mpr ⟨(cellTime c', z),
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, htime⟩, hz.1⟩, ?_⟩
    cases c' with
    | inl q =>
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q.2, ?_, rfl⟩)
      have hz2 := hz.2; rw [cellSupp_inl] at hz2
      rw [QuantumSpin.mem_graphBall_iff] at hz2 ⊢; rwa [SimpleGraph.dist_comm]
    | inr q =>
      have hz2 := hz.2; rw [cellSupp_inr, Finset.mem_singleton] at hz2
      subst hz2; exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
  have hball_le : ∀ z : Λ,
      (graphBall (latticeInducedGraph Λ) (R : ℝ) z).card ≤ cellVolBound D R := fun z =>
    card_cellSupp_le hD hR hΛ (Sum.inl (⟨0, hM⟩, z))
  calc ((validCells Λ R M Finset.univ).filter
        (fun c' => c' ≠ c ∧ cellIncompat Λ R M c c')).card
      ≤ cand.card := Finset.card_le_card hsub
    _ ≤ ∑ p ∈ T_adj ×ˢ S_c,
          (({Sum.inr (p.1, p.2)} : Finset (SpaceTimeCell Λ M)) ∪
            (graphBall (latticeInducedGraph Λ) (R : ℝ) p.2).image
              fun x => Sum.inl (p.1, x)).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ T_adj ×ˢ S_c, (1 + cellVolBound D R) := by
        refine Finset.sum_le_sum fun p _ => ?_
        calc _ ≤ ({Sum.inr (p.1, p.2)} : Finset (SpaceTimeCell Λ M)).card +
              ((graphBall (latticeInducedGraph Λ) (R : ℝ) p.2).image
                fun x => Sum.inl (p.1, x)).card := Finset.card_union_le _ _
          _ ≤ 1 + (graphBall (latticeInducedGraph Λ) (R : ℝ) p.2).card := by
              rw [Finset.card_singleton]; gcongr; exact Finset.card_image_le
          _ ≤ 1 + cellVolBound D R := by gcongr; exact hball_le p.2
    _ = (T_adj ×ˢ S_c).card * (1 + cellVolBound D R) := by rw [Finset.sum_const, smul_eq_mul]
    _ = T_adj.card * S_c.card * (1 + cellVolBound D R) := by rw [Finset.card_product]
    _ ≤ 3 * cellVolBound D R * (1 + cellVolBound D R) := by
        gcongr
        · exact card_cyclicTimeAdj_le hM _
        · exact card_cellSupp_le hD hR hΛ c

private lemma sum_biUnion_le_sum {ι α : Type*} [DecidableEq α] (s : Finset ι) (t : ι → Finset α)
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ s.biUnion t, f x) ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : (∑ x ∈ t a ∪ s.biUnion t, f x) ≤
        (∑ x ∈ t a, f x) + ∑ x ∈ s.biUnion t, f x := by
      have h1 := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have h2 : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ => hf x
      linarith
    linarith

private lemma sum_connected_cells_le {D : ℕ} (hD : 1 ≤ D) {R : ℕ} (hR : 1 ≤ R)
    {Λ : Finset (Fin D → ℤ)}
    (hΛ : IsConnectedSubgraph (SimpleGraph.intLatticeGraph D) Λ) {M : ℕ} (hM : 0 < M)
    {μ₁ : ℝ} (hμ₁ : 0 ≤ μ₁) (c : SpaceTimeCell Λ M)
    (hc : c ∈ validCells Λ R M Finset.univ) :
    let μ₀ : ℝ := Real.log (cellDegBound D R + 1 : ℝ) + 1
    let clus := @Finset.filter (Finset (SpaceTimeCell Λ M))
      (fun γ => c ∈ γ ∧ ((SimpleGraph.fromRel (cellIncompat Λ R M)).induce (γ : Set _)).Connected)
      (Classical.decPred _) (validCells Λ R M Finset.univ).powerset
    (∑ γ ∈ clus, Real.exp (-(μ₀ + μ₁) * (γ.card : ℝ))) ≤ Real.exp (-μ₁) := by
  intro μ₀ clus
  let U := validCells Λ R M Finset.univ
  let wt : SpaceTimeCell Λ M → ℝ := fun _ => Real.exp (-(μ₀ + μ₁))
  let b : SpaceTimeCell Λ M → ℝ := fun _ => 1
  have hwt_pos : 0 < Real.exp (-(μ₀ + μ₁)) := Real.exp_pos _
  have hpos : (0 : ℝ) < (cellDegBound D R + 1 : ℝ) := by positivity
  have hexp_eq : Real.exp (-(μ₀ + μ₁)) * Real.exp 1 =
      (cellDegBound D R + 1 : ℝ)⁻¹ * Real.exp (-μ₁) := by
    dsimp only [μ₀]
    rw [show -(Real.log (cellDegBound D R + 1 : ℝ) + 1 + μ₁) =
          -Real.log (cellDegBound D R + 1 : ℝ) + (-1) + (-μ₁) by ring,
        Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log hpos]
    have h1 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
    calc (cellDegBound D R + 1 : ℝ)⁻¹ * Real.exp (-1) * Real.exp (-μ₁) * Real.exp 1
        = (cellDegBound D R + 1 : ℝ)⁻¹ * (Real.exp (-1) * Real.exp 1) * Real.exp (-μ₁) := by ring
      _ = (cellDegBound D R + 1 : ℝ)⁻¹ * Real.exp (-μ₁) := by rw [h1, mul_one]
  have hsum_cond : ∀ e ∈ U,
      ∑ e' ∈ U.filter (fun e' => e' ≠ e ∧ cellIncompat Λ R M e e'),
        wt e' * Real.exp (b e') ≤ b e := by
    intro e _
    dsimp only [wt, b]
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_le : ((U.filter (fun e' => e' ≠ e ∧ cellIncompat Λ R M e e')).card : ℝ) ≤
        (cellDegBound D R + 1 : ℝ) := by
      exact_mod_cast (Nat.le_succ_of_le (card_cellIncompat_le hD hR hΛ hM e))
    calc ((U.filter (fun e' => e' ≠ e ∧ cellIncompat Λ R M e e')).card : ℝ) *
          (Real.exp (-(μ₀ + μ₁)) * Real.exp 1)
        ≤ (cellDegBound D R + 1 : ℝ) * ((cellDegBound D R + 1 : ℝ)⁻¹ * Real.exp (-μ₁)) := by
          rw [hexp_eq]; gcongr
      _ = Real.exp (-μ₁) := by field_simp [hpos.ne']
      _ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have htree := ProbabilityTheory.connectedFinset_weight_sum_le
    (cellIncompat Λ R M) (instSymmCellIncompat Λ R M) wt b U
    (fun _ _ => hwt_pos.le) (fun _ _ => zero_le_one) hsum_cond U.card c hc
  have hprod_eq : ∀ γ : Finset (SpaceTimeCell Λ M),
      (∏ _x ∈ γ, wt _x) = Real.exp (-(μ₀ + μ₁) * (γ.card : ℝ)) := fun γ => by
    dsimp only [wt]; rw [Finset.prod_const, ← Real.exp_nat_mul]; congr 1; ring
  have hsum_le : (∑ γ ∈ clus, Real.exp (-(μ₀ + μ₁) * (γ.card : ℝ))) ≤ wt c * Real.exp (b c) := by
    refine (Finset.sum_congr ?_ fun γ _ => (hprod_eq γ).symm).trans_le htree
    ext γ
    simp only [clus, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, Finset.card_le_card h1, h3⟩,
      fun ⟨h1, h2, _, h3⟩ => ⟨h1, h2, h3⟩⟩
  have hge1 : (1 : ℝ) ≤ (cellDegBound D R + 1 : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) (cellDegBound D R)]
  calc (∑ γ ∈ clus, Real.exp (-(μ₀ + μ₁) * (γ.card : ℝ)))
      ≤ wt c * Real.exp (b c) := hsum_le
    _ = (cellDegBound D R + 1 : ℝ)⁻¹ * Real.exp (-μ₁) := by dsimp [wt, b]; exact hexp_eq
    _ ≤ 1 * Real.exp (-μ₁) :=
        mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hge1) (Real.exp_pos _).le
    _ = Real.exp (-μ₁) := one_mul _

private lemma sum_biUnion_connected_cells_le {D : ℕ} (hD : 1 ≤ D) {R : ℕ} (hR : 1 ≤ R)
    {Λ : Finset (Fin D → ℤ)}
    (hΛ : IsConnectedSubgraph (SimpleGraph.intLatticeGraph D) Λ) {M : ℕ} (hM : 0 < M)
    {μ₁ : ℝ} (hμ₁ : 0 ≤ μ₁)
    {S : Finset (Finset (SpaceTimeCell Λ M))}
    (hS : ∀ η ∈ S, η ⊆ validCells Λ R M Finset.univ ∧
      ((SimpleGraph.fromRel (cellIncompat Λ R M)).induce (η : Set _)).Connected)
    {ι : Type*} (I : Finset ι)
    (cells : ι → Finset (SpaceTimeCell Λ M)) {B_cell : ℝ} (_hB_nn : 0 ≤ B_cell)
    (hcells : ∀ i ∈ I, cells i ⊆ validCells Λ R M Finset.univ ∧ ((cells i).card : ℝ) ≤ B_cell) :
    let μ₀ : ℝ := Real.log (cellDegBound D R + 1 : ℝ) + 1
    (∑ η ∈ S.filter (fun η => ∃ i ∈ I, ∃ c ∈ cells i, c ∈ η),
      Real.exp (-(μ₀ + μ₁) * (η.card : ℝ))) ≤ B_cell * Real.exp (-μ₁) * (I.card : ℝ) := by
  intro μ₀
  let U := validCells Λ R M Finset.univ
  let clus (c' : SpaceTimeCell Λ M) : Finset (Finset (SpaceTimeCell Λ M)) :=
    @Finset.filter (Finset (SpaceTimeCell Λ M))
      (fun η => c' ∈ η ∧ ((SimpleGraph.fromRel (cellIncompat Λ R M)).induce (η : Set _)).Connected)
      (Classical.decPred _) U.powerset
  let clusCell (i : ι) : Finset (Finset (SpaceTimeCell Λ M)) :=
    @Finset.biUnion _ _ (Classical.decEq _) (cells i) clus
  let clusAll : Finset (Finset (SpaceTimeCell Λ M)) :=
    @Finset.biUnion _ _ (Classical.decEq _) I clusCell
  have hsub : S.filter (fun η => ∃ i ∈ I, ∃ c ∈ cells i, c ∈ η) ⊆ clusAll := by
    intro η hη
    rcases Finset.mem_filter.mp hη with ⟨hηS, i, hi, c, hc, hcη⟩
    refine (@Finset.mem_biUnion _ _ I clusCell (Classical.decEq _) η).mpr ⟨i, hi, ?_⟩
    refine (@Finset.mem_biUnion _ _ (cells i) clus (Classical.decEq _) η).mpr ⟨c, hc, ?_⟩
    exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
      ⟨Finset.mem_powerset.mpr (hS η hηS).1, hcη, (hS η hηS).2⟩
  calc ∑ η ∈ S.filter (fun η => ∃ i ∈ I, ∃ c ∈ cells i, c ∈ η),
        Real.exp (-(μ₀ + μ₁) * (η.card : ℝ))
      ≤ ∑ η ∈ clusAll, Real.exp (-(μ₀ + μ₁) * (η.card : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Real.exp_nonneg _
    _ ≤ ∑ i ∈ I, ∑ η ∈ clusCell i, Real.exp (-(μ₀ + μ₁) * (η.card : ℝ)) :=
        @sum_biUnion_le_sum _ _ (Classical.decEq _) I clusCell _
          fun _ => Real.exp_nonneg _
    _ ≤ ∑ i ∈ I, ∑ c ∈ cells i, ∑ η ∈ clus c, Real.exp (-(μ₀ + μ₁) * (η.card : ℝ)) :=
        Finset.sum_le_sum fun i _ =>
          @sum_biUnion_le_sum _ _ (Classical.decEq _) (cells i) clus _
            fun _ => Real.exp_nonneg _
    _ ≤ ∑ i ∈ I, ∑ _c ∈ cells i, Real.exp (-μ₁) :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun c hc =>
          sum_connected_cells_le hD hR hΛ hM hμ₁ c ((hcells i hi).1 hc)
    _ = ∑ i ∈ I, ((cells i).card : ℝ) * Real.exp (-μ₁) :=
        Finset.sum_congr rfl fun i _ => by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ _i ∈ I, B_cell * Real.exp (-μ₁) :=
        Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_right (hcells i hi).2 (Real.exp_pos _).le
    _ = B_cell * Real.exp (-μ₁) * (I.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- Exponential tree-sum bound over polymers incompatible with a given polymer `γ`. -/
theorem sum_incompat_polymers_le {D : ℕ} (hD : 1 ≤ D) {R : ℕ} (hR : 1 ≤ R)
    {Λ : Finset (Fin D → ℤ)}
    (hΛ : IsConnectedSubgraph (SimpleGraph.intLatticeGraph D) Λ) {M : ℕ} (hM : 0 < M)
    {μ₁ : ℝ} (hμ₁ : 0 ≤ μ₁)
    {S : Finset (Finset (SpaceTimeCell Λ M))}
    (hS : ∀ η ∈ S, η ⊆ validCells Λ R M Finset.univ ∧
      ((SimpleGraph.fromRel (cellIncompat Λ R M)).induce (η : Set _)).Connected)
    {γ : Finset (SpaceTimeCell Λ M)} (_hγ : γ ∈ S) :
    let μ₀ : ℝ := Real.log (cellDegBound D R + 1 : ℝ) + 1
    (∑ η ∈ @Finset.filter (Finset (SpaceTimeCell Λ M))
        (fun η => η ≠ γ ∧ polymerIncompat Λ R M γ η) (Classical.decPred _) S,
      Real.exp (-(μ₀ + μ₁) * (η.card : ℝ))) ≤
      (cellDegBound D R + 1 : ℝ) * Real.exp (-μ₁) * (γ.card : ℝ) := by
  intro μ₀
  let U := validCells Λ R M Finset.univ
  let nbr (c : SpaceTimeCell Λ M) := U.filter fun c' => cellIncompat Λ R M c c'
  have hsub : (@Finset.filter (Finset (SpaceTimeCell Λ M))
        (fun η => η ≠ γ ∧ polymerIncompat Λ R M γ η) (Classical.decPred _) S) ⊆
      S.filter (fun η => ∃ c ∈ γ, ∃ c' ∈ nbr c, c' ∈ η) := by
    intro η hη
    rcases (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hη with
      ⟨hηS, _, c, hcγ, c', hc'η, hinc⟩
    exact Finset.mem_filter.mpr ⟨hηS, c, hcγ, c',
      Finset.mem_filter.mpr ⟨(hS η hηS).1 hc'η, hinc⟩, hc'η⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Real.exp_nonneg _).trans ?_
  refine sum_biUnion_connected_cells_le hD hR hΛ hM hμ₁ hS γ nbr (by positivity) fun c _ => ?_
  refine ⟨Finset.filter_subset _ _, ?_⟩
  have hsplit : nbr c ⊆ insert c (U.filter fun c' => c' ≠ c ∧ cellIncompat Λ R M c c') := by
    intro c' hc'
    by_cases hcc' : c' = c
    · exact Finset.mem_insert.mpr (Or.inl hcc')
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hc').1, hcc', (Finset.mem_filter.mp hc').2⟩))
  exact_mod_cast (Finset.card_le_card hsplit).trans ((Finset.card_insert_le _ _).trans
    (Nat.succ_le_succ (card_cellIncompat_le hD hR hΛ hM c)))

/-- Exponential tree-sum bound over polymers touching the observable boundary of `X`. -/
theorem sum_boundary_polymers_le {D : ℕ} (hD : 1 ≤ D) {R : ℕ} (hR : 1 ≤ R)
    {Λ : Finset (Fin D → ℤ)}
    (hΛ : IsConnectedSubgraph (SimpleGraph.intLatticeGraph D) Λ) {M : ℕ} (hM : 0 < M)
    {μ₁ : ℝ} (hμ₁ : 0 ≤ μ₁)
    {S : Finset (Finset (SpaceTimeCell Λ M))}
    (hS : ∀ η ∈ S, η ⊆ validCells Λ R M Finset.univ ∧
      ((SimpleGraph.fromRel (cellIncompat Λ R M)).induce (η : Set _)).Connected)
    (X : Finset Λ) :
    let μ₀ : ℝ := Real.log (cellDegBound D R + 1 : ℝ) + 1
    (∑ η ∈ S.filter (touchesBoundary Λ R hM X),
      Real.exp (-(μ₀ + μ₁) * (η.card : ℝ))) ≤
      2 * (1 + cellVolBound D R : ℝ) * Real.exp (-μ₁) * (X.card : ℝ) := by
  intro μ₀
  let T_bd : Finset (Fin M) := {⟨0, hM⟩, ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩}
  let bdCells (z : Λ) := T_bd.biUnion fun m =>
    ({Sum.inr (m, z)} : Finset (SpaceTimeCell Λ M)) ∪
      ((graphBall (latticeInducedGraph Λ) (R : ℝ) z).filter
        fun x => x ∈ bulkSites Λ R Finset.univ).image fun x => Sum.inl (m, x)
  have hsub : S.filter (touchesBoundary Λ R hM X) ⊆
      S.filter (fun η => ∃ z ∈ X, ∃ c' ∈ bdCells z, c' ∈ η) := by
    intro η hη
    rcases Finset.mem_filter.mp hη with ⟨hηS, c', hc'η, htime, hdisj⟩
    obtain ⟨z, hz⟩ := Finset.not_disjoint_iff.mp hdisj
    refine Finset.mem_filter.mpr ⟨hηS, z, hz.2, c', Finset.mem_biUnion.mpr ⟨cellTime c', ?_, ?_⟩,
      hc'η⟩
    · simp only [T_bd, Finset.mem_insert, Finset.mem_singleton]; exact htime
    · cases c' with
      | inl q =>
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q.2, Finset.mem_filter.mpr ⟨?_, ?_⟩,
          rfl⟩)
        · have hz1 := hz.1; rw [cellSupp_inl] at hz1
          rw [QuantumSpin.mem_graphBall_iff] at hz1 ⊢; rwa [SimpleGraph.dist_comm]
        · have hcv := (hS η hηS).1 hc'η
          rw [validCells_def] at hcv
          rcases Finset.mem_union.mp hcv with h1 | h2
          · rcases Finset.mem_image.mp h1 with ⟨p, hp, hpeq⟩
            exact (Prod.mk.inj (Sum.inl.inj hpeq)).2 ▸ (Finset.mem_product.mp hp).2
          · rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
      | inr q =>
        have hz1 := hz.1; rw [cellSupp_inr, Finset.mem_singleton] at hz1
        subst hz1; exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Real.exp_nonneg _).trans ?_
  refine sum_biUnion_connected_cells_le hD hR hΛ hM hμ₁ hS X bdCells (by positivity) fun z _ => ?_
  refine ⟨fun c' hc' => ?_, ?_⟩
  · rcases Finset.mem_biUnion.mp hc' with ⟨m, _, hc'm⟩
    rw [validCells_def, Finset.mem_union]
    rcases Finset.mem_union.mp hc'm with h1 | h2
    · rw [Finset.mem_singleton] at h1; subst h1
      exact Or.inr (Finset.mem_image.mpr ⟨(m, z),
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩)
    · rcases Finset.mem_image.mp h2 with ⟨x, hx, rfl⟩
      exact Or.inl (Finset.mem_image.mpr ⟨(m, x),
        Finset.mem_product.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩, rfl⟩)
  · have hball_le : (graphBall (latticeInducedGraph Λ) (R : ℝ) z).card ≤ cellVolBound D R :=
      card_cellSupp_le hD hR hΛ (Sum.inl (⟨0, hM⟩, z))
    have hc1 : (bdCells z).card ≤ 2 * (1 + cellVolBound D R) := calc
      (bdCells z).card ≤ ∑ m ∈ T_bd, (({Sum.inr (m, z)} : Finset (SpaceTimeCell Λ M)) ∪
          ((graphBall (latticeInducedGraph Λ) (R : ℝ) z).filter
            fun x => x ∈ bulkSites Λ R Finset.univ).image fun x => Sum.inl (m, x)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _m ∈ T_bd, (1 + cellVolBound D R) := Finset.sum_le_sum fun m _ =>
          (Finset.card_union_le _ _).trans (by
            rw [Finset.card_singleton]; gcongr
            exact (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans hball_le)
      _ = T_bd.card * (1 + cellVolBound D R) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 * (1 + cellVolBound D R) := by
          gcongr; exact (Finset.card_insert_le _ _).trans (by simp)
    exact_mod_cast hc1

end SpaceTimePolymers

/-! ### 2. Multi-Slice Cluster Expansion and Polymer Bounds -/

section MultiSliceClusterExpansion

/-- Ordered product `f 0 * f 1 * ... * f (M - 1)` of `M` imaginary-time slice operators. -/
def sliceProd {D q : ℕ} {Λ : Finset (Fin D → ℤ)} {Z : Finset Λ} :
    (M : ℕ) → (Fin M → LocalAlg (Fin q) Z) → LocalAlg (Fin q) Z
  | 0, _ => 1
  | M + 1, f => f 0 * sliceProd M (fun m => f m.succ)

@[simp] theorem sliceProd_zero {D q : ℕ} {Λ : Finset (Fin D → ℤ)} {Z : Finset Λ}
    (f : Fin 0 → LocalAlg (Fin q) Z) : sliceProd 0 f = 1 := by unfold sliceProd; rfl

@[simp] theorem sliceProd_succ {D q : ℕ} {Λ : Finset (Fin D → ℤ)} {Z : Finset Λ}
    (M : ℕ) (f : Fin (M + 1) → LocalAlg (Fin q) Z) :
    sliceProd (M + 1) f = f 0 * sliceProd M (fun m => f m.succ) := by rw [sliceProd]

private lemma sliceProd_const {D q : ℕ} {Λ : Finset (Fin D → ℤ)} {Z : Finset Λ}
    (M : ℕ) (B : LocalAlg (Fin q) Z) :
    sliceProd M (fun _ => B) = B ^ M := by
  induction M with
  | zero => rw [sliceProd_zero, pow_zero]
  | succ M ih => simp only [sliceProd_succ, ih, pow_succ']

private lemma norm_one_le_localAlg {D q : ℕ} {Λ : Finset (Fin D → ℤ)} {Z : Finset Λ} :
    ‖(1 : LocalAlg (Fin q) Z)‖ ≤ 1 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM, ContinuousLinearMap.opNorm_le_iff zero_le_one]
  intro v
  have hv : Matrix.toEuclideanCLM (𝕜 := ℂ) (1 : LocalAlg (Fin q) Z) v = v := by
    ext i; simp
  rw [hv, one_mul]

private lemma norm_sliceProd_le {D q : ℕ} {Λ : Finset (Fin D → ℤ)} {Z : Finset Λ}
    (M : ℕ) (f : Fin M → LocalAlg (Fin q) Z) :
    ‖sliceProd M f‖ ≤ ∏ m : Fin M, ‖f m‖ := by
  induction M with
  | zero => simpa using norm_one_le_localAlg
  | succ M ih =>
    rw [sliceProd_succ, Fin.prod_univ_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (ih _) (norm_nonneg _))

private lemma sliceProd_sum {D q : ℕ} {Λ : Finset (Fin D → ℤ)} {Z : Finset Λ}
    {ι : Type*} (M : ℕ) (I : Fin M → Finset ι)
    (g : Fin M → ι → LocalAlg (Fin q) Z) :
    sliceProd M (fun m => ∑ i ∈ I m, g m i) =
      ∑ f ∈ Fintype.piFinset I, sliceProd M (fun m => g m (f m)) := by
  induction M with
  | zero => simp [sliceProd_zero]
  | succ M ih =>
    simp only [sliceProd_succ, ih, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun p _ => Fin.cons p.1 p.2) ?_ ?_ ?_
      fun _ _ => by simp only [Fin.cons_zero, Fin.cons_succ]
    · intro p hp; rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      rw [Fintype.mem_piFinset] at hp2 ⊢
      exact Fin.cases (by simpa using hp1) (fun m' => by simpa using hp2 m')
    · intro p₁ _ p₂ _ h
      exact Prod.ext (by simpa using congrFun h 0)
        (funext fun m => by simpa using congrFun h m.succ)
    · intro f hf; rw [Fintype.mem_piFinset] at hf
      exact ⟨(f 0, fun m => f m.succ),
        Finset.mem_product.mpr ⟨hf 0, Fintype.mem_piFinset.mpr fun m => hf m.succ⟩,
        Fin.cons_self_tail f⟩

private lemma norm_matrix_trace_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) : ‖B.trace‖ ≤ (Fintype.card ι : ℝ) * ‖B‖ := by
  rw [Matrix.trace]
  calc ‖∑ i : ι, B i i‖ ≤ ∑ i : ι, ‖B i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, ‖B‖ := Finset.sum_le_sum fun i _ => by
        let v : EuclideanSpace ℂ ι := EuclideanSpace.single i 1
        have hv : ‖v‖ = 1 := by simp [v]
        have hcomp : (Matrix.toEuclideanCLM (𝕜 := ℂ) B v).ofLp i = B i i := by
          simp [v, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
        have h2 := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) B) v
        rw [hv, mul_one, Matrix.l2_opNorm_toEuclideanCLM] at h2
        exact (hcomp ▸ PiLp.norm_apply_le _ i).trans h2
    _ = (Fintype.card ι : ℝ) * ‖B‖ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma norm_unitary_mul_diag_conj_le {α : Type*} [Fintype α] [DecidableEq α]
    (U : unitaryGroup α ℂ) (d : α → ℂ) {M : ℝ} (hM : 0 ≤ M) (hd : ∀ i, ‖d i‖ ≤ M) :
    ‖(U : Matrix α α ℂ) * Matrix.diagonal d * (U : Matrix α α ℂ)ᴴ‖ ≤ M := by
  have hnorm_U : ∀ (V : unitaryGroup α ℂ) (v : EuclideanSpace ℂ α),
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (V : Matrix α α ℂ) v‖ = ‖v‖ := fun V v => by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (Complex.ofReal_injective ?_)
    have hsq : ∀ w : EuclideanSpace ℂ α, ((‖w‖ ^ 2 : ℝ) : ℂ) = star w.ofLp ⬝ᵥ w.ofLp := fun w => by
      rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun _ _ => by
        simp only [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hsq, hsq]
    have hV'V : (V : Matrix α α ℂ)ᴴ * (V : Matrix α α ℂ) = 1 := Unitary.coe_star_mul_self V
    change star ((V : Matrix α α ℂ) *ᵥ v.ofLp) ⬝ᵥ ((V : Matrix α α ℂ) *ᵥ v.ofLp) =
      star v.ofLp ⬝ᵥ v.ofLp
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hV'V, Matrix.vecMul_one]
  rw [← Matrix.l2_opNorm_toEuclideanCLM, ContinuousLinearMap.opNorm_le_iff hM]
  intro v
  let w : EuclideanSpace ℂ α := Matrix.toEuclideanCLM (𝕜 := ℂ) (U : Matrix α α ℂ)ᴴ v
  let z : EuclideanSpace ℂ α := Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal d) w
  have hw : ‖w‖ = ‖v‖ := hnorm_U (star U) v
  rw [show Matrix.toEuclideanCLM (𝕜 := ℂ)
      ((U : Matrix α α ℂ) * Matrix.diagonal d * (U : Matrix α α ℂ)ᴴ) v =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (U : Matrix α α ℂ) z by
    ext i; simp only [z, w, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec, Matrix.mul_assoc],
    hnorm_U U z]
  have hz_sq : ‖z‖ ^ 2 ≤ (M * ‖w‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    change ‖(Matrix.diagonal d *ᵥ w.ofLp) i‖ ^ 2 ≤ M ^ 2 * ‖w.ofLp i‖ ^ 2
    rw [Matrix.mulVec_diagonal, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (norm_nonneg _) hM).mpr (hd i)) (sq_nonneg _)
  exact ((sq_le_sq₀ (norm_nonneg z) (mul_nonneg hM (norm_nonneg w))).mp hz_sq).trans_eq (by rw [hw])

private lemma norm_sliceTerm_le {D q R : ℕ} {Cint a : ℝ}
    (hq : 2 ≤ q) (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hCint : 0 ≤ Cint)
    {Λ : Finset (Fin D → ℤ)} (sys : WeaklyInteractingSystem D q R Cint a Λ)
    (Y : Finset Λ) {τ : ℝ} (hτ : 0 ≤ τ) {U E : Finset Λ}
    (hU : U ⊆ bulkSites Λ R Y) (hE : E ⊆ Y \ bulkSupp Λ R U) :
    ‖sliceTerm sys Y τ U E‖ ≤
      (Real.exp (τ * a * Cint) - 1) ^ U.card * (Real.exp (-τ)) ^ E.card := by
  have hU_supp : bulkSupp Λ R U ⊆ Y := bulkSupp_subset_of_subset_bulkSites Λ R hU
  have hU_univ : U ⊆ bulkSites Λ R Finset.univ := fun x hx => by
    have hf := (mem_bulkSites_iff Λ R Y x).mp (hU hx)
    exact (mem_bulkSites_iff Λ R Finset.univ x).mpr ⟨Finset.mem_univ _, hf.2.1,
      Finset.subset_univ _⟩
  rw [sliceTerm_def]; simp only [hU_supp, ↓reduceDIte]
  have h1 : ‖localEmbed hU_supp (sliceDelta sys τ U)‖ ≤ (Real.exp (τ * a * Cint) - 1) ^ U.card :=
    (norm_localEmbed_le hU_supp _).trans (norm_sliceDelta_le hq ha hCint sys hτ hU_univ)
  let S := Y \ bulkSupp Λ R U
  let f : Λ → Matrix (Fin q) (Fin q) ℂ := fun z =>
    if z ∈ E then onSiteExcitedExp sys τ z.1 else onSiteGroundProj sys z.1
  let d : Λ → Fin q → ℂ := fun z i =>
    if z ∈ E then
      if i.1 = 0 then 0 else ((Real.exp (-τ * onSiteEigenval sys z.1 i) : ℝ) : ℂ)
    else
      if i.1 = 0 then 1 else 0
  have hconj := onSiteProdOp_conj_productUnitary sys (subset_refl S) f d
    fun z _ => by
      dsimp only [f, d]
      by_cases hz : z ∈ E
      · simp only [hz, ↓reduceIte]; rfl
      · simp only [hz, ↓reduceIte]; rfl
  rw [show localEmbed (subset_refl S) (onSiteProdOp f S) = onSiteProdOp f S by
    rw [localEmbed_def, inclusion_self]; rfl] at hconj
  let UM : LocalAlg (Fin q) S := productUnitary sys S
  have hUU : UM * UMᴴ = 1 := Unitary.coe_mul_star_self
    ⟨productUnitary sys S, productUnitary_mem_unitaryGroup sys S⟩
  have hop_eq : onSiteProdOp f S = (productUnitary sys S) *
      (Matrix.diagonal fun σ : S → Fin q => ∏ z : S, d z.1 (σ z)) * (productUnitary sys S)ᴴ := by
    rw [← hconj]; change onSiteProdOp f S = UM * (UMᴴ * onSiteProdOp f S * UM) * UMᴴ
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc UM UMᴴ, hUU, Matrix.one_mul, Matrix.mul_one]
  have h2_norm : ‖onSiteProdOp f S‖ ≤ (Real.exp (-τ)) ^ E.card := by
    rw [hop_eq]
    refine norm_unitary_mul_diag_conj_le
      ⟨productUnitary sys S, productUnitary_mem_unitaryGroup sys S⟩ _ (by positivity) fun σ => ?_
    rw [norm_prod, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun z : S => z.1 ∈ E)]
    have hcard_E : (Finset.univ.filter (fun z : S => z.1 ∈ E)).card = E.card :=
      Finset.card_bij (fun z _ => z.1) (fun _ hz => (Finset.mem_filter.mp hz).2)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun x hx => ⟨⟨x, hE hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
    have hE_part : (∏ z ∈ Finset.univ.filter (fun z : S => z.1 ∈ E), ‖d z.1 (σ z)‖) ≤
        (Real.exp (-τ)) ^ E.card := by
      have hprod : (∏ z ∈ Finset.univ.filter (fun z : S => z.1 ∈ E), ‖d z.1 (σ z)‖) ≤
          ∏ _z ∈ Finset.univ.filter (fun z : S => z.1 ∈ E), Real.exp (-τ) := by
        gcongr with z hz
        have hzE : z.1 ∈ E := (Finset.mem_filter.mp hz).2
        dsimp only [d]; simp only [hzE, ↓reduceIte]
        by_cases hi : (σ z).1 = 0
        · simp [hi, (Real.exp_pos (-τ)).le]
        · simp only [hi, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
          have hge1 := one_le_onSiteEigenval_of_ne_zero sys hq z.1.1 hi; nlinarith
      exact hprod.trans_eq (by rw [Finset.prod_const, hcard_E])
    have hG_part : (∏ z ∈ Finset.univ.filter (fun z : S => z.1 ∉ E), ‖d z.1 (σ z)‖) ≤ 1 := by
      have hprod : (∏ z ∈ Finset.univ.filter (fun z : S => z.1 ∉ E), ‖d z.1 (σ z)‖) ≤
          ∏ _z ∈ Finset.univ.filter (fun z : S => z.1 ∉ E), (1 : ℝ) := by
        gcongr with z hz
        have hzE : z.1 ∉ E := (Finset.mem_filter.mp hz).2
        dsimp only [d]; simp only [hzE, ↓reduceIte]; by_cases hi : (σ z).1 = 0 <;> simp [hi]
      exact hprod.trans_eq Finset.prod_const_one
    exact (mul_le_mul hE_part hG_part (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      (by positivity)).trans_eq (mul_one _)
  have hsub_nn : 0 ≤ Real.exp (τ * a * Cint) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (mul_nonneg hτ ha.1.le) hCint))
  exact (norm_mul_le _ _).trans (mul_le_mul h1
    ((norm_localEmbed_le Finset.sdiff_subset _).trans h2_norm) (norm_nonneg _)
    (pow_nonneg hsub_nn _))

/-- Predicate asserting that no excited-site cell `(m, z)` lies inside an interaction cell ball
`B_R(x)` at the same time slice `m`. -/
def isNonOverlappingExcited {D : ℕ} (Λ : Finset (Fin D → ℤ)) (R M : ℕ)
    (C : Finset (SpaceTimeCell Λ M)) : Prop :=
  ∀ (m : Fin M) (z : Λ), Sum.inr (m, z) ∈ C →
    ∀ x : Λ, Sum.inl (m, x) ∈ C → z ∉ graphBall (latticeInducedGraph Λ) (R : ℝ) x

theorem isNonOverlappingExcited_def {D : ℕ} (Λ : Finset (Fin D → ℤ)) (R M : ℕ)
    (C : Finset (SpaceTimeCell Λ M)) :
    isNonOverlappingExcited Λ R M C ↔
      ∀ (m : Fin M) (z : Λ), Sum.inr (m, z) ∈ C →
        ∀ x : Λ, Sum.inl (m, x) ∈ C → z ∉ graphBall (latticeInducedGraph Λ) (R : ℝ) x := by
  unfold isNonOverlappingExcited; rfl

instance instDecidableIsNonOverlappingExcited {D : ℕ} (Λ : Finset (Fin D → ℤ)) (R M : ℕ) :
    DecidablePred (isNonOverlappingExcited Λ R M) :=
  Classical.decPred _

/-- Finite set of connected, nonempty, non-overlapping space-time polymers supported inside `Y`. -/
def Polymers {D : ℕ} (Λ : Finset (Fin D → ℤ)) (R M : ℕ) (Y : Finset Λ) :
    Finset (Finset (SpaceTimeCell Λ M)) :=
  @Finset.filter (Finset (SpaceTimeCell Λ M))
    (fun γ => γ.Nonempty ∧
      ((SimpleGraph.fromRel (cellIncompat Λ R M)).induce (γ : Set _)).Connected ∧
      isNonOverlappingExcited Λ R M γ)
    (Classical.decPred _) (validCells Λ R M Y).powerset

@[simp] theorem mem_Polymers_iff {D : ℕ} (Λ : Finset (Fin D → ℤ)) (R M : ℕ) (Y : Finset Λ)
    (γ : Finset (SpaceTimeCell Λ M)) :
    γ ∈ Polymers Λ R M Y ↔
      γ ⊆ validCells Λ R M Y ∧ γ.Nonempty ∧
        ((SimpleGraph.fromRel (cellIncompat Λ R M)).induce (γ : Set _)).Connected ∧
        isNonOverlappingExcited Λ R M γ := by
  unfold Polymers
  rw [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_powerset]

/-- Pairwise compatible subsets of `Polymers Λ R M Y`. -/
def compatPolymerSets {D : ℕ} (Λ : Finset (Fin D → ℤ)) (R M : ℕ) (Y : Finset Λ) :
    Finset (Finset (Finset (SpaceTimeCell Λ M))) :=
  (Polymers Λ R M Y).powerset.filter fun Γ =>
    ∀ p ∈ Γ.offDiag, ¬ polymerIncompat Λ R M p.1 p.2

@[simp] theorem mem_compatPolymerSets_iff {D : ℕ} (Λ : Finset (Fin D → ℤ)) (R M : ℕ)
    (Y : Finset Λ) (Γ : Finset (Finset (SpaceTimeCell Λ M))) :
    Γ ∈ compatPolymerSets Λ R M Y ↔
      Γ ⊆ Polymers Λ R M Y ∧ ∀ p ∈ Γ.offDiag, ¬ polymerIncompat Λ R M p.1 p.2 := by
  unfold compatPolymerSets
  rw [Finset.mem_filter, Finset.mem_powerset]

/-- Interaction cluster centers in `C` at time slice `m`. -/
def sliceU {D : ℕ} (Λ : Finset (Fin D → ℤ)) (R : ℕ) {M : ℕ}
    (Y : Finset Λ) (C : Finset (SpaceTimeCell Λ M)) (m : Fin M) : Finset Λ :=
  @Finset.filter Λ (fun x => Sum.inl (m, x) ∈ C) (Classical.decPred _) (bulkSites Λ R Y)

@[simp] theorem mem_sliceU_iff {D : ℕ} (Λ : Finset (Fin D → ℤ)) (R : ℕ) {M : ℕ}
    (Y : Finset Λ) (C : Finset (SpaceTimeCell Λ M)) (m : Fin M) (x : Λ) :
    x ∈ sliceU Λ R Y C m ↔ x ∈ bulkSites Λ R Y ∧ Sum.inl (m, x) ∈ C := by
  unfold sliceU; exact @Finset.mem_filter _ _ (Classical.decPred _) _ _

/-- Excited sites in `C` at time slice `m` outside the interaction balls of `sliceU`. -/
def sliceE {D : ℕ} (Λ : Finset (Fin D → ℤ)) (R : ℕ) {M : ℕ}
    (Y : Finset Λ) (C : Finset (SpaceTimeCell Λ M)) (m : Fin M) : Finset Λ :=
  @Finset.filter Λ (fun z => Sum.inr (m, z) ∈ C) (Classical.decPred _)
    (Y \ bulkSupp Λ R (sliceU Λ R Y C m))

@[simp] theorem mem_sliceE_iff {D : ℕ} (Λ : Finset (Fin D → ℤ)) (R : ℕ) {M : ℕ}
    (Y : Finset Λ) (C : Finset (SpaceTimeCell Λ M)) (m : Fin M) (z : Λ) :
    z ∈ sliceE Λ R Y C m ↔ z ∈ Y \ bulkSupp Λ R (sliceU Λ R Y C m) ∧ Sum.inr (m, z) ∈ C := by
  unfold sliceE; exact @Finset.mem_filter _ _ (Classical.decPred _) _ _

/-- Local multi-slice operator associated to a single polymer `γ` on `polymerSupp Λ R γ`. -/
def polymerOp {D q R : ℕ} {Cint a : ℝ} {Λ : Finset (Fin D → ℤ)}
    (sys : WeaklyInteractingSystem D q R Cint a Λ) {M : ℕ} (τ : ℝ)
    (γ : Finset (SpaceTimeCell Λ M)) : LocalAlg (Fin q) (polymerSupp Λ R γ) :=
  sliceProd M fun m =>
    sliceTerm sys (polymerSupp Λ R γ) τ
      (sliceU Λ R (polymerSupp Λ R γ) γ m)
      (sliceE Λ R (polymerSupp Λ R γ) γ m)

theorem polymerOp_def {D q R : ℕ} {Cint a : ℝ} {Λ : Finset (Fin D → ℤ)}
    (sys : WeaklyInteractingSystem D q R Cint a Λ) {M : ℕ} (τ : ℝ)
    (γ : Finset (SpaceTimeCell Λ M)) :
    polymerOp sys τ γ =
      sliceProd M fun m =>
        sliceTerm sys (polymerSupp Λ R γ) τ
          (sliceU Λ R (polymerSupp Λ R γ) γ m)
          (sliceE Λ R (polymerSupp Λ R γ) γ m) := by
  unfold polymerOp; rfl

/-- Complex polymer weight `w(γ) = \mathrm{tr}(polymerOp sys τ γ)`. -/
def polymerWeight {D q R : ℕ} {Cint a : ℝ} {Λ : Finset (Fin D → ℤ)}
    (sys : WeaklyInteractingSystem D q R Cint a Λ) {M : ℕ} (τ : ℝ)
    (γ : Finset (SpaceTimeCell Λ M)) : ℂ :=
  (polymerOp sys τ γ).trace

theorem polymerWeight_def {D q R : ℕ} {Cint a : ℝ} {Λ : Finset (Fin D → ℤ)}
    (sys : WeaklyInteractingSystem D q R Cint a Λ) {M : ℕ} (τ : ℝ)
    (γ : Finset (SpaceTimeCell Λ M)) :
    polymerWeight sys τ γ = (polymerOp sys τ γ).trace := by
  unfold polymerWeight; rfl

/-- Observable-insertion polymer kernel `K_A(Γ_X)` on `X ∪ ⋃_{γ ∈ Γ_X} supp(γ)`. -/
def polymerKernel {D q R : ℕ} {Cint a : ℝ} {Λ : Finset (Fin D → ℤ)}
    (sys : WeaklyInteractingSystem D q R Cint a Λ) {M : ℕ} (τ : ℝ)
    {X : Finset Λ} (A : LocalAlg (Fin q) X)
    (Γ_X : Finset (Finset (SpaceTimeCell Λ M))) : ℂ :=
  let X_star := X ∪ Γ_X.biUnion (polymerSupp Λ R)
  let C_X := Γ_X.biUnion id
  (sliceProd M (fun m =>
      sliceTerm sys X_star τ (sliceU Λ R X_star C_X m) (sliceE Λ R X_star C_X m)) *
    localEmbed Finset.subset_union_left A).trace

theorem polymerKernel_def {D q R : ℕ} {Cint a : ℝ} {Λ : Finset (Fin D → ℤ)}
    (sys : WeaklyInteractingSystem D q R Cint a Λ) {M : ℕ} (τ : ℝ)
    {X : Finset Λ} (A : LocalAlg (Fin q) X)
    (Γ_X : Finset (Finset (SpaceTimeCell Λ M))) :
    polymerKernel sys τ A Γ_X =
      (sliceProd M (fun m =>
          sliceTerm sys (X ∪ Γ_X.biUnion (polymerSupp Λ R)) τ
            (sliceU Λ R (X ∪ Γ_X.biUnion (polymerSupp Λ R)) (Γ_X.biUnion id) m)
            (sliceE Λ R (X ∪ Γ_X.biUnion (polymerSupp Λ R)) (Γ_X.biUnion id) m)) *
        localEmbed Finset.subset_union_left A).trace := by
  unfold polymerKernel; rfl

/-- A polymer `γ ∈ Polymers Λ R M Finset.univ` lies in `Polymers Λ R M Y` iff
`polymerSupp Λ R γ ⊆ Y`. -/
theorem mem_polymers_sub_iff {D : ℕ} (Λ : Finset (Fin D → ℤ)) (R M : ℕ)
    {Y : Finset Λ} {γ : Finset (SpaceTimeCell Λ M)}
    (hγ : γ ∈ Polymers Λ R M Finset.univ) :
    γ ∈ Polymers Λ R M Y ↔ polymerSupp Λ R γ ⊆ Y := by
  rw [mem_Polymers_iff] at hγ ⊢
  refine ⟨fun h => Finset.biUnion_subset.mpr fun c hc => ?_, fun hsub => ⟨fun c hc => ?_, hγ.2⟩⟩
  · have hcv := h.1 hc
    rw [validCells_def] at hcv
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product,
      Finset.mem_univ, true_and] at hcv
    rcases hcv with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · exact ((mem_bulkSites_iff Λ R Y p.2).mp hp).2.2
    · exact Finset.singleton_subset_iff.mpr hp
  · have hcv := hγ.1 hc
    have hcs : cellSupp Λ R c ⊆ Y := (Finset.subset_biUnion_of_mem _ hc).trans hsub
    rw [validCells_def] at hcv ⊢
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product,
      Finset.mem_univ, true_and] at hcv ⊢
    rcases hcv with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · refine Or.inl ⟨p, (mem_bulkSites_iff Λ R Y p.2).mpr ⟨?_,
      ((mem_bulkSites_iff _ _ _ _).mp hp).2.1,
        hcs⟩, rfl⟩
      exact hcs (self_mem_graphBall (latticeInducedGraph Λ) (Nat.cast_nonneg R) p.2)
    · exact Or.inr ⟨p, Finset.singleton_subset_iff.mp hcs, rfl⟩

/-- Reconstruction of a non-overlapping valid cell set `C` from its time-slice projections
`sliceU` and `sliceE`. -/
theorem cells_eq_biUnion_slice {D : ℕ} (Λ : Finset (Fin D → ℤ)) (R M : ℕ)
    {Y : Finset Λ} {C : Finset (SpaceTimeCell Λ M)}
    (hC : C ⊆ validCells Λ R M Y) (hno : isNonOverlappingExcited Λ R M C) :
    C = Finset.univ.biUnion fun m : Fin M =>
      (sliceU Λ R Y C m).image (fun x => Sum.inl (m, x)) ∪
        (sliceE Λ R Y C m).image (fun z => Sum.inr (m, z)) := by
  ext c
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union,
    Finset.mem_image, mem_sliceU_iff, mem_sliceE_iff]
  refine ⟨fun hc => ?_, ?_⟩
  · have hcv := hC hc
    rw [validCells_def] at hcv
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product,
      Finset.mem_univ, true_and] at hcv
    rcases hcv with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · exact ⟨p.1, Or.inl ⟨p.2, ⟨hp, hc⟩, rfl⟩⟩
    · refine ⟨p.1, Or.inr ⟨p.2, ⟨Finset.mem_sdiff.mpr ⟨hp, fun hsupp => ?_⟩, hc⟩, rfl⟩⟩
      rcases Finset.mem_biUnion.mp hsupp with ⟨x, hx, hbx⟩
      exact hno p.1 p.2 hc x ((mem_sliceU_iff Λ R Y C p.1 x).mp hx).2 hbx
  · rintro ⟨m, ⟨x, ⟨_, h⟩, rfl⟩ | ⟨z, ⟨_, h⟩, rfl⟩⟩ <;> exact h

private lemma norm_sliceProd_sliceTerm_le {D q R : ℕ} {Cint a : ℝ}
    (hq : 2 ≤ q) (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hCint : 0 ≤ Cint)
    {Λ : Finset (Fin D → ℤ)} (sys : WeaklyInteractingSystem D q R Cint a Λ)
    {M : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) (Z : Finset Λ)
    {C : Finset (SpaceTimeCell Λ M)} (hC : C ⊆ validCells Λ R M Z)
    (hno : isNonOverlappingExcited Λ R M C) :
    ‖sliceProd M fun m => sliceTerm sys Z τ (sliceU Λ R Z C m) (sliceE Λ R Z C m)‖ ≤
      (max (Real.exp (τ * a * Cint) - 1) (Real.exp (-τ))) ^ C.card := by
  let w_max := max (Real.exp (τ * a * Cint) - 1) (Real.exp (-τ))
  have hcard_eq : ∑ m : Fin M, ((sliceU Λ R Z C m).card + (sliceE Λ R Z C m).card) = C.card := by
    conv_rhs => rw [cells_eq_biUnion_slice Λ R M hC hno]
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.card_union_of_disjoint]
      · rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj (Sum.inl.inj h)).2),
          Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj (Sum.inr.inj h)).2)]
      · rw [Finset.disjoint_left]; intro _ h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
    · intro m₁ _ m₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro _ h1 h2
      simp only [Finset.mem_union, Finset.mem_image] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rcases h2 with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;>
        cases h <;> exact hne rfl
  have hstep1 : (∏ m : Fin M, ‖sliceTerm sys Z τ (sliceU Λ R Z C m) (sliceE Λ R Z C m)‖) ≤
      ∏ m : Fin M, (Real.exp (τ * a * Cint) - 1) ^ (sliceU Λ R Z C m).card *
        (Real.exp (-τ)) ^ (sliceE Λ R Z C m).card := by
    gcongr with m _
    exact norm_sliceTerm_le hq ha hCint sys Z hτ
      (fun x hx => ((mem_sliceU_iff Λ R Z C m x).mp hx).1)
      (fun z hz => ((mem_sliceE_iff Λ R Z C m z).mp hz).1)
  have hstep2 : (∏ m : Fin M, (Real.exp (τ * a * Cint) - 1) ^ (sliceU Λ R Z C m).card *
        (Real.exp (-τ)) ^ (sliceE Λ R Z C m).card) ≤
      ∏ m : Fin M, w_max ^ ((sliceU Λ R Z C m).card + (sliceE Λ R Z C m).card) := by
    have hexp_ge1 : (1 : ℝ) ≤ Real.exp (τ * a * Cint) :=
      Real.one_le_exp (mul_nonneg (mul_nonneg hτ ha.1.le) hCint)
    have hsub_nn : 0 ≤ Real.exp (τ * a * Cint) - 1 := sub_nonneg.mpr hexp_ge1
    gcongr with m _
    rw [pow_add]
    exact mul_le_mul (pow_le_pow_left₀ hsub_nn (le_max_left _ _) _)
      (pow_le_pow_left₀ (Real.exp_pos _).le (le_max_right _ _) _) (by positivity) (by positivity)
  calc ‖sliceProd M fun m => sliceTerm sys Z τ (sliceU Λ R Z C m) (sliceE Λ R Z C m)‖
      ≤ ∏ m : Fin M, ‖sliceTerm sys Z τ (sliceU Λ R Z C m) (sliceE Λ R Z C m)‖ :=
        norm_sliceProd_le M _
    _ ≤ ∏ m : Fin M,
          (Real.exp (τ * a * Cint) - 1) ^ (sliceU Λ R Z C m).card *
            (Real.exp (-τ)) ^ (sliceE Λ R Z C m).card := hstep1
    _ ≤ ∏ m : Fin M, w_max ^ ((sliceU Λ R Z C m).card + (sliceE Λ R Z C m).card) := hstep2
    _ = w_max ^ C.card := by rw [Finset.prod_pow_eq_pow_sum, hcard_eq]

/-- Exponential upper bound on the complex polymer weight `‖polymerWeight sys τ γ‖`. -/
theorem norm_polymerWeight_le {D q R : ℕ} {Cint a : ℝ}
    (hD : 1 ≤ D) (hq : 2 ≤ q) (hR : 1 ≤ R) (hCint : 0 ≤ Cint)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    {Λ : Finset (Fin D → ℤ)}
    (hΛ : IsConnectedSubgraph (SimpleGraph.intLatticeGraph D) Λ)
    (sys : WeaklyInteractingSystem D q R Cint a Λ) {M : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {γ : Finset (SpaceTimeCell Λ M)} (hγ : γ ∈ Polymers Λ R M Finset.univ) :
    ‖polymerWeight sys τ γ‖ ≤
      ((q : ℝ) ^ cellVolBound D R * max (Real.exp (τ * a * Cint) - 1) (Real.exp (-τ))) ^
        γ.card := by
  let Sγ := polymerSupp Λ R γ
  have hγ_Sγ : γ ⊆ validCells Λ R M Sγ :=
    ((mem_Polymers_iff Λ R M Sγ γ).mp ((mem_polymers_sub_iff Λ R M hγ).mpr Subset.rfl)).1
  have hcard_Sγ : Sγ.card ≤ cellVolBound D R * γ.card :=
    Finset.card_biUnion_le.trans
      ((Finset.sum_le_sum fun c _ => card_cellSupp_le hD hR hΛ c).trans_eq
        (by rw [Finset.sum_const, smul_eq_mul, mul_comm]))
  have hdim_le : (Fintype.card (↥Sγ → Fin q) : ℝ) ≤ ((q : ℝ) ^ cellVolBound D R) ^ γ.card := by
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, Nat.cast_pow, ← pow_mul]
    exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ q)) hcard_Sγ
  calc ‖polymerWeight sys τ γ‖
      ≤ (Fintype.card (↥Sγ → Fin q) : ℝ) * ‖polymerOp sys τ γ‖ := norm_matrix_trace_le _
    _ ≤ ((q : ℝ) ^ cellVolBound D R) ^ γ.card *
          (max (Real.exp (τ * a * Cint) - 1) (Real.exp (-τ))) ^ γ.card :=
        mul_le_mul hdim_le (norm_sliceProd_sliceTerm_le hq ha hCint sys hτ Sγ hγ_Sγ
          ((mem_Polymers_iff Λ R M Finset.univ γ).mp hγ).2.2.2) (norm_nonneg _) (by positivity)
    _ = ((q : ℝ) ^ cellVolBound D R * max (Real.exp (τ * a * Cint) - 1) (Real.exp (-τ))) ^
          γ.card := (mul_pow _ _ _).symm

/-- Exponential upper bound on the observable-insertion polymer kernel
`‖polymerKernel sys τ A Γ_X‖`. -/
theorem norm_polymerKernel_le {D q R : ℕ} {Cint a : ℝ}
    (hD : 1 ≤ D) (hq : 2 ≤ q) (hR : 1 ≤ R) (hCint : 0 ≤ Cint)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    {Λ : Finset (Fin D → ℤ)}
    (hΛ : IsConnectedSubgraph (SimpleGraph.intLatticeGraph D) Λ)
    (sys : WeaklyInteractingSystem D q R Cint a Λ) {M : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {X : Finset Λ} (A : LocalAlg (Fin q) X)
    {Γ_X : Finset (Finset (SpaceTimeCell Λ M))}
    (hΓ_X : Γ_X ⊆ Polymers Λ R M Finset.univ)
    (hcompat : ∀ p ∈ Γ_X.offDiag, ¬ polymerIncompat Λ R M p.1 p.2) :
    ‖polymerKernel sys τ A Γ_X‖ ≤
      ‖A‖ * (q : ℝ) ^ X.card *
        ∏ γ ∈ Γ_X,
          ((q : ℝ) ^ cellVolBound D R * max (Real.exp (τ * a * Cint) - 1) (Real.exp (-τ))) ^
            γ.card := by
  let X_star := X ∪ Γ_X.biUnion (polymerSupp Λ R)
  let C_X := Γ_X.biUnion id
  let w_max := max (Real.exp (τ * a * Cint) - 1) (Real.exp (-τ))
  have hCX_sub : C_X ⊆ validCells Λ R M X_star := by
    intro c hc; rcases Finset.mem_biUnion.mp hc with ⟨γ, hγ, hcγ⟩
    have hsupp_sub : polymerSupp Λ R γ ⊆ X_star :=
      (Finset.subset_biUnion_of_mem (polymerSupp Λ R) hγ).trans Finset.subset_union_right
    have hmem : γ ∈ Polymers Λ R M X_star := (mem_polymers_sub_iff Λ R M (hΓ_X hγ)).mpr hsupp_sub
    exact ((mem_Polymers_iff Λ R M X_star γ).mp hmem).1 hcγ
  have hCX_no : isNonOverlappingExcited Λ R M C_X := by
    intro m z hz x hx hbx
    rcases Finset.mem_biUnion.mp hz with ⟨γ₁, hγ₁, hz₁⟩
    rcases Finset.mem_biUnion.mp hx with ⟨γ₂, hγ₂, hx₂⟩
    by_cases heq : γ₁ = γ₂
    · subst heq
      exact ((mem_Polymers_iff Λ R M Finset.univ γ₁).mp (hΓ_X hγ₁)).2.2.2 m z hz₁ x hx₂ hbx
    · exact hcompat (γ₁, γ₂) (Finset.mem_offDiag.mpr ⟨hγ₁, hγ₂, heq⟩)
        ⟨Sum.inr (m, z), hz₁, Sum.inl (m, x), hx₂,
          Finset.not_disjoint_iff.mpr ⟨z, Finset.mem_singleton_self z, hbx⟩, Or.inl rfl⟩
  have hCX_card : C_X.card = ∑ γ ∈ Γ_X, γ.card :=
    Finset.card_biUnion fun γ₁ hγ₁ γ₂ hγ₂ hne => Finset.disjoint_left.mpr fun c hc₁ hc₂ =>
      hcompat (γ₁, γ₂) (Finset.mem_offDiag.mpr ⟨hγ₁, hγ₂, hne⟩)
        ⟨c, hc₁, c, hc₂, let ⟨u, hu⟩ := cellSupp_nonempty Λ R c
          Finset.not_disjoint_iff.mpr ⟨u, hu, hu⟩, Or.inl rfl⟩
  have hXstar_card : X_star.card ≤ X.card + ∑ γ ∈ Γ_X, cellVolBound D R * γ.card := by
    have hbiU : (Γ_X.biUnion (polymerSupp Λ R)).card ≤ ∑ γ ∈ Γ_X, cellVolBound D R * γ.card :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun γ _ =>
        Finset.card_biUnion_le.trans
          ((Finset.sum_le_sum fun c _ => card_cellSupp_le hD hR hΛ c).trans_eq
            (by rw [Finset.sum_const, smul_eq_mul, mul_comm])))
    exact (Finset.card_union_le _ _).trans (by gcongr)
  have hdim_le : (Fintype.card (↥X_star → Fin q) : ℝ) ≤
      (q : ℝ) ^ X.card * ∏ γ ∈ Γ_X, ((q : ℝ) ^ cellVolBound D R) ^ γ.card := by
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, Nat.cast_pow]
    have hpow : (q : ℝ) ^ X_star.card ≤
        (q : ℝ) ^ (X.card + ∑ γ ∈ Γ_X, cellVolBound D R * γ.card) :=
      pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ q)) hXstar_card
    rw [pow_add, ← Finset.prod_pow_eq_pow_sum] at hpow
    exact hpow.trans_eq (congrArg _ (Finset.prod_congr rfl fun γ _ => pow_mul (q : ℝ) _ _))
  rw [polymerKernel_def]
  calc ‖(sliceProd M (fun m =>
          sliceTerm sys X_star τ (sliceU Λ R X_star C_X m) (sliceE Λ R X_star C_X m)) *
        localEmbed Finset.subset_union_left A).trace‖
      ≤ ((q : ℝ) ^ X.card * ∏ γ ∈ Γ_X, ((q : ℝ) ^ cellVolBound D R) ^ γ.card) *
          (w_max ^ C_X.card * ‖A‖) :=
        (norm_matrix_trace_le _).trans (mul_le_mul hdim_le ((norm_mul_le _ _).trans
          (mul_le_mul (norm_sliceProd_sliceTerm_le hq ha hCint sys hτ X_star hCX_sub hCX_no)
            (norm_localEmbed_le Finset.subset_union_left A) (norm_nonneg _) (by positivity)))
          (norm_nonneg _) (by positivity))
    _ = ‖A‖ * (q : ℝ) ^ X.card *
          ∏ γ ∈ Γ_X, ((q : ℝ) ^ cellVolBound D R * w_max) ^ γ.card := by
        rw [hCX_card, ← Finset.prod_pow_eq_pow_sum]
        have hprod : (∏ γ ∈ Γ_X, ((q : ℝ) ^ cellVolBound D R) ^ γ.card) *
            (∏ γ ∈ Γ_X, w_max ^ γ.card) =
            ∏ γ ∈ Γ_X, ((q : ℝ) ^ cellVolBound D R * w_max) ^ γ.card := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun γ _ =>
            (mul_pow ((q : ℝ) ^ cellVolBound D R) w_max γ.card).symm
        calc ((q : ℝ) ^ X.card * ∏ γ ∈ Γ_X, ((q : ℝ) ^ cellVolBound D R) ^ γ.card) *
              ((∏ γ ∈ Γ_X, w_max ^ γ.card) * ‖A‖)
            = ‖A‖ * (q : ℝ) ^ X.card *
                ((∏ γ ∈ Γ_X, ((q : ℝ) ^ cellVolBound D R) ^ γ.card) *
                  (∏ γ ∈ Γ_X, w_max ^ γ.card)) := by ring
          _ = ‖A‖ * (q : ℝ) ^ X.card *
                ∏ γ ∈ Γ_X, ((q : ℝ) ^ cellVolBound D R * w_max) ^ γ.card := by rw [hprod]

/-- Time-slicing identity `e^{-\beta K} = \prod_{m=0}^{M-1} e^{-(\beta/M) K}` for `M > 0`. -/
theorem exp_neg_smul_eq_sliceProd {D q : ℕ} {Λ : Finset (Fin D → ℤ)}
    (Y : Finset Λ) (K : LocalAlg (Fin q) Y) {M : ℕ} (hM : 0 < M) (β : ℝ) :
    NormedSpace.exp ((-β : ℂ) • K) =
      sliceProd M (fun _ => NormedSpace.exp ((-(β / (M : ℝ)) : ℂ) • K)) := by
  rw [sliceProd_const]
  let A : LocalAlg (Fin q) Y := (-(β / (M : ℝ)) : ℂ) • K
  have hpow : ∀ n : ℕ, (NormedSpace.exp A) ^ n = NormedSpace.exp ((n : ℕ) • A) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, succ_nsmul,
        NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) ((Commute.refl A).smul_left n)
          (by simp [expSeries_radius_eq_top]) (by simp [expSeries_radius_eq_top])]
  rw [hpow M]; congr 1
  rw [← Nat.cast_smul_eq_nsmul ℂ M A]; dsimp only [A]; rw [smul_smul]; congr 1
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  push_cast; field_simp [hM0]

/-- Expansion of the `M`-slice imaginary-time propagator as a sum over non-overlapping space-time
cell configurations `C`. -/
theorem sliceProd_exp_eq_sum_cells {D q R : ℕ} {Cint a : ℝ} {Λ : Finset (Fin D → ℤ)}
    (sys : WeaklyInteractingSystem D q R Cint a Λ) (hq : 2 ≤ q) (Y : Finset Λ)
    (M : ℕ) (τ : ℝ) :
    sliceProd M (fun _ => NormedSpace.exp ((-τ : ℂ) • sys.interaction.localHamiltonian Y)) =
      ∑ C ∈ (validCells Λ R M Y).powerset.filter (isNonOverlappingExcited Λ R M),
        sliceProd M (fun m => sliceTerm sys Y τ (sliceU Λ R Y C m) (sliceE Λ R Y C m)) := by
  have h1 : NormedSpace.exp ((-τ : ℂ) • sys.interaction.localHamiltonian Y) =
      ∑ p ∈ (bulkSites Λ R Y).powerset.sigma (fun U => (Y \ bulkSupp Λ R U).powerset),
        sliceTerm sys Y τ p.1 p.2 := by
    rw [exp_neg_smul_localHam_eq_slice_sum sys hq Y τ, Finset.sum_sigma']
  simp_rw [h1]; rw [sliceProd_sum]
  refine Finset.sum_bij (fun f _ => Finset.univ.biUnion fun m : Fin M =>
      (f m).1.image (fun x => Sum.inl (m, x)) ∪ (f m).2.image (fun z => Sum.inr (m, z)))
    ?_ ?_ ?_ ?_
  · intro f hf; rw [Fintype.mem_piFinset] at hf
    simp only [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun c hc => ?_, fun m z hz x hx hbx => ?_⟩
    · rcases Finset.mem_biUnion.mp hc with ⟨m, _, hm⟩
      have hfm := Finset.mem_sigma.mp (hf m)
      rw [validCells_def]
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product,
        Finset.mem_univ, true_and] at hm ⊢
      rcases hm with ⟨x, hx, rfl⟩ | ⟨z, hz, rfl⟩
      · exact Or.inl ⟨(m, x), Finset.mem_powerset.mp hfm.1 hx, rfl⟩
      · exact Or.inr ⟨(m, z), (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hfm.2 hz)).1, rfl⟩
    · rcases Finset.mem_biUnion.mp hz with ⟨_, _, hm₁⟩
      rcases Finset.mem_biUnion.mp hx with ⟨_, _, hm₂⟩
      simp only [Finset.mem_union, Finset.mem_image] at hm₁ hm₂
      have hz' : z ∈ (f m).2 := by
        rcases hm₁ with ⟨_, _, h⟩ | ⟨_, hz', h⟩ <;> cases h; exact hz'
      have hx' : x ∈ (f m).1 := by
        rcases hm₂ with ⟨_, hx', h⟩ | ⟨_, _, h⟩ <;> cases h; exact hx'
      exact (Finset.mem_sdiff.mp (Finset.mem_powerset.mp
        (Finset.mem_sigma.mp (hf m)).2 hz')).2 (Finset.mem_biUnion.mpr ⟨x, hx', hbx⟩)
  · intro f₁ hf₁ f₂ hf₂ heq; rw [Fintype.mem_piFinset] at hf₁ hf₂; funext m
    have hU : (f₁ m).1 = (f₂ m).1 := by
      ext x
      have h1' : Sum.inl (m, x) ∈ (Finset.univ.biUnion fun m' : Fin M =>
          (f₁ m').1.image (fun x' => Sum.inl (m', x')) ∪
            (f₁ m').2.image (fun z' => Sum.inr (m', z'))) ↔ x ∈ (f₁ m).1 := by
        simp [Finset.mem_biUnion]
      have h2' : Sum.inl (m, x) ∈ (Finset.univ.biUnion fun m' : Fin M =>
          (f₂ m').1.image (fun x' => Sum.inl (m', x')) ∪
            (f₂ m').2.image (fun z' => Sum.inr (m', z'))) ↔ x ∈ (f₂ m).1 := by
        simp [Finset.mem_biUnion]
      rw [← h1', heq, h2']
    have hE : (f₁ m).2 = (f₂ m).2 := by
      ext z
      have h1' : Sum.inr (m, z) ∈ (Finset.univ.biUnion fun m' : Fin M =>
          (f₁ m').1.image (fun x' => Sum.inl (m', x')) ∪
            (f₁ m').2.image (fun z' => Sum.inr (m', z'))) ↔ z ∈ (f₁ m).2 := by
        simp [Finset.mem_biUnion]
      have h2' : Sum.inr (m, z) ∈ (Finset.univ.biUnion fun m' : Fin M =>
          (f₂ m').1.image (fun x' => Sum.inl (m', x')) ∪
            (f₂ m').2.image (fun z' => Sum.inr (m', z'))) ↔ z ∈ (f₂ m).2 := by
        simp [Finset.mem_biUnion]
      rw [← h1', heq, h2']
    exact Sigma.ext hU (heq_of_eq hE)
  · intro C hC; rcases Finset.mem_filter.mp hC with ⟨hCsub, hno⟩
    exact ⟨fun m => ⟨sliceU Λ R Y C m, sliceE Λ R Y C m⟩,
      Fintype.mem_piFinset.mpr fun m => Finset.mem_sigma.mpr
        ⟨Finset.mem_powerset.mpr (fun x hx => ((mem_sliceU_iff Λ R Y C m x).mp hx).1),
         Finset.mem_powerset.mpr (fun z hz => ((mem_sliceE_iff Λ R Y C m z).mp hz).1)⟩,
      (cells_eq_biUnion_slice Λ R M (Finset.mem_powerset.mp hCsub) hno).symm⟩
  · intro f hf; rw [Fintype.mem_piFinset] at hf; congr 1; funext m
    have hfm := Finset.mem_sigma.mp (hf m)
    have hU : sliceU Λ R Y (Finset.univ.biUnion fun m' : Fin M =>
        (f m').1.image (fun x => Sum.inl (m', x)) ∪
          (f m').2.image (fun z => Sum.inr (m', z))) m = (f m).1 := by
      ext x; rw [mem_sliceU_iff]
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
      exact ⟨fun ⟨_, _, h⟩ => by rcases h with ⟨_, hx, h'⟩ | ⟨_, _, h'⟩ <;> cases h'; exact hx,
        fun hx => ⟨Finset.mem_powerset.mp hfm.1 hx, m, Or.inl ⟨x, hx, rfl⟩⟩⟩
    have hE : sliceE Λ R Y (Finset.univ.biUnion fun m' : Fin M =>
        (f m').1.image (fun x => Sum.inl (m', x)) ∪
          (f m').2.image (fun z => Sum.inr (m', z))) m = (f m).2 := by
      ext z; rw [mem_sliceE_iff, hU]
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
      exact ⟨fun ⟨_, _, h⟩ => by rcases h with ⟨_, _, h'⟩ | ⟨_, hz, h'⟩ <;> cases h'; exact hz,
        fun hz => ⟨Finset.mem_powerset.mp hfm.2 hz, m, Or.inr ⟨z, hz, rfl⟩⟩⟩
    rw [hU, hE]

/-- Bijection between non-overlapping space-time cell configurations `C` and pairwise compatible
collections `Γ ∈ compatPolymerSets Λ R M Y` via connected-component decomposition. -/
theorem sum_cells_eq_sum_compat_polymers {D : ℕ} (Λ : Finset (Fin D → ℤ)) (R M : ℕ)
    (Y : Finset Λ) (F : Finset (SpaceTimeCell Λ M) → ℂ) :
    (∑ C ∈ (validCells Λ R M Y).powerset.filter (isNonOverlappingExcited Λ R M), F C) =
      ∑ Γ ∈ compatPolymerSets Λ R M Y, F (Γ.biUnion id) := by
  let G_cell := SimpleGraph.fromRel (cellIncompat Λ R M)
  have hcomp_uniq : ∀ {Γ₁ Γ₂ : Finset (Finset (SpaceTimeCell Λ M))},
      Γ₁ ⊆ Polymers Λ R M Y → (∀ p ∈ Γ₁.offDiag, ¬ polymerIncompat Λ R M p.1 p.2) →
      Γ₂ ⊆ Polymers Λ R M Y → (∀ p ∈ Γ₂.offDiag, ¬ polymerIncompat Λ R M p.1 p.2) →
      Γ₁.biUnion id = Γ₂.biUnion id → Γ₁ ⊆ Γ₂ := by
    intro Γ₁ Γ₂ h₁sub h₁comp h₂sub h₂comp heq γ hγ
    obtain ⟨_, ⟨c₀, hc₀⟩, hγ_conn, _⟩ := (mem_Polymers_iff Λ R M Y γ).mp (h₁sub hγ)
    rcases Finset.mem_biUnion.mp (heq ▸ Finset.mem_biUnion.mpr ⟨γ, hγ, hc₀⟩) with ⟨γ', hγ', hc₀'⟩
    have hstep : ∀ {A B : Finset (Finset (SpaceTimeCell Λ M))}
        (hBcomp : ∀ p ∈ B.offDiag, ¬ polymerIncompat Λ R M p.1 p.2)
        (heqAB : A.biUnion id = B.biUnion id)
        {η₁ η₂ : Finset (SpaceTimeCell Λ M)} (hη₁ : η₁ ∈ A) (hη₂ : η₂ ∈ B)
        (hconn₁ : (G_cell.induce (η₁ : Set _)).Connected) {d₀ : SpaceTimeCell Λ M}
        (hd₀₁ : d₀ ∈ η₁) (hd₀₂ : d₀ ∈ η₂), η₁ ⊆ η₂ := by
      intro A B hBcomp heqAB η₁ η₂ hη₁ hη₂ hconn₁ d₀ hd₀₁ hd₀₂ c hc
      obtain ⟨w⟩ := hconn₁ ⟨d₀, hd₀₁⟩ ⟨c, hc⟩
      have hw : ∀ {a b : (η₁ : Set _)} (p : (G_cell.induce (η₁ : Set _)).Walk a b),
          a.1 ∈ η₂ → b.1 ∈ η₂ := by
        intro a b p; induction p with
        | nil => exact id
        | @cons x y _ hadj p' ih =>
          intro hx₂
          rcases Finset.mem_biUnion.mp (heqAB ▸ Finset.mem_biUnion.mpr ⟨η₁, hη₁, y.2⟩) with
            ⟨η₃, hη₃, hy₃⟩
          have hinc : cellIncompat Λ R M x.1 y.1 := by
            rcases (SimpleGraph.fromRel_adj _ x.1 y.1).mp hadj with ⟨_, h | h⟩
            · exact h
            · exact (instSymmCellIncompat Λ R M).symm _ _ h
          have heq23 : η₂ = η₃ := by
            by_contra hne
            exact hBcomp (η₂, η₃) (Finset.mem_offDiag.mpr ⟨hη₂, hη₃, hne⟩)
              ⟨x.1, hx₂, y.1, hy₃, hinc⟩
          exact ih (heq23 ▸ hy₃)
      exact hw w hd₀₂
    have h12 : γ ⊆ γ' := hstep h₂comp heq hγ hγ' hγ_conn hc₀ hc₀'
    have h21 : γ' ⊆ γ := hstep h₁comp heq.symm hγ' hγ
      ((mem_Polymers_iff Λ R M Y γ').mp (h₂sub hγ')).2.2.1 hc₀' hc₀
    exact (Finset.Subset.antisymm h12 h21) ▸ hγ'
  refine (Finset.sum_bij (fun Γ _ => Γ.biUnion id) ?_ ?_ ?_ fun _ _ => rfl).symm
  · intro Γ hΓ; rcases (mem_compatPolymerSets_iff Λ R M Y Γ).mp hΓ with ⟨hΓsub, hΓcomp⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.biUnion_subset.mpr fun γ hγ =>
      ((mem_Polymers_iff Λ R M Y γ).mp (hΓsub hγ)).1), fun m z hz x hx hbx => ?_⟩
    rcases Finset.mem_biUnion.mp hz with ⟨γ₁, hγ₁, hz₁⟩
    rcases Finset.mem_biUnion.mp hx with ⟨γ₂, hγ₂, hx₂⟩
    by_cases heq : γ₁ = γ₂
    · subst heq
      exact ((mem_Polymers_iff Λ R M Y γ₁).mp (hΓsub hγ₁)).2.2.2 m z hz₁ x hx₂ hbx
    · exact hΓcomp (γ₁, γ₂) (Finset.mem_offDiag.mpr ⟨hγ₁, hγ₂, heq⟩)
        ⟨Sum.inr (m, z), hz₁, Sum.inl (m, x), hx₂,
          Finset.not_disjoint_iff.mpr ⟨z, Finset.mem_singleton_self z, hbx⟩, Or.inl rfl⟩
  · intro Γ₁ h₁ Γ₂ h₂ heq
    rcases (mem_compatPolymerSets_iff Λ R M Y Γ₁).mp h₁ with ⟨h1sub, h1comp⟩
    rcases (mem_compatPolymerSets_iff Λ R M Y Γ₂).mp h₂ with ⟨h2sub, h2comp⟩
    exact Finset.Subset.antisymm (hcomp_uniq h1sub h1comp h2sub h2comp heq)
      (hcomp_uniq h2sub h2comp h1sub h1comp heq.symm)
  · intro C hC; rcases Finset.mem_filter.mp hC with ⟨hCsub, hCno⟩
    classical
    have hC_valid : C ⊆ validCells Λ R M Y := Finset.mem_powerset.mp hCsub
    let H := G_cell.induce (C : Set (SpaceTimeCell Λ M))
    let comp (k : H.ConnectedComponent) : Finset (SpaceTimeCell Λ M) :=
      (C.attach.filter fun v => v ∈ k.supp).image Subtype.val
    let Γ : Finset (Finset (SpaceTimeCell Λ M)) := Finset.univ.image comp
    have hcomp_mem : ∀ k : H.ConnectedComponent, comp k ∈ Polymers Λ R M Y := fun k => by
      rcases k.exists_rep with ⟨w, hw⟩
      have hw_mem : w.1 ∈ comp k := Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr
        ⟨Finset.mem_attach _ _, (SimpleGraph.ConnectedComponent.mem_supp_iff k w).mpr hw⟩, rfl⟩
      have : Nonempty (comp k : Set (SpaceTimeCell Λ M)) := ⟨⟨w.1, hw_mem⟩⟩
      refine (mem_Polymers_iff Λ R M Y (comp k)).mpr ⟨fun c hc => ?_, ⟨w.1, hw_mem⟩, ?_,
        fun m z hz x hx hbx => ?_⟩
      · rcases Finset.mem_image.mp hc with ⟨v, _, rfl⟩; exact hC_valid v.2
      · refine ⟨fun a b => ?_⟩
        rcases Finset.mem_image.mp a.2 with ⟨a', ha', ha_eq⟩
        rcases Finset.mem_image.mp b.2 with ⟨b', hb', hb_eq⟩
        have ha_supp : a' ∈ k.supp := (Finset.mem_filter.mp ha').2
        have hb_supp : b' ∈ k.supp := (Finset.mem_filter.mp hb').2
        rcases (SimpleGraph.ConnectedComponent.eq.mp
          (((SimpleGraph.ConnectedComponent.mem_supp_iff k a').mp ha_supp).trans
            ((SimpleGraph.ConnectedComponent.mem_supp_iff k b').mp hb_supp).symm) :
          H.Reachable a' b') with ⟨p⟩
        have hwalk : ∀ {u v : C} (q : H.Walk u v) (hu : u ∈ k.supp)
            (hu' : u.1 ∈ comp k) (hv' : v.1 ∈ comp k),
            (G_cell.induce (comp k : Set _)).Reachable ⟨u.1, hu'⟩ ⟨v.1, hv'⟩ := by
          intro u v q; induction q with
          | nil => intro _ hu' hv'; exact SimpleGraph.Reachable.refl _
          | @cons u s v hadj q ih =>
            intro hu hu' hv'
            have hs : s ∈ k.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff k s).mpr
              ((SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable).trans
                ((SimpleGraph.ConnectedComponent.mem_supp_iff k u).mp hu))
            have hs' : s.1 ∈ comp k :=
              Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hs⟩, rfl⟩
            have hadj' : (G_cell.induce (comp k : Set _)).Adj ⟨u.1, hu'⟩ ⟨s.1, hs'⟩ := hadj
            exact hadj'.reachable.trans (ih hs hs' hv')
        simpa [ha_eq, hb_eq] using hwalk p ha_supp (ha_eq.symm ▸ a.2) (hb_eq.symm ▸ b.2)
      · rcases Finset.mem_image.mp hz with ⟨v₁, _, hz_eq⟩
        rcases Finset.mem_image.mp hx with ⟨v₂, _, hx_eq⟩
        exact hCno m z (hz_eq ▸ v₁.2) x (hx_eq ▸ v₂.2) hbx
    refine ⟨Γ, (mem_compatPolymerSets_iff Λ R M Y Γ).mpr ⟨fun γ hγ => ?_, fun p hp => ?_⟩, ?_⟩
    · rcases Finset.mem_image.mp hγ with ⟨k, _, rfl⟩; exact hcomp_mem k
    · rcases Finset.mem_offDiag.mp hp with ⟨h1, h2, hne⟩
      rcases Finset.mem_image.mp h1 with ⟨k₁, _, hk₁⟩
      rcases Finset.mem_image.mp h2 with ⟨k₂, _, hk₂⟩
      rw [← hk₁, ← hk₂] at hne ⊢
      rintro ⟨c₁, hc₁, c₂, hc₂, hinc⟩
      rcases Finset.mem_image.mp hc₁ with ⟨v₁, hv₁, rfl⟩
      rcases Finset.mem_image.mp hc₂ with ⟨v₂, hv₂, rfl⟩
      have hne_v : v₁ ≠ v₂ := fun e => by
        have hk_eq : k₁ = k₂ :=
          ((SimpleGraph.ConnectedComponent.mem_supp_iff k₁ v₁).mp
            (Finset.mem_filter.mp hv₁).2).symm.trans
            (e ▸ (SimpleGraph.ConnectedComponent.mem_supp_iff k₂ v₂).mp
              (Finset.mem_filter.mp hv₂).2)
        exact hne (hk_eq ▸ rfl)
      have hadj : H.Adj v₁ v₂ := (SimpleGraph.fromRel_adj _ v₁.1 v₂.1).mpr
        ⟨fun e => hne_v (Subtype.ext e), Or.inl hinc⟩
      have hk_eq : k₁ = k₂ :=
        ((SimpleGraph.ConnectedComponent.mem_supp_iff k₁ v₁).mp
          (Finset.mem_filter.mp hv₁).2).symm.trans
          ((SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).trans
            ((SimpleGraph.ConnectedComponent.mem_supp_iff k₂ v₂).mp
              (Finset.mem_filter.mp hv₂).2))
      exact hne (hk_eq ▸ rfl)
    · ext c
      simp only [Γ, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, id_eq]
      constructor
      · rintro ⟨_, ⟨k, rfl⟩, hc⟩
        rcases Finset.mem_image.mp hc with ⟨v, _, rfl⟩
        exact v.2
      · intro hc
        refine ⟨comp (H.connectedComponentMk ⟨c, hc⟩), ⟨H.connectedComponentMk ⟨c, hc⟩, rfl⟩, ?_⟩
        exact Finset.mem_image.mpr ⟨⟨c, hc⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,
          (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩, rfl⟩

end MultiSliceClusterExpansion

end Papers.arxiv_2610_25249
