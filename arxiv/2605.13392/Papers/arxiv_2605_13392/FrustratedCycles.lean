module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Lev-Ran, Pavel Arkhipov, Vladimir
   Kolmogorov, "Tighter relaxations for MAP-MRF optimization via Singleton Arc Consistency",
   arXiv:2605.13392, https://arxiv.org/abs/2605.13392. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13392.Algorithm

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith

/-!
# Frustrated Cycles and Theorem 6 (`th:FR`, Sections 2.1, 5, and Appendix B)

This module formalizes Section 2.1, Section 5, and Appendix B of Asaf Lev-Ran, Pavel Arkhipov, and
Vladimir Kolmogorov, *Tighter relaxations for MAP-MRF optimization via Singleton Arc Consistency*
(`arXiv:2605.13392`):

- Label bipartitions `LabelBipartition`, singleton bipartitions `singletonBipartition`, signed
  weights `signedWeight`, signed graph `signedGraph` (`𝒢 = (Π, ℰ)`), frustrated cycles
  `FrustratedCycle`, and the labeling obstruction lemma (`frustratedCycle_labeling_obstruction`,
  `main.tex:292-316, 482-486`).
- Core AC propagation around a frustrated cycle (`frustratedCycle_acClosure_empty`,
  `main.tex:795-817`).
- Theorem 6 (`th_frustrated_cycle_sac` and Line-2 AC-preprocessing companion
  `th_frustrated_cycle_sac_with_ac`, `main.tex:506-508, 795-819`): if `𝒢` contains a frustrated
  cycle, then Algorithm 1 (`FindTriplets`) finds a node `r` with `ℒ_r = 𝒴_r` and outputs triplets
  admitting a reparameterization that strictly increases the dual lower bound `Φ(θ)`.
-/

public section

namespace Papers.arxiv_2605_13392

open scoped BigOperators

section BipartitionsAndSignedGraph

variable {V : Type*} {X : V → Type*}

/-- A bipartition `π = (π⁺, π⁻)` of the label set `𝒳_v` into two nonempty disjoint subsets
covering `𝒳_v` (`main.tex:295-296`). -/
@[ext]
public structure LabelBipartition {V : Type*} (X : V → Type*) (v : V) where
  /-- Positive side `π⁺ ⊆ 𝒳_v`. -/
  pos : Set (X v)
  /-- Negative side `π⁻ ⊆ 𝒳_v`. -/
  neg : Set (X v)
  /-- `π⁺` is nonempty. -/
  pos_nonempty : pos.Nonempty
  /-- `π⁻` is nonempty. -/
  neg_nonempty : neg.Nonempty
  /-- `π⁺` and `π⁻` are disjoint. -/
  disjoint : Disjoint pos neg
  /-- `π⁺ ∪ π⁻ = 𝒳_v`. -/
  union_eq : pos ∪ neg = Set.univ

/-- Select the `σ`-side of a bipartition (`π⁺` for `true`, `π⁻` for `false`). -/
@[expose] public def LabelBipartition.part {v : V} (π : LabelBipartition X v) (σ : Bool) :
    Set (X v) :=
  if σ then π.pos else π.neg

/-- Membership in `π⁺` is equivalent to non-membership in `π⁻`. -/
theorem LabelBipartition.mem_pos_iff_not_mem_neg {v : V} (π : LabelBipartition X v) (a : X v) :
    a ∈ π.pos ↔ a ∉ π.neg := by
  constructor
  · intro ha hneg
    exact Set.disjoint_left.mp π.disjoint ha hneg
  · intro hneg
    have huniv : a ∈ π.pos ∪ π.neg := by rw [π.union_eq]; trivial
    exact huniv.resolve_right hneg

/-- Membership in `π⁻` is equivalent to non-membership in `π⁺`. -/
theorem LabelBipartition.mem_neg_iff_not_mem_pos {v : V} (π : LabelBipartition X v) (a : X v) :
    a ∈ π.neg ↔ a ∉ π.pos := by
  constructor
  · intro ha hpos
    exact Set.disjoint_left.mp π.disjoint hpos ha
  · intro hpos
    have huniv : a ∈ π.pos ∪ π.neg := by rw [π.union_eq]; trivial
    exact huniv.resolve_left hpos

/-- Every label belongs to `π.part σ` iff its `pos`-indicator equals `σ`. -/
theorem LabelBipartition.mem_part_iff {v : V} (π : LabelBipartition X v) (σ : Bool) (a : X v) :
    a ∈ π.part σ ↔ (a ∈ π.pos ↔ σ = true) := by
  cases σ
  · simp [LabelBipartition.part, π.mem_neg_iff_not_mem_pos]
  · simp [LabelBipartition.part]

/-- The two opposite parts `π.part σ` and `π.part (!σ)` are disjoint. -/
theorem LabelBipartition.disjoint_part_not {v : V} (π : LabelBipartition X v) (σ : Bool) :
    Disjoint (π.part σ) (π.part (!σ)) := by
  cases σ
  · simpa [LabelBipartition.part] using π.disjoint.symm
  · simpa [LabelBipartition.part] using π.disjoint

/-- Both sides `π.part σ` are nonempty. -/
theorem LabelBipartition.part_nonempty {v : V} (π : LabelBipartition X v) (σ : Bool) :
    (π.part σ).Nonempty := by
  cases σ
  · exact π.neg_nonempty
  · exact π.pos_nonempty

/-- A label outside `π.part σ` belongs to the complementary part `π.part (!σ)`. -/
theorem LabelBipartition.mem_part_not_of_not_mem {v : V} (π : LabelBipartition X v)
    {σ : Bool} {a : X v} (h : a ∉ π.part σ) : a ∈ π.part (!σ) := by
  rw [LabelBipartition.mem_part_iff] at h ⊢
  cases σ <;> simp_all

/-- Singleton bipartition `({a}, 𝒳_v \ {a})` used in Section 5 (`main.tex:485`), defined whenever
`𝒳_v \ {a}` is nonempty. -/
@[expose] public def singletonBipartition {v : V} (a : X v)
    (hne : (({a} : Set (X v))ᶜ).Nonempty) : LabelBipartition X v where
  pos := {a}
  neg := ({a} : Set (X v))ᶜ
  pos_nonempty := ⟨a, rfl⟩
  neg_nonempty := hne
  disjoint := disjoint_compl_right
  union_eq := Set.union_compl_self _

theorem singletonBipartition_pos {v : V} (a : X v) (hne : (({a} : Set (X v))ᶜ).Nonempty) :
    (singletonBipartition a hne).pos = {a} := rfl

theorem singletonBipartition_neg {v : V} (a : X v) (hne : (({a} : Set (X v))ᶜ).Nonempty) :
    (singletonBipartition a hne).neg = ({a} : Set (X v))ᶜ := rfl

/-- Nodes of the signed graph `𝒢 = (Π, ℰ)`: pairs `(v, π)` with `v ∈ V` and `π ∈ Π_v`
(`main.tex:297`). -/
public abbrev SignedNode (X : V → Type*) := Σ v : V, LabelBipartition X v

/-- Signed edge weight `w(π_u, π_v)` between two bipartitions (`main.tex:299-305`): if
`{u, v} ∈ E`, the difference between the minimum pairwise cost on disagreeing pairs and the
minimum pairwise cost on agreeing pairs; otherwise `0`. -/
@[expose] public noncomputable def signedWeight [DecidableEq V]
    [∀ v, Fintype (X v)] (G : SimpleGraph V) (θ : CostVec X)
    (p q : SignedNode X) : ℝ := by
  classical
  exact if hadj : G.Adj p.1 q.1 then
    let diffSet : Finset (X p.1 × X q.1) :=
      Finset.univ.filter (fun ab ↦ (ab.1 ∈ p.2.pos) ≠ (ab.2 ∈ q.2.pos))
    let sameSet : Finset (X p.1 × X q.1) :=
      Finset.univ.filter (fun ab ↦ (ab.1 ∈ p.2.pos) ↔ (ab.2 ∈ q.2.pos))
    have hdiff : diffSet.Nonempty := by
      obtain ⟨a, ha⟩ := p.2.pos_nonempty
      obtain ⟨b, hb⟩ := q.2.neg_nonempty
      have hb' : b ∉ q.2.pos := (q.2.mem_neg_iff_not_mem_pos b).mp hb
      exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ha, hb']⟩⟩
    have hsame : sameSet.Nonempty := by
      obtain ⟨a, ha⟩ := p.2.pos_nonempty
      obtain ⟨b, hb⟩ := q.2.pos_nonempty
      exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ha, hb]⟩⟩
    diffSet.inf' hdiff (fun ab ↦ pairCost θ hadj.ne ab.1 ab.2) -
      sameSet.inf' hsame (fun ab ↦ pairCost θ hadj.ne ab.1 ab.2)
  else 0

/-- Explicit evaluation formula for `signedWeight` on an adjacent pair `{p.1, q.1} ∈ E`. -/
theorem signedWeight_of_adj [DecidableEq V] [∀ v, Fintype (X v)]
    (G : SimpleGraph V) (θ : CostVec X) {p q : SignedNode X} (hadj : G.Adj p.1 q.1)
    {dMin sMin : ℝ}
    (hd_le : ∃ a ∈ p.2.pos, ∃ b ∈ q.2.neg, pairCost θ hadj.ne a b = dMin)
    (hd_ge : ∀ a b, (a ∈ p.2.pos) ≠ (b ∈ q.2.pos) → dMin ≤ pairCost θ hadj.ne a b)
    (hs_le : ∃ a ∈ p.2.pos, ∃ b ∈ q.2.pos, pairCost θ hadj.ne a b = sMin)
    (hs_ge : ∀ a b, ((a ∈ p.2.pos) ↔ (b ∈ q.2.pos)) → sMin ≤ pairCost θ hadj.ne a b) :
    signedWeight G θ p q = dMin - sMin := by
  classical
  unfold signedWeight
  simp only [hadj, ↓reduceDIte]
  have hdiff_eq : ∀ hne,
      (Finset.univ.filter (fun ab : X p.1 × X q.1 ↦
        (ab.1 ∈ p.2.pos) ≠ (ab.2 ∈ q.2.pos))).inf' hne
        (fun ab ↦ pairCost θ hadj.ne ab.1 ab.2) = dMin := fun hne ↦ by
    apply le_antisymm
    · obtain ⟨a, ha, b, hb, hab⟩ := hd_le
      have hbn : b ∉ q.2.pos := (q.2.mem_neg_iff_not_mem_pos b).mp hb
      have hmem : (a, b) ∈ Finset.univ.filter (fun ab : X p.1 × X q.1 ↦
          (ab.1 ∈ p.2.pos) ≠ (ab.2 ∈ q.2.pos)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ha, hbn]⟩
      exact hab ▸ Finset.inf'_le _ hmem
    · refine Finset.le_inf' _ _ fun ⟨a, b⟩ hab ↦ hd_ge a b (Finset.mem_filter.mp hab).2
  have hsame_eq : ∀ hne,
      (Finset.univ.filter (fun ab : X p.1 × X q.1 ↦
        (ab.1 ∈ p.2.pos) ↔ (ab.2 ∈ q.2.pos))).inf' hne
        (fun ab ↦ pairCost θ hadj.ne ab.1 ab.2) = sMin := fun hne ↦ by
    apply le_antisymm
    · obtain ⟨a, ha, b, hb, hab⟩ := hs_le
      have hmem : (a, b) ∈ Finset.univ.filter (fun ab : X p.1 × X q.1 ↦
          (ab.1 ∈ p.2.pos) ↔ (ab.2 ∈ q.2.pos)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ha, hb]⟩
      exact hab ▸ Finset.inf'_le _ hmem
    · refine Finset.le_inf' _ _ fun ⟨a, b⟩ hab ↦ hs_ge a b (Finset.mem_filter.mp hab).2
  rw [hdiff_eq, hsame_eq]

/-- Symmetry `w(π_u, π_v) = w(π_v, π_u)` of the signed edge weight (`main.tex:299-306`). -/
theorem signedWeight_symm [DecidableEq V] [∀ v, Fintype (X v)]
    (G : SimpleGraph V) (θ : CostVec X) (p q : SignedNode X) :
    signedWeight G θ p q = signedWeight G θ q p := by
  classical
  unfold signedWeight
  by_cases hadj : G.Adj p.1 q.1
  · have hadj' : G.Adj q.1 p.1 := hadj.symm
    simp only [hadj, hadj', ↓reduceDIte]
    have hdiff_eq :
        (Finset.univ.filter (fun ab : X p.1 × X q.1 ↦ (ab.1 ∈ p.2.pos) ≠ (ab.2 ∈ q.2.pos))).inf'
          (by
            obtain ⟨a, ha⟩ := p.2.pos_nonempty
            obtain ⟨b, hb⟩ := q.2.neg_nonempty
            exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simp [ha, (q.2.mem_neg_iff_not_mem_pos b).mp hb]⟩⟩)
          (fun ab ↦ pairCost θ hadj.ne ab.1 ab.2) =
        (Finset.univ.filter (fun ba : X q.1 × X p.1 ↦ (ba.1 ∈ q.2.pos) ≠ (ba.2 ∈ p.2.pos))).inf'
          (by
            obtain ⟨b, hb⟩ := q.2.pos_nonempty
            obtain ⟨a, ha⟩ := p.2.neg_nonempty
            exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simp [hb, (p.2.mem_neg_iff_not_mem_pos a).mp ha]⟩⟩)
          (fun ba ↦ pairCost θ hadj'.ne ba.1 ba.2) := by
      apply le_antisymm
      · refine Finset.le_inf' _ _ fun ba hba ↦ ?_
        have hba' : (ba.1 ∈ q.2.pos) ≠ (ba.2 ∈ p.2.pos) := (Finset.mem_filter.mp hba).2
        have hmem : (ba.2, ba.1) ∈
            Finset.univ.filter (fun ab : X p.1 × X q.1 ↦ (ab.1 ∈ p.2.pos) ≠ (ab.2 ∈ q.2.pos)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hba'⟩
        have hle := Finset.inf'_le (fun ab : X p.1 × X q.1 ↦ pairCost θ hadj.ne ab.1 ab.2) hmem
        simpa [pairCost_comm θ hadj'.ne ba.1 ba.2] using hle
      · refine Finset.le_inf' _ _ fun ab hab ↦ ?_
        have hab' : (ab.1 ∈ p.2.pos) ≠ (ab.2 ∈ q.2.pos) := (Finset.mem_filter.mp hab).2
        have hmem : (ab.2, ab.1) ∈
            Finset.univ.filter (fun ba : X q.1 × X p.1 ↦ (ba.1 ∈ q.2.pos) ≠ (ba.2 ∈ p.2.pos)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hab'⟩
        have hle := Finset.inf'_le (fun ba : X q.1 × X p.1 ↦ pairCost θ hadj'.ne ba.1 ba.2) hmem
        simpa [pairCost_comm θ hadj.ne ab.1 ab.2] using hle
    have hsame_eq :
        (Finset.univ.filter (fun ab : X p.1 × X q.1 ↦ (ab.1 ∈ p.2.pos) ↔ (ab.2 ∈ q.2.pos))).inf'
          (by
            obtain ⟨a, ha⟩ := p.2.pos_nonempty
            obtain ⟨b, hb⟩ := q.2.pos_nonempty
            exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ha, hb]⟩⟩)
          (fun ab ↦ pairCost θ hadj.ne ab.1 ab.2) =
        (Finset.univ.filter (fun ba : X q.1 × X p.1 ↦ (ba.1 ∈ q.2.pos) ↔ (ba.2 ∈ p.2.pos))).inf'
          (by
            obtain ⟨b, hb⟩ := q.2.pos_nonempty
            obtain ⟨a, ha⟩ := p.2.pos_nonempty
            exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hb, ha]⟩⟩)
          (fun ba ↦ pairCost θ hadj'.ne ba.1 ba.2) := by
      apply le_antisymm
      · refine Finset.le_inf' _ _ fun ba hba ↦ ?_
        have hba' : (ba.1 ∈ q.2.pos) ↔ (ba.2 ∈ p.2.pos) := (Finset.mem_filter.mp hba).2
        have hmem : (ba.2, ba.1) ∈
            Finset.univ.filter (fun ab : X p.1 × X q.1 ↦ (ab.1 ∈ p.2.pos) ↔ (ab.2 ∈ q.2.pos)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba'.symm⟩
        have hle := Finset.inf'_le (fun ab : X p.1 × X q.1 ↦ pairCost θ hadj.ne ab.1 ab.2) hmem
        rw [← pairCost_comm θ hadj.ne ba.2 ba.1]
        exact hle
      · refine Finset.le_inf' _ _ fun ab hab ↦ ?_
        have hab' : (ab.1 ∈ p.2.pos) ↔ (ab.2 ∈ q.2.pos) := (Finset.mem_filter.mp hab).2
        have hmem : (ab.2, ab.1) ∈
            Finset.univ.filter (fun ba : X q.1 × X p.1 ↦ (ba.1 ∈ q.2.pos) ↔ (ba.2 ∈ p.2.pos)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab'.symm⟩
        have hle := Finset.inf'_le (fun ba : X q.1 × X p.1 ↦ pairCost θ hadj'.ne ba.1 ba.2) hmem
        rw [← pairCost_comm θ hadj'.ne ab.2 ab.1]
        exact hle
    rw [hdiff_eq, hsame_eq]
  · have hadj' : ¬ G.Adj q.1 p.1 := fun h ↦ hadj h.symm
    simp only [hadj, hadj', ↓reduceDIte]

/-- Positive edge predicate `w(π_u, π_v) > ε` in `𝒢` (`main.tex:308`). -/
@[expose] public def IsPositiveEdge [DecidableEq V] [∀ v, Fintype (X v)]
    (G : SimpleGraph V) (θ : CostVec X) (ε : ℝ) (p q : SignedNode X) : Prop :=
  ε < signedWeight G θ p q

/-- Negative edge predicate `w(π_u, π_v) < -ε` in `𝒢` (`main.tex:309`). -/
@[expose] public def IsNegativeEdge [DecidableEq V] [∀ v, Fintype (X v)]
    (G : SimpleGraph V) (θ : CostVec X) (ε : ℝ) (p q : SignedNode X) : Prop :=
  signedWeight G θ p q < -ε

/-- Undirected signed graph `𝒢 = (Π, ℰ)` with edges `{π_u, π_v}` satisfying `|w(π_u, π_v)| > ε`
(`main.tex:306-307`). -/
@[expose] public def signedGraph [DecidableEq V] [∀ v, Fintype (X v)]
    (G : SimpleGraph V) (θ : CostVec X) (ε : ℝ) (hε : 0 ≤ ε) :
    SimpleGraph (SignedNode X) where
  Adj p q := ε < |signedWeight G θ p q|
  symm := ⟨fun p q h ↦ by rwa [signedWeight_symm G θ q p]⟩
  loopless := ⟨fun p h ↦ by
    have h0 : signedWeight G θ p p = 0 := by
      classical
      unfold signedWeight
      simp
    rw [h0, abs_zero] at h
    linarith⟩

/-- Every edge `{π_u, π_v}` of `𝒢` projects to an edge `{u, v}` of `G`. -/
theorem adj_of_signedGraph_adj [DecidableEq V] [∀ v, Fintype (X v)]
    {G : SimpleGraph V} {θ : CostVec X} {ε : ℝ} {hε : 0 ≤ ε} {p q : SignedNode X}
    (h : (signedGraph G θ ε hε).Adj p q) : G.Adj p.1 q.1 := by
  by_contra hnot
  have h0 : signedWeight G θ p q = 0 := by
    classical
    unfold signedWeight
    simp [hnot]
  change ε < |signedWeight G θ p q| at h
  rw [h0, abs_zero] at h
  linarith

/-- An edge of `𝒢` is either positive (`w > ε`) or negative (`w < -ε`). -/
theorem signedGraph_adj_iff [DecidableEq V] [∀ v, Fintype (X v)]
    {G : SimpleGraph V} {θ : CostVec X} {ε : ℝ} {hε : 0 ≤ ε} {p q : SignedNode X} :
    (signedGraph G θ ε hε).Adj p q ↔
      IsPositiveEdge G θ ε p q ∨ IsNegativeEdge G θ ε p q := by
  change ε < |signedWeight G θ p q| ↔ ε < signedWeight G θ p q ∨ signedWeight G θ p q < -ε
  rw [lt_abs]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (by linarith)

/-- Along a positive edge `{π_u, π_v}` (`w > ε`), every pair `(a, b) ∈ π_u^σ × π_v^{-σ}` has
cost strictly exceeding `min θ_{uv} + ε` (`main.tex:812`). -/
theorem pairCost_gt_of_isPositiveEdge [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Nonempty (X v)]
    {G : SimpleGraph V} {θ : CostVec X} {ε : ℝ} (hε : 0 ≤ ε) {p q : SignedNode X}
    (hpos : IsPositiveEdge G θ ε p q) {σ : Bool} {a : X p.1} {b : X q.1}
    (ha : a ∈ p.2.part σ) (hb : b ∈ q.2.part (!σ)) :
    ∃ hadj : G.Adj p.1 q.1, factorMin θ {p.1, q.1} + ε < pairCost θ hadj.ne a b := by
  classical
  have hadj : G.Adj p.1 q.1 :=
    adj_of_signedGraph_adj (signedGraph_adj_iff (hε := hε).mpr (Or.inl hpos))
  refine ⟨hadj, ?_⟩
  have hw : ε < signedWeight G θ p q := hpos
  unfold signedWeight at hw
  simp only [hadj, ↓reduceDIte] at hw
  have hdiff_ab : (a ∈ p.2.pos) ≠ (b ∈ q.2.pos) := by
    have ha' := (p.2.mem_part_iff σ a).mp ha
    have hb' := (q.2.mem_part_iff (!σ) b).mp hb
    cases σ <;> simp_all
  have hmem_diff : (a, b) ∈
      Finset.univ.filter (fun ab : X p.1 × X q.1 ↦ (ab.1 ∈ p.2.pos) ≠ (ab.2 ∈ q.2.pos)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdiff_ab⟩
  have hle_diff :
      (Finset.univ.filter (fun ab : X p.1 × X q.1 ↦ (ab.1 ∈ p.2.pos) ≠ (ab.2 ∈ q.2.pos))).inf'
        ⟨(a, b), hmem_diff⟩ (fun ab ↦ pairCost θ hadj.ne ab.1 ab.2) ≤
      pairCost θ hadj.ne a b :=
    Finset.inf'_le (fun ab : X p.1 × X q.1 ↦ pairCost θ hadj.ne ab.1 ab.2) hmem_diff
  have hmin_le_same :
      factorMin θ {p.1, q.1} ≤
      (Finset.univ.filter (fun ab : X p.1 × X q.1 ↦ (ab.1 ∈ p.2.pos) ↔ (ab.2 ∈ q.2.pos))).inf'
        (by
          obtain ⟨a₀, ha₀⟩ := p.2.pos_nonempty
          obtain ⟨b₀, hb₀⟩ := q.2.pos_nonempty
          exact ⟨(a₀, b₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ha₀, hb₀]⟩⟩)
        (fun ab ↦ pairCost θ hadj.ne ab.1 ab.2) := by
    refine Finset.le_inf' _ _ fun ab _ ↦ ?_
    exact factorMin_le θ {p.1, q.1} (mkPair hadj.ne ab.1 ab.2)
  linarith

/-- Along a negative edge `{π_u, π_v}` (`w < -ε`), every pair `(a, b) ∈ π_u^σ × π_v^σ` has
cost strictly exceeding `min θ_{uv} + ε` (`main.tex:810-812`). -/
theorem pairCost_gt_of_isNegativeEdge [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Nonempty (X v)]
    {G : SimpleGraph V} {θ : CostVec X} {ε : ℝ} (hε : 0 ≤ ε) {p q : SignedNode X}
    (hneg : IsNegativeEdge G θ ε p q) {σ : Bool} {a : X p.1} {b : X q.1}
    (ha : a ∈ p.2.part σ) (hb : b ∈ q.2.part σ) :
    ∃ hadj : G.Adj p.1 q.1, factorMin θ {p.1, q.1} + ε < pairCost θ hadj.ne a b := by
  classical
  have hadj : G.Adj p.1 q.1 :=
    adj_of_signedGraph_adj (signedGraph_adj_iff (hε := hε).mpr (Or.inr hneg))
  refine ⟨hadj, ?_⟩
  have hw : signedWeight G θ p q < -ε := hneg
  unfold signedWeight at hw
  simp only [hadj, ↓reduceDIte] at hw
  have hsame_ab : (a ∈ p.2.pos) ↔ (b ∈ q.2.pos) := by
    have ha' := (p.2.mem_part_iff σ a).mp ha
    have hb' := (q.2.mem_part_iff σ b).mp hb
    cases σ <;> simp_all
  have hmem_same : (a, b) ∈
      Finset.univ.filter (fun ab : X p.1 × X q.1 ↦ (ab.1 ∈ p.2.pos) ↔ (ab.2 ∈ q.2.pos)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsame_ab⟩
  have hle_same :
      (Finset.univ.filter (fun ab : X p.1 × X q.1 ↦ (ab.1 ∈ p.2.pos) ↔ (ab.2 ∈ q.2.pos))).inf'
        ⟨(a, b), hmem_same⟩ (fun ab ↦ pairCost θ hadj.ne ab.1 ab.2) ≤
      pairCost θ hadj.ne a b :=
    Finset.inf'_le (fun ab : X p.1 × X q.1 ↦ pairCost θ hadj.ne ab.1 ab.2) hmem_same
  have hmin_le_diff :
      factorMin θ {p.1, q.1} ≤
      (Finset.univ.filter (fun ab : X p.1 × X q.1 ↦ (ab.1 ∈ p.2.pos) ≠ (ab.2 ∈ q.2.pos))).inf'
        (by
          obtain ⟨a₀, ha₀⟩ := p.2.pos_nonempty
          obtain ⟨b₀, hb₀⟩ := q.2.neg_nonempty
          exact ⟨(a₀, b₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simp [ha₀, (q.2.mem_neg_iff_not_mem_pos b₀).mp hb₀]⟩⟩)
        (fun ab ↦ pairCost θ hadj.ne ab.1 ab.2) := by
    refine Finset.le_inf' _ _ fun ab _ ↦ ?_
    exact factorMin_le θ {p.1, q.1} (mkPair hadj.ne ab.1 ab.2)
  linarith

end BipartitionsAndSignedGraph

section FrustratedCycleAndObstruction

variable {V : Type*} {X : V → Type*} [DecidableEq V] [∀ v, Fintype (X v)]

/-- A frustrated cycle `𝒞 = (π_0, ..., π_{k-1})` in the signed graph `𝒢 = (Π, ℰ)`: a closed
walk of length `len ≥ 1` in `𝒢` containing an odd number of negative edges (`main.tex:309-310`). -/
public structure FrustratedCycle (G : SimpleGraph V) (θ : CostVec X) (ε : ℝ) (hε : 0 ≤ ε) where
  /-- Length `k ≥ 1` of the cycle. -/
  len : ℕ
  /-- The cycle has positive length. -/
  len_pos : 0 < len
  /-- Sequence of bipartition nodes `π_i ∈ Π_{v_i}` around the cycle. -/
  node : Fin len → SignedNode X
  /-- Every consecutive pair `(π_i, π_{(i+1) mod k})` is an edge of `𝒢`. -/
  adj_step : ∀ i : Fin len,
    (signedGraph G θ ε hε).Adj (node i) (node ⟨(i.1 + 1) % len, Nat.mod_lt _ len_pos⟩)
  /-- The number of negative edges around the cycle is odd. -/
  odd_neg : by
    classical
    exact Odd (Finset.univ.filter (fun i : Fin len ↦
      IsNegativeEdge G θ ε (node i) (node ⟨(i.1 + 1) % len, Nat.mod_lt _ len_pos⟩))).card

/-- Next node index `(i + 1) mod len` along a frustrated cycle. -/
@[expose] public def FrustratedCycle.nextIdx {G : SimpleGraph V} {θ : CostVec X} {ε : ℝ}
    {hε : 0 ≤ ε} (C : FrustratedCycle G θ ε hε) (i : Fin C.len) : Fin C.len :=
  ⟨(i.1 + 1) % C.len, Nat.mod_lt _ C.len_pos⟩

/-- Node at step `m` (wrapped modulo `C.len`) along a frustrated cycle. -/
@[expose] public def FrustratedCycle.nodeMod {G : SimpleGraph V} {θ : CostVec X} {ε : ℝ}
    {hε : 0 ≤ ε} (C : FrustratedCycle G θ ε hε) (m : ℕ) : SignedNode X :=
  C.node ⟨m % C.len, Nat.mod_lt _ C.len_pos⟩

/-- Cumulative parity `σ_m ∈ Bool` (`true` iff the prefix of `m` edges contains an odd number of
negative edges, `main.tex:804-805`). -/
@[expose] public noncomputable def FrustratedCycle.negParity {G : SimpleGraph V} {θ : CostVec X}
    {ε : ℝ} {hε : 0 ≤ ε} (C : FrustratedCycle G θ ε hε) : ℕ → Bool
  | 0 => false
  | m + 1 => by
      classical
      exact xor (C.negParity m)
        (decide (IsNegativeEdge G θ ε (C.nodeMod m) (C.nodeMod (m + 1))))

private theorem FrustratedCycle.nodeMod_of_lt {G : SimpleGraph V} {θ : CostVec X}
    {ε : ℝ} {hε : 0 ≤ ε} (C : FrustratedCycle G θ ε hε) {m : ℕ} (hm : m < C.len) :
    C.nodeMod m = C.node ⟨m, hm⟩ := by
  simp [FrustratedCycle.nodeMod, Nat.mod_eq_of_lt hm]

private theorem FrustratedCycle.nodeMod_succ_of_lt {G : SimpleGraph V} {θ : CostVec X}
    {ε : ℝ} {hε : 0 ≤ ε} (C : FrustratedCycle G θ ε hε) {m : ℕ} (hm : m < C.len) :
    C.nodeMod (m + 1) = C.node (C.nextIdx ⟨m, hm⟩) := by
  simp [FrustratedCycle.nodeMod, FrustratedCycle.nextIdx]

private theorem FrustratedCycle.negParity_eq_odd_prefix {G : SimpleGraph V} {θ : CostVec X}
    {ε : ℝ} {hε : 0 ≤ ε} (C : FrustratedCycle G θ ε hε) :
    ∀ m : ℕ, m ≤ C.len →
      (C.negParity m = true ↔
        by classical exact Odd (Finset.univ.filter (fun i : Fin C.len ↦
          i.1 < m ∧ IsNegativeEdge G θ ε (C.node i) (C.nextIdx i |> C.node))).card) := by
  classical
  intro m hm
  induction m with
  | zero =>
    simp [FrustratedCycle.negParity]
  | succ m ih =>
    have hm_lt : m < C.len := Nat.lt_of_succ_le hm
    let idx : Fin C.len := ⟨m, hm_lt⟩
    have hmod_m : C.nodeMod m = C.node idx := C.nodeMod_of_lt hm_lt
    have hmod_s : C.nodeMod (m + 1) = C.node (C.nextIdx idx) := C.nodeMod_succ_of_lt hm_lt
    let Sprev : Finset (Fin C.len) := Finset.univ.filter (fun i : Fin C.len ↦
      i.1 < m ∧ IsNegativeEdge G θ ε (C.node i) (C.node (C.nextIdx i)))
    let Scurr : Finset (Fin C.len) := Finset.univ.filter (fun i : Fin C.len ↦
      i.1 < m + 1 ∧ IsNegativeEdge G θ ε (C.node i) (C.node (C.nextIdx i)))
    have hidx_not : idx ∉ Sprev := by simp [Sprev, idx]
    by_cases hneg : IsNegativeEdge G θ ε (C.node idx) (C.node (C.nextIdx idx))
    · have hSeq : Scurr = insert idx Sprev := by
        ext i
        simp only [Scurr, Sprev, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨hlt, hn⟩
          by_cases him : i.1 = m
          · exact Or.inl (Fin.ext him)
          · exact Or.inr ⟨by omega, hn⟩
        · rintro (rfl | ⟨hlt, hn⟩)
          · exact ⟨by simp [idx], hneg⟩
          · exact ⟨by omega, hn⟩
      have hcard : Scurr.card = Sprev.card + 1 := by
        rw [hSeq, Finset.card_insert_of_notMem hidx_not]
      have hpar : C.negParity (m + 1) = !(C.negParity m) := by
        simp [FrustratedCycle.negParity, hmod_m, hmod_s, hneg]
      rw [hpar, hcard, Nat.odd_add_one, ← ih (Nat.le_of_succ_le hm)]
      cases C.negParity m <;> simp
    · have hSeq : Scurr = Sprev := by
        ext i
        simp only [Scurr, Sprev, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hlt, hn⟩
          refine ⟨?_, hn⟩
          by_contra hge
          have heq : i = idx := Fin.ext (by dsimp [idx]; omega)
          exact hneg (heq ▸ hn)
        · rintro ⟨hlt, hn⟩
          exact ⟨by omega, hn⟩
      have hpar : C.negParity (m + 1) = C.negParity m := by
        simp [FrustratedCycle.negParity, hmod_m, hmod_s, hneg]
      change C.negParity (m + 1) = true ↔ Odd Scurr.card
      rw [hpar, hSeq]
      exact ih (Nat.le_of_succ_le hm)

/-- After traversing all `C.len` edges of a frustrated cycle, the cumulative negative-edge parity
flips (`negParity C C.len = true`). -/
theorem FrustratedCycle.negParity_len {G : SimpleGraph V} {θ : CostVec X} {ε : ℝ} {hε : 0 ≤ ε}
    (C : FrustratedCycle G θ ε hε) :
    C.negParity C.len = true := by
  classical
  rw [C.negParity_eq_odd_prefix C.len le_rfl]
  have hfilt :
      Finset.univ.filter (fun i : Fin C.len ↦
        i.1 < C.len ∧ IsNegativeEdge G θ ε (C.node i) (C.node (C.nextIdx i))) =
      Finset.univ.filter (fun i : Fin C.len ↦
        IsNegativeEdge G θ ε (C.node i) (C.node ⟨(i.1 + 1) % C.len, Nat.mod_lt _ C.len_pos⟩)) := by
    ext i
    simp [FrustratedCycle.nextIdx]
  rw [hfilt]
  exact C.odd_neg

/-- Labeling obstruction for frustrated cycles (`main.tex:311-312`): for any frustrated cycle `𝒞`
and any labeling `x ∈ 𝒳`, there exists an edge `{u, v}` of the cycle whose pairwise cost strictly
exceeds `min θ_{uv} + ε`. -/
theorem frustratedCycle_labeling_obstruction [∀ v, Nonempty (X v)]
    {G : SimpleGraph V} {θ : CostVec X} {ε : ℝ}
    {hε : 0 ≤ ε} (C : FrustratedCycle G θ ε hε) (x : Labeling X) :
    ∃ (i : Fin C.len) (hadj : G.Adj (C.node i).1 (C.node (C.nextIdx i)).1),
      factorMin θ {(C.node i).1, (C.node (C.nextIdx i)).1} + ε <
        pairCost θ hadj.ne (x (C.node i).1) (x (C.node (C.nextIdx i)).1) := by
  classical
  by_contra hno
  push Not at hno
  let r0 : Fin C.len := ⟨0, C.len_pos⟩
  let σ₀ : Bool := decide (x (C.node r0).1 ∈ (C.node r0).2.pos)
  have hstart : x (C.nodeMod 0).1 ∈ (C.nodeMod 0).2.part σ₀ := by
    have h0 : C.nodeMod 0 = C.node r0 := by simp [FrustratedCycle.nodeMod, r0]
    rw [h0, LabelBipartition.mem_part_iff]
    simp [σ₀]
  have hind : ∀ m : ℕ, m ≤ C.len →
      x (C.nodeMod m).1 ∈ (C.nodeMod m).2.part (xor σ₀ (C.negParity m)) := by
    intro m hm
    induction m with
    | zero => simpa [FrustratedCycle.negParity] using hstart
    | succ m ih =>
      have hm_lt : m < C.len := Nat.lt_of_succ_le hm
      let idx : Fin C.len := ⟨m, hm_lt⟩
      have hmod_m : C.nodeMod m = C.node idx := C.nodeMod_of_lt hm_lt
      have hmod_s : C.nodeMod (m + 1) = C.node (C.nextIdx idx) := C.nodeMod_succ_of_lt hm_lt
      have hcurr := ih (Nat.le_of_succ_le hm)
      set σ := xor σ₀ (C.negParity m)
      have hedge : (signedGraph G θ ε hε).Adj (C.node idx) (C.node (C.nextIdx idx)) :=
        C.adj_step idx
      rcases signedGraph_adj_iff.mp hedge with hpos | hneg
      · have hnotneg : ¬ IsNegativeEdge G θ ε (C.node idx) (C.node (C.nextIdx idx)) := by
          intro hn
          have h1 : ε < signedWeight G θ (C.node idx) (C.node (C.nextIdx idx)) := hpos
          have h2 : signedWeight G θ (C.node idx) (C.node (C.nextIdx idx)) < -ε := hn
          linarith
        have hpar : xor σ₀ (C.negParity (m + 1)) = σ := by
          simp [FrustratedCycle.negParity, hmod_m, hmod_s, hnotneg, σ]
        rw [hpar, hmod_s]
        by_contra hnot
        have hmem_opp := (C.node (C.nextIdx idx)).2.mem_part_not_of_not_mem hnot
        obtain ⟨hadj, hgt⟩ := pairCost_gt_of_isPositiveEdge hε hpos (hmod_m ▸ hcurr) hmem_opp
        exact (not_lt_of_ge (hno idx hadj)) hgt
      · have hpar : xor σ₀ (C.negParity (m + 1)) = !σ := by
          simp only [FrustratedCycle.negParity, hmod_m, hmod_s, hneg, decide_true, σ]
          cases σ₀ <;> cases C.negParity m <;> rfl
        rw [hpar, hmod_s]
        by_contra hnot
        have hmem_same : x (C.node (C.nextIdx idx)).1 ∈ (C.node (C.nextIdx idx)).2.part σ := by
          simpa using (C.node (C.nextIdx idx)).2.mem_part_not_of_not_mem hnot
        obtain ⟨hadj, hgt⟩ := pairCost_gt_of_isNegativeEdge hε hneg (hmod_m ▸ hcurr) hmem_same
        exact (not_lt_of_ge (hno idx hadj)) hgt
  have hend := hind C.len le_rfl
  have hmod_end : C.nodeMod C.len = C.nodeMod 0 := by
    simp [FrustratedCycle.nodeMod, Nat.mod_self]
  rw [hmod_end, C.negParity_len] at hend
  have hxor_t : xor σ₀ true = !σ₀ := by cases σ₀ <;> rfl
  rw [hxor_t] at hend
  exact Set.disjoint_left.mp ((C.nodeMod 0).2.disjoint_part_not σ₀) hstart hend

end FrustratedCycleAndObstruction


section Theorem6

variable {V : Type*} {X : V → Type*} [Fintype V] [DecidableEq V]
variable [∀ v, Fintype (X v)] [∀ v, Nonempty (X v)]

/-- Core propagation step of Appendix B (`main.tex:795-817`): if `𝒢` contains a frustrated cycle
`𝒞 = (π_0, ..., π_{k-1})`, then for `r = v_0` and any label `s : X r`, fixing `r` to `s` in
`CSP_ε^{≤ 2}(θ)` and running AC yields an empty CSP instance. -/
theorem frustratedCycle_acClosure_empty {G : SimpleGraph V} [DecidableRel G.Adj]
    {θ : CostVec X} {ε : ℝ} {hε : 0 ≤ ε}
    (C : FrustratedCycle G θ ε hε) (s : X (C.node ⟨0, C.len_pos⟩).1) :
    ¬ IsNonemptyCSP
        (acClosure G (fixLabel (cspEps (graphFactors G) θ ε) (C.node ⟨0, C.len_pos⟩).1 s)) := by
  classical
  let r0 : Fin C.len := ⟨0, C.len_pos⟩
  let r : V := (C.node r0).1
  let I := cspEps (graphFactors G) θ ε
  let J := acClosure G (fixLabel I r s)
  intro hne
  have hJ_sub_fix : SubInstance J (fixLabel I r s) := jacClosure_subInstance rfl
  have hJ_ac : IsArcConsistent G J := jacClosure_isJArcConsistent (graphDAG G) _
  have hJ_congr : ∀ {α β : Finset V}, α = β →
      ∀ {x : LocalLabeling X α} {y : LocalLabeling X β},
      (∀ w hα hβ, x ⟨w, hα⟩ = y ⟨w, hβ⟩) → (x ∈ J.rel α ↔ y ∈ J.rel β) := by
    intro α β hαβ x y hxy
    subst hαβ
    have heq : x = y := funext fun w ↦ hxy w.1 w.2 w.2
    subst heq
    rfl
  have hacPair := ((isArcConsistent_iff G hJ_congr).mp hJ_ac).2
  have hJr_sub : ∀ a ∈ unaryDomain J r, a = s := by
    intro a ha
    have ha' := hJ_sub_fix.2 {r} (singleton_mem_graphFactors G r) ha
    have heq : mkSingleton r a = mkSingleton r s := (mem_fixLabel_rel_self I r s _).mp ha'
    simpa [evalSingleton_mkSingleton] using congrArg evalSingleton heq
  have hs_in_Jr : s ∈ unaryDomain J r := by
    obtain ⟨x, hx⟩ := hne {r} (singleton_mem_graphFactors G r)
    have hxs : evalSingleton x = s := hJr_sub (evalSingleton x)
      (by change mkSingleton r (evalSingleton x) ∈ J.rel {r}; rwa [mkSingleton_evalSingleton])
    change mkSingleton r s ∈ J.rel {r}
    rwa [← hxs, mkSingleton_evalSingleton]
  have hJ_sub_I_p : ∀ {u v : V} (hadj : G.Adj u v) (a : X u) (b : X v),
      (a, b) ∈ pairDomain J hadj.ne → (a, b) ∈ pairDomain I hadj.ne := by
    intro u v hadj a b hab
    have hab' := hJ_sub_fix.2 {u, v} (pair_mem_graphFactors G hadj) hab
    have hne' : ({u, v} : Finset V) ≠ {r} := by
      intro h; have hc := congrArg Finset.card h
      rw [Finset.card_pair hadj.ne, Finset.card_singleton] at hc; omega
    rwa [mem_pairDomain_iff, ← fixLabel_rel_ne I r s hne']
  let σ₀ : Bool := decide (s ∈ (C.node r0).2.pos)
  have hs_part : s ∈ (C.node r0).2.part σ₀ := by
    rw [LabelBipartition.mem_part_iff]
    simp [σ₀]
  have hsub_eq : ∀ {p q : SignedNode X}, p = q → ∀ σ : Bool,
      (unaryDomain J p.1 ⊆ p.2.part σ) ↔ (unaryDomain J q.1 ⊆ q.2.part σ) := by
    rintro _ _ rfl _; rfl
  have hind : ∀ m : ℕ, m ≤ C.len →
      unaryDomain J (C.nodeMod m).1 ⊆ (C.nodeMod m).2.part (xor σ₀ (C.negParity m)) := by
    intro m hm
    induction m with
    | zero =>
      have h0 : C.nodeMod 0 = C.node r0 := by simp [FrustratedCycle.nodeMod, r0]
      rw [hsub_eq h0]
      intro a ha
      have has : a = s := hJr_sub a ha
      simpa [FrustratedCycle.negParity, has] using hs_part
    | succ m ih =>
      have hm_lt : m < C.len := Nat.lt_of_succ_le hm
      let idx : Fin C.len := ⟨m, hm_lt⟩
      have hmod_m : C.nodeMod m = C.node idx := C.nodeMod_of_lt hm_lt
      have hmod_s : C.nodeMod (m + 1) = C.node (C.nextIdx idx) := C.nodeMod_succ_of_lt hm_lt
      have hcurr : unaryDomain J (C.node idx).1 ⊆
          (C.node idx).2.part (xor σ₀ (C.negParity m)) :=
        (hsub_eq hmod_m _).mp (ih (Nat.le_of_succ_le hm))
      set σ := xor σ₀ (C.negParity m)
      have hedge : (signedGraph G θ ε hε).Adj (C.node idx) (C.node (C.nextIdx idx)) :=
        C.adj_step idx
      have hadj : G.Adj (C.node idx).1 (C.node (C.nextIdx idx)).1 := adj_of_signedGraph_adj hedge
      rw [hsub_eq hmod_s]
      intro b hb
      obtain ⟨a, ha_pair⟩ := (hacPair _ _ hadj.symm).2 b hb
      have ha_sym : (a, b) ∈ pairDomain J hadj.ne :=
        (pairDomain_comm _ _ _ _ hJ_congr).mp ha_pair
      have ha_u : a ∈ unaryDomain J (C.node idx).1 := (hacPair _ _ hadj).1 a b ha_sym
      have ha_part : a ∈ (C.node idx).2.part σ := hcurr ha_u
      have hab_I : (a, b) ∈ pairDomain I hadj.ne := hJ_sub_I_p hadj a b ha_sym
      rcases signedGraph_adj_iff.mp hedge with hpos | hneg
      · have hnotneg : ¬ IsNegativeEdge G θ ε (C.node idx) (C.node (C.nextIdx idx)) := by
          intro hn
          have h1 : ε < signedWeight G θ (C.node idx) (C.node (C.nextIdx idx)) := hpos
          have h2 : signedWeight G θ (C.node idx) (C.node (C.nextIdx idx)) < -ε := hn
          linarith
        have hpar : xor σ₀ (C.negParity (m + 1)) = σ := by
          simp [FrustratedCycle.negParity, hmod_m, hmod_s, hnotneg, σ]
        rw [hpar]
        by_contra hnot
        have hb_opp := (C.node (C.nextIdx idx)).2.mem_part_not_of_not_mem hnot
        obtain ⟨hadj', hgt⟩ := pairCost_gt_of_isPositiveEdge hε hpos ha_part hb_opp
        have hle : pairCost θ hadj'.ne a b ≤
            factorMin θ {(C.node idx).1, (C.node (C.nextIdx idx)).1} + ε := hab_I
        linarith
      · have hpar : xor σ₀ (C.negParity (m + 1)) = !σ := by
          simp only [FrustratedCycle.negParity, hmod_m, hmod_s, hneg, decide_true, σ]
          cases σ₀ <;> cases C.negParity m <;> rfl
        rw [hpar]
        by_contra hnot
        have hb_same : b ∈ (C.node (C.nextIdx idx)).2.part σ := by
          simpa using (C.node (C.nextIdx idx)).2.mem_part_not_of_not_mem hnot
        obtain ⟨hadj', hgt⟩ := pairCost_gt_of_isNegativeEdge hε hneg ha_part hb_same
        have hle : pairCost θ hadj'.ne a b ≤
            factorMin θ {(C.node idx).1, (C.node (C.nextIdx idx)).1} + ε := hab_I
        linarith
  have hend := hind C.len le_rfl
  have hmod_end : C.nodeMod C.len = C.node r0 := by
    simp [FrustratedCycle.nodeMod, r0, Nat.mod_self]
  rw [C.negParity_len] at hend
  have hxor_t : xor σ₀ true = !σ₀ := by cases σ₀ <;> rfl
  rw [hxor_t, hsub_eq hmod_end] at hend
  exact Set.disjoint_left.mp ((C.node r0).2.disjoint_part_not σ₀) hs_part (hend hs_in_Jr)

/-- Theorem 6 (`th:FR`, `main.tex:506-508`, Appendix B `main.tex:795-819`): if the signed graph
`𝒢` has a frustrated cycle, then:
1. There exists a node `r ∈ V` (namely the starting vertex `v_0` of the frustrated cycle) with
   `ℒ_r = 𝒴_r` in `CSP_ε^{≤ 2}(θ)`.
2. For any deletion-sequence choice `ch` and any valid priority ordering `ord` of `V` in
   Algorithm 1 (`FindTriplets`), adding the output triplets `𝒜 = findTriplets ch ord` to `ℱ`
   admits a reparameterization preserving all factor minima and strictly increasing the dual lower
   bound `Φ(θ)`. -/
theorem th_frustrated_cycle_sac {G : SimpleGraph V} [DecidableRel G.Adj]
    {F : Finset (Finset V)} (hF : ∀ α ∈ F, α.Nonempty) (hFG : graphFactors G ⊆ F)
    {θ : CostVec X} {ε : ℝ} (hε : 0 < ε)
    (C : FrustratedCycle G θ ε hε.le) :
    (∃ r : V, sacAllActive G (cspEps (graphFactors G) θ ε) r) ∧
    ∀ (ch : SACChoice G θ ε (cspEps (graphFactors G) θ ε)) (ord : List V),
      IsValidSACOrder ch ord →
      let T := findTriplets ch ord
      let F' := tripletClosure F T
      let hF' : ∀ α ∈ F', α.Nonempty := fun _ hα ↦ nonempty_of_mem_tripletClosure hF hα
      let D' := hasseDAG F' hF'
      let θ₀ := extendCost F θ
      ∃ lam : MessageVec X,
        (∀ α ∈ D'.factors, factorMin θ₀ α ≤ factorMin (reparam D' θ₀ lam) α) ∧
        dualBound F θ < dualBound D'.factors (reparam D' θ₀ lam) := by
  classical
  let I := cspEps (graphFactors G) θ ε
  have hex_r : ∃ r : V, sacAllActive G I r := by
    refine ⟨(C.node ⟨0, C.len_pos⟩).1, fun s hs ↦ ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs, frustratedCycle_acClosure_empty C s⟩
  refine ⟨hex_r, fun ch ord hord ↦ ?_⟩
  cases ord with
  | nil =>
    obtain ⟨r₀, _⟩ := hex_r
    exact (List.not_mem_nil (hord.2.1 r₀)).elim
  | cons r rest =>
    have hall : sacAllActive G I r := isValidSACOrder_head_allActive hord hex_r
    have hsubT : sacNodeTriplets ch r ⊆ findTriplets ch (r :: rest) :=
      sacNodeTriplets_head_subset_findTriplets ch r rest
    refine sac_strict_bound_increase hF hFG hε
      (fun s hs ↦ ch r s (hall s hs))
      (fun s hs ↦ ?_)
    intro t ht
    apply hsubT
    exact Finset.mem_biUnion.mpr ⟨⟨s, hall s hs⟩, Finset.mem_attach _ _, ht⟩

/-- Companion to Theorem 6 incorporating Algorithm 1 Line 2 (`update I by running AC`,
`main.tex:436`): if `𝒢` has a frustrated cycle, then either Line 2 already yields a strict dual
bound increase on `F` without adding triplets, or `I₁ = acClosure G (CSP_ε^{≤ 2}(θ))` is nonempty,
there exists `r` with `ℒ_r = 𝒴_r` on `I₁`, and for any `SACChoice` and valid priority ordering of
Algorithm 1 on `I₁`, adding `findTriplets ch ord` admits a reparameterization preserving all factor
minima and strictly increasing `Φ(θ)`. -/
theorem th_frustrated_cycle_sac_with_ac {G : SimpleGraph V} [DecidableRel G.Adj]
    {F : Finset (Finset V)} (hF : ∀ α ∈ F, α.Nonempty) (hFG : graphFactors G ⊆ F)
    {θ : CostVec X} {ε : ℝ} (hε : 0 < ε)
    (C : FrustratedCycle G θ ε hε.le) :
    let I₁ := acClosure G (cspEps (graphFactors G) θ ε)
    (¬ IsNonemptyCSP I₁ ∧
      ∃ lam : MessageVec X,
        let D := hasseDAG F hF
        (∀ α ∈ D.factors, factorMin θ α ≤ factorMin (reparam D θ lam) α) ∧
        dualBound F θ < dualBound F (reparam D θ lam)) ∨
    (IsNonemptyCSP I₁ ∧
      (∃ r : V, sacAllActive G I₁ r) ∧
      ∀ (ch : SACChoice G θ ε I₁) (ord : List V),
        IsValidSACOrder ch ord →
        let T := findTriplets ch ord
        let F' := tripletClosure F T
        let hF' : ∀ α ∈ F', α.Nonempty := fun _ hα ↦ nonempty_of_mem_tripletClosure hF hα
        let D' := hasseDAG F' hF'
        let θ₀ := extendCost F θ
        ∃ lam : MessageVec X,
          (∀ α ∈ D'.factors, factorMin θ₀ α ≤ factorMin (reparam D' θ₀ lam) α) ∧
          dualBound F θ < dualBound D'.factors (reparam D' θ₀ lam)) := by
  classical
  let I₀ := cspEps (graphFactors G) θ ε
  let I₁ := acClosure G I₀
  by_cases hne : IsNonemptyCSP I₁
  · right
    have hsub_ac : SubInstance I₁ I₀ := jacClosure_subInstance rfl
    have hex_r : ∃ r : V, sacAllActive G I₁ r := by
      let r := (C.node ⟨0, C.len_pos⟩).1
      refine ⟨r, fun s hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs, ?_⟩⟩
      have hs0 : s ∈ unaryDomain I₀ r := hsub_ac.2 {r} (singleton_mem_graphFactors G r) hs
      rw [isNonemptyCSP_acClosure_fixLabel_acClosure G rfl hs0]
      exact frustratedCycle_acClosure_empty C s
    refine ⟨hne, hex_r, fun ch ord hord ↦ ?_⟩
    cases ord with
    | nil =>
      obtain ⟨r₀, _⟩ := hex_r
      exact (List.not_mem_nil (hord.2.1 r₀)).elim
    | cons r rest =>
      have hall : sacAllActive G I₁ r := isValidSACOrder_head_allActive hord hex_r
      have hsubT : sacNodeTriplets ch r ⊆ findTriplets ch (r :: rest) :=
        sacNodeTriplets_head_subset_findTriplets ch r rest
      let T := findTriplets ch (r :: rest)
      let F' := tripletClosure F T
      have hF' : ∀ α ∈ F', α.Nonempty := fun _ hα ↦ nonempty_of_mem_tripletClosure hF hα
      let D' := hasseDAG F' hF'
      let θ₀ := extendCost F θ
      let L : Finset (X r) := Finset.univ.filter (fun s ↦ s ∈ unaryDomain I₁ r)
      have hL : L.Nonempty := by
        obtain ⟨x, hx⟩ := hne {r} (singleton_mem_graphFactors G r)
        exact ⟨evalSingleton x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [mem_unaryDomain_iff, mkSingleton_evalSingleton]; exact hx⟩⟩
      obtain ⟨lamSAC, hminSAC, hotherSAC, hstrictSAC⟩ := sac_node_tightening hF hFG hε hL
        (fun s hs ↦ ch r s (hall s (Finset.mem_filter.mp hs).2))
        (fun s hs ↦ fun t ht ↦ hsubT (Finset.mem_biUnion.mpr
          ⟨⟨s, hall s (Finset.mem_filter.mp hs).2⟩, Finset.mem_attach _ _, ht⟩))
      obtain ⟨lamAC, ε₁, hε₁, hminAC, houtAC⟩ := jac_reparam_eps (graphDAG G) θ hε
      let lamAC' := restrictMsg (graphDAG G) lamAC
      have hGsubF' : graphFactors G ⊆ D'.factors := hFG.trans (subset_tripletClosure F T)
      have hGEsub : (graphDAG G).edges ⊆ D'.edges := hasseEdges_mono hGsubF'
      have hminAC' : ∀ α ∈ D'.factors, ∀ x : LocalLabeling X α,
          factorMin θ₀ α ≤ reparam D' θ₀ lamAC' α x := by
        intro α _ x
        change factorMin θ₀ α ≤ θ₀ α x + reparamDelta D' lamAC' α x
        rw [reparamDelta_restrictMsg hGEsub]
        by_cases hαG : α ∈ graphFactors G
        · have hθeq : θ₀ α = θ α := extendCost_of_mem θ (hFG hαG)
          have hmeq : factorMin θ₀ α = factorMin θ α := factorMin_extendCost_of_mem θ (hFG hαG)
          rw [hθeq, hmeq]
          exact (hminAC α hαG).trans (factorMin_le _ α x)
        · rw [reparamDelta_of_not_mem (graphDAG G) lamAC hαG x, add_zero]
          exact factorMin_le θ₀ α x
      let lam : MessageVec X := (2 : ℝ)⁻¹ • (lamAC' + lamSAC)
      refine ⟨lam, ?_, ?_⟩
      · intro α hα
        rw [le_factorMin_iff]
        intro x
        change factorMin θ₀ α ≤ θ₀ α x + reparamDelta D' ((2 : ℝ)⁻¹ • (lamAC' + lamSAC)) α x
        rw [reparamDelta_smul, reparamDelta_add]
        have h1 := hminAC' α hα x
        have h2 := (hminSAC α hα).trans (factorMin_le (reparam D' θ₀ lamSAC) α x)
        change factorMin θ₀ α ≤ θ₀ α x + reparamDelta D' lamAC' α x at h1
        change factorMin θ₀ α ≤ θ₀ α x + reparamDelta D' lamSAC α x at h2
        linarith
      · have hlt_r : factorMin θ₀ {r} < factorMin (reparam D' θ₀ lam) {r} := by
          have hmr : factorMin θ₀ {r} = factorMin θ {r} :=
            factorMin_extendCost_of_mem θ (hFG (singleton_mem_graphFactors G r))
          rw [hmr]
          obtain ⟨x, hx⟩ := exists_eq_factorMin (reparam D' θ₀ lam) {r}
          rw [← hx]
          let a := evalSingleton x
          have hxe : x = mkSingleton r a := (mkSingleton_evalSingleton x).symm
          rw [hxe]
          change factorMin θ {r} <
            θ₀ {r} (mkSingleton r a) +
              reparamDelta D' ((2 : ℝ)⁻¹ • (lamAC' + lamSAC)) {r} (mkSingleton r a)
          rw [reparamDelta_smul, reparamDelta_add]
          have hθr : θ₀ {r} (mkSingleton r a) = unaryCost θ r a :=
            congrFun (extendCost_of_mem θ (hFG (singleton_mem_graphFactors G r))) _
          have h1 := hminAC' {r} (hGsubF' (singleton_mem_graphFactors G r)) (mkSingleton r a)
          have h2 := (hminSAC {r} (hGsubF' (singleton_mem_graphFactors G r))).trans
            (factorMin_le (reparam D' θ₀ lamSAC) {r} (mkSingleton r a))
          rw [hmr] at h1 h2
          by_cases haL : a ∈ L
          · have h2s := hstrictSAC a haL
            have hle : factorMin θ {r} ≤ unaryCost θ r a := factorMin_le θ {r} (mkSingleton r a)
            change factorMin θ {r} ≤ θ₀ {r} (mkSingleton r a) +
              reparamDelta D' lamAC' {r} (mkSingleton r a) at h1
            change unaryCost θ r a < θ₀ {r} (mkSingleton r a) +
              reparamDelta D' lamSAC {r} (mkSingleton r a) at h2s
            linarith
          · have ha_not : mkSingleton r a ∉ I₁.rel {r} := fun h ↦
              haL (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩)
            have h1s := houtAC {r} (singleton_mem_graphFactors G r) (mkSingleton r a) ha_not
            change factorMin θ {r} + ε₁ ≤
              θ {r} (mkSingleton r a) + reparamDelta (graphDAG G) lamAC {r} (mkSingleton r a)
              at h1s
            have hΔac : reparamDelta D' lamAC' {r} (mkSingleton r a) =
                reparamDelta (graphDAG G) lamAC {r} (mkSingleton r a) :=
              reparamDelta_restrictMsg hGEsub lamAC {r} (mkSingleton r a)
            change factorMin θ {r} ≤ θ₀ {r} (mkSingleton r a) +
              reparamDelta D' lamSAC {r} (mkSingleton r a) at h2
            rw [hΔac, hθr]
            rw [unaryCost_eq_cost] at hθr ⊢
            linarith
        rw [← dualBound_extendCost (subset_tripletClosure F T) θ]
        exact Finset.sum_lt_sum (fun α hα ↦ by
            rw [le_factorMin_iff]
            intro x
            change factorMin θ₀ α ≤ θ₀ α x + reparamDelta D' ((2 : ℝ)⁻¹ • (lamAC' + lamSAC)) α x
            rw [reparamDelta_smul, reparamDelta_add]
            have h1 := hminAC' α hα x
            have h2 := (hminSAC α hα).trans (factorMin_le (reparam D' θ₀ lamSAC) α x)
            change factorMin θ₀ α ≤ θ₀ α x + reparamDelta D' lamAC' α x at h1
            change factorMin θ₀ α ≤ θ₀ α x + reparamDelta D' lamSAC α x at h2
            linarith)
          ⟨{r}, hGsubF' (singleton_mem_graphFactors G r), hlt_r⟩
  · left
    refine ⟨hne, ?_⟩
    obtain ⟨lamAC, ε₁, hε₁, hminAC, houtAC⟩ := jac_reparam_eps (graphDAG G) θ hε
    let D := hasseDAG F hF
    let lam := restrictMsg (graphDAG G) lamAC
    have hEsub : (graphDAG G).edges ⊆ D.edges := hasseEdges_mono hFG
    have hminD : ∀ α ∈ D.factors, factorMin θ α ≤ factorMin (reparam D θ lam) α := by
      intro α _
      rw [le_factorMin_iff]
      intro x
      change factorMin θ α ≤ θ α x + reparamDelta D lam α x
      rw [reparamDelta_restrictMsg hEsub]
      by_cases hαG : α ∈ graphFactors G
      · exact (hminAC α hαG).trans (factorMin_le _ α x)
      · rw [reparamDelta_of_not_mem (graphDAG G) lamAC hαG x, add_zero]
        exact factorMin_le θ α x
    have hnotAll : ∃ α ∈ graphFactors G, I₁.rel α = ∅ := by
      rw [isNonemptyCSP_iff] at hne
      push Not at hne
      exact hne
    obtain ⟨α₀, hα₀G, hα₀_emp⟩ := hnotAll
    have hlt_α₀ : factorMin θ α₀ < factorMin (reparam D θ lam) α₀ := by
      obtain ⟨x, hx⟩ := exists_eq_factorMin (reparam D θ lam) α₀
      rw [← hx]
      have hxnot : x ∉ I₁.rel α₀ := by rw [hα₀_emp]; exact Set.notMem_empty x
      have hout := houtAC α₀ hα₀G x hxnot
      change factorMin θ α₀ + ε₁ ≤
        θ α₀ x + reparamDelta (graphDAG G) lamAC α₀ x at hout
      change factorMin θ α₀ < θ α₀ x + reparamDelta D lam α₀ x
      rw [reparamDelta_restrictMsg hEsub]
      linarith
    exact ⟨lam, hminD, Finset.sum_lt_sum (fun α hα ↦ hminD α hα) ⟨α₀, hFG hα₀G, hlt_α₀⟩⟩

end Theorem6

end Papers.arxiv_2605_13392

end
