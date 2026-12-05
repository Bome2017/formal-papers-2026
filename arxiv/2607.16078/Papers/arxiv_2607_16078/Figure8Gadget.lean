module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Scheder, Johannes Tantow, "Solving
   Stackelberg Vertex Cover on trees using split and join", arXiv:2607.16078,
   https://arxiv.org/abs/2607.16078. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16078.SplitJoin
import Papers.arxiv_2607_16078.LCABase
import Papers.arxiv_2607_16078.TreeLPTime
import Mathlib.Tactic.Linarith

/-!
# Figure 8 Partition Gadget for Single-Commitment Stackelberg-VC (Section 5)

This module formalizes the Figure 8 branch gadget and star-of-branches tree used in the proof of
Theorem `NPCommitment` (Section 5, lines 966–1001 of Dominik Scheder and Johannes Tantow, *Solving
Stackelberg Vertex Cover on trees using split and join*, `arXiv:2607.16078`).

## Main definitions

* `Papers.arxiv_2607_16078.BranchVertex`, `branchGraph`, `branchP`, `branchW`: the 6-vertex
  branch gadget of Figure 8 (`v — b(a) — c(2a) — {π, d(a/2) — π'}`).
* `Papers.arxiv_2607_16078.Figure8Vertex`, `figure8Graph`, `figure8P`, `figure8W`: the full
  Figure 8 tree of `n` branches sharing root `v`.

## Main results

* `Papers.arxiv_2607_16078.optRev_branch_yes_eq_zero`, `optRev_branch_yes_eq_pos`,
  `optRev_branch_yes_eq_bot`, `optRev_branch_yes_eq`: exact branch optimum under
  `Commitment.singletonYes .v` as a function of the split root weight `x`.
* `Papers.arxiv_2607_16078.figure8Graph_isTree`: `figure8Graph n` is a tree.
* `Papers.arxiv_2607_16078.figure8_optRev_ge_three_quarters_iff`: verbatim unscaled Figure 8
  equivalence (`optRev ≥ (3 / 4) * S ↔ ∃ I, 2 * ∑_{i ∈ I} a_i = S`).
* `Papers.arxiv_2607_16078.figure8_uncommitted_strictly_better`: formalization of the Section 5
  remark (line 999) showing that leaving `v` uncommitted yields revenue `S > (3 / 4) * S`.
-/

public section

namespace Papers.arxiv_2607_16078

open scoped ENNReal NNReal BigOperators
open SimpleGraph

/-! ### Single-Branch Gadget of Figure 8 (lines 968–993) -/

section BranchGadget

/-- The 6 vertices of a single Figure 8 branch: `v — b — c — {π, d — π'}`. -/
inductive BranchVertex : Type
  | v | b | c | pi | d | pi'
  deriving DecidableEq, Repr

instance : Fintype BranchVertex :=
  ⟨⟨[BranchVertex.v, .b, .c, .pi, .d, .pi'], by decide⟩, fun x => by cases x <;> decide⟩

/-- Adjacency relation of a single Figure 8 branch. -/
@[expose] def branchAdj : BranchVertex → BranchVertex → Prop
  | .v, .b | .b, .v => True
  | .b, .c | .c, .b => True
  | .c, .pi | .pi, .c => True
  | .c, .d | .d, .c => True
  | .d, .pi' | .pi', .d => True
  | _, _ => False

instance : DecidableRel branchAdj := fun x y => by
  cases x <;> cases y <;> first | exact isTrue trivial | exact isFalse id

/-- The 6-vertex branch tree of Figure 8. -/
def branchGraph : SimpleGraph BranchVertex where
  Adj := branchAdj
  symm := ⟨fun x y h => by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h => by cases x <;> exact h⟩

instance : DecidableRel branchGraph.Adj := fun x y =>
  inferInstanceAs (Decidable (branchAdj x y))

/-- The two priceable vertices `{π, π'}` of a single Figure 8 branch. -/
def branchP : Finset BranchVertex := {.pi, .pi'}

/-- Vertex weights of a Figure 8 branch with scale `a` and split root weight `x`:
`w(v) = x`, `w(b) = a`, `w(c) = 2a`, `w(d) = a / 2`, and `0` on priceable vertices. -/
noncomputable def branchW (a x : ℝ≥0) : BranchVertex → ℝ≥0
  | .v => x
  | .b => a
  | .c => 2 * a
  | .d => a / 2
  | .pi => 0
  | .pi' => 0

private lemma branch_adj_vb : branchGraph.Adj .v .b := trivial
private lemma branch_adj_bc : branchGraph.Adj .b .c := trivial
private lemma branch_adj_cpi : branchGraph.Adj .c .pi := trivial
private lemma branch_adj_cd : branchGraph.Adj .c .d := trivial
private lemma branch_adj_dpi' : branchGraph.Adj .d .pi' := trivial

private lemma branch_isVC_iff (X : Finset BranchVertex) :
    branchGraph.IsVertexCover (X : Set BranchVertex) ↔
      (.v ∈ X ∨ .b ∈ X) ∧ (.b ∈ X ∨ .c ∈ X) ∧ (.c ∈ X ∨ .pi ∈ X) ∧
      (.c ∈ X ∨ .d ∈ X) ∧ (.d ∈ X ∨ .pi' ∈ X) := by
  constructor
  · intro h
    exact ⟨h branch_adj_vb, h branch_adj_bc, h branch_adj_cpi, h branch_adj_cd, h branch_adj_dpi'⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩ x y hxy
    simp only [Finset.mem_coe]
    cases x <;> cases y <;> simp only [branchGraph, branchAdj] at hxy <;> tauto

private lemma combinedWeight_eq_zero_of_erase_le {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {P : Finset V} {w : V → ℝ≥0} {q : Pricing V} {X : Finset V} {u : V}
    (hMin : IsMinVertexCover G (combinedWeight P w q) X)
    (hFin : vcWeight (combinedWeight P w q) X < ⊤) (hu : u ∈ X)
    (hcov : G.IsVertexCover ((X.erase u : Finset V) : Set V)) :
    combinedWeight P w q u = 0 := by
  have hle := hMin.min_le (X.erase u) hcov
  have hsub : vcWeight (combinedWeight P w q) (X.erase u) < ⊤ :=
    lt_of_le_of_lt (vcWeight_mono_set (Finset.erase_subset _ _)) hFin
  rw [vcWeight_eq_sum] at hsub
  rw [vcWeight_eq_sum, vcWeight_eq_sum, ← Finset.add_sum_erase _ _ hu] at hle
  have hle' : combinedWeight P w q u + ∑ v ∈ X.erase u, combinedWeight P w q v ≤
      0 + ∑ v ∈ X.erase u, combinedWeight P w q v := by simpa only [zero_add] using hle
  exact le_antisymm (ENNReal.le_of_add_le_add_right hsub.ne hle') bot_le

private lemma combinedWeight_le_of_swap {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {P : Finset V} {w : V → ℝ≥0} {q : Pricing V} {X : Finset V} {u v : V}
    (hMin : IsMinVertexCover G (combinedWeight P w q) X)
    (hFin : vcWeight (combinedWeight P w q) X < ⊤) (hu : u ∈ X) (hv : v ∉ X)
    (hcov : G.IsVertexCover ((insert v (X.erase u) : Finset V) : Set V)) :
    combinedWeight P w q u ≤ combinedWeight P w q v := by
  have hle := hMin.min_le (insert v (X.erase u)) hcov
  have hsub : vcWeight (combinedWeight P w q) (X.erase u) < ⊤ :=
    lt_of_le_of_lt (vcWeight_mono_set (Finset.erase_subset _ _)) hFin
  rw [vcWeight_eq_sum] at hsub
  have hvNot : v ∉ X.erase u := fun h => hv (Finset.mem_erase.mp h).2
  rw [vcWeight_eq_sum, vcWeight_eq_sum, ← Finset.add_sum_erase _ _ hu,
    Finset.sum_insert hvNot] at hle
  exact ENNReal.le_of_add_le_add_right hsub.ne hle

private lemma branch_pi_zero_of_c_mem {a x : ℝ≥0} {q : Pricing BranchVertex}
    {X : Finset BranchVertex}
    (hMin : IsMinVertexCover branchGraph (combinedWeight branchP (branchW a x) q) X)
    (hFin : vcWeight (combinedWeight branchP (branchW a x) q) X < ⊤)
    (hSell : ∀ u ∈ branchP, q u < ⊤ → u ∈ X) (hc : .c ∈ X) :
    (q .pi).toNNReal = 0 := by
  by_cases htop : q .pi = ⊤
  · simp [htop]
  · have hpiX : .pi ∈ X := hSell .pi (by simp [branchP]) (lt_top_iff_ne_top.mpr htop)
    have hcov' : branchGraph.IsVertexCover ((X.erase .pi : Finset BranchVertex) : Set _) := by
      rw [branch_isVC_iff]
      have hX := (branch_isVC_iff X).mp hMin.isCover
      refine ⟨?_, ?_, Or.inl (Finset.mem_erase.mpr ⟨by decide, hc⟩), ?_, ?_⟩
      · exact hX.1.imp (fun h => Finset.mem_erase.mpr ⟨by decide, h⟩)
          (fun h => Finset.mem_erase.mpr ⟨by decide, h⟩)
      · exact hX.2.1.imp (fun h => Finset.mem_erase.mpr ⟨by decide, h⟩)
          (fun h => Finset.mem_erase.mpr ⟨by decide, h⟩)
      · exact hX.2.2.2.1.imp (fun h => Finset.mem_erase.mpr ⟨by decide, h⟩)
          (fun h => Finset.mem_erase.mpr ⟨by decide, h⟩)
      · exact hX.2.2.2.2.imp (fun h => Finset.mem_erase.mpr ⟨by decide, h⟩)
          (fun h => Finset.mem_erase.mpr ⟨by decide, h⟩)
    have h0 := combinedWeight_eq_zero_of_erase_le hMin hFin hpiX hcov'
    rw [combinedWeight_of_mem (by simp [branchP])] at h0
    simp [h0]

private lemma branch_pi'_le_half_of_c_mem {a x : ℝ≥0} {q : Pricing BranchVertex}
    {X : Finset BranchVertex}
    (hMin : IsMinVertexCover branchGraph (combinedWeight branchP (branchW a x) q) X)
    (hFin : vcWeight (combinedWeight branchP (branchW a x) q) X < ⊤)
    (hSell : ∀ u ∈ branchP, q u < ⊤ → u ∈ X) (hc : .c ∈ X) :
    (q .pi').toNNReal ≤ a / 2 := by
  by_cases htop : q .pi' = ⊤
  · simp [htop]
  · have hpi'X : .pi' ∈ X := hSell .pi' (by simp [branchP]) (lt_top_iff_ne_top.mpr htop)
    by_cases hd : .d ∈ X
    · have hcov' : branchGraph.IsVertexCover ((X.erase .pi' : Finset BranchVertex) : Set _) := by
        rw [branch_isVC_iff]
        have hX := (branch_isVC_iff X).mp hMin.isCover
        refine ⟨?_, ?_, Or.inl (Finset.mem_erase.mpr ⟨by decide, hc⟩),
          Or.inl (Finset.mem_erase.mpr ⟨by decide, hc⟩),
          Or.inl (Finset.mem_erase.mpr ⟨by decide, hd⟩)⟩
        · exact hX.1.imp (fun h => Finset.mem_erase.mpr ⟨by decide, h⟩)
            (fun h => Finset.mem_erase.mpr ⟨by decide, h⟩)
        · exact hX.2.1.imp (fun h => Finset.mem_erase.mpr ⟨by decide, h⟩)
            (fun h => Finset.mem_erase.mpr ⟨by decide, h⟩)
      have h0 := combinedWeight_eq_zero_of_erase_le hMin hFin hpi'X hcov'
      rw [combinedWeight_of_mem (by simp [branchP])] at h0
      simp [h0]
    · have hcov' : branchGraph.IsVertexCover ((insert .d (X.erase .pi') : Finset _) : Set _) := by
        rw [branch_isVC_iff]
        have hX := (branch_isVC_iff X).mp hMin.isCover
        have hsub : ∀ u ∈ X, u ≠ .pi' → u ∈ insert .d (X.erase .pi') := fun u hu hne =>
          Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hu⟩)
        refine ⟨?_, ?_, Or.inl (hsub .c hc (by decide)),
          Or.inl (hsub .c hc (by decide)), Or.inl (Finset.mem_insert_self _ _)⟩
        · exact hX.1.imp (fun h => hsub .v h (by decide)) (fun h => hsub .b h (by decide))
        · exact hX.2.1.imp (fun h => hsub .b h (by decide)) (fun h => hsub .c h (by decide))
      have hqle := combinedWeight_le_of_swap hMin hFin hpi'X hd hcov'
      rw [combinedWeight_of_mem (by simp [branchP]),
        combinedWeight_of_notMem (by simp [branchP])] at hqle
      dsimp only [branchW] at hqle
      rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal htop]
      exact hqle

private lemma branch_c_mem_of_pos {a x : ℝ≥0} (hx : 0 < x) {q : Pricing BranchVertex}
    {X : Finset BranchVertex}
    (hMin : IsMinVertexCover branchGraph (combinedWeight branchP (branchW a x) q) X)
    (hFin : vcWeight (combinedWeight branchP (branchW a x) q) X < ⊤) (hv : .v ∈ X) :
    .c ∈ X := by
  by_contra hc
  have hX := (branch_isVC_iff X).mp hMin.isCover
  have hb : .b ∈ X := hX.2.1.resolve_right hc
  have hcov' : branchGraph.IsVertexCover ((X.erase .v : Finset BranchVertex) : Set _) := by
    rw [branch_isVC_iff]
    have hsub : ∀ u ∈ X, u ≠ .v → u ∈ X.erase .v := fun u hu hne => Finset.mem_erase.mpr ⟨hne, hu⟩
    refine ⟨Or.inr (hsub .b hb (by decide)), Or.inl (hsub .b hb (by decide)), ?_, ?_, ?_⟩
    · exact hX.2.2.1.imp (fun h => hsub .c h (by decide)) (fun h => hsub .pi h (by decide))
    · exact hX.2.2.2.1.imp (fun h => hsub .c h (by decide)) (fun h => hsub .d h (by decide))
    · exact hX.2.2.2.2.imp (fun h => hsub .d h (by decide)) (fun h => hsub .pi' h (by decide))
  have h0 := combinedWeight_eq_zero_of_erase_le hMin hFin hv hcov'
  rw [combinedWeight_of_notMem (by simp [branchP])] at h0
  dsimp only [branchW] at h0
  exact hx.ne' (ENNReal.coe_eq_zero.mp h0)

private lemma branch_revenue_eq (q : Pricing BranchVertex) :
    revenue branchP q = (q .pi).toNNReal + (q .pi').toNNReal := by
  rw [revenue_eq_sum, branchP, Finset.sum_pair (by decide)]

/-- Exact branch optimum when root split weight `x = 0`: `opt = a` (achieved by pricing
`π ↦ a, π' ↦ ⊤` with cover `{v, b, π, d}`). -/
theorem optRev_branch_yes_eq_zero (a : ℝ≥0) :
    optRev branchGraph branchP (branchW a 0) (Commitment.singletonYes .v) =
      WithBot.some (a : ℝ≥0∞) := by
  apply le_antisymm
  · rw [optRev_le_iff]
    intro q hq
    obtain ⟨X, hMin, hFin, hSell, hSat⟩ := hq.exists_witness
    rw [branch_revenue_eq]
    by_cases hc : .c ∈ X
    · have hpi := branch_pi_zero_of_c_mem hMin hFin hSell hc
      have hpi' := branch_pi'_le_half_of_c_mem hMin hFin hSell hc
      rw [hpi, zero_add]
      exact WithBot.coe_le_coe.mpr (ENNReal.coe_le_coe.mpr (hpi'.trans (half_le_self bot_le)))
    · have hX := (branch_isVC_iff X).mp hMin.isCover
      have hb : .b ∈ X := hX.2.1.resolve_right hc
      have hpiX : .pi ∈ X := hX.2.2.1.resolve_left hc
      have hd : .d ∈ X := hX.2.2.2.1.resolve_left hc
      have hv : .v ∈ X := by rw [Commitment.satisfies_iff] at hSat; exact hSat.1 (by simp)
      have hpi'0 : (q .pi').toNNReal = 0 := by
        by_cases htop : q .pi' = ⊤
        · simp [htop]
        · have hpi'X : .pi' ∈ X := hSell .pi' (by simp [branchP]) (lt_top_iff_ne_top.mpr htop)
          have hcov' : branchGraph.IsVertexCover ((X.erase .pi' : Finset _) : Set _) := by
            rw [branch_isVC_iff]
            have hsub : ∀ u ∈ X, u ≠ .pi' → u ∈ X.erase .pi' := fun u hu hne =>
              Finset.mem_erase.mpr ⟨hne, hu⟩
            exact ⟨Or.inl (hsub .v hv (by decide)), Or.inl (hsub .b hb (by decide)),
              Or.inr (hsub .pi hpiX (by decide)), Or.inr (hsub .d hd (by decide)),
              Or.inl (hsub .d hd (by decide))⟩
          have h0 := combinedWeight_eq_zero_of_erase_le hMin hFin hpi'X hcov'
          rw [combinedWeight_of_mem (by simp [branchP])] at h0
          simp [h0]
      have hcovVCD : branchGraph.IsVertexCover (({.v, .c, .d} : Finset BranchVertex) : Set _) := by
        rw [branch_isVC_iff]; simp
      have hsub : ({.v, .b, .pi, .d} : Finset BranchVertex) ⊆ X := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl <;> assumption
      have hle := (vcWeight_mono_set hsub).trans (hMin.min_le {.v, .c, .d} hcovVCD)
      have hLHS : vcWeight (combinedWeight branchP (branchW a 0) q) {.v, .b, .pi, .d} =
          (a : ℝ≥0∞) + q .pi + ((a / 2 : ℝ≥0) : ℝ≥0∞) := by
        rw [vcWeight_eq_sum, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_pair (by decide)]
        rw [combinedWeight_of_notMem (by simp [branchP]),
          combinedWeight_of_notMem (by simp [branchP]),
          combinedWeight_of_mem (by simp [branchP]),
          combinedWeight_of_notMem (by simp [branchP])]
        simp [branchW, add_assoc]
      have hRHS : vcWeight (combinedWeight branchP (branchW a 0) q) {.v, .c, .d} =
          ((2 * a : ℝ≥0) : ℝ≥0∞) + ((a / 2 : ℝ≥0) : ℝ≥0∞) := by
        rw [vcWeight_eq_sum, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
        rw [combinedWeight_of_notMem (by simp [branchP]),
          combinedWeight_of_notMem (by simp [branchP]),
          combinedWeight_of_notMem (by simp [branchP])]
        simp [branchW]
      rw [hLHS, hRHS] at hle
      have hle1 : (a : ℝ≥0∞) + q .pi ≤ ((2 * a : ℝ≥0) : ℝ≥0∞) :=
        ENNReal.le_of_add_le_add_right ENNReal.coe_ne_top hle
      have h2a : ((2 * a : ℝ≥0) : ℝ≥0∞) = (a : ℝ≥0∞) + (a : ℝ≥0∞) := by
        rw [← ENNReal.coe_add, two_mul]
      rw [h2a] at hle1
      have hqle : q .pi ≤ (a : ℝ≥0∞) := ENNReal.le_of_add_le_add_left ENNReal.coe_ne_top hle1
      have hpi_fin : q .pi ≠ ⊤ := (lt_of_le_of_lt hqle ENNReal.coe_lt_top).ne
      rw [hpi'0, add_zero]
      exact WithBot.coe_le_coe.mpr (by rwa [ENNReal.coe_toNNReal hpi_fin])
  · let q : Pricing BranchVertex := fun u => if u = .pi then (a : ℝ≥0∞) else ⊤
    let X : Finset BranchVertex := {.v, .b, .pi, .d}
    have hXwt : vcWeight (combinedWeight branchP (branchW a 0) q) X =
        ((2 * a + a / 2 : ℝ≥0) : ℝ≥0∞) := by
      rw [vcWeight_eq_sum]
      dsimp only [X]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_pair (by decide)]
      rw [combinedWeight_of_notMem (by simp [branchP]),
        combinedWeight_of_notMem (by simp [branchP]),
        combinedWeight_of_mem (by simp [branchP]),
        combinedWeight_of_notMem (by simp [branchP])]
      simp only [branchW, q, ↓reduceIte, ENNReal.coe_zero, zero_add]
      push_cast; ring
    have hfeas : IsFeasiblePricing branchGraph branchP (branchW a 0)
        (Commitment.singletonYes .v) q := by
      refine isFeasiblePricing_of_witness (X := X) ⟨by rw [branch_isVC_iff]; simp [X],
        fun Y hY => ?_⟩ (by rw [hXwt]; exact ENNReal.coe_lt_top)
        (fun u huP hqu => by
          simp only [branchP, Finset.mem_insert, Finset.mem_singleton] at huP
          rcases huP with rfl | rfl
          · simp [X]
          · simp [q] at hqu)
        (by rw [Commitment.satisfies_iff]; simp [X])
      rw [hXwt]
      by_cases hpi'Y : .pi' ∈ Y
      · have htop : combinedWeight branchP (branchW a 0) q .pi' = ⊤ := by
          rw [combinedWeight_of_mem (by simp [branchP])]; simp [q]
        have hYtop : vcWeight (combinedWeight branchP (branchW a 0) q) Y = ⊤ := by
          rw [vcWeight_eq_sum]; exact ENNReal.sum_eq_top.mpr ⟨.pi', hpi'Y, htop⟩
        rw [hYtop]; exact le_top
      · have hYc := (branch_isVC_iff Y).mp hY
        have hdY : .d ∈ Y := hYc.2.2.2.2.resolve_right hpi'Y
        by_cases hcY : .c ∈ Y
        · have hsub : ({.c, .d} : Finset BranchVertex) ⊆ Y := by
            intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl <;> assumption
          refine (le_of_eq ?_).trans (vcWeight_mono_set hsub)
          rw [vcWeight_eq_sum, Finset.sum_pair (by decide),
            combinedWeight_of_notMem (by simp [branchP]),
            combinedWeight_of_notMem (by simp [branchP])]
          simp [branchW, ENNReal.coe_add]
        · have hbY : .b ∈ Y := hYc.2.1.resolve_right hcY
          have hpiY : .pi ∈ Y := hYc.2.2.1.resolve_left hcY
          have hsub : ({.b, .pi, .d} : Finset BranchVertex) ⊆ Y := by
            intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl <;> assumption
          refine (le_of_eq ?_).trans (vcWeight_mono_set hsub)
          rw [vcWeight_eq_sum, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
            combinedWeight_of_notMem (by simp [branchP]),
            combinedWeight_of_mem (by simp [branchP]),
            combinedWeight_of_notMem (by simp [branchP])]
          simp only [branchW, q, ↓reduceIte]
          push_cast; ring
    have hrev : revenue branchP q = a := by rw [branch_revenue_eq]; simp [q]
    have hle := le_optRev_of_isFeasible hfeas
    rwa [hrev] at hle

/-- Exact branch optimum when `0 < x ≤ a`: `opt = a / 2` (achieved by pricing
`π ↦ ⊤, π' ↦ a / 2` with cover `{v, c, π'}`). -/
theorem optRev_branch_yes_eq_pos {a x : ℝ≥0} (hx : 0 < x) (hxa : x ≤ a) :
    optRev branchGraph branchP (branchW a x) (Commitment.singletonYes .v) =
      WithBot.some ((a / 2 : ℝ≥0) : ℝ≥0∞) := by
  apply le_antisymm
  · rw [optRev_le_iff]
    intro q hq
    obtain ⟨X, hMin, hFin, hSell, hSat⟩ := hq.exists_witness
    have hv : .v ∈ X := by rw [Commitment.satisfies_iff] at hSat; exact hSat.1 (by simp)
    have hc : .c ∈ X := branch_c_mem_of_pos hx hMin hFin hv
    rw [branch_revenue_eq, branch_pi_zero_of_c_mem hMin hFin hSell hc, zero_add]
    exact WithBot.coe_le_coe.mpr (ENNReal.coe_le_coe.mpr
      (branch_pi'_le_half_of_c_mem hMin hFin hSell hc))
  · let q : Pricing BranchVertex := fun u => if u = .pi' then ((a / 2 : ℝ≥0) : ℝ≥0∞) else ⊤
    let X : Finset BranchVertex := {.v, .c, .pi'}
    have hXwt : vcWeight (combinedWeight branchP (branchW a x) q) X =
        ((x + 2 * a + a / 2 : ℝ≥0) : ℝ≥0∞) := by
      rw [vcWeight_eq_sum]
      dsimp only [X]
      rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      rw [combinedWeight_of_notMem (by simp [branchP]),
        combinedWeight_of_notMem (by simp [branchP]),
        combinedWeight_of_mem (by simp [branchP])]
      simp only [branchW, q, ↓reduceIte]
      push_cast; ring
    have hfeas : IsFeasiblePricing branchGraph branchP (branchW a x)
        (Commitment.singletonYes .v) q := by
      refine isFeasiblePricing_of_witness (X := X) ⟨by rw [branch_isVC_iff]; simp [X],
        fun Y hY => ?_⟩ (by rw [hXwt]; exact ENNReal.coe_lt_top)
        (fun u huP hqu => by
          simp only [branchP, Finset.mem_insert, Finset.mem_singleton] at huP
          rcases huP with rfl | rfl
          · simp [q] at hqu
          · simp [X])
        (by rw [Commitment.satisfies_iff]; simp [X])
      rw [hXwt]
      by_cases hpiY : .pi ∈ Y
      · have htop : combinedWeight branchP (branchW a x) q .pi = ⊤ := by
          rw [combinedWeight_of_mem (by simp [branchP])]; simp [q]
        have hYtop : vcWeight (combinedWeight branchP (branchW a x) q) Y = ⊤ := by
          rw [vcWeight_eq_sum]; exact ENNReal.sum_eq_top.mpr ⟨.pi, hpiY, htop⟩
        rw [hYtop]; exact le_top
      · have hYc := (branch_isVC_iff Y).mp hY
        have hcY : .c ∈ Y := hYc.2.2.1.resolve_right hpiY
        have hvb : ∃ u ∈ ({.v, .b} : Finset BranchVertex), u ∈ Y := by
          rcases hYc.1 with h | h
          · exact ⟨.v, by simp, h⟩
          · exact ⟨.b, by simp, h⟩
        have hdp : ∃ u ∈ ({.d, .pi'} : Finset BranchVertex), u ∈ Y := by
          rcases hYc.2.2.2.2 with h | h
          · exact ⟨.d, by simp, h⟩
          · exact ⟨.pi', by simp, h⟩
        obtain ⟨u1, hu1S, hu1Y⟩ := hvb
        obtain ⟨u2, hu2S, hu2Y⟩ := hdp
        have h12 : u1 ≠ u2 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu1S hu2S
          rcases hu1S with rfl | rfl <;> rcases hu2S with rfl | rfl <;> decide
        have h1c : u1 ≠ .c := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu1S
          rcases hu1S with rfl | rfl <;> decide
        have h2c : u2 ≠ .c := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu2S
          rcases hu2S with rfl | rfl <;> decide
        have hsub : ({u1, .c, u2} : Finset BranchVertex) ⊆ Y := by
          intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl <;> assumption
        have hw1 : (x : ℝ≥0∞) ≤ combinedWeight branchP (branchW a x) q u1 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu1S
          rcases hu1S with rfl | rfl
          · rw [combinedWeight_of_notMem (by simp [branchP])]; simp [branchW]
          · rw [combinedWeight_of_notMem (by simp [branchP])]
            exact ENNReal.coe_le_coe.mpr hxa
        have hw2 : ((a / 2 : ℝ≥0) : ℝ≥0∞) ≤ combinedWeight branchP (branchW a x) q u2 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu2S
          rcases hu2S with rfl | rfl
          · rw [combinedWeight_of_notMem (by simp [branchP])]; simp [branchW]
          · rw [combinedWeight_of_mem (by simp [branchP])]; simp [q]
        have hwc : ((2 * a : ℝ≥0) : ℝ≥0∞) = combinedWeight branchP (branchW a x) q .c := by
          rw [combinedWeight_of_notMem (by simp [branchP])]; rfl
        have hsum3 : vcWeight (combinedWeight branchP (branchW a x) q) {u1, .c, u2} =
            combinedWeight branchP (branchW a x) q u1 +
            combinedWeight branchP (branchW a x) q .c +
            combinedWeight branchP (branchW a x) q u2 := by
          rw [vcWeight_eq_sum, Finset.sum_insert (by simp [h1c, h12]),
            Finset.sum_pair h2c.symm, add_assoc]
        calc
          ((x + 2 * a + a / 2 : ℝ≥0) : ℝ≥0∞)
            = (x : ℝ≥0∞) + ((2 * a : ℝ≥0) : ℝ≥0∞) + ((a / 2 : ℝ≥0) : ℝ≥0∞) := by push_cast; ring
          _ ≤ combinedWeight branchP (branchW a x) q u1 +
                combinedWeight branchP (branchW a x) q .c +
                combinedWeight branchP (branchW a x) q u2 := by
              rw [← hwc]; gcongr
          _ = vcWeight (combinedWeight branchP (branchW a x) q) {u1, .c, u2} := hsum3.symm
          _ ≤ vcWeight (combinedWeight branchP (branchW a x) q) Y := vcWeight_mono_set hsub
    have hrev : revenue branchP q = a / 2 := by
      rw [branch_revenue_eq]
      simp only [q, ↓reduceIte, show (BranchVertex.pi ≠ .pi') by decide, ENNReal.toNNReal_top,
        zero_add, ENNReal.toNNReal_coe]
    have hle := le_optRev_of_isFeasible hfeas
    rwa [hrev] at hle

/-- Exact branch optimum when `x > a`: infeasible (`opt = ⊥`), because replacing `v` by `b`
strictly lowers cover weight. -/
theorem optRev_branch_yes_eq_bot {a x : ℝ≥0} (hax : a < x) :
    optRev branchGraph branchP (branchW a x) (Commitment.singletonYes .v) = ⊥ := by
  rw [optRev_eq_bot_iff]
  rintro ⟨q, hq⟩
  obtain ⟨X, hMin, hFin, _, hSat⟩ := hq.exists_witness
  have hv : .v ∈ X := by rw [Commitment.satisfies_iff] at hSat; exact hSat.1 (by simp)
  have hc : .c ∈ X := branch_c_mem_of_pos (lt_of_le_of_lt bot_le hax) hMin hFin hv
  let Y := insert .b (X.erase .v)
  have hcovY : branchGraph.IsVertexCover (Y : Set _) := by
    rw [branch_isVC_iff]
    have hX := (branch_isVC_iff X).mp hMin.isCover
    have hsub : ∀ u ∈ X, u ≠ .v → u ∈ Y := fun u hu hne =>
      Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hu⟩)
    refine ⟨Or.inr (Finset.mem_insert_self _ _), Or.inl (Finset.mem_insert_self _ _),
      Or.inl (hsub .c hc (by decide)), Or.inl (hsub .c hc (by decide)), ?_⟩
    exact hX.2.2.2.2.imp (fun h => hsub .d h (by decide)) (fun h => hsub .pi' h (by decide))
  by_cases hbX : .b ∈ X
  · have hYeq : Y = X.erase .v :=
      Finset.insert_eq_of_mem (Finset.mem_erase.mpr ⟨by decide, hbX⟩)
    have h0 := combinedWeight_eq_zero_of_erase_le hMin hFin hv (hYeq ▸ hcovY)
    rw [combinedWeight_of_notMem (by simp [branchP])] at h0
    dsimp only [branchW] at h0
    exact (lt_of_le_of_lt bot_le hax).ne' (ENNReal.coe_eq_zero.mp h0)
  · have hle' := combinedWeight_le_of_swap hMin hFin hv hbX hcovY
    rw [combinedWeight_of_notMem (by simp [branchP]),
      combinedWeight_of_notMem (by simp [branchP])] at hle'
    dsimp only [branchW] at hle'
    exact not_lt_of_ge (ENNReal.coe_le_coe.mp hle') hax

/-- Unified branch-optimum formula under `Commitment.singletonYes .v` for arbitrary `a, x : ℝ≥0`. -/
theorem optRev_branch_yes_eq (a x : ℝ≥0) :
    optRev branchGraph branchP (branchW a x) (Commitment.singletonYes .v) =
      if x = 0 then WithBot.some (a : ℝ≥0∞)
      else if x ≤ a then WithBot.some ((a / 2 : ℝ≥0) : ℝ≥0∞)
      else ⊥ := by
  by_cases hx0 : x = 0
  · subst hx0; simp [optRev_branch_yes_eq_zero]
  · by_cases hxa : x ≤ a
    · simp [hx0, hxa, optRev_branch_yes_eq_pos (pos_iff_ne_zero.mpr hx0) hxa]
    · simp [hx0, hxa, optRev_branch_yes_eq_bot (lt_of_not_ge hxa)]

end BranchGadget

/-! ### Full Figure 8 Tree and Unscaled Partition Equivalence (lines 968–1000) -/

section Figure8Tree

/-- Vertex type of the Figure 8 tree with `n` branches: `none` is the common root `v`, and
`some (i, k)` represents vertex `k` of branch `i` (`0 ↦ b_i, 1 ↦ c_i, 2 ↦ π_i, 3 ↦ d_i,
4 ↦ π'_i`). -/
abbrev Figure8Vertex (n : ℕ) := Option (Fin n × Fin 5)

/-- Adjacency relation of the `n`-branch Figure 8 tree. -/
@[expose] def figure8Adj {n : ℕ} : Figure8Vertex n → Figure8Vertex n → Prop
  | none, some (_, k) => k.val = 0
  | some (_, k), none => k.val = 0
  | some (i, k₁), some (j, k₂) =>
    i = j ∧ ((k₁.val = 0 ∧ k₂.val = 1) ∨ (k₁.val = 1 ∧ k₂.val = 0) ∨
      (k₁.val = 1 ∧ k₂.val = 2) ∨ (k₁.val = 2 ∧ k₂.val = 1) ∨
      (k₁.val = 1 ∧ k₂.val = 3) ∨ (k₁.val = 3 ∧ k₂.val = 1) ∨
      (k₁.val = 3 ∧ k₂.val = 4) ∨ (k₁.val = 4 ∧ k₂.val = 3))
  | none, none => False

instance {n : ℕ} : DecidableRel (figure8Adj (n := n)) := fun x y =>
  match x, y with
  | none, none => isFalse id
  | none, some (_, k) => inferInstanceAs (Decidable (k.val = 0))
  | some (_, k), none => inferInstanceAs (Decidable (k.val = 0))
  | some (i, k₁), some (j, k₂) =>
    inferInstanceAs (Decidable (i = j ∧ ((k₁.val = 0 ∧ k₂.val = 1) ∨ (k₁.val = 1 ∧ k₂.val = 0) ∨
      (k₁.val = 1 ∧ k₂.val = 2) ∨ (k₁.val = 2 ∧ k₂.val = 1) ∨
      (k₁.val = 1 ∧ k₂.val = 3) ∨ (k₁.val = 3 ∧ k₂.val = 1) ∨
      (k₁.val = 3 ∧ k₂.val = 4) ∨ (k₁.val = 4 ∧ k₂.val = 3))))

/-- The `n`-branch Figure 8 tree `SimpleGraph (Figure8Vertex n)`. -/
def figure8Graph (n : ℕ) : SimpleGraph (Figure8Vertex n) where
  Adj := figure8Adj
  symm := ⟨fun x y h => by
    cases x with
    | none => cases y <;> exact h
    | some p =>
      rcases p with ⟨i, k₁⟩
      cases y with
      | none => exact h
      | some q =>
        rcases q with ⟨j, k₂⟩
        rcases h with ⟨rfl, h⟩
        exact ⟨rfl, by tauto⟩⟩
  loopless := ⟨fun x h => by
    cases x with
    | none => exact h
    | some p => rcases h with ⟨_, h⟩; rcases p with ⟨i, k⟩; omega⟩

instance {n : ℕ} : DecidableRel (figure8Graph n).Adj := fun x y =>
  inferInstanceAs (Decidable (figure8Adj (n := n) x y))

/-- Priceable vertices of `figure8Graph n`: `{π_i, π'_i | i : Fin n}`. -/
def figure8P (n : ℕ) : Finset (Figure8Vertex n) :=
  Finset.univ.filter fun u =>
    (match u with
     | none => false
     | some (_, k) => k.val == 2 || k.val == 4) = true

/-- Vertex weights of `figure8Graph n` with branch scales `a : Fin n → ℝ≥0` and root weight
`wRoot : ℝ≥0`. -/
noncomputable def figure8W {n : ℕ} (a : Fin n → ℝ≥0) (wRoot : ℝ≥0) : Figure8Vertex n → ℝ≥0
  | none => wRoot
  | some (i, k) =>
    if k.val = 0 then a i
    else if k.val = 1 then 2 * a i
    else if k.val = 3 then a i / 2
    else 0

theorem figure8Graph_adj {n : ℕ} (u v : Figure8Vertex n) :
    (figure8Graph n).Adj u v ↔ figure8Adj u v := by rfl

theorem figure8Adj_none_none (n : ℕ) : ¬figure8Adj (n := n) none none := by
  simp [figure8Adj]

theorem figure8Adj_none_some {n : ℕ} (i : Fin n) (k : Fin 5) :
    figure8Adj none (some (i, k)) ↔ k.val = 0 := by rfl

theorem figure8Adj_some_none {n : ℕ} (i : Fin n) (k : Fin 5) :
    figure8Adj (some (i, k)) none ↔ k.val = 0 := by rfl

theorem figure8Adj_some_some {n : ℕ} (i j : Fin n) (k₁ k₂ : Fin 5) :
    figure8Adj (some (i, k₁)) (some (j, k₂)) ↔
      i = j ∧ ((k₁.val = 0 ∧ k₂.val = 1) ∨ (k₁.val = 1 ∧ k₂.val = 0) ∨
        (k₁.val = 1 ∧ k₂.val = 2) ∨ (k₁.val = 2 ∧ k₂.val = 1) ∨
        (k₁.val = 1 ∧ k₂.val = 3) ∨ (k₁.val = 3 ∧ k₂.val = 1) ∨
        (k₁.val = 3 ∧ k₂.val = 4) ∨ (k₁.val = 4 ∧ k₂.val = 3)) := by rfl

@[simp]
theorem not_mem_figure8P_none (n : ℕ) : (none : Figure8Vertex n) ∉ figure8P n := by
  simp [figure8P]

@[simp]
theorem mem_figure8P_some {n : ℕ} (i : Fin n) (k : Fin 5) :
    some (i, k) ∈ figure8P n ↔ k.val = 2 ∨ k.val = 4 := by
  simp [figure8P]

@[simp]
theorem figure8W_none {n : ℕ} (a : Fin n → ℝ≥0) (wRoot : ℝ≥0) :
    figure8W a wRoot none = wRoot := by rfl

@[simp]
theorem figure8W_some {n : ℕ} (a : Fin n → ℝ≥0) (wRoot : ℝ≥0) (i : Fin n) (k : Fin 5) :
    figure8W a wRoot (some (i, k)) =
      if k.val = 0 then a i
      else if k.val = 1 then 2 * a i
      else if k.val = 3 then a i / 2
      else 0 := by rfl

/-- Explicit `RootedTree` rooting of `figure8Graph n` at `none`. -/
private def figure8BranchTree {n : ℕ} (i : Fin n) : RootedTree (Figure8Vertex n) :=
  .node (some (i, ⟨0, by omega⟩)) [
    .node (some (i, ⟨1, by omega⟩)) [
      .node (some (i, ⟨2, by omega⟩)) [],
      .node (some (i, ⟨3, by omega⟩)) [
        .node (some (i, ⟨4, by omega⟩)) []]]]

private def figure8RootedTree (n : ℕ) : RootedTree (Figure8Vertex n) :=
  .node none ((List.finRange n).map figure8BranchTree)

private lemma figure8BranchTree_verts {n : ℕ} (i : Fin n) :
    (figure8BranchTree i).verts =
      [some (i, ⟨0, by omega⟩), some (i, ⟨1, by omega⟩), some (i, ⟨2, by omega⟩),
       some (i, ⟨3, by omega⟩), some (i, ⟨4, by omega⟩)] := by
  simp [figure8BranchTree, RootedTree.verts_node]

private lemma figure8BranchTree_adjRel {n : ℕ} (i : Fin n) (x y : Figure8Vertex n) :
    (figure8BranchTree i).AdjRel x y ↔
      ∃ k₁ k₂ : Fin 5, x = some (i, k₁) ∧ y = some (i, k₂) ∧
        ((k₁.val = 0 ∧ k₂.val = 1) ∨ (k₁.val = 1 ∧ k₂.val = 0) ∨
         (k₁.val = 1 ∧ k₂.val = 2) ∨ (k₁.val = 2 ∧ k₂.val = 1) ∨
         (k₁.val = 1 ∧ k₂.val = 3) ∨ (k₁.val = 3 ∧ k₂.val = 1) ∨
         (k₁.val = 3 ∧ k₂.val = 4) ∨ (k₁.val = 4 ∧ k₂.val = 3)) := by
  dsimp only [figure8BranchTree]
  simp only [RootedTree.adjRel_node_iff, List.mem_cons, List.not_mem_nil, or_false, false_or,
    or_and_right, exists_or, exists_eq_left, RootedTree.root_node, false_and, exists_false,
    or_assoc]
  constructor
  · intro h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact ⟨_, _, rfl, rfl, by simp⟩
  · rintro ⟨k₁, k₂, rfl, rfl, h⟩
    fin_cases k₁ <;> fin_cases k₂ <;> simp at h ⊢

/-- `figure8Graph n` is a tree (rooted at `none` by `figure8RootedTree n`). -/
theorem figure8Graph_isTree (n : ℕ) : (figure8Graph n).IsTree := by
  refine RootedTree.IsRootingOf.isTree (t := figure8RootedTree n) ⟨?_, ?_, ?_⟩
  · rw [figure8RootedTree, RootedTree.verts_node, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and, not_exists, not_and]
      rintro _ ⟨i, rfl⟩ hmem
      rw [figure8BranchTree_verts] at hmem
      simp at hmem
    · rw [List.flatMap_map, List.nodup_flatMap]
      refine ⟨fun i _ => ?_, ?_⟩
      · rw [figure8BranchTree_verts]; simp [List.nodup_cons]
      · rw [List.pairwise_iff_getElem]
        intro a b ha hb hab
        simp only [List.getElem_finRange, List.disjoint_iff_ne]
        intro x hx y hy hxy
        subst hxy
        rw [figure8BranchTree_verts] at hx hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
        rcases hx with rfl | rfl | rfl | rfl | rfl <;>
          rcases hy with h | h | h | h | h <;>
          simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.val_cast] at h <;> omega
  · intro u
    rw [figure8RootedTree, RootedTree.verts_node, List.mem_cons]
    cases u with
    | none => exact Or.inl rfl
    | some p =>
      right
      rcases p with ⟨i, k⟩
      refine List.mem_flatMap.mpr ⟨figure8BranchTree i,
        List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, ?_⟩
      rw [figure8BranchTree_verts]
      fin_cases k <;> simp
  · intro x y
    rw [figure8RootedTree, RootedTree.adjRel_node_iff]
    simp only [List.mem_map, List.mem_finRange, true_and, exists_exists_eq_and,
      figure8BranchTree_adjRel]
    simp only [figure8BranchTree, RootedTree.root_node]
    change _ ↔ figure8Adj x y
    cases x with
    | none =>
      cases y with
      | none => simp [figure8Adj]
      | some p =>
        rcases p with ⟨i, k⟩
        simp only [figure8Adj, reduceCtorEq, false_and, or_false, exists_false, Option.some.injEq,
          Prod.mk.injEq, true_and]
        constructor
        · rintro ⟨_, rfl, rfl⟩; rfl
        · intro hk; exact ⟨i, rfl, Fin.ext hk⟩
    | some p =>
      rcases p with ⟨i, k₁⟩
      cases y with
      | none =>
        simp only [figure8Adj, reduceCtorEq, false_and, and_false, false_or, exists_false, or_false,
          Option.some.injEq, Prod.mk.injEq, and_true]
        constructor
        · rintro ⟨_, rfl, rfl⟩; rfl
        · intro hk; exact ⟨i, rfl, Fin.ext hk⟩
      | some q =>
        rcases q with ⟨j, k₂⟩
        simp only [figure8Adj, reduceCtorEq, false_and, and_false, or_self, exists_false, false_or,
          Option.some.injEq, Prod.mk.injEq]
        constructor
        · rintro ⟨_, _, _, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, h⟩; exact ⟨rfl, h⟩
        · rintro ⟨rfl, h⟩; exact ⟨i, k₁, k₂, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, h⟩

/-- Map a `BranchVertex` into branch `i` of `Figure8Vertex n`. -/
private def branchEmbed {n : ℕ} (i : Fin n) : BranchVertex → Figure8Vertex n
  | .v => none
  | .b => some (i, ⟨0, by omega⟩)
  | .c => some (i, ⟨1, by omega⟩)
  | .pi => some (i, ⟨2, by omega⟩)
  | .d => some (i, ⟨3, by omega⟩)
  | .pi' => some (i, ⟨4, by omega⟩)

/-- The subset of `Figure8Vertex n` belonging to branch `i` (including root `none`). -/
private def figure8Part {n : ℕ} (i : Fin n) : Finset (Figure8Vertex n) :=
  Finset.univ.filter fun u =>
    (match u with
     | none => true
     | some (j, _) => decide (j = i)) = true

private lemma figure8_isSplitAt {n : ℕ} (hn : 0 < n) :
    IsSplitAt (figure8Graph n) (none : Figure8Vertex n) (figure8Part (n := n)) where
  nonempty := ⟨⟨0, hn⟩⟩
  mem_parts i := by simp [figure8Part]
  cover_verts u := by
    cases u with
    | none => exact ⟨⟨0, hn⟩, by simp [figure8Part]⟩
    | some p => exact ⟨p.1, by simp [figure8Part]⟩
  inter_eq i j hij u hu1 hu2 := by
    simp only [figure8Part, Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu2
    cases u with
    | none => rfl
    | some p =>
      simp only [decide_eq_true_eq] at hu1 hu2
      exact absurd (hu1.symm.trans hu2) hij
  cover_edges u v huv := by
    cases u with
    | none =>
      cases v with
      | none => exact False.elim huv
      | some p => exact ⟨p.1, by simp [figure8Part], by simp [figure8Part]⟩
    | some p =>
      cases v with
      | none => exact ⟨p.1, by simp [figure8Part], by simp [figure8Part]⟩
      | some q =>
        rcases huv with ⟨hEq, _⟩
        exact ⟨p.1, by simp [figure8Part], by simp [figure8Part, hEq]⟩

private def fin5ToBranch : Fin 5 → BranchVertex
  | ⟨0, _⟩ => .b
  | ⟨1, _⟩ => .c
  | ⟨2, _⟩ => .pi
  | ⟨3, _⟩ => .d
  | ⟨4, _⟩ => .pi'

private lemma fin5ToBranch_adj_iff (k₁ k₂ : Fin 5) :
    ((k₁.val = 0 ∧ k₂.val = 1) ∨ (k₁.val = 1 ∧ k₂.val = 0) ∨
     (k₁.val = 1 ∧ k₂.val = 2) ∨ (k₁.val = 2 ∧ k₂.val = 1) ∨
     (k₁.val = 1 ∧ k₂.val = 3) ∨ (k₁.val = 3 ∧ k₂.val = 1) ∨
     (k₁.val = 3 ∧ k₂.val = 4) ∨ (k₁.val = 4 ∧ k₂.val = 3)) ↔
    branchAdj (fin5ToBranch k₁) (fin5ToBranch k₂) := by
  revert k₁ k₂; decide

/-- Each part `figure8Part i` of `figure8Graph n` is isomorphic to `branchGraph`, so its optimal
revenue under root weight `x` equals `optRev branchGraph branchP (branchW (a i) x) ...`. -/
private lemma figure8_part_optRev_eq {n : ℕ} (a : Fin n → ℝ≥0) (wRoot : ℝ≥0) (i : Fin n)
    (x : ℝ≥0) :
    optRev (inducedSubgraph (figure8Graph n) (figure8Part i))
      (restrictFinset (figure8Part i) (figure8P n))
      (fun u => if u.1 = none then x else figure8W a wRoot u.1)
      ((Commitment.singletonYes (none : Figure8Vertex n)).restrictSub (figure8Part i)) =
      optRev branchGraph branchP (branchW (a i) x) (Commitment.singletonYes .v) := by
  let e : {u // u ∈ figure8Part i} ≃ BranchVertex :=
    { toFun := fun u =>
        match u.1 with
        | none => .v
        | some (_, k) => fin5ToBranch k
      invFun := fun bv => ⟨branchEmbed i bv, by cases bv <;> simp [branchEmbed, figure8Part]⟩
      left_inv := fun ⟨u, hu⟩ => by
        simp only [figure8Part, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        cases u with
        | none => rfl
        | some p =>
          rcases p with ⟨j, k⟩
          simp only [decide_eq_true_eq] at hu; subst hu
          fin_cases k <;> rfl
      right_inv := fun bv => by cases bv <;> rfl }
  refine iso_optRev_eq e ?_ (fun u => ?_) (fun u => ?_) (fun u => ?_) (fun u => ?_)
  · intro u₁ u₂
    change figure8Adj u₁.1 u₂.1 ↔ branchAdj (e u₁) (e u₂)
    rcases u₁ with ⟨u₁, hu₁⟩; rcases u₂ with ⟨u₂, hu₂⟩
    simp only [figure8Part, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
    cases u₁ with
    | none =>
      cases u₂ with
      | none => simp [e, figure8Adj, branchAdj]
      | some p =>
        rcases p with ⟨j, k⟩; simp only [decide_eq_true_eq] at hu₂; subst hu₂
        fin_cases k <;> simp [e, figure8Adj, fin5ToBranch, branchAdj]
    | some p =>
      rcases p with ⟨j₁, k₁⟩; simp only [decide_eq_true_eq] at hu₁; subst hu₁
      cases u₂ with
      | none => fin_cases k₁ <;> simp [e, figure8Adj, fin5ToBranch, branchAdj]
      | some q =>
        rcases q with ⟨j₂, k₂⟩; simp only [decide_eq_true_eq] at hu₂; subst hu₂
        simpa [e, figure8Adj] using fin5ToBranch_adj_iff k₁ k₂
  · rcases u with ⟨u, hu⟩
    simp only [figure8Part, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    cases u with
    | none => simp [e, figure8P, branchP]
    | some p =>
      rcases p with ⟨j, k⟩; simp only [decide_eq_true_eq] at hu; subst hu
      fin_cases k <;> simp [e, figure8P, fin5ToBranch, branchP]
  · rcases u with ⟨u, hu⟩
    simp only [figure8Part, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    cases u with
    | none => simp [e, branchW]
    | some p =>
      rcases p with ⟨j, k⟩; simp only [decide_eq_true_eq] at hu; subst hu
      fin_cases k <;> simp [e, figure8W, fin5ToBranch, branchW]
  · rcases u with ⟨u, hu⟩
    simp only [Commitment.mem_restrictSub_yes, Commitment.singletonYes_yes, Finset.mem_singleton]
    cases u with
    | none => simp [e]
    | some p =>
      rcases p with ⟨j, k⟩
      fin_cases k <;> simp [e, fin5ToBranch]
  · simp [Commitment.mem_restrictSub_no]

/-- **Verbatim unscaled Figure 8 Partition Equivalence (Section 5, lines 968–997 of
`arXiv:2607.16078`)**: on the `n`-branch Figure 8 tree with branch scales `a : Fin n → ℝ≥0`,
total sum `S = ∑ i, a i`, and root weight `w(v) = S / 2`, optimal revenue under commitment `{v}`
is at least `(3 / 4) * S` if and only if there is a subset `I : Finset (Fin n)` with
`2 * ∑ i ∈ I, a i = S`. -/
theorem figure8_optRev_ge_three_quarters_iff {n : ℕ} (a : Fin n → ℝ≥0) :
    let S : ℝ≥0 := ∑ i : Fin n, a i
    WithBot.some (((3 / 4 : ℝ≥0) * S : ℝ≥0) : ℝ≥0∞) ≤
      optRev (figure8Graph n) (figure8P n) (figure8W a (S / 2))
        (Commitment.singletonYes (none : Figure8Vertex n)) ↔
    ∃ I : Finset (Fin n), 2 * (∑ i ∈ I, a i) = S := by
  intro S
  by_cases hn : n = 0
  · subst hn
    have hS : S = 0 := by simp [S]
    rw [hS, mul_zero]
    constructor
    · intro _; exact ⟨∅, by simp⟩
    · intro _
      have hfeas : IsFeasiblePricing (figure8Graph 0) (figure8P 0) (figure8W a (0 / 2))
          (Commitment.singletonYes none) (fun _ => ⊤) := by
        refine isFeasiblePricing_of_witness (X := {none})
          ⟨fun {u} {v} huv => by
              cases u with
              | none =>
                cases v with
                | none => exact False.elim huv
                | some p => exact Fin.elim0 p.1
              | some p => exact Fin.elim0 p.1,
           fun Y _ => by
            rw [vcWeight_eq_sum, Finset.sum_singleton,
              combinedWeight_of_notMem (by simp [figure8P])]
            simp [figure8W]⟩
          (by rw [vcWeight_eq_sum, Finset.sum_singleton,
                combinedWeight_of_notMem (by simp [figure8P])]
              simp [figure8W])
          (fun u huP _ => by
            cases u with
            | none => simp [figure8P] at huP
            | some p => exact Fin.elim0 p.1)
          (by rw [Commitment.satisfies_iff]; simp)
      have hrev : revenue (figure8P 0) (fun _ => ⊤) = 0 := by
        rw [revenue_eq_sum]
        exact Finset.sum_eq_zero fun u _ => by simp
      have hle := le_optRev_of_isFeasible hfeas
      rwa [hrev] at hle
  · have hnPos : 0 < n := Nat.pos_of_ne_zero hn
    have hSplit := figure8_isSplitAt hnPos
    have hBip : (figure8Graph n).IsBipartite := (figure8Graph_isTree n).isBipartite
    have hOpt := optRev_split_at_fixed_price_cut hBip hSplit (figure8P n) (figure8W a (S / 2))
      (Commitment.singletonYes none) (by simp [figure8P]) (Commitment.hasAt_singletonYes none)
    have hOpt' : optRev (figure8Graph n) (figure8P n) (figure8W a (S / 2))
        (Commitment.singletonYes none) =
        ⨆ (xs : Fin n → ℝ≥0) (_ : ∑ i : Fin n, xs i = S / 2),
          ∑ i : Fin n, optRev branchGraph branchP (branchW (a i) (xs i))
            (Commitment.singletonYes .v) := by
      rw [hOpt]
      refine iSup_congr fun xs => iSup_congr fun _ => Finset.sum_congr rfl fun i _ => ?_
      exact figure8_part_optRev_eq a (S / 2) i (xs i)
    rw [hOpt']
    constructor
    · intro hle
      let validSubsets : Finset (Finset (Fin n)) :=
        Finset.univ.filter fun I => 2 * (∑ i ∈ I, a i) ≤ S
      have hEmptyMem : (∅ : Finset (Fin n)) ∈ validSubsets := by simp [validSubsets]
      let fVal : Finset (Fin n) → ℝ≥0 := fun I => S / 2 + (∑ i ∈ I, a i) / 2
      have hbound : ⨆ (xs : Fin n → ℝ≥0) (_ : ∑ i : Fin n, xs i = S / 2),
          ∑ i : Fin n, optRev branchGraph branchP (branchW (a i) (xs i))
            (Commitment.singletonYes .v) ≤
          ⨆ I ∈ validSubsets, WithBot.some ((fVal I : ℝ≥0) : ℝ≥0∞) := by
        refine iSup₂_le fun xs hxs => ?_
        by_cases hall : ∀ i : Fin n, xs i ≤ a i
        · let I : Finset (Fin n) := Finset.univ.filter fun i => xs i = 0
          have hcomp : ∑ i ∈ Iᶜ, xs i = S / 2 := by
            rw [← hxs, ← Finset.sum_add_sum_compl I xs]
            have hI0 : ∑ i ∈ I, xs i = 0 :=
              Finset.sum_eq_zero fun i hi => (Finset.mem_filter.mp hi).2
            rw [hI0, zero_add]
          have hcomp_le : S / 2 ≤ ∑ i ∈ Iᶜ, a i := by
            rw [← hcomp]; exact Finset.sum_le_sum fun i _ => hall i
          have hSumSplit : ∑ i ∈ I, a i + ∑ i ∈ Iᶜ, a i = S :=
            Finset.sum_add_sum_compl I a
          have hI_mem : I ∈ validSubsets := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have h1 : (∑ i ∈ I, a i : ℝ) + ∑ i ∈ Iᶜ, a i = S := by exact_mod_cast hSumSplit
            have h2 : (S : ℝ) / 2 ≤ ∑ i ∈ Iᶜ, a i := by exact_mod_cast hcomp_le
            have h3 : 2 * (∑ i ∈ I, a i : ℝ) ≤ S := by linarith
            exact_mod_cast h3
          have hbranch_sum : ∑ i : Fin n,
              optRev branchGraph branchP (branchW (a i) (xs i)) (Commitment.singletonYes .v) =
              WithBot.some (((∑ i : Fin n, if i ∈ I then a i else a i / 2 : ℝ≥0) : ℝ≥0∞)) := by
            have hterm : ∀ i : Fin n,
                optRev branchGraph branchP (branchW (a i) (xs i)) (Commitment.singletonYes .v) =
                  WithBot.some (((if i ∈ I then a i else a i / 2 : ℝ≥0) : ℝ≥0∞)) := fun i => by
              rw [optRev_branch_yes_eq]
              by_cases hxi : xs i = 0
              · have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi⟩
                simp [hxi, hiI]
              · have hiNotI : i ∉ I := fun h => hxi (Finset.mem_filter.mp h).2
                simp [hxi, hiNotI, hall i]
            rw [Finset.sum_congr rfl fun i _ => hterm i]
            have hcoe : ∀ (s : Finset (Fin n)) (g : Fin n → ℝ≥0),
                ∑ i ∈ s, (WithBot.some ((g i : ℝ≥0∞))) =
                  WithBot.some ((∑ i ∈ s, g i : ℝ≥0) : ℝ≥0∞) := fun s g => by
              classical
              induction s using Finset.induction with
              | empty => simp
              | insert j t hj ih =>
                rw [Finset.sum_insert hj, Finset.sum_insert hj, ih]
                simp [WithBot.coe_add, ENNReal.coe_add]
            exact hcoe Finset.univ _
          have hval_eq : (∑ i : Fin n, if i ∈ I then a i else a i / 2) = fVal I := by
            have hsplit : (∑ i : Fin n, if i ∈ I then a i else a i / 2) =
                ∑ i ∈ I, a i + ∑ i ∈ Iᶜ, a i / 2 := by
              rw [← Finset.sum_add_sum_compl I (fun i => if i ∈ I then a i else a i / 2)]
              congr 1
              · exact Finset.sum_congr rfl fun i hi => by simp [hi]
              · exact Finset.sum_congr rfl fun i hi => by
                  have hnot : i ∉ I := Finset.mem_compl.mp hi
                  simp [hnot]
            rw [hsplit]
            ext
            have h1 : (∑ i ∈ I, (a i : ℝ)) + ∑ i ∈ Iᶜ, (a i : ℝ) = S := by
              have := congrArg NNReal.toReal hSumSplit; simpa using this
            have hdiv : (∑ i ∈ Iᶜ, (a i : ℝ) / 2) = (∑ i ∈ Iᶜ, (a i : ℝ)) / 2 := by
              simp only [div_eq_mul_inv, ← Finset.sum_mul]
            push_cast [fVal]
            rw [hdiv]
            linarith
          rw [hbranch_sum, hval_eq]
          exact le_iSup₂_of_le I hI_mem le_rfl
        · push Not at hall
          obtain ⟨i₀, hi₀⟩ := hall
          have hbot : optRev branchGraph branchP (branchW (a i₀) (xs i₀))
              (Commitment.singletonYes .v) = ⊥ := optRev_branch_yes_eq_bot hi₀
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hbot, WithBot.bot_add]
          exact bot_le
      have hfin : WithBot.some (((3 / 4 : ℝ≥0) * S : ℝ≥0) : ℝ≥0∞) ≤
          ⨆ I ∈ validSubsets, WithBot.some ((fVal I : ℝ≥0) : ℝ≥0∞) := hle.trans hbound
      obtain ⟨I, hImem, hImax⟩ := Finset.exists_max_image validSubsets fVal ⟨∅, hEmptyMem⟩
      have hsup_le : (⨆ J ∈ validSubsets, WithBot.some ((fVal J : ℝ≥0) : ℝ≥0∞)) ≤
          WithBot.some ((fVal I : ℝ≥0) : ℝ≥0∞) :=
        iSup₂_le fun J hJ => WithBot.coe_le_coe.mpr (ENNReal.coe_le_coe.mpr (hImax J hJ))
      have hge : (3 / 4 : ℝ≥0) * S ≤ fVal I :=
        ENNReal.coe_le_coe.mp (WithBot.coe_le_coe.mp (hfin.trans hsup_le))
      have hleI : 2 * (∑ i ∈ I, a i) ≤ S := (Finset.mem_filter.mp hImem).2
      refine ⟨I, ?_⟩
      ext
      have h1 : (3 / 4 : ℝ) * (S : ℝ) ≤ (S : ℝ) / 2 + (∑ i ∈ I, a i : ℝ) / 2 := by
        simpa [fVal] using (NNReal.coe_le_coe.mpr hge)
      have h2 : 2 * (∑ i ∈ I, a i : ℝ) ≤ S := by exact_mod_cast hleI
      push_cast
      linarith
    · rintro ⟨I, hI⟩
      let xs : Fin n → ℝ≥0 := fun i => if i ∈ I then 0 else a i
      have hxs : ∑ i : Fin n, xs i = S / 2 := by
        have hsplit : ∑ i : Fin n, xs i = ∑ i ∈ Iᶜ, a i := by
          rw [← Finset.sum_add_sum_compl I xs]
          have h0 : ∑ i ∈ I, xs i = 0 := Finset.sum_eq_zero fun i hi => by simp [xs, hi]
          rw [h0, zero_add]
          exact Finset.sum_congr rfl fun i hi => by
            have hnot : i ∉ I := Finset.mem_compl.mp hi
            simp [xs, hnot]
        rw [hsplit]
        ext
        have h1 : (∑ i ∈ I, (a i : ℝ)) + ∑ i ∈ Iᶜ, (a i : ℝ) = (S : ℝ) := by
          rw [← NNReal.coe_sum, ← NNReal.coe_sum, ← NNReal.coe_add]
          exact congrArg NNReal.toReal (Finset.sum_add_sum_compl I a)
        have h2 : 2 * (∑ i ∈ I, (a i : ℝ)) = (S : ℝ) := by
          rw [← NNReal.coe_sum, ← NNReal.coe_ofNat 2, ← NNReal.coe_mul]
          exact congrArg NNReal.toReal hI
        push_cast
        linarith
      refine le_iSup₂_of_le xs hxs ?_
      have hterm : ∀ i : Fin n,
          WithBot.some (((if i ∈ I then a i else a i / 2 : ℝ≥0) : ℝ≥0∞)) ≤
            optRev branchGraph branchP (branchW (a i) (xs i)) (Commitment.singletonYes .v) := by
        intro i
        rw [optRev_branch_yes_eq]
        by_cases hi : i ∈ I
        · simp [xs, hi]
        · by_cases ha0 : a i = 0
          · simp [xs, hi, ha0]
          · simp [xs, hi, ha0]
      have hsum_le : ∑ i : Fin n,
          WithBot.some (((if i ∈ I then a i else a i / 2 : ℝ≥0) : ℝ≥0∞)) ≤
          ∑ i : Fin n, optRev branchGraph branchP (branchW (a i) (xs i))
            (Commitment.singletonYes .v) :=
        Finset.sum_le_sum fun i _ => hterm i
      have hcoe : ∀ (s : Finset (Fin n)) (g : Fin n → ℝ≥0),
          ∑ i ∈ s, WithBot.some ((g i : ℝ≥0∞)) = WithBot.some ((∑ i ∈ s, g i : ℝ≥0) : ℝ≥0∞) := by
        intro s g; classical
        induction s using Finset.induction with
        | empty => simp
        | insert j t hj ih =>
          rw [Finset.sum_insert hj, Finset.sum_insert hj, ih]
          simp [WithBot.coe_add, ENNReal.coe_add]
      rw [hcoe] at hsum_le
      have heq : (3 / 4 : ℝ≥0) * S = ∑ i : Fin n, if i ∈ I then a i else a i / 2 := by
        have hsplit : (∑ i : Fin n, if i ∈ I then a i else a i / 2) =
            ∑ i ∈ I, a i + ∑ i ∈ Iᶜ, a i / 2 := by
          rw [← Finset.sum_add_sum_compl I (fun i => if i ∈ I then a i else a i / 2)]
          congr 1
          · exact Finset.sum_congr rfl fun i hi => by simp [hi]
          · exact Finset.sum_congr rfl fun i hi => by
              have hnot : i ∉ I := Finset.mem_compl.mp hi; simp [hnot]
        rw [hsplit]
        ext
        have h1 : (∑ i ∈ I, (a i : ℝ)) + ∑ i ∈ Iᶜ, (a i : ℝ) = (S : ℝ) := by
          rw [← NNReal.coe_sum, ← NNReal.coe_sum, ← NNReal.coe_add]
          exact congrArg NNReal.toReal (Finset.sum_add_sum_compl I a)
        have h2 : 2 * (∑ i ∈ I, (a i : ℝ)) = (S : ℝ) := by
          rw [← NNReal.coe_sum, ← NNReal.coe_ofNat 2, ← NNReal.coe_mul]
          exact congrArg NNReal.toReal hI
        have hdiv : (∑ i ∈ Iᶜ, (a i : ℝ) / 2) = (∑ i ∈ Iᶜ, (a i : ℝ)) / 2 := by
          simp only [div_eq_mul_inv, ← Finset.sum_mul]
        push_cast
        rw [hdiv]
        linarith
      rw [← heq] at hsum_le
      exact hsum_le

/-- **Section 5 Remark (line 999 of `arXiv:2607.16078`)**: without the commitment to buy root `v`,
pricing `π_i ↦ a_i` and `π'_i ↦ ⊤` in every branch yields a feasible uncommitted cover `{b_i, π_i,
d_i | i}` with revenue `S = ∑ i, a_i`, strictly exceeding the committed target `(3 / 4) * S`
whenever `0 < S`. -/
theorem figure8_uncommitted_strictly_better {n : ℕ} (a : Fin n → ℝ≥0) :
    let S : ℝ≥0 := ∑ i : Fin n, a i
    WithBot.some (S : ℝ≥0∞) ≤
      optRev (figure8Graph n) (figure8P n) (figure8W a (S / 2)) Commitment.empty ∧
    (0 < S → ((3 / 4 : ℝ≥0) * S : ℝ≥0∞) < (S : ℝ≥0∞)) := by
  intro S
  refine ⟨?_, fun hS => ENNReal.coe_lt_coe.mpr (by
    rw [← NNReal.coe_lt_coe]; push_cast
    have hS' : (0 : ℝ) < S := hS
    linarith)⟩
  let q : Pricing (Figure8Vertex n) := fun u =>
    match u with
    | some (i, k) => if k.val = 2 then (a i : ℝ≥0∞) else ⊤
    | none => ⊤
  let X : Finset (Figure8Vertex n) :=
    Finset.univ.filter fun u =>
      (match u with
       | none => false
       | some (_, k) => k.val == 0 || k.val == 2 || k.val == 3) = true
  have hXwt : vcWeight (combinedWeight (figure8P n) (figure8W a (S / 2)) q) X =
      ∑ i : Fin n, (((a i : ℝ≥0∞) + (a i : ℝ≥0∞) + ((a i / 2 : ℝ≥0) : ℝ≥0∞))) := by
    rw [vcWeight_eq_sum]
    have hXeq : X = Finset.univ.biUnion fun i : Fin n =>
        ({some (i, ⟨0, by omega⟩), some (i, ⟨2, by omega⟩), some (i, ⟨3, by omega⟩)} :
          Finset (Figure8Vertex n)) := by
      ext u
      simp only [X, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_insert, Finset.mem_singleton]
      cases u with
      | none => simp
      | some p =>
        rcases p with ⟨i, k⟩
        fin_cases k <;> simp
    rw [hXeq, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_insert (by simp), Finset.sum_pair (by simp)]
      rw [combinedWeight_of_notMem (by simp [figure8P]),
        combinedWeight_of_mem (by simp [figure8P]),
        combinedWeight_of_notMem (by simp [figure8P])]
      simp [figure8W, q, add_assoc]
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
      rcases hu1 with rfl | rfl | rfl <;> rcases hu2 with h | h | h <;>
        simp only [Option.some.injEq, Prod.mk.injEq] at h <;> exact hij h.1
  have hfeas : IsFeasiblePricing (figure8Graph n) (figure8P n) (figure8W a (S / 2))
      Commitment.empty q := by
    refine isFeasiblePricing_of_witness (X := X) ⟨?_, fun Y hY => ?_⟩ ?_ ?_
      (Commitment.satisfies_empty X)
    · intro u v huv
      cases u with
      | none =>
        cases v with
        | none => exact False.elim huv
        | some p =>
          have hk0 : p.2.val = 0 := huv
          right
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hk0]⟩)
      | some p =>
        cases v with
        | none =>
          have hk0 : p.2.val = 0 := huv
          left
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hk0]⟩)
        | some q' =>
          rcases p with ⟨i, k₁⟩; rcases q' with ⟨j, k₂⟩
          rcases huv with ⟨_, h⟩
          simp only [Finset.mem_coe, X, Finset.mem_filter, Finset.mem_univ, true_and,
            Bool.or_eq_true, beq_iff_eq]
          omega
    · by_cases hpi'Y : ∃ i : Fin n, some (i, ⟨4, by omega⟩) ∈ Y
      · obtain ⟨i, hiY⟩ := hpi'Y
        have htop : combinedWeight (figure8P n) (figure8W a (S / 2)) q (some (i, ⟨4, by omega⟩)) =
            ⊤ := by
          rw [combinedWeight_of_mem (by simp [figure8P])]; simp [q]
        have hYtop : vcWeight (combinedWeight (figure8P n) (figure8W a (S / 2)) q) Y = ⊤ := by
          rw [vcWeight_eq_sum]; exact ENNReal.sum_eq_top.mpr ⟨_, hiY, htop⟩
        rw [hYtop]; exact le_top
      · push Not at hpi'Y
        rw [hXwt]
        let partY : Fin n → Finset (Figure8Vertex n) := fun i =>
          Y.filter fun u => (match u with | some (j, _) => decide (j = i) | none => false) = true
        have hbranch_le : ∀ i : Fin n,
            (a i : ℝ≥0∞) + (a i : ℝ≥0∞) + ((a i / 2 : ℝ≥0) : ℝ≥0∞) ≤
            ∑ u ∈ partY i, combinedWeight (figure8P n) (figure8W a (S / 2)) q u := by
          intro i
          have hd_adj : (figure8Graph n).Adj (some (i, ⟨3, by omega⟩)) (some (i, ⟨4, by omega⟩)) :=
            ⟨rfl, by simp⟩
          have hdY : some (i, ⟨3, by omega⟩) ∈ Y := (hY hd_adj).resolve_right (hpi'Y i)
          by_cases hcY : some (i, ⟨1, by omega⟩) ∈ Y
          · have hsub : ({some (i, ⟨1, by omega⟩), some (i, ⟨3, by omega⟩)} :
                Finset (Figure8Vertex n)) ⊆ partY i := by
              intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨by assumption, by simp⟩
            refine (le_of_eq ?_).trans (Finset.sum_le_sum_of_subset hsub)
            rw [Finset.sum_pair (by simp),
              combinedWeight_of_notMem (by simp [figure8P]),
              combinedWeight_of_notMem (by simp [figure8P])]
            simp only [figure8W, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide,
              show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide]
            rw [← ENNReal.coe_add, two_mul]
          · have hbc : (figure8Graph n).Adj (some (i, ⟨0, by omega⟩)) (some (i, ⟨1, by omega⟩)) :=
              ⟨rfl, by simp⟩
            have hcpi : (figure8Graph n).Adj (some (i, ⟨1, by omega⟩)) (some (i, ⟨2, by omega⟩)) :=
              ⟨rfl, by simp⟩
            have hbY : some (i, ⟨0, by omega⟩) ∈ Y := (hY hbc).resolve_right hcY
            have hpiY : some (i, ⟨2, by omega⟩) ∈ Y := (hY hcpi).resolve_left hcY
            have hsub : ({some (i, ⟨0, by omega⟩), some (i, ⟨2, by omega⟩),
                some (i, ⟨3, by omega⟩)} : Finset (Figure8Vertex n)) ⊆ partY i := by
              intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl | rfl <;>
                exact Finset.mem_filter.mpr ⟨by assumption, by simp⟩
            refine (le_of_eq ?_).trans (Finset.sum_le_sum_of_subset hsub)
            rw [Finset.sum_insert (by simp), Finset.sum_pair (by simp),
              combinedWeight_of_notMem (by simp [figure8P]),
              combinedWeight_of_mem (by simp [figure8P]),
              combinedWeight_of_notMem (by simp [figure8P])]
            simp [figure8W, q, add_assoc]
        calc
          ∑ i : Fin n, ((a i : ℝ≥0∞) + (a i : ℝ≥0∞) + ((a i / 2 : ℝ≥0) : ℝ≥0∞))
            ≤ ∑ i : Fin n, ∑ u ∈ partY i,
                combinedWeight (figure8P n) (figure8W a (S / 2)) q u :=
              Finset.sum_le_sum fun i _ => hbranch_le i
          _ = ∑ u ∈ Finset.univ.biUnion partY,
                combinedWeight (figure8P n) (figure8W a (S / 2)) q u := by
              rw [Finset.sum_biUnion]
              intro i _ j _ hij
              change Disjoint _ _
              rw [Finset.disjoint_left]
              intro u hu1 hu2
              cases u with
              | none => simp [partY] at hu1
              | some p =>
                have h1 : p.1 = i := by simpa [partY] using (Finset.mem_filter.mp hu1).2
                have h2 : p.1 = j := by simpa [partY] using (Finset.mem_filter.mp hu2).2
                exact hij (h1.symm.trans h2)
          _ ≤ vcWeight (combinedWeight (figure8P n) (figure8W a (S / 2)) q) Y := by
              rw [vcWeight_eq_sum]
              exact Finset.sum_le_sum_of_subset (by
                intro u hu
                obtain ⟨_, _, huY⟩ := Finset.mem_biUnion.mp hu
                exact (Finset.mem_filter.mp huY).1)
    · rw [hXwt]
      exact ENNReal.sum_lt_top.mpr fun i _ =>
        ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.coe_lt_top, ENNReal.coe_lt_top⟩,
          ENNReal.coe_lt_top⟩
    · intro u _ hqu
      cases u with
      | none => simp [q] at hqu
      | some p =>
        rcases p with ⟨i, k⟩
        by_cases hk : k.val = 2
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hk]⟩
        · simp [q, hk] at hqu
  have hrev : revenue (figure8P n) q = S := by
    rw [revenue_eq_sum]
    have hPeq : figure8P n = Finset.univ.biUnion fun i : Fin n =>
        ({some (i, ⟨2, by omega⟩), some (i, ⟨4, by omega⟩)} : Finset (Figure8Vertex n)) := by
      ext u
      simp only [figure8P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_insert, Finset.mem_singleton]
      cases u with
      | none => simp
      | some p => rcases p with ⟨i, k⟩; fin_cases k <;> simp
    rw [hPeq, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_pair (by simp)]; simp [q]
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
      rcases hu1 with rfl | rfl <;> rcases hu2 with h | h <;>
        simp only [Option.some.injEq, Prod.mk.injEq] at h <;> exact hij h.1
  have hle := le_optRev_of_isFeasible hfeas
  rwa [hrev] at hle

end Figure8Tree

end Papers.arxiv_2607_16078
