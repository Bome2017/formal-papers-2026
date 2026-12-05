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

public import Papers.arxiv_2607_16078.IntPrices
import CslibFrontier.Algorithms.Lean.Simplex.LinearProgram
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith

/-!
# Linear Program Characterization, Attainment, and Small-`P` Closed Forms

This module formalizes the linear-programming characterization in Section 3 (lines 702–744 and
758) of Dominik Scheder and Johannes Tantow, *Solving Stackelberg Vertex Cover on trees using
split and join* (`arXiv:2607.16078`):

* **Weight extension `w_Q`** (lines 703–712) and the `2^{|P|}`-constraint linear program
  (lines 715–726).
* **Lemma `lem:opt-correct`** (`lp_computes_opt`, lines 734–741): exact correspondence between
  LP-feasible price vectors and pricing schemes selling all of `P` (generalized to arbitrary
  sold subsets `S ⊆ P` and commitments `C` on `P`).
* **Attainment of optimal pricings via Simplex** (`exists_opt_pricing_of_isIndepSet`), using
  `Cslib.Algorithms.Lean.Simplex.simplex_slackDictionary_spec`.
* **Closed-form solutions for `|S| ≤ 2`** (`optRev_sold_empty`, `optRev_sold_singleton`,
  `optRev_sold_pair`, line 758).

## Main definitions

* `Papers.arxiv_2607_16078.wQ`: weight function `w_Q : V → ℝ≥0∞`.
* `Papers.arxiv_2607_16078.IsLPFeasible`, `IsLPFeasibleSold`: LP feasibility predicates.
* `Papers.arxiv_2607_16078.exactSoldCommitment`: commitment forcing sold subset `S ⊆ P`.

## Main results

* `Papers.arxiv_2607_16078.isLPFeasible_iff_isFeasiblePricing` &
  `Papers.arxiv_2607_16078.lp_computes_opt` (`lem:opt-correct`).
* `Papers.arxiv_2607_16078.exists_opt_pricing_of_isIndepSet`.
* `Papers.arxiv_2607_16078.optRev_sold_empty`, `optRev_sold_singleton`, `optRev_sold_pair`.
-/

public section

namespace Papers.arxiv_2607_16078

open scoped ENNReal NNReal BigOperators
open Cslib.Algorithms.Lean.Simplex

/-! ### Weight Function `w_Q` and LP Characterization (`lem:opt-correct`) -/

section LPCharacterization

variable {V : Type*}

/-- Weight extension `w_Q : V → ℝ≥0∞` (Section 3, lines 703–712 of `arXiv:2607.16078`):
`0` on `Q`, `⊤` on `P \ Q`, and `w u` on fixed-price vertices `V \ P`. -/
def wQ [DecidableEq V] (P Q : Finset V) (w : V → ℝ≥0) (u : V) : ℝ≥0∞ :=
  if u ∈ Q then 0 else if u ∈ P then ⊤ else (w u : ℝ≥0∞)

@[simp]
theorem wQ_of_mem [DecidableEq V] {P Q : Finset V} {w : V → ℝ≥0} {u : V} (hu : u ∈ Q) :
    wQ P Q w u = 0 :=
  ite_eq_left hu

@[simp]
theorem wQ_of_mem_sdiff [DecidableEq V] {P Q : Finset V} {w : V → ℝ≥0} {u : V}
    (huP : u ∈ P) (huQ : u ∉ Q) : wQ P Q w u = ⊤ := by
  simp [wQ, huQ, huP]

@[simp]
theorem wQ_of_notMem [DecidableEq V] {P Q : Finset V} {w : V → ℝ≥0} {u : V}
    (huP : u ∉ P) (huQ : u ∉ Q) : wQ P Q w u = (w u : ℝ≥0∞) := by
  simp [wQ, huQ, huP]

/-- Monotonicity: enlarging `Q ⊆ S` lowers `w_Q` pointwise and therefore lowers `vcOpt`. -/
theorem wQ_le_of_subset [DecidableEq V] {P Q S : Finset V} (hQS : Q ⊆ S) (w : V → ℝ≥0) (u : V) :
    wQ P S w u ≤ wQ P Q w u := by
  by_cases huQ : u ∈ Q
  · simp [wQ, huQ, hQS huQ]
  · by_cases huS : u ∈ S
    · simp [wQ, huS]
    · simp [wQ, huQ, huS]

theorem vcOpt_wQ_le_of_subset [DecidableEq V] (G : SimpleGraph V) {P Q S : Finset V}
    (hQS : Q ⊆ S) (w : V → ℝ≥0) :
    vcOpt G (wQ P S w) ≤ vcOpt G (wQ P Q w) :=
  vcOpt_mono_weight (wQ_le_of_subset hQS w)

/-- Adding `Q` to any vertex cover does not change its `w_Q`-weight. -/
theorem vcWeight_wQ_union [DecidableEq V] {P Q : Finset V} (w : V → ℝ≥0) (X : Finset V) :
    vcWeight (wQ P Q w) (X ∪ Q) = vcWeight (wQ P Q w) X := by
  rw [← Finset.union_sdiff_self_eq_union, vcWeight_eq_sum, vcWeight_eq_sum,
    Finset.sum_union Finset.disjoint_sdiff]
  have h0 : ∑ u ∈ Q \ X, wQ P Q w u = 0 :=
    Finset.sum_eq_zero fun u hu => wQ_of_mem (Finset.mem_sdiff.mp hu).1
  rw [h0, add_zero]

/-- For `Q ⊆ P`, `wQ P P w` is finite on every vertex, so `vcOpt G (wQ P P w) < ⊤`. -/
theorem vcOpt_wQ_self_lt_top [Finite V] [DecidableEq V] (G : SimpleGraph V) (P : Finset V)
    (w : V → ℝ≥0) : vcOpt G (wQ P P w) < ⊤ := by
  have := Fintype.ofFinite V
  have hcov : G.IsVertexCover ((Finset.univ : Finset V) : Set V) := by
    simpa only [Finset.coe_univ] using SimpleGraph.isVertexCover_univ (G := G)
  refine lt_of_le_of_lt (vcOpt_le_of_isVertexCover hcov) ?_
  rw [vcWeight_lt_top_iff]
  intro v _
  by_cases hvP : v ∈ P
  · simp [wQ, hvP]
  · simp [wQ, hvP]

/-- If `P` is an independent set, `V \ P` is a vertex cover with finite `wQ P Q w`-weight for
every `Q ⊆ P`, hence `vcOpt G (wQ P Q w) < ⊤`. -/
theorem vcOpt_wQ_lt_top_of_isIndepSet [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {P Q : Finset V} (hInd : G.IsIndepSet (P : Set V)) (hQP : Q ⊆ P) (w : V → ℝ≥0) :
    vcOpt G (wQ P Q w) < ⊤ := by
  have := Fintype.ofFinite V
  have hcov : G.IsVertexCover (((Pᶜ : Finset V)) : Set V) := by
    rw [Finset.coe_compl]
    exact SimpleGraph.isIndepSet_compl_iff_isVertexCover.mp (by simpa using hInd)
  refine lt_of_le_of_lt (vcOpt_le_of_isVertexCover hcov) ?_
  rw [vcWeight_lt_top_iff]
  intro v hv
  have hvP : v ∉ P := Finset.mem_compl.mp hv
  have hvQ : v ∉ Q := fun h => hvP (hQP h)
  simp [wQ, hvP, hvQ]

/-- Decomposition of `vcWeight (combinedWeight P w p)` for a pricing `p` finite on `S ⊆ P` and
`⊤` on `P \ S`: if `Y ∩ P = Q ⊆ S`, then
`vcWeight (combinedWeight P w p) Y = ∑_{u ∈ Q} p u + vcWeight (wQ P Q w) Y`. -/
private lemma vcWeight_combinedWeight_eq_sum_add_wQ [DecidableEq V] {P S : Finset V}
    (w : V → ℝ≥0) (p : V → ℝ≥0) (Y : Finset V) (hYS : Y ∩ P ⊆ S) :
    vcWeight (combinedWeight P w (fun u => if u ∈ S then (p u : ℝ≥0∞) else ⊤)) Y =
      (∑ u ∈ Y ∩ P, (p u : ℝ≥0∞)) + vcWeight (wQ P (Y ∩ P) w) Y := by
  let pExt : Pricing V := fun u => if u ∈ S then (p u : ℝ≥0∞) else ⊤
  have hsplit : Y = (Y ∩ P) ∪ (Y \ P) := by
    ext v; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hdisj : Disjoint (Y ∩ P) (Y \ P) := by
    rw [Finset.disjoint_left]; intro v h1 h2
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hL : ∑ u ∈ Y, combinedWeight P w pExt u =
      (∑ u ∈ Y ∩ P, combinedWeight P w pExt u) + ∑ u ∈ Y \ P, combinedWeight P w pExt u := by
    rw [← Finset.sum_union hdisj, ← hsplit]
  have hR : ∑ u ∈ Y, wQ P (Y ∩ P) w u =
      (∑ u ∈ Y ∩ P, wQ P (Y ∩ P) w u) + ∑ u ∈ Y \ P, wQ P (Y ∩ P) w u := by
    rw [← Finset.sum_union hdisj, ← hsplit]
  rw [vcWeight_eq_sum, vcWeight_eq_sum, hL, hR]
  have h1 : ∑ u ∈ Y ∩ P, combinedWeight P w pExt u = ∑ u ∈ Y ∩ P, (p u : ℝ≥0∞) := by
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [combinedWeight_of_mem (Finset.mem_inter.mp hu).2]
    simp [pExt, hYS hu]
  have h2 : ∑ u ∈ Y ∩ P, wQ P (Y ∩ P) w u = 0 :=
    Finset.sum_eq_zero fun u hu => wQ_of_mem hu
  have h3 : ∑ u ∈ Y \ P, combinedWeight P w pExt u = ∑ u ∈ Y \ P, wQ P (Y ∩ P) w u := by
    refine Finset.sum_congr rfl fun u hu => ?_
    have huP : u ∉ P := (Finset.mem_sdiff.mp hu).2
    have huQ : u ∉ Y ∩ P := fun h => huP (Finset.mem_inter.mp h).2
    rw [combinedWeight_of_notMem huP, wQ_of_notMem huP huQ]
  rw [h1, h2, zero_add, h3]

/-- Feasibility predicate for the `2^{|P|}`-constraint LP selling all of `P`
(Definition in Section 3, lines 715–726 of `arXiv:2607.16078`). -/
def IsLPFeasible [DecidableEq V] (G : SimpleGraph V) (P : Finset V) (w : V → ℝ≥0)
    (p : V → ℝ≥0) : Prop :=
  ∀ Q : Finset V, Q ⊆ P →
    (∑ u ∈ P, (p u : ℝ≥0∞)) + vcOpt G (wQ P P w) ≤
      (∑ u ∈ Q, (p u : ℝ≥0∞)) + vcOpt G (wQ P Q w)

/-- Generalized LP feasibility for selling an exact subset `S ⊆ P` (setting `⊤` on `P \ S`). -/
def IsLPFeasibleSold [DecidableEq V] (G : SimpleGraph V) (P S : Finset V) (w : V → ℝ≥0)
    (p : V → ℝ≥0) : Prop :=
  vcOpt G (wQ P S w) < ⊤ ∧
  ∀ Q : Finset V, Q ⊆ S →
    (∑ u ∈ S, (p u : ℝ≥0∞)) + vcOpt G (wQ P S w) ≤
      (∑ u ∈ Q, (p u : ℝ≥0∞)) + vcOpt G (wQ P Q w)

theorem isLPFeasibleSold_iff [DecidableEq V] {G : SimpleGraph V} {P S : Finset V} {w : V → ℝ≥0}
    {p : V → ℝ≥0} :
    IsLPFeasibleSold G P S w p ↔
      vcOpt G (wQ P S w) < ⊤ ∧
      ∀ Q : Finset V, Q ⊆ S →
        (∑ u ∈ S, (p u : ℝ≥0∞)) + vcOpt G (wQ P S w) ≤
          (∑ u ∈ Q, (p u : ℝ≥0∞)) + vcOpt G (wQ P Q w) :=
  Iff.rfl

theorem isLPFeasibleSold_self_iff [Finite V] [DecidableEq V] {G : SimpleGraph V} {P : Finset V}
    {w : V → ℝ≥0} {p : V → ℝ≥0} :
    IsLPFeasibleSold G P P w p ↔ IsLPFeasible G P w p :=
  ⟨fun h => h.2, fun h => ⟨vcOpt_wQ_self_lt_top G P w, h⟩⟩

/-- Exact commitment forcing the sold subset on `P` to be `S` (`S` Yes-committed, `P \ S`
No-committed). -/
def exactSoldCommitment [DecidableEq V] (P S : Finset V) : Commitment V where
  yes := S
  no := P \ S
  disjoint := Finset.disjoint_sdiff

@[simp]
theorem exactSoldCommitment_yes [DecidableEq V] (P S : Finset V) :
    (exactSoldCommitment P S).yes = S := by rfl

@[simp]
theorem exactSoldCommitment_no [DecidableEq V] (P S : Finset V) :
    (exactSoldCommitment P S).no = P \ S := by rfl

/-- Core equivalence for selling an exact subset `S ⊆ P`: `p : V → ℝ≥0` satisfies
`IsLPFeasibleSold G P S w p` if and only if the pricing `if u ∈ S then p u else ⊤` is feasible
for `exactSoldCommitment P S`. -/
theorem isLPFeasibleSold_iff_isFeasiblePricing [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {P S : Finset V} (hSP : S ⊆ P) {w : V → ℝ≥0} {p : V → ℝ≥0} :
    IsLPFeasibleSold G P S w p ↔
      IsFeasiblePricing G P w (exactSoldCommitment P S)
        (fun u => if u ∈ S then (p u : ℝ≥0∞) else ⊤) := by
  let pExt : Pricing V := fun u => if u ∈ S then (p u : ℝ≥0∞) else ⊤
  constructor
  · rintro ⟨hfinS, hLP⟩
    obtain ⟨X₀, hMin₀⟩ := exists_isMinVertexCover G (wQ P S w)
    have hX₀fin : vcWeight (wQ P S w) X₀ < ⊤ := by rwa [hMin₀.vcWeight_eq_vcOpt]
    have hX₀sub : X₀ ∩ P ⊆ S := by
      intro u hu
      by_contra huS
      have hlt := (vcWeight_lt_top_iff.mp hX₀fin) u (Finset.mem_inter.mp hu).1
      rw [wQ_of_mem_sdiff (Finset.mem_inter.mp hu).2 huS] at hlt
      exact lt_irrefl ⊤ hlt
    let X : Finset V := X₀ ∪ S
    have hXP : X ∩ P = S := by
      ext u
      simp only [X, Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hX₀ | hS, huP⟩
        · exact hX₀sub (Finset.mem_inter.mpr ⟨hX₀, huP⟩)
        · exact hS
      · intro hS
        exact ⟨Or.inr hS, hSP hS⟩
    have hXwt : vcWeight (combinedWeight P w pExt) X =
        (∑ u ∈ S, (p u : ℝ≥0∞)) + vcOpt G (wQ P S w) := by
      rw [vcWeight_combinedWeight_eq_sum_add_wQ w p X (by rw [hXP]), hXP]
      dsimp only [X]
      rw [vcWeight_wQ_union, hMin₀.vcWeight_eq_vcOpt]
    refine isFeasiblePricing_of_witness (X := X) ?_ ?_ ?_ ?_
    · refine ⟨hMin₀.isCover.subset (by exact_mod_cast Finset.subset_union_left), fun Y hY => ?_⟩
      by_cases hYS : Y ∩ P ⊆ S
      · rw [hXwt, vcWeight_combinedWeight_eq_sum_add_wQ w p Y hYS]
        exact (hLP (Y ∩ P) hYS).trans
          (add_le_add le_rfl (vcOpt_le_of_isVertexCover hY))
      · rw [Finset.not_subset] at hYS
        obtain ⟨u, huYP, huNotS⟩ := hYS
        have htop : vcWeight (combinedWeight P w pExt) Y = ⊤ := by
          rw [vcWeight_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_inter.mp huYP).1,
            combinedWeight_of_mem (Finset.mem_inter.mp huYP).2]
          simp [pExt, huNotS]
        rw [htop]; exact le_top
    · rw [hXwt]
      refine ENNReal.add_lt_top.mpr ⟨?_, hfinS⟩
      exact ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.coe_lt_top
    · intro u _ hlt
      have huS : u ∈ S := by
        by_contra hnot; simp [hnot] at hlt
      exact Finset.mem_union_right X₀ huS
    · rw [Commitment.satisfies_iff]
      refine ⟨Finset.subset_union_right, ?_⟩
      rw [Finset.disjoint_left]
      intro u huNo huX
      have huP : u ∈ P := (Finset.mem_sdiff.mp huNo).1
      have huNotS : u ∉ S := (Finset.mem_sdiff.mp huNo).2
      have huS : u ∈ S := by
        rw [← hXP]; exact Finset.mem_inter.mpr ⟨huX, huP⟩
      exact huNotS huS
  · intro hFeas
    obtain ⟨X, hMin, hFin, _, hSat⟩ := hFeas.exists_witness
    obtain ⟨hSatYes, hSatNo⟩ := Commitment.satisfies_iff.mp hSat
    have hXP : X ∩ P = S := by
      ext u
      simp only [Finset.mem_inter]
      constructor
      · rintro ⟨huX, huP⟩
        by_contra huNotS
        exact Finset.disjoint_left.mp hSatNo (Finset.mem_sdiff.mpr ⟨huP, huNotS⟩) huX
      · intro huS
        exact ⟨hSatYes huS, hSP huS⟩
    have hXwt : vcWeight (combinedWeight P w pExt) X =
        (∑ u ∈ S, (p u : ℝ≥0∞)) + vcWeight (wQ P S w) X := by
      have h := vcWeight_combinedWeight_eq_sum_add_wQ w p X (by rw [hXP])
      rwa [hXP] at h
    have hXminS : vcWeight (wQ P S w) X = vcOpt G (wQ P S w) := by
      apply le_antisymm
      · obtain ⟨Y, hYmin⟩ := exists_isMinVertexCover G (wQ P S w)
        rw [← hYmin.vcWeight_eq_vcOpt]
        by_cases hYfin : vcWeight (wQ P S w) Y < ⊤
        · have hYS : Y ∩ P ⊆ S := by
            intro u hu
            by_contra huS
            have hlt := (vcWeight_lt_top_iff.mp hYfin) u (Finset.mem_inter.mp hu).1
            rw [wQ_of_mem_sdiff (Finset.mem_inter.mp hu).2 huS] at hlt
            exact lt_irrefl ⊤ hlt
          let Y' : Finset V := Y ∪ S
          have hY'P : Y' ∩ P = S := by
            ext u; simp only [Y', Finset.mem_inter, Finset.mem_union]
            constructor
            · rintro ⟨h1 | h2, huP⟩
              · exact hYS (Finset.mem_inter.mpr ⟨h1, huP⟩)
              · exact h2
            · intro h2; exact ⟨Or.inr h2, hSP h2⟩
          have hY'cov : G.IsVertexCover (Y' : Set V) :=
            hYmin.isCover.subset (by exact_mod_cast Finset.subset_union_left)
          have hle := hMin.min_le Y' hY'cov
          rw [hXwt, vcWeight_combinedWeight_eq_sum_add_wQ w p Y' (by rw [hY'P]), hY'P] at hle
          dsimp only [Y'] at hle
          rw [vcWeight_wQ_union] at hle
          have hsum_ne : (∑ u ∈ S, (p u : ℝ≥0∞)) ≠ ⊤ :=
            (ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.coe_lt_top).ne
          exact (ENNReal.add_le_add_iff_left hsum_ne).mp hle
        · rw [top_unique (le_of_not_gt hYfin)]; exact le_top
      · exact vcOpt_le_of_isVertexCover hMin.isCover
    have hfinS : vcOpt G (wQ P S w) < ⊤ := by
      rw [← hXminS]
      exact lt_of_le_of_lt (by rw [hXwt]; exact le_add_self) hFin
    refine ⟨hfinS, fun Q hQS => ?_⟩
    rw [← hXminS, ← hXwt]
    obtain ⟨Y, hYmin⟩ := exists_isMinVertexCover G (wQ P Q w)
    rw [← hYmin.vcWeight_eq_vcOpt]
    by_cases hYQ : Y ∩ P ⊆ Q
    · have hYS : Y ∩ P ⊆ S := hYQ.trans hQS
      have h1 := hMin.min_le Y hYmin.isCover
      rw [vcWeight_combinedWeight_eq_sum_add_wQ w p Y hYS] at h1
      have hsum_le : ∑ u ∈ Y ∩ P, (p u : ℝ≥0∞) ≤ ∑ u ∈ Q, (p u : ℝ≥0∞) :=
        Finset.sum_le_sum_of_subset hYQ
      have hwq_eq : vcWeight (wQ P (Y ∩ P) w) Y = vcWeight (wQ P Q w) Y := by
        rw [vcWeight_eq_sum, vcWeight_eq_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        by_cases huP : u ∈ P
        · have huYP : u ∈ Y ∩ P := Finset.mem_inter.mpr ⟨hu, huP⟩
          rw [wQ_of_mem huYP, wQ_of_mem (hYQ huYP)]
        · have huYP : u ∉ Y ∩ P := fun h => huP (Finset.mem_inter.mp h).2
          have huQ : u ∉ Q := fun h => huP (hSP (hQS h))
          rw [wQ_of_notMem huP huYP, wQ_of_notMem huP huQ]
      rw [hwq_eq] at h1
      exact h1.trans (add_le_add hsum_le le_rfl)
    · rw [Finset.not_subset] at hYQ
      obtain ⟨u, huYP, huNotQ⟩ := hYQ
      have htop : vcWeight (wQ P Q w) Y = ⊤ := by
        rw [vcWeight_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_inter.mp huYP).1,
          wQ_of_mem_sdiff (Finset.mem_inter.mp huYP).2 huNotQ, top_add]
      rw [htop, add_top]; exact le_top

/-- **Lemma `lem:opt-correct` (feasibility equivalence)** (Section 3, lines 734–741 of
`arXiv:2607.16078`): `p : V → ℝ≥0` is LP-feasible if and only if the pricing assigning `p u`
on `P` and `⊤` outside `P` is feasible for `Commitment.commitAll P`. -/
theorem isLPFeasible_iff_isFeasiblePricing [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {P : Finset V} {w : V → ℝ≥0} {p : V → ℝ≥0} :
    IsLPFeasible G P w p ↔
      IsFeasiblePricing G P w (Commitment.commitAll P)
        (fun u => if u ∈ P then (p u : ℝ≥0∞) else ⊤) := by
  have hcomm : exactSoldCommitment P P = Commitment.commitAll P := by
    ext u <;> simp
  rw [← isLPFeasibleSold_self_iff, isLPFeasibleSold_iff_isFeasiblePricing (Finset.Subset.refl P),
    hcomm]

/-- **Lemma `lem:opt-correct`** (Section 3, lines 734–741 of `arXiv:2607.16078`):
the linear program `max ∑_{u ∈ P} p_u` subject to `IsLPFeasible G P w p` computes
`opt(G, w, P)`. -/
theorem lp_computes_opt [Finite V] [DecidableEq V] (G : SimpleGraph V) (P : Finset V)
    (w : V → ℝ≥0) :
    optRev G P w (Commitment.commitAll P) =
      ⨆ (p : V → ℝ≥0) (_ : IsLPFeasible G P w p),
        WithBot.some (∑ u ∈ P, (p u : ℝ≥0∞)) := by
  apply le_antisymm
  · rw [optRev_le_iff]
    intro q hq
    have hq_lt : ∀ u ∈ P, q u < ⊤ := fun u huP =>
      pricing_lt_top_of_mem_yes hq huP (by simpa using huP)
    let p : V → ℝ≥0 := fun u => (q u).toNNReal
    have hq_eq : ∀ u ∈ P, q u = (if u ∈ P then (p u : ℝ≥0∞) else ⊤) := fun u huP => by
      simp [p, huP, ENNReal.coe_toNNReal (hq_lt u huP).ne]
    have hfeas : IsFeasiblePricing G P w (Commitment.commitAll P)
        (fun u => if u ∈ P then (p u : ℝ≥0∞) else ⊤) :=
      (isFeasiblePricing_congr (fun _ _ => rfl) hq_eq).mp hq
    have hLP : IsLPFeasible G P w p := isLPFeasible_iff_isFeasiblePricing.mpr hfeas
    have hrev : ((revenue P q : ℝ≥0∞) : WithBot ℝ≥0∞) = WithBot.some (∑ u ∈ P, (p u : ℝ≥0∞)) := by
      rw [revenue_eq_sum]
      push_cast
      rfl
    rw [hrev]
    exact le_iSup₂ (f := fun (p : V → ℝ≥0) (_ : IsLPFeasible G P w p) =>
      WithBot.some (∑ u ∈ P, (p u : ℝ≥0∞))) p hLP
  · refine iSup₂_le fun p hLP => ?_
    have hfeas := isLPFeasible_iff_isFeasiblePricing.mp hLP
    have hrev : revenue P (fun u => if u ∈ P then (p u : ℝ≥0∞) else ⊤) = ∑ u ∈ P, p u := by
      rw [revenue_eq_sum]
      refine Finset.sum_congr rfl fun u hu => by simp [hu]
    have hle := le_optRev_of_isFeasible hfeas
    rw [hrev] at hle
    have hsum : ((∑ u ∈ P, p u : ℝ≥0) : ℝ≥0∞) = ∑ u ∈ P, (p u : ℝ≥0∞) := by push_cast; rfl
    rwa [hsum] at hle

/-- Decomposition of `optRev G P w C` (when `C` only commits vertices in `P`) as the supremum
over all consistent sold subsets `S ⊆ P` of the corresponding exact-sold LP optimum. -/
theorem optRev_eq_sup_sold_lp [DecidableEq V] (G : SimpleGraph V) (P : Finset V)
    (w : V → ℝ≥0) (C : Commitment V) (hYes : C.yes ⊆ P) (hNo : C.no ⊆ P) :
    optRev G P w C =
      ⨆ (S : Finset V) (_ : S ⊆ P ∧ C.yes ⊆ S ∧ Disjoint C.no S),
        optRev G P w (exactSoldCommitment P S) := by
  classical
  apply le_antisymm
  · rw [optRev_le_iff]
    intro q hq
    obtain ⟨X, hMin, hFin, hSell, hSat⟩ := hq.exists_witness
    obtain ⟨hSatYes, hSatNo⟩ := Commitment.satisfies_iff.mp hSat
    let S : Finset V := P.filter (fun u => q u < ⊤)
    have hSP : S ⊆ P := Finset.filter_subset _ _
    have hYesS : C.yes ⊆ S := fun u hu =>
      Finset.mem_filter.mpr ⟨hYes hu, pricing_lt_top_of_mem_yes hq (hYes hu) hu⟩
    have hNoS : Disjoint C.no S := by
      rw [Finset.disjoint_left]
      intro u huNo huS
      have hlt := (Finset.mem_filter.mp huS).2
      exact lt_irrefl ⊤ (pricing_eq_top_of_mem_no hq (hNo huNo) huNo ▸ hlt)
    have hFeasS : IsFeasiblePricing G P w (exactSoldCommitment P S) q := by
      refine isFeasiblePricing_of_witness hMin hFin hSell ?_
      rw [Commitment.satisfies_iff]
      refine ⟨fun u huS => hSell u (hSP huS) (Finset.mem_filter.mp huS).2, ?_⟩
      rw [Finset.disjoint_left]
      intro u huNo huX
      have huP : u ∈ P := (Finset.mem_sdiff.mp huNo).1
      have huNotS : u ∉ S := (Finset.mem_sdiff.mp huNo).2
      have hlt : q u < ⊤ := (mem_witness_iff_lt_top hFin hSell huP).mp huX
      exact huNotS (Finset.mem_filter.mpr ⟨huP, hlt⟩)
    exact (le_optRev_of_isFeasible hFeasS).trans
      (le_iSup₂ (f := fun (S : Finset V) (_ : S ⊆ P ∧ C.yes ⊆ S ∧ Disjoint C.no S) =>
        optRev G P w (exactSoldCommitment P S)) S ⟨hSP, hYesS, hNoS⟩)
  · refine iSup₂_le fun S ⟨_, hYesS, hNoS⟩ => ?_
    rw [optRev_le_iff]
    intro q hq
    obtain ⟨X, hMin, hFin, hSell, hSat⟩ := hq.exists_witness
    obtain ⟨hSatYes, hSatNo⟩ := Commitment.satisfies_iff.mp hSat
    have hFeasC : IsFeasiblePricing G P w C q := by
      refine isFeasiblePricing_of_witness hMin hFin hSell ?_
      rw [Commitment.satisfies_iff]
      refine ⟨hYesS.trans hSatYes, ?_⟩
      rw [Finset.disjoint_left]
      intro u huNo huX
      have huNotS : u ∉ S := Finset.disjoint_left.mp hNoS huNo
      exact Finset.disjoint_left.mp hSatNo (Finset.mem_sdiff.mpr ⟨hNo huNo, huNotS⟩) huX
    exact le_optRev_of_isFeasible hFeasC

end LPCharacterization

/-! ### Simplex-Based LP Solving and Attainment of Optimal Pricings -/

section SimplexAttainment

variable {V : Type*}

/-- Build the `slackDictionary` LP `(A, b, c)` over a linearly ordered field `K` for a fixed sold
subset `S ⊆ P` with finite `vcOpt G (wQ P S w)`. Rows are indexed by subsets `Q ⊆ S` with finite
`vcOpt G (wQ P Q w)` and columns by elements of `S`. -/
private noncomputable def buildSoldLP [DecidableEq V]
    (G : SimpleGraph V) (P S : Finset V) (w : V → ℝ≥0)
    (eCol : Fin S.card ≃ {u // u ∈ S})
    (Qlist : List (Finset V)) :
    Matrix (Fin Qlist.length) (Fin S.card) ℝ × (Fin Qlist.length → ℝ) × (Fin S.card → ℝ) :=
  let d₀ : ℝ := ((vcOpt G (wQ P S w)).toNNReal : ℝ)
  let A : Matrix (Fin Qlist.length) (Fin S.card) ℝ := fun i j =>
    if (eCol j).1 ∈ Qlist.get i then 0 else 1
  let b : Fin Qlist.length → ℝ := fun i =>
    ((vcOpt G (wQ P (Qlist.get i) w)).toNNReal : ℝ) - d₀
  let c : Fin S.card → ℝ := fun _ => 1
  (A, b, c)

/-- For any finite graph `G`, subset `S ⊆ P` with `vcOpt G (wQ P S w) < ⊤`, and `w : V → ℝ≥0`,
if `optRev G P w (exactSoldCommitment P S) < ⊤`, then there exists an optimal feasible pricing
attaining it (proved directly via `Cslib.Algorithms.Lean.Simplex.simplex_slackDictionary_spec`). -/
theorem exists_opt_pricing_exactSold [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {P S : Finset V} (hSP : S ⊆ P) (w : V → ℝ≥0)
    (hfinS : vcOpt G (wQ P S w) < ⊤)
    (hneTop : optRev G P w (exactSoldCommitment P S) ≠ WithBot.some (⊤ : ℝ≥0∞)) :
    ∃ p : Pricing V,
      IsFeasiblePricing G P w (exactSoldCommitment P S) p ∧
      optRev G P w (exactSoldCommitment P S) = WithBot.some (revenue P p : ℝ≥0∞) := by
  classical
  let eCol : Fin S.card ≃ {u // u ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let finSubs : Finset (Finset V) := S.powerset.filter (fun Q => vcOpt G (wQ P Q w) < ⊤)
  let Qlist : List (Finset V) := finSubs.toList
  have hmemQ : ∀ Q : Finset V, Q ∈ Qlist ↔ Q ⊆ S ∧ vcOpt G (wQ P Q w) < ⊤ := fun Q => by
    simp [Qlist, finSubs, Finset.mem_powerset]
  let lp := buildSoldLP G P S w eCol Qlist
  let A := lp.1
  let b := lp.2.1
  let c := lp.2.2
  have hb0 : 0 ≤ b := by
    intro i
    have hQi : Qlist.get i ⊆ S ∧ vcOpt G (wQ P (Qlist.get i) w) < ⊤ :=
      (hmemQ _).mp (List.get_mem _ _)
    have hle : vcOpt G (wQ P S w) ≤ vcOpt G (wQ P (Qlist.get i) w) :=
      vcOpt_wQ_le_of_subset G hQi.1 w
    have hle' : (vcOpt G (wQ P S w)).toNNReal ≤ (vcOpt G (wQ P (Qlist.get i) w)).toNNReal :=
      ENNReal.toNNReal_mono hQi.2.ne hle
    change 0 ≤ ((vcOpt G (wQ P (Qlist.get i) w)).toNNReal : ℝ) -
      ((vcOpt G (wQ P S w)).toNNReal : ℝ)
    linarith [NNReal.coe_le_coe.mpr hle']
  -- Translate between `x : Fin S.card → ℝ` feasible for `(A, b)` and `IsLPFeasibleSold G P S w`.
  have hvec_to_lp : ∀ (x : Fin S.card → ℝ) (hx0 : 0 ≤ x), Matrix.mulVec A x ≤ b →
      let p : V → ℝ≥0 := fun u => if h : u ∈ S then ⟨x (eCol.symm ⟨u, h⟩), hx0 _⟩ else 0
      IsLPFeasibleSold G P S w p ∧ (∑ u ∈ S, (p u : ℝ)) = dotProduct c x := by
    intro x hx0 hAx
    let p : V → ℝ≥0 := fun u => if h : u ∈ S then ⟨x (eCol.symm ⟨u, h⟩), hx0 _⟩ else 0
    have hsum_eq : ∀ Q : Finset V, Q ⊆ S →
        ∑ u ∈ S \ Q, (p u : ℝ) = ∑ j : Fin S.card, (if (eCol j).1 ∈ Q then 0 else 1) * x j := by
      intro Q hQS
      have h1 : ∑ u ∈ S \ Q, (p u : ℝ) =
          ∑ u ∈ S, if u ∈ Q then (0 : ℝ) else (p u : ℝ) := by
        symm
        rw [← Finset.sum_subset Finset.sdiff_subset]
        · refine Finset.sum_congr rfl fun u hu => by simp [(Finset.mem_sdiff.mp hu).2]
        · intro u huS huNot
          have huQ : u ∈ Q := by
            by_contra hnot; exact huNot (Finset.mem_sdiff.mpr ⟨huS, hnot⟩)
          simp [huQ]
      rw [h1, ← Finset.sum_attach S]
      refine Fintype.sum_equiv eCol.symm _ _ fun u => ?_
      by_cases huQ : u.1 ∈ Q
      · simp [huQ]
      · simp [p, u.2, huQ]; rfl
    refine ⟨⟨hfinS, fun Q hQS => ?_⟩, ?_⟩
    · by_cases hQfin : vcOpt G (wQ P Q w) < ⊤
      · obtain ⟨i, hi⟩ := List.mem_iff_get.mp ((hmemQ Q).mpr ⟨hQS, hQfin⟩)
        have hrow := hAx i
        change ∑ j : Fin S.card, (if (eCol j).1 ∈ Qlist.get i then 0 else 1) * x j ≤
          ((vcOpt G (wQ P (Qlist.get i) w)).toNNReal : ℝ) -
          ((vcOpt G (wQ P S w)).toNNReal : ℝ) at hrow
        rw [hi, ← hsum_eq Q hQS] at hrow
        have hsplit : ∑ u ∈ S, (p u : ℝ) = (∑ u ∈ Q, (p u : ℝ)) + ∑ u ∈ S \ Q, (p u : ℝ) := by
          rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hQS]
        have hreal : (∑ u ∈ S, (p u : ℝ)) + ((vcOpt G (wQ P S w)).toNNReal : ℝ) ≤
            (∑ u ∈ Q, (p u : ℝ)) + ((vcOpt G (wQ P Q w)).toNNReal : ℝ) := by linarith
        have hnn : (∑ u ∈ S, p u) + (vcOpt G (wQ P S w)).toNNReal ≤
            (∑ u ∈ Q, p u) + (vcOpt G (wQ P Q w)).toNNReal := by
          rw [← NNReal.coe_le_coe]; simpa [NNReal.coe_sum] using hreal
        have henn : (((∑ u ∈ S, p u) + (vcOpt G (wQ P S w)).toNNReal : ℝ≥0) : ℝ≥0∞) ≤
            (((∑ u ∈ Q, p u) + (vcOpt G (wQ P Q w)).toNNReal : ℝ≥0) : ℝ≥0∞) :=
          ENNReal.coe_le_coe.mpr hnn
        rw [ENNReal.coe_add, ENNReal.coe_add, ENNReal.coe_toNNReal hfinS.ne,
          ENNReal.coe_toNNReal hQfin.ne] at henn
        push_cast at henn
        exact henn
      · rw [top_unique (le_of_not_gt hQfin), add_top]; exact le_top
    · have h0 := hsum_eq ∅ (Finset.empty_subset S)
      simp only [Finset.sdiff_empty, Finset.notMem_empty, ↓reduceIte, one_mul] at h0
      rw [h0, dotProduct]
      refine Finset.sum_congr rfl fun j _ => by simp [c, lp, buildSoldLP]
  have hlp_to_vec : ∀ p : V → ℝ≥0, IsLPFeasibleSold G P S w p →
      let x : Fin S.card → ℝ := fun j => (p (eCol j).1 : ℝ)
      0 ≤ x ∧ Matrix.mulVec A x ≤ b ∧ dotProduct c x = ∑ u ∈ S, (p u : ℝ) := by
    intro p hp
    let x : Fin S.card → ℝ := fun j => (p (eCol j).1 : ℝ)
    refine ⟨fun j => NNReal.coe_nonneg _, fun i => ?_, ?_⟩
    · have hQi : Qlist.get i ⊆ S ∧ vcOpt G (wQ P (Qlist.get i) w) < ⊤ :=
        (hmemQ _).mp (List.get_mem _ _)
      have hQ := hp.2 (Qlist.get i) hQi.1
      rw [← ENNReal.coe_toNNReal hfinS.ne, ← ENNReal.coe_toNNReal hQi.2.ne] at hQ
      have hnn : (∑ u ∈ S, p u) + (vcOpt G (wQ P S w)).toNNReal ≤
          (∑ u ∈ Qlist.get i, p u) + (vcOpt G (wQ P (Qlist.get i) w)).toNNReal := by
        rw [← ENNReal.coe_le_coe]
        push_cast
        exact hQ
      have hreal : (∑ u ∈ S, (p u : ℝ)) + ((vcOpt G (wQ P S w)).toNNReal : ℝ) ≤
          (∑ u ∈ Qlist.get i, (p u : ℝ)) + ((vcOpt G (wQ P (Qlist.get i) w)).toNNReal : ℝ) := by
        simpa [NNReal.coe_add, NNReal.coe_sum] using NNReal.coe_le_coe.mpr hnn
      have hsplit : ∑ u ∈ S, (p u : ℝ) =
          (∑ u ∈ Qlist.get i, (p u : ℝ)) + ∑ u ∈ S \ Qlist.get i, (p u : ℝ) := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hQi.1]
      have hrow : Matrix.mulVec A x i = ∑ u ∈ S \ Qlist.get i, (p u : ℝ) := by
        set Qi := Qlist.get i
        change ∑ j : Fin S.card, (if (eCol j).1 ∈ Qi then 0 else 1) * x j = _
        have h1 : ∑ u ∈ S \ Qi, (p u : ℝ) =
            ∑ u ∈ S, if u ∈ Qi then (0 : ℝ) else (p u : ℝ) := by
          symm
          rw [← Finset.sum_subset Finset.sdiff_subset]
          · refine Finset.sum_congr rfl fun u hu => ?_
            rw [ite_eq_right (Finset.mem_sdiff.mp hu).2]
          · intro u huS huNot
            have huQ : u ∈ Qi := by
              by_contra hnot; exact huNot (Finset.mem_sdiff.mpr ⟨huS, hnot⟩)
            exact ite_eq_left huQ
        rw [h1, ← Finset.sum_attach S]
        refine Fintype.sum_equiv eCol _ _ fun j => ?_
        by_cases hj : (eCol j).1 ∈ Qi
        · rw [ite_eq_left hj, ite_eq_left hj, zero_mul]
        · rw [ite_eq_right hj, ite_eq_right hj, one_mul]
      rw [hrow]
      change _ ≤ ((vcOpt G (wQ P (Qlist.get i) w)).toNNReal : ℝ) -
        ((vcOpt G (wQ P S w)).toNNReal : ℝ)
      linarith
    · rw [dotProduct, ← Finset.sum_attach S]
      refine Fintype.sum_equiv eCol _ _ fun j => by simp [c, lp, buildSoldLP]
  -- Apply Bland's simplex theorem `simplex_slackDictionary_spec`.
  rcases simplex_slackDictionary_spec A b c hb0 with
    ⟨D, _, hGreat, hx0, hAx, hval⟩ | ⟨_, hUnbdd⟩
  · let xOpt : Fin S.card → ℝ := fun j => D.basicSolution (Fin.castAdd Qlist.length j)
    obtain ⟨hpOpt_lp, hpOpt_sum⟩ := hvec_to_lp xOpt hx0 hAx
    let pNN : V → ℝ≥0 := fun u => if h : u ∈ S then ⟨xOpt (eCol.symm ⟨u, h⟩), hx0 _⟩ else 0
    let pExt : Pricing V := fun u => if u ∈ S then (pNN u : ℝ≥0∞) else ⊤
    have hpExt_feas : IsFeasiblePricing G P w (exactSoldCommitment P S) pExt :=
      (isLPFeasibleSold_iff_isFeasiblePricing hSP).mp hpOpt_lp
    have hpExt_rev : revenue P pExt = ∑ u ∈ S, pNN u := by
      rw [revenue_eq_sum, ← Finset.sum_subset hSP]
      · refine Finset.sum_congr rfl fun u hu => by simp [pExt, hu]
      · intro u _ huNot; simp [pExt, huNot]
    refine ⟨pExt, hpExt_feas, ?_⟩
    apply le_antisymm
    · rw [optRev_le_iff]
      intro q hq
      have hq_lt : ∀ u ∈ S, q u < ⊤ := fun u huS =>
        pricing_lt_top_of_mem_yes hq (hSP huS) huS
      have hq_top : ∀ u ∈ P, u ∉ S → q u = ⊤ := fun u huP huNotS =>
        pricing_eq_top_of_mem_no hq huP (Finset.mem_sdiff.mpr ⟨huP, huNotS⟩)
      let p : V → ℝ≥0 := fun u => (q u).toNNReal
      have hq_eq : ∀ u ∈ P, q u = (if u ∈ S then (p u : ℝ≥0∞) else ⊤) := fun u huP => by
        by_cases huS : u ∈ S
        · simp [p, huS, ENNReal.coe_toNNReal (hq_lt u huS).ne]
        · simp [huS, hq_top u huP huS]
      have hq_lp : IsLPFeasibleSold G P S w p :=
        (isLPFeasibleSold_iff_isFeasiblePricing hSP).mpr
          ((isFeasiblePricing_congr (fun _ _ => rfl) hq_eq).mp hq)
      obtain ⟨hxq0, hAxq, hdotq⟩ := hlp_to_vec p hq_lp
      have hle_D : dotProduct c (fun j => (p (eCol j).1 : ℝ)) ≤ D.objConst :=
        hGreat.2 ⟨_, ⟨hxq0, hAxq⟩, rfl⟩
      have hrev_q : (revenue P q : ℝ) = ∑ u ∈ S, (p u : ℝ) := by
        rw [revenue_eq_sum, NNReal.coe_sum, ← Finset.sum_subset hSP]
        intro u huP huNotS; simp [hq_top u huP huNotS]
      have hrev_le : revenue P q ≤ revenue P pExt := by
        rw [← NNReal.coe_le_coe, hrev_q, hpExt_rev, NNReal.coe_sum, hpOpt_sum, hval]
        linarith
      exact WithBot.coe_le_coe.mpr (ENNReal.coe_le_coe.mpr hrev_le)
    · exact le_optRev_of_isFeasible hpExt_feas
  · -- Unbounded LP implies `optRev = WithBot.some ⊤`, contradicting `hneTop`.
    exfalso
    apply hneTop
    cases hopt : optRev G P w (exactSoldCommitment P S) with
    | bot =>
      obtain ⟨hp0_lp, _⟩ := hvec_to_lp 0 (fun _ => le_rfl) (by simpa using hb0)
      have hfeas0 := (isLPFeasibleSold_iff_isFeasiblePricing hSP).mp hp0_lp
      exact absurd (optRev_eq_bot_iff.mp hopt) (not_not.mpr ⟨_, hfeas0⟩)
    | coe r =>
      congr 1
      by_contra hrTop
      apply hUnbdd
      refine ⟨(r.toNNReal : ℝ), ?_⟩
      rintro val ⟨x, ⟨hx0, hAx⟩, rfl⟩
      obtain ⟨hp_lp, hp_sum⟩ := hvec_to_lp x hx0 hAx
      let pNN : V → ℝ≥0 := fun u => if h : u ∈ S then ⟨x (eCol.symm ⟨u, h⟩), hx0 _⟩ else 0
      let pExt : Pricing V := fun u => if u ∈ S then (pNN u : ℝ≥0∞) else ⊤
      have hfeas := (isLPFeasibleSold_iff_isFeasiblePricing hSP).mp hp_lp
      have hrev : revenue P pExt = ∑ u ∈ S, pNN u := by
        rw [revenue_eq_sum, ← Finset.sum_subset hSP]
        · refine Finset.sum_congr rfl fun u hu => by simp [pExt, hu]
        · intro u _ huNot; simp [pExt, huNot]
      have hle := le_optRev_of_isFeasible hfeas
      rw [hopt, WithBot.coe_le_coe, ← ENNReal.coe_toNNReal hrTop, ENNReal.coe_le_coe, hrev] at hle
      have hreal : ∑ u ∈ S, (pNN u : ℝ) ≤ (r.toNNReal : ℝ) := by
        simpa [NNReal.coe_sum] using NNReal.coe_le_coe.mpr hle
      linarith

/-- **Optimal pricing attainment for arbitrary real weights** whenever `P` is an independent set
and `C` commits only priceable vertices (`C.yes ⊆ P, C.no ⊆ P`). -/
theorem exists_opt_pricing_of_isIndepSet [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {P : Finset V} (hInd : G.IsIndepSet (P : Set V)) (w : V → ℝ≥0) (C : Commitment V)
    (hYes : C.yes ⊆ P) (hNo : C.no ⊆ P) :
    ∃ p : Pricing V,
      IsFeasiblePricing G P w C p ∧
      optRev G P w C = WithBot.some (revenue P p : ℝ≥0∞) := by
  classical
  have := Fintype.ofFinite V
  let validS : Finset (Finset V) :=
    P.powerset.filter fun S => C.yes ⊆ S ∧ Disjoint C.no S
  have hvalid_ne : validS.Nonempty := by
    refine ⟨C.yes, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hYes, Finset.Subset.refl _, ?_⟩⟩
    exact C.disjoint.symm
  have hsub_att : ∀ S ∈ validS, ∃ p : Pricing V,
      IsFeasiblePricing G P w (exactSoldCommitment P S) p ∧
      optRev G P w (exactSoldCommitment P S) = WithBot.some (revenue P p : ℝ≥0∞) := by
    intro S hS
    have hSP : S ⊆ P := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    have hfinS : vcOpt G (wQ P S w) < ⊤ := vcOpt_wQ_lt_top_of_isIndepSet hInd hSP w
    have hneTop : optRev G P w (exactSoldCommitment P S) ≠ WithBot.some (⊤ : ℝ≥0∞) := by
      intro htop
      have hle := optRev_le_sum_fixed_of_isIndepSet (w := w) (C := exactSoldCommitment P S) hInd
      rw [htop, WithBot.coe_le_coe] at hle
      exact (ENNReal.coe_lt_top).not_ge hle
    exact exists_opt_pricing_exactSold hSP w hfinS hneTop
  choose pS hpS_feas hpS_opt using hsub_att
  obtain ⟨SOpt, hSOpt_mem, hSOpt_max⟩ :=
    Finset.exists_max_image validS (fun S => if h : S ∈ validS then revenue P (pS S h) else 0)
      hvalid_ne
  have hSOpt_cond := Finset.mem_filter.mp hSOpt_mem
  have hFeasC : IsFeasiblePricing G P w C (pS SOpt hSOpt_mem) := by
    obtain ⟨X, hMin, hFin, hSell, hSat⟩ := (hpS_feas SOpt hSOpt_mem).exists_witness
    obtain ⟨hSatYes, hSatNo⟩ := Commitment.satisfies_iff.mp hSat
    refine isFeasiblePricing_of_witness hMin hFin hSell ?_
    rw [Commitment.satisfies_iff]
    refine ⟨hSOpt_cond.2.1.trans hSatYes, ?_⟩
    rw [Finset.disjoint_left]
    intro u huNo huX
    have huNotS : u ∉ SOpt := Finset.disjoint_left.mp hSOpt_cond.2.2 huNo
    exact Finset.disjoint_left.mp hSatNo (Finset.mem_sdiff.mpr ⟨hNo huNo, huNotS⟩) huX
  refine ⟨pS SOpt hSOpt_mem, hFeasC, ?_⟩
  apply le_antisymm
  · rw [optRev_eq_sup_sold_lp G P w C hYes hNo]
    refine iSup₂_le fun S ⟨hSP, hYesS, hNoS⟩ => ?_
    have hSmem : S ∈ validS :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSP, hYesS, hNoS⟩
    rw [hpS_opt S hSmem]
    have hle := hSOpt_max S hSmem
    simp only [hSmem, hSOpt_mem, ↓reduceDIte] at hle
    exact WithBot.coe_le_coe.mpr (ENNReal.coe_le_coe.mpr hle)
  · exact le_optRev_of_isFeasible hFeasC

end SimplexAttainment

/-! ### Closed-Form Solutions for `|S| ≤ 2` (Section 3, line 758) -/

section SmallPriceableClosedForms

variable {V : Type*}

/-- Selling `S = ∅` gives `0` when `vcOpt G (wQ P ∅ w) < ⊤` (attained at `p ≡ ⊤`), else `⊥`. -/
theorem optRev_sold_empty [Finite V] [DecidableEq V] (G : SimpleGraph V) (P : Finset V)
    (w : V → ℝ≥0) (hfin : vcOpt G (wQ P ∅ w) < ⊤) :
    IsFeasiblePricing G P w (exactSoldCommitment P ∅) (fun _ => ⊤) ∧
      optRev G P w (exactSoldCommitment P ∅) = WithBot.some (0 : ℝ≥0∞) := by
  have hLP : IsLPFeasibleSold G P ∅ w (fun _ => 0) :=
    ⟨hfin, fun Q hQ => by rw [Finset.subset_empty.mp hQ]⟩
  have hfeas : IsFeasiblePricing G P w (exactSoldCommitment P ∅) (fun _ => ⊤) := by
    simpa using (isLPFeasibleSold_iff_isFeasiblePricing (Finset.empty_subset P)).mp hLP
  refine ⟨hfeas, le_antisymm ?_ ?_⟩
  · rw [optRev_le_iff]
    intro q hq
    have hrev : revenue P q = 0 := by
      rw [revenue_eq_sum]
      refine Finset.sum_eq_zero fun u hu => ?_
      have htop : q u = ⊤ := pricing_eq_top_of_mem_no hq hu (by simp [hu])
      simp [htop]
    rw [hrev]; rfl
  · have hrev0 : revenue P (fun _ : V => (⊤ : ℝ≥0∞)) = 0 := by
      rw [revenue_eq_sum]; exact Finset.sum_eq_zero fun _ _ => by simp
    simpa [hrev0] using le_optRev_of_isFeasible hfeas

/-- Selling a single priceable vertex `S = {u}` (`u ∈ P`) when `vcOpt G (wQ P ∅ w) < ⊤` yields
optimal revenue `vc(w_∅) - vc(w_{u})`, attained by pricing `u` at `vc(w_∅) - vc(w_{u})` and
all other priceable vertices at `⊤`. -/
theorem optRev_sold_singleton [Finite V] [DecidableEq V] (G : SimpleGraph V) {P : Finset V}
    (w : V → ℝ≥0) {u : V} (huP : u ∈ P) (hfin0 : vcOpt G (wQ P ∅ w) < ⊤) :
    let a : ℝ≥0 := (vcOpt G (wQ P ∅ w)).toNNReal - (vcOpt G (wQ P {u} w)).toNNReal
    let p : Pricing V := fun x => if x = u then (a : ℝ≥0∞) else ⊤
    IsFeasiblePricing G P w (exactSoldCommitment P {u}) p ∧
      revenue P p = a ∧
      optRev G P w (exactSoldCommitment P {u}) = WithBot.some (a : ℝ≥0∞) := by
  have hfinU : vcOpt G (wQ P {u} w) < ⊤ :=
    lt_of_le_of_lt (vcOpt_wQ_le_of_subset G (Finset.empty_subset _) w) hfin0
  have hle_nn : (vcOpt G (wQ P {u} w)).toNNReal ≤ (vcOpt G (wQ P ∅ w)).toNNReal :=
    ENNReal.toNNReal_mono hfin0.ne (vcOpt_wQ_le_of_subset G (Finset.empty_subset _) w)
  let a : ℝ≥0 := (vcOpt G (wQ P ∅ w)).toNNReal - (vcOpt G (wQ P {u} w)).toNNReal
  let pNN : V → ℝ≥0 := fun x => if x = u then a else 0
  let p : Pricing V := fun x => if x = u then (a : ℝ≥0∞) else ⊤
  have hLP : IsLPFeasibleSold G P {u} w pNN := by
    refine ⟨hfinU, fun Q hQ => ?_⟩
    rcases Finset.subset_singleton_iff.mp hQ with rfl | rfl
    · simp only [Finset.sum_singleton, Finset.sum_empty, zero_add, pNN, ↓reduceIte]
      rw [← ENNReal.coe_toNNReal hfinU.ne, ← ENNReal.coe_toNNReal hfin0.ne, ← ENNReal.coe_add,
        ENNReal.coe_le_coe]
      exact (tsub_add_cancel_of_le hle_nn).le
    · exact le_rfl
  have hfeas : IsFeasiblePricing G P w (exactSoldCommitment P {u}) p := by
    have h := (isLPFeasibleSold_iff_isFeasiblePricing (Finset.singleton_subset_iff.mpr huP)).mp hLP
    refine (isFeasiblePricing_congr (fun _ _ => rfl) fun x _ => ?_).mp h
    by_cases hxu : x = u <;> simp [p, pNN, hxu]
  have hrev : revenue P p = a := by
    rw [revenue_eq_sum, Finset.sum_eq_single u]
    · simp [p]
    · intro x _ hxu; simp [p, hxu]
    · intro h; exact absurd huP h
  refine ⟨hfeas, hrev, le_antisymm ?_ ?_⟩
  · rw [optRev_le_iff]
    intro q hq
    have hq_lt : q u < ⊤ := pricing_lt_top_of_mem_yes hq huP (Finset.mem_singleton_self u)
    have hq_top : ∀ x ∈ P, x ≠ u → q x = ⊤ := fun x hxP hxu =>
      pricing_eq_top_of_mem_no hq hxP (Finset.mem_sdiff.mpr ⟨hxP, by simpa using hxu⟩)
    let qNN : V → ℝ≥0 := fun x => (q x).toNNReal
    have hq_lp : IsLPFeasibleSold G P {u} w qNN := by
      refine (isLPFeasibleSold_iff_isFeasiblePricing (Finset.singleton_subset_iff.mpr huP)).mpr ?_
      refine (isFeasiblePricing_congr (fun _ _ => rfl) fun x hxP => ?_).mp hq
      by_cases hxu : x = u
      · subst hxu; simp [qNN, ENNReal.coe_toNNReal hq_lt.ne]
      · simp [hxu, hq_top x hxP hxu]
    have h0 := hq_lp.2 ∅ (Finset.empty_subset _)
    simp only [Finset.sum_singleton, Finset.sum_empty, zero_add] at h0
    rw [← ENNReal.coe_toNNReal hfinU.ne, ← ENNReal.coe_toNNReal hfin0.ne, ← ENNReal.coe_add,
      ENNReal.coe_le_coe] at h0
    have hle_a : qNN u ≤ a := le_tsub_of_add_le_right h0
    have hrev_q : revenue P q = qNN u := by
      rw [revenue_eq_sum, Finset.sum_eq_single u]
      · intro x hxP hxu; simp [hq_top x hxP hxu]
      · intro h; exact absurd huP h
    rw [hrev_q]
    exact WithBot.coe_le_coe.mpr (ENNReal.coe_le_coe.mpr hle_a)
  · have h := le_optRev_of_isFeasible hfeas
    rwa [hrev] at h

/-- **Closed-form two-priceable-vertex formula** (Section 3, line 758 of `arXiv:2607.16078`):
for `S = {u, v} ⊆ P` (`u ≠ v`) with `vcOpt G (wQ P ∅ w) < ⊤`, let
`a = vc(w_{v}) - vc(w_{u,v})`, `b = vc(w_{u}) - vc(w_{u,v})`, `c = vc(w_∅) - vc(w_{u,v})`.
Then `opt(G, w, exactSold {u, v}) = min (a + b) c`, attained by
`p(u) = min a c`, `p(v) = min b (c - min a c)`, and `p(x) = ⊤` for `x ∉ {u, v}`. -/
theorem optRev_sold_pair [Finite V] [DecidableEq V] (G : SimpleGraph V) {P : Finset V}
    (w : V → ℝ≥0) {u v : V} (huP : u ∈ P) (hvP : v ∈ P) (huv : u ≠ v)
    (hfin0 : vcOpt G (wQ P ∅ w) < ⊤) :
    let d₀ : ℝ≥0 := (vcOpt G (wQ P {u, v} w)).toNNReal
    let a : ℝ≥0 := (vcOpt G (wQ P {v} w)).toNNReal - d₀
    let b : ℝ≥0 := (vcOpt G (wQ P {u} w)).toNNReal - d₀
    let c : ℝ≥0 := (vcOpt G (wQ P ∅ w)).toNNReal - d₀
    let pu : ℝ≥0 := min a c
    let pv : ℝ≥0 := min b (c - min a c)
    let p : Pricing V :=
      fun x => if x = u then (pu : ℝ≥0∞) else if x = v then (pv : ℝ≥0∞) else ⊤
    IsFeasiblePricing G P w (exactSoldCommitment P {u, v}) p ∧
      revenue P p = min (a + b) c ∧
      optRev G P w (exactSoldCommitment P {u, v}) =
        WithBot.some ((min (a + b) c : ℝ≥0) : ℝ≥0∞) := by
  have hsubUV : ({u, v} : Finset V) ⊆ P := by
    intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact huP
    · rw [Finset.mem_singleton.mp hx']; exact hvP
  have hfinU : vcOpt G (wQ P {u} w) < ⊤ :=
    lt_of_le_of_lt (vcOpt_wQ_le_of_subset G (Finset.empty_subset _) w) hfin0
  have hfinV : vcOpt G (wQ P {v} w) < ⊤ :=
    lt_of_le_of_lt (vcOpt_wQ_le_of_subset G (Finset.empty_subset _) w) hfin0
  have hfinUV : vcOpt G (wQ P {u, v} w) < ⊤ :=
    lt_of_le_of_lt (vcOpt_wQ_le_of_subset G (Finset.empty_subset _) w) hfin0
  let d₀ : ℝ≥0 := (vcOpt G (wQ P {u, v} w)).toNNReal
  let dU : ℝ≥0 := (vcOpt G (wQ P {u} w)).toNNReal
  let dV : ℝ≥0 := (vcOpt G (wQ P {v} w)).toNNReal
  let d0 : ℝ≥0 := (vcOpt G (wQ P ∅ w)).toNNReal
  have hd₀U : d₀ ≤ dU := ENNReal.toNNReal_mono hfinU.ne
    (vcOpt_wQ_le_of_subset G (by simp) w)
  have hd₀V : d₀ ≤ dV := ENNReal.toNNReal_mono hfinV.ne
    (vcOpt_wQ_le_of_subset G (by simp) w)
  have hd₀0 : d₀ ≤ d0 := ENNReal.toNNReal_mono hfin0.ne
    (vcOpt_wQ_le_of_subset G (Finset.empty_subset _) w)
  let a : ℝ≥0 := dV - d₀
  let b : ℝ≥0 := dU - d₀
  let c : ℝ≥0 := d0 - d₀
  let pu : ℝ≥0 := min a c
  let pv : ℝ≥0 := min b (c - min a c)
  have hsum_min : pu + pv = min (a + b) c := by
    rw [← NNReal.coe_inj]
    dsimp only [pu, pv]
    rcases le_total a c with hac | hca
    · rw [min_eq_left hac]
      have hsub : ((c - a : ℝ≥0) : ℝ) = (c : ℝ) - (a : ℝ) := NNReal.coe_sub hac
      rcases le_total b (c - a) with hbc | hcb
      · rw [min_eq_left hbc, min_eq_left (add_le_of_le_tsub_left_of_le hac hbc)]
      · rw [min_eq_right hcb, add_tsub_cancel_of_le hac]
        have hcab : c ≤ a + b := by
          rw [← NNReal.coe_le_coe, NNReal.coe_add]
          have : (c : ℝ) - (a : ℝ) ≤ (b : ℝ) := by rw [← hsub]; exact NNReal.coe_le_coe.mpr hcb
          linarith
        rw [min_eq_right hcab]
    · rw [min_eq_right hca, tsub_self, min_eq_right (show (0 : ℝ≥0) ≤ b from bot_le), add_zero,
        min_eq_right (hca.trans le_self_add)]
  let pNN : V → ℝ≥0 := fun x => if x = u then pu else if x = v then pv else 0
  let p : Pricing V := fun x => if x = u then (pu : ℝ≥0∞) else if x = v then (pv : ℝ≥0∞) else ⊤
  have hLP : IsLPFeasibleSold G P {u, v} w pNN := by
    refine ⟨hfinUV, fun Q hQ => ?_⟩
    have hsumUV : ∑ x ∈ ({u, v} : Finset V), (pNN x : ℝ≥0∞) = (pu : ℝ≥0∞) + (pv : ℝ≥0∞) := by
      rw [Finset.sum_pair huv]; simp [pNN, huv.symm]
    by_cases huQ : u ∈ Q <;> by_cases hvQ : v ∈ Q
    · have hQeq : Q = {u, v} := by
        ext x; constructor
        · exact fun hx => hQ hx
        · intro hx; rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact huQ
          · rw [Finset.mem_singleton.mp hx']; exact hvQ
      rw [hQeq]
    · have hQeq : Q = {u} := by
        ext x; simp only [Finset.mem_singleton]
        constructor
        · intro hx
          rcases Finset.mem_insert.mp (hQ hx) with rfl | hx'
          · rfl
          · exact absurd (Finset.mem_singleton.mp hx' ▸ hx) hvQ
        · rintro rfl; exact huQ
      rw [hQeq, hsumUV, Finset.sum_singleton]
      simp only [pNN, ↓reduceIte]
      rw [← ENNReal.coe_toNNReal hfinUV.ne, ← ENNReal.coe_toNNReal hfinU.ne]
      have hle : (pu + pv) + d₀ ≤ pu + dU := by
        have hpv : pv ≤ b := min_le_left _ _
        calc
          (pu + pv) + d₀ = pu + (pv + d₀) := by ring
          _ ≤ pu + (b + d₀) := add_le_add le_rfl (add_le_add hpv le_rfl)
          _ = pu + dU := by rw [tsub_add_cancel_of_le hd₀U]
      simpa [ENNReal.coe_add] using ENNReal.coe_le_coe.mpr hle
    · have hQeq : Q = {v} := by
        ext x; simp only [Finset.mem_singleton]
        constructor
        · intro hx
          rcases Finset.mem_insert.mp (hQ hx) with rfl | hx'
          · exact absurd hx huQ
          · exact Finset.mem_singleton.mp hx'
        · rintro rfl; exact hvQ
      rw [hQeq, hsumUV, Finset.sum_singleton]
      simp only [pNN, huv.symm, ↓reduceIte]
      rw [← ENNReal.coe_toNNReal hfinUV.ne, ← ENNReal.coe_toNNReal hfinV.ne]
      have hle : (pu + pv) + d₀ ≤ pv + dV := by
        have hpu : pu ≤ a := min_le_left _ _
        calc
          (pu + pv) + d₀ = pv + (pu + d₀) := by ring
          _ ≤ pv + (a + d₀) := add_le_add le_rfl (add_le_add hpu le_rfl)
          _ = pv + dV := by rw [tsub_add_cancel_of_le hd₀V]
      simpa [ENNReal.coe_add] using ENNReal.coe_le_coe.mpr hle
    · have hQeq : Q = ∅ := by
        ext x; simp only [Finset.notMem_empty, iff_false]
        intro hx
        rcases Finset.mem_insert.mp (hQ hx) with rfl | hx'
        · exact huQ hx
        · exact hvQ (Finset.mem_singleton.mp hx' ▸ hx)
      rw [hQeq, hsumUV, Finset.sum_empty, zero_add]
      rw [← ENNReal.coe_toNNReal hfinUV.ne, ← ENNReal.coe_toNNReal hfin0.ne]
      have hle : (pu + pv) + d₀ ≤ d0 := by
        rw [hsum_min]
        calc
          min (a + b) c + d₀ ≤ c + d₀ := add_le_add (min_le_right _ _) le_rfl
          _ = d0 := tsub_add_cancel_of_le hd₀0
      simpa [ENNReal.coe_add] using ENNReal.coe_le_coe.mpr hle
  have hfeas : IsFeasiblePricing G P w (exactSoldCommitment P {u, v}) p := by
    have h := (isLPFeasibleSold_iff_isFeasiblePricing hsubUV).mp hLP
    refine (isFeasiblePricing_congr (fun _ _ => rfl) fun x _ => ?_).mp h
    by_cases hxu : x = u
    · simp [p, pNN, hxu]
    · by_cases hxv : x = v
      · simp [p, pNN, hxv, huv.symm]
      · simp [p, hxu, hxv]
  have hrev : revenue P p = min (a + b) c := by
    rw [revenue_eq_sum, ← Finset.sum_subset hsubUV]
    · rw [Finset.sum_pair huv]
      simp [p, huv.symm, hsum_min]
    · intro x _ hxNot
      have hxu : x ≠ u := fun h => hxNot (by simp [h])
      have hxv : x ≠ v := fun h => hxNot (by simp [h])
      simp [p, hxu, hxv]
  refine ⟨hfeas, hrev, le_antisymm ?_ ?_⟩
  · rw [optRev_le_iff]
    intro q hq
    have hqu_lt : q u < ⊤ := pricing_lt_top_of_mem_yes hq huP (by simp)
    have hqv_lt : q v < ⊤ := pricing_lt_top_of_mem_yes hq hvP (by simp)
    have hq_top : ∀ x ∈ P, x ∉ ({u, v} : Finset V) → q x = ⊤ := fun x hxP hxNot =>
      pricing_eq_top_of_mem_no hq hxP (Finset.mem_sdiff.mpr ⟨hxP, hxNot⟩)
    let qNN : V → ℝ≥0 := fun x => (q x).toNNReal
    have hq_lp : IsLPFeasibleSold G P {u, v} w qNN := by
      refine (isLPFeasibleSold_iff_isFeasiblePricing hsubUV).mpr ?_
      refine (isFeasiblePricing_congr (fun _ _ => rfl) fun x hxP => ?_).mp hq
      by_cases hxUV : x ∈ ({u, v} : Finset V)
      · rcases Finset.mem_insert.mp hxUV with rfl | hx'
        · simp [qNN, ENNReal.coe_toNNReal hqu_lt.ne]
        · rw [Finset.mem_singleton.mp hx']; simp [qNN, ENNReal.coe_toNNReal hqv_lt.ne]
      · simp [hxUV, hq_top x hxP hxUV]
    have hqu_le : qNN u ≤ a := by
      have h := hq_lp.2 {v} (by simp)
      rw [Finset.sum_pair huv, Finset.sum_singleton, ← ENNReal.coe_toNNReal hfinUV.ne,
        ← ENNReal.coe_toNNReal hfinV.ne] at h
      have hnn : (qNN u + qNN v) + d₀ ≤ qNN v + dV := by
        rw [← ENNReal.coe_le_coe]; simpa [ENNReal.coe_add] using h
      have h1 : qNN u + d₀ ≤ dV := by
        have h2 : qNN v + (qNN u + d₀) ≤ qNN v + dV := by
          calc qNN v + (qNN u + d₀) = (qNN u + qNN v) + d₀ := by ring
          _ ≤ qNN v + dV := hnn
        exact le_of_add_le_add_left h2
      exact le_tsub_of_add_le_right h1
    have hqv_le : qNN v ≤ b := by
      have h := hq_lp.2 {u} (by simp)
      rw [Finset.sum_pair huv, Finset.sum_singleton, ← ENNReal.coe_toNNReal hfinUV.ne,
        ← ENNReal.coe_toNNReal hfinU.ne] at h
      have hnn : (qNN u + qNN v) + d₀ ≤ qNN u + dU := by
        rw [← ENNReal.coe_le_coe]; simpa [ENNReal.coe_add] using h
      have h1 : qNN v + d₀ ≤ dU := by
        have h2 : qNN u + (qNN v + d₀) ≤ qNN u + dU := by
          calc qNN u + (qNN v + d₀) = (qNN u + qNN v) + d₀ := by ring
          _ ≤ qNN u + dU := hnn
        exact le_of_add_le_add_left h2
      exact le_tsub_of_add_le_right h1
    have hquv_le : qNN u + qNN v ≤ c := by
      have h := hq_lp.2 ∅ (Finset.empty_subset _)
      rw [Finset.sum_pair huv, Finset.sum_empty, zero_add, ← ENNReal.coe_toNNReal hfinUV.ne,
        ← ENNReal.coe_toNNReal hfin0.ne] at h
      have hnn : (qNN u + qNN v) + d₀ ≤ d0 := by
        rw [← ENNReal.coe_le_coe]; simpa [ENNReal.coe_add] using h
      exact le_tsub_of_add_le_right hnn
    have hrev_q : revenue P q = qNN u + qNN v := by
      rw [revenue_eq_sum, ← Finset.sum_subset hsubUV]
      · exact Finset.sum_pair huv
      · intro x hxP hxNot; simp [hq_top x hxP hxNot]
    rw [hrev_q]
    exact WithBot.coe_le_coe.mpr (ENNReal.coe_le_coe.mpr
      (le_min (add_le_add hqu_le hqv_le) hquv_le))
  · have h := le_optRev_of_isFeasible hfeas
    rwa [hrev] at h

end SmallPriceableClosedForms

end Papers.arxiv_2607_16078
