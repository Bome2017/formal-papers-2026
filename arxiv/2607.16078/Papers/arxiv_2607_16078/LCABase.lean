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

public import Papers.arxiv_2607_16078.TreeStructure

/-!
# Shared Utilities for Tree and Cycle Algorithms

This helper module provides reusable infrastructure for `LCATrees`, `Cycles`, `VisibilityFPT`,
`Pseudopolynomial`, and `NPHardness`:

* Graph-isomorphism invariance of `IsFeasiblePricing`, `revenue`, and `optRev`
  (`iso_isFeasiblePricing_iff`, `iso_optRev_eq`).
* Explicit closed-form optimal pricing witnesses for components with at most two priceable
  vertices (`emptyOptPricing_spec`, `singletonOptPricing_spec`, `pairOptPricing_spec`,
  Section 3, line 758 of `arXiv:2607.16078`).
* Boundary-constrained minimum vertex cover functional (`boundaryVC`) and its disjoint-union,
  root-insertion, and weight-update identities used in the linear-time LCA-tree DP.

## Main definitions

* `Papers.arxiv_2607_16078.minNNWithTop`, `addNNWithTop`, `boundaryVC`.

## Main results

* `Papers.arxiv_2607_16078.iso_isFeasiblePricing_iff`, `iso_optRev_eq`.
* `Papers.arxiv_2607_16078.emptyOptPricing_spec`, `singletonOptPricing_spec`,
  `pairOptPricing_spec`.
* `Papers.arxiv_2607_16078.boundaryVC_eq_vcOpt`, `boundaryVC_disjoint_union`,
  `boundaryVC_insert_root`.
-/

public section

namespace Papers.arxiv_2607_16078

open scoped ENNReal NNReal BigOperators
open SimpleGraph

/-! ### Graph-Isomorphism Invariance of Stackelberg Vertex Cover -/

section IsoInvariance

/-- Transporting `IsFeasiblePricing` and `revenue` across a vertex bijection `e : A ≃ B`
preserving adjacency, priceable set, weights, commitments, and pricings. -/
theorem iso_isFeasiblePricing_iff {A B : Type*} [DecidableEq A] [DecidableEq B]
    {GA : SimpleGraph A} {GB : SimpleGraph B} (e : A ≃ B)
    (he : ∀ a₁ a₂, GA.Adj a₁ a₂ ↔ GB.Adj (e a₁) (e a₂))
    {PA : Finset A} {PB : Finset B} (hP : ∀ a, a ∈ PA ↔ e a ∈ PB)
    {wA : A → ℝ≥0} {wB : B → ℝ≥0} (hw : ∀ a, wA a = wB (e a))
    {CA : Commitment A} {CB : Commitment B}
    (hCY : ∀ a, a ∈ CA.yes ↔ e a ∈ CB.yes) (hCN : ∀ a, a ∈ CA.no ↔ e a ∈ CB.no)
    {pA : Pricing A} {pB : Pricing B} (hp : ∀ a, pA a = pB (e a)) :
    (IsFeasiblePricing GA PA wA CA pA ↔ IsFeasiblePricing GB PB wB CB pB) ∧
    revenue PA pA = revenue PB pB := by
  have hrev : revenue PA pA = revenue PB pB := by
    rw [revenue_eq_sum, revenue_eq_sum]
    refine Finset.sum_bij (fun a _ => e a) (fun a ha => (hP a).mp ha)
      (fun _ _ _ _ h => e.injective h)
      (fun b hb => ⟨e.symm b, (hP _).mpr (by simpa using hb), by simp⟩)
      (fun a _ => by rw [hp a])
  have hcw : ∀ a, combinedWeight PA wA pA a = combinedWeight PB wB pB (e a) := fun a => by
    by_cases ha : a ∈ PA
    · rw [combinedWeight_of_mem ha, combinedWeight_of_mem ((hP a).mp ha), hp a]
    · rw [combinedWeight_of_notMem ha, combinedWeight_of_notMem (mt (hP a).mpr ha), hw a]
  have hfwd : ∀ (XA : Finset A),
      IsMinVertexCover GA (combinedWeight PA wA pA) XA →
      vcWeight (combinedWeight PA wA pA) XA < ⊤ →
      (∀ a ∈ PA, pA a < ⊤ → a ∈ XA) → CA.Satisfies XA →
      IsFeasiblePricing GB PB wB CB pB := by
    intro XA hMin hFin hSell hSat
    let XB : Finset B := XA.map e.toEmbedding
    have hwt_eq : ∀ Y : Finset A, vcWeight (combinedWeight PA wA pA) Y =
        vcWeight (combinedWeight PB wB pB) (Y.map e.toEmbedding) := fun Y => by
      rw [vcWeight_eq_sum, vcWeight_eq_sum, Finset.sum_map]
      exact Finset.sum_congr rfl fun a _ => hcw a
    refine isFeasiblePricing_of_witness (X := XB) ⟨?_, fun YB hYB => ?_⟩
      (hwt_eq XA ▸ hFin) (fun b hb hpb => ?_) ?_
    · intro b₁ b₂ hb
      rcases hMin.isCover ((he (e.symm b₁) (e.symm b₂)).mpr (by simpa using hb)) with h1 | h2
      · left; exact Finset.mem_coe.mpr (Finset.mem_map.mpr
          ⟨e.symm b₁, Finset.mem_coe.mp h1, by simp⟩)
      · right; exact Finset.mem_coe.mpr (Finset.mem_map.mpr
          ⟨e.symm b₂, Finset.mem_coe.mp h2, by simp⟩)
    · let YA : Finset A := YB.map e.symm.toEmbedding
      have hYAcov : GA.IsVertexCover (YA : Set A) := by
        intro a₁ a₂ ha
        rcases hYB ((he a₁ a₂).mp ha) with h1 | h2
        · left; exact Finset.mem_coe.mpr (Finset.mem_map.mpr
            ⟨e a₁, Finset.mem_coe.mp h1, by simp⟩)
        · right; exact Finset.mem_coe.mpr (Finset.mem_map.mpr
            ⟨e a₂, Finset.mem_coe.mp h2, by simp⟩)
      have hmap : YA.map e.toEmbedding = YB := by ext b; simp [YA]
      rw [← hwt_eq XA, ← hmap, ← hwt_eq YA]
      exact hMin.min_le YA hYAcov
    · exact Finset.mem_map.mpr ⟨e.symm b, hSell (e.symm b) ((hP _).mpr (by simpa using hb))
        (by simpa [hp] using hpb), by simp⟩
    · rw [Commitment.satisfies_iff] at hSat ⊢
      refine ⟨fun b hb => Finset.mem_map.mpr ⟨e.symm b, hSat.1 ((hCY _).mpr (by simpa using hb)),
          by simp⟩, ?_⟩
      rw [Finset.disjoint_left]
      intro b hbN hbX
      obtain ⟨a, haX, rfl⟩ := Finset.mem_map.mp hbX
      exact Finset.disjoint_left.mp hSat.2 ((hCN a).mpr hbN) haX
  refine ⟨⟨fun h => let ⟨X, h1, h2, h3, h4⟩ := h.exists_witness; hfwd X h1 h2 h3 h4,
    fun h => ?_⟩, hrev⟩
  obtain ⟨XB, hMin, hFin, hSell, hSat⟩ := h.exists_witness
  let XA : Finset A := XB.map e.symm.toEmbedding
  have hwt_eq : ∀ Y : Finset B, vcWeight (combinedWeight PB wB pB) Y =
      vcWeight (combinedWeight PA wA pA) (Y.map e.symm.toEmbedding) := fun Y => by
    rw [vcWeight_eq_sum, vcWeight_eq_sum, Finset.sum_map]
    exact Finset.sum_congr rfl fun b _ => by simpa using (hcw (e.symm b)).symm
  refine isFeasiblePricing_of_witness (X := XA) ⟨?_, fun YA hYA => ?_⟩
    (hwt_eq XB ▸ hFin) (fun a ha hpa => ?_) ?_
  · intro a₁ a₂ ha
    rcases hMin.isCover ((he a₁ a₂).mp ha) with h1 | h2
    · left; exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨e a₁, Finset.mem_coe.mp h1, by simp⟩)
    · right; exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨e a₂, Finset.mem_coe.mp h2, by simp⟩)
  · let YB : Finset B := YA.map e.toEmbedding
    have hYBcov : GB.IsVertexCover (YB : Set B) := by
      intro b₁ b₂ hb
      rcases hYA ((he (e.symm b₁) (e.symm b₂)).mpr (by simpa using hb)) with h1 | h2
      · left; exact Finset.mem_coe.mpr (Finset.mem_map.mpr
          ⟨e.symm b₁, Finset.mem_coe.mp h1, by simp⟩)
      · right; exact Finset.mem_coe.mpr (Finset.mem_map.mpr
          ⟨e.symm b₂, Finset.mem_coe.mp h2, by simp⟩)
    have hmap : YB.map e.symm.toEmbedding = YA := by ext a; simp [YB]
    rw [← hwt_eq XB, ← hmap, ← hwt_eq YB]
    exact hMin.min_le YB hYBcov
  · exact Finset.mem_map.mpr ⟨e a, hSell (e a) ((hP a).mp ha) (by simpa [hp] using hpa), by simp⟩
  · rw [Commitment.satisfies_iff] at hSat ⊢
    refine ⟨fun a ha => Finset.mem_map.mpr ⟨e a, hSat.1 ((hCY a).mp ha), by simp⟩, ?_⟩
    rw [Finset.disjoint_left]
    intro a haN haX
    obtain ⟨b, hbX, hab⟩ := Finset.mem_map.mp haX
    have : b = e a := by rw [← hab]; simp
    subst this
    exact Finset.disjoint_left.mp hSat.2 ((hCN a).mp haN) hbX

/-- `optRev` is invariant under graph isomorphisms preserving priceable sets, weights, and
commitments. -/
theorem iso_optRev_eq {A B : Type*} [DecidableEq A] [DecidableEq B]
    {GA : SimpleGraph A} {GB : SimpleGraph B} (e : A ≃ B)
    (he : ∀ a₁ a₂, GA.Adj a₁ a₂ ↔ GB.Adj (e a₁) (e a₂))
    {PA : Finset A} {PB : Finset B} (hP : ∀ a, a ∈ PA ↔ e a ∈ PB)
    {wA : A → ℝ≥0} {wB : B → ℝ≥0} (hw : ∀ a, wA a = wB (e a))
    {CA : Commitment A} {CB : Commitment B}
    (hCY : ∀ a, a ∈ CA.yes ↔ e a ∈ CB.yes) (hCN : ∀ a, a ∈ CA.no ↔ e a ∈ CB.no) :
    optRev GA PA wA CA = optRev GB PB wB CB := by
  apply le_antisymm
  · rw [optRev_le_iff]; intro pA hpA
    let pB : Pricing B := fun b => pA (e.symm b)
    have h := iso_isFeasiblePricing_iff e he hP hw hCY hCN (pA := pA) (pB := pB)
      (fun a => by simp [pB])
    rw [h.2]
    exact le_optRev_of_isFeasible (h.1.mp hpA)
  · rw [optRev_le_iff]; intro pB hpB
    let pA : Pricing A := fun a => pB (e a)
    have h := iso_isFeasiblePricing_iff e he hP hw hCY hCN (pA := pA) (pB := pB) (fun _ => rfl)
    rw [← h.2]
    exact le_optRev_of_isFeasible (h.1.mpr hpB)

end IsoInvariance

/-! ### Closed-Form Optimal Pricings for At Most Two Priceable Vertices -/

section SmallPriceablePricing

variable {V : Type*}

/-- Coercion from `WithTop ℝ≥0` to `ℝ≥0∞`. -/
def coeWithTopNNReal : WithTop ℝ≥0 → ℝ≥0∞
  | some x => (x : ℝ≥0∞)
  | ⊤ => ⊤

@[simp]
theorem coeWithTopNNReal_top : coeWithTopNNReal ⊤ = ⊤ := by rfl

theorem coeWithTopNNReal_coe (x : ℝ≥0) :
    coeWithTopNNReal (x : WithTop ℝ≥0) = (x : ℝ≥0∞) := by rfl

theorem coeWithTopNNReal_some (x : ℝ≥0) :
    coeWithTopNNReal (some x) = (x : ℝ≥0∞) := by rfl

/-- Truncated `min` of a finite `a : ℝ≥0` with `b : WithTop ℝ≥0` (always finite). -/
def minNNWithTop (a : ℝ≥0) : WithTop ℝ≥0 → ℝ≥0
  | some b => min a b
  | ⊤ => a

theorem coe_minNNWithTop (a : ℝ≥0) (b : WithTop ℝ≥0) :
    ((minNNWithTop a b : ℝ≥0) : ℝ≥0∞) = min (a : ℝ≥0∞) (coeWithTopNNReal b) := by
  cases b with
  | top => simp [minNNWithTop, coeWithTopNNReal]
  | coe x => simp [minNNWithTop, coeWithTopNNReal, ENNReal.coe_min]

/-- Adding a finite `a : ℝ≥0` to `b : WithTop ℝ≥0`. -/
def addNNWithTop (a : ℝ≥0) : WithTop ℝ≥0 → WithTop ℝ≥0
  | some b => some (a + b)
  | ⊤ => ⊤

theorem coe_addNNWithTop (a : ℝ≥0) (b : WithTop ℝ≥0) :
    coeWithTopNNReal (addNNWithTop a b) = (a : ℝ≥0∞) + coeWithTopNNReal b := by
  cases b with
  | top => simp [addNNWithTop, coeWithTopNNReal]
  | coe x =>
    change (((a + x : ℝ≥0) : ℝ≥0∞)) = (a : ℝ≥0∞) + (x : ℝ≥0∞)
    exact ENNReal.coe_add a x

/-- All-`⊤` pricing is feasible for selling `∅` with revenue `0` whenever `vcOpt G (wQ P ∅ w) < ⊤`.
-/
theorem emptyOptPricing_spec [Finite V] [DecidableEq V] {G : SimpleGraph V} {P : Finset V}
    {w : V → ℝ≥0} (hfin : vcOpt G (wQ P ∅ w) < ⊤) :
    IsFeasiblePricing G P w (exactSoldCommitment P ∅) (fun _ => ⊤) ∧
    revenue P (fun _ => ⊤) = 0 ∧
    WithBot.some (0 : ℝ≥0∞) = optRev G P w (exactSoldCommitment P ∅) := by
  obtain ⟨hfeas, hopt⟩ := optRev_sold_empty G P w hfin
  exact ⟨hfeas, by rw [revenue_eq_sum]; simp, hopt.symm⟩

/-- Closed-form optimal pricing for a single sold priceable vertex `u ∈ P`:
`p(u) = d_∅ - d_u` achieves `optRev G P w (exactSoldCommitment P {u})`. -/
theorem singletonOptPricing_spec [Finite V] [DecidableEq V] {G : SimpleGraph V} {P : Finset V}
    {u : V} (huP : u ∈ P) {w : V → ℝ≥0} {du d0 : ℝ≥0}
    (hdu : vcOpt G (wQ P {u} w) = (du : ℝ≥0∞))
    (hd0 : vcOpt G (wQ P ∅ w) = (d0 : ℝ≥0∞)) :
    let p : Pricing V := fun x => if x = u then ((d0 - du : ℝ≥0) : ℝ≥0∞) else ⊤
    IsFeasiblePricing G P w (exactSoldCommitment P {u}) p ∧
    revenue P p = d0 - du ∧
    WithBot.some (((d0 - du : ℝ≥0) : ℝ≥0∞)) = optRev G P w (exactSoldCommitment P {u}) := by
  have h := optRev_sold_singleton G w huP (by rw [hd0]; exact ENNReal.coe_lt_top)
  simp only [hdu, hd0, ENNReal.toNNReal_coe] at h
  exact ⟨h.1, h.2.1, h.2.2.symm⟩

/-- Closed-form optimal pricing for selling two distinct priceable vertices `u, v ∈ P`
(Section 3, line 758 of `arXiv:2607.16078`): with `a = d_v - d_{uv}`, `b = d_u - d_{uv}`,
`c = d_∅ - d_{uv}`, setting `pu = min a c` and `pv = min b (c - min a c)` gives a feasible
pricing attaining the exact optimum `min (a + b) c`. -/
theorem pairOptPricing_spec [Finite V] [DecidableEq V] {G : SimpleGraph V} {P : Finset V}
    {u v : V} (huP : u ∈ P) (hvP : v ∈ P) (huv : u ≠ v) {w : V → ℝ≥0}
    {duv du dv d0 : ℝ≥0}
    (hduv : vcOpt G (wQ P {u, v} w) = (duv : ℝ≥0∞))
    (hdu : vcOpt G (wQ P {u} w) = (du : ℝ≥0∞))
    (hdv : vcOpt G (wQ P {v} w) = (dv : ℝ≥0∞))
    (hd0 : vcOpt G (wQ P ∅ w) = (d0 : ℝ≥0∞)) :
    let a := dv - duv
    let b := du - duv
    let c := d0 - duv
    let pu := min a c
    let pv := min b (c - pu)
    let p : Pricing V := fun x =>
      if x = u then (pu : ℝ≥0∞) else if x = v then (pv : ℝ≥0∞) else ⊤
    IsFeasiblePricing G P w (exactSoldCommitment P {u, v}) p ∧
    revenue P p = pu + pv ∧
    pu + pv = min (a + b) c ∧
    WithBot.some (((pu + pv : ℝ≥0) : ℝ≥0∞)) = optRev G P w (exactSoldCommitment P {u, v}) := by
  intro a b c pu pv p
  have hsum_eq : pu + pv = min (a + b) c := by
    dsimp only [pu, pv]
    rcases le_total a c with hac | hca
    · rw [min_eq_left hac]
      rcases le_total b (c - a) with hbc | hcb
      · rw [min_eq_left hbc, min_eq_left]
        exact (add_le_add le_rfl hbc).trans (by rw [add_comm, tsub_add_cancel_of_le hac])
      · rw [min_eq_right hcb, add_comm, tsub_add_cancel_of_le hac, min_eq_right]
        exact (tsub_add_cancel_of_le hac).symm.trans_le
          (by rw [add_comm]; exact add_le_add le_rfl hcb)
    · rw [min_eq_right hca, tsub_self c, min_eq_right zero_le, add_zero, min_eq_right]
      exact hca.trans le_self_add
  have h := optRev_sold_pair G w huP hvP huv (by rw [hd0]; exact ENNReal.coe_lt_top)
  simp only [hduv, hdu, hdv, hd0, ENNReal.toNNReal_coe] at h
  exact ⟨h.1, h.2.1.trans hsum_eq.symm, hsum_eq, by rw [hsum_eq, h.2.2]⟩

end SmallPriceablePricing

/-! ### Boundary-Constrained Minimum Vertex Covers -/

section BoundaryVC

variable {V : Type*}

/-- Minimum vertex cover weight on the induced subgraph `T[S]` subject to predicate `pred X`. -/
noncomputable def boundaryVC (T : SimpleGraph V) (S : Finset V)
    (c : V → ℝ≥0∞) (pred : Finset V → Prop) : ℝ≥0∞ :=
  ⨅ (X : Finset V) (_ : X ⊆ S ∧ (∀ x ∈ S, ∀ y ∈ S, T.Adj x y → x ∈ X ∨ y ∈ X) ∧ pred X),
    vcWeight c X

theorem boundaryVC_eq_vcOpt [Finite V] (T : SimpleGraph V) (S : Finset V)
    (c : V → ℝ≥0∞) :
    boundaryVC T S c (fun _ => True) = vcOpt (inducedSubgraph T S) (fun x => c x.1) := by
  classical
  apply le_antisymm
  · obtain ⟨X, hX⟩ := exists_isMinVertexCover (inducedSubgraph T S) (fun x => c x.1)
    rw [← hX.vcWeight_eq_vcOpt]
    let X' : Finset V := X.map ⟨Subtype.val, Subtype.val_injective⟩
    have hX'sub : X' ⊆ S := fun v hv => by
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hv; exact x.2
    have hX'vc : ∀ x ∈ S, ∀ y ∈ S, T.Adj x y → x ∈ X' ∨ y ∈ X' := fun x hx y hy hadj => by
      have hadjS : (inducedSubgraph T S).Adj ⟨x, hx⟩ ⟨y, hy⟩ := hadj
      rcases hX.isCover hadjS with h1 | h2
      · left; exact Finset.mem_map.mpr ⟨⟨x, hx⟩, Finset.mem_coe.mp h1, rfl⟩
      · right; exact Finset.mem_map.mpr ⟨⟨y, hy⟩, Finset.mem_coe.mp h2, rfl⟩
    have hwt : vcWeight c X' = vcWeight (fun x : {v // v ∈ S} => c x.1) X := by
      rw [vcWeight_eq_sum, vcWeight_eq_sum, Finset.sum_map]; rfl
    rw [← hwt]
    exact iInf₂_le X' ⟨hX'sub, hX'vc, trivial⟩
  · refine le_iInf fun X => le_iInf fun ⟨hXsub, hXvc, _⟩ => ?_
    let Xs : Finset {v // v ∈ S} := restrictFinset S X
    have hcov : (inducedSubgraph T S).IsVertexCover (Xs : Set {v // v ∈ S}) := by
      intro x y hxy
      rcases hXvc x.1 x.2 y.1 y.2 hxy with hx | hy
      · left; exact Finset.mem_coe.mpr (mem_restrictFinset.mpr hx)
      · right; exact Finset.mem_coe.mpr (mem_restrictFinset.mpr hy)
    have hwt : vcWeight (fun x : {v // v ∈ S} => c x.1) Xs = vcWeight c X := by
      rw [vcWeight_eq_sum, vcWeight_eq_sum]
      refine Finset.sum_bij (fun x _ => x.1) (fun x hx => mem_restrictFinset.mp hx)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun v hv => ⟨⟨v, hXsub hv⟩, mem_restrictFinset.mpr hv, rfl⟩) (fun _ _ => rfl)
    exact (vcOpt_le_of_isVertexCover hcov).trans_eq hwt

theorem boundaryVC_congr_weight (T : SimpleGraph V) (S : Finset V)
    {c₁ c₂ : V → ℝ≥0∞} (hc : ∀ v ∈ S, c₁ v = c₂ v) (Q : Finset V → Prop) :
    boundaryVC T S c₁ Q = boundaryVC T S c₂ Q := by
  dsimp only [boundaryVC]
  refine iInf_congr fun X => iInf_congr fun hX => ?_
  rw [vcWeight_eq_sum, vcWeight_eq_sum]
  exact Finset.sum_congr rfl fun v hv => hc v (hX.1 hv)

theorem boundaryVC_congr_pred (T : SimpleGraph V) (S : Finset V)
    (c : V → ℝ≥0∞) {Q₁ Q₂ : Finset V → Prop} (hQ : ∀ X, X ⊆ S → (Q₁ X ↔ Q₂ X)) :
    boundaryVC T S c Q₁ = boundaryVC T S c Q₂ := by
  dsimp only [boundaryVC]
  refine iInf_congr fun X => ?_
  by_cases h1 : X ⊆ S ∧ (∀ x ∈ S, ∀ y ∈ S, T.Adj x y → x ∈ X ∨ y ∈ X) ∧ Q₁ X
  · have h2 : X ⊆ S ∧ (∀ x ∈ S, ∀ y ∈ S, T.Adj x y → x ∈ X ∨ y ∈ X) ∧ Q₂ X :=
      ⟨h1.1, h1.2.1, (hQ X h1.1).mp h1.2.2⟩
    rw [iInf_pos h1, iInf_pos h2]
  · have h2 : ¬(X ⊆ S ∧ (∀ x ∈ S, ∀ y ∈ S, T.Adj x y → x ∈ X ∨ y ∈ X) ∧ Q₂ X) := fun h =>
      h1 ⟨h.1, h.2.1, (hQ X h.1).mpr h.2.2⟩
    rw [iInf_neg h1, iInf_neg h2]

theorem boundaryVC_min_split (T : SimpleGraph V) (S : Finset V)
    (c : V → ℝ≥0∞) (Q : Finset V → Prop) (x : V) :
    min (boundaryVC T S c (fun X => x ∈ X ∧ Q X))
        (boundaryVC T S c (fun X => x ∉ X ∧ Q X)) =
      boundaryVC T S c Q := by
  apply le_antisymm
  · refine le_iInf fun X => le_iInf fun ⟨hsub, hvc, hQ⟩ => ?_
    by_cases hx : x ∈ X
    · exact (min_le_left _ _).trans (iInf₂_le X ⟨hsub, hvc, hx, hQ⟩)
    · exact (min_le_right _ _).trans (iInf₂_le X ⟨hsub, hvc, hx, hQ⟩)
  · refine le_min ?_ ?_ <;>
      (refine le_iInf fun X => le_iInf fun ⟨hsub, hvc, _, hQ⟩ => iInf₂_le X ⟨hsub, hvc, hQ⟩)

theorem boundaryVC_update_top [DecidableEq V] (T : SimpleGraph V) (S : Finset V)
    (c : V → ℝ≥0∞) (x : V) (Q : Finset V → Prop) :
    boundaryVC T S (fun y => if y = x then ⊤ else c y) Q =
      boundaryVC T S c (fun X => x ∉ X ∧ Q X) := by
  apply le_antisymm
  · refine le_iInf fun X => le_iInf fun ⟨hsub, hvc, hxNot, hQ⟩ => ?_
    have hwt : vcWeight (fun y => if y = x then ⊤ else c y) X = vcWeight c X := by
      rw [vcWeight_eq_sum, vcWeight_eq_sum]
      exact Finset.sum_congr rfl fun y hy => ite_eq_right fun (heq : y = x) => hxNot (heq ▸ hy)
    rw [← hwt]; exact iInf₂_le X ⟨hsub, hvc, hQ⟩
  · refine le_iInf fun X => le_iInf fun ⟨hsub, hvc, hQ⟩ => ?_
    by_cases hx : x ∈ X
    · have htop : vcWeight (fun y => if y = x then ⊤ else c y) X = ⊤ := by
        rw [vcWeight_eq_sum, ← Finset.add_sum_erase _ _ hx]; simp
      rw [htop]; exact le_top
    · have hwt : vcWeight (fun y => if y = x then ⊤ else c y) X = vcWeight c X := by
        rw [vcWeight_eq_sum, vcWeight_eq_sum]
        exact Finset.sum_congr rfl fun y hy => ite_eq_right fun (heq : y = x) => hx (heq ▸ hy)
      rw [hwt]; exact iInf₂_le X ⟨hsub, hvc, hx, hQ⟩

theorem boundaryVC_update_zero [DecidableEq V] (T : SimpleGraph V) {S : Finset V}
    (c : V → ℝ≥0∞) {x : V} (hxS : x ∈ S) (Q : Finset V → Prop)
    (hQ : ∀ X, Q (insert x X) ↔ Q X) :
    boundaryVC T S (fun y => if y = x then 0 else c y) Q =
      boundaryVC T S (fun y => if y = x then 0 else c y) (fun X => x ∈ X ∧ Q X) := by
  apply le_antisymm
  · exact le_iInf fun X => le_iInf fun ⟨hsub, hvc, _, hQ⟩ => iInf₂_le X ⟨hsub, hvc, hQ⟩
  · refine le_iInf fun X => le_iInf fun ⟨hsub, hvc, hQX⟩ => ?_
    have hwt : vcWeight (fun y => if y = x then 0 else c y) (insert x X) =
        vcWeight (fun y => if y = x then 0 else c y) X := by
      by_cases hxX : x ∈ X
      · rw [Finset.insert_eq_of_mem hxX]
      · rw [vcWeight_eq_sum, vcWeight_eq_sum, Finset.sum_insert hxX]; simp
    rw [← hwt]
    refine iInf₂_le (insert x X) ⟨Finset.insert_subset hxS hsub, fun a ha b hb hab => ?_,
      Finset.mem_insert_self x X, (hQ X).mpr hQX⟩
    exact (hvc a ha b hb hab).imp Finset.mem_insert_of_mem Finset.mem_insert_of_mem

theorem boundaryVC_disjoint_union [DecidableEq V] (T : SimpleGraph V)
    {S₁ S₂ : Finset V} (hdisj : Disjoint S₁ S₂)
    (hnoCross : ∀ x ∈ S₁, ∀ y ∈ S₂, ¬T.Adj x y)
    (c : V → ℝ≥0∞) (P₁ P₂ : Finset V → Prop)
    (hP₁ : ∀ X, P₁ (X ∩ S₁) ↔ P₁ X) (hP₂ : ∀ X, P₂ (X ∩ S₂) ↔ P₂ X) :
    boundaryVC T S₁ c P₁ + boundaryVC T S₂ c P₂ =
      boundaryVC T (S₁ ∪ S₂) c (fun X => P₁ X ∧ P₂ X) := by
  apply le_antisymm
  · refine le_iInf fun X => le_iInf fun ⟨hXsub, hXvc, hXP₁, hXP₂⟩ => ?_
    have hsplit : X = (X ∩ S₁) ∪ (X ∩ S₂) := by
      ext v; simp only [Finset.mem_union, Finset.mem_inter]
      exact ⟨fun hv => (Finset.mem_union.mp (hXsub hv)).imp (fun h => ⟨hv, h⟩) (fun h => ⟨hv, h⟩),
        fun h => h.elim And.left And.left⟩
    have hdisjX : Disjoint (X ∩ S₁) (X ∩ S₂) :=
      hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
    have hwt : vcWeight c X = vcWeight c (X ∩ S₁) + vcWeight c (X ∩ S₂) := by
      conv_lhs => rw [hsplit]
      rw [vcWeight_eq_sum, vcWeight_eq_sum, vcWeight_eq_sum, Finset.sum_union hdisjX]
    rw [hwt]
    refine add_le_add (iInf₂_le (X ∩ S₁) ⟨Finset.inter_subset_right, fun x hx y hy hxy => ?_,
        (hP₁ X).mpr hXP₁⟩)
      (iInf₂_le (X ∩ S₂) ⟨Finset.inter_subset_right, fun x hx y hy hxy => ?_,
        (hP₂ X).mpr hXP₂⟩)
    · exact (hXvc x (Finset.mem_union_left S₂ hx) y (Finset.mem_union_left S₂ hy) hxy).imp
        (fun h => Finset.mem_inter.mpr ⟨h, hx⟩) (fun h => Finset.mem_inter.mpr ⟨h, hy⟩)
    · exact (hXvc x (Finset.mem_union_right S₁ hx) y (Finset.mem_union_right S₁ hy) hxy).imp
        (fun h => Finset.mem_inter.mpr ⟨h, hx⟩) (fun h => Finset.mem_inter.mpr ⟨h, hy⟩)
  · by_cases h1 : ∃ X₁, X₁ ⊆ S₁ ∧ (∀ x ∈ S₁, ∀ y ∈ S₁, T.Adj x y → x ∈ X₁ ∨ y ∈ X₁) ∧ P₁ X₁
    · by_cases h2 : ∃ X₂, X₂ ⊆ S₂ ∧ (∀ x ∈ S₂, ∀ y ∈ S₂, T.Adj x y → x ∈ X₂ ∨ y ∈ X₂) ∧ P₂ X₂
      · obtain ⟨X₁₀, hX₁₀⟩ := h1
        obtain ⟨X₂₀, hX₂₀⟩ := h2
        have hEq : boundaryVC T S₁ c P₁ + boundaryVC T S₂ c P₂ =
            ⨅ a : {X₁ // X₁ ⊆ S₁ ∧ (∀ x ∈ S₁, ∀ y ∈ S₁, T.Adj x y → x ∈ X₁ ∨ y ∈ X₁) ∧ P₁ X₁},
            ⨅ b : {X₂ // X₂ ⊆ S₂ ∧ (∀ x ∈ S₂, ∀ y ∈ S₂, T.Adj x y → x ∈ X₂ ∨ y ∈ X₂) ∧ P₂ X₂},
              (vcWeight c a.1 + vcWeight c b.1) := by
          have : Nonempty {X₁ // X₁ ⊆ S₁ ∧ (∀ x ∈ S₁, ∀ y ∈ S₁, T.Adj x y → x ∈ X₁ ∨ y ∈ X₁) ∧
              P₁ X₁} := ⟨⟨X₁₀, hX₁₀⟩⟩
          have : Nonempty {X₂ // X₂ ⊆ S₂ ∧ (∀ x ∈ S₂, ∀ y ∈ S₂, T.Adj x y → x ∈ X₂ ∨ y ∈ X₂) ∧
              P₂ X₂} := ⟨⟨X₂₀, hX₂₀⟩⟩
          dsimp only [boundaryVC]
          rw [iInf_subtype', iInf_subtype', ENNReal.iInf_add]
          exact iInf_congr fun _ => ENNReal.add_iInf
        rw [hEq]
        refine le_iInf fun a => le_iInf fun b => ?_
        have hdisjAB : Disjoint a.1 b.1 := hdisj.mono a.2.1 b.2.1
        have hwt : vcWeight c (a.1 ∪ b.1) = vcWeight c a.1 + vcWeight c b.1 := by
          rw [vcWeight_eq_sum, vcWeight_eq_sum, vcWeight_eq_sum, Finset.sum_union hdisjAB]
        rw [← hwt]
        have hinter1 : (a.1 ∪ b.1) ∩ S₁ = a.1 := by
          ext v; simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨ha | hb, hv1⟩
            · exact ha
            · exact absurd hv1 (Finset.disjoint_right.mp hdisj (b.2.1 hb))
          · intro ha; exact ⟨Or.inl ha, a.2.1 ha⟩
        have hinter2 : (a.1 ∪ b.1) ∩ S₂ = b.1 := by
          ext v; simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨ha | hb, hv2⟩
            · exact absurd hv2 (Finset.disjoint_left.mp hdisj (a.2.1 ha))
            · exact hb
          · intro hb; exact ⟨Or.inr hb, b.2.1 hb⟩
        refine iInf₂_le (a.1 ∪ b.1) ⟨Finset.union_subset_union a.2.1 b.2.1, fun x hx y hy hxy => ?_,
          (hP₁ _).mp (by rw [hinter1]; exact a.2.2.2),
          (hP₂ _).mp (by rw [hinter2]; exact b.2.2.2)⟩
        rcases Finset.mem_union.mp hx with hx1 | hx2 <;>
          rcases Finset.mem_union.mp hy with hy1 | hy2
        · exact (a.2.2.1 x hx1 y hy1 hxy).imp
            (Finset.mem_union_left b.1) (Finset.mem_union_left b.1)
        · exact absurd hxy (hnoCross x hx1 y hy2)
        · exact absurd hxy.symm (hnoCross y hy1 x hx2)
        · exact (b.2.2.1 x hx2 y hy2 hxy).imp
            (Finset.mem_union_right a.1) (Finset.mem_union_right a.1)
      · push Not at h2
        have htop : boundaryVC T S₂ c P₂ = ⊤ := by
          dsimp only [boundaryVC]; rw [iInf_eq_top]
          intro X; rw [iInf_eq_top]; intro hX; exact absurd hX.2.2 (h2 X hX.1 hX.2.1)
        rw [htop, add_top]; exact le_top
    · push Not at h1
      have htop : boundaryVC T S₁ c P₁ = ⊤ := by
        dsimp only [boundaryVC]; rw [iInf_eq_top]
        intro X; rw [iInf_eq_top]; intro hX; exact absurd hX.2.2 (h1 X hX.1 hX.2.1)
      rw [htop, top_add]; exact le_top

theorem boundaryVC_insert_root [DecidableEq V] (T : SimpleGraph V)
    {x : V} {S R : Finset V} (hxNot : x ∉ S) (hRsub : R ⊆ S)
    (hnb : ∀ y ∈ S, T.Adj x y ↔ y ∈ R) (c : V → ℝ≥0∞) (Q : Finset V → Prop)
    (hQ : ∀ X, Q (X.erase x) ↔ Q X) :
    (c x + boundaryVC T S c Q = boundaryVC T (insert x S) c (fun X => x ∈ X ∧ Q X)) ∧
    (boundaryVC T S c (fun X => R ⊆ X ∧ Q X) =
      boundaryVC T (insert x S) c (fun X => x ∉ X ∧ Q X)) := by
  constructor
  · apply le_antisymm
    · refine le_iInf fun X => le_iInf fun ⟨hXsub, hXvc, hxX, hQX⟩ => ?_
      have hsub' : X.erase x ⊆ S := fun y hy =>
        (Finset.mem_insert.mp (hXsub (Finset.mem_of_mem_erase hy))).resolve_left
          (Finset.mem_erase.mp hy).1
      have hvc' : ∀ a ∈ S, ∀ b ∈ S, T.Adj a b → a ∈ X.erase x ∨ b ∈ X.erase x :=
        fun a ha b hb hab =>
          (hXvc a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hab).imp
            (fun h => Finset.mem_erase.mpr ⟨fun heq => hxNot (heq ▸ ha), h⟩)
            (fun h => Finset.mem_erase.mpr ⟨fun heq => hxNot (heq ▸ hb), h⟩)
      have hwt : vcWeight c X = c x + vcWeight c (X.erase x) := by
        rw [vcWeight_eq_sum, vcWeight_eq_sum, Finset.add_sum_erase _ _ hxX]
      rw [hwt]
      exact add_le_add le_rfl (iInf₂_le (X.erase x) ⟨hsub', hvc', (hQ X).mpr hQX⟩)
    · dsimp only [boundaryVC]; rw [ENNReal.add_iInf]
      refine le_iInf fun X' => ?_
      by_cases hX' : X' ⊆ S ∧ (∀ a ∈ S, ∀ b ∈ S, T.Adj a b → a ∈ X' ∨ b ∈ X') ∧ Q X'
      · rw [iInf_pos hX']
        have hxNot' : x ∉ X' := fun h => hxNot (hX'.1 h)
        have hwt : vcWeight c (insert x X') = c x + vcWeight c X' := by
          rw [vcWeight_eq_sum, vcWeight_eq_sum, Finset.sum_insert hxNot']
        rw [← hwt]
        have hQX' : Q (insert x X') := (hQ _).mp (by rw [Finset.erase_insert hxNot']; exact hX'.2.2)
        refine iInf₂_le (insert x X') ⟨Finset.insert_subset_insert x hX'.1,
          fun a ha b hb hab => ?_, Finset.mem_insert_self x X', hQX'⟩
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · exact Or.inl (Finset.mem_insert_self _ _)
        · rcases Finset.mem_insert.mp hb with rfl | hb'
          · exact Or.inr (Finset.mem_insert_self _ _)
          · exact (hX'.2.1 a ha' b hb' hab).imp Finset.mem_insert_of_mem Finset.mem_insert_of_mem
      · rw [iInf_neg hX', add_top]; exact le_top
  · apply le_antisymm
    · refine le_iInf fun X => le_iInf fun ⟨hXsub, hXvc, hxNotX, hQX⟩ => ?_
      have hsub' : X ⊆ S := fun y hy =>
        (Finset.mem_insert.mp (hXsub hy)).resolve_left fun heq => hxNotX (heq ▸ hy)
      have hvc' : ∀ a ∈ S, ∀ b ∈ S, T.Adj a b → a ∈ X ∨ b ∈ X := fun a ha b hb hab =>
        hXvc a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hab
      have hR : R ⊆ X := fun y hy => by
        have hyS : y ∈ S := hRsub hy
        have hadj : T.Adj x y := (hnb y hyS).mpr hy
        exact (hXvc x (Finset.mem_insert_self x S) y (Finset.mem_insert_of_mem hyS)
          hadj).resolve_left hxNotX
      exact iInf₂_le X ⟨hsub', hvc', hR, hQX⟩
    · refine le_iInf fun X => le_iInf fun ⟨hXsub, hXvc, hRX, hQX⟩ => ?_
      have hxNotX : x ∉ X := fun h => hxNot (hXsub h)
      refine iInf₂_le X ⟨hXsub.trans (Finset.subset_insert x S), fun a ha b hb hab => ?_,
        hxNotX, hQX⟩
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact absurd hab (T.loopless.irrefl _)
        · exact Or.inr (hRX ((hnb b hb').mp hab))
      · rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact Or.inl (hRX ((hnb a ha').mp hab.symm))
        · exact hXvc a ha' b hb' hab

theorem boundaryVC_empty_eq_zero (T : SimpleGraph V) (c : V → ℝ≥0∞)
    (Q : Finset V → Prop) (hQ0 : Q ∅) :
    boundaryVC T ∅ c Q = 0 := by
  apply le_antisymm
  · exact (iInf₂_le (∅ : Finset V)
      ⟨Finset.Subset.refl _, fun _ h => absurd h (Finset.notMem_empty _), hQ0⟩).trans
      (by simp [vcWeight_eq_sum])
  · exact bot_le

theorem boundaryVC_eq_top_of_empty (T : SimpleGraph V) (S : Finset V)
    (c : V → ℝ≥0∞) (Q : Finset V → Prop)
    (h : ∀ X : Finset V, X ⊆ S → (∀ a ∈ S, ∀ b ∈ S, T.Adj a b → a ∈ X ∨ b ∈ X) → ¬Q X) :
    boundaryVC T S c Q = ⊤ := by
  dsimp only [boundaryVC]
  rw [iInf_eq_top]
  intro X
  rw [iInf_eq_top]
  rintro ⟨hXsub, hXvc, hQX⟩
  exact absurd hQX (h X hXsub hXvc)

/-- Local structural invariant of a rooted subtree `s` of an LCA tree: duplicate-free vertices,
hereditary on children, and every fixed-price node `x ∉ P` has at most one child subtree
containing a priceable vertex. -/
def RootedTree.IsLCASubtree (P : Finset V) : RootedTree V → Prop
  | .node x cs =>
    (RootedTree.node x cs).verts.Nodup ∧
    (∀ c ∈ cs, c.IsLCASubtree P) ∧
    (x ∉ P → ∀ c₁ ∈ cs, ∀ c₂ ∈ cs,
      (∃ p₁ ∈ c₁.verts, p₁ ∈ P) → (∃ p₂ ∈ c₂.verts, p₂ ∈ P) → c₁ = c₂)

theorem RootedTree.isLCASubtree_node_iff (P : Finset V) (x : V) (cs : List (RootedTree V)) :
    (RootedTree.node x cs).IsLCASubtree P ↔
      (RootedTree.node x cs).verts.Nodup ∧
      (∀ c ∈ cs, c.IsLCASubtree P) ∧
      (x ∉ P → ∀ c₁ ∈ cs, ∀ c₂ ∈ cs,
        (∃ p₁ ∈ c₁.verts, p₁ ∈ P) → (∃ p₂ ∈ c₂.verts, p₂ ∈ P) → c₁ = c₂) := by
  simp [RootedTree.IsLCASubtree]

/-- Every rooting of an LCA tree satisfies `IsLCASubtree P` at every subtree. -/
theorem RootedTree.isLCASubtree_of_isLCATree {T : SimpleGraph V} {t : RootedTree V}
    (ht : t.IsRootingOf T) {P : Finset V} (hLCA : IsLCATree T P t.root) :
    t.IsLCASubtree P := by
  have hT : T.IsTree := ht.isTree
  have haux : ∀ s : RootedTree V, s.verts.Nodup →
      (∀ a b, s.AdjRel a b → T.Adj a b) →
      (∀ v ∈ s.verts, v ∈ (treePath hT t.root s.root).1.support → v = s.root) →
      s.IsLCASubtree P := by
    refine RootedTree.recOn' (P := fun s => s.verts.Nodup →
        (∀ a b, s.AdjRel a b → T.Adj a b) →
        (∀ v ∈ s.verts, v ∈ (treePath hT t.root s.root).1.support → v = s.root) →
        s.IsLCASubtree P) (fun x cs ih hnodup hadj hinter => ?_)
    have hnodup' : x ∉ cs.flatMap RootedTree.verts ∧ (cs.flatMap RootedTree.verts).Nodup := by
      rw [RootedTree.verts_node, List.nodup_cons] at hnodup; exact hnodup
    have hchild_nodup : ∀ c ∈ cs, c.verts.Nodup := by
      intro c hc
      have hcs := hnodup'.2
      clear hnodup hnodup' ih hadj hinter
      induction cs with
      | nil => cases hc
      | cons d rest ihr =>
        simp only [List.flatMap_cons, List.nodup_append] at hcs
        rcases List.mem_cons.mp hc with rfl | hrest
        · exact hcs.1
        · exact ihr hrest hcs.2.1
    have hdisj : ∀ c₁ ∈ cs, ∀ c₂ ∈ cs, c₁ ≠ c₂ → ∀ v ∈ c₁.verts, v ∉ c₂.verts := by
      intro c₁ hc₁ c₂ hc₂ hne v hv₁ hv₂
      have hcs := hnodup'.2
      clear hnodup hnodup' ih hadj hinter hchild_nodup
      induction cs with
      | nil => cases hc₁
      | cons d rest ihr =>
        simp only [List.flatMap_cons, List.nodup_append] at hcs
        rcases List.mem_cons.mp hc₁ with rfl | h1
        · rcases List.mem_cons.mp hc₂ with rfl | h2
          · exact hne rfl
          · exact hcs.2.2 v hv₁ v (List.mem_flatMap.mpr ⟨c₂, h2, hv₂⟩) rfl
        · rcases List.mem_cons.mp hc₂ with rfl | h2
          · exact hcs.2.2 v hv₂ v (List.mem_flatMap.mpr ⟨c₁, h1, hv₁⟩) rfl
          · exact ihr h1 h2 hcs.2.1
    have hadj_c : ∀ c ∈ cs, ∀ a b, c.AdjRel a b → T.Adj a b := fun c hc a b h =>
      hadj a b ((RootedTree.adjRel_node_iff x cs a b).mpr (Or.inr ⟨c, hc, h⟩))
    have hxc : ∀ c ∈ cs, T.Adj x c.root := fun c hc => hadj x c.root
      ((RootedTree.adjRel_node_iff x cs x c.root).mpr (Or.inl ⟨c, hc, Or.inl ⟨rfl, rfl⟩⟩))
    have hxNotC : ∀ c ∈ cs, x ∉ c.verts := fun c hc hxIn =>
      hnodup'.1 (List.mem_flatMap.mpr ⟨c, hc, hxIn⟩)
    have hpath_xv : ∀ c ∈ cs, ∀ v ∈ c.verts,
        x ∈ (treePath hT t.root v).1.support ∧
        ∀ y ∈ (treePath hT x v).1.support, y = x ∨ y ∈ c.verts := by
      intro c hc v hv
      obtain ⟨q, hqPath, hqSub⟩ := RootedTree.exists_path_in_verts c (hadj_c c hc) v hv
      have hxNotQ : x ∉ q.support := fun h => hxNotC c hc (hqSub x h)
      have hconsPath : (Walk.cons (hxc c hc) q).IsPath := Walk.IsPath.cons hqPath hxNotQ
      have hxv_eq : (treePath hT x v).1 = Walk.cons (hxc c hc) q :=
        treePath_eq_of_isPath hT _ hconsPath
      have hxv_in : ∀ y ∈ (treePath hT x v).1.support, y = x ∨ y ∈ c.verts := by
        intro y hy
        rw [hxv_eq, Walk.support_cons, List.mem_cons] at hy
        exact hy.imp id (hqSub y)
      have happ_path : ((treePath hT t.root x).1.append (treePath hT x v).1).IsPath := by
        rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
        refine ⟨(treePath hT t.root x).2.support_nodup, (treePath hT x v).2.support_nodup.tail,
          fun y hy1 z hz2 hyz => ?_⟩
        subst hyz
        have hz_mem : y ∈ (treePath hT x v).1.support := List.mem_of_mem_tail hz2
        have hy_s : y ∈ (RootedTree.node x cs).verts := by
          rw [RootedTree.verts_node, List.mem_cons]
          exact (hxv_in y hz_mem).imp id fun h => List.mem_flatMap.mpr ⟨c, hc, h⟩
        have hyx : y = x := by
          have h1 := hinter y hy_s (by rw [RootedTree.root_node]; exact hy1)
          rwa [RootedTree.root_node] at h1
        subst hyx
        rw [hxv_eq, Walk.support_cons, List.tail_cons] at hz2
        exact hxNotQ hz2
      refine ⟨?_, hxv_in⟩
      rw [treePath_eq_of_isPath hT _ happ_path, Walk.mem_support_append_iff]
      exact Or.inl (Walk.end_mem_support _)
    rw [RootedTree.isLCASubtree_node_iff]
    refine ⟨hnodup, fun c hc => ih c hc (hchild_nodup c hc) (hadj_c c hc) fun v hv hvPath => ?_,
      fun hxF c₁ hc₁ c₂ hc₂ ⟨p₁, hp₁c, hp₁P⟩ ⟨p₂, hp₂c, hp₂P⟩ => ?_⟩
    · have hc_root_in := (hpath_xv c hc c.root (RootedTree.root_mem_verts c)).1
      have hxc_path : (treePath hT x c.root).1 = Walk.cons (hxc c hc) Walk.nil :=
        treePath_eq_of_isPath hT _ (Walk.IsPath.cons Walk.IsPath.nil (by simp [(hxc c hc).ne]))
      rw [← treePath_append_of_mem hT hc_root_in, Walk.mem_support_append_iff] at hvPath
      rcases hvPath with hv_rx | hv_xc
      · have hv_s : v ∈ (RootedTree.node x cs).verts := by
          rw [RootedTree.verts_node]
          exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c, hc, hv⟩)
        have hvx : v = x := by
          have h1 := hinter v hv_s (by rw [RootedTree.root_node]; exact hv_rx)
          rwa [RootedTree.root_node] at h1
        exact absurd (hvx ▸ hv) (hxNotC c hc)
      · rw [hxc_path, Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.mem_singleton] at hv_xc
        rcases hv_xc with rfl | rfl
        · exact absurd hv (hxNotC c hc)
        · rfl
    · by_contra hne
      obtain ⟨hx_p₁, hp₁_in⟩ := hpath_xv c₁ hc₁ p₁ hp₁c
      obtain ⟨hx_p₂, hp₂_in⟩ := hpath_xv c₂ hc₂ p₂ hp₂c
      have hpath12 : ((treePath hT p₁ x).1.append (treePath hT x p₂).1).IsPath := by
        rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
        refine ⟨(treePath hT p₁ x).2.support_nodup, (treePath hT x p₂).2.support_nodup.tail,
          fun y hy1 z hz2 hyz => ?_⟩
        subst hyz
        have hy1' : y ∈ (treePath hT x p₁).1.support := (mem_support_treePath_symm hT).mp hy1
        have hz2' : y ∈ (treePath hT x p₂).1.support := List.mem_of_mem_tail hz2
        rcases hp₁_in y hy1' with hyx | hyc₁
        · subst hyx
          have hnd := (treePath hT y p₂).2.support_nodup
          cases h : (treePath hT y p₂).1 with
          | nil => rw [h] at hz2; simp at hz2
          | cons _ _ =>
            rw [h, Walk.support_cons, List.nodup_cons] at hnd
            rw [h, Walk.support_cons, List.tail_cons] at hz2
            exact hnd.1 hz2
        · rcases hp₂_in y hz2' with rfl | hyc₂
          · exact hxNotC c₁ hc₁ hyc₁
          · exact hdisj c₁ hc₁ c₂ hc₂ hne y hyc₁ hyc₂
      have hx_p1p2 : x ∈ (treePath hT p₁ p₂).1.support := by
        rw [treePath_eq_of_isPath hT _ hpath12, Walk.mem_support_append_iff]
        exact Or.inl (Walk.end_mem_support _)
      exact hxF (hLCA.lca_mem hp₁P hp₂P
        ((isLCA_iff_mem_three_paths hT).mpr ⟨hx_p₁, hx_p₂, hx_p1p2⟩))
  exact haux t ht.nodup (fun a b h => (ht.adj_iff a b).mp h) fun v _ hv => by
    rw [treePath_self hT, Walk.support_nil, List.mem_singleton] at hv
    exact hv

end BoundaryVC

end Papers.arxiv_2607_16078
