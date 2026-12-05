module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Fryzlewicz, "LABS: Extending the
   scope of binary segmentation via a look-ahead device", arXiv:2608.21122 (v1),
   https://arxiv.org/abs/2608.21122. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_2608_21122.Algorithm
public import Papers.arxiv_2608_21122.ModelSelectionPrep

import Mathlib.Tactic.Linarith

/-!
# Proposal Tree, Breakpoint Sweep, and Size-Indexed sSIC Path for LABS

Formalizes the threshold-independent binary proposal tree, bottom-up breakpoint sweep,
equivalence with `labs` and `labsGrid`, finiteness of the full threshold path
$\{\hat{\mathcal{T}}(\lambda) : \lambda \ge 0\}$, and the size-indexed sSIC selection
procedure (`Definition S5.1` / `\ref{def:sizepath}`) from Supplement Section S5.6 of
Fryzlewicz (2026).

## Main declarations

- `ProposalTree`, `plSearch`, `buildProposalTree`, `buildGridProposalTree`, `evalProposalTree`:
  proposal tree construction and bottom-up look-ahead evaluation reproducing `labs`
  (`evalProposalTree_buildProposalTree_eq_labs`) and `labsGrid`
  (`evalProposalTree_buildGridProposalTree_eq_labsGrid`).
- `proposalTreeBreakpoints`, `proposalTreeOutputs`, `evalProposalTree_congr_gt`,
  `labs_range_finite`, `labsGrid_range_finite`: exact bottom-up threshold breakpoints and
  finiteness of the set of outputs across all $\lambda \ge 0$.
- `allThresholdOutputs`, `sizeIndexedPath`, `sizeIndexedRep`, `sizeIndexedSSICMinimizer`:
  capped size-indexed solution path $\Pi_n^K$, minimum-RSS per-size representatives
  $\mathcal{T}_k$, and the selected set $\hat{\mathcal{T}}^K$ with membership and sSIC
  optimality via `sSIC_min_eq_size_min` (`\ref{lem:reduce}`).

## Source correspondence

Formalizes Supplement Section S5.6 (Definition S5.1 `\ref{def:sizepath}` and the 4-step
proposal-tree path computation) of Piotr Fryzlewicz, *"LABS: Extending the scope of binary
segmentation via a look-ahead device"*, `arXiv:2608.21122v1`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_21122

section ProposalTreeAlgorithm

/-- Threshold-independent binary proposal tree recorded by Step 1 of the path algorithm
(Supplement Section S5.6): each internal node stores its window `(s, e]`, proposal `bHat`, and
proposal contrast value `W`, together with left and right child proposal trees. -/
inductive ProposalTree : Type
  | leaf (s e : ℕ) : ProposalTree
  | node (s e bHat : ℕ) (W : ℝ) (left right : ProposalTree) : ProposalTree

/-- Plain-LABS single-window search operator matching the re-test step of `labs`. -/
def plSearch (B : ℕ → ℕ → Finset ℕ) (C : ℕ → ℕ → ℕ → ℝ) (s e : ℕ) : Option (ℕ × ℝ) :=
  if hne : (B s e).Nonempty then
    let bHat := leftmostArgmax (B s e) hne (C s e)
    some (bHat, C s e bHat)
  else none

/-- Definitional unfolding lemma for `plSearch`. -/
theorem plSearch_def (B : ℕ → ℕ → Finset ℕ) (C : ℕ → ℕ → ℕ → ℝ) (s e : ℕ) :
    plSearch B C s e =
      if hne : (B s e).Nonempty then
        let bHat := leftmostArgmax (B s e) hne (C s e)
        some (bHat, C s e bHat)
      else none := by rfl

/-- Builds the threshold-independent binary proposal tree for `labs` on `(s, e]`. -/
def buildProposalTree (B : ℕ → ℕ → Finset ℕ) (C : ℕ → ℕ → ℕ → ℝ) (s e : ℕ) : ProposalTree :=
  if h : (B s e).Nonempty ∧ ∀ b ∈ B s e, s < b ∧ b < e then
    let bHat := leftmostArgmax (B s e) h.1 (C s e)
    ProposalTree.node s e bHat (C s e bHat)
      (buildProposalTree B C s bHat) (buildProposalTree B C bHat e)
  else ProposalTree.leaf s e
termination_by e - s
decreasing_by
  all_goals
    have hb := h.2 _ (leftmostArgmax_mem (B s e) h.1 (C s e))
    omega

/-- Definitional unfolding lemma for `buildProposalTree`. -/
theorem buildProposalTree_def (B : ℕ → ℕ → Finset ℕ) (C : ℕ → ℕ → ℕ → ℝ) (s e : ℕ) :
    buildProposalTree B C s e =
      if h : (B s e).Nonempty ∧ ∀ b ∈ B s e, s < b ∧ b < e then
        let bHat := leftmostArgmax (B s e) h.1 (C s e)
        ProposalTree.node s e bHat (C s e bHat)
          (buildProposalTree B C s bHat) (buildProposalTree B C bHat e)
      else ProposalTree.leaf s e := by
  rw [buildProposalTree]

/-- Builds the threshold-independent binary proposal tree for `labsGrid` with proposal grid size
`M` on `(s, e]`. -/
def buildGridProposalTree (B : ℕ → ℕ → Finset ℕ) (C : ℕ → ℕ → ℕ → ℝ) (M s e : ℕ) :
    ProposalTree :=
  match gridSearch B C M s e with
  | none => ProposalTree.leaf s e
  | some (bHat, W) =>
    if _hbd : s < bHat ∧ bHat < e then
      ProposalTree.node s e bHat W
        (buildGridProposalTree B C M s bHat) (buildGridProposalTree B C M bHat e)
    else ProposalTree.leaf s e
termination_by e - s
decreasing_by all_goals omega

/-- Unfolding of `buildGridProposalTree` when `gridSearch` returns `none`. -/
theorem buildGridProposalTree_eq_none (B : ℕ → ℕ → Finset ℕ) (C : ℕ → ℕ → ℕ → ℝ)
    (M s e : ℕ) (hgs : gridSearch B C M s e = none) :
    buildGridProposalTree B C M s e = ProposalTree.leaf s e := by
  rw [buildGridProposalTree, hgs]

/-- Unfolding of `buildGridProposalTree` when `gridSearch` returns an interior split `(bHat, W)`. -/
theorem buildGridProposalTree_eq_some (B : ℕ → ℕ → Finset ℕ) (C : ℕ → ℕ → ℕ → ℝ)
    {M s e bHat : ℕ} {W : ℝ} (hgs : gridSearch B C M s e = some (bHat, W))
    (hbd : s < bHat ∧ bHat < e) :
    buildGridProposalTree B C M s e =
      ProposalTree.node s e bHat W
        (buildGridProposalTree B C M s bHat) (buildGridProposalTree B C M bHat e) := by
  rw [buildGridProposalTree, hgs]
  exact dite_eq_left hbd

/-- Bottom-up look-ahead evaluation of a `ProposalTree` at threshold `lam` using re-test operator
`retest` (Step 2 of Supplement Section S5.6). -/
def evalProposalTree (retest : ℕ → ℕ → Option (ℕ × ℝ)) : ProposalTree → ℝ → Finset ℕ
  | .leaf _ _, _ => ∅
  | .node s e bHat W left right, lam =>
    if W > lam then
      let L := evalProposalTree retest left lam
      let R := evalProposalTree retest right lam
      if L.Nonempty ∨ R.Nonempty then
        let s' := if hL : L.Nonempty then L.max' hL else s
        let e' := if hR : R.Nonempty then R.min' hR else e
        match retest s' e' with
        | some (bHat', W') => if W' > lam then L ∪ {bHat'} ∪ R else L ∪ R
        | none => L ∪ R
      else L ∪ {bHat} ∪ R
    else ∅

/-- Evaluation of `evalProposalTree` at a leaf returns `∅`. -/
theorem evalProposalTree_leaf (retest : ℕ → ℕ → Option (ℕ × ℝ)) (s e : ℕ) (lam : ℝ) :
    evalProposalTree retest (.leaf s e) lam = ∅ := by rfl

/-- Evaluation of `evalProposalTree` at an internal node. -/
theorem evalProposalTree_node (retest : ℕ → ℕ → Option (ℕ × ℝ)) (s e bHat : ℕ) (W : ℝ)
    (left right : ProposalTree) (lam : ℝ) :
    evalProposalTree retest (.node s e bHat W left right) lam =
      if W > lam then
        let L := evalProposalTree retest left lam
        let R := evalProposalTree retest right lam
        if L.Nonempty ∨ R.Nonempty then
          let s' := if hL : L.Nonempty then L.max' hL else s
          let e' := if hR : R.Nonempty then R.min' hR else e
          match retest s' e' with
          | some (bHat', W') => if W' > lam then L ∪ {bHat'} ∪ R else L ∪ R
          | none => L ∪ R
        else L ∪ {bHat} ∪ R
      else ∅ := by rfl

/-- Evaluating `buildProposalTree B C s e` with `plSearch B C` reproduces `labs B C s e lam`
identically whenever candidate sets `B u v` lie strictly inside `(u, v)`. -/
theorem evalProposalTree_buildProposalTree_eq_labs (B : ℕ → ℕ → Finset ℕ)
    (C : ℕ → ℕ → ℕ → ℝ) (hB : ∀ u v b, b ∈ B u v → u < b ∧ b < v) (s e : ℕ) (lam : ℝ) :
    evalProposalTree (plSearch B C) (buildProposalTree B C s e) lam = labs B C s e lam := by
  induction hn : e - s using Nat.strong_induction_on generalizing s e with
  | ind n ih =>
    rw [buildProposalTree_def, labs_eq B C hB]
    by_cases hne : (B s e).Nonempty
    · have h : (B s e).Nonempty ∧ ∀ b ∈ B s e, s < b ∧ b < e := ⟨hne, hB s e⟩
      rw [dite_eq_left h, dite_eq_left hne]
      dsimp only
      set bHat := leftmostArgmax (B s e) hne (C s e)
      have hb := hB s e bHat (leftmostArgmax_mem (B s e) hne (C s e))
      rw [evalProposalTree_node]
      by_cases hgt : C s e bHat > lam
      · rw [ite_eq_left hgt, ite_eq_left hgt]
        have ihL := ih (bHat - s) (by omega) s bHat rfl
        have ihR := ih (e - bHat) (by omega) bHat e rfl
        dsimp only at ihL ihR ⊢
        rw [ihL, ihR]
        set L := labs B C s bHat lam
        set R := labs B C bHat e lam
        by_cases hLR : L.Nonempty ∨ R.Nonempty
        · rw [ite_eq_left hLR, ite_eq_left hLR]
          dsimp only [plSearch]
          set s' := if hL : L.Nonempty then L.max' hL else s
          set e' := if hR : R.Nonempty then R.min' hR else e
          by_cases hne' : (B s' e').Nonempty
          · rw [dite_eq_left hne', dite_eq_left hne']
          · rw [dite_eq_right hne', dite_eq_right hne']
        · rw [ite_eq_right hLR, ite_eq_right hLR]
      · rw [ite_eq_right hgt, ite_eq_right hgt]
    · have h : ¬ ((B s e).Nonempty ∧ ∀ b ∈ B s e, s < b ∧ b < e) := fun h' ↦ hne h'.1
      rw [dite_eq_right h, dite_eq_right hne, evalProposalTree_leaf]

/-- Evaluating `buildGridProposalTree B C M s e` with `gridSearch B C R` reproduces
`labsGrid B C s e lam M R` identically whenever `s ≤ e` and `B u v ⊆ Finset.Ioo u v`. -/
theorem evalProposalTree_buildGridProposalTree_eq_labsGrid (B : ℕ → ℕ → Finset ℕ)
    (C : ℕ → ℕ → ℕ → ℝ) (hB : ∀ u v b, b ∈ B u v → u < b ∧ b < v)
    {s e : ℕ} (hse : s ≤ e) (lam : ℝ) (M R : ℕ) :
    evalProposalTree (gridSearch B C R) (buildGridProposalTree B C M s e) lam =
      labsGrid B C s e lam M R := by
  induction hn : e - s using Nat.strong_induction_on generalizing s e with
  | ind n ih =>
    rw [labsGrid_eq B C hB]
    cases hgs : gridSearch B C M s e with
    | none => rw [buildGridProposalTree_eq_none B C M s e hgs, evalProposalTree_leaf]
    | some p =>
      rcases p with ⟨bHat, W⟩
      have hb_mem := (gridSearch_some_mem B C M s e bHat W hgs).1
      obtain ⟨gp, _, hbp⟩ := Finset.mem_biUnion.mp hb_mem
      have hb_gp := hB _ _ bHat hbp
      have hb : s < bHat ∧ bHat < e :=
        ⟨(s_le_gridPoint s e M hse gp.1).trans_lt hb_gp.1,
          hb_gp.2.trans_le (gridPoint_le_e s e M hse gp.2)⟩
      rw [buildGridProposalTree_eq_some B C hgs hb, evalProposalTree_node]
      dsimp only
      by_cases hgt : W > lam
      · rw [ite_eq_left hgt, ite_eq_left hgt]
        have ihL := ih (bHat - s) (by omega) hb.1.le rfl
        have ihR := ih (e - bHat) (by omega) hb.2.le rfl
        rw [ihL, ihR]
        set L := labsGrid B C s bHat lam M R
        set Rset := labsGrid B C bHat e lam M R
        by_cases hLR : L.Nonempty ∨ Rset.Nonempty
        · rw [ite_eq_left hLR, ite_eq_left hLR]
          set s' := if hL : L.Nonempty then L.max' hL else s
          set e' := if hR : Rset.Nonempty then Rset.min' hR else e
          cases gridSearch B C R s' e' with
          | none => rfl
          | some p' => rcases p' with ⟨bHat', W'⟩; rfl
        · rw [ite_eq_right hLR, ite_eq_right hLR]
      · rw [ite_eq_right hgt, ite_eq_right hgt]

end ProposalTreeAlgorithm

section BreakpointSweep

/-- Non-negative threshold breakpoint grid `insert 0 (bp.filter (0 ≤ ·))` induced by `bp`. -/
def nonnegGrid (bp : Finset ℝ) : Finset ℝ :=
  have := Classical.decEq ℝ
  have := Classical.propDecidable
  insert (0 : ℝ) (bp.filter fun x ↦ 0 ≤ x)

/-- Definitional unfolding lemma for `nonnegGrid`. -/
theorem nonnegGrid_def (bp : Finset ℝ) :
    nonnegGrid bp =
      (have := Classical.decEq ℝ
      have := Classical.propDecidable
      insert (0 : ℝ) (bp.filter fun x ↦ 0 ≤ x)) := by rfl

/-- Membership characterization for `nonnegGrid`. -/
theorem mem_nonnegGrid {bp : Finset ℝ} {x : ℝ} :
    x ∈ nonnegGrid bp ↔ x = 0 ∨ x ∈ bp ∧ 0 ≤ x := by
  classical
  rw [nonnegGrid_def]
  dsimp only
  rw [Finset.mem_insert, Finset.mem_filter]

/-- Zero always belongs to `nonnegGrid bp`. -/
theorem zero_mem_nonnegGrid (bp : Finset ℝ) : (0 : ℝ) ∈ nonnegGrid bp :=
  mem_nonnegGrid.mpr (Or.inl rfl)

/-- Exact bottom-up threshold breakpoints of a `ProposalTree` under re-test operator `retest`
(Supplement Section S5.6): collects child breakpoints together with node proposal contrasts and
look-ahead re-test values evaluated across the induced non-negative threshold grid. -/
def proposalTreeBreakpoints (retest : ℕ → ℕ → Option (ℕ × ℝ)) : ProposalTree → Finset ℝ
  | .leaf _ _ => ∅
  | .node s e _ W left right =>
    have := Classical.decEq ℝ
    let bpC := proposalTreeBreakpoints retest left ∪ proposalTreeBreakpoints retest right
    let retests : Finset ℝ :=
      (nonnegGrid bpC).biUnion fun lam₀ ↦
        let L := evalProposalTree retest left lam₀
        let R := evalProposalTree retest right lam₀
        if L.Nonempty ∨ R.Nonempty then
          let s' := if hL : L.Nonempty then L.max' hL else s
          let e' := if hR : R.Nonempty then R.min' hR else e
          match retest s' e' with
          | some (_, W') => {W'}
          | none => ∅
        else ∅
    insert W (bpC ∪ retests)

/-- Breakpoint set of a leaf proposal tree is empty. -/
theorem proposalTreeBreakpoints_leaf (retest : ℕ → ℕ → Option (ℕ × ℝ)) (s e : ℕ) :
    proposalTreeBreakpoints retest (.leaf s e) = ∅ := by rfl

/-- Breakpoint set of an internal node of a proposal tree. -/
theorem proposalTreeBreakpoints_node (retest : ℕ → ℕ → Option (ℕ × ℝ))
    (s e bHat : ℕ) (W : ℝ) (left right : ProposalTree) :
    proposalTreeBreakpoints retest (.node s e bHat W left right) =
      (have := Classical.decEq ℝ
      let bpC := proposalTreeBreakpoints retest left ∪ proposalTreeBreakpoints retest right
      let retests : Finset ℝ :=
        (nonnegGrid bpC).biUnion fun lam₀ ↦
          let L := evalProposalTree retest left lam₀
          let R := evalProposalTree retest right lam₀
          if L.Nonempty ∨ R.Nonempty then
            let s' := if hL : L.Nonempty then L.max' hL else s
            let e' := if hR : R.Nonempty then R.min' hR else e
            match retest s' e' with
            | some (_, W') => {W'}
            | none => ∅
          else ∅
      insert W (bpC ∪ retests)) := by rfl

private noncomputable def stepCutoff (bp : Finset ℝ) (lam : ℝ) (hlam : 0 ≤ lam) : ℝ :=
  have := Classical.propDecidable
  ((nonnegGrid bp).filter fun x ↦ x ≤ lam).max'
    ⟨0, Finset.mem_filter.mpr ⟨zero_mem_nonnegGrid bp, hlam⟩⟩

private lemma stepCutoff_spec (bp : Finset ℝ) (lam : ℝ) (hlam : 0 ≤ lam) :
    stepCutoff bp lam hlam ∈ nonnegGrid bp ∧
      0 ≤ stepCutoff bp lam hlam ∧
      stepCutoff bp lam hlam ≤ lam ∧
      ∀ c ∈ bp, c > stepCutoff bp lam hlam ↔ c > lam := by
  classical
  have hmem_max :
      stepCutoff bp lam hlam ∈ (nonnegGrid bp).filter fun x : ℝ ↦ x ≤ lam := by
    unfold stepCutoff
    dsimp only
    exact Finset.max'_mem ((nonnegGrid bp).filter fun x : ℝ ↦ x ≤ lam)
      ⟨0, Finset.mem_filter.mpr ⟨zero_mem_nonnegGrid bp, hlam⟩⟩
  have hmem_grid : stepCutoff bp lam hlam ∈ nonnegGrid bp := (Finset.mem_filter.mp hmem_max).1
  have hle_lam : stepCutoff bp lam hlam ≤ lam := (Finset.mem_filter.mp hmem_max).2
  have hnn : 0 ≤ stepCutoff bp lam hlam := by
    unfold stepCutoff
    dsimp only
    exact Finset.le_max' ((nonnegGrid bp).filter fun x : ℝ ↦ x ≤ lam) 0
      (Finset.mem_filter.mpr ⟨zero_mem_nonnegGrid bp, hlam⟩)
  refine ⟨hmem_grid, hnn, hle_lam, fun c hc ↦ ⟨fun hgt ↦ ?_, fun hgt ↦ hle_lam.trans_lt hgt⟩⟩
  by_contra hle
  rw [not_lt] at hle
  have hcnn : 0 ≤ c := hnn.trans hgt.le
  have hc_le : c ≤ stepCutoff bp lam hlam := by
    unfold stepCutoff
    dsimp only
    exact Finset.le_max' ((nonnegGrid bp).filter fun x : ℝ ↦ x ≤ lam) c
      (Finset.mem_filter.mpr ⟨mem_nonnegGrid.mpr (Or.inr ⟨hc, hcnn⟩), hle⟩)
  exact (not_lt_of_ge hc_le) hgt

/-- Right-continuity congruence for `evalProposalTree`: any two non-negative thresholds inducing
the same strict `>` inequalities on `proposalTreeBreakpoints retest t` yield identical outputs. -/
theorem evalProposalTree_congr_gt (retest : ℕ → ℕ → Option (ℕ × ℝ)) :
    ∀ (t : ProposalTree) {lam₁ lam₂ : ℝ}, 0 ≤ lam₁ → 0 ≤ lam₂ →
      (∀ c ∈ proposalTreeBreakpoints retest t, c > lam₁ ↔ c > lam₂) →
      evalProposalTree retest t lam₁ = evalProposalTree retest t lam₂
  | .leaf _ _, _, _, _, _, _ => rfl
  | .node s e bHat W left right, lam₁, lam₂, h₁, h₂, hagree => by
    classical
    rw [proposalTreeBreakpoints_node] at hagree
    dsimp only at hagree
    have hW : W > lam₁ ↔ W > lam₂ := hagree W (Finset.mem_insert_self _ _)
    have hagreeL : ∀ c ∈ proposalTreeBreakpoints retest left, c > lam₁ ↔ c > lam₂ :=
      fun c hc ↦ hagree c (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_union_left _ hc)))
    have hagreeR : ∀ c ∈ proposalTreeBreakpoints retest right, c > lam₁ ↔ c > lam₂ :=
      fun c hc ↦ hagree c (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_union_right _ hc)))
    have hL_eq : evalProposalTree retest left lam₁ = evalProposalTree retest left lam₂ :=
      evalProposalTree_congr_gt retest left h₁ h₂ hagreeL
    have hR_eq : evalProposalTree retest right lam₁ = evalProposalTree retest right lam₂ :=
      evalProposalTree_congr_gt retest right h₁ h₂ hagreeR
    rw [evalProposalTree_node, evalProposalTree_node]
    by_cases hW1 : W > lam₁
    · have hW2 : W > lam₂ := hW.mp hW1
      rw [ite_eq_left hW1, ite_eq_left hW2]
      dsimp only
      rw [← hL_eq, ← hR_eq]
      set L := evalProposalTree retest left lam₁
      set R := evalProposalTree retest right lam₁
      by_cases hLR : L.Nonempty ∨ R.Nonempty
      · rw [ite_eq_left hLR, ite_eq_left hLR]
        set s' := if hL : L.Nonempty then L.max' hL else s
        set e' := if hR : R.Nonempty then R.min' hR else e
        cases hret : retest s' e' with
        | none => rfl
        | some p =>
          rcases p with ⟨bHat', W'⟩
          dsimp only
          let bpC := proposalTreeBreakpoints retest left ∪ proposalTreeBreakpoints retest right
          let lam₀ := stepCutoff bpC lam₁ h₁
          obtain ⟨hlam₀_mem, hlam₀_nn, _, hlam₀_agree⟩ := stepCutoff_spec bpC lam₁ h₁
          have hL₀ : evalProposalTree retest left lam₀ = L :=
            evalProposalTree_congr_gt retest left hlam₀_nn h₁
              (fun c hc ↦ hlam₀_agree c (Finset.mem_union_left _ hc))
          have hR₀ : evalProposalTree retest right lam₀ = R :=
            evalProposalTree_congr_gt retest right hlam₀_nn h₁
              (fun c hc ↦ hlam₀_agree c (Finset.mem_union_right _ hc))
          have hW'_mem : W' ∈ proposalTreeBreakpoints retest (.node s e bHat W left right) := by
            rw [proposalTreeBreakpoints_node]
            dsimp only
            refine Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)
            refine Finset.mem_biUnion.mpr ⟨lam₀, hlam₀_mem, ?_⟩
            rw [hL₀, hR₀, ite_eq_left hLR]
            change W' ∈
              (match retest s' e' with | some (_, W') => {W'} | none => ∅ : Finset ℝ)
            rw [hret]
            exact Finset.mem_singleton_self W'
          have hW' : W' > lam₁ ↔ W' > lam₂ := hagree W' hW'_mem
          by_cases hgt' : W' > lam₁
          · rw [ite_eq_left hgt', ite_eq_left (hW'.mp hgt')]
          · rw [ite_eq_right hgt', ite_eq_right (mt hW'.mpr hgt')]
      · rw [ite_eq_right hLR, ite_eq_right hLR]
    · have hW2 : ¬ (W > lam₂) := mt hW.mpr hW1
      rw [ite_eq_right hW1, ite_eq_right hW2]

/-- Every output of `evalProposalTree` at a non-negative threshold `lam ≥ 0` is already attained
at a threshold `lam₀` in `nonnegGrid (proposalTreeBreakpoints retest t)`. -/
theorem exists_breakpoint_evalProposalTree (retest : ℕ → ℕ → Option (ℕ × ℝ)) (t : ProposalTree)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃ lam₀ ∈ nonnegGrid (proposalTreeBreakpoints retest t),
      0 ≤ lam₀ ∧ evalProposalTree retest t lam₀ = evalProposalTree retest t lam := by
  let bp := proposalTreeBreakpoints retest t
  obtain ⟨hmem, hnn, _, hagree⟩ := stepCutoff_spec bp lam hlam
  exact ⟨stepCutoff bp lam hlam, hmem, hnn, evalProposalTree_congr_gt retest t hnn hlam hagree⟩

/-- Finite collection of all distinct outputs produced by evaluating a `ProposalTree` across
non-negative thresholds via its bottom-up breakpoint grid (Step 3 of Supplement Section S5.6). -/
def proposalTreeOutputs (retest : ℕ → ℕ → Option (ℕ × ℝ)) (t : ProposalTree) :
    Finset (Finset ℕ) :=
  (nonnegGrid (proposalTreeBreakpoints retest t)).image (evalProposalTree retest t)

/-- Definitional unfolding lemma for `proposalTreeOutputs`. -/
theorem proposalTreeOutputs_def (retest : ℕ → ℕ → Option (ℕ × ℝ)) (t : ProposalTree) :
    proposalTreeOutputs retest t =
      (nonnegGrid (proposalTreeBreakpoints retest t)).image (evalProposalTree retest t) := by rfl

/-- Exact membership characterization for `proposalTreeOutputs`: a set `T` appears in
`proposalTreeOutputs retest t` if and only if `evalProposalTree retest t lam = T` for some
`lam ≥ 0`. -/
theorem mem_proposalTreeOutputs (retest : ℕ → ℕ → Option (ℕ × ℝ)) (t : ProposalTree)
    (T : Finset ℕ) :
    T ∈ proposalTreeOutputs retest t ↔
      ∃ lam : ℝ, 0 ≤ lam ∧ evalProposalTree retest t lam = T := by
  rw [proposalTreeOutputs_def, Finset.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨lam₀, hmem, rfl⟩
    rw [mem_nonnegGrid] at hmem
    rcases hmem with rfl | ⟨_, hnn⟩
    · exact ⟨0, le_rfl, rfl⟩
    · exact ⟨lam₀, hnn, rfl⟩
  · rintro ⟨lam, hlam, rfl⟩
    obtain ⟨lam₀, hmem, _, heq⟩ := exists_breakpoint_evalProposalTree retest t hlam
    exact ⟨lam₀, hmem, heq⟩

/-- Finiteness of the set of all `labs` outputs over thresholds `lam ≥ 0` whenever candidate sets
`B u v` lie strictly inside `(u, v)`. -/
theorem labs_range_finite (B : ℕ → ℕ → Finset ℕ) (C : ℕ → ℕ → ℕ → ℝ)
    (hB : ∀ u v b, b ∈ B u v → u < b ∧ b < v) (s e : ℕ) :
    Set.Finite {T : Finset ℕ | ∃ lam : ℝ, 0 ≤ lam ∧ labs B C s e lam = T} := by
  have heq : {T : Finset ℕ | ∃ lam : ℝ, 0 ≤ lam ∧ labs B C s e lam = T} =
      (proposalTreeOutputs (plSearch B C) (buildProposalTree B C s e) : Set (Finset ℕ)) := by
    ext T
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, mem_proposalTreeOutputs,
      evalProposalTree_buildProposalTree_eq_labs B C hB]
  rw [heq]
  exact Finset.finite_toSet _

/-- Finiteness of the set of all `labsGrid` outputs over thresholds `lam ≥ 0` whenever candidate
sets `B u v` lie strictly inside `(u, v)`. -/
theorem labsGrid_range_finite (B : ℕ → ℕ → Finset ℕ) (C : ℕ → ℕ → ℕ → ℝ)
    (hB : ∀ u v b, b ∈ B u v → u < b ∧ b < v) (s e M R : ℕ) :
    Set.Finite {T : Finset ℕ | ∃ lam : ℝ, 0 ≤ lam ∧ labsGrid B C s e lam M R = T} := by
  by_cases hse : s ≤ e
  · have heq : {T : Finset ℕ | ∃ lam : ℝ, 0 ≤ lam ∧ labsGrid B C s e lam M R = T} =
        (proposalTreeOutputs (gridSearch B C R) (buildGridProposalTree B C M s e) :
          Set (Finset ℕ)) := by
      ext T
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, mem_proposalTreeOutputs,
        evalProposalTree_buildGridProposalTree_eq_labsGrid B C hB hse]
    rw [heq]
    exact Finset.finite_toSet _
  · have hempty : ∀ lam : ℝ, labsGrid B C s e lam M R = ∅ := fun lam ↦
      Finset.eq_empty_of_forall_notMem fun x hx ↦ by
        have hlt := labsGrid_subset_Ioo B C hB s e lam M R x hx
        omega
    refine (Set.finite_singleton (∅ : Finset ℕ)).subset fun T ⟨lam, _, hT⟩ ↦ ?_
    rw [← hT, hempty lam, Set.mem_singleton_iff]

end BreakpointSweep

section SizeIndexedPath

/-- Finite collection of all threshold outputs $\{f(\lambda) : \lambda \ge 0\}$ falling inside
`(0, n)` (`Finset.Ioo 0 n`). -/
def allThresholdOutputs (f : ℝ → Finset ℕ) (n : ℕ) : Finset (Finset ℕ) :=
  have := Classical.propDecidable
  (Finset.Ioo 0 n).powerset.filter fun T ↦ ∃ lam : ℝ, 0 ≤ lam ∧ f lam = T

/-- Definitional unfolding lemma for `allThresholdOutputs`. -/
theorem allThresholdOutputs_def (f : ℝ → Finset ℕ) (n : ℕ) :
    allThresholdOutputs f n =
      (have := Classical.propDecidable
      (Finset.Ioo 0 n).powerset.filter fun T ↦ ∃ lam : ℝ, 0 ≤ lam ∧ f lam = T) := by rfl

/-- Membership characterization for `allThresholdOutputs` when every threshold output `f lam`
for `lam ≥ 0` lies inside `Finset.Ioo 0 n`. -/
theorem mem_allThresholdOutputs {f : ℝ → Finset ℕ} {n : ℕ}
    (hsub : ∀ lam : ℝ, 0 ≤ lam → f lam ⊆ Finset.Ioo 0 n) {T : Finset ℕ} :
    T ∈ allThresholdOutputs f n ↔ ∃ lam : ℝ, 0 ≤ lam ∧ f lam = T := by
  classical
  rw [allThresholdOutputs_def]
  dsimp only
  rw [Finset.mem_filter, Finset.mem_powerset]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun ⟨lam, hlam, hEq⟩ ↦ ⟨hEq ▸ hsub lam hlam, lam, hlam, hEq⟩⟩

/-- Every candidate set in `allThresholdOutputs f n` is a subset of `Finset.Icc 1 (n - 1)`. -/
theorem allThresholdOutputs_subset_Icc (f : ℝ → Finset ℕ) (n : ℕ) :
    ∀ T ∈ allThresholdOutputs f n, T ⊆ Finset.Icc 1 (n - 1) := by
  classical
  intro T hT x hx
  rw [allThresholdOutputs_def] at hT
  dsimp only at hT
  rw [Finset.mem_filter, Finset.mem_powerset] at hT
  have hxo := Finset.mem_Ioo.mp (hT.1 hx)
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

/-- The proposal-tree output finset for `labs` coincides with `allThresholdOutputs` whenever
`B` only produces interior candidates in `(u, v)`. -/
theorem proposalTreeOutputs_eq_allThresholdOutputs_labs (B : ℕ → ℕ → Finset ℕ)
    (C : ℕ → ℕ → ℕ → ℝ) (hB : ∀ u v b, b ∈ B u v → u < b ∧ b < v) (n : ℕ) :
    proposalTreeOutputs (plSearch B C) (buildProposalTree B C 0 n) =
      allThresholdOutputs (labs B C 0 n) n := by
  ext T
  rw [mem_proposalTreeOutputs, mem_allThresholdOutputs (fun lam _ x hx ↦
    Finset.mem_Ioo.mpr (labs_subset_Ioo B C hB 0 n lam x hx))]
  simp only [evalProposalTree_buildProposalTree_eq_labs B C hB]

/-- The proposal-tree output finset for `labsGrid` coincides with `allThresholdOutputs` whenever
`B` only produces interior candidates in `(u, v)`. -/
theorem proposalTreeOutputs_eq_allThresholdOutputs_labsGrid (B : ℕ → ℕ → Finset ℕ)
    (C : ℕ → ℕ → ℕ → ℝ) (hB : ∀ u v b, b ∈ B u v → u < b ∧ b < v) (n M R : ℕ) :
    proposalTreeOutputs (gridSearch B C R) (buildGridProposalTree B C M 0 n) =
      allThresholdOutputs (fun lam ↦ labsGrid B C 0 n lam M R) n := by
  ext T
  rw [mem_proposalTreeOutputs, mem_allThresholdOutputs (fun lam _ x hx ↦
    Finset.mem_Ioo.mpr (labsGrid_subset_Ioo B C hB 0 n lam M R x hx))]
  simp only [evalProposalTree_buildGridProposalTree_eq_labsGrid B C hB (Nat.zero_le n)]

/-- **Supplement Definition S5.1** (`\ref{def:sizepath}`): the size-indexed solution path
$\Pi_n^K = \mathrm{outputs} \cap \{\mathcal{T} : |\mathcal{T}| \le K\}$. -/
def sizeIndexedPath (outputs : Finset (Finset ℕ)) (K : ℕ) : Finset (Finset ℕ) :=
  outputs.filter fun T ↦ T.card ≤ K

/-- Definitional unfolding lemma for `sizeIndexedPath`. -/
theorem sizeIndexedPath_def (outputs : Finset (Finset ℕ)) (K : ℕ) :
    sizeIndexedPath outputs K = outputs.filter fun T ↦ T.card ≤ K := by rfl

/-- Membership characterization for `sizeIndexedPath`. -/
theorem mem_sizeIndexedPath {outputs : Finset (Finset ℕ)} {K : ℕ} {T : Finset ℕ} :
    T ∈ sizeIndexedPath outputs K ↔ T ∈ outputs ∧ T.card ≤ K := by
  rw [sizeIndexedPath_def, Finset.mem_filter]

/-- Every member of `sizeIndexedPath outputs K` has cardinality at most `K`. -/
theorem sizeIndexedPath_card_le {outputs : Finset (Finset ℕ)} {K : ℕ} {T : Finset ℕ}
    (hT : T ∈ sizeIndexedPath outputs K) : T.card ≤ K :=
  (mem_sizeIndexedPath.mp hT).2

/-- Every member of `sizeIndexedPath outputs K` belongs to `outputs`. -/
theorem sizeIndexedPath_subset (outputs : Finset (Finset ℕ)) (K : ℕ) :
    sizeIndexedPath outputs K ⊆ outputs :=
  Finset.filter_subset _ _

/-- Minimum-RSS representative $\mathcal{T}_k \in \arg\min\{\mathrm{RSS}(\mathcal{T}) :
\mathcal{T} \in \mathcal{C}, |\mathcal{T}| = k\}$ for model size `k` (and `∅` if empty). -/
def sizeIndexedRep (n : ℕ) (X : ℕ → ℝ) (𝒞 : Finset (Finset ℕ)) (k : ℕ) : Finset ℕ :=
  if hne : (𝒞.filter fun T ↦ T.card = k).Nonempty then
    Classical.choose (Finset.exists_min_image (𝒞.filter fun T ↦ T.card = k) (rss n X) hne)
  else ∅

/-- Definitional unfolding lemma for `sizeIndexedRep`. -/
theorem sizeIndexedRep_def (n : ℕ) (X : ℕ → ℝ) (𝒞 : Finset (Finset ℕ)) (k : ℕ) :
    sizeIndexedRep n X 𝒞 k =
      if hne : (𝒞.filter fun T ↦ T.card = k).Nonempty then
        Classical.choose (Finset.exists_min_image (𝒞.filter fun T ↦ T.card = k) (rss n X) hne)
      else ∅ := by rfl

private lemma sizeIndexedRep_spec {n : ℕ} {X : ℕ → ℝ} {𝒞 : Finset (Finset ℕ)} {k : ℕ}
    (hk : k ∈ 𝒞.image Finset.card) :
    sizeIndexedRep n X 𝒞 k ∈ 𝒞 ∧ (sizeIndexedRep n X 𝒞 k).card = k ∧
      ∀ T ∈ 𝒞, T.card = k → rss n X (sizeIndexedRep n X 𝒞 k) ≤ rss n X T := by
  obtain ⟨T₀, hT₀, rfl⟩ := Finset.mem_image.mp hk
  have hne : (𝒞.filter fun T ↦ T.card = T₀.card).Nonempty :=
    ⟨T₀, Finset.mem_filter.mpr ⟨hT₀, rfl⟩⟩
  rw [sizeIndexedRep_def, dite_eq_left hne]
  have hspec := Classical.choose_spec
    (Finset.exists_min_image (𝒞.filter fun T ↦ T.card = T₀.card) (rss n X) hne)
  rw [Finset.mem_filter] at hspec
  exact ⟨hspec.1.1, hspec.1.2, fun T hT hcard ↦ hspec.2 T (Finset.mem_filter.mpr ⟨hT, hcard⟩)⟩

/-- Whenever `k` occurs as a model size in `𝒞`, `sizeIndexedRep n X 𝒞 k` belongs to `𝒞`. -/
theorem sizeIndexedRep_mem {n : ℕ} {X : ℕ → ℝ} {𝒞 : Finset (Finset ℕ)} {k : ℕ}
    (hk : k ∈ 𝒞.image Finset.card) : sizeIndexedRep n X 𝒞 k ∈ 𝒞 :=
  (sizeIndexedRep_spec hk).1

/-- Whenever `k` occurs as a model size in `𝒞`, `sizeIndexedRep n X 𝒞 k` has cardinality `k`. -/
theorem sizeIndexedRep_card {n : ℕ} {X : ℕ → ℝ} {𝒞 : Finset (Finset ℕ)} {k : ℕ}
    (hk : k ∈ 𝒞.image Finset.card) : (sizeIndexedRep n X 𝒞 k).card = k :=
  (sizeIndexedRep_spec hk).2.1

/-- Whenever `k` occurs as a model size in `𝒞`, `sizeIndexedRep n X 𝒞 k` minimizes `rss n X`
among all candidates in `𝒞` of cardinality `k`. -/
theorem sizeIndexedRep_rss_le {n : ℕ} {X : ℕ → ℝ} {𝒞 : Finset (Finset ℕ)} {k : ℕ}
    (hk : k ∈ 𝒞.image Finset.card) {T : Finset ℕ} (hT : T ∈ 𝒞) (hcard : T.card = k) :
    rss n X (sizeIndexedRep n X 𝒞 k) ≤ rss n X T :=
  (sizeIndexedRep_spec hk).2.2 T hT hcard

/-- Selected set $\hat{\mathcal{T}}^K = \mathcal{T}_{k^\star}$ where
$k^\star \in \arg\min_{k \in \mathcal{K}_n} \mathrm{sSIC}(\mathcal{T}_k)$ minimizes `sSIC`
over the minimum-RSS representatives per model size (Supplement Definition S5.1). -/
def sizeIndexedSSICMinimizer (n : ℕ) (γ : ℝ) (X : ℕ → ℝ) (𝒞 : Finset (Finset ℕ))
    (h𝒞 : 𝒞.Nonempty) : Finset ℕ :=
  let kStar := Classical.choose
    (Finset.exists_min_image (𝒞.image Finset.card)
      (fun k ↦ sSIC n γ X (sizeIndexedRep n X 𝒞 k)) (h𝒞.image Finset.card))
  sizeIndexedRep n X 𝒞 kStar

/-- Definitional unfolding lemma for `sizeIndexedSSICMinimizer`. -/
theorem sizeIndexedSSICMinimizer_def (n : ℕ) (γ : ℝ) (X : ℕ → ℝ) (𝒞 : Finset (Finset ℕ))
    (h𝒞 : 𝒞.Nonempty) :
    sizeIndexedSSICMinimizer n γ X 𝒞 h𝒞 =
      sizeIndexedRep n X 𝒞 (Classical.choose
        (Finset.exists_min_image (𝒞.image Finset.card)
          (fun k ↦ sSIC n γ X (sizeIndexedRep n X 𝒞 k)) (h𝒞.image Finset.card))) := by rfl

/-- The size-indexed sSIC minimizer belongs to `𝒞`. -/
theorem sizeIndexedSSICMinimizer_mem (n : ℕ) (γ : ℝ) (X : ℕ → ℝ) {𝒞 : Finset (Finset ℕ)}
    (h𝒞 : 𝒞.Nonempty) : sizeIndexedSSICMinimizer n γ X 𝒞 h𝒞 ∈ 𝒞 := by
  have hspec := Classical.choose_spec
    (Finset.exists_min_image (𝒞.image Finset.card)
      (fun k ↦ sSIC n γ X (sizeIndexedRep n X 𝒞 k)) (h𝒞.image Finset.card))
  exact sizeIndexedRep_mem hspec.1

/-- By `sSIC_min_eq_size_min` (`\ref{lem:reduce}`), when `1 ≤ n` and `rss n X` is strictly
positive on `𝒞`, `sizeIndexedSSICMinimizer` minimizes `sSIC n γ X` over the entire collection
`𝒞`. -/
theorem sizeIndexedSSICMinimizer_le {n : ℕ} (hn : 1 ≤ n) (γ : ℝ) (X : ℕ → ℝ)
    {𝒞 : Finset (Finset ℕ)} (h𝒞 : 𝒞.Nonempty) (hpos : ∀ T ∈ 𝒞, 0 < rss n X T)
    {T : Finset ℕ} (hT : T ∈ 𝒞) :
    sSIC n γ X (sizeIndexedSSICMinimizer n γ X 𝒞 h𝒞) ≤ sSIC n γ X T := by
  have hspec := Classical.choose_spec
    (Finset.exists_min_image (𝒞.image Finset.card)
      (fun k ↦ sSIC n γ X (sizeIndexedRep n X 𝒞 k)) (h𝒞.image Finset.card))
  have hred := sSIC_min_eq_size_min h𝒞 hn γ X hpos (sizeIndexedRep n X 𝒞)
    (fun k hk ↦ sizeIndexedRep_mem hk) (fun k hk ↦ sizeIndexedRep_card hk)
    (fun k hk T' hT' hcard ↦ sizeIndexedRep_rss_le hk hT' hcard)
  exact (hred.2 _ hspec.1 hspec.2).2 T hT

end SizeIndexedPath

end Papers.arxiv_2608_21122

end

end
