module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vanessa Dan and Alexis Metz-Donnadieu,
   "Probabilistic counting of labelled trees with prescribed vertical edge profile",
   arXiv:2611.12525 (v1), https://arxiv.org/abs/2611.12525v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import PaperLib.Combinatorics.RecursiveTree.OrderedTree
public import Papers.arxiv_2611_12525.Defs
public import Papers.arxiv_2611_12525.TreeMeasure
public import Papers.arxiv_2611_12525.ExcursionForest
public import Papers.arxiv_2611_12525.TreeCounting
public import Papers.arxiv_2611_12525.ExcursionBijection
public import Papers.arxiv_2611_12525.LevelMFiber
public import Papers.arxiv_2611_12525.MarkovProperty

/-!
# Root Excursion Transition and Joint Law of `(e_{0,1}^T, e_{1,0}^T)`

This file formalizes Proposition `lemmaRootTransition` (Section 3.4) and the
`(e_{0,1}^T, e_{1,0}^T)` distribution identity `\eqref{LawiniSemi}` (Theorem `th_profat0`, part 1)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. `truncOneEquivNegTree`: bijection `TruncTree 1 ≃ NegTree` via `shiftTree (-1)`.
2. `bgwLaw_rootPair_expectation`: exact expectation identity for permutation-invariant
   functionals of `(shiftTree (-1) (truncateTree 1 t.1) :: negExcursions 1 t.1)` given
   `edgeCount 0 1 t.1 = p ∧ edgeCount 1 0 t.1 = r`.
3. `bgwLaw_rootPair_prob`: `\eqref{LawiniSemi}` giving `Π₀(e_{0,1}^T = p, e_{1,0}^T = r) =
   (1 / (r + 1)) * f_{r+1}^{ν_-}(p) * f_p^{ν_+}(r)`.
4. `bgwLaw_rootTransition_eq`: Proposition `lemmaRootTransition` giving the conditional law of
   `(shiftTree (-1) (truncateTree 1 t.1) :: negExcursions 1 t.1)` as `r + 1` i.i.d. draws from
   `negExcLaw` conditioned on `∑ zeroLabelCount = p`.
-/

public section

namespace Papers.arxiv_2611_12525

open scoped BigOperators ENNReal

private theorem allLabels_shiftTree_le_pos {d b : ℤ} {t : OrderedTree ℤ}
    (ht : AllLabels (· ≤ b) t) : AllLabels (· ≤ b + d) (shiftTree d t) := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    rw [allLabels_node_iff] at ht
    simp only [shiftTree_node, allLabels_node_iff, List.mem_map]
    exact ⟨by omega, fun _ ⟨c, hc, hce⟩ ↦ hce ▸ ih c hc (ht.2 c hc)⟩

private theorem leavesAtLabel_shiftTree_pos {d b : ℤ} {t : OrderedTree ℤ}
    (ht : LeavesAtLabel b t) : LeavesAtLabel (b + d) (shiftTree d t) := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    rw [leavesAtLabel_node_iff] at ht
    simp only [shiftTree_node, leavesAtLabel_node_iff, List.mem_map, List.map_eq_nil_iff]
    exact ⟨fun h ↦ ht.1 (by omega), fun _ ⟨c, hc, hce⟩ ↦ hce ▸ ih c hc (ht.2 c hc)⟩

/-- Bijection between `1`-truncated trees `TruncTree 1` and negative excursions `NegTree`,
via shifting all labels by `-1`. -/
def truncOneEquivNegTree : TruncTree 1 ≃ NegTree where
  toFun t := ⟨shiftTree (-1) t.1, by
    rcases (isTruncatedAt_def 1 t.1).mp t.2 with ⟨hwl, hall, hleaves⟩
    rw [isNegExcursion_def, isWellLabelled_iff]
    have hwl' := (isWellLabelled_iff 0 t.1).mp hwl
    exact ⟨⟨by simp [hwl'.1], isWellIncrement_shiftTree (-1) hwl'.2⟩,
      by simpa using allLabels_shiftTree_le_pos (d := -1) (b := 1) hall,
      by simpa using leavesAtLabel_shiftTree_pos (d := -1) (b := 1) hleaves⟩⟩
  invFun τ := ⟨shiftTree 1 τ.1, by
    rcases (isNegExcursion_def τ.1).mp τ.2 with ⟨hwl, hall, hleaves⟩
    rw [isTruncatedAt_def, isWellLabelled_iff]
    have hwl' := (isWellLabelled_iff (-1) τ.1).mp hwl
    exact ⟨⟨by simp [hwl'.1], isWellIncrement_shiftTree 1 hwl'.2⟩,
      by simpa using allLabels_shiftTree_le_pos (d := 1) (b := 0) hall,
      by simpa using leavesAtLabel_shiftTree_pos (d := 1) (b := 0) hleaves⟩⟩
  left_inv t := Subtype.ext (by simp [shiftTree_shiftTree])
  right_inv τ := Subtype.ext (by simp [shiftTree_shiftTree])

private theorem tsum_iidPMF_subtype_negExcLaw (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1)
    {n : ℕ} (f : (Fin n → OrderedTree ℤ) → ℝ≥0∞) :
    (∑' x : Fin n → NegTree, (∏ i : Fin n, negExcLaw ξ η hξ₁ hξm (x i).1) *
        f (fun i ↦ (x i).1)) =
      ∑' x : Fin n → OrderedTree ℤ,
        iidPMF (negExcLaw ξ η hξ₁ hξm) n x * f x := by
  classical
  let P : (Fin n → OrderedTree ℤ) → Prop := fun x ↦ ∀ i : Fin n, IsNegExcursion (x i)
  let e : (Fin n → NegTree) ≃ {x : Fin n → OrderedTree ℤ // P x} :=
    { toFun := fun x ↦ ⟨fun i ↦ (x i).1, fun i ↦ (x i).2⟩
      invFun := fun y i ↦ ⟨y.1 i, y.2 i⟩
      left_inv := fun x ↦ funext fun _ ↦ Subtype.ext rfl
      right_inv := fun y ↦ Subtype.ext (funext fun _ ↦ rfl) }
  rw [← Equiv.tsum_eq e.symm]
  have hsub := tsum_subtype {x : Fin n → OrderedTree ℤ | P x}
    (fun x ↦ iidPMF (negExcLaw ξ η hξ₁ hξm) n x * f x)
  have heq :
      (∑' y : {x : Fin n → OrderedTree ℤ // P x},
          (∏ i : Fin n, negExcLaw ξ η hξ₁ hξm ((e.symm y i).1)) *
            f (fun i ↦ (e.symm y i).1)) =
        ∑' y : {x : Fin n → OrderedTree ℤ // P x},
          iidPMF (negExcLaw ξ η hξ₁ hξm) n y.1 * f y.1 := by
    refine tsum_congr fun ⟨y, _⟩ ↦ ?_
    simp only [e, iidPMF_apply]
    rfl
  rw [heq]
  convert hsub using 1
  refine tsum_congr fun x ↦ ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  split_ifs with hp
  · rfl
  · symm
    have hzero : iidPMF (negExcLaw ξ η hξ₁ hξm) n x = 0 := by
      rw [iidPMF_apply]
      have hp' : ¬ ∀ i : Fin n, IsNegExcursion (x i) := hp
      push Not at hp'
      obtain ⟨i, hi⟩ := hp'
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      by_contra hne
      exact hi (mem_support_negExcLaw ξ η hξ₁ hξm (by rw [PMF.mem_support_iff]; exact hne))
    simp [hzero]

private theorem vertexLabelCount_eq_zero_iff_allLabels_ne (l₀ : ℤ) (t : OrderedTree ℤ) :
    vertexLabelCount l₀ t = 0 ↔ AllLabels (· ≠ l₀) t := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    rw [vertexLabelCount_node, allLabels_node_iff]
    simp only [Nat.add_eq_zero_iff, List.sum_eq_zero_iff, List.mem_map, forall_exists_index,
      and_imp, forall_apply_eq_imp_iff₂]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun heq ↦ by simp [heq] at h1, fun c hc ↦ (ih c hc).mp (h2 c hc)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by simp [h1], fun c hc ↦ (ih c hc).mpr (h2 c hc)⟩

private theorem allLabels_mono {P Q : ℤ → Prop} (hPQ : ∀ l, P l → Q l)
    {t : OrderedTree ℤ} (ht : AllLabels P t) : AllLabels Q t := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    rw [allLabels_node_iff] at ht ⊢
    exact ⟨hPQ l ht.1, fun c hc ↦ ih c hc (ht.2 c hc)⟩

private theorem leavesAtLabel_of_allLabels_ne (l₀ : ℤ)
    {t : OrderedTree ℤ} (h : AllLabels (· ≠ l₀) t) : LeavesAtLabel l₀ t := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    rw [allLabels_node_iff] at h
    rw [leavesAtLabel_node_iff]
    exact ⟨fun heq ↦ absurd heq h.1, fun c hc ↦ ih c hc (h.2 c hc)⟩

private theorem allLabels_le_neg_one {t : OrderedTree ℤ}
    (hne : AllLabels (· ≠ 0) t) (hle : AllLabels (· ≤ 0) t) : AllLabels (· ≤ -1) t := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    rw [allLabels_node_iff] at hne hle ⊢
    exact ⟨by omega, fun c hc ↦ ih c hc (hne.2 c hc) (hle.2 c hc)⟩

private theorem edgeCount_01_eq_zero_of_allLabels_le_zero {t : OrderedTree ℤ}
    (hall : AllLabels (· ≤ 0) t) : edgeCount 0 1 t = 0 := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    rw [allLabels_node_iff] at hall
    rw [edgeCount_node]
    have hcp : cs.countP (fun c ↦ decide (l = 0 ∧ c.label = 1)) = 0 :=
      List.countP_eq_zero.mpr fun c hc ↦ by
        cases c with | node cl ccs =>
          have hcl := ((allLabels_node_iff _ _ _).mp (hall.2 (.node cl ccs) hc)).1
          simp [show cl ≠ 1 by omega]
    have hsum : (cs.map (edgeCount 0 1)).sum = 0 :=
      List.sum_eq_zero fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
        exact ih c hc (hall.2 c hc)
    omega

private theorem edgeCount_10_eq_zero_of_allLabels_le_zero {t : OrderedTree ℤ}
    (hall : AllLabels (· ≤ 0) t) : edgeCount 1 0 t = 0 := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    rw [allLabels_node_iff] at hall
    rw [edgeCount_node]
    have hcp0 : cs.countP (fun c ↦ decide (l = 1 ∧ c.label = 0)) = 0 :=
      List.countP_eq_zero.mpr fun c hc ↦ by simp [show l ≠ 1 by omega]
    have hsum0 : (cs.map (edgeCount 1 0)).sum = 0 :=
      List.sum_eq_zero fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
        exact ih c hc (hall.2 c hc)
    omega

private theorem truncateTree_eq_self_of_allLabels_lt (l₀ : ℤ) {t : OrderedTree ℤ}
    (hall : AllLabels (· < l₀) t) : truncateTree l₀ t = t := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    rw [allLabels_node_iff] at hall
    rw [truncateTree_node, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
    congr 1; rw [List.map_congr_left fun c hc ↦ ih c hc (hall.2 c hc), List.map_id']

private theorem collectAtLabel_eq_nil_of_allLabels_lt (l₀ : ℤ) {t : OrderedTree ℤ}
    (hall : AllLabels (· < l₀) t) : collectAtLabel l₀ t = [] := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    rw [allLabels_node_iff] at hall
    rw [collectAtLabel_node, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
      List.flatten_eq_nil_iff]
    intro xs hxs; rcases List.mem_map.mp hxs with ⟨c, hc, rfl⟩
    exact ih c hc (hall.2 c hc)

private theorem treeWeight_eq_truncWeight_of_allLabels_lt {l₀ : ℤ} (ξ : PMF ℕ)
    (η : ∀ k : ℕ, PMF (Fin k → Step)) :
    ∀ t : OrderedTree ℤ, AllLabels (· < l₀) t → IsWellIncrement t →
      treeWeight ξ η t = truncWeight l₀ ξ η t := by
  intro t hall _hinc
  have htr : truncateTree l₀ t = t := truncateTree_eq_self_of_allLabels_lt l₀ hall
  have hcol : collectAtLabel l₀ t = [] := collectAtLabel_eq_nil_of_allLabels_lt l₀ hall
  have hleaves : LeavesAtLabel l₀ t :=
    leavesAtLabel_of_allLabels_ne l₀ (allLabels_mono (fun _ hx ↦ by omega) hall)
  have hvlc : vertexLabelCount l₀ t = 0 :=
    (vertexLabelCount_eq_zero_iff_allLabels_ne l₀ t).mpr
      (allLabels_mono (fun _ hx ↦ by omega) hall)
  have hrt := graftAtLabel_roundtrip l₀ t
  rw [htr, hcol] at hrt
  have htw := (graftAtLabel_props l₀ t hleaves [] (by simp [hvlc])
    (fun _ h ↦ by simp at h)).2.2.2 ξ η
  rw [congrArg Prod.fst hrt, List.map_nil, List.prod_nil, mul_one] at htw
  exact htw

/-- Joint weight identity at level `1`: for any `(p, r)` and any permutation-invariant
functional `g : List (OrderedTree ℤ) → ℝ≥0∞`, the `bgwLaw` expectation of `g (shiftTree (-1)
(truncateTree 1 t.1) :: negExcursions 1 t.1)` on `{e_{0,1} = p ∧ e_{1,0} = r}` equals
`f_p^{ν_+}(r) / (r + 1)` times the `(r + 1)`-fold i.i.d. `negExcLaw` expectation of `g` on
`{∑ zeroLabelCount = p}`. -/
theorem bgwLaw_rootPair_expectation (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1)
    (p r : ℕ) (g : List (OrderedTree ℤ) → ℝ≥0∞)
    (hg : ∀ l₁ l₂, l₁.Perm l₂ → g l₁ = g l₂) :
    (∑' t : WellLabelledTree 0,
        if edgeCount 0 1 t.1 = p ∧ edgeCount 1 0 t.1 = r then
          bgwLaw ξ η hξ₁ hξm 0 t *
            g (shiftTree (-1) (truncateTree 1 t.1) :: negExcursions 1 t.1)
        else 0) =
      pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) p r * ((1 : ℝ≥0∞) / (r + 1 : ℕ)) *
        ∑' z : {z : Fin (r + 1) → OrderedTree ℤ // (∑ i : Fin (r + 1), zeroLabelCount (z i)) = p},
          iidPMF (negExcLaw ξ η hξ₁ hξm) (r + 1) z.1 * g (List.ofFn z.1) := by
  classical
  have hsum_z :
      (∑' z : {z : Fin (r + 1) → OrderedTree ℤ //
          (∑ i : Fin (r + 1), zeroLabelCount (z i)) = p},
          iidPMF (negExcLaw ξ η hξ₁ hξm) (r + 1) z.1 * g (List.ofFn z.1)) =
        ∑' z : {z : Fin (r + 1) → NegTree //
            (∑ i : Fin (r + 1), zeroLabelCount (z i).1) = p},
          (∏ i : Fin (r + 1), negExcLaw ξ η hξ₁ hξm (z.1 i).1) *
            g (List.ofFn fun i : Fin (r + 1) ↦ (z.1 i).1) := by
    have h1 :
        (∑' z : {z : Fin (r + 1) → NegTree //
            (∑ i : Fin (r + 1), zeroLabelCount (z i).1) = p},
            (∏ i : Fin (r + 1), negExcLaw ξ η hξ₁ hξm (z.1 i).1) *
              g (List.ofFn fun i : Fin (r + 1) ↦ (z.1 i).1)) =
          ∑' z : Fin (r + 1) → NegTree,
            (∏ i : Fin (r + 1), negExcLaw ξ η hξ₁ hξm (z i).1) *
              if (∑ i : Fin (r + 1), zeroLabelCount (z i).1) = p then
                g (List.ofFn fun i : Fin (r + 1) ↦ (z i).1) else 0 := by
      have hts := tsum_subtype
        {z : Fin (r + 1) → NegTree | (∑ i : Fin (r + 1), zeroLabelCount (z i).1) = p}
        (fun z ↦ (∏ i : Fin (r + 1), negExcLaw ξ η hξ₁ hξm (z i).1) *
          g (List.ofFn fun i : Fin (r + 1) ↦ (z i).1))
      change (∑' z : {z : Fin (r + 1) → NegTree //
          (∑ i : Fin (r + 1), zeroLabelCount (z i).1) = p}, _) = _ at hts
      rw [hts]
      refine tsum_congr fun z ↦ ?_
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      split_ifs <;> simp
    rw [h1, tsum_iidPMF_subtype_negExcLaw ξ η hξ₁ hξm
      (fun z ↦ if (∑ i : Fin (r + 1), zeroLabelCount (z i)) = p then g (List.ofFn z) else 0)]
    have h2 :
        (∑' z : {z : Fin (r + 1) → OrderedTree ℤ //
            (∑ i : Fin (r + 1), zeroLabelCount (z i)) = p},
            iidPMF (negExcLaw ξ η hξ₁ hξm) (r + 1) z.1 * g (List.ofFn z.1)) =
          ∑' z : Fin (r + 1) → OrderedTree ℤ,
            iidPMF (negExcLaw ξ η hξ₁ hξm) (r + 1) z *
              if (∑ i : Fin (r + 1), zeroLabelCount (z i)) = p then g (List.ofFn z) else 0 := by
      have hts := tsum_subtype
        {z : Fin (r + 1) → OrderedTree ℤ | (∑ i : Fin (r + 1), zeroLabelCount (z i)) = p}
        (fun z ↦ iidPMF (negExcLaw ξ η hξ₁ hξm) (r + 1) z * g (List.ofFn z))
      change (∑' z : {z : Fin (r + 1) → OrderedTree ℤ //
          (∑ i : Fin (r + 1), zeroLabelCount (z i)) = p}, _) = _ at hts
      rw [hts]
      refine tsum_congr fun z ↦ ?_
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      split_ifs <;> simp
    rw [h2]
  rw [hsum_z]
  by_cases hp : p = 0
  · subst hp
    by_cases hr : r = 0
    · subst hr
      have hconv : pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) 0 0 = 1 := by simp
      rw [hconv]
      simp only [Nat.zero_add, Nat.cast_one, div_one, one_mul]
      have hlhs :
          (∑' t : WellLabelledTree 0,
              if edgeCount 0 1 t.1 = 0 ∧ edgeCount 1 0 t.1 = 0 then
                bgwLaw ξ η hξ₁ hξm 0 t *
                  g (shiftTree (-1) (truncateTree 1 t.1) :: negExcursions 1 t.1)
              else 0) =
            ∑' t : {t : WellLabelledTree 0 // edgeCount 0 1 t.1 = 0},
              negExcLaw ξ η hξ₁ hξm (shiftTree (-1) t.1.1) * g [shiftTree (-1) t.1.1] := by
        have hts := tsum_subtype {t : WellLabelledTree 0 | edgeCount 0 1 t.1 = 0}
          (fun t ↦ bgwLaw ξ η hξ₁ hξm 0 t *
            g (shiftTree (-1) (truncateTree 1 t.1) :: negExcursions 1 t.1))
        have hsub1 :
            (∑' t : WellLabelledTree 0,
                if edgeCount 0 1 t.1 = 0 ∧ edgeCount 1 0 t.1 = 0 then
                  bgwLaw ξ η hξ₁ hξm 0 t *
                    g (shiftTree (-1) (truncateTree 1 t.1) :: negExcursions 1 t.1)
                else 0) =
              ∑' t : ↑{t : WellLabelledTree 0 | edgeCount 0 1 t.1 = 0},
                bgwLaw ξ η hξ₁ hξm 0 t.1 *
                  g (shiftTree (-1) (truncateTree 1 t.1.1) :: negExcursions 1 t.1.1) := by
          rw [hts]
          refine tsum_congr fun t ↦ ?_
          simp only [Set.indicator_apply, Set.mem_ofPred_eq]
          by_cases he : edgeCount 0 1 t.1 = 0
          · have hr0 : edgeCount 1 0 t.1 = 0 :=
              edgeCount_10_eq_zero_of_allLabels_le_zero
                (by simpa using allLabels_le_of_edgeCount_eq_zero le_rfl t.2 (by simpa using he))
            simp [he, hr0]
          · simp [he]
        rw [hsub1]
        refine tsum_congr fun ⟨t, ht⟩ ↦ ?_
        have hall : AllLabels (· ≤ 0) t.1 := by
          simpa using allLabels_le_of_edgeCount_eq_zero le_rfl t.2 (by simpa using ht)
        have htr : IsTruncatedAt 1 t.1 := by
          rw [isTruncatedAt_def]
          exact ⟨t.2, allLabels_mono (fun _ hx ↦ by omega) hall,
            leavesAtLabel_of_allLabels_ne 1 (allLabels_mono (fun _ hx ↦ by omega) hall)⟩
        have htrunc1 : truncateTree 1 t.1 = t.1 :=
          truncateTree_eq_self_of_allLabels_lt 1 (allLabels_mono (fun _ hx ↦ by omega) hall)
        have hneg1 : negExcursions 1 t.1 = [] := by
          apply List.eq_nil_of_length_eq_zero
          rw [length_negExcursions]
          simpa using edgeCount_10_eq_zero_of_allLabels_le_zero hall
        rw [htrunc1, hneg1, bgwLaw_apply]
        have hinc := (isWellLabelled_iff 0 t.1).mp t.2 |>.2
        have htw0 : treeWeight ξ η t.1 = truncWeight 1 ξ η t.1 :=
          treeWeight_eq_truncWeight_of_allLabels_lt ξ η t.1
            (allLabels_mono (fun _ hx ↦ by omega) hall) hinc
        rw [htw0, truncWeight_one_eq_negExcLaw ξ η hξ₁ hξm htr]
      rw [hlhs]
      let e0 : {t : WellLabelledTree 0 // edgeCount 0 1 t.1 = 0} ≃
          {z : Fin 1 → NegTree // (∑ i : Fin 1, zeroLabelCount (z i).1) = 0} :=
        { toFun := fun ⟨t, ht⟩ ↦
            have hall : AllLabels (· ≤ 0) t.1 := by
              simpa using allLabels_le_of_edgeCount_eq_zero le_rfl t.2 (by simpa using ht)
            have hsh : AllLabels (· ≤ -1) (shiftTree (-1) t.1) := by
              simpa using allLabels_shiftTree_le_pos (d := -1) (b := 0) hall
            ⟨fun _ ↦ ⟨shiftTree (-1) t.1, by
              rw [isNegExcursion_def, isWellLabelled_iff]
              have hwl := (isWellLabelled_iff 0 t.1).mp t.2
              exact ⟨⟨by simp [hwl.1], isWellIncrement_shiftTree (-1) hwl.2⟩,
                allLabels_mono (fun _ hx ↦ by omega) hsh,
                leavesAtLabel_of_allLabels_ne 0 (allLabels_mono (fun _ hx ↦ by omega) hsh)⟩⟩,
            by
              simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
                zeroLabelCount_def]
              rw [vertexLabelCount_eq_zero_iff_allLabels_ne]
              exact allLabels_mono (fun _ hx ↦ by omega) hsh⟩
          invFun := fun ⟨z, hz⟩ ↦
            have hz0 : zeroLabelCount (z 0).1 = 0 := by simpa using hz
            have hne0 : AllLabels (· ≠ 0) (z 0).1 := by
              rw [zeroLabelCount_def] at hz0
              exact (vertexLabelCount_eq_zero_iff_allLabels_ne 0 _).mp hz0
            have hneg := (isNegExcursion_def (z 0).1).mp (z 0).2
            have hall1 : AllLabels (· ≤ -1) (z 0).1 :=
              allLabels_le_neg_one hne0 hneg.2.1
            ⟨⟨shiftTree 1 (z 0).1, by
              rw [isWellLabelled_iff]
              have hwl := (isWellLabelled_iff (-1) (z 0).1).mp hneg.1
              exact ⟨by simp [hwl.1], isWellIncrement_shiftTree 1 hwl.2⟩⟩,
            edgeCount_01_eq_zero_of_allLabels_le_zero
              (by simpa using allLabels_shiftTree_le_pos (d := 1) (b := -1) hall1)⟩
          left_inv := fun ⟨t, _⟩ ↦ Subtype.ext (Subtype.ext (by simp [shiftTree_shiftTree]))
          right_inv := fun ⟨z, _⟩ ↦ Subtype.ext (funext fun i ↦ by
            rw [Fin.eq_zero i]; exact Subtype.ext (by simp [shiftTree_shiftTree])) }
      rw [← Equiv.tsum_eq e0.symm]
      refine tsum_congr fun z ↦ ?_
      simp [e0, shiftTree_shiftTree, List.ofFn_succ, List.ofFn_zero]
    · have hrhs0 : pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) 0 r = 0 := by
        simp [pmfConvPower_zero, PMF.pure_apply, hr]
      rw [hrhs0, zero_mul, zero_mul]
      refine tsum_eq_zero_iff.mpr fun t ↦ ?_
      split_ifs with h
      · have hs := YPlus_mem_stateSpace (m := 1) le_rfl t.2
        rw [mem_stateSpace_iff, YPlus_def] at hs
        exact absurd (hs (by simpa using h.1)) (by simpa [h.2] using hr)
      · rfl
  · have hp1 : 1 ≤ p := Nat.pos_of_ne_zero hp
    let S : Set (WellLabelledTree 0) := {t | edgeCount 0 1 t.1 = p ∧ edgeCount 1 0 t.1 = r}
    have hsub :
        (∑' t : WellLabelledTree 0,
            if edgeCount 0 1 t.1 = p ∧ edgeCount 1 0 t.1 = r then
              bgwLaw ξ η hξ₁ hξm 0 t *
                g (shiftTree (-1) (truncateTree 1 t.1) :: negExcursions 1 t.1)
            else 0) =
          ∑' t₀ : {t₀ : TruncTree 1 // 1 ≤ vertexLabelCount 1 t₀.1},
            ∑' t : LevelMFiber 1 t₀.1 p r,
              bgwLaw ξ η hξ₁ hξm 0 t.1 * 1 *
                g (shiftTree (-1) t₀.1.1 :: negExcursions 1 t.1.1) := by
      let e : {t : WellLabelledTree 0 // edgeCount 0 1 t.1 = p ∧ edgeCount 1 0 t.1 = r} ≃
          Σ (t₀ : {t₀ : TruncTree 1 // 1 ≤ vertexLabelCount 1 t₀.1}), LevelMFiber 1 t₀.1 p r :=
        { toFun := fun ⟨t, ht1, ht2⟩ ↦
            ⟨⟨mkTruncTree le_rfl t, by
                simpa [mkTruncTree_val] using
                  one_le_firstHitCount_of_edgeCount_pos le_rfl t.2 (by simpa [ht1] using hp1)⟩,
              ⟨t, (mkTruncTree_val le_rfl t).symm,
                by simpa [length_posExcursions] using ht1,
                by simpa [length_negExcursions] using ht2⟩⟩
          invFun := fun ⟨t₀, t⟩ ↦
            ⟨t.1, by simpa [length_posExcursions] using t.2.2.1,
              by simpa [length_negExcursions] using t.2.2.2⟩
          left_inv := fun ⟨_, _⟩ ↦ Subtype.ext rfl
          right_inv := fun ⟨⟨t₀, ht₀⟩, ⟨t, htr, hp', hr'⟩⟩ ↦ by
            have hteq : mkTruncTree le_rfl t = t₀ :=
              Subtype.ext (by simpa [mkTruncTree_val] using htr)
            cases hteq; rfl }
      have hts := tsum_subtype S (fun t ↦ bgwLaw ξ η hξ₁ hξm 0 t *
        g (shiftTree (-1) (truncateTree 1 t.1) :: negExcursions 1 t.1))
      change (∑' t : {t : WellLabelledTree 0 //
          edgeCount 0 1 t.1 = p ∧ edgeCount 1 0 t.1 = r}, _) = _ at hts
      have hsub1 :
          (∑' t : WellLabelledTree 0,
              if edgeCount 0 1 t.1 = p ∧ edgeCount 1 0 t.1 = r then
                bgwLaw ξ η hξ₁ hξm 0 t *
                  g (shiftTree (-1) (truncateTree 1 t.1) :: negExcursions 1 t.1)
              else 0) =
            ∑' t : {t : WellLabelledTree 0 // edgeCount 0 1 t.1 = p ∧ edgeCount 1 0 t.1 = r},
              bgwLaw ξ η hξ₁ hξm 0 t.1 *
                g (shiftTree (-1) (truncateTree 1 t.1.1) :: negExcursions 1 t.1.1) := by
        rw [hts]; refine tsum_congr fun t ↦ ?_
        simp only [S, Set.indicator_apply, Set.mem_ofPred_eq]
      rw [hsub1, ← Equiv.tsum_eq e.symm, tsum_sigma']
      refine tsum_congr fun t₀ ↦ tsum_congr fun t ↦ ?_
      have ht21 : truncateTree 1 t.1.1 = t₀.1.1 := by simpa using t.2.1
      simp [e, ht21]
    rw [hsub]
    have hfib : ∀ t₀ : {t₀ : TruncTree 1 // 1 ≤ vertexLabelCount 1 t₀.1},
        (∑' t : LevelMFiber 1 t₀.1 p r,
            bgwLaw ξ η hξ₁ hξm 0 t.1 * 1 *
              g (shiftTree (-1) t₀.1.1 :: negExcursions 1 t.1.1)) =
          pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) p r *
            ((((zeroLabelCount (truncOneEquivNegTree t₀.1).1 : ℝ≥0∞) / (p : ℝ≥0∞)) *
              negExcLaw ξ η hξ₁ hξm (truncOneEquivNegTree t₀.1).1) *
              ∑' y : {y : Fin r → NegTree //
                  (∑ j : Fin r, zeroLabelCount (y j).1) +
                    zeroLabelCount (truncOneEquivNegTree t₀.1).1 = p},
                (∏ j : Fin r, negExcLaw ξ η hξ₁ hξm (y.1 j).1) *
                  g ((truncOneEquivNegTree t₀.1).1 :: List.ofFn fun j : Fin r ↦ (y.1 j).1)) := by
      intro t₀
      have hres := bgwLaw_levelM_fiber_fin_eq ξ η hξ₁ hξm le_rfl t₀.1 t₀.2 p r
        (fun _ ↦ 1) (fun _ _ _ ↦ rfl)
        (fun negs ↦ g (shiftTree (-1) t₀.1.1 :: negs))
        (fun l₁ l₂ hp' ↦ hg _ _ (hp'.cons _))
      have hzero_eq : zeroLabelCount (truncOneEquivNegTree t₀.1).1 =
          vertexLabelCount ((1 : ℕ) : ℤ) t₀.1.1 := by
        dsimp only [truncOneEquivNegTree, Equiv.coe_fn_mk]
        rw [zeroLabelCount_def]
        simpa using vertexLabelCount_shiftTree (-1) 1 t₀.1.1
      have htw_eq : truncWeight ((1 : ℕ) : ℤ) ξ η t₀.1.1 =
          negExcLaw ξ η hξ₁ hξm (truncOneEquivNegTree t₀.1).1 := by
        dsimp only [truncOneEquivNegTree, Equiv.coe_fn_mk]
        simpa using truncWeight_one_eq_negExcLaw ξ η hξ₁ hξm t₀.1.2
      rw [hres]
      let ePair :
          {pair : (Fin p → PosTree) × (Fin r → NegTree) //
            (∑ i : Fin p, zeroLabelCount (pair.1 i).1) = r ∧
            (∑ j : Fin r, zeroLabelCount (pair.2 j).1) +
              vertexLabelCount ((1 : ℕ) : ℤ) t₀.1.1 = p} ≃
          {x : Fin p → PosTree // (∑ i : Fin p, zeroLabelCount (x i).1) = r} ×
          {y : Fin r → NegTree //
            (∑ j : Fin r, zeroLabelCount (y j).1) +
              vertexLabelCount ((1 : ℕ) : ℤ) t₀.1.1 = p} :=
        { toFun := fun p ↦ (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)
          invFun := fun q ↦ ⟨(q.1.1, q.2.1), q.1.2, q.2.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have hsplit_sum :
          (∑' pair : {pair : (Fin p → PosTree) × (Fin r → NegTree) //
              (∑ i : Fin p, zeroLabelCount (pair.1 i).1) = r ∧
              (∑ j : Fin r, zeroLabelCount (pair.2 j).1) +
                vertexLabelCount ((1 : ℕ) : ℤ) t₀.1.1 = p},
              (∏ i : Fin p, posExcLaw ξ η hξ₁ hξm (pair.1.1 i).1) *
              (∏ j : Fin r, negExcLaw ξ η hξ₁ hξm (pair.1.2 j).1) * 1 *
              g (shiftTree (-1) t₀.1.1 :: List.ofFn fun j : Fin r ↦ (pair.1.2 j).1)) =
            pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) p r *
              ∑' y : {y : Fin r → NegTree //
                  (∑ j : Fin r, zeroLabelCount (y j).1) +
                    vertexLabelCount ((1 : ℕ) : ℤ) t₀.1.1 = p},
                (∏ j : Fin r, negExcLaw ξ η hξ₁ hξm (y.1 j).1) *
                  g ((truncOneEquivNegTree t₀.1).1 :: List.ofFn fun j : Fin r ↦ (y.1 j).1) := by
        have h1 :
            (∑' a : {x : Fin p → PosTree // (∑ i : Fin p, zeroLabelCount (x i).1) = r},
              ∑' b : {y : Fin r → NegTree //
                (∑ j : Fin r, zeroLabelCount (y j).1) +
                  vertexLabelCount ((1 : ℕ) : ℤ) t₀.1.1 = p},
                ((∏ i : Fin p, posExcLaw ξ η hξ₁ hξm ((ePair.symm (a, b)).1.1 i).1) *
                 ∏ j : Fin r, negExcLaw ξ η hξ₁ hξm ((ePair.symm (a, b)).1.2 j).1) * 1 *
                g (shiftTree (-1) t₀.1.1 :: List.ofFn fun j : Fin r ↦
                  ((ePair.symm (a, b)).1.2 j).1)) =
              ∑' a : {x : Fin p → PosTree // (∑ i : Fin p, zeroLabelCount (x i).1) = r},
                (∏ i : Fin p, posExcLaw ξ η hξ₁ hξm (a.1 i).1) *
                ∑' b : {y : Fin r → NegTree //
                  (∑ j : Fin r, zeroLabelCount (y j).1) +
                    vertexLabelCount ((1 : ℕ) : ℤ) t₀.1.1 = p},
                  (∏ j : Fin r, negExcLaw ξ η hξ₁ hξm (b.1 j).1) *
                    g ((truncOneEquivNegTree t₀.1).1 :: List.ofFn fun j : Fin r ↦ (b.1 j).1) := by
          refine tsum_congr fun a ↦ ?_
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun b ↦ ?_
          simp only [ePair, Equiv.coe_fn_symm_mk, truncOneEquivNegTree, Equiv.coe_fn_mk]
          ring
        rw [← Equiv.tsum_eq ePair.symm, tsum_prod', h1, ENNReal.tsum_mul_right,
          ← iidPMF_posExcLaw_sum_zeroLabelCount ξ η hξ₁ hξm p r]
      rw [hsplit_sum, ← hzero_eq, ← htw_eq]
      ring
    simp_rw [hfib, ENNReal.tsum_mul_left]
    rw [mul_assoc]; congr 1
    have hreidx :
        (∑' t₀ : {t₀ : TruncTree 1 // 1 ≤ vertexLabelCount 1 t₀.1},
            ((zeroLabelCount (truncOneEquivNegTree t₀.1).1 : ℝ≥0∞) / (p : ℝ≥0∞)) *
              negExcLaw ξ η hξ₁ hξm (truncOneEquivNegTree t₀.1).1 *
              ∑' y : {y : Fin r → NegTree //
                  (∑ j : Fin r, zeroLabelCount (y j).1) +
                    zeroLabelCount (truncOneEquivNegTree t₀.1).1 = p},
                (∏ j : Fin r, negExcLaw ξ η hξ₁ hξm (y.1 j).1) *
                  g ((truncOneEquivNegTree t₀.1).1 :: List.ofFn fun j : Fin r ↦ (y.1 j).1)) =
          ∑' z : {z : Fin (r + 1) → NegTree //
              (∑ i : Fin (r + 1), zeroLabelCount (z i).1) = p},
            ((zeroLabelCount (z.1 0).1 : ℝ≥0∞) / (p : ℝ≥0∞)) *
              (∏ i : Fin (r + 1), negExcLaw ξ η hξ₁ hξm (z.1 i).1) *
              g (List.ofFn fun i : Fin (r + 1) ↦ (z.1 i).1) := by
      let e0 :
          (Σ τ₀ : NegTree, {y : Fin r → NegTree //
              (∑ j : Fin r, zeroLabelCount (y j).1) + zeroLabelCount τ₀.1 = p}) ≃
          {z : Fin (r + 1) → NegTree // (∑ i : Fin (r + 1), zeroLabelCount (z i).1) = p} :=
        { toFun := fun ⟨τ₀, y, hy⟩ ↦
            ⟨Fin.cons τ₀ y, by simpa [Fin.sum_univ_succ, add_comm] using hy⟩
          invFun := fun ⟨z, hz⟩ ↦
            ⟨z 0, Fin.tail z, by simpa [Fin.sum_univ_succ, Fin.tail, add_comm] using hz⟩
          left_inv := fun ⟨τ₀, y, hy⟩ ↦ by congr 1
          right_inv := fun ⟨z, hz⟩ ↦ Subtype.ext (funext (Fin.cases rfl fun _ ↦ rfl)) }
      rw [← Equiv.tsum_eq e0, tsum_sigma']
      have hsplit_pos :
          (∑' τ₀ : NegTree, ∑' y : {y : Fin r → NegTree //
              (∑ j : Fin r, zeroLabelCount (y j).1) + zeroLabelCount τ₀.1 = p},
              ((zeroLabelCount ((e0 ⟨τ₀, y⟩).1 0).1 : ℝ≥0∞) / (p : ℝ≥0∞)) *
                (∏ i : Fin (r + 1), negExcLaw ξ η hξ₁ hξm ((e0 ⟨τ₀, y⟩).1 i).1) *
                g (List.ofFn fun i : Fin (r + 1) ↦ ((e0 ⟨τ₀, y⟩).1 i).1)) =
            ∑' τ₀ : {τ₀ : NegTree // 1 ≤ zeroLabelCount τ₀.1},
              ∑' y : {y : Fin r → NegTree //
                  (∑ j : Fin r, zeroLabelCount (y j).1) + zeroLabelCount τ₀.1.1 = p},
                ((zeroLabelCount τ₀.1.1 : ℝ≥0∞) / (p : ℝ≥0∞)) *
                  negExcLaw ξ η hξ₁ hξm τ₀.1.1 *
                  ((∏ j : Fin r, negExcLaw ξ η hξ₁ hξm (y.1 j).1) *
                    g (τ₀.1.1 :: List.ofFn fun j : Fin r ↦ (y.1 j).1)) := by
        have hts := tsum_subtype {τ₀ : NegTree | 1 ≤ zeroLabelCount τ₀.1}
          (fun τ₀ ↦ ∑' y : {y : Fin r → NegTree //
              (∑ j : Fin r, zeroLabelCount (y j).1) + zeroLabelCount τ₀.1 = p},
              ((zeroLabelCount τ₀.1 : ℝ≥0∞) / (p : ℝ≥0∞)) *
                negExcLaw ξ η hξ₁ hξm τ₀.1 *
                ((∏ j : Fin r, negExcLaw ξ η hξ₁ hξm (y.1 j).1) *
                  g (τ₀.1 :: List.ofFn fun j : Fin r ↦ (y.1 j).1)))
        change (∑' τ₀ : {τ₀ : NegTree // 1 ≤ zeroLabelCount τ₀.1}, _) = _ at hts
        rw [hts]
        refine tsum_congr fun τ₀ ↦ ?_
        simp only [Set.indicator_apply, Set.mem_ofPred_eq]
        by_cases hτ : 1 ≤ zeroLabelCount τ₀.1
        · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hτ hn)]
          refine tsum_congr fun y ↦ ?_
          dsimp only [e0, Equiv.coe_fn_mk]
          rw [Fin.cons_zero, Fin.prod_univ_succ, Fin.cons_zero, List.ofFn_succ, Fin.cons_zero]
          simp only [Fin.cons_succ]
          ring
        · have hz0 : zeroLabelCount τ₀.1 = 0 := by omega
          rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hτ)]
          refine tsum_eq_zero_iff.mpr fun y ↦ ?_
          simp only [e0, Equiv.coe_fn_mk]
          have hz0' : (zeroLabelCount τ₀.1 : ℝ≥0∞) = 0 := by exact_mod_cast hz0
          rw [Fin.cons_zero, hz0', ENNReal.zero_div, zero_mul, zero_mul]
      rw [hsplit_pos]
      let eT : {t₀ : TruncTree 1 // 1 ≤ vertexLabelCount 1 t₀.1} ≃
          {τ₀ : NegTree // 1 ≤ zeroLabelCount τ₀.1} :=
        { toFun := fun t₀ ↦ ⟨truncOneEquivNegTree t₀.1, by
            have h := vertexLabelCount_shiftTree (-1) 1 t₀.1.1
            have h0 : (1 : ℤ) + -1 = 0 := by omega
            rw [h0] at h
            dsimp only [truncOneEquivNegTree, Equiv.coe_fn_mk]
            rw [zeroLabelCount_def, h]
            exact t₀.2⟩
          invFun := fun τ₀ ↦ ⟨truncOneEquivNegTree.symm τ₀.1, by
            have h := vertexLabelCount_shiftTree 1 0 τ₀.1.1
            have h0 : (0 : ℤ) + 1 = 1 := by omega
            rw [h0] at h
            dsimp only [truncOneEquivNegTree, Equiv.coe_fn_symm_mk]
            rw [h, ← zeroLabelCount_def]
            exact τ₀.2⟩
          left_inv := fun t₀ ↦ Subtype.ext (truncOneEquivNegTree.left_inv t₀.1)
          right_inv := fun τ₀ ↦ Subtype.ext (truncOneEquivNegTree.right_inv τ₀.1) }
      rw [← Equiv.tsum_eq eT]
      refine tsum_congr fun t₀ ↦ ?_
      simp only [eT, Equiv.coe_fn_mk]
      rw [← ENNReal.tsum_mul_left]
    rw [hreidx]
    let Fz (z : {z : Fin (r + 1) → NegTree // (∑ i : Fin (r + 1), zeroLabelCount (z i).1) = p}) :
        ℝ≥0∞ :=
      (∏ i : Fin (r + 1), negExcLaw ξ η hξ₁ hξm (z.1 i).1) *
        g (List.ofFn fun i : Fin (r + 1) ↦ (z.1 i).1)
    have hrot : ∀ i₀ : Fin (r + 1),
        (∑' z : {z : Fin (r + 1) → NegTree // (∑ i : Fin (r + 1), zeroLabelCount (z i).1) = p},
            ((zeroLabelCount (z.1 0).1 : ℝ≥0∞) / (p : ℝ≥0∞)) * Fz z) =
          ∑' z : {z : Fin (r + 1) → NegTree // (∑ i : Fin (r + 1), zeroLabelCount (z i).1) = p},
            ((zeroLabelCount (z.1 i₀).1 : ℝ≥0∞) / (p : ℝ≥0∞)) * Fz z := by
      intro i₀
      let eSwap :
          {z : Fin (r + 1) → NegTree // (∑ i : Fin (r + 1), zeroLabelCount (z i).1) = p} ≃
          {z : Fin (r + 1) → NegTree // (∑ i : Fin (r + 1), zeroLabelCount (z i).1) = p} :=
        { toFun := fun z ↦ ⟨fun i ↦ z.1 (Equiv.swap 0 i₀ i),
            (Fintype.sum_equiv (Equiv.swap 0 i₀)
              (fun i ↦ zeroLabelCount (z.1 (Equiv.swap 0 i₀ i)).1)
              (fun i ↦ zeroLabelCount (z.1 i).1) fun _ ↦ rfl).trans z.2⟩
          invFun := fun z ↦ ⟨fun i ↦ z.1 (Equiv.swap 0 i₀ i),
            (Fintype.sum_equiv (Equiv.swap 0 i₀)
              (fun i ↦ zeroLabelCount (z.1 (Equiv.swap 0 i₀ i)).1)
              (fun i ↦ zeroLabelCount (z.1 i).1) fun _ ↦ rfl).trans z.2⟩
          left_inv := fun z ↦ Subtype.ext (funext fun i ↦ by simp)
          right_inv := fun z ↦ Subtype.ext (funext fun i ↦ by simp) }
      rw [← Equiv.tsum_eq eSwap]
      refine tsum_congr fun z ↦ ?_
      have hFz : Fz (eSwap z) = Fz z := by
        simp only [Fz, eSwap, Equiv.coe_fn_mk]
        have hp1 : (∏ i : Fin (r + 1), negExcLaw ξ η hξ₁ hξm (z.1 (Equiv.swap 0 i₀ i)).1) =
            ∏ i : Fin (r + 1), negExcLaw ξ η hξ₁ hξm (z.1 i).1 :=
          Fintype.prod_equiv (Equiv.swap 0 i₀) _ _ fun _ ↦ rfl
        have hperm : (List.ofFn fun i : Fin (r + 1) ↦ (z.1 (Equiv.swap 0 i₀ i)).1).Perm
            (List.ofFn fun i : Fin (r + 1) ↦ (z.1 i).1) := by
          rw [List.perm_iff_count]
          intro a
          simp only [List.count_ofFn]
          exact Finset.card_bij (fun i _ ↦ Equiv.swap 0 i₀ i)
            (fun i hi ↦ by simpa using hi)
            (fun i₁ _ i₂ _ h ↦ (Equiv.swap 0 i₀).injective h)
            (fun j hj ↦ ⟨Equiv.swap 0 i₀ j, by simpa using hj, by simp⟩)
        rw [hp1, hg _ _ hperm]
      rw [hFz]; simp [eSwap]
    have htsum_fin : ∀ (S : Finset (Fin (r + 1)))
        (φ : Fin (r + 1) →
          {z : Fin (r + 1) → NegTree // (∑ i : Fin (r + 1), zeroLabelCount (z i).1) = p} → ℝ≥0∞),
        (∑ i₀ ∈ S, ∑' z, φ i₀ z) = ∑' z, ∑ i₀ ∈ S, φ i₀ z := by
      intro S φ; induction S using Finset.induction with
      | empty => simp
      | @insert a S ha ih =>
        simp only [Finset.sum_insert ha, ih, ← tsum_add]
    have hsum_i₀ :
        ((r + 1 : ℕ) : ℝ≥0∞) *
          ∑' z : {z : Fin (r + 1) → NegTree // (∑ i : Fin (r + 1), zeroLabelCount (z i).1) = p},
            ((zeroLabelCount (z.1 0).1 : ℝ≥0∞) / (p : ℝ≥0∞)) * Fz z =
          ∑' z : {z : Fin (r + 1) → NegTree // (∑ i : Fin (r + 1), zeroLabelCount (z i).1) = p},
            Fz z := by
      calc
        ((r + 1 : ℕ) : ℝ≥0∞) *
            ∑' z, ((zeroLabelCount (z.1 0).1 : ℝ≥0∞) / (p : ℝ≥0∞)) * Fz z
            = ∑ i₀ : Fin (r + 1),
                ∑' z, ((zeroLabelCount (z.1 0).1 : ℝ≥0∞) / (p : ℝ≥0∞)) * Fz z := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        _ = ∑ i₀ : Fin (r + 1),
              ∑' z, ((zeroLabelCount (z.1 i₀).1 : ℝ≥0∞) / (p : ℝ≥0∞)) * Fz z :=
              Finset.sum_congr rfl fun i₀ _ ↦ hrot i₀
        _ = ∑' z, ∑ i₀ : Fin (r + 1),
              ((zeroLabelCount (z.1 i₀).1 : ℝ≥0∞) / (p : ℝ≥0∞)) * Fz z :=
              htsum_fin Finset.univ _
        _ = ∑' z, Fz z := by
              refine tsum_congr fun z ↦ ?_
              rw [← Finset.sum_mul]
              simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, z.2]
              have hp0 : (p : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              rw [← div_eq_mul_inv, ENNReal.div_self hp0 (ENNReal.natCast_ne_top p), one_mul]
    have hr10 : ((r + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hr1top : ((r + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top (r + 1)
    have hdiv := congrArg (((1 : ℝ≥0∞) / ((r + 1 : ℕ) : ℝ≥0∞)) * ·) hsum_i₀
    rw [one_div, ← mul_assoc, ENNReal.inv_mul_cancel hr10 hr1top, one_mul] at hdiv
    simpa [one_div, Fz, mul_assoc] using hdiv

/-- **Equation `\eqref{LawiniSemi}`**: joint distribution of `(e_{0,1}^T, e_{1,0}^T)` under
`bgwLaw ξ η hξ₁ hξm 0`. -/
theorem bgwLaw_rootPair_prob (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1) (p r : ℕ) :
    (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure {t | edgeCount 0 1 t.1 = p ∧ edgeCount 1 0 t.1 = r} =
      pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) p r * ((1 : ℝ≥0∞) / (r + 1 : ℕ)) *
        pmfConvPower (nuMinusPMF ξ η hξ₁ hξm) (r + 1) p := by
  classical
  have hex := bgwLaw_rootPair_expectation ξ η hξ₁ hξm p r (fun _ ↦ 1) (fun _ _ _ ↦ rfl)
  rw [PMF.toOuterMeasure_apply]
  have h1 :
      (∑' t : WellLabelledTree 0,
          Set.indicator {t | edgeCount 0 1 t.1 = p ∧ edgeCount 1 0 t.1 = r}
            (bgwLaw ξ η hξ₁ hξm 0) t) =
        ∑' t : WellLabelledTree 0,
          if edgeCount 0 1 t.1 = p ∧ edgeCount 1 0 t.1 = r then
            bgwLaw ξ η hξ₁ hξm 0 t * 1 else 0 := by
    refine tsum_congr fun t ↦ ?_
    simp [Set.indicator_apply, Set.mem_ofPred_eq]
  rw [h1, hex]
  congr 1
  rw [pmfConvPower_nuMinusPMF_eq_iidPMF, PMF.toOuterMeasure_apply]
  have hts := tsum_subtype
    {z : Fin (r + 1) → OrderedTree ℤ | (∑ i : Fin (r + 1), zeroLabelCount (z i)) = p}
    (fun z ↦ iidPMF (negExcLaw ξ η hξ₁ hξm) (r + 1) z)
  change (∑' z : {z : Fin (r + 1) → OrderedTree ℤ //
      z ∈ {z : Fin (r + 1) → OrderedTree ℤ | (∑ i : Fin (r + 1), zeroLabelCount (z i)) = p}},
      iidPMF (negExcLaw ξ η hξ₁ hξm) (r + 1) z.1 * 1) = _
  simp_rw [mul_one]
  rw [hts]

/-- **Proposition `lemmaRootTransition`**: conditionally on `(e_{0,1}^T, e_{1,0}^T) = (p, r)`,
the `bgwLaw`-expectation of any permutation-invariant functional `g` of `shiftTree (-1)
(truncateTree 1 t.1) :: negExcursions 1 t.1` equals the conditional expectation of `g` under
`r + 1` i.i.d. `negExcLaw` excursions conditioned on `∑ zeroLabelCount = p`. -/
theorem bgwLaw_rootTransition_eq (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1)
    {p r : ℕ} (g : List (OrderedTree ℤ) → ℝ≥0∞)
    (hg : ∀ l₁ l₂, l₁.Perm l₂ → g l₁ = g l₂)
    (hpos : 0 < (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure
        {t | edgeCount 0 1 t.1 = p ∧ edgeCount 1 0 t.1 = r}) :
    0 < pmfConvPower (nuMinusPMF ξ η hξ₁ hξm) (r + 1) p ∧
      (∑' t : WellLabelledTree 0,
          if edgeCount 0 1 t.1 = p ∧ edgeCount 1 0 t.1 = r then
            bgwLaw ξ η hξ₁ hξm 0 t *
              g (shiftTree (-1) (truncateTree 1 t.1) :: negExcursions 1 t.1)
          else 0) /
        (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure
          {t | edgeCount 0 1 t.1 = p ∧ edgeCount 1 0 t.1 = r} =
        (∑' z : {z : Fin (r + 1) → OrderedTree ℤ //
            (∑ i : Fin (r + 1), zeroLabelCount (z i)) = p},
            iidPMF (negExcLaw ξ η hξ₁ hξm) (r + 1) z.1 * g (List.ofFn z.1)) /
          pmfConvPower (nuMinusPMF ξ η hξ₁ hξm) (r + 1) p := by
  have hden := bgwLaw_rootPair_prob ξ η hξ₁ hξm p r
  have hnum := bgwLaw_rootPair_expectation ξ η hξ₁ hξm p r g hg
  have hden_le : (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure
      {t | edgeCount 0 1 t.1 = p ∧ edgeCount 1 0 t.1 = r} ≤ 1 := by
    rw [PMF.toOuterMeasure_apply]
    exact (tsum_le_tsum fun t ↦ Set.indicator_apply_le fun _ ↦ le_rfl).trans_eq
      (PMF.tsum_coe _)
  have hmul_pos : 0 < pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) p r * ((1 : ℝ≥0∞) / (r + 1 : ℕ)) ∧
      0 < pmfConvPower (nuMinusPMF ξ η hξ₁ hξm) (r + 1) p := by
    rw [hden] at hpos
    exact ENNReal.mul_pos_iff.mp hpos
  have hc_ne_top :
      pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) p r * ((1 : ℝ≥0∞) / (r + 1 : ℕ)) ≠ ⊤ := by
    have h1 : pmfConvPower (nuPlusPMF ξ η hξ₁ hξm) p r ≤ 1 := PMF.coe_le_one _ _
    have h2 : (1 : ℝ≥0∞) / (r + 1 : ℕ) ≤ 1 := by
      rw [one_div]; exact ENNReal.inv_le_one.mpr (by exact_mod_cast Nat.succ_pos r)
    exact ((mul_le_one' h1 h2).trans_lt ENNReal.one_lt_top).ne
  refine ⟨hmul_pos.2, ?_⟩
  rw [hnum, hden, ENNReal.mul_div_mul_left _ _ hmul_pos.1.ne' hc_ne_top]

end Papers.arxiv_2611_12525
