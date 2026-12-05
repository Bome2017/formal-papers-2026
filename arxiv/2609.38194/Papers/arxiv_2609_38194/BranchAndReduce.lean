module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenxuanyin Zou, Jiayang Ren, Qiangqiang
   Mao, Jing Liu, Marcus Lai, Yankai Cao, "A Moving-Horizon Approximate Branch-and-Reduce Method
   for Deep Classification Trees", arXiv:2609.38194 (v1), https://arxiv.org/abs/2609.38194.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_38194.CartBaseline
public import Papers.arxiv_2609_38194.ReductionTheory

/-!
# Reduced `CART` Equivalence and Exact Branch-and-Reduce Global Optimality

This module formalizes the ascending reduced greedy tree construction (`R-CART`) and the exact
hierarchical Branch-and-Reduce (`BR`) algorithm for globally optimal axis-aligned binary
classification trees of prescribed depth over $\mathbb{R}^p \times Y$. We prove that `R-CART`
returns the exact same split, decision tree, and empirical misclassification loss as standard
misclassification-based `CART` while evaluating at most $|\mathcal{K}^a|$ candidate splits per
feature, and we establish that `BR` terminates with a depth-$d$ decision tree achieving the
globally minimum empirical misclassification loss $V_d(\mathcal{I})$.

## Main declarations
- `Papers.arxiv_2609_38194.rcartScanFeature`, `Papers.arxiv_2609_38194.rcartScanEvalCount`,
  `Papers.arxiv_2609_38194.rcartScanEvalCount_le_card`,
  `Papers.arxiv_2609_38194.rcartScanFeature_eq_cartScanFeature_sort`: ascending reduced
  candidate scan, evaluation-count upper bound, and exact state equivalence with `cartScanFeature`.
- `Papers.arxiv_2609_38194.rcartBestSplit`, `Papers.arxiv_2609_38194.rcartRootEvalCount`,
  `Papers.arxiv_2609_38194.rcartTree`, `Papers.arxiv_2609_38194.rcartLoss`,
  `Papers.arxiv_2609_38194.rcartBestSplit_eq_cartBestSplit`,
  `Papers.arxiv_2609_38194.rcartTree_eq_cartTree`,
  `Papers.arxiv_2609_38194.rcartLoss_eq_cartLoss`: full `R-CART` algorithm and exact equivalence
  with `CART`.
- `Papers.arxiv_2609_38194.updateSplitIncumbent`,
  `Papers.arxiv_2609_38194.pushBranchedRegions`,
  `Papers.arxiv_2609_38194.stepCandidateQueue`,
  `Papers.arxiv_2609_38194.exactTreeSearch`, `Papers.arxiv_2609_38194.exactSplitSearch`,
  `Papers.arxiv_2609_38194.exactSplitSearchEvals`,
  `Papers.arxiv_2609_38194.exactSplitCandidateEvals`,
  `Papers.arxiv_2609_38194.exactSplitCandidateEvals_le_sum_card_candidateIndices`: exact
  Branch-and-Reduce tree and split search procedures and root-level candidate evaluation bounds.
- `Papers.arxiv_2609_38194.branchRegions_empty_of_sub_regionLowerBound_nonpos`: reduction-alone
  region elimination under nonpositive optimality gap $U - LB \le 0$.
- `Papers.arxiv_2609_38194.exactTreeSearch_depth`,
  `Papers.arxiv_2609_38194.exactTreeSearch_fst_eq_empiricalLoss`,
  `Papers.arxiv_2609_38194.exactSplitSearch_fst_eq_featureOptimalLoss`,
  `Papers.arxiv_2609_38194.exactTreeSearch_global_optimum`,
  `Papers.arxiv_2609_38194.empiricalLoss_exactTreeSearch_le`: structural validity and global
  optimality of `BR`.

## Source correspondence
Corresponds to `arXiv:2609.38194v1` (`main.tex` and `appendix.tex`):
- `\label{apprcart}`, `\label{rcart}` (`appendix.tex:321-363`): `rcartScanFeature`,
  `rcartScanEvalCount`, `rcartScanEvalCount_le_card`,
  `rcartScanFeature_eq_cartScanFeature_sort`, `rcartBestSplit`, `rcartRootEvalCount`,
  `rcartRootEvalCount_le_sum_card_candidateIndices`, `rcartTree`, `rcartLoss`,
  `rcartBestSplit_eq_cartBestSplit`, `rcartTree_eq_cartTree`, `rcartLoss_eq_cartLoss`.
- `\label{bnb4odt}`, `\label{bnr}` (`main.tex:478-535`): `updateSplitIncumbent`,
  `pushBranchedRegions`, `stepCandidateQueue`, `exactTreeSearch`, `exactSplitSearch`,
  `exactSplitSearchEvals`, `exactSplitCandidateEvals`, `one_le_exactSplitCandidateEvals`,
  `exactSplitCandidateEvals_le_sum_card_candidateIndices`,
  `exactSplitCandidateEvals_le_mul_succ`, `exactSplitSearch_fst_eq_featureOptimalLoss`.
- Theorem 3.4 (`main.tex:537-547`): `exactTreeSearch_depth`,
  `exactTreeSearch_fst_eq_empiricalLoss`, `exactTreeSearch_global_optimum`,
  `exactTreeSearch_fst_eq_optimalLoss`, `empiricalLoss_exactTreeSearch_eq_optimalLoss`,
  `empiricalLoss_exactTreeSearch_le`.
- Remark 3.5 (`main.tex:549-551`): `branchRegions_empty_of_sub_regionLowerBound_nonpos`.
-/

public section

namespace Papers.arxiv_2609_38194

open BinaryDecisionTree

/-! ### Sorted List and Fold Helpers -/

private lemma eq_of_pairwise_lt {l₁ l₂ : List ℕ} (h₁ : l₁.Pairwise (· < ·))
    (h₂ : l₂.Pairwise (· < ·)) (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons y ys => exact False.elim (List.not_mem_nil ((hmem y).mpr List.mem_cons_self))
  | cons x xs ih =>
    cases l₂ with
    | nil => exact False.elim (List.not_mem_nil ((hmem x).mp List.mem_cons_self))
    | cons y ys =>
      obtain ⟨hx_lt, hxs⟩ := List.pairwise_cons.mp h₁
      obtain ⟨hy_lt, hys⟩ := List.pairwise_cons.mp h₂
      have hxy : x = y := by
        rcases List.mem_cons.mp ((hmem x).mp List.mem_cons_self) with hxy | hx_ys
        · exact hxy
        · rcases List.mem_cons.mp ((hmem y).mpr List.mem_cons_self) with hyx | hy_xs
          · exact hyx.symm
          · exact absurd (hx_lt y hy_xs) (not_lt_of_gt (hy_lt x hx_ys))
      subst hxy
      congr 1
      refine ih hxs hys fun z ↦ ?_
      have hzx_xs : z ∈ xs → z ≠ x := fun hz hzx ↦ (lt_irrefl x) (hzx ▸ hx_lt z hz)
      have hzx_ys : z ∈ ys → z ≠ x := fun hz hzx ↦ (lt_irrefl x) (hzx ▸ hy_lt z hz)
      constructor
      · intro hz
        rcases List.mem_cons.mp ((hmem z).mp (List.mem_cons_of_mem x hz)) with rfl | hz'
        · exact absurd rfl (hzx_xs hz)
        · exact hz'
      · intro hz
        rcases List.mem_cons.mp ((hmem z).mpr (List.mem_cons_of_mem x hz)) with rfl | hz'
        · exact absurd rfl (hzx_ys hz)
        · exact hz'

private lemma sort_eq_min'_cons_sort_erase {K : Finset ℕ} (hne : K.Nonempty) :
    K.sort (· ≤ ·) = K.min' hne :: (K.erase (K.min' hne)).sort (· ≤ ·) := by
  refine eq_of_pairwise_lt (Finset.sortedLT_sort K).pairwise ?_ fun x ↦ ?_
  · rw [List.pairwise_cons]
    refine ⟨fun y hy ↦ ?_, (Finset.sortedLT_sort _).pairwise⟩
    rw [Finset.mem_sort, Finset.mem_erase] at hy
    exact lt_of_le_of_ne (Finset.min'_le K y hy.2) hy.1.symm
  · rw [Finset.mem_sort, List.mem_cons, Finset.mem_sort, Finset.mem_erase]
    exact ⟨fun hx ↦ by by_cases h : x = K.min' hne; exacts [Or.inl h, Or.inr ⟨h, hx⟩],
      fun h ↦ h.elim (fun hx ↦ hx ▸ Finset.min'_mem K hne) And.right⟩

private lemma sort_filter_eq_filter_sort (S : Finset ℕ) (p : ℕ → Bool) :
    (S.filter (fun k ↦ p k = true)).sort (· ≤ ·) = (S.sort (· ≤ ·)).filter p := by
  refine eq_of_pairwise_lt (Finset.sortedLT_sort _).pairwise
    ((Finset.sortedLT_sort S).pairwise.filter p) fun x ↦ ?_
  rw [Finset.mem_sort, Finset.mem_filter, List.mem_filter, Finset.mem_sort]

private lemma sort_candidateIndices_eq_range {n p : ℕ} {Y : Type*} (D : Dataset n p Y)
    (I : Finset (Fin n)) (a : Fin p) :
    (candidateIndices D I a).sort (· ≤ ·) = List.range (numDistinctValues D I a + 1) := by
  refine eq_of_pairwise_lt (Finset.sortedLT_sort _).pairwise List.pairwise_lt_range fun k ↦ ?_
  rw [Finset.mem_sort, mem_candidateIndices_iff, List.mem_range, Nat.lt_succ_iff]

private lemma sum_map_eq_sum_toFinset {α : Type*} [DecidableEq α] {xs : List α} (hnd : xs.Nodup)
    (g : α → ℕ) : (xs.map g).sum = xs.toFinset.sum g := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    obtain ⟨hx, hrest⟩ := List.nodup_cons.mp hnd
    have hx_notMem : x ∉ rest.toFinset := by simpa using hx
    rw [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert hx_notMem, ih hrest]

private lemma sum_map_finRange_eq_sum {p : ℕ} (g : Fin p → ℕ) :
    ((List.finRange p).map g).sum = ∑ a : Fin p, g a := by
  rw [sum_map_eq_sum_toFinset (List.nodup_finRange p)]
  have huniv : (List.finRange p).toFinset = Finset.univ := by
    ext a
    simp
  rw [huniv]

/-! ### Reduced `CART` (`R-CART`) Scan and Equivalence with `CART` -/

private lemma card_filter_sub_gt_lt (ζ : ℕ → ℕ) {K : Finset ℕ} (hne : K.Nonempty) (δ : ℕ) :
    (K.filter (fun k ↦ (δ : ℤ) < (ζ k : ℤ) - (ζ (K.min' hne) : ℤ))).card < K.card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (Finset.filter_subset _ K) |>.mpr ?_)
  exact ⟨K.min' hne, Finset.min'_mem K hne, by simp⟩

section RCartScan

variable {n p : ℕ} {Y : Type*} [Fintype Y] [LinearOrder Y] [Nonempty Y] (D : Dataset n p Y)

/-- Ascending reduced candidate-split scan on feature $a$: repeatedly evaluates the smallest
remaining candidate $\bar{k} = \min K$, updates the incumbent triple `(bestU, bestA, bestK)` on
strict score improvement, and prunes every candidate $k \in K$ with
$\zeta(k) - \zeta(\bar{k}) \le \delta(\bar{k})$. -/
noncomputable def rcartScanFeature (I : Finset (Fin n)) (a : Fin p)
    (state : ℕ × Fin p × ℕ) (K : Finset ℕ) : ℕ × Fin p × ℕ :=
  if hne : K.Nonempty then
    let kBar := K.min' hne
    let v := greedySplitScore D I a kBar
    let state' := if v < state.1 then (v, a, kBar) else state
    let δ := reductionRadius v state'.1
    let K' := K.filter (fun k ↦
      (δ : ℤ) < (leftSampleCount D I a k : ℤ) - (leftSampleCount D I a kBar : ℤ))
    rcartScanFeature I a state' K'
  else
    state
termination_by K.card
decreasing_by exact card_filter_sub_gt_lt (leftSampleCount D I a) hne _

@[simp] lemma rcartScanFeature_empty (I : Finset (Fin n)) (a : Fin p)
    (state : ℕ × Fin p × ℕ) : rcartScanFeature D I a state ∅ = state := by
  rw [rcartScanFeature]
  simp

lemma rcartScanFeature_of_nonempty (I : Finset (Fin n)) (a : Fin p) (state : ℕ × Fin p × ℕ)
    {K : Finset ℕ} (hne : K.Nonempty) :
    rcartScanFeature D I a state K =
      let kBar := K.min' hne
      let v := greedySplitScore D I a kBar
      let state' := if v < state.1 then (v, a, kBar) else state
      let δ := reductionRadius v state'.1
      rcartScanFeature D I a state' (K.filter (fun k ↦
        (δ : ℤ) < (leftSampleCount D I a k : ℤ) - (leftSampleCount D I a kBar : ℤ))) := by
  conv_lhs => rw [rcartScanFeature]
  simp [hne]

/-- `rcartScanFeature` never increases the incumbent score `state.1`. -/
theorem rcartScanFeature_fst_le (I : Finset (Fin n)) (a : Fin p) (state : ℕ × Fin p × ℕ)
    (K : Finset ℕ) : (rcartScanFeature D I a state K).1 ≤ state.1 := by
  induction hcard : K.card using Nat.strongRecOn generalizing K state with
  | ind m ih =>
    by_cases hne : K.Nonempty
    · rw [rcartScanFeature_of_nonempty D I a state hne]
      dsimp only
      set kBar := K.min' hne
      set v := greedySplitScore D I a kBar
      set state' := if v < state.1 then (v, a, kBar) else state
      set δ := reductionRadius v state'.1
      set K' := K.filter (fun k ↦
        (δ : ℤ) < (leftSampleCount D I a k : ℤ) - (leftSampleCount D I a kBar : ℤ))
      have hlt : K'.card < m := hcard ▸ card_filter_sub_gt_lt (leftSampleCount D I a) hne δ
      have hstep : state'.1 ≤ state.1 := by
        dsimp only [state']
        split_ifs with h
        · exact h.le
        · exact le_rfl
      exact (ih K'.card hlt state' K' rfl).trans hstep
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, rcartScanFeature_empty]

/-- Number of candidate thresholds $\bar{k}$ whose greedy split score is evaluated during
`rcartScanFeature D I a state K`. -/
noncomputable def rcartScanEvalCount (I : Finset (Fin n)) (a : Fin p)
    (state : ℕ × Fin p × ℕ) (K : Finset ℕ) : ℕ :=
  if hne : K.Nonempty then
    let kBar := K.min' hne
    let v := greedySplitScore D I a kBar
    let state' := if v < state.1 then (v, a, kBar) else state
    let δ := reductionRadius v state'.1
    let K' := K.filter (fun k ↦
      (δ : ℤ) < (leftSampleCount D I a k : ℤ) - (leftSampleCount D I a kBar : ℤ))
    1 + rcartScanEvalCount I a state' K'
  else
    0
termination_by K.card
decreasing_by exact card_filter_sub_gt_lt (leftSampleCount D I a) hne _

@[simp] lemma rcartScanEvalCount_empty (I : Finset (Fin n)) (a : Fin p)
    (state : ℕ × Fin p × ℕ) : rcartScanEvalCount D I a state ∅ = 0 := by
  rw [rcartScanEvalCount]
  simp

lemma rcartScanEvalCount_of_nonempty (I : Finset (Fin n)) (a : Fin p) (state : ℕ × Fin p × ℕ)
    {K : Finset ℕ} (hne : K.Nonempty) :
    rcartScanEvalCount D I a state K =
      let kBar := K.min' hne
      let v := greedySplitScore D I a kBar
      let state' := if v < state.1 then (v, a, kBar) else state
      let δ := reductionRadius v state'.1
      1 + rcartScanEvalCount D I a state' (K.filter (fun k ↦
        (δ : ℤ) < (leftSampleCount D I a k : ℤ) - (leftSampleCount D I a kBar : ℤ))) := by
  conv_lhs => rw [rcartScanEvalCount]
  simp [hne]

/-- `rcartScanEvalCount D I a state K` never exceeds $|K|$. -/
theorem rcartScanEvalCount_le_card (I : Finset (Fin n)) (a : Fin p) (state : ℕ × Fin p × ℕ)
    (K : Finset ℕ) : rcartScanEvalCount D I a state K ≤ K.card := by
  induction hcard : K.card using Nat.strongRecOn generalizing K state with
  | ind m ih =>
    by_cases hne : K.Nonempty
    · rw [rcartScanEvalCount_of_nonempty D I a state hne]
      dsimp only
      set kBar := K.min' hne
      set v := greedySplitScore D I a kBar
      set state' := if v < state.1 then (v, a, kBar) else state
      set δ := reductionRadius v state'.1
      set K' := K.filter (fun k ↦
        (δ : ℤ) < (leftSampleCount D I a k : ℤ) - (leftSampleCount D I a kBar : ℤ))
      have hlt : K'.card < m := hcard ▸ card_filter_sub_gt_lt (leftSampleCount D I a) hne δ
      have hrec := ih K'.card hlt state' K' rfl
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, rcartScanEvalCount_empty]
      exact Nat.zero_le m

private lemma cartScanFeature_filter_eq (I : Finset (Fin n)) (a : Fin p)
    (init : ℕ × Fin p × ℕ) (ks : List ℕ) (pred : ℕ → Bool)
    (hskip : ∀ k ∈ ks, pred k = false → init.1 ≤ greedySplitScore D I a k) :
    cartScanFeature D I a init (ks.filter pred) = cartScanFeature D I a init ks := by
  induction ks generalizing init with
  | nil => rfl
  | cons k rest ih =>
    rw [List.filter_cons, cartScanFeature_cons]
    cases hpk : pred k
    · have hge : init.1 ≤ greedySplitScore D I a k := hskip k List.mem_cons_self hpk
      have hnot_lt : ¬ greedySplitScore D I a k < init.1 := not_lt_of_ge hge
      simp only [Bool.false_eq_true, ↓reduceIte, hnot_lt]
      exact ih init fun k' hk' hp' ↦ hskip k' (List.mem_cons_of_mem k hk') hp'
    · simp only [↓reduceIte, cartScanFeature_cons]
      set init' :=
        if greedySplitScore D I a k < init.1 then (greedySplitScore D I a k, a, k) else init
      have hle : init'.1 ≤ init.1 := by
        dsimp only [init']
        split_ifs with h
        · exact h.le
        · exact le_rfl
      exact ih init' fun k' hk' hp' ↦ hle.trans (hskip k' (List.mem_cons_of_mem k hk') hp')

/-- Exact state equivalence between `rcartScanFeature` on a finite candidate set $K$ and
`cartScanFeature` on the ascending sorted list `K.sort (· ≤ ·)`. -/
theorem rcartScanFeature_eq_cartScanFeature_sort (I : Finset (Fin n)) (a : Fin p)
    (state : ℕ × Fin p × ℕ) (K : Finset ℕ) :
    rcartScanFeature D I a state K = cartScanFeature D I a state (K.sort (· ≤ ·)) := by
  have : NeZero p := ⟨Nat.ne_of_gt (Nat.zero_le a.val |>.trans_lt a.isLt)⟩
  induction hcard : K.card using Nat.strongRecOn generalizing K state with
  | ind m ih =>
    by_cases hne : K.Nonempty
    · rw [rcartScanFeature_of_nonempty D I a state hne, sort_eq_min'_cons_sort_erase hne,
        cartScanFeature_cons]
      dsimp only
      set kBar := K.min' hne
      set v := greedySplitScore D I a kBar
      set state' := if v < state.1 then (v, a, kBar) else state
      set δ := reductionRadius v state'.1
      let pred : ℕ → Bool := fun k ↦
        decide ((δ : ℤ) < (leftSampleCount D I a k : ℤ) - (leftSampleCount D I a kBar : ℤ))
      have hK'_eq : K.filter (fun k ↦
          (δ : ℤ) < (leftSampleCount D I a k : ℤ) - (leftSampleCount D I a kBar : ℤ)) =
          (K.erase kBar).filter (fun k ↦ pred k = true) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_erase, pred, decide_eq_true_eq]
        refine ⟨fun ⟨hkK, hgt⟩ ↦ ⟨⟨?_, hkK⟩, hgt⟩, fun ⟨⟨_, hkK⟩, hgt⟩ ↦ ⟨hkK, hgt⟩⟩
        rintro rfl
        omega
      have hlt : (K.filter (fun k ↦
          (δ : ℤ) < (leftSampleCount D I a k : ℤ) - (leftSampleCount D I a kBar : ℤ))).card < m :=
        hcard ▸ card_filter_sub_gt_lt (leftSampleCount D I a) hne δ
      rw [ih _ hlt state' _ rfl, hK'_eq, sort_filter_eq_filter_sort]
      refine cartScanFeature_filter_eq D I a state' ((K.erase kBar).sort (· ≤ ·)) pred ?_
      intro k hk hpred
      rw [Finset.mem_sort, Finset.mem_erase] at hk
      have hkBar_le_k : kBar ≤ k := Finset.min'_le K k hk.2
      have hζ_mono : leftSampleCount D I a kBar ≤ leftSampleCount D I a k :=
        leftSampleCount_mono D I a hkBar_le_k
      have hstate'_le_v : state'.1 ≤ v := by
        dsimp only [state']
        split_ifs with h
        · exact le_rfl
        · exact not_lt.mp h
      have hnot_gt :
          (leftSampleCount D I a k : ℤ) - (leftSampleCount D I a kBar : ℤ) ≤ (δ : ℤ) := by
        simpa [pred] using hpred
      have hlip := abs_splitOptimalLoss_sub_le D I a kBar k (le_refl 1)
      have habs_ζ : |(leftSampleCount D I a kBar : ℤ) - (leftSampleCount D I a k : ℤ)| =
          (leftSampleCount D I a k : ℤ) - (leftSampleCount D I a kBar : ℤ) := by
        rw [abs_sub_comm, abs_of_nonneg (by omega)]
      rw [← greedySplitScore_eq_splitOptimalLoss_one,
        ← greedySplitScore_eq_splitOptimalLoss_one, habs_ζ] at hlip
      have hsub := le_abs_self ((greedySplitScore D I a kBar : ℤ) - (greedySplitScore D I a k : ℤ))
      have hv_def : v = greedySplitScore D I a kBar := rfl
      rw [coe_reductionRadius hstate'_le_v, hv_def] at hnot_gt
      omega
    · have hemp : K = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst hemp
      simp

private lemma foldl_rcartRootEvalCount_le (I : Finset (Fin n)) (xs : List (Fin p)) (c₀ : ℕ)
    (s₀ : ℕ × Fin p × ℕ) :
    (xs.foldl
      (fun (acc : ℕ × (ℕ × Fin p × ℕ)) a ↦
        (acc.1 + rcartScanEvalCount D I a acc.2 (candidateIndices D I a),
          rcartScanFeature D I a acc.2 (candidateIndices D I a)))
      (c₀, s₀)).1 ≤ c₀ + (xs.map (fun a ↦ (candidateIndices D I a).card)).sum := by
  induction xs generalizing c₀ s₀ with
  | nil => simp
  | cons a rest ih =>
    rw [List.foldl_cons, List.map_cons, List.sum_cons]
    dsimp only
    have hstep := rcartScanEvalCount_le_card D I a s₀ (candidateIndices D I a)
    have hrec := ih (c₀ + rcartScanEvalCount D I a s₀ (candidateIndices D I a))
      (rcartScanFeature D I a s₀ (candidateIndices D I a))
    omega

end RCartScan

section RCartTree

variable {n p : ℕ} {Y : Type*} [NeZero p] [Fintype Y] [LinearOrder Y] [Nonempty Y]
  (D : Dataset n p Y)

/-- Reduced greedy split selector $(a', k')$ scanning features $a \in \mathrm{Fin}\,p$ in ascending
index order using `rcartScanFeature` over `candidateIndices D I a`. -/
noncomputable def rcartBestSplit (I : Finset (Fin n)) : Fin p × ℕ :=
  let a₀ : Fin p := ⟨0, NeZero.pos p⟩
  let init : ℕ × Fin p × ℕ := (greedySplitScore D I a₀ 0, a₀, 0)
  ((List.finRange p).foldl
    (fun state a ↦ rcartScanFeature D I a state (candidateIndices D I a)) init).2

lemma rcartBestSplit_def (I : Finset (Fin n)) :
    rcartBestSplit D I =
      let a₀ : Fin p := ⟨0, NeZero.pos p⟩
      let init : ℕ × Fin p × ℕ := (greedySplitScore D I a₀ 0, a₀, 0)
      ((List.finRange p).foldl
        (fun state a ↦ rcartScanFeature D I a state (candidateIndices D I a)) init).2 := by rfl

/-- Total number of candidate split evaluations performed across all $p$ features during the
root-level scan of `rcartBestSplit D I`. -/
noncomputable def rcartRootEvalCount (I : Finset (Fin n)) : ℕ :=
  let a₀ : Fin p := ⟨0, NeZero.pos p⟩
  let init : ℕ × Fin p × ℕ := (greedySplitScore D I a₀ 0, a₀, 0)
  ((List.finRange p).foldl
    (fun (acc : ℕ × (ℕ × Fin p × ℕ)) a ↦
      (acc.1 + rcartScanEvalCount D I a acc.2 (candidateIndices D I a),
        rcartScanFeature D I a acc.2 (candidateIndices D I a)))
    (0, init)).1

lemma rcartRootEvalCount_def (I : Finset (Fin n)) :
    rcartRootEvalCount D I =
      let a₀ : Fin p := ⟨0, NeZero.pos p⟩
      let init : ℕ × Fin p × ℕ := (greedySplitScore D I a₀ 0, a₀, 0)
      ((List.finRange p).foldl
        (fun (acc : ℕ × (ℕ × Fin p × ℕ)) a ↦
          (acc.1 + rcartScanEvalCount D I a acc.2 (candidateIndices D I a),
            rcartScanFeature D I a acc.2 (candidateIndices D I a)))
        (0, init)).1 := by rfl

/-- The root-level candidate evaluation count of `R-CART` never exceeds
$\sum_{a=1}^{p} |\mathcal{K}^a|$. -/
theorem rcartRootEvalCount_le_sum_card_candidateIndices (I : Finset (Fin n)) :
    rcartRootEvalCount D I ≤ ∑ a : Fin p, (candidateIndices D I a).card := by
  rw [rcartRootEvalCount_def, ← sum_map_finRange_eq_sum]
  simpa using foldl_rcartRootEvalCount_le D I (List.finRange p) 0 _

/-- `rcartBestSplit D I` returns the exact same `(feature, thresholdIndex)` split as standard
`cartBestSplit D I`. -/
theorem rcartBestSplit_eq_cartBestSplit (I : Finset (Fin n)) :
    rcartBestSplit D I = cartBestSplit D I := by
  rw [rcartBestSplit_def, cartBestSplit_def]
  have hstep : (fun state a ↦ rcartScanFeature D I a state (candidateIndices D I a)) =
      (fun state a ↦ cartScanFeature D I a state (List.range (numDistinctValues D I a + 1))) := by
    funext state a
    rw [rcartScanFeature_eq_cartScanFeature_sort, sort_candidateIndices_eq_range]
  simp only [hstep]

/-- Recursive reduced `CART` decision tree (`R-CART`) of depth $d$ on sample subset $I$,
terminating with a constant majority-class tree when $d = 0$, $|I| \le 1$, or $V_0(I) = 0$, and
otherwise splitting at `rcartBestSplit D I`. -/
noncomputable def rcartTree (I : Finset (Fin n)) : ℕ → AxisAlignedTree (Fin p) ℝ Y
  | 0 => AxisAlignedTree.constTree 0 ⟨0, NeZero.pos p⟩ 0 (majorityLabel D I)
  | d + 1 =>
    if I.card ≤ 1 ∨ leafOptimalLoss D I = 0 then
      AxisAlignedTree.constTree (d + 1) ⟨0, NeZero.pos p⟩ 0 (majorityLabel D I)
    else
      let (a', k') := rcartBestSplit D I
      AxisAlignedTree.joinSubtrees a' (candidateThreshold D I a' k')
        (rcartTree (leftChildSamples D I a' k') d)
        (rcartTree (rightChildSamples D I a' k') d)

lemma rcartTree_def (I : Finset (Fin n)) (d : ℕ) :
    rcartTree D I d =
      match d with
      | 0 => AxisAlignedTree.constTree 0 ⟨0, NeZero.pos p⟩ 0 (majorityLabel D I)
      | d + 1 =>
        if I.card ≤ 1 ∨ leafOptimalLoss D I = 0 then
          AxisAlignedTree.constTree (d + 1) ⟨0, NeZero.pos p⟩ 0 (majorityLabel D I)
        else
          let (a', k') := rcartBestSplit D I
          AxisAlignedTree.joinSubtrees a' (candidateThreshold D I a' k')
            (rcartTree D (leftChildSamples D I a' k') d)
            (rcartTree D (rightChildSamples D I a' k') d) := by cases d <;> rfl

lemma rcartTree_zero (I : Finset (Fin n)) :
    rcartTree D I 0 = AxisAlignedTree.constTree 0 ⟨0, NeZero.pos p⟩ 0 (majorityLabel D I) := by rfl

lemma rcartTree_succ (I : Finset (Fin n)) (d : ℕ) :
    rcartTree D I (d + 1) =
      if I.card ≤ 1 ∨ leafOptimalLoss D I = 0 then
        AxisAlignedTree.constTree (d + 1) ⟨0, NeZero.pos p⟩ 0 (majorityLabel D I)
      else
        let (a', k') := rcartBestSplit D I
        AxisAlignedTree.joinSubtrees a' (candidateThreshold D I a' k')
          (rcartTree D (leftChildSamples D I a' k') d)
          (rcartTree D (rightChildSamples D I a' k') d) := by rfl

/-- `rcartTree D I d` is identically equal to standard `cartTree D I d` at every depth $d$. -/
@[simp] theorem rcartTree_eq_cartTree (I : Finset (Fin n)) (d : ℕ) :
    rcartTree D I d = cartTree D I d := by
  induction d generalizing I with
  | zero => rw [rcartTree_zero, cartTree_zero]
  | succ d ih =>
    rw [rcartTree_succ, cartTree_succ, rcartBestSplit_eq_cartBestSplit]
    split_ifs
    · rfl
    · simp only [ih]

/-- Empirical misclassification loss $L(\mathcal{I}, \mathrm{rcartTree}(D, \mathcal{I}, d))$ of the
depth-$d$ `R-CART` tree on sample subset $I$. -/
noncomputable def rcartLoss (I : Finset (Fin n)) (d : ℕ) : ℕ :=
  empiricalLoss D I (rcartTree D I d)

lemma rcartLoss_def (I : Finset (Fin n)) (d : ℕ) :
    rcartLoss D I d = empiricalLoss D I (rcartTree D I d) := by rfl

/-- `rcartLoss D I d` equals standard `cartLoss D I d` for every sample subset $I$ and depth $d$. -/
@[simp] theorem rcartLoss_eq_cartLoss (I : Finset (Fin n)) (d : ℕ) :
    rcartLoss D I d = cartLoss D I d := by
  rw [rcartLoss_def, rcartTree_eq_cartTree, cartLoss_def]

end RCartTree

/-! ### Exact Branch-and-Reduce (`BR`) Method and Global Optimality -/

/-- When the optimality gap $U - LB$ is nonpositive on $K \subseteq [l, m]$ and
$U \le V_d(I, a, \bar{k})$, candidate reduction by $\delta(\bar{k}) = V_d(I, a, \bar{k}) - U$ alone
eliminates both branched subregions $\mathcal{K}_L$ and $\mathcal{K}_R$. -/
theorem branchRegions_empty_of_sub_regionLowerBound_nonpos {n p : ℕ} {Y : Type*} [DecidableEq Y]
    (D : Dataset n p Y) {d : ℕ} (I : Finset (Fin n)) (a : Fin p) {K : Finset ℕ} {kBar l m U : ℕ}
    (hK : K ⊆ Finset.Icc l m) (hU : U ≤ splitOptimalLoss D d I a kBar)
    (hgap : (U : ℤ) -
      regionLowerBound (leftSampleCount D I a) (splitOptimalLoss D d I a) kBar l m ≤ 0) :
    let Δ := reductionSet (leftSampleCount D I a) K kBar
      (reductionRadius (splitOptimalLoss D d I a kBar) U)
    branchLeftRegion K Δ kBar = ∅ ∧ branchRightRegion K Δ kBar = ∅ := by
  have hsub := subset_reductionSet_of_sub_regionLowerBound_nonpos D I a hK hU hgap
  have hsdiff : K \ reductionSet (leftSampleCount D I a) K kBar
      (reductionRadius (splitOptimalLoss D d I a kBar) U) = ∅ :=
    Finset.sdiff_eq_empty_iff_subset.mpr hsub
  exact ⟨Finset.subset_empty.mp (hsdiff ▸ branchLeftRegion_subset_sdiff K _ kBar),
    Finset.subset_empty.mp (hsdiff ▸ branchRightRegion_subset_sdiff K _ kBar)⟩

/-- Update the incumbent `(U, T)` pair when `resL.1 + resR.1 < state.1` by joining `resL.2` and
`resR.2` at feature $a$ and candidate midpoint threshold $\beta_{\bar{k}}^a$. -/
noncomputable def updateSplitIncumbent {n p : ℕ} {Y : Type*} (D : Dataset n p Y)
    (I : Finset (Fin n)) (a : Fin p) (kBar : ℕ)
    (state resL resR : ℕ × AxisAlignedTree (Fin p) ℝ Y) :
    ℕ × AxisAlignedTree (Fin p) ℝ Y :=
  let val := resL.1 + resR.1
  if val < state.1 then
    (val, AxisAlignedTree.joinSubtrees a (candidateThreshold D I a kBar) resL.2 resR.2)
  else
    state

lemma updateSplitIncumbent_def {n p : ℕ} {Y : Type*} (D : Dataset n p Y)
    (I : Finset (Fin n)) (a : Fin p) (kBar : ℕ)
    (state resL resR : ℕ × AxisAlignedTree (Fin p) ℝ Y) :
    updateSplitIncumbent D I a kBar state resL resR =
      let val := resL.1 + resR.1
      if val < state.1 then
        (val, AxisAlignedTree.joinSubtrees a (candidateThreshold D I a kBar) resL.2 resR.2)
      else
        state := by rfl

private lemma updateSplitIncumbent_fst_le_left {n p : ℕ} {Y : Type*} (D : Dataset n p Y)
    (I : Finset (Fin n)) (a : Fin p) (kBar : ℕ)
    (state resL resR : ℕ × AxisAlignedTree (Fin p) ℝ Y) :
    (updateSplitIncumbent D I a kBar state resL resR).1 ≤ state.1 := by
  rw [updateSplitIncumbent_def]
  dsimp only
  split_ifs with h
  · exact h.le
  · exact le_rfl

private lemma updateSplitIncumbent_fst_le_sum {n p : ℕ} {Y : Type*} (D : Dataset n p Y)
    (I : Finset (Fin n)) (a : Fin p) (kBar : ℕ)
    (state resL resR : ℕ × AxisAlignedTree (Fin p) ℝ Y) :
    (updateSplitIncumbent D I a kBar state resL resR).1 ≤ resL.1 + resR.1 := by
  rw [updateSplitIncumbent_def]
  dsimp only
  split_ifs with h
  · exact le_rfl
  · exact not_lt.mp h

/-- Reduce candidate region $K$ by radius $\delta$ around $\bar{k}$ under count function $\zeta$
and push any nonempty branched child regions $\mathcal{K}_L, \mathcal{K}_R$ onto `rest`. -/
def pushBranchedRegions (ζ : ℕ → ℕ) (K : Finset ℕ) (kBar δ : ℕ)
    (rest : List (Finset ℕ)) : List (Finset ℕ) :=
  let Δ := reductionSet ζ K kBar δ
  let KL := branchLeftRegion K Δ kBar
  let KR := branchRightRegion K Δ kBar
  let restR := if KR.Nonempty then KR :: rest else rest
  if KL.Nonempty then KL :: restR else restR

lemma pushBranchedRegions_def (ζ : ℕ → ℕ) (K : Finset ℕ) (kBar δ : ℕ)
    (rest : List (Finset ℕ)) :
    pushBranchedRegions ζ K kBar δ rest =
      let Δ := reductionSet ζ K kBar δ
      let KL := branchLeftRegion K Δ kBar
      let KR := branchRightRegion K Δ kBar
      let restR := if KR.Nonempty then KR :: rest else rest
      if KL.Nonempty then KL :: restR else restR := by rfl

private lemma sum_card_pushBranchedRegions_lt (ζ : ℕ → ℕ) {K : Finset ℕ} {kBar : ℕ}
    (hkBar : kBar ∈ K) (δ : ℕ) (rest : List (Finset ℕ)) :
    ((pushBranchedRegions ζ K kBar δ rest).map Finset.card).sum <
      ((K :: rest).map Finset.card).sum := by
  rw [pushBranchedRegions_def]
  dsimp only
  set Δ := reductionSet ζ K kBar δ
  have hlt := card_branchLeftRegion_add_card_branchRightRegion_lt Δ hkBar
  set KL := branchLeftRegion K Δ kBar
  set KR := branchRightRegion K Δ kBar
  have hlt' : KL.card + KR.card < K.card := hlt
  have hR : ((if KR.Nonempty then KR :: rest else rest).map Finset.card).sum ≤
      KR.card + (rest.map Finset.card).sum := by
    split_ifs <;> simp
  have hLR : ((if KL.Nonempty then KL :: (if KR.Nonempty then KR :: rest else rest)
      else (if KR.Nonempty then KR :: rest else rest)).map Finset.card).sum ≤
      KL.card + ((if KR.Nonempty then KR :: rest else rest).map Finset.card).sum := by
    split_ifs <;> simp
  rw [List.map_cons, List.sum_cons]
  omega

private lemma mem_pushBranchedRegions_of_mem_rest (ζ : ℕ → ℕ) (K : Finset ℕ) (kBar δ : ℕ)
    {rest : List (Finset ℕ)} {S : Finset ℕ} (hS : S ∈ rest) :
    S ∈ pushBranchedRegions ζ K kBar δ rest := by
  rw [pushBranchedRegions_def]
  dsimp only
  split_ifs <;> simp [hS]

private lemma subset_of_mem_pushBranchedRegions (ζ : ℕ → ℕ) {K C : Finset ℕ} (kBar δ : ℕ)
    {rest : List (Finset ℕ)} (hK : K ⊆ C) (hrest : ∀ K₀ ∈ rest, K₀ ⊆ C)
    {K₀ : Finset ℕ} (hK₀ : K₀ ∈ pushBranchedRegions ζ K kBar δ rest) : K₀ ⊆ C := by
  rw [pushBranchedRegions_def] at hK₀
  dsimp only at hK₀
  set Δ := reductionSet ζ K kBar δ
  set KL := branchLeftRegion K Δ kBar
  set KR := branchRightRegion K Δ kBar
  by_cases hL : KL.Nonempty <;> by_cases hR : KR.Nonempty <;>
    simp only [hL, hR, ↓reduceIte, List.mem_cons] at hK₀
  · rcases hK₀ with rfl | rfl | hK₀'
    · exact (branchLeftRegion_subset K Δ kBar).trans hK
    · exact (branchRightRegion_subset K Δ kBar).trans hK
    · exact hrest K₀ hK₀'
  · rcases hK₀ with rfl | hK₀'
    · exact (branchLeftRegion_subset K Δ kBar).trans hK
    · exact hrest K₀ hK₀'
  · rcases hK₀ with rfl | hK₀'
    · exact (branchRightRegion_subset K Δ kBar).trans hK
    · exact hrest K₀ hK₀'
  · exact hrest K₀ hK₀

/-- Compute the next active candidate region queue after evaluating objective value `val` at pivot
$\bar{k}$ on nonempty region $K$ and updating the incumbent bound to `U'`: prunes $K$ when the
interval lower bound satisfies $U' - LB \le 0$, and otherwise pushes nonempty reduced child regions
onto `rest`. -/
def stepCandidateQueue (ζ : ℕ → ℕ) (K : Finset ℕ) (hne : K.Nonempty)
    (kBar val U' : ℕ) (rest : List (Finset ℕ)) : List (Finset ℕ) :=
  let lb : ℤ := min ((val : ℤ) - |(ζ kBar : ℤ) - (ζ (K.min' hne) : ℤ)|)
    ((val : ℤ) - |(ζ kBar : ℤ) - (ζ (K.max' hne) : ℤ)|)
  if (U' : ℤ) - lb ≤ 0 then
    rest
  else
    pushBranchedRegions ζ K kBar (reductionRadius val U') rest

lemma stepCandidateQueue_def (ζ : ℕ → ℕ) (K : Finset ℕ) (hne : K.Nonempty)
    (kBar val U' : ℕ) (rest : List (Finset ℕ)) :
    stepCandidateQueue ζ K hne kBar val U' rest =
      let lb : ℤ := min ((val : ℤ) - |(ζ kBar : ℤ) - (ζ (K.min' hne) : ℤ)|)
        ((val : ℤ) - |(ζ kBar : ℤ) - (ζ (K.max' hne) : ℤ)|)
      if (U' : ℤ) - lb ≤ 0 then
        rest
      else
        pushBranchedRegions ζ K kBar (reductionRadius val U') rest := by rfl

private lemma sum_card_stepCandidateQueue_lt (ζ : ℕ → ℕ) {K : Finset ℕ} (hne : K.Nonempty)
    {kBar : ℕ} (hkBar : kBar ∈ K) (val U' : ℕ) (rest : List (Finset ℕ)) :
    ((stepCandidateQueue ζ K hne kBar val U' rest).map Finset.card).sum <
      ((K :: rest).map Finset.card).sum := by
  rw [stepCandidateQueue_def]
  dsimp only
  split_ifs
  · have hpos : 0 < K.card := hne.card_pos
    simp only [List.map_cons, List.sum_cons]
    omega
  · exact sum_card_pushBranchedRegions_lt ζ hkBar _ rest

private lemma subset_of_mem_stepCandidateQueue (ζ : ℕ → ℕ) {K C : Finset ℕ} (hne : K.Nonempty)
    (kBar val U' : ℕ) {rest : List (Finset ℕ)} (hK : K ⊆ C) (hrest : ∀ K₀ ∈ rest, K₀ ⊆ C)
    {K₀ : Finset ℕ} (hK₀ : K₀ ∈ stepCandidateQueue ζ K hne kBar val U' rest) : K₀ ⊆ C := by
  rw [stepCandidateQueue_def] at hK₀
  dsimp only at hK₀
  split_ifs at hK₀
  · exact hrest K₀ hK₀
  · exact subset_of_mem_pushBranchedRegions ζ kBar _ hK hrest hK₀

section SplitSearchLoopBasic

variable {n p : ℕ} {Y : Type*} (D : Dataset n p Y)

private noncomputable def splitSearchLoop (I : Finset (Fin n))
    (solveChild : Finset (Fin n) → ℕ × AxisAlignedTree (Fin p) ℝ Y) (a : Fin p)
    (state : ℕ × AxisAlignedTree (Fin p) ℝ Y) (Ks : List (Finset ℕ)) :
    ℕ × AxisAlignedTree (Fin p) ℝ Y :=
  match Ks with
  | [] => state
  | K :: rest =>
    if hne : K.Nonempty then
      let kBar := selectMidpoint K hne
      let resL := solveChild (leftChildSamples D I a kBar)
      let resR := solveChild (rightChildSamples D I a kBar)
      let state' := updateSplitIncumbent D I a kBar state resL resR
      splitSearchLoop I solveChild a state'
        (stepCandidateQueue (leftSampleCount D I a) K hne kBar (resL.1 + resR.1) state'.1 rest)
    else
      splitSearchLoop I solveChild a state rest
termination_by ((Ks.map Finset.card).sum, Ks.length)
decreasing_by
  · exact Prod.Lex.left _ _
      (sum_card_stepCandidateQueue_lt _ hne (selectMidpoint_mem K hne) _ _ rest)
  · have hemp : K = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst hemp
    simpa using Prod.Lex.right _ (Nat.lt_succ_self rest.length)

private noncomputable def splitSearchLoopEvals (I : Finset (Fin n))
    (solveChild : Finset (Fin n) → ℕ × AxisAlignedTree (Fin p) ℝ Y) (a : Fin p)
    (state : ℕ × AxisAlignedTree (Fin p) ℝ Y) (Ks : List (Finset ℕ)) : ℕ :=
  match Ks with
  | [] => 0
  | K :: rest =>
    if hne : K.Nonempty then
      let kBar := selectMidpoint K hne
      let resL := solveChild (leftChildSamples D I a kBar)
      let resR := solveChild (rightChildSamples D I a kBar)
      let state' := updateSplitIncumbent D I a kBar state resL resR
      1 + splitSearchLoopEvals I solveChild a state'
        (stepCandidateQueue (leftSampleCount D I a) K hne kBar (resL.1 + resR.1) state'.1 rest)
    else
      splitSearchLoopEvals I solveChild a state rest
termination_by ((Ks.map Finset.card).sum, Ks.length)
decreasing_by
  · exact Prod.Lex.left _ _
      (sum_card_stepCandidateQueue_lt _ hne (selectMidpoint_mem K hne) _ _ rest)
  · have hemp : K = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst hemp
    simpa using Prod.Lex.right _ (Nat.lt_succ_self rest.length)

private lemma splitSearchLoopEvals_le_sum_card (I : Finset (Fin n))
    (solveChild : Finset (Fin n) → ℕ × AxisAlignedTree (Fin p) ℝ Y) (a : Fin p)
    (Ks : List (Finset ℕ)) (state : ℕ × AxisAlignedTree (Fin p) ℝ Y) :
    splitSearchLoopEvals D I solveChild a state Ks ≤ (Ks.map Finset.card).sum := by
  match Ks with
  | [] =>
    rw [splitSearchLoopEvals]
    simp
  | K :: rest =>
    if hne : K.Nonempty then
      conv_lhs => rw [splitSearchLoopEvals]
      simp only [hne, ↓reduceDIte]
      set kBar := selectMidpoint K hne
      set resL := solveChild (leftChildSamples D I a kBar)
      set resR := solveChild (rightChildSamples D I a kBar)
      set state' := updateSplitIncumbent D I a kBar state resL resR
      set Ks' :=
        stepCandidateQueue (leftSampleCount D I a) K hne kBar (resL.1 + resR.1) state'.1 rest
      have hrec := splitSearchLoopEvals_le_sum_card I solveChild a Ks' state'
      have hsum_lt : (Ks'.map Finset.card).sum < ((K :: rest).map Finset.card).sum :=
        sum_card_stepCandidateQueue_lt _ hne (selectMidpoint_mem K hne) _ _ rest
      omega
    else
      have hcard0 : K.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
      conv_lhs => rw [splitSearchLoopEvals]
      simp only [hne, ↓reduceDIte, List.map_cons, hcard0, List.sum_cons, zero_add]
      exact splitSearchLoopEvals_le_sum_card I solveChild a rest state
termination_by ((Ks.map Finset.card).sum, Ks.length)
decreasing_by
  · exact Prod.Lex.left _ _
      (sum_card_stepCandidateQueue_lt _ hne (selectMidpoint_mem K hne) _ _ rest)
  · have hemp : K = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst hemp
    simpa using Prod.Lex.right _ (Nat.lt_succ_self rest.length)

end SplitSearchLoopBasic

section SplitSearchLoopSpec

variable {n p : ℕ} {Y : Type*} [NeZero p] [Nonempty Y] [DecidableEq Y] (D : Dataset n p Y)

private lemma splitSearchLoop_spec (I : Finset (Fin n)) (d : ℕ)
    (solveChild : Finset (Fin n) → ℕ × AxisAlignedTree (Fin p) ℝ Y)
    (hChild : ∀ J : Finset (Fin n),
      (solveChild J).2.depth = d ∧
        (solveChild J).1 = empiricalLoss D J (solveChild J).2 ∧
        (solveChild J).1 = optimalLoss D d J)
    (a : Fin p) (Ks : List (Finset ℕ)) (state : ℕ × AxisAlignedTree (Fin p) ℝ Y)
    (hdepth : state.2.depth = d + 1) (hloss : state.1 = empiricalLoss D I state.2) :
    let out := splitSearchLoop D I solveChild a state Ks
    out.2.depth = d + 1 ∧
      out.1 = empiricalLoss D I out.2 ∧
      out.1 ≤ state.1 ∧
      (∀ K₀ ∈ Ks, ∀ k ∈ K₀, out.1 ≤ splitOptimalLoss D (d + 1) I a k) := by
  match Ks with
  | [] =>
    have hnil : splitSearchLoop D I solveChild a state [] = state := by rw [splitSearchLoop]
    dsimp only
    rw [hnil]
    exact ⟨hdepth, hloss, le_rfl, fun _ hmem ↦ False.elim (List.not_mem_nil hmem)⟩
  | K :: rest =>
    if hne : K.Nonempty then
      have hstep_eq : splitSearchLoop D I solveChild a state (K :: rest) =
          let kBar := selectMidpoint K hne
          let resL := solveChild (leftChildSamples D I a kBar)
          let resR := solveChild (rightChildSamples D I a kBar)
          let state' := updateSplitIncumbent D I a kBar state resL resR
          splitSearchLoop D I solveChild a state'
            (stepCandidateQueue (leftSampleCount D I a) K hne kBar
              (resL.1 + resR.1) state'.1 rest) := by
        conv_lhs => rw [splitSearchLoop]
        simp only [hne, ↓reduceDIte]
      dsimp only
      rw [hstep_eq]
      dsimp only
      set kBar := selectMidpoint K hne
      set resL := solveChild (leftChildSamples D I a kBar)
      set resR := solveChild (rightChildSamples D I a kBar)
      set val := resL.1 + resR.1
      set state' := updateSplitIncumbent D I a kBar state resL resR
      obtain ⟨hdL, hlL, hoL⟩ := hChild (leftChildSamples D I a kBar)
      obtain ⟨hdR, hlR, hoR⟩ := hChild (rightChildSamples D I a kBar)
      have hval_split : val = splitOptimalLoss D (d + 1) I a kBar := by
        dsimp only [val, resL, resR]
        rw [hoL, hoR, splitOptimalLoss_succ]
      have hstate'_depth : state'.2.depth = d + 1 := by
        dsimp only [state']
        rw [updateSplitIncumbent_def]
        dsimp only
        split_ifs
        · simp [AxisAlignedTree.joinSubtrees_depth, resL, hdL]
        · exact hdepth
      have hstate'_loss : state'.1 = empiricalLoss D I state'.2 := by
        dsimp only [state']
        rw [updateSplitIncumbent_def]
        dsimp only
        split_ifs
        · rw [empiricalLoss_joinSubtrees_candidateThreshold D I a kBar (hdL.trans hdR.symm),
            ← hlL, ← hlR]
        · exact hloss
      have hstate'_le_state : state'.1 ≤ state.1 :=
        updateSplitIncumbent_fst_le_left D I a kBar state resL resR
      have hstate'_le_val : state'.1 ≤ splitOptimalLoss D (d + 1) I a kBar :=
        hval_split ▸ updateSplitIncumbent_fst_le_sum D I a kBar state resL resR
      have hK_sub : K ⊆ Finset.Icc (K.min' hne) (K.max' hne) := fun k hk ↦
        Finset.mem_Icc.mpr ⟨Finset.min'_le K k hk, Finset.le_max' K k hk⟩
      set ζ := leftSampleCount D I a
      set Ks' := stepCandidateQueue ζ K hne kBar val state'.1 rest
      obtain ⟨hd_out, hl_out, hle_out, hrest_out⟩ :=
        splitSearchLoop_spec I d solveChild hChild a Ks' state' hstate'_depth hstate'_loss
      refine ⟨hd_out, hl_out, hle_out.trans hstate'_le_state, fun K₀ hK₀ k hk ↦ ?_⟩
      set lb : ℤ := min ((val : ℤ) - |(ζ kBar : ℤ) - (ζ (K.min' hne) : ℤ)|)
        ((val : ℤ) - |(ζ kBar : ℤ) - (ζ (K.max' hne) : ℤ)|)
      have hlb_eq :
          lb = regionLowerBound ζ (splitOptimalLoss D (d + 1) I a) kBar (K.min' hne) (K.max' hne) :=
        by simp only [lb, hval_split, regionLowerBound_apply]
      rcases List.mem_cons.mp hK₀ with hK₀_eq | hK₀_rest
      · rw [hK₀_eq] at hk
        by_cases hgap : (state'.1 : ℤ) - lb ≤ 0
        · rw [hlb_eq] at hgap
          exact hle_out.trans (le_splitOptimalLoss_of_sub_regionLowerBound_nonpos D I a
            (Nat.succ_pos d) hK_sub hgap hk)
        · have hKs'_eq : Ks' = pushBranchedRegions ζ K kBar (reductionRadius val state'.1) rest :=
            by simp [Ks', stepCandidateQueue_def, lb, hgap]
          set δ := reductionRadius val state'.1
          set Δ := reductionSet ζ K kBar δ
          by_cases hkΔ : k ∈ Δ
          · have hkΔ' : k ∈ reductionSet (leftSampleCount D I a) K kBar
                (reductionRadius (splitOptimalLoss D (d + 1) I a kBar) state'.1) := by
              simpa only [Δ, δ, hval_split] using hkΔ
            exact hle_out.trans (le_splitOptimalLoss_of_mem_reductionSet D I a K
              (Nat.succ_pos d) hstate'_le_val hkΔ')
          · have hkBar_mem : kBar ∈ Δ := mem_reductionSet_self (selectMidpoint_mem K hne) δ
            have hunion : branchLeftRegion K Δ kBar ∪ branchRightRegion K Δ kBar = K \ Δ :=
              branchLeftRegion_union_branchRightRegion hkBar_mem
            have hk_union : k ∈ branchLeftRegion K Δ kBar ∪ branchRightRegion K Δ kBar :=
              hunion.symm ▸ Finset.mem_sdiff.mpr ⟨hk, hkΔ⟩
            rcases Finset.mem_union.mp hk_union with hkL | hkR
            · have hneL : (branchLeftRegion K Δ kBar).Nonempty := ⟨k, hkL⟩
              have hmemL : branchLeftRegion K Δ kBar ∈ Ks' := by
                simp [hKs'_eq, pushBranchedRegions_def, Δ, hneL]
              exact hrest_out _ hmemL k hkL
            · have hneR : (branchRightRegion K Δ kBar).Nonempty := ⟨k, hkR⟩
              have hmemR : branchRightRegion K Δ kBar ∈ Ks' := by
                by_cases hL : (branchLeftRegion K Δ kBar).Nonempty <;>
                  simp [hKs'_eq, pushBranchedRegions_def, Δ, hL, hneR]
              exact hrest_out _ hmemR k hkR
      · have hmem_Ks' : K₀ ∈ Ks' := by
          dsimp only [Ks']
          rw [stepCandidateQueue_def]
          dsimp only
          split_ifs
          · exact hK₀_rest
          · exact mem_pushBranchedRegions_of_mem_rest ζ K kBar _ hK₀_rest
        exact hrest_out K₀ hmem_Ks' k hk
    else
      have hout_eq : splitSearchLoop D I solveChild a state (K :: rest) =
          splitSearchLoop D I solveChild a state rest := by
        conv_lhs => rw [splitSearchLoop]
        simp [hne]
      dsimp only
      rw [hout_eq]
      obtain ⟨hd_out, hl_out, hle_out, hrest_out⟩ :=
        splitSearchLoop_spec I d solveChild hChild a rest state hdepth hloss
      refine ⟨hd_out, hl_out, hle_out, fun K₀ hK₀ k hk ↦ ?_⟩
      rcases List.mem_cons.mp hK₀ with hK₀_eq | hK₀_rest
      · rw [hK₀_eq, Finset.not_nonempty_iff_eq_empty.mp hne] at hk
        exact False.elim (Finset.notMem_empty k hk)
      · exact hrest_out K₀ hK₀_rest k hk
termination_by ((Ks.map Finset.card).sum, Ks.length)
decreasing_by
  · exact Prod.Lex.left _ _
      (sum_card_stepCandidateQueue_lt _ hne (selectMidpoint_mem K hne) _ _ rest)
  · have hemp : K = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst hemp
    simpa using Prod.Lex.right _ (Nat.lt_succ_self rest.length)

private lemma foldl_splitSearchLoop_spec (I : Finset (Fin n)) (d : ℕ)
    (solveChild : Finset (Fin n) → ℕ × AxisAlignedTree (Fin p) ℝ Y)
    (hChild : ∀ J : Finset (Fin n),
      (solveChild J).2.depth = d ∧
        (solveChild J).1 = empiricalLoss D J (solveChild J).2 ∧
        (solveChild J).1 = optimalLoss D d J)
    (xs : List (Fin p)) (state : ℕ × AxisAlignedTree (Fin p) ℝ Y)
    (hdepth : state.2.depth = d + 1) (hloss : state.1 = empiricalLoss D I state.2) :
    let out := xs.foldl
      (fun s a ↦ splitSearchLoop D I solveChild a s [candidateIndices D I a]) state
    out.2.depth = d + 1 ∧
      out.1 = empiricalLoss D I out.2 ∧
      out.1 ≤ state.1 ∧
      (∀ a ∈ xs, ∀ k ∈ candidateIndices D I a, out.1 ≤ splitOptimalLoss D (d + 1) I a k) := by
  induction xs generalizing state with
  | nil =>
    exact ⟨hdepth, hloss, le_rfl, fun _ ha ↦ False.elim (List.not_mem_nil ha)⟩
  | cons b rest ih =>
    rw [List.foldl_cons]
    obtain ⟨hd₁, hl₁, hle₁, hcand₁⟩ :=
      splitSearchLoop_spec D I d solveChild hChild b [candidateIndices D I b] state hdepth hloss
    obtain ⟨hd₂, hl₂, hle₂, hcand₂⟩ := ih _ hd₁ hl₁
    refine ⟨hd₂, hl₂, hle₂.trans hle₁, fun a ha k hk ↦ ?_⟩
    rcases List.mem_cons.mp ha with rfl | ha_rest
    · exact hle₂.trans (hcand₁ (candidateIndices D I a) List.mem_cons_self k hk)
    · exact hcand₂ a ha_rest k hk

end SplitSearchLoopSpec

section SplitSearchLoopLowerBound

variable {n p : ℕ} {Y : Type*} [DecidableEq Y] (D : Dataset n p Y)

private lemma splitSearchLoop_ge_of_forall_ge (I : Finset (Fin n)) (d : ℕ)
    (solveChild : Finset (Fin n) → ℕ × AxisAlignedTree (Fin p) ℝ Y)
    (hChild_opt : ∀ J : Finset (Fin n), (solveChild J).1 = optimalLoss D d J)
    (a : Fin p) (B : ℕ) (Ks : List (Finset ℕ)) (state : ℕ × AxisAlignedTree (Fin p) ℝ Y)
    (hB : B ≤ state.1) (hsub : ∀ K₀ ∈ Ks, K₀ ⊆ candidateIndices D I a)
    (hfeat : B ≤ featureOptimalLoss D (d + 1) I a) :
    B ≤ (splitSearchLoop D I solveChild a state Ks).1 := by
  match Ks with
  | [] =>
    rw [splitSearchLoop]
    exact hB
  | K :: rest =>
    if hne : K.Nonempty then
      have hstep_eq : splitSearchLoop D I solveChild a state (K :: rest) =
          let kBar := selectMidpoint K hne
          let resL := solveChild (leftChildSamples D I a kBar)
          let resR := solveChild (rightChildSamples D I a kBar)
          let state' := updateSplitIncumbent D I a kBar state resL resR
          splitSearchLoop D I solveChild a state'
            (stepCandidateQueue (leftSampleCount D I a) K hne kBar
              (resL.1 + resR.1) state'.1 rest) := by
        conv_lhs => rw [splitSearchLoop]
        simp only [hne, ↓reduceDIte]
      rw [hstep_eq]
      dsimp only
      set kBar := selectMidpoint K hne
      set resL := solveChild (leftChildSamples D I a kBar)
      set resR := solveChild (rightChildSamples D I a kBar)
      have hkBar_cand : kBar ∈ candidateIndices D I a :=
        hsub K List.mem_cons_self (selectMidpoint_mem K hne)
      have hB_val : B ≤ resL.1 + resR.1 := by
        dsimp only [resL, resR]
        rw [hChild_opt, hChild_opt, ← splitOptimalLoss_succ]
        exact hfeat.trans (featureOptimalLoss_le_splitOptimalLoss D (d + 1) I a hkBar_cand)
      set state' := updateSplitIncumbent D I a kBar state resL resR
      have hB_state' : B ≤ state'.1 := by
        dsimp only [state']
        rw [updateSplitIncumbent_def]
        dsimp only
        split_ifs
        · exact hB_val
        · exact hB
      exact splitSearchLoop_ge_of_forall_ge I d solveChild hChild_opt a B
        (stepCandidateQueue (leftSampleCount D I a) K hne kBar (resL.1 + resR.1) state'.1 rest)
        state' hB_state'
        (fun _ hK₀ ↦ subset_of_mem_stepCandidateQueue _ hne kBar _ _
          (hsub K List.mem_cons_self) (fun K₁ hK₁ ↦ hsub K₁ (List.mem_cons_of_mem K hK₁)) hK₀)
        hfeat
    else
      have hout_eq : splitSearchLoop D I solveChild a state (K :: rest) =
          splitSearchLoop D I solveChild a state rest := by
        conv_lhs => rw [splitSearchLoop]
        simp [hne]
      rw [hout_eq]
      exact splitSearchLoop_ge_of_forall_ge I d solveChild hChild_opt a B rest state hB
        (fun K₀ hK₀ ↦ hsub K₀ (List.mem_cons_of_mem K hK₀)) hfeat
termination_by ((Ks.map Finset.card).sum, Ks.length)
decreasing_by
  · exact Prod.Lex.left _ _
      (sum_card_stepCandidateQueue_lt _ hne (selectMidpoint_mem K hne) _ _ rest)
  · have hemp : K = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst hemp
    simpa using Prod.Lex.right _ (Nat.lt_succ_self rest.length)

end SplitSearchLoopLowerBound

section ExactBranchAndReduce

variable {n p : ℕ} {Y : Type*} [NeZero p] [Fintype Y] [LinearOrder Y] [Nonempty Y]
  (D : Dataset n p Y)

/-- Exact hierarchical Branch-and-Reduce (`BR`) tree search returning the pair $(U, T)$ of optimal
depth-$d$ misclassification loss and depth-$d$ decision tree on sample subset $I$, warm-started at
each positive depth by `CART` and solving fixed-feature root-split subproblems via midpoint
branching, interval lower-bound pruning, and Lipschitz candidate reduction. -/
noncomputable def exactTreeSearch (I : Finset (Fin n)) :
    ℕ → ℕ × AxisAlignedTree (Fin p) ℝ Y
  | 0 => (leafOptimalLoss D I, cartTree D I 0)
  | d + 1 =>
    let init := (cartLoss D I (d + 1), cartTree D I (d + 1))
    (List.finRange p).foldl
      (fun state a ↦ splitSearchLoop D I (fun J ↦ exactTreeSearch J d) a state
        [candidateIndices D I a])
      init

/-- Exact fixed-feature Branch-and-Reduce split search over active candidate region list `Ks` on
feature $a$ with child subtree depth $d$ (constructing trees of depth $d + 1$ by invoking
`exactTreeSearch` at depth $d$ on left and right child sample sets). -/
noncomputable def exactSplitSearch (I : Finset (Fin n)) (a : Fin p) (d : ℕ)
    (state : ℕ × AxisAlignedTree (Fin p) ℝ Y) (Ks : List (Finset ℕ)) :
    ℕ × AxisAlignedTree (Fin p) ℝ Y :=
  splitSearchLoop D I (fun J ↦ exactTreeSearch D J d) a state Ks

/-- Number of midpoint candidate splits $\bar{k}$ evaluated during `exactSplitSearch D I a d state
Ks` (counting root-level split evaluations in `Ks` without recursive child-subtree subcalls). -/
noncomputable def exactSplitSearchEvals (I : Finset (Fin n)) (a : Fin p) (d : ℕ)
    (state : ℕ × AxisAlignedTree (Fin p) ℝ Y) (Ks : List (Finset ℕ)) : ℕ :=
  splitSearchLoopEvals D I (fun J ↦ exactTreeSearch D J d) a state Ks

/-- Total number of midpoint candidate splits $(a, \bar{k})$ evaluated across all $p$ features in
the root-level search of `exactTreeSearch D I (d + 1)` (excluding recursive child subcalls). -/
noncomputable def exactSplitCandidateEvals (I : Finset (Fin n)) (d : ℕ) : ℕ :=
  let init := (cartLoss D I (d + 1), cartTree D I (d + 1))
  ((List.finRange p).foldl
    (fun (acc : ℕ × (ℕ × AxisAlignedTree (Fin p) ℝ Y)) a ↦
      (acc.1 + exactSplitSearchEvals D I a d acc.2 [candidateIndices D I a],
        exactSplitSearch D I a d acc.2 [candidateIndices D I a]))
    (0, init)).1

@[simp] lemma exactTreeSearch_zero (I : Finset (Fin n)) :
    exactTreeSearch D I 0 = (leafOptimalLoss D I, cartTree D I 0) := by rfl

lemma exactTreeSearch_succ (I : Finset (Fin n)) (d : ℕ) :
    exactTreeSearch D I (d + 1) =
      (List.finRange p).foldl
        (fun state a ↦ exactSplitSearch D I a d state [candidateIndices D I a])
        (cartLoss D I (d + 1), cartTree D I (d + 1)) := by rfl

lemma exactTreeSearch_def (I : Finset (Fin n)) (d : ℕ) :
    exactTreeSearch D I d =
      match d with
      | 0 => (leafOptimalLoss D I, cartTree D I 0)
      | d + 1 =>
        (List.finRange p).foldl
          (fun state a ↦ exactSplitSearch D I a d state [candidateIndices D I a])
          (cartLoss D I (d + 1), cartTree D I (d + 1)) := by cases d <;> rfl

@[simp] lemma exactSplitSearch_nil (I : Finset (Fin n)) (a : Fin p) (d : ℕ)
    (state : ℕ × AxisAlignedTree (Fin p) ℝ Y) :
    exactSplitSearch D I a d state [] = state := by
  rw [exactSplitSearch, splitSearchLoop]

@[simp] lemma exactSplitSearch_cons_empty (I : Finset (Fin n)) (a : Fin p) (d : ℕ)
    (state : ℕ × AxisAlignedTree (Fin p) ℝ Y) (rest : List (Finset ℕ)) :
    exactSplitSearch D I a d state (∅ :: rest) = exactSplitSearch D I a d state rest := by
  rw [exactSplitSearch, splitSearchLoop]
  simp [exactSplitSearch]

lemma exactSplitSearch_cons_of_nonempty (I : Finset (Fin n)) (a : Fin p) (d : ℕ)
    (state : ℕ × AxisAlignedTree (Fin p) ℝ Y) {K : Finset ℕ} (hne : K.Nonempty)
    (rest : List (Finset ℕ)) :
    exactSplitSearch D I a d state (K :: rest) =
      let kBar := selectMidpoint K hne
      let resL := exactTreeSearch D (leftChildSamples D I a kBar) d
      let resR := exactTreeSearch D (rightChildSamples D I a kBar) d
      let state' := updateSplitIncumbent D I a kBar state resL resR
      exactSplitSearch D I a d state'
        (stepCandidateQueue (leftSampleCount D I a) K hne kBar (resL.1 + resR.1) state'.1 rest) :=
  by
    conv_lhs => rw [exactSplitSearch, splitSearchLoop]
    simp only [hne, ↓reduceDIte, exactSplitSearch]

@[simp] lemma exactSplitSearchEvals_nil (I : Finset (Fin n)) (a : Fin p) (d : ℕ)
    (state : ℕ × AxisAlignedTree (Fin p) ℝ Y) :
    exactSplitSearchEvals D I a d state [] = 0 := by
  rw [exactSplitSearchEvals, splitSearchLoopEvals]

@[simp] lemma exactSplitSearchEvals_cons_empty (I : Finset (Fin n)) (a : Fin p) (d : ℕ)
    (state : ℕ × AxisAlignedTree (Fin p) ℝ Y) (rest : List (Finset ℕ)) :
    exactSplitSearchEvals D I a d state (∅ :: rest) =
      exactSplitSearchEvals D I a d state rest := by
  rw [exactSplitSearchEvals, splitSearchLoopEvals]
  simp [exactSplitSearchEvals]

lemma exactSplitSearchEvals_cons_of_nonempty (I : Finset (Fin n)) (a : Fin p) (d : ℕ)
    (state : ℕ × AxisAlignedTree (Fin p) ℝ Y) {K : Finset ℕ} (hne : K.Nonempty)
    (rest : List (Finset ℕ)) :
    exactSplitSearchEvals D I a d state (K :: rest) =
      let kBar := selectMidpoint K hne
      let resL := exactTreeSearch D (leftChildSamples D I a kBar) d
      let resR := exactTreeSearch D (rightChildSamples D I a kBar) d
      let state' := updateSplitIncumbent D I a kBar state resL resR
      1 + exactSplitSearchEvals D I a d state'
        (stepCandidateQueue (leftSampleCount D I a) K hne kBar (resL.1 + resR.1) state'.1 rest) :=
  by
    conv_lhs => rw [exactSplitSearchEvals, splitSearchLoopEvals]
    simp only [hne, ↓reduceDIte, exactSplitSearchEvals]

lemma exactSplitCandidateEvals_def (I : Finset (Fin n)) (d : ℕ) :
    exactSplitCandidateEvals D I d =
      let init := (cartLoss D I (d + 1), cartTree D I (d + 1))
      ((List.finRange p).foldl
        (fun (acc : ℕ × (ℕ × AxisAlignedTree (Fin p) ℝ Y)) a ↦
          (acc.1 + exactSplitSearchEvals D I a d acc.2 [candidateIndices D I a],
            exactSplitSearch D I a d acc.2 [candidateIndices D I a]))
        (0, init)).1 := by rfl

/-! ### Root-Level Candidate Evaluation Bounds -/

/-- The number of midpoint evaluations in `exactSplitSearch` never exceeds the sum of cardinalities
of the active candidate regions in `Ks`. -/
theorem exactSplitSearchEvals_le_sum_card (I : Finset (Fin n)) (a : Fin p) (d : ℕ)
    (state : ℕ × AxisAlignedTree (Fin p) ℝ Y) (Ks : List (Finset ℕ)) :
    exactSplitSearchEvals D I a d state Ks ≤ (Ks.map Finset.card).sum :=
  splitSearchLoopEvals_le_sum_card D I _ a Ks state

private lemma foldl_exactSplitCandidateEvals_bounds (I : Finset (Fin n)) (d : ℕ)
    (xs : List (Fin p)) (c₀ : ℕ) (s₀ : ℕ × AxisAlignedTree (Fin p) ℝ Y) :
    c₀ ≤ (xs.foldl
      (fun (acc : ℕ × (ℕ × AxisAlignedTree (Fin p) ℝ Y)) a ↦
        (acc.1 + exactSplitSearchEvals D I a d acc.2 [candidateIndices D I a],
          exactSplitSearch D I a d acc.2 [candidateIndices D I a]))
      (c₀, s₀)).1 ∧
    (xs.foldl
      (fun (acc : ℕ × (ℕ × AxisAlignedTree (Fin p) ℝ Y)) a ↦
        (acc.1 + exactSplitSearchEvals D I a d acc.2 [candidateIndices D I a],
          exactSplitSearch D I a d acc.2 [candidateIndices D I a]))
      (c₀, s₀)).1 ≤ c₀ + (xs.map (fun a ↦ (candidateIndices D I a).card)).sum := by
  induction xs generalizing c₀ s₀ with
  | nil => simp
  | cons a rest ih =>
    rw [List.foldl_cons, List.map_cons, List.sum_cons]
    dsimp only
    have hstep : exactSplitSearchEvals D I a d s₀ [candidateIndices D I a] ≤
        (candidateIndices D I a).card := by
      simpa using exactSplitSearchEvals_le_sum_card D I a d s₀ [candidateIndices D I a]
    obtain ⟨hlo, hhi⟩ := ih (c₀ + exactSplitSearchEvals D I a d s₀ [candidateIndices D I a])
      (exactSplitSearch D I a d s₀ [candidateIndices D I a])
    exact ⟨by omega, by omega⟩

/-- Every root-level search in `exactTreeSearch D I (d + 1)` evaluates at least one candidate split
($1 \le \tilde{n}$). -/
theorem one_le_exactSplitCandidateEvals (I : Finset (Fin n)) (d : ℕ) :
    1 ≤ exactSplitCandidateEvals D I d := by
  rw [exactSplitCandidateEvals_def]
  dsimp only
  obtain ⟨a₀, rest, hfin⟩ : ∃ a₀ rest, List.finRange p = a₀ :: rest := by
    cases h : List.finRange p with
    | nil =>
      have hlen := congrArg List.length h
      simp [NeZero.ne p] at hlen
    | cons a₀ rest => exact ⟨a₀, rest, rfl⟩
  rw [hfin, List.foldl_cons]
  dsimp only
  have hpos : 1 ≤ exactSplitSearchEvals D I a₀ d
      (cartLoss D I (d + 1), cartTree D I (d + 1)) [candidateIndices D I a₀] := by
    rw [exactSplitSearchEvals_cons_of_nonempty D I a₀ d _ (candidateIndices_nonempty D I a₀) []]
    dsimp only
    omega
  have hlo := (foldl_exactSplitCandidateEvals_bounds D I d rest
    (0 + exactSplitSearchEvals D I a₀ d (cartLoss D I (d + 1), cartTree D I (d + 1))
      [candidateIndices D I a₀])
    (exactSplitSearch D I a₀ d (cartLoss D I (d + 1), cartTree D I (d + 1))
      [candidateIndices D I a₀])).1
  omega

/-- Root-level candidate evaluation bound: the number of midpoint splits evaluated in the root
search of `exactTreeSearch D I (d + 1)` is at most $\sum_{a=1}^{p} |\mathcal{K}^a|$. -/
theorem exactSplitCandidateEvals_le_sum_card_candidateIndices (I : Finset (Fin n)) (d : ℕ) :
    exactSplitCandidateEvals D I d ≤ ∑ a : Fin p, (candidateIndices D I a).card := by
  rw [exactSplitCandidateEvals_def, ← sum_map_finRange_eq_sum]
  simpa using (foldl_exactSplitCandidateEvals_bounds D I d (List.finRange p) 0 _).2

/-- Coarse root-level candidate evaluation bound in terms of $|I|$:
`exactSplitCandidateEvals D I d` is at most $p (|I| + 1)$. -/
theorem exactSplitCandidateEvals_le_mul_card_succ (I : Finset (Fin n)) (d : ℕ) :
    exactSplitCandidateEvals D I d ≤ p * (I.card + 1) := by
  refine (exactSplitCandidateEvals_le_sum_card_candidateIndices D I d).trans ?_
  calc ∑ a : Fin p, (candidateIndices D I a).card
      ≤ ∑ _a : Fin p, (I.card + 1) := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        rw [card_candidateIndices]
        exact Nat.add_le_add_right (numDistinctValues_le_card D I a) 1
    _ = p * (I.card + 1) := by simp

/-- Coarse dataset-level candidate evaluation bound: `exactSplitCandidateEvals D I d` is at most
$p (n + 1)$. -/
theorem exactSplitCandidateEvals_le_mul_succ (I : Finset (Fin n)) (d : ℕ) :
    exactSplitCandidateEvals D I d ≤ p * (n + 1) := by
  refine (exactSplitCandidateEvals_le_mul_card_succ D I d).trans ?_
  have hcard : I.card ≤ n := by simpa using Finset.card_le_univ I
  exact Nat.mul_le_mul_left p (Nat.add_le_add_right hcard 1)

/-! ### Structural Validity and Global Optimality of `BR` -/

private theorem exactTreeSearch_full_spec (d : ℕ) (I : Finset (Fin n)) :
    (exactTreeSearch D I d).2.depth = d ∧
      (exactTreeSearch D I d).1 = empiricalLoss D I (exactTreeSearch D I d).2 ∧
      (exactTreeSearch D I d).1 = optimalLoss D d I := by
  induction d generalizing I with
  | zero =>
    rw [exactTreeSearch_zero]
    refine ⟨cartTree_depth D I 0, ?_, (optimalLoss_zero D I).symm⟩
    rw [← cartLoss_def, cartLoss_zero]
  | succ d ih =>
    rw [exactTreeSearch]
    obtain ⟨hd, hl, _, hcand⟩ := foldl_splitSearchLoop_spec D I d
      (fun J ↦ exactTreeSearch D J d) (fun J ↦ ih J) (List.finRange p)
      (cartLoss D I (d + 1), cartTree D I (d + 1)) (cartTree_depth D I (d + 1))
      (cartLoss_def D I (d + 1))
    refine ⟨hd, hl, le_antisymm ?_ ?_⟩
    · obtain ⟨a, k, hk_mem, hk_eq⟩ := exists_root_split_eq_optimalLoss D I (Nat.succ_pos d)
      exact (hcand a (List.mem_finRange a) k hk_mem).trans hk_eq.le
    · rw [hl]
      exact optimalLoss_le_empiricalLoss D I hd

/-- The decision tree returned by `exactTreeSearch D I d` has exact depth $d$. -/
@[simp] theorem exactTreeSearch_depth (I : Finset (Fin n)) (d : ℕ) :
    (exactTreeSearch D I d).2.depth = d :=
  (exactTreeSearch_full_spec D d I).1

/-- The scalar objective value returned by `exactTreeSearch D I d` equals the empirical
misclassification loss of the returned tree on $I$. -/
theorem exactTreeSearch_fst_eq_empiricalLoss (I : Finset (Fin n)) (d : ℕ) :
    (exactTreeSearch D I d).1 = empiricalLoss D I (exactTreeSearch D I d).2 :=
  (exactTreeSearch_full_spec D d I).2.1

/-- Warm-started by `CART`, `exactTreeSearch D I d` returns a loss no greater than
`cartLoss D I d`. -/
theorem exactTreeSearch_fst_le_cartLoss (I : Finset (Fin n)) (d : ℕ) :
    (exactTreeSearch D I d).1 ≤ cartLoss D I d := by
  rw [(exactTreeSearch_full_spec D d I).2.2]
  exact optimalLoss_le_cartLoss D I d

/-- Fixed-feature optimality of `exactSplitSearch`: starting from any valid depth-$(d + 1)$ state
with objective at least $V_{d+1}(\mathcal{I}, a)$, searching `[candidateIndices D I a]` returns the
exact fixed-feature optimal loss $V_{d+1}(\mathcal{I}, a)$. -/
theorem exactSplitSearch_fst_eq_featureOptimalLoss (I : Finset (Fin n)) (a : Fin p) (d : ℕ)
    {state : ℕ × AxisAlignedTree (Fin p) ℝ Y} (hdepth : state.2.depth = d + 1)
    (hloss : state.1 = empiricalLoss D I state.2)
    (hge : featureOptimalLoss D (d + 1) I a ≤ state.1) :
    (exactSplitSearch D I a d state [candidateIndices D I a]).1 =
      featureOptimalLoss D (d + 1) I a := by
  rw [exactSplitSearch]
  refine le_antisymm ?_ ?_
  · obtain ⟨_, _, _, hcand⟩ := splitSearchLoop_spec D I d (fun J ↦ exactTreeSearch D J d)
      (fun J ↦ exactTreeSearch_full_spec D d J) a [candidateIndices D I a] state hdepth hloss
    obtain ⟨k, hk_mem, hk_eq⟩ := exists_mem_candidateIndices_eq_featureOptimalLoss D (d + 1) I a
    exact (hcand (candidateIndices D I a) List.mem_cons_self k hk_mem).trans hk_eq.le
  · exact splitSearchLoop_ge_of_forall_ge D I d (fun J ↦ exactTreeSearch D J d)
      (fun J ↦ (exactTreeSearch_full_spec D d J).2.2) a (featureOptimalLoss D (d + 1) I a)
      [candidateIndices D I a] state hge
      (fun K₀ hK₀ ↦ by
        rcases List.mem_cons.mp hK₀ with rfl | hnil
        · exact Finset.Subset.refl _
        · exact False.elim (List.not_mem_nil hnil))
      le_rfl

/-- Global optimality of the exact Branch-and-Reduce method (`BR`): for every dataset $D$, sample
subset $I \subseteq \mathrm{Fin}\,n$, and depth $d \in \mathbb{N}$, `exactTreeSearch D I d` returns
the globally minimum depth-$d$ misclassification loss $V_d(\mathcal{I})$ and a depth-$d$ tree
attaining $V_d(\mathcal{I})$. -/
theorem exactTreeSearch_global_optimum (I : Finset (Fin n)) (d : ℕ) :
    (exactTreeSearch D I d).1 = optimalLoss D d I ∧
      empiricalLoss D I (exactTreeSearch D I d).2 = optimalLoss D d I := by
  obtain ⟨_, hl, hopt⟩ := exactTreeSearch_full_spec D d I
  exact ⟨hopt, hl.symm.trans hopt⟩

@[simp] theorem exactTreeSearch_fst_eq_optimalLoss (I : Finset (Fin n)) (d : ℕ) :
    (exactTreeSearch D I d).1 = optimalLoss D d I :=
  (exactTreeSearch_global_optimum D I d).1

@[simp] theorem empiricalLoss_exactTreeSearch_eq_optimalLoss (I : Finset (Fin n)) (d : ℕ) :
    empiricalLoss D I (exactTreeSearch D I d).2 = optimalLoss D d I :=
  (exactTreeSearch_global_optimum D I d).2

/-- The tree returned by `exactTreeSearch D I d` achieves empirical misclassification loss less than
or equal to that of every depth-$d$ axis-aligned decision tree $T$. -/
theorem empiricalLoss_exactTreeSearch_le (I : Finset (Fin n)) (d : ℕ)
    {T : AxisAlignedTree (Fin p) ℝ Y} (hT : T.depth = d) :
    empiricalLoss D I (exactTreeSearch D I d).2 ≤ empiricalLoss D I T := by
  rw [empiricalLoss_exactTreeSearch_eq_optimalLoss]
  exact optimalLoss_le_empiricalLoss D I hT

end ExactBranchAndReduce

end Papers.arxiv_2609_38194
