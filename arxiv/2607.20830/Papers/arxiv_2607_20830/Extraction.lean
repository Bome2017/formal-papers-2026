module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patthadon Tantiameorn, Grittin Nuntasombat,
   Jittat Fakcharoenphol, "An Improved Linear Extractable Sketch Data Structure for Flow Count
   Statistics", arXiv:2607.20830, https://arxiv.org/abs/2607.20830, DOI:
   https://doi.org/10.1109/ICSEC67360.2025.11298010. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Finset.Pi
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2607_20830.Sketch

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Bucket Extraction Algorithm and Running-Time Analysis

Formalizes Algorithm 1 (`extractBucket`, `main.tex` Section 3) and the running-time analysis
(`main.tex` Section 4.3) of Patthadon Tantiameorn, Grittin Nuntasombat, and Jittat
Fakcharoenphol, *An Improved Linear Extractable Sketch Data Structure for Flow Count Statistics*
(`arXiv:2607.20830`):

- The finite candidate-matrix space `candidateMatrices P` and its exact cardinality `L ^ (k ^ 2)`.
- Algorithm 1 (`solveCandidate`, `verifyCandidate`, `extractBucket`): brute-force enumeration of
  full-rank candidate matrices, modular linear system solving, candidate verification, and
  completeness on pure buckets with full-rank coefficient matrix.
- Flow removal (`removeExtracted`) and strict support reduction for peeling extraction.
- Running-time operation bounds (`main.tex` Section 4.3): `O(d * k)` for `addFlow`,
  `O(k ^ 3 * L ^ (k ^ 2))` for `extractBucket`, `O(k ^ 3 * L ^ (k ^ 2) * N)` for `N` calls, and
  `N = O(m * d)` for fixed `(k, d)` under affected-bucket worklist peeling.
-/

public section

namespace Papers.arxiv_2607_20830

/-! ## Candidate Matrix Space (`main.tex` Section 3 & Algorithm 1) -/

/-- The finite set of all `k × k` matrices over `ZMod p` whose entries in row `r` lie in `P r`
(`main.tex` Algorithm 1, line 1). -/
def candidateMatrices {p k : ℕ} (P : Fin k → Finset (ZMod p)) :
    Finset (Matrix (Fin k) (Fin k) (ZMod p)) :=
  (Fintype.piFinset fun rc : Fin k × Fin k ↦ P rc.1).map
    ⟨fun f ↦ Matrix.of fun r t ↦ f (r, t), fun f g hfg ↦ by
      funext ⟨r, t⟩
      exact congrFun (congrFun hfg r) t⟩

/-- Membership characterization for `candidateMatrices P`. -/
theorem mem_candidateMatrices {p k : ℕ} (P : Fin k → Finset (ZMod p))
    (M : Matrix (Fin k) (Fin k) (ZMod p)) :
    M ∈ candidateMatrices P ↔ ∀ r t : Fin k, M r t ∈ P r := by
  simp only [candidateMatrices, Finset.mem_map, Fintype.mem_piFinset]
  constructor
  · rintro ⟨f, hf, rfl⟩ r t
    exact hf (r, t)
  · intro hM
    exact ⟨fun rc ↦ M rc.1 rc.2, fun rc ↦ hM rc.1 rc.2, by ext r t; rfl⟩

/-- Exact cardinality of `candidateMatrices P`: `∏ r, (P r).card ^ k`. -/
theorem card_candidateMatrices_eq_prod {p k : ℕ} (P : Fin k → Finset (ZMod p)) :
    (candidateMatrices P).card = ∏ r : Fin k, (P r).card ^ k := by
  rw [candidateMatrices, Finset.card_map, Fintype.card_piFinset, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  simp

/-- When every row coefficient set `P r` has size `L`, there are exactly `L ^ (k ^ 2)` candidate
matrices (`main.tex` Section 3 & Section 4.3). -/
theorem card_candidateMatrices {p k L : ℕ} (P : Fin k → Finset (ZMod p))
    (hcard : ∀ r : Fin k, (P r).card = L) :
    (candidateMatrices P).card = L ^ (k ^ 2) := by
  rw [card_candidateMatrices_eq_prod]
  simp only [hcard, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, sq]

/-- If every hash function `g r` takes values in `P r`, then `coeffMatrix g f` lies in
`candidateMatrices P`. -/
theorem coeffMatrix_mem_candidateMatrices {p k : ℕ}
    (P : Fin k → Finset (ZMod p)) (g : Fin k → ZMod p → ZMod p)
    (hg : ∀ r x, g r x ∈ P r) (f : Fin k → ZMod p) :
    FlowSketch.coeffMatrix g f ∈ candidateMatrices P :=
  (mem_candidateMatrices P _).mpr fun r t ↦ by
    rw [FlowSketch.coeffMatrix_apply]
    exact hg r (f t)

/-! ## Algorithm 1: `extractBucket` (`main.tex` lines 250–281) -/

/-- Solve the two linear systems `M *ᵥ c = b` and `M *ᵥ y = b'` modulo `p` for a candidate
matrix `M`, setting `f_t = some (y_t / c_t)` when `c_t ≠ 0` and `none` (`null`) otherwise
(`main.tex` Algorithm 1). -/
noncomputable def solveCandidate {p k : ℕ} [Fact p.Prime]
    (M : Matrix (Fin k) (Fin k) (ZMod p)) (b b' : Fin k → ZMod p) :
    Fin k → Option (ZMod p) × ZMod p :=
  let c := M⁻¹.mulVec b
  let y := M⁻¹.mulVec b'
  fun t ↦ (if c t ≠ 0 then some (y t / c t) else none, c t)

/-- Verification step of Algorithm 1: check `h_i(f_t) = j` for every non-null `f_t`. -/
def verifyCandidate {p d m k : ℕ} (h : Fin d → ZMod p → Fin m)
    (i : Fin d) (j : Fin m) (res : Fin k → Option (ZMod p) × ZMod p) : Bool :=
  (List.finRange k).all fun t ↦
    match (res t).1 with
    | some f => decide (h i f = j)
    | none => true

/-- Characterization of `verifyCandidate = true`. -/
theorem verifyCandidate_eq_true_iff {p d m k : ℕ} (h : Fin d → ZMod p → Fin m)
    (i : Fin d) (j : Fin m) (res : Fin k → Option (ZMod p) × ZMod p) :
    verifyCandidate h i j res = true ↔
      ∀ t : Fin k, ∀ f : ZMod p, (res t).1 = some f → h i f = j := by
  simp only [verifyCandidate, List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · intro hv t f hsome
    have ht := hv t
    rw [hsome] at ht
    exact of_decide_eq_true ht
  · intro hv t
    cases hres : (res t).1 with
    | none => rfl
    | some f => exact decide_eq_true (hv t f hres)

/-- Algorithm 1 (`extractBucket`): iterate over a list `Ms` of candidate matrices, skip
non-full-rank matrices (`M.det = 0`), solve `M *ᵥ c = b` and `M *ᵥ y = b'`, and return the
first candidate passing `verifyCandidate`, or `none` (`"fail"`) (`main.tex` Algorithm 1). -/
noncomputable def extractBucket {p d m k : ℕ} [Fact p.Prime]
    (h : Fin d → ZMod p → Fin m) (i : Fin d) (j : Fin m)
    (b b' : Fin k → ZMod p) :
    List (Matrix (Fin k) (Fin k) (ZMod p)) → Option (Fin k → Option (ZMod p) × ZMod p)
  | [] => none
  | M :: rest =>
    if M.det = 0 then
      extractBucket h i j b b' rest
    else
      let res := solveCandidate M b b'
      if verifyCandidate h i j res then some res else extractBucket h i j b b' rest

/-- Every output returned by `extractBucket` satisfies `verifyCandidate`. -/
theorem extractBucket_sound_verify {p d m k : ℕ} [Fact p.Prime]
    (h : Fin d → ZMod p → Fin m) (i : Fin d) (j : Fin m)
    (b b' : Fin k → ZMod p) (Ms : List (Matrix (Fin k) (Fin k) (ZMod p)))
    {res : Fin k → Option (ZMod p) × ZMod p}
    (hres : extractBucket h i j b b' Ms = some res) :
    verifyCandidate h i j res = true := by
  induction Ms with
  | nil => simp [extractBucket] at hres
  | cons M rest ih =>
    simp only [extractBucket] at hres
    split_ifs at hres with hdet hv
    · exact ih hres
    · cases hres
      exact hv
    · exact ih hres

/-- If `Ms` contains any full-rank matrix `M` whose solution passes `verifyCandidate`, then
`extractBucket` does not fail (returns `some _`). -/
theorem extractBucket_ne_none_of_mem {p d m k : ℕ} [Fact p.Prime]
    (h : Fin d → ZMod p → Fin m) (i : Fin d) (j : Fin m)
    (b b' : Fin k → ZMod p) (Ms : List (Matrix (Fin k) (Fin k) (ZMod p)))
    {M : Matrix (Fin k) (Fin k) (ZMod p)} (hmem : M ∈ Ms)
    (hdet : M.det ≠ 0) (hv : verifyCandidate h i j (solveCandidate M b b') = true) :
    extractBucket h i j b b' Ms ≠ none := by
  induction Ms with
  | nil => simp at hmem
  | cons M' rest ih =>
    simp only [extractBucket]
    rcases List.mem_cons.mp hmem with rfl | hrest
    · simp [hdet, hv]
    · split_ifs
      · exact ih hrest
      · simp
      · exact ih hrest

/-- On a pure bucket `(i, j)` whose active flows are covered by an injective `f : Fin k → ZMod p`
with full-rank `M = coeffMatrix g f`, `solveCandidate M b b'` recovers the exact `(f_t, c_t)`
pairs (with `none` for zero-counter slots) and passes `verifyCandidate`. -/
theorem solveCandidate_true_matrix {p d m k : ℕ} [Fact p.Prime]
    (h : Fin d → ZMod p → Fin m) (g : Fin k → ZMod p → ZMod p)
    (cnt : ZMod p →₀ ZMod p) (i : Fin d) (j : Fin m) (f : Fin k → ZMod p)
    (hinj : Function.Injective f)
    (hcover : FlowSketch.bucketFlows h cnt i j ⊆ Finset.image f Finset.univ)
    (hfull : (FlowSketch.coeffMatrix g f).rank = k) :
    let b := (FlowSketch.ofCounts h g cnt).counter i j
    let b' := (FlowSketch.ofCounts h g cnt).idSum i j
    let c : Fin k → ZMod p := fun t ↦ if h i (f t) = j then cnt (f t) else 0
    let res := solveCandidate (FlowSketch.coeffMatrix g f) b b'
    (∀ t : Fin k, res t = (if c t ≠ 0 then some (f t) else none, c t)) ∧
    verifyCandidate h i j res = true := by
  intro b b' c res
  have ⟨hc_sol, hy_sol, hrec⟩ :=
    FlowSketch.bucket_linear_systems_recovery h g cnt i j f hinj hcover hfull
  have hres_eq : ∀ t : Fin k, res t = (if c t ≠ 0 then some (f t) else none, c t) := by
    intro t
    dsimp only [res, solveCandidate, b, b']
    rw [hc_sol, hy_sol]
    refine Prod.ext ?_ rfl
    change (if c t ≠ 0 then some ((c t * f t) / c t) else none) =
      if c t ≠ 0 then some (f t) else none
    by_cases hct : c t = 0
    · simp [hct]
    · simp [hct, mul_div_cancel_left₀ (f t) hct]
  refine ⟨hres_eq, (verifyCandidate_eq_true_iff h i j res).mpr ?_⟩
  intro t x hx
  rw [hres_eq t] at hx
  dsimp only at hx
  split_ifs at hx with hct
  · cases hx
    exact (hrec t hct).2

/-- Completeness of Algorithm 1 (`extractBucket`): when `Ms` enumerates `candidateMatrices P`,
`g r` maps into `P r`, and bucket `(i, j)` is pure with full-rank coefficient matrix,
`extractBucket` succeeds (does not return `none`). -/
theorem extractBucket_complete_pure {p d m k : ℕ} [Fact p.Prime]
    (P : Fin k → Finset (ZMod p))
    (h : Fin d → ZMod p → Fin m) (g : Fin k → ZMod p → ZMod p)
    (hg : ∀ r x, g r x ∈ P r)
    (cnt : ZMod p →₀ ZMod p) (i : Fin d) (j : Fin m) (f : Fin k → ZMod p)
    (hinj : Function.Injective f)
    (hcover : FlowSketch.bucketFlows h cnt i j ⊆ Finset.image f Finset.univ)
    (hfull : (FlowSketch.coeffMatrix g f).rank = k)
    (Ms : List (Matrix (Fin k) (Fin k) (ZMod p)))
    (hMs : ∀ M ∈ candidateMatrices P, M ∈ Ms) :
    extractBucket h i j
      ((FlowSketch.ofCounts h g cnt).counter i j)
      ((FlowSketch.ofCounts h g cnt).idSum i j) Ms ≠ none := by
  have hmem : FlowSketch.coeffMatrix g f ∈ Ms :=
    hMs _ (coeffMatrix_mem_candidateMatrices P g hg f)
  have hdet : (FlowSketch.coeffMatrix g f).det ≠ 0 :=
    (FlowSketch.fullRank_iff_det_ne_zero _).mp hfull
  have ⟨_, hv⟩ := solveCandidate_true_matrix h g cnt i j f hinj hcover hfull
  exact extractBucket_ne_none_of_mem h i j _ _ Ms hmem hdet hv

/-! ## Removing Extracted Flows and Peeling Progress (`main.tex` Section 3) -/

/-- Remove all non-null `(f_t, c_t)` entries returned by `extractBucket` from sketch `S` via
`addFlow(S, f_t, -c_t)` (`main.tex` Section 3). -/
def removeExtracted {p d m k : ℕ}
    (h : Fin d → ZMod p → Fin m) (g : Fin k → ZMod p → ZMod p)
    (S : FlowSketch p d m k) (res : Fin k → Option (ZMod p) × ZMod p) :
    FlowSketch p d m k :=
  (List.finRange k).foldl
    (fun acc t ↦
      match res t with
      | (some f, c) => FlowSketch.addFlow h g acc f (-c)
      | (none, _) => acc)
    S

private theorem foldl_removeExtracted_ofCounts {p d m k : ℕ}
    (h : Fin d → ZMod p → Fin m) (g : Fin k → ZMod p → ZMod p)
    (res : Fin k → Option (ZMod p) × ZMod p) (l : List (Fin k))
    (cnt : ZMod p →₀ ZMod p) :
    l.foldl
        (fun acc t ↦
          match res t with
          | (some f, c) => FlowSketch.addFlow h g acc f (-c)
          | (none, _) => acc)
        (FlowSketch.ofCounts h g cnt) =
      FlowSketch.ofCounts h g
        (cnt - (l.map fun t ↦
          match res t with
          | (some f, c) => Finsupp.single f c
          | (none, _) => 0).sum) := by
  induction l generalizing cnt with
  | nil => simp
  | cons t rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    cases hrt : res t with
    | mk opt c =>
      cases opt with
      | none =>
        simpa [hrt] using ih cnt
      | some f =>
        simp only [FlowSketch.addFlow_ofCounts]
        rw [ih]
        congr 1
        ext x
        simp [sub_eq_add_neg, add_assoc, add_comm]

/-- Count map obtained by deleting all flows in bucket `(i, j)`. -/
noncomputable def peelCounts {p d m : ℕ} (h : Fin d → ZMod p → Fin m)
    (cnt : ZMod p →₀ ZMod p) (i : Fin d) (j : Fin m) : ZMod p →₀ ZMod p :=
  cnt.filter fun f ↦ h i f ≠ j

/-- Removing the exact extracted flows of a pure bucket `(i, j)` updates `ofCounts h g cnt` to
`ofCounts h g (peelCounts h cnt i j)`, zeroing out bucket `(i, j)` and strictly reducing the
remaining active-flow support whenever the bucket was nonempty. -/
theorem removeExtracted_true_peel {p d m k : ℕ} [Fact p.Prime]
    (h : Fin d → ZMod p → Fin m) (g : Fin k → ZMod p → ZMod p)
    (cnt : ZMod p →₀ ZMod p) (i : Fin d) (j : Fin m) (f : Fin k → ZMod p)
    (hinj : Function.Injective f)
    (hcover : FlowSketch.bucketFlows h cnt i j ⊆ Finset.image f Finset.univ)
    (hfull : (FlowSketch.coeffMatrix g f).rank = k) :
    let res := solveCandidate (FlowSketch.coeffMatrix g f)
      ((FlowSketch.ofCounts h g cnt).counter i j)
      ((FlowSketch.ofCounts h g cnt).idSum i j)
    removeExtracted h g (FlowSketch.ofCounts h g cnt) res =
      FlowSketch.ofCounts h g (peelCounts h cnt i j) ∧
    (FlowSketch.ofCounts h g (peelCounts h cnt i j)).counter i j = 0 ∧
    (FlowSketch.ofCounts h g (peelCounts h cnt i j)).idSum i j = 0 ∧
    ((FlowSketch.bucketFlows h cnt i j).Nonempty →
      (peelCounts h cnt i j).support.card < cnt.support.card) := by
  intro res
  have ⟨hres_eq, _⟩ := solveCandidate_true_matrix h g cnt i j f hinj hcover hfull
  have hpeel : removeExtracted h g (FlowSketch.ofCounts h g cnt) res =
      FlowSketch.ofCounts h g (peelCounts h cnt i j) := by
    rw [removeExtracted, foldl_removeExtracted_ofCounts]
    congr 1
    ext x
    simp only [Finsupp.coe_sub, Pi.sub_apply, peelCounts, Finsupp.filter_apply]
    have hsum :
        (((List.finRange k).map fun t ↦
          (match res t with
          | (some f', c') => Finsupp.single f' c'
          | (none, _) => (0 : ZMod p →₀ ZMod p))).sum) x =
        ∑ t : Fin k, if h i (f t) = j ∧ f t = x then cnt (f t) else 0 := by
      have hlist :
          ((List.finRange k).map fun t ↦
            (match res t with
            | (some f', c') => Finsupp.single f' c'
            | (none, _) => (0 : ZMod p →₀ ZMod p))).sum =
          ∑ t : Fin k, match res t with
            | (some f', c') => Finsupp.single f' c'
            | (none, _) => (0 : ZMod p →₀ ZMod p) := by
        rw [← Fin.sum_univ_def]
      rw [hlist, Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      dsimp only [res]
      rw [hres_eq t]
      dsimp only
      by_cases hct : (if h i (f t) = j then cnt (f t) else 0) = 0
      · simp only [hct, ne_eq, not_true_eq_false, ↓reduceIte, Finsupp.coe_zero, Pi.zero_apply]
        split_ifs with hcond
        · simpa [hcond.1] using hct.symm
        · rfl
      · simp only [hct, ne_eq, not_false_eq_true, ↓reduceIte, Finsupp.single_apply]
        by_cases hhj : h i (f t) = j
        · simp [hhj]
        · exact (hct (by simp [hhj])).elim
    rw [hsum]
    by_cases hxj : h i x = j
    · simp only [hxj, ne_eq, not_true_eq_false, ↓reduceIte]
      by_cases hcx : cnt x = 0
      · have h0 : ∑ t : Fin k, (if h i (f t) = j ∧ f t = x then cnt (f t) else 0) = 0 := by
          refine Finset.sum_eq_zero fun t _ ↦ ?_
          split_ifs with hcond
          · rw [hcond.2, hcx]
          · rfl
        rw [hcx, h0, sub_zero]
      · have hxmem : x ∈ FlowSketch.bucketFlows h cnt i j :=
          (FlowSketch.mem_bucketFlows h cnt i j x).mpr
            ⟨Finsupp.mem_support_iff.mpr hcx, hxj⟩
        obtain ⟨t₀, _, ht₀⟩ := Finset.mem_image.mp (hcover hxmem)
        have hsing :
            ∑ t : Fin k, (if h i (f t) = j ∧ f t = x then cnt (f t) else 0) = cnt x := by
          rw [Finset.sum_eq_single t₀]
          · simp [ht₀, hxj]
          · intro t _ hne
            split_ifs with hcond
            · exact (hne (hinj (hcond.2.trans ht₀.symm))).elim
            · rfl
          · intro hnot; exact (hnot (Finset.mem_univ t₀)).elim
        rw [hsing, sub_self]
    · simp only [hxj, ne_eq, not_false_eq_true, ↓reduceIte]
      have h0 : ∑ t : Fin k, (if h i (f t) = j ∧ f t = x then cnt (f t) else 0) = 0 := by
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        split_ifs with hcond
        · exact (hxj (hcond.2 ▸ hcond.1)).elim
        · rfl
      rw [h0, sub_zero]
  refine ⟨hpeel, ?_, ?_, ?_⟩
  · funext r
    rw [FlowSketch.ofCounts_counter_apply, Finsupp.sum]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    simp only [peelCounts, Finsupp.support_filter, Finset.mem_filter] at hx
    simp [hx.2]
  · funext r
    rw [FlowSketch.ofCounts_idSum_apply, Finsupp.sum]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    simp only [peelCounts, Finsupp.support_filter, Finset.mem_filter] at hx
    simp [hx.2]
  · rintro ⟨x, hx⟩
    have hx' := (FlowSketch.mem_bucketFlows h cnt i j x).mp hx
    have hsub : (peelCounts h cnt i j).support ⊂ cnt.support := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨x, hx'.1, ?_⟩
        simp only [peelCounts, Finsupp.support_filter, Finset.mem_filter, not_and, not_not]
        intro _
        exact hx'.2
      · intro y hy
        simp only [peelCounts, Finsupp.support_filter, Finset.mem_filter] at hy
        exact hy.1
    exact Finset.card_lt_card hsub

/-! ## Section 4.3: Running-Time Analysis (`main.tex` lines 352–373) -/

/-- Exact arithmetic/hash operation count for `addFlow(S, f, c)`: for each of the `d` arrays
and `k` slots, updates both the counter and the ID sum (`main.tex` Section 4.3). -/
def addFlowOps (d k : ℕ) : ℕ := 2 * d * k

/-- `addFlow` runs in `O(d * k)` operations (`main.tex` Section 4.3). -/
theorem addFlowOps_isBigO :
    (fun x : ℕ × ℕ ↦ (addFlowOps x.1 x.2 : ℝ)) =O[(⊤ : Filter (ℕ × ℕ))]
      fun x : ℕ × ℕ ↦ ((x.1 * x.2 : ℕ) : ℝ) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2, Filter.Eventually.of_forall fun ⟨d, k⟩ ↦ ?_⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Nat.abs_cast, Nat.abs_cast]
  unfold addFlowOps
  push_cast
  linarith

/-- Gauss–Jordan rank test and matrix inversion cost on a `k × k` augmented matrix `[M | I]`
modulo `p`: for each of `k` pivot columns, `k` pivot-search checks, `2k` row-scaling
operations, and `k * 2k` elimination operations. -/
def gaussElimOps (k : ℕ) : ℕ := k * (k + 2 * k + 2 * k * k)

/-- Per-candidate-matrix operation count in `extractBucket`: Gauss–Jordan inversion (`O(k^3)`),
two `k × k` matrix-vector products (`2 * (2 * k^2)` ops), and `k` flow divisions plus `k`
hash checks (`2 * k` ops) (`main.tex` Section 4.3). -/
def perMatrixOps (k : ℕ) : ℕ := gaussElimOps k + 4 * k ^ 2 + 2 * k

/-- Worst-case operation count of `extractBucket` enumerating all `L ^ (k ^ 2)` candidate
matrices (`main.tex` Section 4.3). -/
def extractBucketOps (k L : ℕ) : ℕ := L ^ (k ^ 2) * perMatrixOps k

/-- Worst-case operation count of `N` calls to `extractBucket` (`main.tex` Section 4.3). -/
def totalExtractOps (k L N : ℕ) : ℕ := N * extractBucketOps k L

/-- Exact cubic bound on `perMatrixOps k` for `1 ≤ k`: `perMatrixOps k ≤ 11 * k ^ 3`. -/
theorem perMatrixOps_le {k : ℕ} (hk : 1 ≤ k) : perMatrixOps k ≤ 11 * k ^ 3 := by
  have hk2 : k ≤ k ^ 2 := by nlinarith
  have hk3 : k ^ 2 ≤ k ^ 3 := by nlinarith
  have hk13 : k ≤ k ^ 3 := hk2.trans hk3
  unfold perMatrixOps gaussElimOps
  nlinarith

/-- Worst-case `extractBucket` cost is bounded by `11 * k ^ 3 * L ^ (k ^ 2)` for `1 ≤ k`
(`main.tex` Section 4.3). -/
theorem extractBucketOps_le {k L : ℕ} (hk : 1 ≤ k) :
    extractBucketOps k L ≤ 11 * k ^ 3 * L ^ (k ^ 2) := by
  unfold extractBucketOps
  calc
    L ^ (k ^ 2) * perMatrixOps k ≤ L ^ (k ^ 2) * (11 * k ^ 3) :=
      Nat.mul_le_mul_left _ (perMatrixOps_le hk)
    _ = 11 * k ^ 3 * L ^ (k ^ 2) := by ring

/-- `extractBucket` runs in `O(k ^ 3 * L ^ (k ^ 2))` time (`main.tex` Section 4.3). -/
theorem extractBucketOps_isBigO :
    (fun x : {p : ℕ × ℕ // 1 ≤ p.1} ↦ (extractBucketOps x.1.1 x.1.2 : ℝ))
      =O[(⊤ : Filter {p : ℕ × ℕ // 1 ≤ p.1})]
      fun x : {p : ℕ × ℕ // 1 ≤ p.1} ↦ ((x.1.1 ^ 3 * x.1.2 ^ (x.1.1 ^ 2) : ℕ) : ℝ) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨11, Filter.Eventually.of_forall fun ⟨⟨k, L⟩, hk⟩ ↦ ?_⟩
  simp only [Real.norm_eq_abs, Nat.abs_cast]
  have hle : (extractBucketOps k L : ℝ) ≤ (11 * k ^ 3 * L ^ (k ^ 2) : ℕ) :=
    Nat.cast_le.mpr (extractBucketOps_le hk)
  push_cast at hle ⊢
  linarith

/-- Total running time for `N` calls to `extractBucket` is bounded by
`11 * k ^ 3 * L ^ (k ^ 2) * N` for `1 ≤ k` (`main.tex` Section 4.3). -/
theorem totalExtractOps_le {k L N : ℕ} (hk : 1 ≤ k) :
    totalExtractOps k L N ≤ 11 * k ^ 3 * L ^ (k ^ 2) * N := by
  unfold totalExtractOps
  calc
    N * extractBucketOps k L ≤ N * (11 * k ^ 3 * L ^ (k ^ 2)) :=
      Nat.mul_le_mul_left _ (extractBucketOps_le hk)
    _ = 11 * k ^ 3 * L ^ (k ^ 2) * N := by ring

/-- Total running time for `N` calls to `extractBucket` is `O(k ^ 3 * L ^ (k ^ 2) * N)`
(`main.tex` Section 4.3). -/
theorem totalExtractOps_isBigO :
    (fun x : {p : ℕ × ℕ × ℕ // 1 ≤ p.1} ↦ (totalExtractOps x.1.1 x.1.2.1 x.1.2.2 : ℝ))
      =O[(⊤ : Filter {p : ℕ × ℕ × ℕ // 1 ≤ p.1})]
    fun x : {p : ℕ × ℕ × ℕ // 1 ≤ p.1} ↦
      ((x.1.1 ^ 3 * x.1.2.1 ^ (x.1.1 ^ 2) * x.1.2.2 : ℕ) : ℝ) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨11, Filter.Eventually.of_forall fun ⟨⟨k, L, N⟩, hk⟩ ↦ ?_⟩
  simp only [Real.norm_eq_abs, Nat.abs_cast]
  have hle : (totalExtractOps k L N : ℝ) ≤ (11 * k ^ 3 * L ^ (k ^ 2) * N : ℕ) :=
    Nat.cast_le.mpr (totalExtractOps_le hk)
  push_cast at hle ⊢
  linarith

/-- State of the affected-bucket worklist decoding scheduler (`main.tex` Section 4.3):
tracks the current worklist size `queued`, total calls `calls` made to `extractBucket`,
and number of successful bucket extractions `extracted`. -/
@[ext]
structure WorklistState where
  /-- Number of buckets currently queued for `extractBucket`. -/
  queued : ℕ
  /-- Cumulative calls made to `extractBucket`. -/
  calls : ℕ
  /-- Cumulative successful bucket extractions. -/
  extracted : ℕ

/-- One step of the worklist decoding scheduler: pop one queued bucket, call `extractBucket`,
and on success extract `r ≤ k` flows, each enqueuing at most `d` affected buckets. -/
inductive WorklistStep (d k : ℕ) : WorklistState → WorklistState → Prop
  | fail (q c e : ℕ) :
      WorklistStep d k ⟨q + 1, c, e⟩ ⟨q, c + 1, e⟩
  | succeed (q c e r added : ℕ) (hr : r ≤ k) (hadd : added ≤ r * d) :
      WorklistStep d k ⟨q + 1, c, e⟩ ⟨q + added, c + 1, e + 1⟩

/-- Worklist invariant: starting from `m * d` initially queued buckets, at any reachable state
`s` with `s.extracted ≤ m * d`, the cumulative number of `extractBucket` calls plus remaining
queued buckets is bounded by `m * d + s.extracted * (k * d) ≤ (1 + k * d) * (m * d)`.
For fixed constants `k, d`, this yields `N = O(m * d)` (`main.tex` Section 4.3). -/
theorem worklist_calls_bound {d k m : ℕ} {s : WorklistState}
    (hreach : Relation.ReflTransGen (WorklistStep d k) ⟨m * d, 0, 0⟩ s) :
    s.calls + s.queued ≤ m * d + s.extracted * (k * d) := by
  induction hreach with
  | refl => simp
  | tail _ hstep ih =>
    cases hstep with
    | fail q c e =>
      dsimp only at ih ⊢
      omega
    | succeed q c e r added hr hadd =>
      dsimp only at ih ⊢
      have hmul : r * d ≤ k * d := Nat.mul_le_mul_right d hr
      have hadded : added ≤ k * d := hadd.trans hmul
      have : (e + 1) * (k * d) = e * (k * d) + k * d := by ring
      omega

/-- Corollary: if at most `m * d` buckets are ever successfully extracted (each bucket is
extracted at most once), the total number of `extractBucket` calls `N` satisfies
`N ≤ (1 + k * d) * (m * d)`. -/
theorem worklist_calls_le_linear_md {d k m : ℕ} {s : WorklistState}
    (hreach : Relation.ReflTransGen (WorklistStep d k) ⟨m * d, 0, 0⟩ s)
    (hext : s.extracted ≤ m * d) :
    s.calls ≤ (1 + k * d) * (m * d) := by
  have hinv := worklist_calls_bound hreach
  have hmul : s.extracted * (k * d) ≤ (m * d) * (k * d) :=
    Nat.mul_le_mul_right (k * d) hext
  nlinarith

end Papers.arxiv_2607_20830

end
