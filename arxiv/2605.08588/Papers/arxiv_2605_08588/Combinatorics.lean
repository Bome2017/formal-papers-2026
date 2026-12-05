module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shyan Akmal, Nick Fischer, "Node-Weighted
   Triangles: Faster and Simpler", arXiv:2605.08588, https://arxiv.org/abs/2605.08588. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_08588.Defs
public import Mathlib.Data.List.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinatorial Foundations of Akmal–Fischer Node-Weighted Triangle Detection

Pure mathematical and combinatorial proofs underlying *Node-Weighted Triangles: Faster and
Simpler* (`arXiv:2605.08588`), valid over any additive commutative group `W` (covering both integer
weights `ℤ` and real weights `ℝ`):

1. **Lemma 1 (`lem:one-weight-fix`, `main.tex:405-412`)**: Filtering `(y, z) ∈ Y × Z` by
   `w + wt y + wt z = t` reduces node-weighted triangle detection and counting on a tripartite
   graph with uniform weight `w` on `X` to unweighted triangle detection/counting and to 0-1 matrix
   multiplication.
2. **Greedy frequency partition (`main.tex:427, 438-441, 457`)**: Exact properties of the greedy
   grouping of weights of frequency `≤ f` into parts of total frequency `≤ 2f`, including the
   exact part-count bound `|P| * f ≤ ∑ f(w')`.
3. **Theorem 1 (`thm:exact`, `main.tex:334-337, 416-478`)**: Correctness of the weight-frequency
   decomposition, disjointness bound `∑_{P ∈ P_w} |Z_P| ≤ n`, exact `O(MM(n))` runtime bound
   under Assumption 2 (`IsMMMonotone`), and Footnote 1's unconditional bound
   `O(n^2 + ∑_i MM(n_i))` with `∑_i n_i^2 ≤ 4 n^2`.
4. **Corollary (`Min-NWT`, `main.tex:350-353`)**: Exact bit-by-bit floor-scaling reduction
   ([VW2013, Theorem 3.3]) from `Minimum Node-Weighted Triangle` to `1 + 3 (⌊log₂(2W)⌋ + 1)`
   target-sum `NWT` queries.
-/

public section

namespace Papers.arxiv_2605_08588

open Finset

/-! ### 1. Lemma 1 (`lem:one-weight-fix`): Uniform-Weight Part Reduction -/

/-- **Lemma 1 (`lem:one-weight-fix`, `main.tex:405-412`) — Decision Equivalence**:
If every vertex in `X` has weight `w`, then target-`t` triangles in `H` are in exact
correspondence with unweighted triangles in `H.filterYZ w wtY wtZ t`. -/
theorem TripartiteGraph.hasTargetTriangle_iff_filterYZ {X Y Z W : Type*} [AddCommMonoid W]
    (H : TripartiteGraph X Y Z) (wtX : X → W) (wtY : Y → W) (wtZ : Z → W)
    (w t : W) (hX : ∀ x : X, wtX x = w) :
    H.HasTargetTriangle wtX wtY wtZ t ↔ (H.filterYZ w wtY wtZ t).HasTriangle := by
  constructor
  · rintro ⟨x, y, z, hxy, hyz, hxz, hsum⟩
    exact ⟨x, y, z, hxy, ⟨hyz, by rwa [← hX x]⟩, hxz⟩
  · rintro ⟨x, y, z, hxy, ⟨hyz, hsum⟩, hxz⟩
    exact ⟨x, y, z, hxy, hyz, hxz, by rwa [hX x]⟩

/-- Zero-weight specialization of Lemma 1 (`lem:one-weight-fix`). -/
theorem TripartiteGraph.hasZeroTriangle_iff_filterYZ {X Y Z W : Type*} [AddCommMonoid W]
    (H : TripartiteGraph X Y Z) (wtX : X → W) (wtY : Y → W) (wtZ : Z → W)
    (w : W) (hX : ∀ x : X, wtX x = w) :
    H.HasZeroTriangle wtX wtY wtZ ↔ (H.filterYZ w wtY wtZ 0).HasTriangle :=
  H.hasTargetTriangle_iff_filterYZ wtX wtY wtZ w 0 hX

/-- **Lemma 1 — Counting Equivalence** (Section 4, "Counting Weighted Triangles"):
If every vertex in `X` has weight `w`, the number of target-`t` triangles in `H` equals the number
of unweighted triangles in `H.filterYZ w wtY wtZ t`. -/
theorem TripartiteGraph.targetTriangleCount_eq_filterYZ {X Y Z W : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [AddCommMonoid W]
    (H : TripartiteGraph X Y Z) (wtX : X → W) (wtY : Y → W) (wtZ : Z → W)
    (w t : W) (hX : ∀ x : X, wtX x = w) :
    H.targetTriangleCount wtX wtY wtZ t = (H.filterYZ w wtY wtZ t).triangleCount := by
  classical
  rw [TripartiteGraph.targetTriangleCount_eq_card, TripartiteGraph.triangleCount_eq_card]
  congr 1
  ext ⟨x, y, z⟩
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, TripartiteGraph.filterYZ_adjXY,
    TripartiteGraph.filterYZ_adjYZ, TripartiteGraph.filterYZ_adjXZ, hX x]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, ⟨h2, h4⟩, h3⟩,
    fun ⟨h1, ⟨h2, h4⟩, h3⟩ => ⟨h1, h2, h3, h4⟩⟩

/-- Biadjacency 0-1 matrix of a bipartite relation on `Fin a × Fin b`. -/
@[expose] noncomputable def biadjMatrix {a b : ℕ} (R : Fin a → Fin b → Prop) :
    Matrix (Fin a) (Fin b) ℕ :=
  Matrix.of fun i j => let _ := Classical.dec (R i j); if R i j then 1 else 0

/-- Entry `(i, k)` of the product of the `X`-`Y` and `Y`-`Z` biadjacency matrices counts common
middle neighbors `y ∈ Fin b`. -/
theorem biadjMatrix_mul_apply {a b c : ℕ} (H : TripartiteGraph (Fin a) (Fin b) (Fin c))
    (i : Fin a) (k : Fin c)
    [DecidablePred fun j : Fin b => H.adjXY i j ∧ H.adjYZ j k] :
    (biadjMatrix H.adjXY * biadjMatrix H.adjYZ) i k =
      (Finset.univ.filter fun j : Fin b => H.adjXY i j ∧ H.adjYZ j k).card := by
  classical
  rw [Finset.filter_congr_decidable]
  simp only [Matrix.mul_apply, biadjMatrix, Matrix.of_apply, Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h1 : H.adjXY i j <;> by_cases h2 : H.adjYZ j k <;> simp [h1, h2]

/-- Standard matrix-multiplication characterization of unweighted tripartite triangle detection
([IR1978, Section 5.3], `main.tex:380`). -/
theorem TripartiteGraph.hasTriangle_iff_matrixMul {a b c : ℕ}
    (H : TripartiteGraph (Fin a) (Fin b) (Fin c)) :
    H.HasTriangle ↔
      ∃ (i : Fin a) (k : Fin c),
        (biadjMatrix H.adjXY * biadjMatrix H.adjYZ) i k ≠ 0 ∧ H.adjXZ i k := by
  classical
  constructor
  · rintro ⟨i, j, k, hxy, hyz, hxz⟩
    refine ⟨i, k, ?_, hxz⟩
    rw [biadjMatrix_mul_apply]
    exact Finset.card_ne_zero.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxy, hyz⟩⟩
  · rintro ⟨i, k, hne, hxz⟩
    rw [biadjMatrix_mul_apply] at hne
    obtain ⟨j, hj⟩ := Finset.card_ne_zero.mp hne
    obtain ⟨_, hxy, hyz⟩ := Finset.mem_filter.mp hj
    exact ⟨i, j, k, hxy, hyz, hxz⟩

/-- Standard matrix-multiplication formula for unweighted tripartite triangle counting
(Section 4, `main.tex:507`). -/
theorem TripartiteGraph.triangleCount_eq_matrixMul {a b c : ℕ}
    (H : TripartiteGraph (Fin a) (Fin b) (Fin c)) :
    H.triangleCount =
      ∑ i : Fin a, ∑ k : Fin c,
        let _ := Classical.dec (H.adjXZ i k)
        if H.adjXZ i k then (biadjMatrix H.adjXY * biadjMatrix H.adjYZ) i k else 0 := by
  classical
  rw [TripartiteGraph.triangleCount_eq_card]
  have h1 :
      ((Finset.univ : Finset (Fin a × Fin b × Fin c)).filter fun p =>
        H.adjXY p.1 p.2.1 ∧ H.adjYZ p.2.1 p.2.2 ∧ H.adjXZ p.1 p.2.2).card =
      ∑ i : Fin a, ∑ k : Fin c, ∑ j : Fin b,
        if H.adjXY i j ∧ H.adjYZ j k ∧ H.adjXZ i k then 1 else 0 := by
    rw [Finset.card_filter]
    have hprod : (Finset.univ : Finset (Fin a × Fin b × Fin c)) =
        Finset.univ ×ˢ (Finset.univ ×ˢ Finset.univ) := by
      ext ⟨i, j, k⟩; simp
    rw [hprod, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_product, Finset.sum_comm]
  rw [h1]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [biadjMatrix_mul_apply, Finset.card_filter]
  by_cases hxz : H.adjXZ i k <;> simp [hxz]

/-! ### 2. Greedy Partition of Frequencies (`main.tex:427, 438-441, 457`) -/

/-- Total weight (sum of frequencies) of a list of `(key, freq)` pairs. -/
@[expose] def pairFreqSum {α : Type*} (xs : List (α × ℕ)) : ℕ :=
  (xs.map Prod.snd).sum

@[simp]
theorem pairFreqSum_nil {α : Type*} : pairFreqSum ([] : List (α × ℕ)) = 0 := rfl

@[simp]
theorem pairFreqSum_cons {α : Type*} (p : α × ℕ) (xs : List (α × ℕ)) :
    pairFreqSum (p :: xs) = p.2 + pairFreqSum xs := rfl

@[simp]
theorem pairFreqSum_append {α : Type*} (xs ys : List (α × ℕ)) :
    pairFreqSum (xs ++ ys) = pairFreqSum xs + pairFreqSum ys := by
  simp [pairFreqSum]

theorem pairFreqSum_map_pair {α : Type*} (f : α → ℕ) (xs : List α) :
    pairFreqSum (xs.map fun x => (x, f x)) = (xs.map f).sum := by
  unfold pairFreqSum
  rw [List.map_map]
  rfl

/-- Helper for the greedy partition scan (`main.tex:438-440`):
accumulates `cur` while `curSum + p.2 ≤ 2 * f`, and closes `cur` as soon as adding the next
element would exceed `2 * f`. -/
def greedyPartitionGo {α : Type*} (f : ℕ) (cur : List (α × ℕ)) (curSum : ℕ) :
    List (α × ℕ) → List (List (α × ℕ))
  | [] => if cur.isEmpty then [] else [cur]
  | p :: rest =>
    if curSum + p.2 ≤ 2 * f then
      greedyPartitionGo f (cur ++ [p]) (curSum + p.2) rest
    else if cur.isEmpty then
      greedyPartitionGo f [p] p.2 rest
    else
      cur :: greedyPartitionGo f [p] p.2 rest

/-- Greedy partition of `W'` into parts `P` with `∑_{w' ∈ P} f(w') ≤ 2 * f` (`main.tex:427`). -/
def greedyPartition {α : Type*} (f : ℕ) (xs : List (α × ℕ)) : List (List (α × ℕ)) :=
  greedyPartitionGo f [] 0 xs

private theorem greedyPartitionGo_flatten {α : Type*} (f : ℕ)
    (cur : List (α × ℕ)) (curSum : ℕ) (rest : List (α × ℕ)) :
    (greedyPartitionGo f cur curSum rest).flatten = cur ++ rest := by
  induction rest generalizing cur curSum with
  | nil =>
    unfold greedyPartitionGo
    cases cur <;> simp
  | cons p rest ih =>
    unfold greedyPartitionGo
    split_ifs with h1 h2
    · rw [ih, List.append_assoc, List.singleton_append]
    · cases cur with
      | nil => simpa using ih [p] p.2
      | cons _ _ => simp at h2
    · simp [ih]

/-- The greedy partition is an exact ordered partition of its input list. -/
theorem greedyPartition_flatten {α : Type*} (f : ℕ) (xs : List (α × ℕ)) :
    (greedyPartition f xs).flatten = xs := by
  simpa [greedyPartition] using greedyPartitionGo_flatten f [] 0 xs

private theorem greedyPartitionGo_props {α : Type*} (f : ℕ)
    (cur : List (α × ℕ)) (curSum : ℕ) (rest : List (α × ℕ))
    (hsum : curSum = pairFreqSum cur)
    (hcur_le : curSum ≤ 2 * f)
    (hrest : ∀ p ∈ rest, 1 ≤ p.2 ∧ p.2 ≤ f) :
    (∀ P ∈ greedyPartitionGo f cur curSum rest, P ≠ [] ∧ pairFreqSum P ≤ 2 * f) ∧
    (∀ i : ℕ, (hi : i + 1 < (greedyPartitionGo f cur curSum rest).length) →
      f < pairFreqSum ((greedyPartitionGo f cur curSum rest)[i]'(by omega)) ∧
      2 * f < pairFreqSum ((greedyPartitionGo f cur curSum rest)[i]'(by omega)) +
        pairFreqSum ((greedyPartitionGo f cur curSum rest)[i + 1]'hi)) := by
  induction rest generalizing cur curSum with
  | nil =>
    unfold greedyPartitionGo
    cases cur with
    | nil => simp
    | cons a as =>
      refine ⟨fun P hP => ?_, fun i hi => by simp at hi⟩
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hP
      subst hP
      exact ⟨by simp, hsum ▸ hcur_le⟩
  | cons p rest ih =>
    obtain ⟨hp1, hpf⟩ := hrest p List.mem_cons_self
    have hrest' : ∀ q ∈ rest, 1 ≤ q.2 ∧ q.2 ≤ f :=
      fun q hq => hrest q (List.mem_cons_of_mem p hq)
    unfold greedyPartitionGo
    by_cases hle : curSum + p.2 ≤ 2 * f
    · simp only [hle, ↓reduceIte]
      exact ih (cur ++ [p]) (curSum + p.2) (by simp [hsum]) hle hrest'
    · simp only [hle, ↓reduceIte]
      have hcur_ne : cur ≠ [] := by
        intro hnil
        subst hnil
        simp only [pairFreqSum_nil] at hsum
        omega
      have hisEmpty : cur.isEmpty = false := List.isEmpty_eq_false_iff.mpr hcur_ne
      simp only [hisEmpty, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hparts, hadj⟩ := ih [p] p.2 (by simp) (by omega) hrest'
      refine ⟨fun P hP => ?_, fun i hi => ?_⟩
      · rcases List.mem_cons.mp hP with rfl | hP'
        · exact ⟨hcur_ne, hsum ▸ hcur_le⟩
        · exact hparts P hP'
      · cases i with
        | zero =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          have hfirst_mem :
              p ∈ (greedyPartitionGo f [p] p.2 rest)[0]'(by simp at hi; omega) := by
            have hflat := greedyPartitionGo_flatten f [p] p.2 rest
            have hne_go : greedyPartitionGo f [p] p.2 rest ≠ [] := by
              intro hnil
              rw [hnil] at hflat
              simp at hflat
            obtain ⟨Q, Qs, hgo⟩ := List.exists_cons_of_ne_nil hne_go
            have hQ0 : (greedyPartitionGo f [p] p.2 rest)[0]'(by simp at hi; omega) = Q := by
              simp [hgo]
            rw [hQ0]
            rw [hgo] at hflat
            have hQne : Q ≠ [] := (hparts Q (hgo ▸ List.mem_cons_self)).1
            obtain ⟨q, qs, rfl⟩ := List.exists_cons_of_ne_nil hQne
            simp only [List.flatten_cons, List.cons_append] at hflat
            have hqp : q = p := (List.cons.inj hflat).1
            subst hqp
            exact List.mem_cons_self
          have hp_le : p.2 ≤ pairFreqSum
              ((greedyPartitionGo f [p] p.2 rest)[0]'(by simp at hi; omega)) :=
            List.single_le_sum (fun x _ => Nat.zero_le x) p.2
              (List.mem_map.mpr ⟨p, hfirst_mem, rfl⟩)
          exact ⟨by omega, by omega⟩
        | succ i' =>
          simp only [List.getElem_cons_succ]
          exact hadj i' (by simp at hi; omega)

/-- Every part of `greedyPartition f xs` is nonempty and has frequency sum at most `2 * f`. -/
theorem greedyPartition_parts_spec {α : Type*} (f : ℕ) (xs : List (α × ℕ))
    (hxs : ∀ p ∈ xs, 1 ≤ p.2 ∧ p.2 ≤ f) :
    ∀ P ∈ greedyPartition f xs, P ≠ [] ∧ pairFreqSum P ≤ 2 * f :=
  (greedyPartitionGo_props f [] 0 xs rfl (Nat.zero_le _) hxs).1

/-- Every non-last part of `greedyPartition f xs` has frequency sum strictly greater than `f`, and
every consecutive pair of parts has combined frequency sum strictly greater than `2 * f`. -/
theorem greedyPartition_nonlast_and_adj_gt {α : Type*} (f : ℕ) (xs : List (α × ℕ))
    (hxs : ∀ p ∈ xs, 1 ≤ p.2 ∧ p.2 ≤ f) (i : ℕ)
    (hi : i + 1 < (greedyPartition f xs).length) :
    f < pairFreqSum ((greedyPartition f xs)[i]'(by omega)) ∧
    2 * f < pairFreqSum ((greedyPartition f xs)[i]'(by omega)) +
      pairFreqSum ((greedyPartition f xs)[i + 1]'hi) :=
  (greedyPartitionGo_props f [] 0 xs rfl (Nat.zero_le _) hxs).2 i hi

/-- The sum of part frequency sums equals the total frequency sum of `xs`. -/
theorem greedyPartition_sum_eq {α : Type*} (f : ℕ) (xs : List (α × ℕ)) :
    ((greedyPartition f xs).map pairFreqSum).sum = pairFreqSum xs := by
  have hsum_flat : ∀ (Ls : List (List (α × ℕ))),
      (Ls.map pairFreqSum).sum = pairFreqSum Ls.flatten := by
    intro Ls
    induction Ls with
    | nil => rfl
    | cons P Ps ih => simp [ih]
  rw [hsum_flat, greedyPartition_flatten]

private theorem list_sum_gt_length_mul_of_nonlast (f : ℕ) (as : List ℕ)
    (h : ∀ i : ℕ, (hi : i + 1 < as.length) →
      f < as[i]'(by omega) ∧ 2 * f < as[i]'(by omega) + as[i + 1]'hi)
    (hge : 2 ≤ as.length) :
    as.length * f < as.sum := by
  induction as with
  | nil => simp at hge
  | cons a rest ih =>
    cases rest with
    | nil => simp at hge
    | cons b rest' =>
      cases rest' with
      | nil =>
        have h0 := (h 0 (by simp)).2
        simp at h0 ⊢
        omega
      | cons c rest'' =>
        have ha : f < a := (h 0 (by simp)).1
        have hrec := ih (fun i hi => by
          have hi' : (i + 1) + 1 < (a :: b :: c :: rest'').length := by
            simp only [List.length_cons] at hi ⊢; omega
          have hstep := h (i + 1) hi'
          simpa only [List.getElem_cons_succ] using hstep) (by simp)
        simp only [List.length_cons, List.sum_cons] at hrec ⊢
        rw [Nat.add_mul, Nat.one_mul]
        omega

/-- **Exact Greedy Partition Cardinality Bound** (`main.tex:457`):
Whenever every weight in `xs` has `1 ≤ freq ≤ f` and `f ≤ pairFreqSum xs` (for example, when `w`
itself belongs to `xs`), the greedy partition has at most `pairFreqSum xs / f` parts, i.e.,
`(greedyPartition f xs).length * f ≤ pairFreqSum xs`. -/
theorem greedyPartition_length_mul_le {α : Type*} (f : ℕ) (xs : List (α × ℕ))
    (hxs : ∀ p ∈ xs, 1 ≤ p.2 ∧ p.2 ≤ f) (hf_le : f ≤ pairFreqSum xs) :
    (greedyPartition f xs).length * f ≤ pairFreqSum xs := by
  set ps := greedyPartition f xs with hps_def
  by_cases h2 : 2 ≤ ps.length
  · have hsum_gt : (ps.map pairFreqSum).length * f < (ps.map pairFreqSum).sum := by
      refine list_sum_gt_length_mul_of_nonlast f (ps.map pairFreqSum) (fun i hi => ?_)
        (by simpa using h2)
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact greedyPartition_nonlast_and_adj_gt f xs hxs i hi
    rw [List.length_map, greedyPartition_sum_eq] at hsum_gt
    exact hsum_gt.le
  · have hle1 : ps.length ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · simp [h0]
    · simpa [h1] using hf_le

/-! ### 3. Theorem 1 (`thm:exact`): Pure Correctness & Runtime Analysis Over Any `AddCommGroup` -/

section WeightSets

variable {V W : Type*} [Fintype V] [DecidableEq W]

/-- Frequency `f(w) = |{v ∈ V : wt v = w}|` of a node weight `w` (`main.tex:419`). -/
@[expose] def weightFreq (wt : V → W) (w : W) : ℕ :=
  (Finset.univ.filter fun v : V => wt v = w).card

/-- The set `W = {wt v : v ∈ V}` of node weights occurring in `G` (`main.tex:418`). -/
@[expose] def weightSet (wt : V → W) : Finset W :=
  Finset.univ.image wt

theorem weightFreq_pos_of_mem {wt : V → W} {w : W} (hw : w ∈ weightSet wt) :
    1 ≤ weightFreq wt w := by
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hw
  exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩⟩

theorem weightFreq_le_card (wt : V → W) (w : W) :
    weightFreq wt w ≤ Fintype.card V :=
  (Finset.card_filter_le _ _).trans_eq Finset.card_univ

theorem sum_weightFreq (wt : V → W) :
    ∑ w ∈ weightSet wt, weightFreq wt w = Fintype.card V := by
  classical
  unfold weightFreq weightSet
  rw [← Finset.card_biUnion]
  · congr 1
    ext v
    simp
  · intro w₁ _ w₂ _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    exact hne ((Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2)

theorem mem_weightSet (wt : V → W) {w : W} :
    w ∈ weightSet wt ↔ ∃ v : V, wt v = w := by
  unfold weightSet
  simp

/-- Vertices `X(w) = {x ∈ V : wt x = w}` (`main.tex:429`). -/
@[expose] def partX (wt : V → W) (w : W) : Finset V :=
  Finset.univ.filter fun x : V => wt x = w

/-- Vertices `Y(P) = {y ∈ V : wt y ∈ P}` (`main.tex:430`). -/
@[expose] def partY (wt : V → W) (P : Finset W) : Finset V :=
  Finset.univ.filter fun y : V => wt y ∈ P

theorem card_partX (wt : V → W) (w : W) : (partX wt w).card = weightFreq wt w := rfl

theorem card_partY (wt : V → W) (P : Finset W) :
    (partY wt P).card = ∑ w' ∈ P, weightFreq wt w' := by
  classical
  unfold partY weightFreq
  rw [← Finset.card_biUnion]
  · congr 1
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun h => ⟨wt y, h, rfl⟩, fun ⟨w', hw', heq⟩ => heq ▸ hw'⟩
  · intro w₁ _ w₂ _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    exact hne ((Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2)

/-- Weight list `W'(w)` in a fixed nodup enumeration `order` of `weightSet wt`: all `w' ∈ W` with
`f(w') ≤ f(w)`, paired with their frequencies. -/
def lightWeightPairs (wt : V → W) (order : List W) (w : W) : List (W × ℕ) :=
  (order.filter fun w' => decide (weightFreq wt w' ≤ weightFreq wt w)).map
    fun w' => (w', weightFreq wt w')

/-- The greedy partition `P_w` as a list of `Finset W` parts for weight `w`. -/
def greedyWeightParts (wt : V → W) (order : List W) (w : W) : List (Finset W) :=
  (greedyPartition (weightFreq wt w) (lightWeightPairs wt order w)).map
    fun P => (P.map Prod.fst).toFinset

end WeightSets

section AnyGroup

variable {V W : Type*} [Fintype V] [AddCommGroup W] [DecidableEq W]

/-- Vertices `Z(w, P, t) = {z ∈ V : t - (w + wt z) ∈ P}` (`main.tex:431`, generalized to target `t`;
for `t = 0`, `0 - (w + wt z) = -(w + wt z)`). -/
@[expose] def partZ (wt : V → W) (w : W) (P : Finset W) (t : W) : Finset V :=
  Finset.univ.filter fun z : V => t - (w + wt z) ∈ P

/-- Disjointness of `Z_P` across any pairwise-disjoint family of weight parts (`main.tex:456`):
`∑_{P ∈ Ps} |Z_P| ≤ |V|`. -/
theorem sum_card_partZ_le (wt : V → W) (w t : W) (Ps : List (Finset W))
    (hdisj : Ps.Pairwise Disjoint) :
    (Ps.map fun P => (partZ wt w P t).card).sum ≤ Fintype.card V := by
  classical
  have hpart : ∀ (Ls : List (Finset W)), Ls.Pairwise Disjoint →
      (Ls.map fun P => (partZ wt w P t).card).sum =
        (Ls.foldr (· ∪ ·) ∅ |> fun U => (Finset.univ.filter fun z : V => t - (w + wt z) ∈ U)).card
      := by
    intro Ls hL
    induction Ls with
    | nil => simp
    | cons P Ps ih =>
      obtain ⟨hP, hPs⟩ := List.pairwise_cons.mp hL
      simp only [List.map_cons, List.sum_cons, List.foldr_cons]
      rw [ih hPs, ← Finset.card_union_of_disjoint]
      · congr 1
        ext z
        simp only [partZ, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      · rw [Finset.disjoint_left]
        intro z hz₁ hz₂
        have h1 : t - (w + wt z) ∈ P := (Finset.mem_filter.mp hz₁).2
        have h2 : t - (w + wt z) ∈ Ps.foldr (· ∪ ·) ∅ := (Finset.mem_filter.mp hz₂).2
        have hmem_fold : ∀ (Qs : List (Finset W)) (u : W),
            u ∈ Qs.foldr (· ∪ ·) ∅ → ∃ Q ∈ Qs, u ∈ Q := by
          intro Qs u hu
          induction Qs with
          | nil => simp at hu
          | cons Q Qs' ihQ =>
            simp only [List.foldr_cons, Finset.mem_union] at hu
            rcases hu with huQ | huQs
            · exact ⟨Q, List.mem_cons_self, huQ⟩
            · obtain ⟨Q', hQ', hu'⟩ := ihQ huQs
              exact ⟨Q', List.mem_cons_of_mem Q hQ', hu'⟩
        obtain ⟨Q, hQ, huQ⟩ := hmem_fold Ps _ h2
        exact Finset.disjoint_left.mp (hP Q hQ) h1 huQ
  rw [hpart Ps hdisj]
  exact (Finset.card_filter_le _ _).trans_eq Finset.card_univ

/-- **Theorem 1 — Correctness (`main.tex:443-449`)**:
For any graph `G`, any node weighting `wt : V → W` into an additive commutative group `W` (e.g.,
`ℤ` or `ℝ`), any target `t : W`, and any enumeration `order` of `weightSet wt`, `(G, wt)` has a
target-`t` triangle if and only if for some `w ∈ weightSet wt` and some part `P` in the greedy
partition `greedyWeightParts wt order w`, the filtered tripartite graph on
`(partX wt w, partY wt P, partZ wt w P t)` has an unweighted triangle! -/
theorem nwt_algorithm_correct (G : SimpleGraph V) (wt : V → W) (t : W)
    (order : List W) (horder_mem : ∀ w', w' ∈ order ↔ w' ∈ weightSet wt) :
    HasTargetTriangle G wt t ↔
      ∃ w ∈ weightSet wt, ∃ P ∈ greedyWeightParts wt order w,
        ((inducedTripartite G (partX wt w) (partY wt P) (partZ wt w P t)).filterYZ
          w (fun y => wt y.1) (fun z => wt z.1) t).HasTriangle := by
  constructor
  · rintro ⟨x, y, z, hxy, hyz, hxz, hsum⟩
    suffices hdir : ∀ a b c : V, G.Adj a b → G.Adj b c → G.Adj a c →
        wt a + wt b + wt c = t → weightFreq wt (wt b) ≤ weightFreq wt (wt a) →
        ∃ w ∈ weightSet wt, ∃ P ∈ greedyWeightParts wt order w,
          ((inducedTripartite G (partX wt w) (partY wt P) (partZ wt w P t)).filterYZ
            w (fun y => wt y.1) (fun z => wt z.1) t).HasTriangle by
      rcases le_total (weightFreq wt (wt y)) (weightFreq wt (wt x)) with hle | hle
      · exact hdir x y z hxy hyz hxz hsum hle
      · exact hdir y x z hxy.symm hxz hyz (by abel_nf at hsum ⊢; exact hsum) hle
    intro a b c hab hbc hac hsum' hfreq_le
    have hwa : wt a ∈ weightSet wt := Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
    have hwb : wt b ∈ weightSet wt := Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩
    have hpair_mem : (wt b, weightFreq wt (wt b)) ∈ lightWeightPairs wt order (wt a) := by
      unfold lightWeightPairs
      exact List.mem_map.mpr ⟨wt b, List.mem_filter.mpr
        ⟨(horder_mem _).mpr hwb, decide_eq_true hfreq_le⟩, rfl⟩
    have hflat := greedyPartition_flatten (weightFreq wt (wt a)) (lightWeightPairs wt order (wt a))
    rw [← hflat, List.mem_flatten] at hpair_mem
    obtain ⟨P_list, hP_mem, hpair_in_P⟩ := hpair_mem
    refine ⟨wt a, hwa, (P_list.map Prod.fst).toFinset,
      List.mem_map.mpr ⟨P_list, hP_mem, rfl⟩, ?_⟩
    have hwb_in_P : wt b ∈ (P_list.map Prod.fst).toFinset :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨(wt b, weightFreq wt (wt b)), hpair_in_P, rfl⟩)
    have haX : a ∈ partX wt (wt a) := Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩
    have hbY : b ∈ partY wt (P_list.map Prod.fst).toFinset :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ b, hwb_in_P⟩
    have hcZ : c ∈ partZ wt (wt a) (P_list.map Prod.fst).toFinset t := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ c, ?_⟩
      have hsub : t - (wt a + wt c) = wt b := by
        rw [← hsum']
        abel
      rwa [hsub]
    exact ⟨⟨a, haX⟩, ⟨b, hbY⟩, ⟨c, hcZ⟩, hab, ⟨hbc, hsum'⟩, hac⟩
  · rintro ⟨w, -, P, -, ⟨x, y, z, hxy, ⟨hyz, hsum⟩, hxz⟩⟩
    have hwx : wt x.1 = w := (Finset.mem_filter.mp x.2).2
    exact ⟨x.1, y.1, z.1, hxy, hyz, hxz, by rwa [hwx]⟩

/-- Structural properties of `greedyWeightParts wt order w`: pairwise disjointness,
`|Y_P| ≤ 2 * f(w)`, `|P_w| * f(w) ≤ n`, and `∑_{P ∈ P_w} |Z_P| ≤ n`. -/
theorem greedyWeightParts_bounds (wt : V → W) (t : W)
    (order : List W) (horder_nodup : order.Nodup)
    (horder_mem : ∀ w', w' ∈ order ↔ w' ∈ weightSet wt)
    {w : W} (hw : w ∈ weightSet wt) :
    let Ps := greedyWeightParts wt order w
    Ps.Pairwise Disjoint ∧
    (∀ P ∈ Ps, (partY wt P).card ≤ 2 * weightFreq wt w) ∧
    Ps.length * weightFreq wt w ≤ Fintype.card V ∧
    (Ps.map fun P => (partZ wt w P t).card).sum ≤ Fintype.card V := by
  intro Ps
  have hlight_nodup : ((lightWeightPairs wt order w).map Prod.fst).Nodup := by
    unfold lightWeightPairs
    rw [List.map_map]
    have hcomp : (Prod.fst ∘ fun w' => (w', weightFreq wt w')) = id := rfl
    rw [hcomp, List.map_id]
    exact horder_nodup.filter _
  have hlight_props : ∀ p ∈ lightWeightPairs wt order w,
      1 ≤ p.2 ∧ p.2 ≤ weightFreq wt w := by
    intro p hp
    unfold lightWeightPairs at hp
    obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hp
    obtain ⟨hw'_ord, hw'_le⟩ := List.mem_filter.mp hw'
    exact ⟨weightFreq_pos_of_mem ((horder_mem w').mp hw'_ord), of_decide_eq_true hw'_le⟩
  have hsum_le_card : pairFreqSum (lightWeightPairs wt order w) ≤ Fintype.card V := by
    unfold pairFreqSum lightWeightPairs
    rw [List.map_map]
    have hcomp : (Prod.snd ∘ fun w' => (w', weightFreq wt w')) = weightFreq wt := rfl
    rw [hcomp]
    have hnd : (order.filter fun w' => decide (weightFreq wt w' ≤ weightFreq wt w)).Nodup :=
      horder_nodup.filter _
    rw [← List.sum_toFinset _ hnd]
    calc ∑ w' ∈ (order.filter fun w' => decide (weightFreq wt w' ≤ weightFreq wt w)).toFinset,
          weightFreq wt w'
      _ ≤ ∑ w' ∈ weightSet wt, weightFreq wt w' :=
          Finset.sum_le_sum_of_subset (fun w' hw' =>
            (horder_mem w').mp (List.mem_filter.mp (List.mem_toFinset.mp hw')).1)
      _ = Fintype.card V := sum_weightFreq wt
  have hfw_le_sum : weightFreq wt w ≤ pairFreqSum (lightWeightPairs wt order w) := by
    have hmem : (w, weightFreq wt w) ∈ lightWeightPairs wt order w := by
      unfold lightWeightPairs
      exact List.mem_map.mpr ⟨w, List.mem_filter.mpr
        ⟨(horder_mem w).mpr hw, decide_eq_true le_rfl⟩, rfl⟩
    exact List.single_le_sum (fun x _ => Nat.zero_le x) (weightFreq wt w)
      (List.mem_map.mpr ⟨(w, weightFreq wt w), hmem, rfl⟩)
  have hpw_disj : Ps.Pairwise Disjoint := by
    have hflat_nodup : ((greedyPartition (weightFreq wt w)
        (lightWeightPairs wt order w)).map (List.map Prod.fst)).flatten.Nodup := by
      rw [← List.map_flatten, greedyPartition_flatten]
      exact hlight_nodup
    have haux : ∀ (Ls : List (List W)), Ls.flatten.Nodup →
        (Ls.map List.toFinset).Pairwise Disjoint := by
      intro Ls hL
      induction Ls with
      | nil => simp
      | cons A As ih =>
        rw [List.flatten_cons, List.nodup_append] at hL
        obtain ⟨_, hAs, hdisjA⟩ := hL
        rw [List.map_cons, List.pairwise_cons]
        refine ⟨fun B hB => ?_, ih hAs⟩
        obtain ⟨B', hB', rfl⟩ := List.mem_map.mp hB
        rw [Finset.disjoint_left]
        intro u huA huB
        exact hdisjA u (List.mem_toFinset.mp huA) u (List.mem_flatten.mpr ⟨B', hB',
          List.mem_toFinset.mp huB⟩) rfl
    have hmap_eq : Ps = ((greedyPartition (weightFreq wt w)
        (lightWeightPairs wt order w)).map (List.map Prod.fst)).map List.toFinset := by
      simp [Ps, greedyWeightParts]
    rw [hmap_eq]
    exact haux _ hflat_nodup
  refine ⟨hpw_disj, ?_, ?_, sum_card_partZ_le wt w t Ps hpw_disj⟩
  · intro P hP
    obtain ⟨P_list, hP_mem, rfl⟩ := List.mem_map.mp hP
    have hspec := (greedyPartition_parts_spec (weightFreq wt w) (lightWeightPairs wt order w)
      hlight_props P_list hP_mem).2
    have hP_sub : ∀ p ∈ P_list, p ∈ lightWeightPairs wt order w := by
      intro p hp
      rw [← greedyPartition_flatten (weightFreq wt w) (lightWeightPairs wt order w)]
      exact List.mem_flatten.mpr ⟨P_list, hP_mem, hp⟩
    have hP_nodup : (P_list.map Prod.fst).Nodup := by
      have hflat : ((greedyPartition (weightFreq wt w)
          (lightWeightPairs wt order w)).map (List.map Prod.fst)).flatten.Nodup := by
        rw [← List.map_flatten, greedyPartition_flatten]
        exact hlight_nodup
      exact (List.nodup_flatten.mp hflat).1 _ (List.mem_map.mpr ⟨P_list, hP_mem, rfl⟩)
    have hP_eq : ∀ p ∈ P_list, p.2 = weightFreq wt p.1 := by
      intro p hp
      obtain ⟨w', _, hEq⟩ := List.mem_map.mp (hP_sub p hp)
      cases hEq
      rfl
    rw [card_partY]
    have hsum_eq :
        ∑ w' ∈ (P_list.map Prod.fst).toFinset, weightFreq wt w' = pairFreqSum P_list := by
      rw [List.sum_toFinset _ hP_nodup]
      have hgen : ∀ (L : List (W × ℕ)), (L.map Prod.fst).Nodup →
          (∀ p ∈ L, p.2 = weightFreq wt p.1) →
          ((L.map Prod.fst).map (weightFreq wt)).sum = pairFreqSum L := by
        intro L hnd heq
        induction L with
        | nil => simp
        | cons p ps ih =>
          simp only [List.map_cons, List.nodup_cons] at hnd
          simp only [List.map_cons, List.sum_cons, pairFreqSum_cons]
          rw [heq p List.mem_cons_self,
            ih hnd.2 (fun q hq => heq q (List.mem_cons_of_mem p hq))]
      exact hgen P_list hP_nodup hP_eq
    omega
  · simp only [Ps, greedyWeightParts, List.length_map]
    exact (greedyPartition_length_mul_le (weightFreq wt w) (lightWeightPairs wt order w)
      hlight_props hfw_le_sum).trans hsum_le_card

/-- Per-weight square-block call count `∑_{P ∈ P_w} 2 * (|Z_P| / f(w) + 1)` is bounded by
`4 * (n / f(w))` (`main.tex:460-463`). -/
theorem per_weight_block_calls_le (wt : V → W) (t : W)
    (order : List W) (horder_nodup : order.Nodup)
    (horder_mem : ∀ w', w' ∈ order ↔ w' ∈ weightSet wt)
    {w : W} (hw : w ∈ weightSet wt) :
    ((greedyWeightParts wt order w).map fun P =>
      2 * ((partZ wt w P t).card / weightFreq wt w + 1)).sum ≤
      4 * (Fintype.card V / weightFreq wt w) := by
  obtain ⟨_, _, hlen_mul, hsumZ⟩ :=
    greedyWeightParts_bounds wt t order horder_nodup horder_mem hw
  have hf_pos : 0 < weightFreq wt w := weightFreq_pos_of_mem hw
  have hlen_le : (greedyWeightParts wt order w).length ≤ Fintype.card V / weightFreq wt w :=
    (Nat.le_div_iff_mul_le hf_pos).mpr hlen_mul
  have hsum_div : ∀ (Ls : List (Finset W)),
      (Ls.map fun P => (partZ wt w P t).card / weightFreq wt w).sum ≤
        (Ls.map fun P => (partZ wt w P t).card).sum / weightFreq wt w := by
    intro Ls
    induction Ls with
    | nil => simp
    | cons P Ps ih =>
      simp only [List.map_cons, List.sum_cons]
      have hdiv_add :
          (partZ wt w P t).card / weightFreq wt w +
            (Ps.map fun Q => (partZ wt w Q t).card).sum / weightFreq wt w ≤
          ((partZ wt w P t).card + (Ps.map fun Q => (partZ wt w Q t).card).sum) /
            weightFreq wt w :=
        Nat.div_add_div_le_add_div
      omega
  have hsplit : ∀ (Ls : List (Finset W)),
      (Ls.map fun P => 2 * ((partZ wt w P t).card / weightFreq wt w + 1)).sum =
        2 * (Ls.map fun P => (partZ wt w P t).card / weightFreq wt w).sum + 2 * Ls.length := by
    intro Ls
    induction Ls with
    | nil => simp
    | cons P Ps ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
  rw [hsplit]
  have h1 := (hsum_div (greedyWeightParts wt order w)).trans
    (Nat.div_le_div_right hsumZ)
  omega

/-- **Theorem 1 — Algebraic Runtime Bound (`main.tex:458-477`)**:
Under Assumption 2 (`IsMMMonotone MM`) and `1 ≤ MM 1` (so `n^2 ≤ MM n`), the total cost of the
Akmal–Fischer algorithm summed over all `w ∈ W` and all parts `P ∈ P_w` is at most
`5 * MM(n)` (`= O(MM(n))`) for every nonempty graph (`1 ≤ |V|`). -/
theorem nwt_total_cost_le (wt : V → W) (t : W)
    (order : List W) (horder_nodup : order.Nodup)
    (horder_mem : ∀ w', w' ∈ order ↔ w' ∈ weightSet wt)
    (MM : ℕ → ℕ) (hMM : IsMMMonotone MM) (hMM1 : 1 ≤ MM 1)
    (hV : 1 ≤ Fintype.card V) :
    ∑ w ∈ weightSet wt,
      (Fintype.card V +
        ((greedyWeightParts wt order w).map fun P =>
          2 * ((partZ wt w P t).card / weightFreq wt w + 1) * MM (weightFreq wt w)).sum) ≤
      5 * MM (Fintype.card V) := by
  set n := Fintype.card V
  have hlin : ∑ _w ∈ weightSet wt, n ≤ MM n := by
    rw [Finset.sum_const, smul_eq_mul]
    have hcardW : (weightSet wt).card ≤ n := Finset.card_image_le.trans_eq Finset.card_univ
    calc (weightSet wt).card * n ≤ n * n := Nat.mul_le_mul_right n hcardW
      _ = n ^ 2 := (sq n).symm
      _ ≤ MM n := hMM.sq_le hMM1 hV
  have hmul_sum : ∀ (w : W) (Ls : List (Finset W)),
      (Ls.map fun P => 2 * ((partZ wt w P t).card / weightFreq wt w + 1) *
        MM (weightFreq wt w)).sum =
      (Ls.map fun P => 2 * ((partZ wt w P t).card / weightFreq wt w + 1)).sum *
        MM (weightFreq wt w) := by
    intro w Ls
    induction Ls with
    | nil => simp
    | cons P Ps ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  have hterm : ∀ w ∈ weightSet wt,
      ((greedyWeightParts wt order w).map fun P =>
        2 * ((partZ wt w P t).card / weightFreq wt w + 1) * MM (weightFreq wt w)).sum * n ≤
      4 * weightFreq wt w * MM n := by
    intro w hw
    rw [hmul_sum]
    have hcalls := per_weight_block_calls_le wt t order horder_nodup horder_mem hw
    have hf_pos : 1 ≤ weightFreq wt w := weightFreq_pos_of_mem hw
    have hf_le : weightFreq wt w ≤ n := weightFreq_le_card wt w
    have hmono := hMM.natDiv_mul_le hf_pos hf_le
    calc (greedyWeightParts wt order w |>.map fun P =>
            2 * ((partZ wt w P t).card / weightFreq wt w + 1)).sum * MM (weightFreq wt w) * n
      _ ≤ (4 * (n / weightFreq wt w)) * MM (weightFreq wt w) * n := by gcongr
      _ = 4 * ((n / weightFreq wt w) * MM (weightFreq wt w) * n) := by ring
      _ ≤ 4 * (weightFreq wt w * MM n) := Nat.mul_le_mul_left 4 hmono
      _ = 4 * weightFreq wt w * MM n := by ring
  have hmm_total_mul :
      (∑ w ∈ weightSet wt,
        ((greedyWeightParts wt order w).map fun P =>
          2 * ((partZ wt w P t).card / weightFreq wt w + 1) * MM (weightFreq wt w)).sum) * n ≤
      4 * MM n * n := by
    rw [Finset.sum_mul]
    calc ∑ w ∈ weightSet wt,
            ((greedyWeightParts wt order w).map fun P =>
              2 * ((partZ wt w P t).card / weightFreq wt w + 1) * MM (weightFreq wt w)).sum * n
      _ ≤ ∑ w ∈ weightSet wt, 4 * weightFreq wt w * MM n := Finset.sum_le_sum hterm
      _ = 4 * (∑ w ∈ weightSet wt, weightFreq wt w) * MM n := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ = 4 * n * MM n := by rw [sum_weightFreq wt]
      _ = 4 * MM n * n := by ring
  have hmm_total :
      ∑ w ∈ weightSet wt,
        ((greedyWeightParts wt order w).map fun P =>
          2 * ((partZ wt w P t).card / weightFreq wt w + 1) * MM (weightFreq wt w)).sum ≤
      4 * MM n :=
    Nat.le_of_mul_le_mul_right hmm_total_mul (by omega)
  rw [Finset.sum_add_distrib]
  omega

/-- **Footnote 1 Unconditional Bound (`main.tex:387`)**:
WITHOUT Assumption 2 (`IsMMMonotone`), the list of square matrix dimensions `n_i` invoked
by the Akmal–Fischer algorithm satisfies `∑ n_i^2 ≤ 4 * n^2`, while the total matrix-multiplication
cost is literally `∑ MM(n_i)` (with `≤ n^2` non-MM work). -/
theorem nwt_unconditional_square_sizes (wt : V → W) (t : W)
    (order : List W) (horder_nodup : order.Nodup)
    (horder_mem : ∀ w', w' ∈ order ↔ w' ∈ weightSet wt) :
    ∃ ns : List ℕ,
      (∀ s ∈ ns, 1 ≤ s ∧ s ≤ Fintype.card V) ∧
      (ns.map (· ^ 2)).sum ≤ 4 * (Fintype.card V) ^ 2 ∧
      ∀ MM : ℕ → ℕ,
        ∑ w ∈ weightSet wt,
          ((greedyWeightParts wt order w).map fun P =>
            2 * ((partZ wt w P t).card / weightFreq wt w + 1) * MM (weightFreq wt w)).sum =
        (ns.map MM).sum := by
  let countW (w : W) : ℕ :=
    ((greedyWeightParts wt order w).map fun P =>
      2 * ((partZ wt w P t).card / weightFreq wt w + 1)).sum
  let ns : List ℕ := order.flatMap fun w => List.replicate (countW w) (weightFreq wt w)
  have hsum_rep (k s : ℕ) (g : ℕ → ℕ) : ((List.replicate k s).map g).sum = k * g s := by
    simp [List.map_replicate, List.sum_replicate, smul_eq_mul]
  have hsum_flatMap (g : ℕ → ℕ) (L : List W) :
      ((L.flatMap fun w => List.replicate (countW w) (weightFreq wt w)).map g).sum =
        (L.map fun w => countW w * g (weightFreq wt w)).sum := by
    induction L with
    | nil => simp
    | cons w ws ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
        hsum_rep, ih]
  have hflat_map (g : ℕ → ℕ) :
      (ns.map g).sum = ∑ w ∈ weightSet wt, countW w * g (weightFreq wt w) := by
    rw [hsum_flatMap g order, ← List.sum_toFinset _ horder_nodup]
    congr 1
    ext w
    simp [horder_mem]
  refine ⟨ns, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨w, hw_ord, hs_rep⟩ := List.mem_flatMap.mp hs
    have rfl_s : s = weightFreq wt w := List.eq_of_mem_replicate hs_rep
    subst rfl_s
    have hw := (horder_mem w).mp hw_ord
    exact ⟨weightFreq_pos_of_mem hw, weightFreq_le_card wt w⟩
  · rw [hflat_map (· ^ 2)]
    calc ∑ w ∈ weightSet wt, countW w * (weightFreq wt w) ^ 2
      _ ≤ ∑ w ∈ weightSet wt, (4 * (Fintype.card V / weightFreq wt w)) * (weightFreq wt w) ^ 2 := by
          refine Finset.sum_le_sum fun w hw => Nat.mul_le_mul_right _
            (per_weight_block_calls_le wt t order horder_nodup horder_mem hw)
      _ ≤ ∑ w ∈ weightSet wt, 4 * Fintype.card V * weightFreq wt w := by
          refine Finset.sum_le_sum fun w _ => ?_
          have hdiv : (Fintype.card V / weightFreq wt w) * weightFreq wt w ≤ Fintype.card V :=
            Nat.div_mul_le_self _ _
          calc 4 * (Fintype.card V / weightFreq wt w) * (weightFreq wt w) ^ 2
            _ = 4 * ((Fintype.card V / weightFreq wt w) * weightFreq wt w) * weightFreq wt w := by
                ring
            _ ≤ 4 * Fintype.card V * weightFreq wt w := by gcongr
      _ = 4 * Fintype.card V * ∑ w ∈ weightSet wt, weightFreq wt w := by
          rw [Finset.mul_sum]
      _ = 4 * (Fintype.card V) ^ 2 := by rw [sum_weightFreq wt]; ring
  · intro MM
    rw [hflat_map MM]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hmul_sum : ∀ (Ls : List (Finset W)),
        (Ls.map fun P => 2 * ((partZ wt w P t).card / weightFreq wt w + 1) *
          MM (weightFreq wt w)).sum =
        (Ls.map fun P => 2 * ((partZ wt w P t).card / weightFreq wt w + 1)).sum *
          MM (weightFreq wt w) := by
      intro Ls
      induction Ls with
      | nil => simp
      | cons P Ps ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    exact hmul_sum _

end AnyGroup

/-! ### 4. Corollary (`Min-NWT`): Bit-by-Bit Floor Scaling Reduction ([VW2013, Theorem 3.3]) -/

/-- Shifted nonnegative weight `(wt v + B).toNat` for integer weights with `|wt v| ≤ B`. -/
@[expose] def shiftedWeight {V : Type*} (wt : V → ℤ) (B : ℕ) (v : V) : ℕ :=
  (wt v + B).toNat

theorem shiftedWeight_eq_toNat {V : Type*} (wt : V → ℤ) (B : ℕ) (v : V) :
    shiftedWeight wt B v = (wt v + B).toNat := rfl

theorem shiftedWeight_eq_cast {V : Type*} {wt : V → ℤ} {B : ℕ}
    (hB : ∀ v, |wt v| ≤ B) (v : V) :
    (shiftedWeight wt B v : ℤ) = wt v + B := by
  have hv := abs_le.mp (hB v)
  unfold shiftedWeight
  omega

theorem shiftedWeight_le {V : Type*} {wt : V → ℤ} {B : ℕ}
    (hB : ∀ v, |wt v| ≤ B) (v : V) :
    shiftedWeight wt B v ≤ 2 * B := by
  have hv := shiftedWeight_eq_cast hB v
  have habs := abs_le.mp (hB v)
  omega

theorem isMinTriangleWeight_shifted_iff {V : Type*} (G : SimpleGraph V) (wt : V → ℤ) (B : ℕ)
    (hB : ∀ v, |wt v| ≤ B) (m : ℕ) :
    IsMinTriangleWeight G (shiftedWeight wt B) m ↔
      IsMinTriangleWeight G wt ((m : ℤ) - 3 * B) := by
  constructor
  · rintro ⟨⟨x, y, z, hxy, hyz, hxz, hsum⟩, hmin⟩
    refine ⟨⟨x, y, z, hxy, hyz, hxz, ?_⟩, fun a b c hab hbc hac => ?_⟩
    · have hx := shiftedWeight_eq_cast hB x
      have hy := shiftedWeight_eq_cast hB y
      have hz := shiftedWeight_eq_cast hB z
      omega
    · have hle := hmin a b c hab hbc hac
      have ha := shiftedWeight_eq_cast hB a
      have hb := shiftedWeight_eq_cast hB b
      have hc := shiftedWeight_eq_cast hB c
      omega
  · rintro ⟨⟨x, y, z, hxy, hyz, hxz, hsum⟩, hmin⟩
    refine ⟨⟨x, y, z, hxy, hyz, hxz, ?_⟩, fun a b c hab hbc hac => ?_⟩
    · have hx := shiftedWeight_eq_cast hB x
      have hy := shiftedWeight_eq_cast hB y
      have hz := shiftedWeight_eq_cast hB z
      omega
    · have hle := hmin a b c hab hbc hac
      have ha := shiftedWeight_eq_cast hB a
      have hb := shiftedWeight_eq_cast hB b
      have hc := shiftedWeight_eq_cast hB c
      omega

/-- Scale-`k` truncated weight `⌊wt' v / 2^k⌋`. -/
@[expose] def truncWeight {V : Type*} (wt' : V → ℕ) (k : ℕ) (v : V) : ℕ :=
  wt' v / 2 ^ k

theorem truncWeight_eq_div {V : Type*} (wt' : V → ℕ) (k : ℕ) (v : V) :
    truncWeight wt' k v = wt' v / 2 ^ k := rfl

theorem truncWeight_zero {V : Type*} (wt' : V → ℕ) :
    truncWeight wt' 0 = wt' := by
  funext v; simp [truncWeight]

theorem truncWeight_eq_zero_of_lt_pow {V : Type*} {wt' : V → ℕ} {k : ℕ}
    (h : ∀ v, wt' v < 2 ^ k) : truncWeight wt' k = fun _ => 0 := by
  funext v
  exact Nat.div_eq_of_lt (h v)

theorem truncWeight_succ_bounds {V : Type*} (wt' : V → ℕ) (k : ℕ) (v : V) :
    2 * truncWeight wt' (k + 1) v ≤ truncWeight wt' k v ∧
      truncWeight wt' k v ≤ 2 * truncWeight wt' (k + 1) v + 1 := by
  unfold truncWeight
  rw [pow_succ, ← Nat.div_div_eq_div_mul]
  omega

/-- **Bit-by-Bit Scaling Step** ([VW2013, Theorem 3.3], `main.tex:348-353`):
If `m` is the minimum triangle weight at scale `k + 1`, then the minimum triangle weight at scale
`k` lies in `{2m, 2m + 1, 2m + 2, 2m + 3}`. Hence testing at most 3 target sums (`2m`, `2m + 1`,
`2m + 2`) determines the exact scale-`k` minimum! -/
theorem minTruncWeight_step {V : Type*} (G : SimpleGraph V) (wt' : V → ℕ) (k m : ℕ)
    (hm : IsMinTriangleWeight G (truncWeight wt' (k + 1)) m) :
    (∀ a b c : V, G.Adj a b → G.Adj b c → G.Adj a c →
      2 * m ≤ truncWeight wt' k a + truncWeight wt' k b + truncWeight wt' k c) ∧
    (∃ r ≤ 3, HasTargetTriangle G (truncWeight wt' k) (2 * m + r)) := by
  obtain ⟨⟨x, y, z, hxy, hyz, hxz, hsum⟩, hmin⟩ := hm
  constructor
  · intro a b c hab hbc hac
    have h1 := hmin a b c hab hbc hac
    have ha := (truncWeight_succ_bounds wt' k a).1
    have hb := (truncWeight_succ_bounds wt' k b).1
    have hc := (truncWeight_succ_bounds wt' k c).1
    omega
  · have hx := truncWeight_succ_bounds wt' k x
    have hy := truncWeight_succ_bounds wt' k y
    have hz := truncWeight_succ_bounds wt' k z
    refine ⟨truncWeight wt' k x + truncWeight wt' k y + truncWeight wt' k z - 2 * m, by omega,
      x, y, z, hxy, hyz, hxz, by omega⟩

/-- Deterministic choice of the exact scale-`k` minimum from 3 target-sum tests. -/
theorem isMinTriangleWeight_of_three_tests {V : Type*} (G : SimpleGraph V) (wt' : V → ℕ) (k m : ℕ)
    (hm : IsMinTriangleWeight G (truncWeight wt' (k + 1)) m) :
    let m' :=
      let _ := Classical.dec (HasTargetTriangle G (truncWeight wt' k) (2 * m))
      let _ := Classical.dec (HasTargetTriangle G (truncWeight wt' k) (2 * m + 1))
      let _ := Classical.dec (HasTargetTriangle G (truncWeight wt' k) (2 * m + 2))
      if HasTargetTriangle G (truncWeight wt' k) (2 * m) then 2 * m
      else if HasTargetTriangle G (truncWeight wt' k) (2 * m + 1) then 2 * m + 1
      else if HasTargetTriangle G (truncWeight wt' k) (2 * m + 2) then 2 * m + 2
      else 2 * m + 3
    IsMinTriangleWeight G (truncWeight wt' k) m' := by
  classical
  obtain ⟨hge, r, hr, htr⟩ := minTruncWeight_step G wt' k m hm
  dsimp only
  split_ifs with h0 h1 h2
  · exact ⟨h0, hge⟩
  · refine ⟨h1, fun a b c hab hbc hac => ?_⟩
    have h := hge a b c hab hbc hac
    by_contra hlt
    have heq : truncWeight wt' k a + truncWeight wt' k b + truncWeight wt' k c = 2 * m := by omega
    exact h0 ⟨a, b, c, hab, hbc, hac, heq⟩
  · refine ⟨h2, fun a b c hab hbc hac => ?_⟩
    have h := hge a b c hab hbc hac
    by_contra hlt
    have hcases :
        truncWeight wt' k a + truncWeight wt' k b + truncWeight wt' k c = 2 * m ∨
        truncWeight wt' k a + truncWeight wt' k b + truncWeight wt' k c = 2 * m + 1 := by omega
    rcases hcases with heq | heq
    · exact h0 ⟨a, b, c, hab, hbc, hac, heq⟩
    · exact h1 ⟨a, b, c, hab, hbc, hac, heq⟩
  · have hr3 : r = 3 := by
      have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · exact absurd htr h0
      · exact absurd htr h1
      · exact absurd htr h2
      · rfl
    refine ⟨hr3 ▸ htr, fun a b c hab hbc hac => ?_⟩
    have h := hge a b c hab hbc hac
    by_contra hlt
    have hcases :
        truncWeight wt' k a + truncWeight wt' k b + truncWeight wt' k c = 2 * m ∨
        truncWeight wt' k a + truncWeight wt' k b + truncWeight wt' k c = 2 * m + 1 ∨
        truncWeight wt' k a + truncWeight wt' k b + truncWeight wt' k c = 2 * m + 2 := by omega
    rcases hcases with heq | heq | heq
    · exact h0 ⟨a, b, c, hab, hbc, hac, heq⟩
    · exact h1 ⟨a, b, c, hab, hbc, hac, heq⟩
    · exact h2 ⟨a, b, c, hab, hbc, hac, heq⟩

/-- Base case at `K = Nat.log 2 (2 * W) + 1`: every truncated weight is `0`, so `m_K = 0`
whenever `G` contains a triangle. -/
theorem isMinTriangleWeight_trunc_top {V : Type*} (G : SimpleGraph V) (wt' : V → ℕ) (W : ℕ)
    (hW : ∀ v, wt' v ≤ 2 * W) (htri : HasTriangle G) :
    IsMinTriangleWeight G (truncWeight wt' (Nat.log 2 (2 * W) + 1)) 0 := by
  have hzero : truncWeight wt' (Nat.log 2 (2 * W) + 1) = fun _ => 0 :=
    truncWeight_eq_zero_of_lt_pow fun v =>
      (hW v).trans_lt (Nat.lt_pow_succ_log_self Nat.one_lt_two (2 * W))
  rw [hzero]
  exact ⟨(hasZeroTriangle_zero_weight_iff G).mpr htri, fun _ _ _ _ _ _ => Nat.zero_le _⟩

end Papers.arxiv_2605_08588
