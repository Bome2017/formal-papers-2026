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

public import Papers.arxiv_2611_12525.TreeMeasure

/-!
# Łukasiewicz Forest Bijection for Degree-Valid Ordered Trees

This file provides the generic depth-first preorder Łukasiewicz bijection `forestLukEquiv`
between `p`-tuples of degree-valid `OrderedTree α` of total vertex count `n` and sequences
`Fin n → α` satisfying `walkFirstHit deg p n`.
-/

namespace Papers.arxiv_2611_12525

open scoped BigOperators

public section

private theorem walkSum_take_eq {α : Type*} (deg : α → ℕ) {n : ℕ} (x : Fin n → α) :
    ∀ {k : ℕ}, k ≤ n →
      walkSum deg x k = (((List.ofFn x).take k).map fun v ↦ ((deg v : ℤ) - 1)).sum
  | 0, _ => by simp
  | k + 1, hk => by
    rw [walkSum_succ deg x hk, walkSum_take_eq deg x (Nat.le_of_succ_le hk)]
    have htake : (List.ofFn x).take (k + 1) = (List.ofFn x).take k ++ [x ⟨k, hk⟩] := by
      refine List.ext_getElem (by simp [hk]; omega) fun i hi1 hi2 ↦ ?_
      simp only [List.length_take, List.length_ofFn, Nat.min_eq_left hk] at hi1
      by_cases hik : i < k
      · rw [List.getElem_take, List.getElem_append_left (by simp; omega),
          List.getElem_take, List.getElem_ofFn]
      · have heq : i = k := by omega
        subst heq
        simp [List.getElem_append_right, List.length_take, Nat.min_eq_left (Nat.le_of_succ_le hk)]
    rw [htake, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]

/-- Number of vertices of an `OrderedTree α`. -/
def numVertices {α : Type*} : OrderedTree α → ℕ
  | .node _ cs => 1 + (cs.map numVertices).sum

@[simp]
theorem numVertices_node {α : Type*} (u : α) (cs : List (OrderedTree α)) :
    numVertices (.node u cs) = 1 + (cs.map numVertices).sum := by
  rw [numVertices]

theorem numVertices_mem_lt {α : Type*} {l : α} {cs : List (OrderedTree α)}
    {c : OrderedTree α} (hc : c ∈ cs) : numVertices c < numVertices (.node l cs) := by
  rw [numVertices_node]
  have hle : numVertices c ≤ (cs.map numVertices).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hc)
  omega

/-- An `OrderedTree α` is degree-valid for `deg : α → ℕ` when every node `u` has
exactly `deg u` children. -/
def IsValidDegTree {α : Type*} (deg : α → ℕ) : OrderedTree α → Prop
  | .node u cs => cs.length = deg u ∧ ∀ c ∈ cs, IsValidDegTree deg c

@[simp]
theorem isValidDegTree_node {α : Type*} {deg : α → ℕ} {u : α}
    {cs : List (OrderedTree α)} :
    IsValidDegTree deg (.node u cs) ↔ cs.length = deg u ∧ ∀ c ∈ cs, IsValidDegTree deg c := by
  rw [IsValidDegTree]

/-- Subtype of degree-valid `OrderedTree α`. -/
abbrev ValidDegTree (α : Type*) (deg : α → ℕ) :=
  {t : OrderedTree α // IsValidDegTree deg t}

/-- Depth-first preorder traversal of an `OrderedTree α`. -/
def preorder {α : Type*} : OrderedTree α → List α
  | .node u cs => u :: (cs.map preorder).flatten

@[simp]
theorem preorder_node {α : Type*} (u : α) (cs : List (OrderedTree α)) :
    preorder (.node u cs) = u :: (cs.map preorder).flatten := by
  rw [preorder]

theorem length_preorder {α : Type*} (t : OrderedTree α) :
    (preorder t).length = numVertices t := by
  induction t using OrderedTree.ind with
  | node u cs ih =>
    rw [preorder_node, numVertices_node, List.length_cons, List.length_flatten, List.map_map]
    have hsum : (cs.map (List.length ∘ preorder)).sum = (cs.map numVertices).sum := by
      congr 1; exact List.map_congr_left fun c hc ↦ ih c hc
    rw [hsum, add_comm]

private def lukStep {α : Type*} (deg : α → ℕ) (u : α)
    (acc : List (ValidDegTree α deg)) : Option (List (ValidDegTree α deg)) :=
  if h : deg u ≤ acc.length then
    some (⟨.node u ((acc.take (deg u)).map Subtype.val), isValidDegTree_node.mpr
      ⟨by simp [h], fun c hc ↦ by
        rcases List.mem_map.mp hc with ⟨⟨c, hc'⟩, _, rfl⟩; exact hc'⟩⟩ :: acc.drop (deg u))
  else none

private def parseForest {α : Type*} (deg : α → ℕ) :
    List α → List (ValidDegTree α deg) → Option (List (ValidDegTree α deg))
  | [], acc => some acc
  | u :: us, acc => (parseForest deg us acc).bind (lukStep deg u)

private theorem parseForest_preorder_single {α : Type*} (deg : α → ℕ) :
    ∀ (t : OrderedTree α) (ht : IsValidDegTree deg t)
      (rest : List α) (acc : List (ValidDegTree α deg)),
        parseForest deg (preorder t ++ rest) acc =
          (parseForest deg rest acc).map (fun acc' ↦ ⟨t, ht⟩ :: acc') := by
  intro t
  induction t using OrderedTree.ind with
  | node u cs ih =>
    intro ht rest acc
    have ht' := isValidDegTree_node.mp ht
    have hlist : ∀ (cs' : List (OrderedTree α)) (hcs' : ∀ c ∈ cs', IsValidDegTree deg c)
        (rest' : List α),
        (∀ c ∈ cs', ∀ (hc : IsValidDegTree deg c) r a,
          parseForest deg (preorder c ++ r) a =
            (parseForest deg r a).map (fun acc' ↦ ⟨c, hc⟩ :: acc')) →
        parseForest deg ((cs'.map preorder).flatten ++ rest') acc =
          (parseForest deg rest' acc).map (fun acc' ↦
            (cs'.attach.map fun ⟨c, hc⟩ ↦ ⟨c, hcs' c hc⟩) ++ acc') := by
      intro cs' hcs' rest' hih
      induction cs' with
      | nil => simp
      | cons c cs'' ih' =>
        simp only [List.map_cons, List.flatten_cons, List.append_assoc, List.attach_cons]
        rw [hih c List.mem_cons_self (hcs' c List.mem_cons_self) _ acc]
        rw [ih' (fun d hd ↦ hcs' d (List.mem_cons_of_mem _ hd))
          (fun d hd ↦ hih d (List.mem_cons_of_mem _ hd))]
        cases parseForest deg rest' acc <;> simp [List.map_map, Function.comp_def]
    rw [preorder_node, List.cons_append, parseForest,
      hlist cs ht'.2 rest (fun c hc hc_val ↦ ih c hc hc_val)]
    cases parseForest deg rest acc with
    | none => simp
    | some acc' =>
      simp only [Option.map_some, Option.bind_some, lukStep]
      have hlen : (cs.attach.map fun ⟨c, hc⟩ ↦ (⟨c, ht'.2 c hc⟩ : ValidDegTree α deg)).length =
          deg u := by
        simpa using ht'.1
      split_ifs with h_len
      · congr 1; congr 1
        · apply Subtype.ext; dsimp only; congr 1
          rw [List.take_left' (by simp [hlen]), List.map_map]
          simp [Function.comp_def]
        · exact List.drop_left' (by simp [hlen])
      · exact absurd (by simp [hlen]) h_len

private theorem parseForest_preorder_list {α : Type*} (deg : α → ℕ)
    (ts : List (ValidDegTree α deg)) (rest : List α) (acc : List (ValidDegTree α deg)) :
    parseForest deg ((ts.map fun t ↦ preorder t.1).flatten ++ rest) acc =
      (parseForest deg rest acc).map (fun acc' ↦ ts ++ acc') := by
  induction ts with
  | nil => simp
  | cons t ts' ih =>
    simp only [List.map_cons, List.flatten_cons, List.append_assoc]
    rw [parseForest_preorder_single deg t.1 t.2 _ acc, ih]
    cases parseForest deg rest acc <;> simp

private theorem parseForest_of_cond {α : Type*} (deg : α → ℕ) :
    ∀ (l : List α) (acc : List (ValidDegTree α deg)),
      (∀ (l₁ : List α) (u : α) (l₂ : List α), l = l₁ ++ u :: l₂ →
        (deg u : ℤ) ≤ (acc.length : ℤ) + (l₂.length : ℤ) - (l₂.map (fun v ↦ (deg v : ℤ))).sum) →
      ∃ res : List (ValidDegTree α deg),
        parseForest deg l acc = some res ∧
        (res.length : ℤ) = (acc.length : ℤ) + (l.length : ℤ) - (l.map (fun v ↦ (deg v : ℤ))).sum ∧
        (res.map fun t ↦ preorder t.1).flatten = l ++ (acc.map fun t ↦ preorder t.1).flatten := by
  intro l acc hcond
  induction l with
  | nil => exact ⟨acc, rfl, by simp, by simp⟩
  | cons u us ih =>
    have hus : ∀ l₁ u' l₂, us = l₁ ++ u' :: l₂ →
        (deg u' : ℤ) ≤ (acc.length : ℤ) + (l₂.length : ℤ) - (l₂.map (fun v ↦ (deg v : ℤ))).sum :=
      fun l₁ u' l₂ heq ↦ hcond (u :: l₁) u' l₂ (by simp [heq])
    rcases ih hus with ⟨acc', hparse, hlen, hflat⟩
    have hu_le : (deg u : ℤ) ≤ (acc'.length : ℤ) := by
      rw [hlen]; exact hcond [] u us rfl
    have hu_nat : deg u ≤ acc'.length := by omega
    refine ⟨⟨.node u ((acc'.take (deg u)).map Subtype.val), isValidDegTree_node.mpr
        ⟨by simp [hu_nat], fun c hc ↦ by
          rcases List.mem_map.mp hc with ⟨⟨c, hc'⟩, _, rfl⟩; exact hc'⟩⟩ ::
        acc'.drop (deg u), ?_, ?_, ?_⟩
    · simp [parseForest, hparse, lukStep, hu_nat]
    · simp only [List.length_cons, List.length_drop, List.map_cons, List.sum_cons]
      omega
    · simp only [List.map_cons, List.flatten_cons, preorder_node, List.map_map, Function.comp_def,
        List.cons_append]
      congr 1
      rw [← List.flatten_append,
        ← List.map_append (f := fun t : ValidDegTree α deg ↦ preorder t.1),
        List.take_append_drop, hflat]

private theorem walkFirstHit_of_parseForest {α : Type*} (deg : α → ℕ) {n p : ℕ}
    (_hp : 1 ≤ p) (x : Fin n → α) (res : List (ValidDegTree α deg))
    (hres_len : res.length = p)
    (hres_flat : (res.map fun t ↦ preorder t.1).flatten = List.ofFn x) :
    walkFirstHit deg p n x := by
  have hsum_deg : ∀ (t : OrderedTree α), IsValidDegTree deg t →
      ((preorder t).map fun v ↦ ((deg v : ℤ) - 1)).sum = -1 := by
    intro t
    induction t using OrderedTree.ind with
    | node u cs ih =>
      intro ht
      have ht' := isValidDegTree_node.mp ht
      rw [preorder_node, List.map_cons, List.sum_cons, List.map_flatten, List.sum_flatten,
        List.map_map]
      have hcs : ((cs.map fun c ↦ ((preorder c).map fun v ↦ ((deg v : ℤ) - 1)).sum)).sum =
          -(cs.length : ℤ) := by
        have : (cs.map fun c ↦ ((preorder c).map fun v ↦ ((deg v : ℤ) - 1)).sum) =
            List.replicate cs.length (-1 : ℤ) :=
          List.ext_getElem (by simp) fun i hi _ ↦ by
            simp only [List.length_map] at hi
            simpa using ih cs[i] (List.getElem_mem _) (ht'.2 cs[i] (List.getElem_mem _))
        rw [this, List.sum_replicate, nsmul_eq_mul]; omega
      rw [show (List.map (List.sum ∘ List.map fun v ↦ (deg v : ℤ) - 1) (List.map preorder cs)) =
          cs.map fun c ↦ ((preorder c).map fun v ↦ ((deg v : ℤ) - 1)).sum by
        rw [List.map_map]; rfl, hcs, ht'.1]; omega
  have hfull : walkSum deg x n = -(p : ℤ) := by
    rw [walkSum_eq_sum]
    have h1 : (∑ i : Fin n, ((deg (x i) : ℤ) - 1)) =
        ((List.ofFn x).map fun v ↦ ((deg v : ℤ) - 1)).sum := by
      rw [← List.sum_ofFn]; congr 1; simp [List.ofFn_eq_map]
    rw [h1, ← hres_flat, List.map_flatten, List.sum_flatten, List.map_map]
    have hrep : (res.map (fun t ↦ ((preorder t.1).map fun v ↦ ((deg v : ℤ) - 1)).sum)) =
        List.replicate res.length (-1 : ℤ) :=
      List.ext_getElem (by simp) fun i hi _ ↦ by
        simp only [List.length_map] at hi
        simpa using hsum_deg (res[i]).1 (res[i]).2
    rw [show (List.map (List.sum ∘ List.map fun v ↦ (deg v : ℤ) - 1)
          (List.map (fun t ↦ preorder t.1) res)) =
        res.map (fun t ↦ ((preorder t.1).map fun v ↦ ((deg v : ℤ) - 1)).sum) by
      rw [List.map_map]; rfl, hrep, List.sum_replicate, nsmul_eq_mul, hres_len]; omega
  rw [walkFirstHit_iff]
  refine ⟨hfull, fun k hk ↦ ?_⟩
  rcases Finset.mem_Ico.mp hk with ⟨hk1, hkn⟩
  have hwalk_k : walkSum deg x k = (((List.ofFn x).take k).map fun v ↦ ((deg v : ℤ) - 1)).sum :=
    walkSum_take_eq deg x hkn.le
  have htree_pos : ∀ (t : OrderedTree α), IsValidDegTree deg t → ∀ (m : ℕ),
      1 ≤ m → m < (preorder t).length →
      0 ≤ (((preorder t).take m).map fun v ↦ ((deg v : ℤ) - 1)).sum := by
    intro t
    induction t using OrderedTree.ind with
    | node u cs ih =>
      intro ht m hm1 hm_lt
      have ht' := isValidDegTree_node.mp ht
      rw [preorder_node] at hm_lt ⊢
      cases m with
      | zero => omega
      | succ m' =>
        rw [List.take_succ_cons, List.map_cons, List.sum_cons]
        have hdrop : ∀ (cs' : List (OrderedTree α)) (hcs' : ∀ c ∈ cs', IsValidDegTree deg c)
            (r : ℕ), r < (cs'.map preorder).flatten.length →
            (∀ c ∈ cs', IsValidDegTree deg c → ∀ m, 1 ≤ m → m < (preorder c).length →
              0 ≤ (((preorder c).take m).map fun v ↦ ((deg v : ℤ) - 1)).sum) →
            -(((cs'.length : ℤ) - 1)) ≤
              ((((cs'.map preorder).flatten).take r).map fun v ↦ ((deg v : ℤ) - 1)).sum := by
          intro cs' hcs' r hr_lt hih
          induction cs' generalizing r with
          | nil => simp at hr_lt
          | cons c cs'' ih' =>
            simp only [List.map_cons, List.flatten_cons, List.length_append] at hr_lt ⊢
            by_cases hrc : r < (preorder c).length
            · rw [List.take_append_of_le_length hrc.le]
              rcases Nat.eq_zero_or_pos r with rfl | hrpos
              · simp only [List.take_zero, List.map_nil, List.sum_nil, List.length_cons,
                  Nat.cast_add, Nat.cast_one]
                omega
              · have h0 := hih c List.mem_cons_self (hcs' c List.mem_cons_self) r hrpos hrc
                simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
                omega
            · have hrc' : (preorder c).length ≤ r := by omega
              rw [List.take_append, List.take_of_length_le hrc', List.map_append,
                List.sum_append]
              have hc_sum := hsum_deg c (hcs' c List.mem_cons_self)
              have hr_sub : r - (preorder c).length < (cs''.map preorder).flatten.length := by
                omega
              have ih_rest := ih' (fun d hd ↦ hcs' d (List.mem_cons_of_mem _ hd))
                (r - (preorder c).length) hr_sub
                (fun d hd ↦ hih d (List.mem_cons_of_mem _ hd))
              simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
              omega
        by_cases hm0 : m' = 0
        · subst hm0; simp
          have hpos_len : 0 < (cs.map preorder).flatten.length := by
            simp only [List.length_cons] at hm_lt; omega
          have hcs_ne : cs ≠ [] := by intro h; subst h; simp at hpos_len
          have hdeg_pos : 1 ≤ deg u := by
            rw [← ht'.1]; exact List.length_pos_iff_ne_nil.mpr hcs_ne
          omega
        · have hm'_lt : m' < (cs.map preorder).flatten.length := by
            simp only [List.length_cons] at hm_lt; omega
          have hsub := hdrop cs ht'.2 m' hm'_lt ih
          rw [ht'.1] at hsub
          omega
  have hforest_gt : ∀ (ts : List (ValidDegTree α deg)) (m : ℕ),
      1 ≤ m → m < (ts.map fun t ↦ preorder t.1).flatten.length →
      -(ts.length : ℤ) <
        ((((ts.map fun t ↦ preorder t.1).flatten).take m).map fun v ↦ ((deg v : ℤ) - 1)).sum := by
    intro ts m hm1 hm_lt
    induction ts generalizing m with
    | nil => simp at hm_lt
    | cons t ts' ih' =>
      simp only [List.map_cons, List.flatten_cons, List.length_append] at hm_lt ⊢
      by_cases hmt : m < (preorder t.1).length
      · rw [List.take_append_of_le_length hmt.le]
        have h0 := htree_pos t.1 t.2 m hm1 hmt
        simp only [List.length_cons]; omega
      · have hmt' : (preorder t.1).length ≤ m := by omega
        rw [List.take_append, List.take_of_length_le hmt', List.map_append,
          List.sum_append, hsum_deg t.1 t.2]
        rcases Nat.eq_or_lt_of_le hmt' with heq | hlt
        · have hne : ts' ≠ [] := by
            intro h; subst h; simp only [List.map_nil, List.flatten_nil, List.length_nil,
              add_zero] at hm_lt
            omega
          have hlen_pos : 1 ≤ ts'.length := List.length_pos_iff_ne_nil.mpr hne
          simp only [← heq, Nat.sub_self, List.take_zero, List.map_nil, List.sum_nil,
            List.length_cons, Nat.cast_add, Nat.cast_one]
          omega
        · have ih_rest := ih' (m - (preorder t.1).length) (by omega) (by omega)
          simp only [List.length_cons]; omega
  rw [hwalk_k, ← hres_flat, ← hres_len]
  exact hforest_gt res k hk1 (by rw [hres_flat, List.length_ofFn]; exact hkn)

private theorem walkFirstHit_suffix_cond {α : Type*} (deg : α → ℕ) {p n : ℕ} (hp : 1 ≤ p)
    {x : Fin n → α} (hx : walkFirstHit deg p n x) :
    ∀ (l₁ : List α) (u : α) (l₂ : List α), List.ofFn x = l₁ ++ u :: l₂ →
      (deg u : ℤ) ≤ ((0 : ℕ) : ℤ) + (l₂.length : ℤ) - (l₂.map (fun v ↦ (deg v : ℤ))).sum := by
  intro l₁ u l₂ heq
  let k := l₁.length
  have hkn : k < n := by
    have := congrArg List.length heq
    simp only [List.length_ofFn, List.length_append, List.length_cons] at this
    omega
  have hu : u = x ⟨k, hkn⟩ := by
    have := congrArg (·[k]?) heq
    simp only [List.getElem?_ofFn, hkn, ↓reduceDIte, List.getElem?_append_right (le_rfl),
      Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, k] at this
    exact this.symm
  have hl2 : l₂ = (List.ofFn x).drop (k + 1) := by
    have := congrArg (List.drop (k + 1)) heq
    rw [List.drop_append, List.drop_of_length_le (by simp [k] : l₁.length ≤ k + 1),
      List.nil_append] at this
    have hk1 : k + 1 - l₁.length = 1 := by omega
    rw [hk1, List.drop_succ_cons, List.drop_zero] at this
    exact this.symm
  have hdrop_sum :
      (l₂.length : ℤ) - (l₂.map (fun v ↦ (deg v : ℤ))).sum =
        walkSum deg x (k + 1) - walkSum deg x n := by
    rw [hl2]
    have hfull : (List.ofFn x).length - ((List.ofFn x).map (fun v ↦ (deg v : ℤ))).sum =
        -walkSum deg x n := by
      rw [List.length_ofFn, walkSum_eq_sum]
      have : ((List.ofFn x).map (fun v ↦ (deg v : ℤ))).sum =
          ∑ i : Fin n, (deg (x i) : ℤ) := by
        rw [← List.sum_ofFn]; congr 1; simp [List.ofFn_eq_map]
      rw [this, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      omega
    have hk1_le : k + 1 ≤ n := hkn
    have htake : ((List.ofFn x).take (k + 1)).length -
        (((List.ofFn x).take (k + 1)).map (fun v ↦ (deg v : ℤ))).sum =
        -walkSum deg x (k + 1) := by
      rw [List.length_take_of_le (by simpa using hk1_le), walkSum_take_eq deg x hk1_le]
      have hlen_l : ((List.ofFn x).take (k + 1)).length = k + 1 := by simp [hk1_le]
      have hsub : (((List.ofFn x).take (k + 1)).map (fun v ↦ ((deg v : ℤ) - 1))).sum =
          (((List.ofFn x).take (k + 1)).map (fun v ↦ (deg v : ℤ))).sum - ((k + 1 : ℕ) : ℤ) := by
        clear hfull hk1_le hl2 hu hkn heq
        set l := (List.ofFn x).take (k + 1)
        rw [← hlen_l]
        induction l with
        | nil => simp
        | cons a as ih' =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          omega
      omega
    have hsplit := congrArg (fun z : List α ↦ (z.length : ℤ) - (z.map (fun v ↦ (deg v : ℤ))).sum)
      (List.take_append_drop (k + 1) (List.ofFn x))
    simp only [List.length_append, List.map_append, List.sum_append] at hsplit
    omega
  have hwalk_gt : -(p : ℤ) < walkSum deg x k := by
    rw [walkFirstHit_iff] at hx
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · rw [hk0, walkSum_zero]; omega
    · exact hx.2 k (Finset.mem_Ico.mpr ⟨hkpos, hkn⟩)
  have hstep : walkSum deg x (k + 1) = walkSum deg x k + ((deg u : ℤ) - 1) := by
    rw [walkSum_succ deg x hkn, ← hu]
  rw [walkFirstHit_iff] at hx
  rw [Nat.cast_zero, zero_add, hdrop_sum, hx.1, hstep]; omega

private noncomputable def parseLukForest {α : Type*} (deg : α → ℕ) {p n : ℕ} (hp : 1 ≤ p)
    (x : {x : Fin n → α // walkFirstHit deg p n x}) :
    {res : List (ValidDegTree α deg) //
      res.length = p ∧ (res.map fun t ↦ preorder t.1).flatten = List.ofFn x.1} :=
  let res := (parseForest_of_cond deg (List.ofFn x.1) []
    (walkFirstHit_suffix_cond deg hp x.2)).choose
  have hres := (parseForest_of_cond deg (List.ofFn x.1) []
    (walkFirstHit_suffix_cond deg hp x.2)).choose_spec
  have hres_len : res.length = p := by
    have hsum_full : (List.ofFn x.1).length - ((List.ofFn x.1).map (fun v ↦ (deg v : ℤ))).sum =
        -walkSum deg x.1 n := by
      rw [List.length_ofFn, walkSum_eq_sum]
      have : ((List.ofFn x.1).map (fun v ↦ (deg v : ℤ))).sum =
          ∑ i : Fin n, (deg (x.1 i) : ℤ) := by
        rw [← List.sum_ofFn]; congr 1; simp [List.ofFn_eq_map]
      rw [this, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      omega
    have h2 : (res.length : ℤ) =
        (List.ofFn x.1).length - ((List.ofFn x.1).map (fun v ↦ (deg v : ℤ))).sum := by
      simpa [res] using hres.2.1
    have hwf : walkSum deg x.1 n = -(p : ℤ) := (walkFirstHit_iff deg p n x.1).mp x.2 |>.1
    rw [hsum_full, hwf] at h2
    omega
  ⟨res, hres_len, by simpa [res] using hres.2.2⟩

/-- **Łukasiewicz forest bijection**: for `1 ≤ p`, `p`-tuples of degree-valid `OrderedTree α`
with total vertex count `n` are in bijection with `x : Fin n → α` satisfying
`walkFirstHit deg p n x`, via depth-first preorder traversal. -/
noncomputable def forestLukEquiv (α : Type*) (deg : α → ℕ) {p n : ℕ} (hp : 1 ≤ p) :
    {f : Fin p → ValidDegTree α deg // (∑ i : Fin p, numVertices (f i).1) = n} ≃
      {x : Fin n → α // walkFirstHit deg p n x} where
  toFun f :=
    have hlen : ((List.ofFn fun i : Fin p ↦ preorder (f.1 i).1).flatten).length = n := by
      rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
      simpa [length_preorder] using f.2
    let l := (List.ofFn fun i : Fin p ↦ preorder (f.1 i).1).flatten
    let x : Fin n → α := fun i ↦ l[i.1]'(by rw [hlen]; exact i.2)
    have hofFn : List.ofFn x = l :=
      List.ext_getElem (by simpa [l] using hlen.symm) fun i hi1 hi2 ↦ by simp [x]
    ⟨x, walkFirstHit_of_parseForest deg hp x (List.ofFn f.1) (by simp) (by
      rw [hofFn]; simp [l, List.map_ofFn, Function.comp_def])⟩
  invFun x :=
    let res := parseLukForest deg hp x
    ⟨fun i ↦ res.1[i.1]'(by rw [res.2.1]; exact i.2), by
      have hlen_sum :
          (∑ i : Fin p, numVertices (res.1[i.1]'(by rw [res.2.1]; exact i.2)).1) =
          (res.1.map fun t ↦ preorder t.1).flatten.length := by
        rw [List.length_flatten, List.map_map, ← List.sum_ofFn]
        congr 1; refine List.ext_getElem (by simp [res.2.1]) fun i hi1 hi2 ↦ by
          simp [length_preorder]
      rw [hlen_sum, res.2.2]; simp⟩
  left_inv f := by
    apply Subtype.ext; funext i
    dsimp only
    let l := (List.ofFn fun j : Fin p ↦ preorder (f.1 j).1).flatten
    have hlen : l.length = n := by
      rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
      simpa [length_preorder] using f.2
    let x : Fin n → α := fun j ↦ l[j.1]'(by rw [hlen]; exact j.2)
    have hofFn : List.ofFn x = l :=
      List.ext_getElem (by simpa [l] using hlen.symm) fun j _ _ ↦ by simp [x]
    have hparse1 : parseForest deg l [] = some (List.ofFn f.1) := by
      have := parseForest_preorder_list deg (List.ofFn f.1) [] []
      simpa [l, parseForest, List.map_ofFn, Function.comp_def] using this
    let wf := walkFirstHit_of_parseForest deg hp x (List.ofFn f.1) (by simp)
      (by rw [hofFn]; simp [l, List.map_ofFn, Function.comp_def])
    have hres := Classical.choose_spec (parseForest_of_cond deg (List.ofFn x) []
      (walkFirstHit_suffix_cond deg hp wf))
    have heq : (parseLukForest deg hp ⟨x, wf⟩).1 = List.ofFn f.1 := by
      apply Option.some.inj
      dsimp only [parseLukForest]
      rw [← hres.1, hofFn, hparse1]
    have hget : ∀ (L : List (ValidDegTree α deg)) (hL : L = List.ofFn f.1)
        (hi : i.1 < L.length), L[i.1]'hi = f.1 i := fun L hL hi ↦ by subst hL; simp
    exact hget _ heq _
  right_inv x := by
    apply Subtype.ext; funext i
    dsimp only
    let res := parseLukForest deg hp x
    have hmap : (List.ofFn fun j : Fin p ↦
        preorder (res.1[j.1]'(by rw [res.2.1]; exact j.2)).1) =
        res.1.map (fun t ↦ preorder t.1) := by
      refine List.ext_getElem (by simp [res.2.1]) fun j hj1 hj2 ↦ by simp
    have hflat : (List.ofFn fun j : Fin p ↦
        preorder (res.1[j.1]'(by rw [res.2.1]; exact j.2)).1).flatten = List.ofFn x.1 := by
      rw [hmap]; exact res.2.2
    have hget : ∀ (L : List α) (hL : L = List.ofFn x.1) (hi : i.1 < L.length),
        L[i.1]'hi = x.1 i := fun L hL hi ↦ by subst hL; simp
    exact hget _ hflat _

theorem forestLukEquiv_toFun_preorder {α : Type*} (deg : α → ℕ) {p n : ℕ} (hp : 1 ≤ p)
    (f : {f : Fin p → ValidDegTree α deg // (∑ i : Fin p, numVertices (f i).1) = n}) :
    List.ofFn (forestLukEquiv α deg hp f).1 =
      (List.ofFn fun i : Fin p ↦ preorder (f.1 i).1).flatten := by
  dsimp only [forestLukEquiv, Equiv.coe_fn_mk]
  have hlen : ((List.ofFn fun i : Fin p ↦ preorder (f.1 i).1).flatten).length = n := by
    rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
    simpa [length_preorder] using f.2
  refine List.ext_getElem (by simpa using hlen.symm) fun i hi1 hi2 ↦ by simp

end

end Papers.arxiv_2611_12525
