module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Grigorescu, Ziad Ismaili Alaoui,
   Tamio-Vesa Nakajima, Shayan Shirazi Mofrad, Sebastian Wild, "Space-Efficient Hierholzer for
   Undirected Graphs", arXiv:2608.19081, https://arxiv.org/abs/2608.19081. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19081.SetupPhase

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
# Main Phase Invariant Eq. (1), Section 3.2 Naive Step, and Section 3.3 Batch Scanner

This module formalizes the mathematical structure of the Main Phase (`main.tex` Sections 3.1–3.3)
together with the read-only, automatic-zero-reset Section 3.3 batch-scanning and virtual-edge
compression machine `batchScanMachine n`:

- `batchEdgeMult`: exact edge multiplicity of the batch subgraph `Nᵢ + ... + Nⱼ₋₁` in `G - S`
  (edges `{u, v}` with `i ≤ min (rank u) (rank v) < j`), yielding `Gₖ` for `i = 0, j = k` and
  all of `G - S` for `i = 0, j = n`.
- `rotate_closed_walk_at`, `circuit_touches_batch`: anchoring any non-empty closed walk at a
  visited vertex, and the Section 3.1–3.3 touch lemma showing that every component circuit of
  `(Fᵢ + Nᵢ + ... + Nⱼ₋₁) - Fⱼ` visits at least one vertex in `[i, j)`.
- `naive_phase_step`: explicit formalization of the Section 3.2 single-vertex step (`Fₖ + Nₖ →
  (Cₖ, Fₖ₊₁)`) preserving Eq. (1).
- `batchScanMachine`, `batchScanMachine_executesWithin`: read-only `StepMachine` streaming
  batches `Nᵢ, ..., Nⱼ₋₁` from `G - S` with `≤ 2n` distinct edges (`≤ 4n` odd-weight virtual
  edges) in `O(∑_{k=i}^{j-1} |G.row (order k)| + (j - i))` steps and `O(n)` words, with
  automatic `O(1)`-amortized zero-reset of `cnt` and the progress bound `j < n → n ≤ rowSum`.
-/

public section

open Set
open scoped Graph Sym2 BigOperators

namespace Papers.arxiv_2608_19081

/-! ### 1. Batch Subgraphs `Gₖ` / `Nₖ`, Touch Lemma, and Section 3.2 Naive Step -/

section MainPhaseMath

/-- Multiplicity of unordered edge `{u, v}` in `Nᵢ + ... + Nⱼ₋₁ ⊆ H` (`main.tex` Section 3.1):
equals `H.mult u v` when `i ≤ min (rank u).val (rank v).val < j` and `0` otherwise. -/
def batchEdgeMult {n : ℕ} (H : AdjArrayGraph n) (rank : Fin n → Fin n) (i j : ℕ)
    (u v : Fin n) : ℕ :=
  if i ≤ min (rank u).val (rank v).val ∧ min (rank u).val (rank v).val < j then H.mult u v else 0

/-- `batchEdgeMult` is symmetric in `u` and `v`. -/
theorem batchEdgeMult_symm {n : ℕ} (H : AdjArrayGraph n) (rank : Fin n → Fin n) (i j : ℕ)
    (u v : Fin n) :
    batchEdgeMult H rank i j u v = batchEdgeMult H rank i j v u := by
  simp only [batchEdgeMult, min_comm (rank u).val (rank v).val, H.mult_symm u v]

/-- Additivity of `batchEdgeMult` over contiguous rank intervals `[i, j)` and `[j, k)`. -/
theorem batchEdgeMult_add {n : ℕ} (H : AdjArrayGraph n) (rank : Fin n → Fin n) {i j k : ℕ}
    (hij : i ≤ j) (hjk : j ≤ k) (u v : Fin n) :
    batchEdgeMult H rank i j u v + batchEdgeMult H rank j k u v =
      batchEdgeMult H rank i k u v := by
  simp only [batchEdgeMult]
  set m := min (rank u).val (rank v).val
  by_cases h1 : i ≤ m ∧ m < j
  · rw [ite_eq_left h1, ite_eq_right (by omega),
      ite_eq_left ⟨h1.1, lt_of_lt_of_le h1.2 hjk⟩, add_zero]
  · by_cases h2 : j ≤ m ∧ m < k
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left ⟨le_trans hij h2.1, h2.2⟩, zero_add]
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by omega), add_zero]

/-- On the empty interval `[i, i)`, `batchEdgeMult` is identically `0`. -/
@[simp]
theorem batchEdgeMult_self {n : ℕ} (H : AdjArrayGraph n) (rank : Fin n → Fin n) (i : ℕ)
    (u v : Fin n) :
    batchEdgeMult H rank i i u v = 0 := by
  simp only [batchEdgeMult]
  rw [ite_eq_right (by omega)]

/-- On the full interval `[0, n)`, `batchEdgeMult H rank 0 n u v = H.mult u v`. -/
@[simp]
theorem batchEdgeMult_zero_n {n : ℕ} (H : AdjArrayGraph n) (rank : Fin n → Fin n) (u v : Fin n) :
    batchEdgeMult H rank 0 n u v = H.mult u v := by
  simp only [batchEdgeMult]
  have hlt : min (rank u).val (rank v).val < n := lt_of_le_of_lt (min_le_left _ _) (rank u).isLt
  rw [ite_eq_left ⟨Nat.zero_le _, hlt⟩]

/-- Any non-empty closed valid walk visiting `u` splits into `pre ++ suf` such that `suf ++ pre`
is a closed valid walk starting and ending at `u` with identical edge counts. -/
theorem rotate_closed_walk_at {n : ℕ} {C : List (Fin n × Fin n)} {r u : Fin n}
    (hwalk : IsValidWalk C r r) (hu : u ∈ walkVertices r C) :
    ∃ pre suf : List (Fin n × Fin n),
      C = pre ++ suf ∧
      IsValidWalk (suf ++ pre) u u ∧
      ∀ x y : Fin n, edgeCount (suf ++ pre) x y = edgeCount C x y := by
  have hsplit : ∀ {w : List (Fin n × Fin n)} {s t : Fin n},
      IsValidWalk w s t → u ∈ walkVertices s w →
      ∃ pre suf : List (Fin n × Fin n),
        w = pre ++ suf ∧ IsValidWalk pre s u ∧ IsValidWalk suf u t := by
    intro w
    induction w with
    | nil =>
      intro s t hw hmem
      cases hw
      rw [walkVertices_nil, List.mem_singleton] at hmem
      subst hmem
      exact ⟨[], [], rfl, IsValidWalk.nil u, IsValidWalk.nil u⟩
    | cons e rest ih =>
      intro s t hw hmem
      rcases e with ⟨a, b⟩
      cases hw with
      | cons hrest =>
        rw [walkVertices_cons, List.mem_cons] at hmem
        rcases hmem with rfl | hmem'
        · exact ⟨[], (u, b) :: rest, rfl, IsValidWalk.nil u, IsValidWalk.cons hrest⟩
        · obtain ⟨pre, suf, rfl, hpre, hsuf⟩ := ih hrest hmem'
          exact ⟨(s, b) :: pre, suf, rfl, IsValidWalk.cons hpre, hsuf⟩
  obtain ⟨pre, suf, hEq, hpre, hsuf⟩ := hsplit hwalk hu
  refine ⟨pre, suf, hEq, hsuf.append hpre, fun x y ↦ ?_⟩
  rw [hEq, edgeCount_append, edgeCount_append]; omega

/-- **Batch Touch Lemma (`main.tex` Sections 3.1–3.3)**: if `F` is a forest, `C` is a non-empty
closed valid walk, and every edge `(a, b) ∈ C` not having an endpoint in `[startK, endK)` has
multiplicity bounded by `F` (`edgeCount C x y ≤ edgeCount F x y` whenever neither `x` nor `y` has
rank in `[startK, endK)`), then `C` MUST visit at least one vertex `u` with
`startK ≤ (rank u).val < endK` (and in fact some edge `e ∈ C` has `startK ≤ (rank e.1).val < endK`).
-/
theorem circuit_touches_batch {n : ℕ} {F C : List (Fin n × Fin n)} {r : Fin n}
    (rank : Fin n → Fin n) (startK endK : ℕ)
    (hF : IsForestEdges F) (hCne : C ≠ []) (hCwalk : IsValidWalk C r r)
    (hle : ∀ x y : Fin n,
      ¬ (startK ≤ (rank x).val ∧ (rank x).val < endK) →
      ¬ (startK ≤ (rank y).val ∧ (rank y).val < endK) →
      edgeCount C x y ≤ edgeCount F x y) :
    ∃ e ∈ C, startK ≤ (rank e.1).val ∧ (rank e.1).val < endK := by
  by_contra hnone
  push Not at hnone
  -- Every vertex in `walkVertices r C` is `e.1` of some `e ∈ C` (for a non-empty closed walk!).
  have hvertOut : ∀ v : Fin n, v ∈ walkVertices r C →
      ¬ (startK ≤ (rank v).val ∧ (rank v).val < endK) := by
    intro v hv
    have hexFst : ∀ {w : List (Fin n × Fin n)} {s t : Fin n},
        IsValidWalk w s t → v ∈ walkVertices s w → v = t ∨ ∃ e ∈ w, e.1 = v := by
      intro w
      induction w with
      | nil =>
        intro s t hw hmem
        cases hw
        rw [walkVertices_nil, List.mem_singleton] at hmem
        exact Or.inl hmem
      | cons e rest ih =>
        intro s t hw hmem
        rcases e with ⟨a, b⟩
        cases hw with
        | cons hrest =>
          rw [walkVertices_cons, List.mem_cons] at hmem
          rcases hmem with rfl | hmem'
          · exact Or.inr ⟨(v, b), List.mem_cons_self, rfl⟩
          · rcases ih hrest hmem' with rfl | ⟨e', he', h1⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', h1⟩
    have hexFstClosed : ∃ e ∈ C, e.1 = v := by
      rcases hexFst hCwalk hv with rfl | h1
      · cases hCwalk with
        | nil => exact (hCne rfl).elim
        | cons _ => exact ⟨_, List.mem_cons_self, rfl⟩
      · exact h1
    obtain ⟨e, he, rfl⟩ := hexFstClosed
    intro hIn
    exact Nat.not_lt.mpr (hnone e he hIn.1) hIn.2
  have hleAll : ∀ x y : Fin n, edgeCount C x y ≤ edgeCount F x y := by
    intro x y
    by_cases hpos : 0 < edgeCount C x y
    · obtain ⟨e, he, hsym⟩ := (edgeCount_pos_iff C x y).mp hpos
      obtain ⟨h1, h2⟩ := endpoints_mem_walkVertices hCwalk he
      have hxV : x ∈ walkVertices r C := by
        rcases Sym2.eq_iff.mp hsym with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact h1
        · exact h2
      have hyV : y ∈ walkVertices r C := by
        rcases Sym2.eq_iff.mp hsym with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact h2
        · exact h1
      exact hle x y (hvertOut x hxV) (hvertOut y hyV)
    · omega
  exact hCne (hF.closed_walk_eq_nil hCwalk hleAll)

/-- **Section 3.2 Naive Single-Vertex Step (`main.tex` Section 3.2, Eq. (1))**: given a forest
`F_prev` and previously emitted closed circuits `C_prev` satisfying Eq. (1) up to `k`
(`C_prev + F_prev = G_k`), adding `N_k` and applying the Forest Lemma + Hierholzer produces a
closed walk `C_k` anchored at `order k` and a new forest `F_next` satisfying Eq. (1) up to
`k + 1`. -/
theorem naive_phase_step {n : ℕ} (H : AdjArrayGraph n) (order rank : Fin n → Fin n)
    (hor : ∀ v : Fin n, order (rank v) = v)
    (k : Fin n) (F_prev C_prev N_k : List (Fin n × Fin n))
    (hFprev : IsForestEdges F_prev)
    (hNk : ∀ x y : Fin n, edgeCount N_k x y = batchEdgeMult H rank k.val (k.val + 1) x y)
    (heq1 : ∀ x y : Fin n,
      edgeCount C_prev x y + edgeCount F_prev x y = batchEdgeMult H rank 0 k.val x y) :
    ∃ (C_k F_next : List (Fin n × Fin n)),
      IsForestEdges F_next ∧
      IsValidWalk C_k (order k) (order k) ∧
      ∀ x y : Fin n,
        edgeCount (C_prev ++ C_k) x y + edgeCount F_next x y =
          batchEdgeMult H rank 0 (k.val + 1) x y := by
  let combined := F_prev ++ N_k
  let Hcomb := edgesToAdjArray combined
  let F_next := forestLemmaEdges Hcomb
  obtain ⟨hFnext, hFle, hFeven⟩ := forestLemmaEdges_spec Hcomb
  have hFle' : ∀ x y : Fin n, edgeCount F_next x y ≤ edgeCount combined x y := fun x y ↦ by
    have h := hFle x y; rwa [edgesToAdjArray_mult] at h
  -- Construct an explicit edge list `R` for `combined - F_next` using `F_next`'s forest structure.
  have hSubExists : ∃ R : List (Fin n × Fin n),
      ∀ x y : Fin n, edgeCount R x y + edgeCount F_next x y = edgeCount combined x y := by
    let pairs : List (Fin n × Fin n) :=
      (List.finRange n).flatMap fun u ↦
        ((List.finRange n).filter fun v ↦ decide (u ≤ v)).flatMap fun v ↦
          List.replicate (edgeCount combined u v - edgeCount F_next u v) (u, v)
    refine ⟨pairs, fun x y ↦ ?_⟩
    have hcntPairs : ∀ a b : Fin n, a ≤ b →
        edgeCount pairs a b = edgeCount combined a b - edgeCount F_next a b := by
      intro a b hab
      have hcntFlat : ∀ (l : List (Fin n)) (f : Fin n → List (Fin n × Fin n)),
          edgeCount (l.flatMap f) a b = (l.map fun z ↦ edgeCount (f z) a b).sum := by
        intro l f
        induction l with
        | nil => simp [edgeCount_nil]
        | cons z t ih =>
          rw [List.flatMap_cons, edgeCount_append, List.map_cons, List.sum_cons, ih]
      have hcntRep : ∀ (u v : Fin n) (m : ℕ),
          edgeCount (List.replicate m (u, v)) a b = if s(u, v) = s(a, b) then m else 0 := by
        intro u v m
        induction m with
        | zero => simp [edgeCount_nil]
        | succ m ih =>
          rw [List.replicate_succ, edgeCount_cons, ih]
          split_ifs <;> omega
      dsimp only [pairs]
      rw [hcntFlat, sum_map_finRange]
      have hinner : ∀ u : Fin n,
          (((List.finRange n).filter fun v ↦ decide (u ≤ v)).map fun v ↦
            edgeCount
              (List.replicate (edgeCount combined u v - edgeCount F_next u v) (u, v)) a b).sum =
          if u = a then edgeCount combined a b - edgeCount F_next a b else 0 := by
        intro u
        have hsumFilt : ∀ (vs : List (Fin n)) (g : Fin n → ℕ), vs.Nodup →
            ((vs.filter fun v ↦ decide (u ≤ v)).map g).sum =
              ∑ v ∈ vs.toFinset.filter fun v ↦ u ≤ v, g v := by
          intro vs g hnd
          induction vs with
          | nil => simp
          | cons v rest ih =>
            rw [List.nodup_cons] at hnd
            simp only [List.filter_cons, List.toFinset_cons, Finset.filter_insert]
            have hnot : v ∉ rest.toFinset.filter fun w ↦ u ≤ w := fun hm ↦
              hnd.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
            by_cases huv : u ≤ v
            · simp only [huv, decide_true, ↓reduceIte, List.map_cons, List.sum_cons,
                Finset.sum_insert hnot, ih hnd.2]
            · simp only [huv, decide_false, Bool.false_eq_true, ↓reduceIte, ih hnd.2]
        rw [hsumFilt _ _ (List.nodup_finRange n)]
        have htoFin : (List.finRange n).toFinset = Finset.univ := by
          ext w; simp
        rw [htoFin]
        have hzero : ∀ v ∈ Finset.univ.filter (fun w : Fin n ↦ u ≤ w),
            edgeCount (List.replicate (edgeCount combined u v - edgeCount F_next u v) (u, v)) a b =
              if u = a ∧ v = b then edgeCount combined a b - edgeCount F_next a b else 0 := by
          intro v hv
          have huv : u ≤ v := (Finset.mem_filter.mp hv).2
          rw [hcntRep]
          by_cases hEq : u = a ∧ v = b
          · rcases hEq with ⟨rfl, rfl⟩; simp
          · rw [ite_eq_right hEq, ite_eq_right]
            intro hsym
            rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact hEq ⟨h1, h2⟩
            · have : a = b := le_antisymm hab (h2 ▸ h1 ▸ huv)
              exact hEq ⟨h1.trans this.symm, h2.trans this⟩
        rw [Finset.sum_congr rfl hzero]
        by_cases hua : u = a
        · subst hua
          have hmemB : b ∈ Finset.univ.filter fun w : Fin n ↦ u ≤ w :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab⟩
          rw [ite_eq_left rfl, Finset.sum_eq_single b]
          · simp
          · intro v _ hvb; simp [hvb]
          · intro hnb; exact (hnb hmemB).elim
        · rw [ite_eq_right hua]; exact Finset.sum_eq_zero fun v _ ↦ by simp [hua]
      rw [Finset.sum_congr rfl fun u _ ↦ by rw [hcntFlat, hinner u]]
      simp
    rcases le_total x y with hxy | hyx
    · rw [hcntPairs x y hxy, Nat.sub_add_cancel (hFle' x y)]
    · rw [edgeCount_symm pairs x y, edgeCount_symm F_next x y, edgeCount_symm combined x y,
        hcntPairs y x hyx, Nat.sub_add_cancel (hFle' y x)]
  obtain ⟨R, hRsum⟩ := hSubExists
  have hReven : ∀ v : Fin n, Even (edgeListDegree R v) := by
    intro v
    have hdegR : edgeListDegree R v + edgeListDegree F_next v = edgeListDegree combined v := by
      rw [edgeListDegree_eq_sum_add_self, edgeListDegree_eq_sum_add_self,
        edgeListDegree_eq_sum_add_self]
      have h1 : (∑ u : Fin n, edgeCount R v u) + (∑ u : Fin n, edgeCount F_next v u) =
          ∑ u : Fin n, edgeCount combined v u := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u _ ↦ hRsum v u
      have h2 := hRsum v v
      omega
    have h1 := hFeven v
    rw [edgesToAdjArray_degree] at h1
    have hEq : edgeListDegree combined v - edgeListDegree F_next v = edgeListDegree R v := by omega
    rwa [hEq] at h1
  let wR : List (WeightedEdge n) := R.map fun e ↦ (e.1, e.2, 1)
  have hstripWR : stripWeights wR = R := by
    have haux : ∀ l : List (Fin n × Fin n),
        stripWeights (l.map fun e ↦ (e.1, e.2, 1)) = l := by
      intro l
      induction l with
      | nil => simp [stripWeights_nil]
      | cons e t ih => simp [stripWeights_cons, ih]
    exact haux R
  obtain ⟨sfH, _, hHvalid, hHperm, hHmatch, _⟩ :=
    hierholzerMachine_executesWithin H wR wR.length (le_refl _) (by rw [hstripWR]; exact hReven)
  let cs := (hierholzerMachine n).result sfH
  have hcsCnt : ∀ x y : Fin n,
      edgeCount (cs.flatMap fun c ↦ stripIdWeights c.2) x y = edgeCount R x y := fun x y ↦ by
    simpa [hstripWR] using hierholzer_edgeCount_eq wR cs hHperm hHmatch x y
  -- Every circuit `c ∈ cs` touches `order k`; rotating and concatenating gives `C_k`.
  have hrotAll : ∀ cs' : List (Fin n × List (IdEdge n)),
      (∀ c ∈ cs', c.2 ≠ [] ∧ IsValidWalk (stripIdWeights c.2) c.1 c.1 ∧
        ∀ x y : Fin n,
          ¬ (k.val ≤ (rank x).val ∧ (rank x).val < k.val + 1) →
          ¬ (k.val ≤ (rank y).val ∧ (rank y).val < k.val + 1) →
          edgeCount (stripIdWeights c.2) x y ≤ edgeCount F_prev x y) →
      ∃ W : List (Fin n × Fin n),
        IsValidWalk W (order k) (order k) ∧
        ∀ x y : Fin n,
          edgeCount W x y = edgeCount (cs'.flatMap fun c ↦ stripIdWeights c.2) x y := by
    intro cs'
    induction cs' with
    | nil =>
      intro _
      exact ⟨[], IsValidWalk.nil (order k), fun _ _ ↦ rfl⟩
    | cons c rest ih =>
      intro hcAll
      obtain ⟨hneC, hwalkC, hleC⟩ := hcAll c List.mem_cons_self
      have hneW : stripIdWeights c.2 ≠ [] := fun h0 ↦ hneC (List.eq_nil_of_length_eq_zero (by
        rw [← length_stripIdWeights, h0]; rfl))
      obtain ⟨e, heW, hge, hlt⟩ :=
        circuit_touches_batch rank k.val (k.val + 1) hFprev hneW hwalkC hleC
      have he1Eq : e.1 = order k := by
        have hrk : rank e.1 = k := Fin.ext (by omega)
        rw [← hor e.1, hrk]
      have hmemV : order k ∈ walkVertices c.1 (stripIdWeights c.2) :=
        he1Eq ▸ (endpoints_mem_walkVertices hwalkC heW).1
      obtain ⟨pre, suf, _, hrotW, hrotCnt⟩ := rotate_closed_walk_at hwalkC hmemV
      obtain ⟨Wrest, hWrest, hWrestCnt⟩ := ih fun c' hc' ↦ hcAll c' (List.mem_cons_of_mem c hc')
      refine ⟨(suf ++ pre) ++ Wrest, hrotW.append hWrest, fun x y ↦ ?_⟩
      rw [List.flatMap_cons, edgeCount_append, hrotCnt x y, edgeCount_append, hWrestCnt x y]
  have hcsLe : ∀ c ∈ cs, c.2 ≠ [] ∧ IsValidWalk (stripIdWeights c.2) c.1 c.1 ∧
      ∀ x y : Fin n,
        ¬ (k.val ≤ (rank x).val ∧ (rank x).val < k.val + 1) →
        ¬ (k.val ≤ (rank y).val ∧ (rank y).val < k.val + 1) →
        edgeCount (stripIdWeights c.2) x y ≤ edgeCount F_prev x y := by
    intro c hc
    refine ⟨(hHvalid c hc).1, (hHvalid c hc).2, fun x y hx hy ↦ ?_⟩
    have hleAll : edgeCount (stripIdWeights c.2) x y ≤
        edgeCount (cs.flatMap fun c' ↦ stripIdWeights c'.2) x y := by
      have haux : ∀ (l : List (Fin n × List (IdEdge n))), c ∈ l →
          edgeCount (stripIdWeights c.2) x y ≤
            edgeCount (l.flatMap fun c' ↦ stripIdWeights c'.2) x y := by
        intro l
        induction l with
        | nil => intro h; exact (List.not_mem_nil h).elim
        | cons c₀ t ih =>
          intro hmem
          rw [List.flatMap_cons, edgeCount_append]
          rcases List.mem_cons.mp hmem with rfl | hc'
          · omega
          · have := ih hc'; omega
      exact haux cs hc
    rw [hcsCnt x y] at hleAll
    have hNk0 : edgeCount N_k x y = 0 := by
      rw [hNk x y, batchEdgeMult, ite_eq_right]
      intro ⟨h1, h2⟩
      rcases le_total (rank x).val (rank y).val with hxy | hyx
      · rw [min_eq_left hxy] at h1 h2; exact hx ⟨h1, h2⟩
      · rw [min_eq_right hyx] at h1 h2; exact hy ⟨h1, h2⟩
    have hcomb : edgeCount combined x y = edgeCount F_prev x y := by
      simp only [combined, edgeCount_append, hNk0, add_zero]
    have hRle := hRsum x y
    omega
  obtain ⟨C_k, hCkW, hCkCnt⟩ := hrotAll cs hcsLe
  refine ⟨C_k, F_next, hFnext, hCkW, fun x y ↦ ?_⟩
  rw [edgeCount_append, hCkCnt x y, hcsCnt x y]
  have h1 := hRsum x y
  simp only [combined, edgeCount_append] at h1
  have h2 := heq1 x y
  have h3 := hNk x y
  have hadd := batchEdgeMult_add H rank (Nat.zero_le k.val) (Nat.le_add_right k.val 1) x y
  omega

end MainPhaseMath

/-! ### 2. Section 3.3 Read-Only Batched Virtual-Edge Scanner (`batchScanMachine`) -/

section BatchScanMachine

/-- Input to `batchScanMachine n`: `(order, rank, S_sub, startK)`. -/
abbrev BatchScanInput (n : ℕ) :=
  (Fin n → Fin n) × (Fin n → Fin n) × (Fin n → List (Fin n)) × ℕ

/-- Working-memory state of `batchScanMachine n` (`main.tex` Section 3.3): streams `G - S` for
consecutive vertices `order startK, ..., order (endK - 1)` using a shared zero-reset frequency
table `cnt`, emitting `≤ 4n` odd-weight virtual edges (`≤ 2n` distinct pairs). -/
structure BatchScanState (n : ℕ) where
  /-- First-visit ordering `order`. -/
  order : Fin n → Fin n
  /-- Inverse rank `rank`. -/
  rank : Fin n → Fin n
  /-- Reordered skeleton subsequence `S_sub` of `G`. -/
  sub : Fin n → List (Fin n)
  /-- Current vertex rank `curK` (`startK ≤ curK ≤ n`). -/
  curK : ℕ
  /-- Stage: `0` = stop check / query `rowLen`, `1` = Pass A count `diffRow`, `2` = Pass B compress
  & reset `cnt` to `0`, `3` = halted. -/
  stage : ℕ
  /-- Cached `|G.row (order curK)|`. -/
  rowLen : ℕ
  /-- Current read index into `G.row (order curK)`. -/
  rawIdx : ℕ
  /-- Current two-pointer index into `sub (order curK)`. -/
  subPos : ℕ
  /-- Frequency table reset automatically to `0` after every vertex row. -/
  cnt : Fin n → ℕ
  /-- Deduplicated list of neighbors `v` with `cnt v > 0` in the current row (`|touched| ≤ n`). -/
  touched : List (Fin n)
  /-- Distinct edges accumulated so far in this batch (`≤ 2n`). -/
  distinct : ℕ
  /-- Compressed odd-weight virtual edges accumulated in this batch (`≤ 4n`). -/
  edges : List (WeightedEdge n)

/-- Prefix-free injective word serialization of `BatchScanState n`. -/
def encodeBatchScanState {n : ℕ} (st : BatchScanState n) : List ℕ :=
  [st.curK, st.stage, st.rowLen, st.rawIdx, st.subPos, st.distinct] ++
    encodeFinFun (fun i ↦ (st.order i).val) ++
    encodeFinFun (fun v ↦ (st.rank v).val) ++
    encodeFinList st.sub ++
    encodeFinFun st.cnt ++
    encodeList (st.touched.map Fin.val) ++
    encodeList (encodeWeightedEdgeList st.edges)

/-- `encodeBatchScanState` is injective. -/
theorem encodeBatchScanState_injective {n : ℕ} :
    Function.Injective (@encodeBatchScanState n) := by
  intro s₁ s₂ h
  simp only [encodeBatchScanState, List.cons_append, List.nil_append, List.cons.injEq] at h
  obtain ⟨hck, hst, hrl, hri, hsp, hdi, hrest⟩ := h
  cases s₁ with | mk o₁ r₁ sb₁ ck₁ st₁ rl₁ ri₁ sp₁ c₁ t₁ d₁ e₁ =>
  cases s₂ with | mk o₂ r₂ sb₂ ck₂ st₂ rl₂ ri₂ sp₂ c₂ t₂ d₂ e₂ =>
  simp only at hck hst hrl hri hsp hdi hrest
  subst hck; subst hst; subst hrl; subst hri; subst hsp; subst hdi
  simp only [List.append_assoc] at hrest
  obtain ⟨ho, hrest⟩ := encodeFinFun_append_inj hrest
  obtain ⟨hr, hrest⟩ := encodeFinFun_append_inj hrest
  obtain ⟨hsb, hrest⟩ := encodeFinList_append_inj hrest
  obtain ⟨hc, hrest⟩ := encodeFinFun_append_inj hrest
  obtain ⟨ht, he⟩ := encodeList_append_inj hrest
  have he' : e₁ = e₂ := by
    have h' : encodeList (encodeWeightedEdgeList e₁) ++ [] =
        encodeList (encodeWeightedEdgeList e₂) ++ [] := by simpa using he
    exact encodeWeightedEdgeList_injective (encodeList_append_inj h').1
  have ho' : o₁ = o₂ := funext fun i ↦ Fin.ext (congrFun ho i)
  have hr' : r₁ = r₂ := funext fun v ↦ Fin.ext (congrFun hr v)
  have ht' : t₁ = t₂ := List.map_injective_iff.mpr Fin.val_injective ht
  rw [ho', hr', hsb, hc, ht', he']

/-- Exact word length of `encodeBatchScanState`. -/
theorem length_encodeBatchScanState {n : ℕ} (st : BatchScanState n) :
    (encodeBatchScanState st).length =
      4 * n + (∑ v : Fin n, (st.sub v).length) + st.touched.length + 3 * st.edges.length + 8 := by
  simp only [encodeBatchScanState, List.length_append, List.length_cons, List.length_nil,
    length_encodeFinFun, length_encodeFinList, length_encodeList, List.length_map,
    length_encodeWeightedEdgeList]
  omega

/-- Read-only Section 3.3 batch-scanning `StepMachine`: streams vertices `order curK` from `G - S`
until either `curK = n` or `distinct ≥ n`, compressing each distinct edge multiplicity via
`compressMult` and resetting `cnt` back to `0` after every vertex. -/
@[expose]
def batchScanMachine (n : ℕ) :
    StepMachine n (BatchScanInput n) (ℕ × List (WeightedEdge n)) where
  State := BatchScanState n
  encode := encodeBatchScanState
  encode_injective := encodeBatchScanState_injective
  init inp :=
    { order := inp.1, rank := inp.2.1, sub := inp.2.2.1, curK := inp.2.2.2,
      stage := 0, rowLen := 0, rawIdx := 0, subPos := 0,
      cnt := fun _ ↦ 0, touched := [], distinct := 0, edges := [] }
  isHalted st := decide (st.stage = 3)
  query st :=
    if h : st.curK < n then
      let u := st.order ⟨st.curK, h⟩
      if st.stage = 0 then
        if st.distinct < n then .adjLen u else .none
      else if st.stage = 1 then
        if st.rawIdx < st.rowLen then .adjEntry u st.rawIdx else .none
      else .none
    else .none
  transition st ans :=
    if st.stage = 0 then
      if st.curK < n ∧ st.distinct < n then
        ({ st with stage := 1, rowLen := ans, rawIdx := 0, subPos := 0 }, none)
      else
        ({ st with stage := 3 }, none)
    else if st.stage = 1 then
      if hk : st.curK < n then
        let u := st.order ⟨st.curK, hk⟩
        if st.rawIdx < st.rowLen then
          if hv : ans < n then
            let v : Fin n := ⟨ans, hv⟩
            if hsp : st.subPos < (st.sub u).length then
              if (st.sub u)[st.subPos]'hsp = v then
                ({ st with rawIdx := st.rawIdx + 1, subPos := st.subPos + 1 }, none)
              else if st.curK ≤ (st.rank v).val then
                let cnt' := Function.update st.cnt v (st.cnt v + 1)
                if st.cnt v = 0 then
                  ({ st with
                    rawIdx := st.rawIdx + 1, cnt := cnt',
                    touched := v :: st.touched, distinct := st.distinct + 1 }, none)
                else
                  ({ st with rawIdx := st.rawIdx + 1, cnt := cnt' }, none)
              else
                ({ st with rawIdx := st.rawIdx + 1 }, none)
            else if st.curK ≤ (st.rank v).val then
              let cnt' := Function.update st.cnt v (st.cnt v + 1)
              if st.cnt v = 0 then
                ({ st with
                  rawIdx := st.rawIdx + 1, cnt := cnt',
                  touched := v :: st.touched, distinct := st.distinct + 1 }, none)
              else
                ({ st with rawIdx := st.rawIdx + 1, cnt := cnt' }, none)
            else
              ({ st with rawIdx := st.rawIdx + 1 }, none)
          else
            ({ st with rawIdx := st.rawIdx + 1 }, none)
        else
          ({ st with stage := 2 }, none)
      else
        ({ st with stage := 3 }, none)
    else if st.stage = 2 then
      if hk : st.curK < n then
        let u := st.order ⟨st.curK, hk⟩
        match st.touched with
        | [] =>
          ({ st with stage := 0, curK := st.curK + 1, rowLen := 0, rawIdx := 0, subPos := 0 }, none)
        | v :: rest =>
          ({ st with
            touched := rest,
            cnt := Function.update st.cnt v 0,
            edges := compressMult u v (st.cnt v) ++ st.edges }, none)
      else
        ({ st with stage := 3 }, none)
    else (st, none)
  result st := (st.curK, st.edges)

private theorem diffRow_length_le {n : ℕ} (r s : List (Fin n)) :
    (diffRow r s).length ≤ r.length := by
  induction r generalizing s with
  | nil => simp [diffRow_nil_left]
  | cons x t ih =>
    cases s with
    | nil => simp [diffRow_nil_right]
    | cons y ys =>
      rw [diffRow_cons_cons]
      split_ifs
      · have := ih ys; simp; omega
      · have := ih (y :: ys); simp; omega

private theorem batchScan_passA {n : ℕ} (G : AdjArrayGraph n)
    (order rank : Fin n → Fin n) (sub : Fin n → List (Fin n)) (k : Fin n)
    (edges : List (WeightedEdge n)) :
    let u := order k
    ∀ (rem : ℕ) (rawIdx subPos distinct : ℕ) (cnt : Fin n → ℕ) (touched : List (Fin n)),
      rawIdx + rem = (G.row u).length →
      touched.Nodup →
      (∀ v : Fin n, v ∈ touched ↔ 0 < cnt v) →
      (∀ v ∈ touched, k.val ≤ (rank v).val) →
      let s0 : BatchScanState n :=
        { order := order, rank := rank, sub := sub, curK := k.val, stage := 1,
          rowLen := (G.row u).length, rawIdx := rawIdx, subPos := subPos,
          cnt := cnt, touched := touched, distinct := distinct, edges := edges }
      ∃ cnt' touched' distinct',
        (batchScanMachine n).run G (rem + 1) s0 =
          ({ s0 with
            stage := 2, rawIdx := (G.row u).length,
            subPos := subPos + ((G.row u).drop rawIdx).length -
              (diffRow ((G.row u).drop rawIdx) ((sub u).drop subPos)).length,
            cnt := cnt', touched := touched', distinct := distinct' }, []) ∧
        touched'.Nodup ∧
        (∀ v : Fin n, v ∈ touched' ↔ 0 < cnt' v) ∧
        (∀ v ∈ touched', k.val ≤ (rank v).val) ∧
        (∀ v : Fin n, cnt' v = cnt v +
          if k.val ≤ (rank v).val then
            (diffRow ((G.row u).drop rawIdx) ((sub u).drop subPos)).count v
          else 0) ∧
        distinct' = distinct + (touched'.length - touched.length) ∧
        touched.length ≤ touched'.length ∧
        touched'.length ≤ touched.length + rem ∧
        ∀ t ≤ rem + 1,
          let st := ((batchScanMachine n).run G t s0).1
          st.sub = sub ∧ st.edges = edges ∧ st.touched.length ≤ n := by
  intro u rem
  induction rem with
  | zero =>
    intro rawIdx subPos distinct cnt touched hlen hnd hiff hkge
    have hraw : rawIdx = (G.row u).length := by omega
    subst hraw
    let s0 : BatchScanState n :=
      { order := order, rank := rank, sub := sub, curK := k.val, stage := 1,
        rowLen := (G.row u).length, rawIdx := (G.row u).length, subPos := subPos,
        cnt := cnt, touched := touched, distinct := distinct, edges := edges }
    have hnot : (batchScanMachine n).isHalted s0 = false := by simp [batchScanMachine, s0]
    have hstep : (batchScanMachine n).transition s0
        (G.answer ((batchScanMachine n).query s0)) = ({ s0 with stage := 2 }, none) := by
      simp [batchScanMachine, s0, k.isLt]
    have hdropNil : (G.row u).drop (G.row u).length = [] := by simp
    have hlenT : touched.length ≤ n := list_length_le_of_nodup_fin hnd
    refine ⟨cnt, touched, distinct, ?_, hnd, hiff, hkge, fun v ↦ ?_, by omega, le_refl _,
      le_refl _, fun t ht ↦ ?_⟩
    · rw [Nat.zero_add, StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
      change ({ s0 with stage := 2 }, []) = _
      simp only [s0, hdropNil, diffRow_nil_left, List.length_nil, add_zero]; rfl
    · rw [hdropNil, diffRow_nil_left]; simp
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
      · exact ⟨rfl, rfl, hlenT⟩
      · rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
        exact ⟨rfl, rfl, hlenT⟩
  | succ rem ih =>
    intro rawIdx subPos distinct cnt touched hlen hnd hiff hkge
    have hrawLt : rawIdx < (G.row u).length := by omega
    let v : Fin n := (G.row u)[rawIdx]'hrawLt
    let s0 : BatchScanState n :=
      { order := order, rank := rank, sub := sub, curK := k.val, stage := 1,
        rowLen := (G.row u).length, rawIdx := rawIdx, subPos := subPos,
        cnt := cnt, touched := touched, distinct := distinct, edges := edges }
    have hnot : (batchScanMachine n).isHalted s0 = false := by simp [batchScanMachine, s0]
    have hq : G.answer ((batchScanMachine n).query s0) = v.val := by
      have hq1 : (batchScanMachine n).query s0 = .adjEntry u rawIdx := by
        simp [batchScanMachine, s0, k.isLt, hrawLt, u]
      rw [hq1, AdjArrayGraph.answer_adjEntry_of_lt G u hrawLt]
    have hdropG : (G.row u).drop rawIdx = v :: (G.row u).drop (rawIdx + 1) :=
      List.drop_eq_getElem_cons hrawLt
    have hlenT : touched.length ≤ n := list_length_le_of_nodup_fin hnd
    by_cases hmatch : ∃ hsp : subPos < (sub u).length, (sub u)[subPos]'hsp = v
    · obtain ⟨hsp, hsubEq⟩ := hmatch
      have hdropS : (sub u).drop subPos = v :: (sub u).drop (subPos + 1) := by
        rw [List.drop_eq_getElem_cons hsp, hsubEq]
      have hdiffEq : diffRow ((G.row u).drop rawIdx) ((sub u).drop subPos) =
          diffRow ((G.row u).drop (rawIdx + 1)) ((sub u).drop (subPos + 1)) := by
        rw [hdropG, hdropS, diffRow_cons_cons, ite_eq_left rfl]
      let s1 : BatchScanState n := { s0 with rawIdx := rawIdx + 1, subPos := subPos + 1 }
      have hstep : (batchScanMachine n).transition s0
          (G.answer ((batchScanMachine n).query s0)) = (s1, none) := by
        rw [hq]
        simp [batchScanMachine, s0, s1, k.isLt, hrawLt, v.isLt, hsp, hsubEq, u]
      obtain ⟨cnt', touched', distinct', hr, hnd', hiff', hkge', hcnt', hdi', hle1, hle2, hsp'⟩ :=
        ih (rawIdx + 1) (subPos + 1) distinct cnt touched (by omega) hnd hiff hkge
      refine ⟨cnt', touched', distinct', ?_, hnd', hiff', hkge', fun w ↦ ?_, hdi', hle1,
        by omega, fun t ht ↦ ?_⟩
      · rw [Nat.add_right_comm, StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
        dsimp only; rw [hr]
        have hlenDrop : ((G.row u).drop rawIdx).length =
            ((G.row u).drop (rawIdx + 1)).length + 1 := by rw [hdropG, List.length_cons]
        have hdiffLe : (diffRow ((G.row u).drop (rawIdx + 1)) ((sub u).drop (subPos + 1))).length ≤
            ((G.row u).drop (rawIdx + 1)).length := diffRow_length_le _ _
        simp only [hdiffEq, hlenDrop]
        congr 1; congr 1; omega
      · rw [hdiffEq]; exact hcnt' w
      · cases t with
        | zero => exact ⟨rfl, rfl, hlenT⟩
        | succ t' =>
          rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
          dsimp only; exact hsp' t' (by omega)
    · have hdiffEq : diffRow ((G.row u).drop rawIdx) ((sub u).drop subPos) =
          v :: diffRow ((G.row u).drop (rawIdx + 1)) ((sub u).drop subPos) := by
        rw [hdropG]
        by_cases hsp : subPos < (sub u).length
        · have hne : (sub u)[subPos]'hsp ≠ v := fun hEq ↦ hmatch ⟨hsp, hEq⟩
          rw [List.drop_eq_getElem_cons hsp, diffRow_cons_cons, ite_eq_right (Ne.symm hne)]
        · rw [List.drop_of_length_le (not_lt.mp hsp), diffRow_nil_right, diffRow_nil_right]
      have hlenDrop : ((G.row u).drop rawIdx).length =
          ((G.row u).drop (rawIdx + 1)).length + 1 := by rw [hdropG, List.length_cons]
      have hdiffLe : (diffRow ((G.row u).drop (rawIdx + 1)) ((sub u).drop subPos)).length ≤
          ((G.row u).drop (rawIdx + 1)).length := diffRow_length_le _ _
      by_cases hkr : k.val ≤ (rank v).val
      · let cnt1 := Function.update cnt v (cnt v + 1)
        by_cases hc0 : cnt v = 0
        · have hvNot : v ∉ touched := fun hm ↦ by have := (hiff v).mp hm; omega
          let s1 : BatchScanState n :=
            { s0 with
              rawIdx := rawIdx + 1, cnt := cnt1, touched := v :: touched,
              distinct := distinct + 1 }
          have hstep : (batchScanMachine n).transition s0
              (G.answer ((batchScanMachine n).query s0)) = (s1, none) := by
            rw [hq]
            by_cases hsp : subPos < (sub u).length
            · have hne : (sub u)[subPos]'hsp ≠ v := fun hEq ↦ hmatch ⟨hsp, hEq⟩
              simp [batchScanMachine, s0, s1, k.isLt, hrawLt, v.isLt, hsp, hne, hkr, hc0, cnt1, u]
            · simp [batchScanMachine, s0, s1, k.isLt, hrawLt, v.isLt, hsp, hkr, hc0, cnt1, u]
          have hiff1 : ∀ w : Fin n, w ∈ v :: touched ↔ 0 < cnt1 w := by
            intro w; rw [List.mem_cons]
            by_cases hwv : w = v
            · subst hwv; simp [cnt1, Function.update_self]
            · simp [cnt1, hwv, hiff w]
          have hkge1 : ∀ w ∈ v :: touched, k.val ≤ (rank w).val := by
            intro w hw; rcases List.mem_cons.mp hw with rfl | hw'
            · exact hkr
            · exact hkge w hw'
          obtain ⟨cnt', touched', distinct', hr, hnd', hiff', hkge', hcnt', hdi',
            hle1, hle2, hsp'⟩ :=
            ih (rawIdx + 1) subPos (distinct + 1) cnt1 (v :: touched) (by omega)
              (List.nodup_cons.mpr ⟨hvNot, hnd⟩) hiff1 hkge1
          refine ⟨cnt', touched', distinct', ?_, hnd', hiff', hkge', fun w ↦ ?_,
            by simp only [List.length_cons] at hdi' hle1; omega,
            by simp only [List.length_cons] at hle1; omega,
            by simp only [List.length_cons] at hle2; omega, fun t ht ↦ ?_⟩
          · rw [Nat.add_right_comm, StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
            dsimp only; rw [hr]
            congr 1; congr 1; rw [hdiffEq, List.length_cons, hlenDrop]; omega
          · simp only [hcnt' w, hdiffEq, List.count_cons, beq_iff_eq]
            by_cases hwv : w = v
            · subst w; simp [cnt1, Function.update_self, hkr]; omega
            · rw [ite_eq_right (Ne.symm hwv)]
              simp only [cnt1, Function.update_of_ne hwv]; split_ifs <;> omega
          · cases t with
            | zero => exact ⟨rfl, rfl, hlenT⟩
            | succ t' =>
              rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
              dsimp only; exact hsp' t' (by omega)
        · let s1 : BatchScanState n := { s0 with rawIdx := rawIdx + 1, cnt := cnt1 }
          have hstep : (batchScanMachine n).transition s0
              (G.answer ((batchScanMachine n).query s0)) = (s1, none) := by
            rw [hq]
            by_cases hsp : subPos < (sub u).length
            · have hne : (sub u)[subPos]'hsp ≠ v := fun hEq ↦ hmatch ⟨hsp, hEq⟩
              simp [batchScanMachine, s0, s1, k.isLt, hrawLt, v.isLt, hsp, hne, hkr, hc0, cnt1, u]
            · simp [batchScanMachine, s0, s1, k.isLt, hrawLt, v.isLt, hsp, hkr, hc0, cnt1, u]
          have hiff1 : ∀ w : Fin n, w ∈ touched ↔ 0 < cnt1 w := by
            intro w
            by_cases hwv : w = v
            · subst w; simp [cnt1, Function.update_self, hiff v, Nat.pos_of_ne_zero hc0]
            · simp [cnt1, Function.update_of_ne hwv, hiff w]
          obtain ⟨cnt', touched', distinct', hr, hnd', hiff', hkge', hcnt', hdi',
            hle1, hle2, hsp'⟩ :=
            ih (rawIdx + 1) subPos distinct cnt1 touched (by omega) hnd hiff1 hkge
          refine ⟨cnt', touched', distinct', ?_, hnd', hiff', hkge', fun w ↦ ?_, hdi', hle1,
            by omega, fun t ht ↦ ?_⟩
          · rw [Nat.add_right_comm, StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
            dsimp only; rw [hr]
            congr 1; congr 1; rw [hdiffEq, List.length_cons, hlenDrop]; omega
          · simp only [hcnt' w, hdiffEq, List.count_cons, beq_iff_eq]
            by_cases hwv : w = v
            · subst w; simp [cnt1, Function.update_self, hkr]; omega
            · rw [ite_eq_right (Ne.symm hwv)]
              simp only [cnt1, Function.update_of_ne hwv]; split_ifs <;> omega
          · cases t with
            | zero => exact ⟨rfl, rfl, hlenT⟩
            | succ t' =>
              rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
              dsimp only; exact hsp' t' (by omega)
      · let s1 : BatchScanState n := { s0 with rawIdx := rawIdx + 1 }
        have hstep : (batchScanMachine n).transition s0
            (G.answer ((batchScanMachine n).query s0)) = (s1, none) := by
          rw [hq]
          by_cases hsp : subPos < (sub u).length
          · have hne : (sub u)[subPos]'hsp ≠ v := fun hEq ↦ hmatch ⟨hsp, hEq⟩
            simp [batchScanMachine, s0, s1, k.isLt, hrawLt, v.isLt, hsp, hne, hkr, u]
          · simp [batchScanMachine, s0, s1, k.isLt, hrawLt, v.isLt, hsp, hkr, u]
        obtain ⟨cnt', touched', distinct', hr, hnd', hiff', hkge', hcnt', hdi', hle1, hle2, hsp'⟩ :=
          ih (rawIdx + 1) subPos distinct cnt touched (by omega) hnd hiff hkge
        refine ⟨cnt', touched', distinct', ?_, hnd', hiff', hkge', fun w ↦ ?_, hdi', hle1,
          by omega, fun t ht ↦ ?_⟩
        · rw [Nat.add_right_comm, StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
          dsimp only; rw [hr]
          congr 1; congr 1; rw [hdiffEq, List.length_cons, hlenDrop]; omega
        · simp only [hcnt' w, hdiffEq, List.count_cons, beq_iff_eq]
          by_cases hwv : w = v
          · subst w; rw [ite_eq_right hkr, ite_eq_right hkr]
          · rw [ite_eq_right (Ne.symm hwv)]; split_ifs <;> omega
        · cases t with
          | zero => exact ⟨rfl, rfl, hlenT⟩
          | succ t' =>
            rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
            dsimp only; exact hsp' t' (by omega)

private theorem batchScan_passB {n : ℕ} (G : AdjArrayGraph n)
    (order rank : Fin n → Fin n) (sub : Fin n → List (Fin n)) (k : Fin n)
    (rowLen rawIdx subPos distinct : ℕ) :
    let u := order k
    ∀ (touched : List (Fin n)) (cnt : Fin n → ℕ) (edges : List (WeightedEdge n)),
      touched.Nodup →
      (∀ v : Fin n, v ∈ touched ↔ 0 < cnt v) →
      (∀ v ∈ touched, k.val ≤ (rank v).val) →
      let s0 : BatchScanState n :=
        { order := order, rank := rank, sub := sub, curK := k.val, stage := 2,
          rowLen := rowLen, rawIdx := rawIdx, subPos := subPos,
          cnt := cnt, touched := touched, distinct := distinct, edges := edges }
      ∃ edges' : List (WeightedEdge n),
        (batchScanMachine n).run G (touched.length + 1) s0 =
          ({ s0 with
            stage := 0, curK := k.val + 1, rowLen := 0, rawIdx := 0, subPos := 0,
            cnt := fun _ ↦ 0, touched := [], edges := edges' }, []) ∧
        edges'.length ≤ edges.length + 2 * touched.length ∧
        (∀ e ∈ edges', e ∈ edges ∨
          (e.1 = u ∧ e.2.1 ∈ touched ∧ Odd e.2.2 ∧ 0 < e.2.2)) ∧
        (∀ x y : Fin n,
          weightedEdgeCount edges' x y = weightedEdgeCount edges x y +
            (touched.map fun v ↦ if s(u, v) = s(x, y) then cnt v else 0).sum) ∧
        ∀ t ≤ touched.length + 1,
          let st := ((batchScanMachine n).run G t s0).1
          st.sub = sub ∧ st.touched.length ≤ touched.length ∧
            st.edges.length ≤ edges.length + 2 * touched.length := by
  intro u touched
  induction touched with
  | nil =>
    intro cnt edges _ hiff _
    have hcnt0 : cnt = fun _ ↦ 0 := funext fun v ↦ by
      by_contra hne
      exact List.not_mem_nil ((hiff v).mpr (Nat.pos_of_ne_zero hne))
    let s0 : BatchScanState n :=
      { order := order, rank := rank, sub := sub, curK := k.val, stage := 2,
        rowLen := rowLen, rawIdx := rawIdx, subPos := subPos,
        cnt := cnt, touched := [], distinct := distinct, edges := edges }
    have hnot : (batchScanMachine n).isHalted s0 = false := by simp [batchScanMachine, s0]
    have hstep : (batchScanMachine n).transition s0
        (G.answer ((batchScanMachine n).query s0)) =
        ({ s0 with stage := 0, curK := k.val + 1, rowLen := 0, rawIdx := 0, subPos := 0 },
          none) := by
      simp [batchScanMachine, s0, k.isLt]
    refine ⟨edges, ?_, by simp, fun e he ↦ Or.inl he, fun x y ↦ by simp, fun t ht ↦ ?_⟩
    · rw [List.length_nil, Nat.zero_add, StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
      change ({ s0 with stage := 0, curK := k.val + 1, rowLen := 0, rawIdx := 0, subPos := 0 }, [])
        = _
      simp only [s0, hcnt0]; rfl
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by simpa using ht) with rfl | rfl
      · exact ⟨rfl, le_refl 0, le_refl _⟩
      · rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
        exact ⟨rfl, le_refl 0, le_refl _⟩
  | cons v rest ih =>
    intro cnt edges hnd hiff hkge
    rw [List.nodup_cons] at hnd
    let s0 : BatchScanState n :=
      { order := order, rank := rank, sub := sub, curK := k.val, stage := 2,
        rowLen := rowLen, rawIdx := rawIdx, subPos := subPos,
        cnt := cnt, touched := v :: rest, distinct := distinct, edges := edges }
    have hnot : (batchScanMachine n).isHalted s0 = false := by simp [batchScanMachine, s0]
    let cnt1 := Function.update cnt v 0
    let edges1 := compressMult u v (cnt v) ++ edges
    let s1 : BatchScanState n := { s0 with touched := rest, cnt := cnt1, edges := edges1 }
    have hstep : (batchScanMachine n).transition s0
        (G.answer ((batchScanMachine n).query s0)) = (s1, none) := by
      simp [batchScanMachine, s0, s1, k.isLt, u, cnt1, edges1]
    have hiff1 : ∀ w : Fin n, w ∈ rest ↔ 0 < cnt1 w := by
      intro w
      by_cases hwv : w = v
      · subst hwv; simp [cnt1, Function.update_self, hnd.1]
      · simp [cnt1, ← hiff w, hwv]
    have hkge1 : ∀ w ∈ rest, k.val ≤ (rank w).val := fun w hw ↦
      hkge w (List.mem_cons_of_mem v hw)
    obtain ⟨edges', hr, hlen', hmem', hwc', hsp'⟩ := ih cnt1 edges1 hnd.2 hiff1 hkge1
    have hlenComp : (compressMult u v (cnt v)).length ≤ 2 := length_compressMult_le u v (cnt v)
    have hwcComp : ∀ x y : Fin n,
        weightedEdgeCount (compressMult u v (cnt v)) x y =
          if s(u, v) = s(x, y) then cnt v else 0 := by
      intro x y
      have haux : ∀ l : List (WeightedEdge n), (∀ e ∈ l, e.1 = u ∧ e.2.1 = v) →
          weightedEdgeCount l x y =
            if s(u, v) = s(x, y) then (l.map fun e ↦ e.2.2).sum else 0 := by
        intro l hl
        induction l with
        | nil => simp [weightedEdgeCount_nil]
        | cons e t ihL =>
          obtain ⟨h1, h2⟩ := hl e List.mem_cons_self
          rw [weightedEdgeCount_cons, h1, h2, ihL fun z hz ↦ hl z (List.mem_cons_of_mem e hz),
            List.map_cons, List.sum_cons]
          split_ifs <;> omega
      rw [haux _ fun e he ↦ ⟨(mem_compressMult u v _ he).1, (mem_compressMult u v _ he).2.1⟩,
        sum_weight_compressMult]
    refine ⟨edges', ?_, ?_, fun e he ↦ ?_, fun x y ↦ ?_, fun t ht ↦ ?_⟩
    · rw [List.length_cons, Nat.add_right_comm, StepMachine.run_succ_of_not_halted _ _ _ hnot,
        hstep]
      dsimp only; exact hr
    · simp only [edges1, List.length_append, List.length_cons] at hlen' ⊢; omega
    · rcases hmem' e he with h1 | ⟨h1, h2, h3, h4⟩
      · rw [List.mem_append] at h1
        rcases h1 with hc | heOld
        · obtain ⟨ha, hb, hodd, hpos⟩ := mem_compressMult u v (cnt v) hc
          exact Or.inr ⟨ha, hb ▸ List.mem_cons_self, hodd, hpos⟩
        · exact Or.inl heOld
      · exact Or.inr ⟨h1, List.mem_cons_of_mem v h2, h3, h4⟩
    · rw [hwc' x y, weightedEdgeCount_append, hwcComp x y, List.map_cons, List.sum_cons]
      have hrestEq : (rest.map fun w ↦ if s(u, w) = s(x, y) then cnt1 w else 0) =
          rest.map fun w ↦ if s(u, w) = s(x, y) then cnt w else 0 := by
        refine List.map_congr_left fun w hw ↦ ?_
        have hwv : w ≠ v := fun hEq ↦ hnd.1 (hEq ▸ hw)
        dsimp only [cnt1]; rw [Function.update_of_ne hwv]
      rw [hrestEq]; omega
    · cases t with
      | zero => exact ⟨rfl, le_refl _, by change edges.length ≤ _; omega⟩
      | succ t' =>
        rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
        dsimp only
        obtain ⟨h1, h2, h3⟩ := hsp' t' (by simp only [List.length_cons] at ht; omega)
        dsimp only [s1, s0, edges1] at h1 h2 h3 ⊢
        simp only [List.length_append, List.length_cons] at h2 h3 ⊢
        exact ⟨h1, by omega, by omega⟩

private theorem batchScan_row_wc {n : ℕ} (H : AdjArrayGraph n)
    (order rank : Fin n → Fin n) (hro : ∀ i : Fin n, rank (order i) = i)
    (hor : ∀ v : Fin n, order (rank v) = v) (k : Fin n)
    (touched1 : List (Fin n)) (cnt1 : Fin n → ℕ)
    (hnd1 : touched1.Nodup) (hiff1 : ∀ v : Fin n, v ∈ touched1 ↔ 0 < cnt1 v)
    (hcnt1Eq : ∀ v : Fin n, cnt1 v = if k.val ≤ (rank v).val then H.mult (order k) v else 0)
    (x y : Fin n) :
    (touched1.map fun v ↦ if s(order k, v) = s(x, y) then cnt1 v else 0).sum =
      batchEdgeMult H rank k.val (k.val + 1) x y := by
  let u := order k
  have hsumT : (touched1.map fun v ↦ if s(u, v) = s(x, y) then cnt1 v else 0).sum =
      ∑ v : Fin n, if s(u, v) = s(x, y) then cnt1 v else 0 := by
    have h1 : ∀ l : List (Fin n), l.Nodup →
        (l.map fun v ↦ if s(u, v) = s(x, y) then cnt1 v else 0).sum =
          ∑ v ∈ l.toFinset, if s(u, v) = s(x, y) then cnt1 v else 0 := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t ihL =>
        rw [List.nodup_cons] at hl
        rw [List.map_cons, List.sum_cons, List.toFinset_cons,
          Finset.sum_insert (fun hm ↦ hl.1 (List.mem_toFinset.mp hm)), ihL hl.2]
    rw [h1 touched1 hnd1]
    refine Finset.sum_subset (Finset.subset_univ _) fun v _ hvNot ↦ ?_
    have hc0 : cnt1 v = 0 := by
      by_contra hne
      exact hvNot (List.mem_toFinset.mpr ((hiff1 v).mpr (Nat.pos_of_ne_zero hne)))
    simp [hc0]
  rw [hsumT]
  simp only [batchEdgeMult]
  by_cases huIn : x = u ∨ y = u
  · have hexW : ∃ w : Fin n, s(x, y) = s(u, w) := by
      rcases huIn with rfl | rfl
      · exact ⟨y, rfl⟩
      · exact ⟨x, Sym2.eq_swap⟩
    obtain ⟨w, hsymW⟩ := hexW
    have hsumOnlyW : (∑ v : Fin n, if s(u, v) = s(x, y) then cnt1 v else 0) = cnt1 w := by
      rw [Finset.sum_eq_single w]
      · rw [ite_eq_left hsymW.symm]
      · intro v _ hvw
        rw [ite_eq_right]
        intro hEq
        have h2 : s(u, v) = s(u, w) := hEq.trans hsymW
        rcases Sym2.eq_iff.mp h2 with ⟨_, hEqV⟩ | ⟨hEq1, hEq2⟩
        · exact hvw hEqV
        · exact hvw (hEq2.trans hEq1)
      · intro hnw; exact (hnw (Finset.mem_univ w)).elim
    rw [hsumOnlyW, hcnt1Eq w]
    have hmultEq : H.mult u w = H.mult x y := by
      rcases Sym2.eq_iff.mp hsymW with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact H.mult_symm _ _
    have hminEq : min (rank x).val (rank y).val = min k.val (rank w).val := by
      rcases Sym2.eq_iff.mp hsymW with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [u, hro k]
      · rw [min_comm]; simp [u, hro k]
    rw [hmultEq, hminEq]
    by_cases hkw : k.val ≤ (rank w).val
    · rw [ite_eq_left hkw, min_eq_left hkw, ite_eq_left ⟨le_refl _, Nat.lt_succ_self _⟩]
    · rw [ite_eq_right hkw, min_eq_right (le_of_not_ge hkw), ite_eq_right (by omega)]
  · have hzeroL : (∑ v : Fin n, if s(u, v) = s(x, y) then cnt1 v else 0) = 0 := by
      refine Finset.sum_eq_zero fun v _ ↦ ite_eq_right fun hEq ↦ ?_
      rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact huIn (Or.inl h1.symm)
      · exact huIn (Or.inr h2.symm)
    have hneX : (rank x).val ≠ k.val := fun hEq ↦
      huIn (Or.inl (by dsimp only [u]; rw [← hor x, show rank x = k from Fin.ext hEq]))
    have hneY : (rank y).val ≠ k.val := fun hEq ↦
      huIn (Or.inr (by dsimp only [u]; rw [← hor y, show rank y = k from Fin.ext hEq]))
    have hneMin : min (rank x).val (rank y).val ≠ k.val := by
      rcases le_total (rank x).val (rank y).val with h | h
      · rwa [min_eq_left h]
      · rwa [min_eq_right h]
    rw [hzeroL, ite_eq_right (by omega)]

private theorem batchScan_one_row {n : ℕ} (G : AdjArrayGraph n)
    (order rank : Fin n → Fin n) (sub : Fin n → List (Fin n))
    (hro : ∀ i : Fin n, rank (order i) = i) (hor : ∀ v : Fin n, order (rank v) = v)
    (hsub : ∀ v : Fin n, (sub v).Sublist (G.row v))
    (hsym : ∀ u v : Fin n, (sub u).count v = (sub v).count u)
    (hsubLen : ∑ v : Fin n, (sub v).length ≤ 4 * n)
    {startK curK distinct : ℕ} (hsk : startK ≤ curK) (hckLt : curK < n) (hdiLt : distinct < n)
    (edges : List (WeightedEdge n)) (heLen : edges.length ≤ 2 * distinct)
    (hmem : ∀ e ∈ edges, Odd e.2.2 ∧ 0 < e.2.2 ∧
      startK ≤ min (rank e.1).val (rank e.2.1).val ∧
      min (rank e.1).val (rank e.2.1).val < curK)
    (hwc : ∀ x y : Fin n,
      weightedEdgeCount edges x y =
        batchEdgeMult (diffGraph G sub hsub hsym) rank startK curK x y) :
    let H := diffGraph G sub hsub hsym
    let k : Fin n := ⟨curK, hckLt⟩
    let u := order k
    let s0 : BatchScanState n :=
      { order := order, rank := rank, sub := sub, curK := curK, stage := 0,
        rowLen := 0, rawIdx := 0, subPos := 0, cnt := fun _ ↦ 0, touched := [],
        distinct := distinct, edges := edges }
    ∃ (Trow distinct1 : ℕ) (edges1 : List (WeightedEdge n)),
      Trow ≤ 2 * (G.row u).length + 3 ∧
      (batchScanMachine n).run G Trow s0 =
        ({ order := order, rank := rank, sub := sub, curK := curK + 1, stage := 0,
           rowLen := 0, rawIdx := 0, subPos := 0, cnt := fun _ ↦ 0, touched := [],
           distinct := distinct1, edges := edges1 }, []) ∧
      distinct1 ≤ distinct + (G.row u).length ∧
      distinct1 ≤ 2 * n ∧
      edges1.length ≤ 2 * distinct1 ∧
      (∀ e ∈ edges1, Odd e.2.2 ∧ 0 < e.2.2 ∧
        startK ≤ min (rank e.1).val (rank e.2.1).val ∧
        min (rank e.1).val (rank e.2.1).val < curK + 1) ∧
      (∀ x y : Fin n, weightedEdgeCount edges1 x y = batchEdgeMult H rank startK (curK + 1) x y) ∧
      ∀ t ≤ Trow,
        (batchScanMachine n).wordSize ((batchScanMachine n).run G t s0).1 ≤ 21 * n + 8 := by
  let H := diffGraph G sub hsub hsym
  let k : Fin n := ⟨curK, hckLt⟩
  let u := order k
  let s0 : BatchScanState n :=
    { order := order, rank := rank, sub := sub, curK := curK, stage := 0,
      rowLen := 0, rawIdx := 0, subPos := 0, cnt := fun _ ↦ 0, touched := [],
      distinct := distinct, edges := edges }
  have hnot0 : (batchScanMachine n).isHalted s0 = false := by simp [batchScanMachine, s0]
  let s1 : BatchScanState n :=
    { order := order, rank := rank, sub := sub, curK := k.val, stage := 1,
      rowLen := (G.row (order k)).length, rawIdx := 0, subPos := 0, cnt := fun _ ↦ 0,
      touched := [], distinct := distinct, edges := edges }
  have hstep0 : (batchScanMachine n).transition s0
      (G.answer ((batchScanMachine n).query s0)) = (s1, none) := by
    have hq : (batchScanMachine n).query s0 = .adjLen u := by
      simp [batchScanMachine, s0, hckLt, hdiLt, u, k]
    rw [hq, AdjArrayGraph.answer_adjLen]
    simp [batchScanMachine, s0, s1, hckLt, hdiLt, k, u]
  obtain ⟨cnt1, touched1, distinct1, hrunA, hnd1, hiff1, hkge1, hcnt1, hdi1, _, hlenT1, hspA⟩ :=
    batchScan_passA G order rank sub k edges (G.row (order k)).length 0 0 distinct (fun _ ↦ 0) []
      (by omega) List.nodup_nil (fun _ ↦ by simp) (fun _ h ↦ (List.not_mem_nil h).elim)
  have hlenT1LeN : touched1.length ≤ n := list_length_le_of_nodup_fin hnd1
  have hlenT1LeRow : touched1.length ≤ (G.row u).length := by simpa [u] using hlenT1
  let sp2 := 0 + ((G.row (order k)).drop 0).length -
    (diffRow ((G.row (order k)).drop 0) ((sub (order k)).drop 0)).length
  obtain ⟨edges1, hrunB, hlenE1, hmemE1, hwcE1, hspB⟩ :=
    batchScan_passB G order rank sub k (G.row (order k)).length (G.row (order k)).length
      sp2 distinct1 touched1 cnt1 edges hnd1 hiff1 hkge1
  have hdi1Eq : distinct1 = distinct + touched1.length := by simpa using hdi1
  have hmem1 : ∀ e ∈ edges1, Odd e.2.2 ∧ 0 < e.2.2 ∧
      startK ≤ min (rank e.1).val (rank e.2.1).val ∧
      min (rank e.1).val (rank e.2.1).val < curK + 1 := by
    intro e he
    rcases hmemE1 e he with hOld | ⟨he1, hvMem, hodd, hpos⟩
    · obtain ⟨a, b, c, d⟩ := hmem e hOld
      exact ⟨a, b, c, Nat.lt_succ_of_lt d⟩
    · have hr1 : (rank e.1).val = curK := by rw [he1, hro k]
      have hr2 : curK ≤ (rank e.2.1).val := hkge1 e.2.1 hvMem
      have hmin : min (rank e.1).val (rank e.2.1).val = curK := by
        rw [hr1]; exact min_eq_left hr2
      exact ⟨hodd, hpos, by omega, by omega⟩
  have hwc1 : ∀ x y : Fin n,
      weightedEdgeCount edges1 x y = batchEdgeMult H rank startK (curK + 1) x y := by
    intro x y
    rw [hwcE1 x y, hwc x y, ← batchEdgeMult_add H rank hsk (Nat.le_add_right curK 1) x y]
    congr 1
    have hcnt1Eq : ∀ v : Fin n, cnt1 v =
        if k.val ≤ (rank v).val then H.mult (order k) v else 0 := fun v ↦ by
      have h := hcnt1 v
      simp only [List.drop_zero, zero_add] at h
      rw [h, AdjArrayGraph.mult_eq, diffGraph_row]
    exact batchScan_row_wc H order rank hro hor k touched1 cnt1 hnd1 hiff1 hcnt1Eq x y
  let s2 : BatchScanState n :=
    { order := order, rank := rank, sub := sub, curK := k.val, stage := 2,
      rowLen := (G.row (order k)).length, rawIdx := (G.row (order k)).length, subPos := sp2,
      cnt := cnt1, touched := touched1, distinct := distinct1, edges := edges }
  let sNext : BatchScanState n :=
    { order := order, rank := rank, sub := sub, curK := curK + 1, stage := 0,
      rowLen := 0, rawIdx := 0, subPos := 0, cnt := fun _ ↦ 0, touched := [],
      distinct := distinct1, edges := edges1 }
  let Trow := 1 + ((G.row (order k)).length + 1) + (touched1.length + 1)
  have hrStep0 : (batchScanMachine n).run G 1 s0 = (s1, []) := by
    rw [StepMachine.run_succ_of_not_halted _ _ _ hnot0, hstep0]; rfl
  have hr0A : (batchScanMachine n).run G (1 + ((G.row (order k)).length + 1)) s0 = (s2, []) := by
    rw [StepMachine.run_add (batchScanMachine n) G 1 ((G.row (order k)).length + 1) s0, hrStep0]
    exact hrunA
  have hrunRow : (batchScanMachine n).run G Trow s0 = (sNext, []) := by
    rw [StepMachine.run_add (batchScanMachine n) G (1 + ((G.row (order k)).length + 1))
      (touched1.length + 1) s0, hr0A]
    exact hrunB
  refine ⟨Trow, distinct1, edges1, by dsimp only [Trow, u, k] at hlenT1LeRow ⊢; omega, hrunRow,
    by dsimp only [u, k] at hlenT1LeRow ⊢; omega, by omega,
    by omega, hmem1, hwc1, fun t ht ↦ ?_⟩
  by_cases h0 : t = 0
  · subst h0
    change (encodeBatchScanState s0).length ≤ _
    rw [length_encodeBatchScanState s0]; simp only [s0, List.length_nil]; omega
  · by_cases hA : t ≤ 1 + ((G.row (order k)).length + 1)
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ t by omega)
      rw [StepMachine.run_add (batchScanMachine n) G 1 d s0, hrStep0]
      dsimp only
      set st : BatchScanState n := ((batchScanMachine n).run G d s1).1
      change (encodeBatchScanState st).length ≤ _
      rw [length_encodeBatchScanState st]
      obtain ⟨r1, r2, r3⟩ := hspA d (by omega)
      dsimp only [st, s1] at r1 r2 r3 ⊢
      rw [r1, r2]; omega
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le
        (show 1 + ((G.row (order k)).length + 1) ≤ t by omega)
      rw [StepMachine.run_add (batchScanMachine n) G (1 + ((G.row (order k)).length + 1)) d s0,
        hr0A]
      dsimp only
      set st : BatchScanState n := ((batchScanMachine n).run G d s2).1
      change (encodeBatchScanState st).length ≤ _
      rw [length_encodeBatchScanState st]
      obtain ⟨r1, r2, r3⟩ := hspB d (by dsimp only [Trow] at ht; omega)
      dsimp only [st, s2] at r1 r2 r3 ⊢
      rw [r1]; omega

/-- **Section 3.3 Batch-Scan Execution Theorem (`main.tex` Section 3.3)**: starting at any rank
`startK < n` with valid `order`/`rank`/`sub` from `SetupPhase`, `batchScanMachine n` halts at a
strictly larger rank `endK` (`startK < endK ≤ n`), emitting at most `4 * n` positive odd-weight
virtual edges matching `batchEdgeMult H rank startK endK`, using `≤ 21 * n + 8` words of working
memory and `≤ 2 * rowSum + 3 * (endK - startK) + 1` steps, and satisfying the progress bound
`endK < n → n ≤ rowSum`. -/
theorem batchScanMachine_executesWithin {n : ℕ} (G : AdjArrayGraph n)
    (order rank : Fin n → Fin n) (sub : Fin n → List (Fin n))
    (hro : ∀ i : Fin n, rank (order i) = i) (hor : ∀ v : Fin n, order (rank v) = v)
    (hsub : ∀ v : Fin n, (sub v).Sublist (G.row v))
    (hsym : ∀ u v : Fin n, (sub u).count v = (sub v).count u)
    (hsubLen : ∑ v : Fin n, (sub v).length ≤ 4 * n)
    {startK : ℕ} (hstartLt : startK < n) :
    let H := diffGraph G sub hsub hsym
    ∃ (sf : BatchScanState n) (endK : ℕ) (batchEdges : List (WeightedEdge n)),
      let rowSum := ∑ i : Fin n,
        if startK ≤ i.val ∧ i.val < endK then (G.row (order i)).length else 0
      (batchScanMachine n).ExecutesWithin G (order, rank, sub, startK)
        (2 * rowSum + 3 * (endK - startK) + 1) (21 * n + 8) sf [] ∧
      (batchScanMachine n).result sf = (endK, batchEdges) ∧
      startK < endK ∧ endK ≤ n ∧
      batchEdges.length ≤ 4 * n ∧
      (∀ e ∈ batchEdges, Odd e.2.2 ∧ 0 < e.2.2 ∧
        startK ≤ min (rank e.1).val (rank e.2.1).val ∧
        min (rank e.1).val (rank e.2.1).val < endK) ∧
      (∀ x y : Fin n, weightedEdgeCount batchEdges x y = batchEdgeMult H rank startK endK x y) ∧
      (endK < n → n ≤ rowSum) := by
  let H := diffGraph G sub hsub hsym
  -- Induction on remaining vertices `remV = n - curK` starting from `stage = 0`, `cnt = 0`.
  have hloop : ∀ (remV : ℕ) (curK distinct : ℕ) (edges : List (WeightedEdge n)),
      curK + remV = n → startK ≤ curK →
      distinct ≤ (∑ i : Fin n,
        if startK ≤ i.val ∧ i.val < curK then (G.row (order i)).length else 0) →
      edges.length ≤ 2 * distinct →
      distinct ≤ 2 * n →
      (distinct < n ∨ startK < curK) →
      (∀ e ∈ edges, Odd e.2.2 ∧ 0 < e.2.2 ∧
        startK ≤ min (rank e.1).val (rank e.2.1).val ∧
        min (rank e.1).val (rank e.2.1).val < curK) →
      (∀ x y : Fin n, weightedEdgeCount edges x y = batchEdgeMult H rank startK curK x y) →
      let s0 : BatchScanState n :=
        { order := order, rank := rank, sub := sub, curK := curK, stage := 0,
          rowLen := 0, rawIdx := 0, subPos := 0, cnt := fun _ ↦ 0, touched := [],
          distinct := distinct, edges := edges }
      ∃ (T : ℕ) (sf : BatchScanState n) (endK : ℕ) (batchEdges : List (WeightedEdge n)),
        let rowAdd := ∑ i : Fin n,
          if curK ≤ i.val ∧ i.val < endK then (G.row (order i)).length else 0
        T ≤ 2 * rowAdd + 3 * (endK - curK) + 1 ∧
        (batchScanMachine n).run G T s0 = (sf, []) ∧
        (batchScanMachine n).isHalted sf = true ∧
        sf.curK = endK ∧ sf.edges = batchEdges ∧
        curK ≤ endK ∧ startK < endK ∧ endK ≤ n ∧
        batchEdges.length ≤ 4 * n ∧
        (∀ e ∈ batchEdges, Odd e.2.2 ∧ 0 < e.2.2 ∧
          startK ≤ min (rank e.1).val (rank e.2.1).val ∧
          min (rank e.1).val (rank e.2.1).val < endK) ∧
        (∀ x y : Fin n, weightedEdgeCount batchEdges x y = batchEdgeMult H rank startK endK x y) ∧
        (endK < n → n ≤ ∑ i : Fin n,
          if startK ≤ i.val ∧ i.val < endK then (G.row (order i)).length else 0) ∧
        ∀ t ≤ T,
          (batchScanMachine n).wordSize ((batchScanMachine n).run G t s0).1 ≤ 21 * n + 8 := by
    intro remV
    induction remV with
    | zero =>
      intro curK distinct edges hsum hsk hdiLe heLen hdi2n hprog hmem hwc
      have hckEq : curK = n := by omega
      subst curK
      let s0 : BatchScanState n :=
        { order := order, rank := rank, sub := sub, curK := n, stage := 0,
          rowLen := 0, rawIdx := 0, subPos := 0, cnt := fun _ ↦ 0, touched := [],
          distinct := distinct, edges := edges }
      let sf : BatchScanState n := { s0 with stage := 3 }
      have hnot : (batchScanMachine n).isHalted s0 = false := by simp [batchScanMachine, s0]
      have hstep : (batchScanMachine n).transition s0
          (G.answer ((batchScanMachine n).query s0)) = (sf, none) := by
        simp [batchScanMachine, s0, sf]
      refine ⟨1, sf, n, edges, by omega, ?_, by simp [batchScanMachine, sf], rfl, rfl, le_refl n,
        hstartLt, le_refl n, by omega, hmem, hwc, fun hlt ↦ (Nat.lt_irrefl n hlt).elim,
        fun t ht ↦ ?_⟩
      · rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]; rfl
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
        · change (encodeBatchScanState s0).length ≤ _
          rw [length_encodeBatchScanState s0]; simp only [s0, List.length_nil]; omega
        · rw [StepMachine.run_succ_of_not_halted _ _ _ hnot, hstep]
          dsimp only
          change (encodeBatchScanState sf).length ≤ _
          rw [length_encodeBatchScanState sf]; simp only [sf, s0, List.length_nil]; omega
    | succ remV ih =>
      intro curK distinct edges hsum hsk hdiLe heLen hdi2n hprog hmem hwc
      have hckLt : curK < n := by omega
      let s0 : BatchScanState n :=
        { order := order, rank := rank, sub := sub, curK := curK, stage := 0,
          rowLen := 0, rawIdx := 0, subPos := 0, cnt := fun _ ↦ 0, touched := [],
          distinct := distinct, edges := edges }
      have hnot0 : (batchScanMachine n).isHalted s0 = false := by simp [batchScanMachine, s0]
      by_cases hdiLt : distinct < n
      · let k : Fin n := ⟨curK, hckLt⟩
        let u := order k
        obtain ⟨Trow, distinct1, edges1, hTrowLe, hrunRow, hdi1Row, hdi12n, he1Len, hmem1, hwc1,
          hspRow⟩ := batchScan_one_row G order rank sub hro hor hsub hsym hsubLen hsk hckLt hdiLt
            edges heLen hmem hwc
        have hsumSplit : ∀ (a b : ℕ), a ≤ curK → curK < b →
            (∑ i : Fin n, if a ≤ i.val ∧ i.val < b then (G.row (order i)).length else 0) =
              (∑ i : Fin n, if a ≤ i.val ∧ i.val < curK then (G.row (order i)).length else 0) +
              (G.row u).length +
              (∑ i : Fin n,
                if curK + 1 ≤ i.val ∧ i.val < b then (G.row (order i)).length else 0) := by
          intro a b ha hb
          have hpt : ∀ i : Fin n,
              (if a ≤ i.val ∧ i.val < b then (G.row (order i)).length else 0) =
                (if a ≤ i.val ∧ i.val < curK then (G.row (order i)).length else 0) +
                (if i = k then (G.row u).length else 0) +
                (if curK + 1 ≤ i.val ∧ i.val < b then (G.row (order i)).length else 0) := by
            intro i
            by_cases hik : i = k
            · subst hik; simp [k, u, ha, hb]
            · have hne : i.val ≠ curK := fun h ↦ hik (Fin.ext h)
              rw [ite_eq_right hik, add_zero]
              by_cases h1 : a ≤ i.val ∧ i.val < curK
              · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, lt_trans h1.2 hb⟩,
                  ite_eq_right (by omega), add_zero]
              · by_cases h2 : curK + 1 ≤ i.val ∧ i.val < b
                · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left ⟨by omega, h2.2⟩, zero_add]
                · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by omega), add_zero]
          rw [Finset.sum_congr rfl fun i _ ↦ hpt i, Finset.sum_add_distrib, Finset.sum_add_distrib]
          simp
        have hdi1Le : distinct1 ≤ ∑ i : Fin n,
            if startK ≤ i.val ∧ i.val < curK + 1 then (G.row (order i)).length else 0 := by
          have hs := hsumSplit startK (curK + 1) hsk (Nat.lt_succ_self curK)
          have hz : (∑ i : Fin n,
              if curK + 1 ≤ i.val ∧ i.val < curK + 1 then (G.row (order i)).length else 0) = 0 :=
            Finset.sum_eq_zero fun i _ ↦ ite_eq_right (by omega)
          dsimp only [u, k] at hs; omega
        obtain ⟨Trest, sf, endK, batchEdges, hTrestLe, hrIH, hhaltIH, hckIH, hedIH, hleIH, hskIH,
          hendLe, hlenB, hmemB, hwcB, hprogB, hspIH⟩ :=
          ih (curK + 1) distinct1 edges1 (by omega) (by omega) hdi1Le he1Len hdi12n
            (Or.inr (by omega)) hmem1 hwc1
        have hrowSplit : (∑ i : Fin n,
            if curK ≤ i.val ∧ i.val < endK then (G.row (order i)).length else 0) =
            (G.row u).length + (∑ i : Fin n,
              if curK + 1 ≤ i.val ∧ i.val < endK then (G.row (order i)).length else 0) := by
          have hs := hsumSplit curK endK (le_refl curK) (by omega)
          have hz : (∑ i : Fin n,
              if curK ≤ i.val ∧ i.val < curK then (G.row (order i)).length else 0) = 0 :=
            Finset.sum_eq_zero fun i _ ↦ ite_eq_right (by omega)
          omega
        refine ⟨Trow + Trest, sf, endK, batchEdges,
          by rw [hrowSplit]; dsimp only [u, k]; omega, ?_,
          hhaltIH, hckIH, hedIH, by omega, hskIH, hendLe, hlenB, hmemB, hwcB, hprogB,
          fun t ht ↦ ?_⟩
        · rw [StepMachine.run_add (batchScanMachine n) G Trow Trest s0, hrunRow]
          dsimp only; exact hrIH
        · by_cases hle : t ≤ Trow
          · exact hspRow t hle
          · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show Trow ≤ t by omega)
            rw [StepMachine.run_add (batchScanMachine n) G Trow d s0, hrunRow]
            dsimp only; exact hspIH d (by omega)
      · let sf : BatchScanState n := { s0 with stage := 3 }
        have hstep : (batchScanMachine n).transition s0
            (G.answer ((batchScanMachine n).query s0)) = (sf, none) := by
          simp [batchScanMachine, s0, sf, hdiLt]
        have hskLt : startK < curK := hprog.resolve_left hdiLt
        refine ⟨1, sf, curK, edges, by omega, ?_, by simp [batchScanMachine, sf], rfl, rfl,
          le_refl _, hskLt, le_of_lt hckLt, by omega, hmem, hwc, fun _ ↦ by omega,
          fun t ht ↦ ?_⟩
        · rw [StepMachine.run_succ_of_not_halted _ _ _ hnot0, hstep]; rfl
        · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
          · change (encodeBatchScanState s0).length ≤ _
            rw [length_encodeBatchScanState s0]; simp only [s0, List.length_nil]; omega
          · rw [StepMachine.run_succ_of_not_halted _ _ _ hnot0, hstep]
            dsimp only
            change (encodeBatchScanState sf).length ≤ _
            rw [length_encodeBatchScanState sf]; simp only [sf, s0, List.length_nil]; omega
  obtain ⟨T, sf, endK, batchEdges, hTle, hrun, hhalt, hck, hed, _, hsk, hendLe, hlenB, hmemB, hwcB,
    hprogB, hsp⟩ := hloop (n - startK) startK 0 [] (by omega) (le_refl _) (by simp) (by simp)
      (Nat.zero_le _) (Or.inl (by omega)) (fun _ h ↦ (List.not_mem_nil h).elim)
      (fun _ _ ↦ by simp [weightedEdgeCount_nil])
  have hinitEq : (batchScanMachine n).init (order, rank, sub, startK) =
      { order := order, rank := rank, sub := sub, curK := startK, stage := 0,
        rowLen := 0, rawIdx := 0, subPos := 0, cnt := fun _ ↦ 0, touched := [],
        distinct := 0, edges := [] } := rfl
  refine ⟨sf, endK, batchEdges,
    (StepMachine.ExecutesWithin.mk (by rw [hinitEq]; exact hrun) hhalt
      (fun t ht ↦ by rw [hinitEq]; exact hsp t ht)).mono hTle (le_refl _),
    Prod.ext hck hed, hsk, hendLe, hlenB, hmemB, hwcB, hprogB⟩

end BatchScanMachine

end Papers.arxiv_2608_19081
