module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Opler, "Inapproximability of
   Counting Permutation Patterns", arXiv:2601.05166, https://arxiv.org/abs/2601.05166. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_05166.PSIReduction
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Correctness of the `3-SAT → PSI` Beneš-Routing Reduction

Proves `satToPSI_mem_iff`: for any valid Beneš routing table `tbl` and any `φ : CNF ℕ`,
`satToPSI tbl φ ∈ PSI ↔ φ ∈ ThreeSAT`.

## Main results

* `satToPSI_mem_iff`: full completeness and soundness of `satToPSI`.
-/

public section

namespace Papers.arxiv_2601_05166

open Cslib.Complexity Cslib.Logic.PL

private theorem list_sum_map_range (m : ℕ) (f : ℕ → ℕ) :
    ((List.range m).map f).sum = ∑ k ∈ Finset.range m, f k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

private theorem psiIncidences_map_var (ψ : CNF ℕ)
    (hdense : ∀ c ∈ ψ, ∀ l ∈ c, l.1 < ψ.numVars) :
    (psiIncidences ψ).map (fun e => e.1.2) = ψ.vars := by
  have h1 : ∀ (l : List (Clause ℕ)), (∀ c ∈ l, ∀ lit ∈ c, lit.1 < ψ.numVars) →
      ((List.range l.length).flatMap fun c =>
        (l.getD c []).map fun lit => ((c, min lit.1 ψ.numVars), lit.2)).map (fun e => e.1.2) =
      l.flatMap (List.map Prod.fst) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a rest ih =>
      intro h
      rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
        List.map_append]
      have hhead : ((a.map fun lit => ((0, min lit.1 ψ.numVars), lit.2)).map
          fun e => e.1.2) = a.map Prod.fst := by
        rw [List.map_map]
        refine List.map_congr_left fun lit hlit => ?_
        exact Nat.min_eq_left (h a List.mem_cons_self lit hlit).le
      have htail : (((List.range rest.length).flatMap fun c =>
          ((a :: rest).getD (c + 1) []).map fun lit =>
            ((c + 1, min lit.1 ψ.numVars), lit.2)).map fun e => e.1.2) =
          rest.flatMap (List.map Prod.fst) := by
        have hdrop : (List.range rest.length).flatMap (fun c =>
            ((a :: rest).getD (c + 1) []).map fun lit =>
              ((c + 1, min lit.1 ψ.numVars), lit.2)) =
            ((List.range rest.length).flatMap fun c =>
              (rest.getD c []).map fun lit =>
                ((c, min lit.1 ψ.numVars), lit.2)).map
              fun e => ((e.1.1 + 1, e.1.2), e.2) := by
          rw [List.map_flatMap]
          refine List.flatMap_congr fun c _ => ?_
          simp only [List.getD_cons_succ, List.map_map]
          rfl
        rw [hdrop, List.map_map]
        exact ih fun cl hcl lit hlit => h cl (List.mem_cons_of_mem a hcl) lit hlit
      simpa only [List.getD_cons_zero, List.flatMap_cons] using congrArg₂ (· ++ ·) hhead htail
  have hflat : ψ.vars = ψ.flatMap (List.map Prod.fst) := by
    unfold CNF.vars
    rw [List.map_flatten, List.flatMap_def]
  rw [hflat]
  exact h1 ψ hdense

private theorem filter_length_le_sum_blocks {α : Type*} (l : List α) (f : α → ℕ)
    (B i : ℕ) (hB : 0 < B) :
    (l.filter fun x => decide (f x / B = i)).length ≤
      ∑ u ∈ Finset.range B, (l.filter fun x => decide (f x = i * B + u)).length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.filter_cons]
    by_cases h : f a / B = i
    · have hmod : f a % B < B := Nat.mod_lt (f a) hB
      have heq : f a = i * B + f a % B := by
        have := Nat.div_add_mod (f a) B; rw [h] at this; linarith
      have hsplit : ∑ u ∈ Finset.range B,
          (if decide (f a = i * B + u) = true
           then a :: rest.filter (fun x => decide (f x = i * B + u))
           else rest.filter (fun x => decide (f x = i * B + u))).length =
          (∑ u ∈ Finset.range B, (rest.filter fun x => decide (f x = i * B + u)).length) + 1 := by
        have hstep : ∀ u ∈ Finset.range B,
            (if decide (f a = i * B + u) = true
             then a :: rest.filter (fun x => decide (f x = i * B + u))
             else rest.filter (fun x => decide (f x = i * B + u))).length =
            (rest.filter fun x => decide (f x = i * B + u)).length +
              if u = f a % B then 1 else 0 := by
          intro u _
          split_ifs with h1 h2 h2
          · simp
          · exfalso; simp only [decide_eq_true_eq] at h1; omega
          · exfalso; subst h2; simp only [decide_eq_true_eq] at h1; exact h1 heq
          · rfl
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single (f a % B)]
        · simp
        · intro u _ hne; simp [hne]
        · intro hm; exact (hm (Finset.mem_range.mpr hmod)).elim
      simp only [h, decide_true, ↓reduceIte, List.length_cons]
      rw [hsplit]
      omega
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine ih.trans (Finset.sum_le_sum fun u _ => ?_)
      split_ifs <;> simp

private theorem psiDemandMat_rowSum_le {r B : ℕ} (hB : 0 < B) {ψ : CNF ℕ}
    (hw : ∀ c ∈ ψ, c.length ≤ 3) (hocc : ∀ v, ψ.vars.count v ≤ 3)
    (hcl_bd : ψ.length ≤ r * B) (hnv_bd : ψ.numVars ≤ r * B)
    (hdense : ∀ c ∈ ψ, ∀ l ∈ c, l.1 < ψ.numVars) :
    let incs := psiIncidences ψ
    let mat0 := psiDemandMat r B incs
    (∀ i < r, matRowSum r mat0 i ≤ 3 * B) ∧
    (∀ j < r, matColSum r mat0 j ≤ 3 * B) := by
  set incs := psiIncidences ψ
  set mat0 := psiDemandMat r B incs
  have hget (i j : ℕ) (hi : i < r) (hj : j < r) :
      mat0.getD (i * r + j) 0 =
        (incs.filter fun e => decide (e.1.1 / B = i ∧ e.1.2 / B = j)).length :=
    psiDemandMat_getD hi hj incs
  have hsum_part : ∀ (l : List ((ℕ × ℕ) × Bool)) (P : ((ℕ × ℕ) × Bool) → Bool)
      (g : ((ℕ × ℕ) × Bool) → ℕ),
      (∀ x ∈ l, g x < r) →
      ∑ b ∈ Finset.range r, (l.filter fun x => P x && decide (g x = b)).length =
        (l.filter P).length := by
    intro l P g hg
    induction l with
    | nil => simp
    | cons a rest ih =>
      have ha : g a < r := hg a List.mem_cons_self
      have hrest : ∀ x ∈ rest, g x < r := fun x hx => hg x (List.mem_cons_of_mem a hx)
      simp only [List.filter_cons]
      cases hPa : P a
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact ih hrest
      · simp only [Bool.true_and, ↓reduceIte, List.length_cons]
        have hstep : ∀ b ∈ Finset.range r,
            (if decide (g a = b) = true
             then a :: rest.filter (fun x => P x && decide (g x = b))
             else rest.filter (fun x => P x && decide (g x = b))).length =
            (rest.filter fun x => P x && decide (g x = b)).length +
              if b = g a then 1 else 0 := by
          intro b _
          split_ifs with h1 h2 h2
          · simp
          · simp only [decide_eq_true_eq] at h1; exact (h2 h1.symm).elim
          · subst h2; simp at h1
          · rfl
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ih hrest]
        congr 1
        rw [Finset.sum_eq_single (g a)]
        · simp
        · intro b _ hne; simp [hne]
        · intro hm; exact (hm (Finset.mem_range.mpr ha)).elim
  have hcl_bound : ∀ e ∈ incs, e.1.1 / B < r := by
    intro e he
    obtain ⟨c, hc, _, rfl⟩ := (psiIncidences_mem_iff ψ hdense e).mp he
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
  have hvar_bound : ∀ e ∈ incs, e.1.2 / B < r := by
    intro e he
    obtain ⟨c, hc, hlit, _⟩ := (psiIncidences_mem_iff ψ hdense e).mp he
    have hcmem : ψ.getD c [] ∈ ψ := by
      rw [List.getD_eq_getElem _ _ hc]; exact List.getElem_mem hc
    have hv : e.1.2 < ψ.numVars := hdense _ hcmem (e.1.2, e.2) hlit
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
  constructor
  · intro i hi
    have hrow_eq : matRowSum r mat0 i =
        (incs.filter fun e => decide (e.1.1 / B = i)).length := by
      have h1 : matRowSum r mat0 i = ∑ j ∈ Finset.range r, mat0.getD (i * r + j) 0 :=
        list_sum_map_range r (fun j => mat0.getD (i * r + j) 0)
      have h2 : ∑ j ∈ Finset.range r, mat0.getD (i * r + j) 0 =
          ∑ j ∈ Finset.range r,
            (incs.filter fun e => decide (e.1.1 / B = i) && decide (e.1.2 / B = j)).length := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [hget i j hi (Finset.mem_range.mp hj)]
        congr 1
      rw [h1, h2]
      exact hsum_part incs (fun e => decide (e.1.1 / B = i)) (fun e => e.1.2 / B) hvar_bound
    rw [hrow_eq]
    have hle := filter_length_le_sum_blocks incs (fun e => e.1.1) B i hB
    refine hle.trans ?_
    have hclause_le : ∀ u ∈ Finset.range B,
        (incs.filter fun e => decide (e.1.1 = i * B + u)).length ≤ 3 := by
      intro u _
      set c := i * B + u
      have hfilt_eq : (incs.filter fun e => decide (e.1.1 = c)).length =
          if c < ψ.length then (ψ.getD c []).length else 0 :=
        psiIncidences_filter_clause_length ψ c
      rw [hfilt_eq]
      split_ifs with hc
      · rw [List.getD_eq_getElem _ _ hc]; exact hw _ (List.getElem_mem hc)
      · omega
    calc ∑ u ∈ Finset.range B, (incs.filter fun e => decide (e.1.1 = i * B + u)).length
        ≤ ∑ _u ∈ Finset.range B, 3 := Finset.sum_le_sum hclause_le
      _ = 3 * B := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
  · intro j hj
    have hcol_eq : matColSum r mat0 j =
        (incs.filter fun e => decide (e.1.2 / B = j)).length := by
      have h1 : matColSum r mat0 j = ∑ i ∈ Finset.range r, mat0.getD (i * r + j) 0 :=
        list_sum_map_range r (fun i => mat0.getD (i * r + j) 0)
      have h2 : ∑ i ∈ Finset.range r, mat0.getD (i * r + j) 0 =
          ∑ i ∈ Finset.range r,
            (incs.filter fun e => decide (e.1.2 / B = j) && decide (e.1.1 / B = i)).length := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [hget i j (Finset.mem_range.mp hi) hj]
        congr 1; apply List.filter_congr; intro e _; simp [Bool.decide_and, Bool.and_comm]
      rw [h1, h2]
      exact hsum_part incs (fun e => decide (e.1.2 / B = j)) (fun e => e.1.1 / B) hcl_bound
    rw [hcol_eq]
    have hle := filter_length_le_sum_blocks incs (fun e => e.1.2) B j hB
    refine hle.trans ?_
    have hvar_le : ∀ u ∈ Finset.range B,
        (incs.filter fun e => decide (e.1.2 = j * B + u)).length ≤ 3 := by
      intro u _
      set v := j * B + u
      have hcnt : (incs.filter fun e => decide (e.1.2 = v)).length = ψ.vars.count v := by
        rw [← psiIncidences_map_var ψ hdense, List.count_eq_countP, List.countP_map,
          List.countP_eq_length_filter]
        congr 1
      rw [hcnt]
      exact hocc v
    calc ∑ u ∈ Finset.range B, (incs.filter fun e => decide (e.1.2 = j * B + u)).length
        ≤ ∑ _u ∈ Finset.range B, 3 := Finset.sum_le_sum hvar_le
      _ = 3 * B := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]

private theorem psiExpandSlots_spec {r Δ : ℕ} {decomp : List (ℕ × RoutingEntry)}
    {entries : List RoutingEntry}
    (hmem : ∀ p ∈ decomp, 0 < p.1 ∧ p.2 ∈ entries)
    (hsum : (decomp.map Prod.fst).sum = Δ) :
    let slots := psiExpandSlots Δ decomp
    slots.length = Δ ∧
    (∀ e ∈ slots, e ∈ entries) ∧
    ∀ i j : ℕ,
      (slots.filter fun e => decide (e.1.getD i r = j)).length =
        (decomp.map fun p => if p.2.1.getD i r = j then p.1 else 0).sum := by
  have hle_all : ∀ p ∈ decomp, p.1 ≤ Δ := by
    intro p hp
    rw [← hsum]
    exact List.le_sum_of_mem (List.mem_map_of_mem hp)
  have haux : ∀ (l : List (ℕ × RoutingEntry)),
      (∀ p ∈ l, p.1 ≤ Δ ∧ p.2 ∈ entries) →
      (psiExpandSlots Δ l).length = (l.map Prod.fst).sum ∧
      (∀ e ∈ psiExpandSlots Δ l, e ∈ entries) ∧
      ∀ i j : ℕ,
        ((psiExpandSlots Δ l).filter fun e => decide (e.1.getD i r = j)).length =
          (l.map fun p => if p.2.1.getD i r = j then p.1 else 0).sum := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a rest ih =>
      intro h
      obtain ⟨ha_le, ha_mem⟩ := h a List.mem_cons_self
      obtain ⟨ihL, ihM, ihF⟩ := ih fun p hp => h p (List.mem_cons_of_mem a hp)
      have hmin : min a.1 Δ = a.1 := Nat.min_eq_left ha_le
      refine ⟨?_, ?_, ?_⟩
      · simp only [psiExpandSlots_cons, List.length_append, List.length_replicate,
          hmin, List.map_cons, List.sum_cons, ihL]
      · intro e he
        simp only [psiExpandSlots_cons, List.mem_append, List.mem_replicate] at he
        rcases he with ⟨_, rfl⟩ | he
        · exact ha_mem
        · exact ihM e he
      · intro i j
        simp only [psiExpandSlots_cons, List.filter_append, List.length_append,
          hmin, List.map_cons, List.sum_cons, ihF i j]
        congr 1
        by_cases hc : a.2.1.getD i r = j
        · rw [List.filter_eq_self.mpr ?_, List.length_replicate]
          · simp only [hc, ↓reduceIte]
          · intro x hx
            simp only [List.mem_replicate] at hx
            rw [hx.2]
            exact decide_eq_true hc
        · rw [List.filter_eq_nil_iff.mpr ?_, List.length_nil]
          · simp only [hc, ↓reduceIte]
          · intro x hx
            simp only [List.mem_replicate] at hx
            rw [hx.2]
            simp only [decide_eq_true_eq]
            exact hc
  obtain ⟨hL, hM, hF⟩ := haux decomp (fun p hp => ⟨hle_all p hp, (hmem p hp).2⟩)
  exact ⟨hL.trans hsum, hM, hF⟩

private theorem filter_range_length_eq_filter_length {α : Type*} (l : List α) (d : α)
    (p : α → Bool) :
    ((List.range l.length).filter fun i => p (l.getD i d)).length = (l.filter p).length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_cons,
      List.filter_map]
    simp only [List.getD_cons_zero]
    have htail : ((List.range rest.length).filter
        ((fun i => p ((a :: rest).getD i d)) ∘ Nat.succ)).length = (rest.filter p).length := by
      simpa only [Function.comp_def, List.getD_cons_succ] using ih
    cases hpa : p a
    · simp only [Bool.false_eq_true, ↓reduceIte, List.length_map, htail]
    · simp only [↓reduceIte, List.length_cons, List.length_map, htail]

private theorem list_filter_take_lt_of_lt {α : Type*} (l : List α) (p : α → Bool)
    {i j : ℕ} (hij : i < j) (hj : j < l.length) (hpi : p (l[i]'(lt_trans hij hj)) = true) :
    ((l.take i).filter p).length < ((l.take j).filter p).length := by
  have h1 : (l.take i) ++ [l[i]'(lt_trans hij hj)] = l.take (i + 1) :=
    (List.take_succ_eq_append_getElem (lt_trans hij hj)).symm
  have h2 : l.take (i + 1) <+: l.take j := by
    have hmin : min (i + 1) j = i + 1 := Nat.min_eq_left hij
    rw [← hmin, ← List.take_take]
    exact List.take_prefix (i + 1) (l.take j)
  obtain ⟨rest, hrest⟩ := h2
  rw [← hrest, ← h1, List.append_assoc, List.filter_append, List.filter_append,
    List.length_append, List.length_append, List.filter_cons, hpi]
  simp only [↓reduceIte, List.filter_nil, List.length_cons, List.length_nil]
  omega

private theorem list_getElem_strictMono_filter_range {n : ℕ} (p : ℕ → Bool) :
    let l := (List.range n).filter p
    ∀ a b (ha : a < l.length) (hb : b < l.length), a < b → l[a] < l[b] := by
  have hpair : ((List.range n).filter p).Pairwise (· < ·) :=
    List.pairwise_lt_range.filter p
  exact fun a b ha hb hab => List.pairwise_iff_getElem.mp hpair a b ha hb hab

private theorem psiAssignSlots_spec {tbl : RoutingTable} (htbl : ValidRoutingTable tbl)
    {B : ℕ} {incs : List ((ℕ × ℕ) × Bool)} {slots : List RoutingEntry}
    (hslots_mem : ∀ e ∈ slots, e ∈ tbl.2)
    (hcap : ∀ i < 2 ^ tbl.1, ∀ j < 2 ^ tbl.1,
      (incs.filter fun e => decide (e.1.1 / B = i ∧ e.1.2 / B = j)).length ≤
      (slots.filter fun e => decide (e.1.getD i (2 ^ tbl.1) = j)).length)
    (hcl_bd : ∀ e ∈ incs, e.1.1 / B < 2 ^ tbl.1)
    (hvar_bd : ∀ e ∈ incs, e.1.2 / B < 2 ^ tbl.1) :
    let r := 2 ^ tbl.1
    let incSlots := psiAssignSlots r B incs slots
    incSlots.length = incs.length ∧
    (∀ idx < incs.length,
      let e := incs.getD idx ((0, 0), false)
      let s := incSlots.getD idx 0
      s < slots.length ∧ (slots.getD s ([], [])).1.getD (e.1.1 / B) r = e.1.2 / B) ∧
    (∀ idx₁ < incs.length, ∀ idx₂ < incs.length,
      (incs.getD idx₁ ((0, 0), false)).1.1 / B = (incs.getD idx₂ ((0, 0), false)).1.1 / B →
      incSlots.getD idx₁ 0 = incSlots.getD idx₂ 0 → idx₁ = idx₂) ∧
    (∀ idx₁ < incs.length, ∀ idx₂ < incs.length,
      (incs.getD idx₁ ((0, 0), false)).1.2 / B = (incs.getD idx₂ ((0, 0), false)).1.2 / B →
      incSlots.getD idx₁ 0 = incSlots.getD idx₂ 0 → idx₁ = idx₂) := by
  set r := 2 ^ tbl.1
  set incSlots := psiAssignSlots r B incs slots
  have hlen : incSlots.length = incs.length := psiAssignSlots_length r B incs slots
  have hget (idx : ℕ) (hidx : idx < incs.length) :
      let e := incs.getD idx ((0, 0), false)
      let i := e.1.1 / B
      let j := e.1.2 / B
      let ord :=
        ((incs.take idx).filter fun e' => decide (e'.1.1 / B = i ∧ e'.1.2 / B = j)).length
      let cellSlots := (List.range slots.length).filter fun s =>
        decide ((slots.getD s ([], [])).1.getD i r = j)
      incSlots.getD idx 0 = cellSlots.getD ord 0 ∧ ord < cellSlots.length := by
    have he_mem : incs.getD idx ((0, 0), false) ∈ incs := by
      rw [List.getD_eq_getElem _ _ hidx]; exact List.getElem_mem hidx
    set e := incs.getD idx ((0, 0), false)
    set i := e.1.1 / B
    set j := e.1.2 / B
    have hi : i < r := hcl_bd e he_mem
    have hj : j < r := hvar_bd e he_mem
    have hcell_len : ((List.range slots.length).filter fun s =>
        decide ((slots.getD s ([], [])).1.getD i r = j)).length =
        (slots.filter fun entry => decide (entry.1.getD i r = j)).length :=
      filter_range_length_eq_filter_length slots ([], [])
        (fun entry => decide (entry.1.getD i r = j))
    have hord_lt : ((incs.take idx).filter fun e' =>
        decide (e'.1.1 / B = i ∧ e'.1.2 / B = j)).length <
        (incs.filter fun e' => decide (e'.1.1 / B = i ∧ e'.1.2 / B = j)).length := by
      have htake : incs.take idx ++ [incs[idx]'hidx] = incs.take (idx + 1) :=
        (List.take_succ_eq_append_getElem hidx).symm
      obtain ⟨rest, hrest⟩ := List.take_prefix (idx + 1) incs
      have hself : decide ((incs[idx]'hidx).1.1 / B = i ∧ (incs[idx]'hidx).1.2 / B = j) = true := by
        have : incs[idx]'hidx = e := (List.getD_eq_getElem _ _ hidx).symm
        simp [this, i, j]
      have hrhs : (incs.filter fun e' => decide (e'.1.1 / B = i ∧ e'.1.2 / B = j)).length =
          ((incs.take idx).filter fun e' => decide (e'.1.1 / B = i ∧ e'.1.2 / B = j)).length +
            1 + (rest.filter fun e' => decide (e'.1.1 / B = i ∧ e'.1.2 / B = j)).length := by
        conv_lhs => rw [← hrest, ← htake]
        rw [List.append_assoc, List.filter_append, List.filter_append,
          List.length_append, List.length_append, List.filter_cons, hself]
        simp only [↓reduceIte, List.filter_nil, List.length_cons, List.length_nil]
        omega
      omega
    have hord_lt_cell : ((incs.take idx).filter fun e' =>
        decide (e'.1.1 / B = i ∧ e'.1.2 / B = j)).length <
        ((List.range slots.length).filter fun s =>
          decide ((slots.getD s ([], [])).1.getD i r = j)).length := by
      rw [hcell_len]; exact lt_of_lt_of_le hord_lt (hcap i hi j hj)
    refine ⟨psiAssignSlots_getD hidx, hord_lt_cell⟩
  have hprop : ∀ idx < incs.length,
      let e := incs.getD idx ((0, 0), false)
      let s := incSlots.getD idx 0
      s < slots.length ∧ (slots.getD s ([], [])).1.getD (e.1.1 / B) r = e.1.2 / B := by
    intro idx hidx
    obtain ⟨hslot_eq, hord_lt⟩ := hget idx hidx
    set e := incs.getD idx ((0, 0), false)
    set cellSlots := (List.range slots.length).filter fun s =>
      decide ((slots.getD s ([], [])).1.getD (e.1.1 / B) r = e.1.2 / B)
    have hmem_cell : incSlots.getD idx 0 ∈ cellSlots := by
      rw [hslot_eq, List.getD_eq_getElem _ _ hord_lt]
      exact List.getElem_mem hord_lt
    simp only [cellSlots, List.mem_filter, List.mem_range, decide_eq_true_eq] at hmem_cell
    exact hmem_cell
  have hinj_same_cell : ∀ idx₁ < incs.length, ∀ idx₂ < incs.length,
      (incs.getD idx₁ ((0, 0), false)).1.1 / B = (incs.getD idx₂ ((0, 0), false)).1.1 / B →
      (incs.getD idx₁ ((0, 0), false)).1.2 / B = (incs.getD idx₂ ((0, 0), false)).1.2 / B →
      incSlots.getD idx₁ 0 = incSlots.getD idx₂ 0 → idx₁ = idx₂ := by
    intro idx₁ h₁ idx₂ h₂ hi_eq hj_eq hs_eq
    by_contra hne
    have haux_lt : ∀ a b (ha : a < incs.length) (hb : b < incs.length), a < b →
        (incs.getD a ((0, 0), false)).1.1 / B = (incs.getD b ((0, 0), false)).1.1 / B →
        (incs.getD a ((0, 0), false)).1.2 / B = (incs.getD b ((0, 0), false)).1.2 / B →
        incSlots.getD a 0 < incSlots.getD b 0 := by
      intro a b ha hb hab hi' hj'
      obtain ⟨hsa, horda⟩ := hget a ha
      obtain ⟨hsb, hordb⟩ := hget b hb
      set i := (incs.getD a ((0, 0), false)).1.1 / B
      set j := (incs.getD a ((0, 0), false)).1.2 / B
      have hord_lt := list_filter_take_lt_of_lt incs
        (fun e' => decide (e'.1.1 / B = i ∧ e'.1.2 / B = j)) hab hb
        (by
          have : incs[a]'(lt_trans hab hb) = incs.getD a ((0, 0), false) :=
            (List.getD_eq_getElem _ _ ha).symm
          simp [this, i, j])
      rw [← hi', ← hj'] at hsb hordb
      rw [hsa, hsb, List.getD_eq_getElem _ _ horda, List.getD_eq_getElem _ _ hordb]
      exact list_getElem_strictMono_filter_range
        (fun s => decide ((slots.getD s ([], [])).1.getD i r = j)) _ _ horda hordb hord_lt
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := haux_lt idx₁ idx₂ h₁ h₂ hlt hi_eq hj_eq; omega
    · have := haux_lt idx₂ idx₁ h₂ h₁ hgt hi_eq.symm hj_eq.symm; omega
  refine ⟨hlen, hprop, ?_, ?_⟩
  · intro idx₁ h₁ idx₂ h₂ hi_eq hs_eq
    obtain ⟨_, hp₁⟩ := hprop idx₁ h₁
    obtain ⟨_, hp₂⟩ := hprop idx₂ h₂
    have hj_eq : (incs.getD idx₁ ((0, 0), false)).1.2 / B =
        (incs.getD idx₂ ((0, 0), false)).1.2 / B := by
      rw [← hp₁, ← hp₂, hi_eq, hs_eq]
    exact hinj_same_cell idx₁ h₁ idx₂ h₂ hi_eq hj_eq hs_eq
  · intro idx₁ h₁ idx₂ h₂ hj_eq hs_eq
    obtain ⟨hs₁, hp₁⟩ := hprop idx₁ h₁
    obtain ⟨_, hp₂⟩ := hprop idx₂ h₂
    set s := incSlots.getD idx₁ 0
    have hs_mem : slots.getD s ([], []) ∈ tbl.2 :=
      hslots_mem _ (by rw [List.getD_eq_getElem _ _ hs₁]; exact List.getElem_mem hs₁)
    obtain ⟨_, _, _, _, _, hend, _, hlinj⟩ := htbl.2.1 _ hs_mem
    have he₁_mem : incs.getD idx₁ ((0, 0), false) ∈ incs := by
      rw [List.getD_eq_getElem _ _ h₁]; exact List.getElem_mem h₁
    have he₂_mem : incs.getD idx₂ ((0, 0), false) ∈ incs := by
      rw [List.getD_eq_getElem _ _ h₂]; exact List.getElem_mem h₂
    have hi₁ : (incs.getD idx₁ ((0, 0), false)).1.1 / B < r := hcl_bd _ he₁_mem
    have hi₂ : (incs.getD idx₂ ((0, 0), false)).1.1 / B < r := hcl_bd _ he₂_mem
    have hpeq : (slots.getD s ([], [])).1.getD ((incs.getD idx₁ ((0, 0), false)).1.1 / B) r =
        (slots.getD s ([], [])).1.getD ((incs.getD idx₂ ((0, 0), false)).1.1 / B) r := by
      rw [hp₁, hj_eq, ← hp₂, hs_eq]
    have hpos_eq : ((slots.getD s ([], [])).2.getD ((incs.getD idx₁ ((0, 0), false)).1.1 / B)
          []).getD (2 * tbl.1) r =
        ((slots.getD s ([], [])).2.getD ((incs.getD idx₂ ((0, 0), false)).1.1 / B)
          []).getD (2 * tbl.1) r := by
      rw [hend _ hi₁, hend _ hi₂, hpeq]
    have hi_eq := hlinj (2 * tbl.1) le_rfl _ hi₁ _ hi₂ hpos_eq
    exact hinj_same_cell idx₁ h₁ idx₂ h₂ hi_eq hj_eq hs_eq

private theorem edgeAdj_benesHostEdgesH_iff {t B numClauses bound : ℕ}
    (hbound : 0 < bound) (incs : List ((ℕ × ℕ) × Bool))
    (slots : List RoutingEntry) (incSlots : List ℕ)
    {ℓ₁ ℓ₂ u₁ u₂ m₁ m₂ : ℕ}
    (hu₁ : u₁ < 2 ^ t) (hu₂ : u₂ < 2 ^ t)
    (hm₁ : m₁ < bound) (hm₂ : m₂ < bound) :
    edgeAdj (benesHostEdgesH t (2 ^ t) B numClauses bound incs slots incSlots)
      ((ℓ₁ * 2 ^ t + u₁) * bound + m₁) ((ℓ₂ * 2 ^ t + u₂) * bound + m₂) ↔
      (ℓ₁ < 2 * t ∧ ℓ₂ = ℓ₁ + 1 ∧ BenesStep t ℓ₁ u₁ u₂ ∧
        (ℓ₁ = 0 → maskValidLayer0 B numClauses incs incSlots u₁ m₁ = true) ∧
        (ℓ₁ + 1 = 2 * t → maskValidLayerLast B incs incSlots u₂ m₂ = true) ∧
        edgeCompat (2 ^ t) slots ℓ₁ u₁ u₂ m₁ m₂ = true) ∨
      (ℓ₂ < 2 * t ∧ ℓ₁ = ℓ₂ + 1 ∧ BenesStep t ℓ₂ u₂ u₁ ∧
        (ℓ₂ = 0 → maskValidLayer0 B numClauses incs incSlots u₂ m₂ = true) ∧
        (ℓ₂ + 1 = 2 * t → maskValidLayerLast B incs incSlots u₁ m₁ = true) ∧
        edgeCompat (2 ^ t) slots ℓ₂ u₂ u₁ m₂ m₁ = true) := by
  set r := 2 ^ t
  have hr : 0 < r := Nat.two_pow_pos t
  have hdiv_b (v m : ℕ) (hm : m < bound) : (v * bound + m) / bound = v := by
    rw [Nat.mul_comm v bound, Nat.mul_add_div hbound, Nat.div_eq_of_lt hm, Nat.add_zero]
  have hdiv_r (ℓ u : ℕ) (hu : u < r) : (ℓ * r + u) / r = ℓ := by
    rw [Nat.mul_comm ℓ r, Nat.mul_add_div hr, Nat.div_eq_of_lt hu, Nat.add_zero]
  constructor
  · rintro ⟨_, h1 | h2⟩
    · exact Or.inl ((mem_benesHostEdgesH_iff hbound incs slots incSlots hu₁ hu₂ hm₁ hm₂).mp h1)
    · exact Or.inr ((mem_benesHostEdgesH_iff hbound incs slots incSlots hu₂ hu₁ hm₂ hm₁).mp h2)
  · rintro (h1 | h2)
    · have hne : (ℓ₁ * r + u₁) * bound + m₁ ≠ (ℓ₂ * r + u₂) * bound + m₂ := by
        intro h
        have hv : ℓ₁ * r + u₁ = ℓ₂ * r + u₂ := by
          rw [← hdiv_b (ℓ₁ * r + u₁) m₁ hm₁, h, hdiv_b (ℓ₂ * r + u₂) m₂ hm₂]
        have hℓ : ℓ₁ = ℓ₂ := by rw [← hdiv_r ℓ₁ u₁ hu₁, hv, hdiv_r ℓ₂ u₂ hu₂]
        omega
      exact ⟨hne,
        Or.inl ((mem_benesHostEdgesH_iff hbound incs slots incSlots hu₁ hu₂ hm₁ hm₂).mpr h1)⟩
    · have hne : (ℓ₁ * r + u₁) * bound + m₁ ≠ (ℓ₂ * r + u₂) * bound + m₂ := by
        intro h
        have hv : ℓ₁ * r + u₁ = ℓ₂ * r + u₂ := by
          rw [← hdiv_b (ℓ₁ * r + u₁) m₁ hm₁, h, hdiv_b (ℓ₂ * r + u₂) m₂ hm₂]
        have hℓ : ℓ₁ = ℓ₂ := by rw [← hdiv_r ℓ₁ u₁ hu₁, hv, hdiv_r ℓ₂ u₂ hu₂]
        omega
      exact ⟨hne,
        Or.inr ((mem_benesHostEdgesH_iff hbound incs slots incSlots hu₂ hu₁ hm₂ hm₁).mpr h2)⟩

private theorem satToPSI_sound {tbl : RoutingTable} (htbl : ValidRoutingTable tbl)
    {ψ : CNF ℕ} {B : ℕ}
    (hcl_bd : ψ.length ≤ 2 ^ tbl.1 * B)
    (hdense : ∀ c ∈ ψ, ∀ l ∈ c, l.1 < ψ.numVars)
    {slots : List RoutingEntry} (hslots_mem : ∀ e ∈ slots, e ∈ tbl.2)
    (hslot_prop : ∀ idx < (psiIncidences ψ).length,
      let e := (psiIncidences ψ).getD idx ((0, 0), false)
      let s := (psiAssignSlots (2 ^ tbl.1) B (psiIncidences ψ) slots).getD idx 0
      s < slots.length ∧ (slots.getD s ([], [])).1.getD (e.1.1 / B) (2 ^ tbl.1) = e.1.2 / B)
    (hincs_cl : ∀ e ∈ psiIncidences ψ, e.1.1 / B < 2 ^ tbl.1)
    (hincs_var : ∀ e ∈ psiIncidences ψ, e.1.2 / B < 2 ^ tbl.1)
    (hmem : PSIInstance.mk (4 * tbl.1 * 2 ^ tbl.1) (benesEdgesG tbl.1 (2 ^ tbl.1))
      ((2 * tbl.1 + 1) * 2 ^ tbl.1 * 2 ^ (3 * B) + (2 * tbl.1 - 1) * 2 ^ tbl.1)
      (benesHostEdgesH tbl.1 (2 ^ tbl.1) B ψ.length (2 ^ (3 * B)) (psiIncidences ψ) slots
        (psiAssignSlots (2 ^ tbl.1) B (psiIncidences ψ) slots))
      (benesHostColor tbl.1 (2 ^ tbl.1) (2 ^ (3 * B))) ∈ PSI) :
    ψ.Satisfiable := by
  set t := tbl.1
  set r := 2 ^ t
  set bound := 2 ^ (3 * B)
  set incs := psiIncidences ψ
  set incSlots := psiAssignSlots r B incs slots
  set n := (2 * t + 1) * r * bound + (2 * t - 1) * r
  have ht : 1 ≤ t := htbl.1
  have hr : 0 < r := Nat.two_pow_pos t
  have hbound : 0 < bound := Nat.two_pow_pos (3 * B)
  have hbenes_le_k : (2 * t + 1) * r ≤ 4 * t * r := by nlinarith
  rcases hmem with ⟨Φ, hcol, hedge⟩
  have hΦ_benes (ℓ u : ℕ) (hℓ : ℓ ≤ 2 * t) (hu : u < r) :
      have hv : ℓ * r + u < 4 * t * r := by
        have h1 : (ℓ + 1) * r ≤ (2 * t + 1) * r := Nat.mul_le_mul_right r (by omega)
        have h2 : (ℓ + 1) * r = ℓ * r + r := by ring
        omega
      (Φ ⟨ℓ * r + u, hv⟩).val < (2 * t + 1) * r * bound ∧
      (Φ ⟨ℓ * r + u, hv⟩).val / bound = ℓ * r + u := by
    intro hv
    have hc := hcol ⟨ℓ * r + u, hv⟩
    dsimp only at hc
    rw [benesHostColor_getD (Φ ⟨ℓ * r + u, hv⟩).isLt] at hc
    have hv_lt : ℓ * r + u < (2 * t + 1) * r := by
      have h1 : (ℓ + 1) * r ≤ (2 * t + 1) * r := Nat.mul_le_mul_right r (by omega)
      have h2 : (ℓ + 1) * r = ℓ * r + r := by ring
      omega
    split_ifs at hc with hlt
    · exact ⟨hlt, hc⟩
    · omega
  let maskAt (ℓ u : ℕ) : ℕ :=
    if h : ℓ * r + u < 4 * t * r then (Φ ⟨ℓ * r + u, h⟩).val % bound else 0
  have hmask_lt (ℓ u : ℕ) : maskAt ℓ u < bound := by
    dsimp only [maskAt]
    split_ifs
    · exact Nat.mod_lt _ hbound
    · exact hbound
  have hΦ_eq (ℓ u : ℕ) (hℓ : ℓ ≤ 2 * t) (hu : u < r) :
      have hv : ℓ * r + u < 4 * t * r := by
        have h1 : (ℓ + 1) * r ≤ (2 * t + 1) * r := Nat.mul_le_mul_right r (by omega)
        have h2 : (ℓ + 1) * r = ℓ * r + r := by ring
        omega
      (Φ ⟨ℓ * r + u, hv⟩).val = (ℓ * r + u) * bound + maskAt ℓ u := by
    intro hv
    have hb := (hΦ_benes ℓ u hℓ hu).2
    have hdm := Nat.div_add_mod (Φ ⟨ℓ * r + u, hv⟩).val bound
    dsimp only [maskAt]
    simp only [hv, ↓reduceDIte]
    rw [hb] at hdm
    linarith
  have hedge_step (ℓ u w : ℕ) (hℓ : ℓ < 2 * t) (hu : u < r) (hw' : w < r)
      (hst : BenesStep t ℓ u w) :
      (ℓ = 0 → maskValidLayer0 B ψ.length incs incSlots u (maskAt 0 u) = true) ∧
      (ℓ + 1 = 2 * t → maskValidLayerLast B incs incSlots w (maskAt (2 * t) w) = true) ∧
      edgeCompat r slots ℓ u w (maskAt ℓ u) (maskAt (ℓ + 1) w) = true := by
    have hv₁ : ℓ * r + u < 4 * t * r := by
      have h1 : (ℓ + 1) * r ≤ (2 * t + 1) * r := Nat.mul_le_mul_right r (by omega)
      have h2 : (ℓ + 1) * r = ℓ * r + r := by ring
      omega
    have hv₂ : (ℓ + 1) * r + w < 4 * t * r := by
      have h1 : (ℓ + 2) * r ≤ (2 * t + 1) * r := Nat.mul_le_mul_right r (by omega)
      have h2 : (ℓ + 2) * r = (ℓ + 1) * r + r := by ring
      omega
    have hG : edgeAdj (benesEdgesG t r) (ℓ * r + u) ((ℓ + 1) * r + w) :=
      (edgeAdj_benesEdgesG_iff hv₁ hv₂).mpr ⟨ℓ, hℓ, u, hu, w, hw', hst, Or.inl ⟨rfl, rfl⟩⟩
    have hH := hedge ⟨ℓ * r + u, hv₁⟩ ⟨(ℓ + 1) * r + w, hv₂⟩ hG
    dsimp only at hH
    rw [hΦ_eq ℓ u (by omega) hu, hΦ_eq (ℓ + 1) w (by omega) hw'] at hH
    have hiff := (edgeAdj_benesHostEdgesH_iff hbound incs slots incSlots
      hu hw' (hmask_lt ℓ u) (hmask_lt (ℓ + 1) w)).mp hH
    rcases hiff with ⟨_, _, _, h0, hlast, hcomp⟩ | ⟨_, hbad, _⟩
    · exact ⟨fun h => by subst h; exact h0 rfl, fun h => by rw [← h]; exact hlast h, hcomp⟩
    · omega
  have hvalid0 (i : ℕ) (hi : i < r) :
      maskValidLayer0 B ψ.length incs incSlots i (maskAt 0 i) = true :=
    (hedge_step 0 i i (by omega) hi hi (Or.inl rfl)).1 rfl
  have hvalidLast (j : ℕ) (hj : j < r) :
      maskValidLayerLast B incs incSlots j (maskAt (2 * t) j) = true :=
    (hedge_step (2 * t - 1) j j (by omega) hj hj (Or.inl rfl)).2.1 (by omega)
  have hprop_bit (idx : ℕ) (hidx : idx < incs.length) :
      (maskAt 0 ((incs.getD idx ((0, 0), false)).1.1 / B)).testBit (incSlots.getD idx 0) =
      (maskAt (2 * t) ((incs.getD idx ((0, 0), false)).1.2 / B)).testBit (incSlots.getD idx 0) := by
    set e := incs.getD idx ((0, 0), false)
    set s := incSlots.getD idx 0
    obtain ⟨hs_lt, hsend⟩ := hslot_prop idx hidx
    have hs_mem : slots.getD s ([], []) ∈ tbl.2 :=
      hslots_mem _ (by rw [List.getD_eq_getElem _ _ hs_lt]; exact List.getElem_mem hs_lt)
    obtain ⟨_, _, _, hbd, hstart, hend, hstep, _⟩ := htbl.2.1 _ hs_mem
    have he_mem : e ∈ incs := by
      dsimp only [e]; rw [List.getD_eq_getElem _ _ hidx]; exact List.getElem_mem hidx
    have hi : e.1.1 / B < r := hincs_cl e he_mem
    set entry := slots.getD s ([], [])
    have hpath : ∀ ℓ ≤ 2 * t,
        (maskAt 0 (e.1.1 / B)).testBit s =
          (maskAt ℓ ((entry.2.getD (e.1.1 / B) []).getD ℓ r)).testBit s := by
      intro ℓ
      induction ℓ with
      | zero => intro _; rw [hstart (e.1.1 / B) hi]
      | succ ℓ ih =>
        intro hℓ
        rw [ih (by omega)]
        set u := (entry.2.getD (e.1.1 / B) []).getD ℓ r
        set w := (entry.2.getD (e.1.1 / B) []).getD (ℓ + 1) r
        have hu : u < r := hbd (e.1.1 / B) hi ℓ (by omega)
        have hw' : w < r := hbd (e.1.1 / B) hi (ℓ + 1) hℓ
        have hst : BenesStep t ℓ u w := hstep (e.1.1 / B) hi ℓ (by omega)
        have hcomp := (hedge_step ℓ u w (by omega) hu hw' hst).2.2
        exact (edgeCompat_eq_true_iff.mp hcomp) s hs_lt ⟨e.1.1 / B, hi, rfl, rfl⟩
    have h2t := hpath (2 * t) le_rfl
    rw [hend (e.1.1 / B) hi, hsend] at h2t
    exact h2t
  classical
  let α : ℕ → Bool := fun v =>
    if h : ∃ idx < incs.length, (incs.getD idx ((0, 0), false)).1.2 = v then
      (maskAt (2 * t) (v / B)).testBit (incSlots.getD (Classical.choose h) 0)
    else false
  have hα_eq (idx : ℕ) (hidx : idx < incs.length) :
      (maskAt (2 * t) ((incs.getD idx ((0, 0), false)).1.2 / B)).testBit (incSlots.getD idx 0) =
      α (incs.getD idx ((0, 0), false)).1.2 := by
    set e := incs.getD idx ((0, 0), false)
    have hex : ∃ idx' < incs.length, (incs.getD idx' ((0, 0), false)).1.2 = e.1.2 :=
      ⟨idx, hidx, rfl⟩
    dsimp only [α]
    simp only [hex, ↓reduceDIte]
    set idx₀ := Classical.choose hex
    obtain ⟨hidx₀, hv₀⟩ := Classical.choose_spec hex
    have he_mem : e ∈ incs := by
      dsimp only [e]; rw [List.getD_eq_getElem _ _ hidx]; exact List.getElem_mem hidx
    have hj : e.1.2 / B < r := hincs_var e he_mem
    have hvl := maskValidLayerLast_eq_true_iff.mp (hvalidLast (e.1.2 / B) hj)
    exact hvl idx hidx rfl idx₀ hidx₀ hv₀
  refine ⟨α, ?_⟩
  rw [CNF.eval_eq_true_iff]
  intro cl hcl
  obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.mp hcl
  have hci : c / B < r := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
  have hv0 := maskValidLayer0_eq_true_iff.mp (hvalid0 (c / B) hci)
  obtain ⟨idx, hidx, hce, hbit⟩ := hv0 c hc rfl
  rw [Clause.eval_eq_true_iff]
  have he_mem : incs.getD idx ((0, 0), false) ∈ incs := by
    rw [List.getD_eq_getElem _ _ hidx]; exact List.getElem_mem hidx
  obtain ⟨c', hc', hlit, hcc'⟩ := (psiIncidences_mem_iff ψ hdense _).mp he_mem
  have hceq : c' = c := by rw [← hcc', hce]
  subst hceq
  rw [List.getD_eq_getElem _ _ hc] at hlit
  refine ⟨((incs.getD idx ((0, 0), false)).1.2, (incs.getD idx ((0, 0), false)).2), hlit, ?_⟩
  rw [← hα_eq idx hidx, ← hprop_bit idx hidx]
  simpa only [hce] using hbit

private theorem satToPSI_complete {tbl : RoutingTable} (htbl : ValidRoutingTable tbl)
    {ψ : CNF ℕ} {B : ℕ}
    (hdense : ∀ c ∈ ψ, ∀ l ∈ c, l.1 < ψ.numVars)
    {slots : List RoutingEntry} (hslots_len : slots.length = 3 * B)
    (hslots_mem : ∀ e ∈ slots, e ∈ tbl.2)
    (hslot_prop : ∀ idx < (psiIncidences ψ).length,
      let e := (psiIncidences ψ).getD idx ((0, 0), false)
      let s := (psiAssignSlots (2 ^ tbl.1) B (psiIncidences ψ) slots).getD idx 0
      s < slots.length ∧ (slots.getD s ([], [])).1.getD (e.1.1 / B) (2 ^ tbl.1) = e.1.2 / B)
    (hslot_inj_cl : ∀ idx₁ < (psiIncidences ψ).length, ∀ idx₂ < (psiIncidences ψ).length,
      ((psiIncidences ψ).getD idx₁ ((0, 0), false)).1.1 / B =
        ((psiIncidences ψ).getD idx₂ ((0, 0), false)).1.1 / B →
      (psiAssignSlots (2 ^ tbl.1) B (psiIncidences ψ) slots).getD idx₁ 0 =
        (psiAssignSlots (2 ^ tbl.1) B (psiIncidences ψ) slots).getD idx₂ 0 →
      idx₁ = idx₂)
    (hincs_cl : ∀ e ∈ psiIncidences ψ, e.1.1 / B < 2 ^ tbl.1)
    (hsat : ψ.Satisfiable) :
    PSIInstance.mk (4 * tbl.1 * 2 ^ tbl.1) (benesEdgesG tbl.1 (2 ^ tbl.1))
      ((2 * tbl.1 + 1) * 2 ^ tbl.1 * 2 ^ (3 * B) + (2 * tbl.1 - 1) * 2 ^ tbl.1)
      (benesHostEdgesH tbl.1 (2 ^ tbl.1) B ψ.length (2 ^ (3 * B)) (psiIncidences ψ) slots
        (psiAssignSlots (2 ^ tbl.1) B (psiIncidences ψ) slots))
      (benesHostColor tbl.1 (2 ^ tbl.1) (2 ^ (3 * B))) ∈ PSI := by
  set t := tbl.1
  set r := 2 ^ t
  set Δ := 3 * B
  set bound := 2 ^ Δ
  set incs := psiIncidences ψ
  set incSlots := psiAssignSlots r B incs slots
  set n := (2 * t + 1) * r * bound + (2 * t - 1) * r
  have ht : 1 ≤ t := htbl.1
  have hr : 0 < r := Nat.two_pow_pos t
  have hbound : 0 < bound := Nat.two_pow_pos Δ
  obtain ⟨α, hα⟩ := hsat
  classical
  let bitFn (ℓ u s : ℕ) : Bool :=
    if h : ∃ idx < incs.length, incSlots.getD idx 0 = s ∧
        ((slots.getD s ([], [])).2.getD
          ((incs.getD idx ((0, 0), false)).1.1 / B) []).getD ℓ r = u
    then α (incs.getD (Classical.choose h) ((0, 0), false)).1.2
    else false
  have hbitFn_of_idx (ℓ : ℕ) (hℓ : ℓ ≤ 2 * t) (idx : ℕ) (hidx : idx < incs.length) :
      bitFn ℓ
        (((slots.getD (incSlots.getD idx 0) ([], [])).2.getD
          ((incs.getD idx ((0, 0), false)).1.1 / B) []).getD ℓ r)
        (incSlots.getD idx 0) = α (incs.getD idx ((0, 0), false)).1.2 := by
    set e := incs.getD idx ((0, 0), false)
    set s := incSlots.getD idx 0
    set u := ((slots.getD s ([], [])).2.getD (e.1.1 / B) []).getD ℓ r
    have hex : ∃ idx' < incs.length, incSlots.getD idx' 0 = s ∧
        ((slots.getD s ([], [])).2.getD
          ((incs.getD idx' ((0, 0), false)).1.1 / B) []).getD ℓ r = u := ⟨idx, hidx, rfl, rfl⟩
    dsimp only [bitFn]
    simp only [hex, ↓reduceDIte]
    set idx₀ := Classical.choose hex
    obtain ⟨hidx₀, hs₀, hu₀⟩ := Classical.choose_spec hex
    obtain ⟨hs_lt, _⟩ := hslot_prop idx hidx
    have hs_mem : slots.getD s ([], []) ∈ tbl.2 :=
      hslots_mem _ (by rw [List.getD_eq_getElem _ _ hs_lt]; exact List.getElem_mem hs_lt)
    obtain ⟨_, _, _, _, _, _, _, hlinj⟩ := htbl.2.1 _ hs_mem
    have he_mem : e ∈ incs := by
      dsimp only [e]; rw [List.getD_eq_getElem _ _ hidx]; exact List.getElem_mem hidx
    have he₀_mem : incs.getD idx₀ ((0, 0), false) ∈ incs := by
      rw [List.getD_eq_getElem _ _ hidx₀]; exact List.getElem_mem hidx₀
    have hi_eq : (incs.getD idx₀ ((0, 0), false)).1.1 / B = e.1.1 / B :=
      hlinj ℓ hℓ _ (hincs_cl _ he₀_mem) _ (hincs_cl _ he_mem) hu₀
    have hidx_eq : idx₀ = idx := hslot_inj_cl idx₀ hidx₀ idx hidx hi_eq hs₀
    rw [hidx_eq]
  let maskFn (ℓ u : ℕ) : ℕ := maskOfBits Δ (bitFn ℓ u)
  have hmask_lt (ℓ u : ℕ) : maskFn ℓ u < bound := maskOfBits_lt Δ (bitFn ℓ u)
  let Φ : Fin (4 * t * r) → Fin n := fun v =>
    if h : v.val < (2 * t + 1) * r then
      ⟨v.val * bound + maskFn (v.val / r) (v.val % r), by
        have h1 : (v.val + 1) * bound ≤ (2 * t + 1) * r * bound :=
          Nat.mul_le_mul_right bound h
        have h2 : (v.val + 1) * bound = v.val * bound + bound := by ring
        have h3 := hmask_lt (v.val / r) (v.val % r)
        omega⟩
    else
      ⟨(2 * t + 1) * r * bound + (v.val - (2 * t + 1) * r), by
        have hsum : (2 * t + 1) * r + (2 * t - 1) * r = 4 * t * r := by
          have : (2 * t + 1) + (2 * t - 1) = 4 * t := by omega
          rw [← Nat.add_mul, this]
        have hvlt := v.isLt
        omega⟩
  have hcheck_dir : ∀ ℓ < 2 * t, ∀ u < r, ∀ w < r, BenesStep t ℓ u w →
      (ℓ = 0 → maskValidLayer0 B ψ.length incs incSlots u (maskFn 0 u) = true) ∧
      (ℓ + 1 = 2 * t → maskValidLayerLast B incs incSlots w (maskFn (2 * t) w) = true) ∧
      edgeCompat r slots ℓ u w (maskFn ℓ u) (maskFn (ℓ + 1) w) = true := by
    intro ℓ hℓ u hu w hw' _
    refine ⟨?_, ?_, ?_⟩
    · intro hℓ0
      subst hℓ0
      rw [maskValidLayer0_eq_true_iff]
      intro c hc hcu
      have hcl_eval := (CNF.eval_eq_true_iff α ψ).mp hα (ψ[c]'hc) (List.getElem_mem hc)
      obtain ⟨lit, hlit, hlit_sat⟩ := (Clause.eval_eq_true_iff α _).mp hcl_eval
      have he_mem : ((c, lit.1), lit.2) ∈ incs :=
        (psiIncidences_mem_iff ψ hdense _).mpr
          ⟨c, hc, by rw [List.getD_eq_getElem _ _ hc]; exact hlit, rfl⟩
      obtain ⟨idx, hidx, hidx_eq⟩ := List.mem_iff_getElem.mp he_mem
      have hget_eq : incs.getD idx ((0, 0), false) = ((c, lit.1), lit.2) := by
        rw [List.getD_eq_getElem _ _ hidx, hidx_eq]
      refine ⟨idx, hidx, by rw [hget_eq], ?_⟩
      obtain ⟨hs_lt, _⟩ := hslot_prop idx hidx
      have hs_lt_Δ : incSlots.getD idx 0 < Δ := lt_of_lt_of_eq hs_lt hslots_len
      dsimp only [maskFn]
      rw [testBit_maskOfBits Δ _ hs_lt_Δ]
      have hs_mem : slots.getD (incSlots.getD idx 0) ([], []) ∈ tbl.2 :=
        hslots_mem _ (by rw [List.getD_eq_getElem _ _ hs_lt]; exact List.getElem_mem hs_lt)
      obtain ⟨_, _, _, _, hstart, _, _, _⟩ := htbl.2.1 _ hs_mem
      have hst0 : ((slots.getD (incSlots.getD idx 0) ([], [])).2.getD
          ((incs.getD idx ((0, 0), false)).1.1 / B) []).getD 0 r = u := by
        rw [hget_eq]; dsimp only; rw [hcu, hstart u hu]
      have hbf := hbitFn_of_idx 0 (by omega) idx hidx
      rw [hst0, hget_eq] at hbf
      rw [hbf, hget_eq]
      exact hlit_sat
    · intro _
      rw [maskValidLayerLast_eq_true_iff]
      intro idx₁ h₁ hj₁ idx₂ h₂ hv
      obtain ⟨hs₁_lt, hsend₁⟩ := hslot_prop idx₁ h₁
      obtain ⟨hs₂_lt, hsend₂⟩ := hslot_prop idx₂ h₂
      have hs₁_Δ : incSlots.getD idx₁ 0 < Δ := lt_of_lt_of_eq hs₁_lt hslots_len
      have hs₂_Δ : incSlots.getD idx₂ 0 < Δ := lt_of_lt_of_eq hs₂_lt hslots_len
      dsimp only [maskFn]
      rw [testBit_maskOfBits Δ _ hs₁_Δ, testBit_maskOfBits Δ _ hs₂_Δ]
      have he₁_mem : incs.getD idx₁ ((0, 0), false) ∈ incs := by
        rw [List.getD_eq_getElem _ _ h₁]; exact List.getElem_mem h₁
      have he₂_mem : incs.getD idx₂ ((0, 0), false) ∈ incs := by
        rw [List.getD_eq_getElem _ _ h₂]; exact List.getElem_mem h₂
      have hm₁_mem : slots.getD (incSlots.getD idx₁ 0) ([], []) ∈ tbl.2 :=
        hslots_mem _
          (by rw [List.getD_eq_getElem _ _ hs₁_lt]; exact List.getElem_mem hs₁_lt)
      have hm₂_mem : slots.getD (incSlots.getD idx₂ 0) ([], []) ∈ tbl.2 :=
        hslots_mem _
          (by rw [List.getD_eq_getElem _ _ hs₂_lt]; exact List.getElem_mem hs₂_lt)
      have hend₁ := (htbl.2.1 _ hm₁_mem).2.2.2.2.2.1 _ (hincs_cl _ he₁_mem)
      have hend₂ := (htbl.2.1 _ hm₂_mem).2.2.2.2.2.1 _ (hincs_cl _ he₂_mem)
      have hbf₁ := hbitFn_of_idx (2 * t) le_rfl idx₁ h₁
      have hbf₂ := hbitFn_of_idx (2 * t) le_rfl idx₂ h₂
      rw [hend₁, hsend₁, hj₁] at hbf₁
      rw [hend₂, hsend₂, hv, hj₁] at hbf₂
      rw [hbf₁, hbf₂]
    · rw [edgeCompat_eq_true_iff]
      intro s hs ⟨i, hi, hpu, hpw⟩
      have hs_Δ : s < Δ := lt_of_lt_of_eq hs hslots_len
      dsimp only [maskFn]
      rw [testBit_maskOfBits Δ _ hs_Δ, testBit_maskOfBits Δ _ hs_Δ]
      have hs_mem : slots.getD s ([], []) ∈ tbl.2 :=
        hslots_mem _ (by rw [List.getD_eq_getElem _ _ hs]; exact List.getElem_mem hs)
      obtain ⟨_, _, _, _, _, _, _, hlinj⟩ := htbl.2.1 _ hs_mem
      have hex_iff : (∃ idx < incs.length, incSlots.getD idx 0 = s ∧
            ((slots.getD s ([], [])).2.getD
              ((incs.getD idx ((0, 0), false)).1.1 / B) []).getD ℓ r = u) ↔
          (∃ idx < incs.length, incSlots.getD idx 0 = s ∧
            ((slots.getD s ([], [])).2.getD
              ((incs.getD idx ((0, 0), false)).1.1 / B) []).getD (ℓ + 1) r = w) := by
        constructor
        · rintro ⟨idx, hidx, hsi, hpi⟩
          have he_mem : incs.getD idx ((0, 0), false) ∈ incs := by
            rw [List.getD_eq_getElem _ _ hidx]; exact List.getElem_mem hidx
          have hi_eq : (incs.getD idx ((0, 0), false)).1.1 / B = i :=
            hlinj ℓ (by omega) _ (hincs_cl _ he_mem) i hi (hpi.trans hpu.symm)
          exact ⟨idx, hidx, hsi, by rw [hi_eq]; exact hpw⟩
        · rintro ⟨idx, hidx, hsi, hpi⟩
          have he_mem : incs.getD idx ((0, 0), false) ∈ incs := by
            rw [List.getD_eq_getElem _ _ hidx]; exact List.getElem_mem hidx
          have hi_eq : (incs.getD idx ((0, 0), false)).1.1 / B = i :=
            hlinj (ℓ + 1) (by omega) _ (hincs_cl _ he_mem) i hi (hpi.trans hpw.symm)
          exact ⟨idx, hidx, hsi, by rw [hi_eq]; exact hpu⟩
      by_cases hex₁ : ∃ idx < incs.length, incSlots.getD idx 0 = s ∧
          ((slots.getD s ([], [])).2.getD
            ((incs.getD idx ((0, 0), false)).1.1 / B) []).getD ℓ r = u
      · obtain ⟨idx, hidx, hsi, hpi⟩ := hex₁
        have he_mem : incs.getD idx ((0, 0), false) ∈ incs := by
          rw [List.getD_eq_getElem _ _ hidx]; exact List.getElem_mem hidx
        have hi_eq : (incs.getD idx ((0, 0), false)).1.1 / B = i :=
          hlinj ℓ (by omega) _ (hincs_cl _ he_mem) i hi (hpi.trans hpu.symm)
        have h1 := hbitFn_of_idx ℓ (by omega) idx hidx
        have h2 := hbitFn_of_idx (ℓ + 1) (by omega) idx hidx
        rw [hsi, hpi] at h1
        rw [hsi, hi_eq, hpw] at h2
        rw [h1, h2]
      · have hex₂ := mt hex_iff.mpr hex₁
        dsimp only [bitFn]
        simp only [hex₁, hex₂, ↓reduceDIte]
  refine ⟨Φ, ?_, ?_⟩
  · intro v
    dsimp only
    rw [benesHostColor_getD (Φ v).isLt]
    dsimp only [Φ]
    split_ifs with hv hlt hlt
    · simp only
      rw [Nat.mul_comm v.val bound, Nat.mul_add_div hbound,
        Nat.div_eq_of_lt (hmask_lt _ _), Nat.add_zero]
    · exfalso
      simp only at hlt
      have h1 : (v.val + 1) * bound ≤ (2 * t + 1) * r * bound :=
        Nat.mul_le_mul_right bound hv
      have h2 : (v.val + 1) * bound = v.val * bound + bound := by ring
      have h3 := hmask_lt (v.val / r) (v.val % r)
      omega
    · exfalso
      simp only at hlt
      omega
    · simp only
      omega
  · intro v₁ v₂ hG
    dsimp only at hG ⊢
    rw [edgeAdj_benesEdgesG_iff v₁.isLt v₂.isLt] at hG
    have hΦ_val (ℓ u : ℕ) (hℓ : ℓ ≤ 2 * t) (hu : u < r)
        (hv : ℓ * r + u < 4 * t * r) :
        (Φ ⟨ℓ * r + u, hv⟩).val = (ℓ * r + u) * bound + maskFn ℓ u := by
      have hlt : ℓ * r + u < (2 * t + 1) * r := by
        have h1 : (ℓ + 1) * r ≤ (2 * t + 1) * r := Nat.mul_le_mul_right r (by omega)
        have h2 : (ℓ + 1) * r = ℓ * r + r := by ring
        omega
      have hdiv : (ℓ * r + u) / r = ℓ := by
        rw [Nat.mul_comm ℓ r, Nat.mul_add_div hr, Nat.div_eq_of_lt hu, Nat.add_zero]
      have hmod : (ℓ * r + u) % r = u := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hu]
      dsimp only [Φ]
      simp only [hlt, ↓reduceDIte, hdiv, hmod]
    obtain ⟨ℓ, hℓ, u, hu, w, hw', hst, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hG
    · have hv₁ : v₁ = ⟨ℓ * r + u, by rw [← h1]; exact v₁.isLt⟩ := Fin.ext h1
      have hv₂ : v₂ = ⟨(ℓ + 1) * r + w, by rw [← h2]; exact v₂.isLt⟩ := Fin.ext h2
      rw [hv₁, hv₂, hΦ_val ℓ u (by omega) hu, hΦ_val (ℓ + 1) w (by omega) hw']
      rw [edgeAdj_benesHostEdgesH_iff hbound incs slots incSlots hu hw'
        (hmask_lt ℓ u) (hmask_lt (ℓ + 1) w)]
      obtain ⟨h0, hlast, hcomp⟩ := hcheck_dir ℓ hℓ u hu w hw' hst
      exact Or.inl ⟨hℓ, rfl, hst, fun h => by subst h; exact h0 rfl,
        fun h => by rw [h]; exact hlast h, hcomp⟩
    · have hv₂ : v₂ = ⟨ℓ * r + u, by rw [← h1]; exact v₂.isLt⟩ := Fin.ext h1
      have hv₁ : v₁ = ⟨(ℓ + 1) * r + w, by rw [← h2]; exact v₁.isLt⟩ := Fin.ext h2
      rw [hv₁, hv₂, hΦ_val (ℓ + 1) w (by omega) hw', hΦ_val ℓ u (by omega) hu]
      rw [edgeAdj_benesHostEdgesH_iff hbound incs slots incSlots hw' hu
        (hmask_lt (ℓ + 1) w) (hmask_lt ℓ u)]
      obtain ⟨h0, hlast, hcomp⟩ := hcheck_dir ℓ hℓ u hu w hw' hst
      exact Or.inr ⟨hℓ, rfl, hst, fun h => by subst h; exact h0 rfl,
        fun h => by rw [h]; exact hlast h, hcomp⟩

/-- **Correctness of `satToPSI`**: for any valid Beneš routing table `tbl` and any formula
`φ : CNF ℕ`, `satToPSI tbl φ ∈ PSI ↔ φ ∈ ThreeSAT`. -/
theorem satToPSI_mem_iff {tbl : RoutingTable} (htbl : ValidRoutingTable tbl) (φ : CNF ℕ) :
    satToPSI tbl φ ∈ PSI ↔ φ ∈ ThreeSAT := by
  set t := tbl.1
  set r := 2 ^ t
  have ht : 1 ≤ t := htbl.1
  have hr : 0 < r := Nat.two_pow_pos t
  have hk_pos : 0 < 4 * t * r := by positivity
  by_cases hw : ∀ c ∈ φ, c.length ≤ 3
  · set ψ := toThreeOccurrenceDense φ
    set B := max 1 (max ((ψ.length + r - 1) / r) ((ψ.numVars + r - 1) / r))
    set Δ := 3 * B
    have hB : 0 < B := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    rw [satToPSI_eq_of_valid htbl hw]
    set incs := psiIncidences ψ
    set mat0 := psiDemandMat r B incs
    set mat := padMatrix r Δ mat0
    set decomp := decompMatrix r tbl.2 mat
    set slots := psiExpandSlots Δ decomp
    have hψ_w : ∀ c ∈ ψ, c.length ≤ 3 := width_toThreeOccurrenceDense (by omega) hw
    have hψ_occ : ∀ v, ψ.vars.count v ≤ 3 := count_vars_toThreeOccurrenceDense_le φ
    have hψ_dense : ∀ c ∈ ψ, ∀ l ∈ c, l.1 < ψ.numVars := by
      intro c hc l hl
      have hv : l.1 ∈ ψ.vars.toFinset := by
        rw [List.mem_toFinset, CNF.mem_vars]
        exact ⟨c, hc, l.2, hl⟩
      rw [vars_toThreeOccurrenceDense_eq_range_numVars] at hv
      exact Finset.mem_range.mp hv
    have hcl_bd : ψ.length ≤ r * B := by
      have h1 : (ψ.length + r - 1) / r ≤ B := (le_max_left _ _).trans (le_max_right _ _)
      have h2 := Nat.div_add_mod (ψ.length + r - 1) r
      have h3 : (ψ.length + r - 1) % r < r := Nat.mod_lt _ hr
      have h4 : r * ((ψ.length + r - 1) / r) ≤ r * B := Nat.mul_le_mul_left r h1
      omega
    have hnv_bd : ψ.numVars ≤ r * B := by
      have h1 : (ψ.numVars + r - 1) / r ≤ B := (le_max_right _ _).trans (le_max_right _ _)
      have h2 := Nat.div_add_mod (ψ.numVars + r - 1) r
      have h3 : (ψ.numVars + r - 1) % r < r := Nat.mod_lt _ hr
      have h4 : r * ((ψ.numVars + r - 1) / r) ≤ r * B := Nat.mul_le_mul_left r h1
      omega
    obtain ⟨hR0, hC0⟩ := psiDemandMat_rowSum_le hB hψ_w hψ_occ hcl_bd hnv_bd hψ_dense
    have hmat0_len : mat0.length = r * r := psiDemandMat_length r B incs
    obtain ⟨_, hdom, hRmat, hCmat⟩ := padMatrix_spec hr hmat0_len hR0 hC0
    obtain ⟨hdec_mem, hdec_sum, hdec_cell⟩ := decompMatrix_spec htbl hRmat hCmat
    obtain ⟨hslots_len, hslots_mem, hslots_cell⟩ := psiExpandSlots_spec hdec_mem hdec_sum
    have hcap : ∀ i < r, ∀ j < r,
        (incs.filter fun e => decide (e.1.1 / B = i ∧ e.1.2 / B = j)).length ≤
        (slots.filter fun e => decide (e.1.getD i r = j)).length := by
      intro i hi j hj
      rw [hslots_cell i j, hdec_cell i hi j hj]
      have hlt : i * r + j < r * r := by nlinarith
      rw [← psiDemandMat_getD hi hj incs]
      exact hdom (i * r + j) hlt
    have hincs_cl : ∀ e ∈ incs, e.1.1 / B < r := by
      intro e he
      obtain ⟨c, hc, _, rfl⟩ := (psiIncidences_mem_iff ψ hψ_dense e).mp he
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
    have hincs_var : ∀ e ∈ incs, e.1.2 / B < r := by
      intro e he
      obtain ⟨c, hc, hlit, _⟩ := (psiIncidences_mem_iff ψ hψ_dense e).mp he
      have hcmem : ψ.getD c [] ∈ ψ := by
        rw [List.getD_eq_getElem _ _ hc]; exact List.getElem_mem hc
      have hv : e.1.2 < ψ.numVars := hψ_dense _ hcmem (e.1.2, e.2) hlit
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
    obtain ⟨_, hslot_prop, hslot_inj_cl, _⟩ :=
      psiAssignSlots_spec htbl hslots_mem hcap hincs_cl hincs_var
    constructor
    · intro hmem
      exact ⟨hw, (satisfiable_toThreeOccurrenceDense φ).mp
        (satToPSI_sound htbl hcl_bd hψ_dense hslots_mem hslot_prop hincs_cl hincs_var hmem)⟩
    · rintro ⟨_, hsat⟩
      exact satToPSI_complete htbl hψ_dense hslots_len hslots_mem hslot_prop hslot_inj_cl hincs_cl
        ((satisfiable_toThreeOccurrenceDense φ).mpr hsat)
  · rw [satToPSI_eq_of_not_width htbl hw]
    constructor
    · rintro ⟨Φ, -, -⟩
      exact Fin.elim0 (Φ ⟨0, hk_pos⟩)
    · intro hφ
      exact (hw hφ.1).elim

end Papers.arxiv_2601_05166
