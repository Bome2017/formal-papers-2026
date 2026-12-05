module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Berglund, Brink van der Merwe,
   Sicheol Sung, "Efficient Regex Matching with Sparse Counting-Sets", arXiv:2606.26679,
   https://arxiv.org/abs/2606.26679, DOI: https://doi.org/10.4204/EPTCS.446.2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26679.SparseMatching
public import Papers.arxiv_2606_26679.PositionCARep

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complexity Analysis: Definition 10, Example 5, Proposition 1, and Theorem 1

This module formalizes Definition 10 (`IsDSparse`, `main.tex:1163-1167`), Example 5
(`example:d-sparse`, `main.tex:1169-1172`), Proposition 1 (`proposition:replicating`,
`main.tex:924-928`), and Theorem 1 (`thm:sparse-matching-bound`, `main.tex:1179-1184`) of Martin
Berglund, Brink van der Merwe, and Sicheol Sung, *Efficient Regex Matching with Sparse
Counting-Sets* (`arXiv:2606.26679`), establishing both worst-case replicating and amortized
potential non-replicating `TimeM ℕ` time complexity bounds.

## Main definitions

- `CRegex.IsDSparse`: Definition 10 (`main.tex:1163-1167`) — a flat c-regex is `d`-sparse if
  `H'(l, h) ≤ d` for every counted subexpression.
- `potential`: amortized potential `Φ(f) = ∑_{q ∈ Q} offset(f(q))` for non-replicating matching.

## Main results

- `CRegex.example_two_sparse`: **Example 5** (`main.tex:1169-1172`) — any flat c-regex whose
  counted subexpressions all satisfy `l = 0` or `h = ∞` is `2`-sparse.
- `proposition_replicating`: **Proposition 1** (`main.tex:924-928`) — standard Algorithm 1 on
  `r.rewriteInf` decides `w ∈ L(r)` in `O((H(r) + 1) · (|r|_Σ + 1)^2 · (|w| + 1))` time, and
  if `r` is non-replicating, in `O((|r|_Σ + 1)^2 · (|w| + 1))` time.
- `thm_sparse_matching_bound`: **Theorem 1** (`main.tex:1179-1184`) — sparse Algorithm 1 on a
  `d`-sparse flat c-regex decides `w ∈ L(r)` in `O((d + 1) · (|r|_Σ + 1)^2 · (|w| + 1))` time,
  and in `O((|r|_Σ + 1)^2 · (|w| + 1))` time when `r` is non-replicating.
-/

public section

namespace Papers.arxiv_2606_26679

open Cslib Cslib.Automata Cslib.Algorithms.Lean CRegex

universe u v

/-! ### Definition 10 (`IsDSparse`) and Example 5 (`main.tex:1163-1172`) -/

namespace CRegex

variable {P : Type v}

/-- **Definition 10** (`main.tex:1163-1167`): a flat c-regex `r` is *`d`-sparse* if
`H'(l, h) ≤ d` for every counted subexpression `s^{l, h}` of `r`. -/
@[expose]
def IsDSparse (r : CRegex P) (d : ℕ) : Prop :=
  r.IsFlat ∧ ∀ c : CounterVar r, CountingSet.sparseBound (rawLow r c) (rawHigh r c) ≤ d

/-- `IsDSparse` automatically bounds `H'(effLow c, effHigh c)` even for nullable counted bodies. -/
theorem isDSparse_eff_bound {r : CRegex P} {d : ℕ} (hd : r.IsDSparse d) (c : CounterVar r) :
    CountingSet.sparseBound (effLow r c) (effHigh r c) ≤ d :=
  le_trans (CountingSet.sparseBound_mono_low (effLow_le_rawLow r c)) (hd.2 c)

/-- **Example 5** (`example:d-sparse`, `main.tex:1169-1172`): if every counted subexpression
`s^{l, h}` of a flat c-regex `r` satisfies `l = 0` or `h = ∞`, then `r` is `2`-sparse. -/
theorem example_two_sparse {r : CRegex P} (hf : r.IsFlat)
    (hcond : ∀ c : CounterVar r, rawLow r c = 0 ∨ rawHigh r c = ⊤) :
    r.IsDSparse 2 := by
  refine ⟨hf, fun c ↦ ?_⟩
  rcases hcond c with h0 | htop
  · cases hh : rawHigh r c with
    | top => exact le_rfl
    | coe n =>
      rw [h0, CountingSet.sparseBound_coe, Nat.sub_zero]
      have hcd : CountingSet.ceilDiv n (n + 2) ≤ 1 := by
        rw [CountingSet.ceilDiv_le_iff (by omega)]
        omega
      omega
  · rw [htop]; exact le_rfl

end CRegex

/-! ### Size-Bounded Worst-Case Time Analysis (`main.tex:894-899`, `1186-1195`) -/

section Complexity

variable {A : Type u} {P : Type v}

/-- Uniform list-length upper bound `B` on all active counter-scope entries of a c-config. -/
@[expose]
def ScopeSizeBound (r : CRegex P) (B : ℕ) (f : CConfig (PosState r)) : Prop :=
  ∀ q s, f q = some s → (q.bind (owner r)).isSome → s.list.length ≤ B

theorem scopeSizeBound_of_allFiniteBounds {r : CRegex P} (hfin : r.AllFiniteBounds)
    {useSparse : Bool} {f : CConfig (PosState r)} (hinv : CConfigInv useSparse r f) :
    ScopeSizeBound r r.maxFiniteBound f := by
  intro q s hfq hsome
  cases ho : q.bind (owner r) with
  | none => simp [ho] at hsome
  | some c =>
    have hs := hinv q s hfq
    simp only [ho] at hs
    have hne : effHigh r c ≠ ⊤ := allFiniteBounds_effHigh_ne_top hfin c
    cases hh : effHigh r c with
    | top => exact absurd hh hne
    | coe n =>
      have hle_max : n ≤ r.maxFiniteBound := by
        have h := rawHigh_le_maxFiniteBound c hne
        change effHigh r c ≤ _ at h
        rw [hh] at h
        exact_mod_cast h
      have hlen : s.list.length ≤ n :=
        CountingSet.length_le_high hs.1 hs.2.1 (hs.2.2.2.1.trans hh)
      omega

theorem scopeSizeBound_of_isDSparse {r : CRegex P} {d : ℕ} (hd : r.IsDSparse d)
    {f : CConfig (PosState r)} (hinv : CConfigInv true r f) :
    ScopeSizeBound r d f := by
  intro q s hfq hsome
  cases ho : q.bind (owner r) with
  | none => simp [ho] at hsome
  | some c =>
    have hs := hinv q s hfq
    simp only [ho] at hs
    have hlen : s.list.length ≤ CountingSet.sparseBound s.low s.high :=
      CountingSet.lemma_sparseness hs.1 hs.2.1 (hs.2.2.2.2 trivial)
    rw [hs.2.2.1, hs.2.2.2.1] at hlen
    exact le_trans hlen (isDSparse_eff_bound hd c)

private theorem mergeIntoM_time_le_size (useSparse : Bool) {cur : Option CountingSet}
    {s : CountingSet} {B : ℕ}
    (hcur : ∀ x, cur = some x → x.list.length ≤ B) (hs : s.list.length ≤ B) :
    (mergeIntoM useSparse cur s).time ≤ 5 * B + 1 := by
  cases cur with
  | none => rw [mergeIntoM_none]; simp
  | some x =>
    have hx := hcur x rfl
    cases useSparse with
    | false =>
      have h := CountingSet.mergeM_time_le_size hx hs
      rw [mergeIntoM_some_false]
      omega
    | true =>
      have h := CountingSet.sparseMergeM_time_le_size hx hs
      rw [mergeIntoM_some_true]
      exact h

private theorem applyTransM_time_le_size (useSparse : Bool) (B_alg : EffectiveBooleanAlgebra A P)
    {r : CRegex P} (hf : r.IsFlat) {f g : CConfig (PosState r)} {reps : PosState r → ℕ}
    {B : ℕ} (hbf : ScopeSizeBound r B f) (hbg : ScopeSizeBound r B g)
    {t : Transition (PosState r) P (CounterVar r)} (ht : t ∈ (positionCA B_alg r).transitions) :
    (applyTransM useSparse r f reps g t).time ≤ 6 * B + 3 := by
  cases hdst : t.dst.bind (owner r) with
  | none => rw [applyTransM_of_none _ _ _ _ _ hdst]; simp
  | some c =>
    have hcur : ∀ x, g t.dst = some x → x.list.length ≤ B :=
      fun x hx ↦ hbg t.dst x hx (by simp [hdst])
    cases hact : t.action c with
    | reset => rw [applyTransM_of_some_reset _ _ _ _ _ hdst hact]; simp
    | inact => rw [applyTransM_of_some_inact _ _ _ _ _ hdst hact]; simp
    | nop =>
      rw [applyTransM_of_some_nop _ _ _ _ _ hdst hact]
      have hsrc := trans_src_owner_of_copyOp B_alg hf ht hdst (Or.inl hact)
      cases hfsrc : f t.src with
      | none => simp
      | some s₀ =>
        dsimp only
        have hs₀ : s₀.list.length ≤ B := hbf t.src s₀ hfsrc (by simp [hsrc])
        have hm := mergeIntoM_time_le_size useSparse hcur hs₀
        simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
        split_ifs <;> omega
    | inc =>
      rw [applyTransM_of_some_inc _ _ _ _ _ hdst hact]
      have hsrc := trans_src_owner_of_copyOp B_alg hf ht hdst (Or.inr hact)
      cases hfsrc : f t.src with
      | none => simp
      | some s₀ =>
        dsimp only
        have hs₀ : s₀.list.length ≤ B := hbf t.src s₀ hfsrc (by simp [hsrc])
        have hs₁ : s₀.inc.list.length ≤ B := le_trans (CountingSet.inc_length_le s₀) hs₀
        have hm := mergeIntoM_time_le_size useSparse hcur hs₁
        simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
        split_ifs <;> omega

private theorem applyTransListM_time_le_size (useSparse : Bool)
    (B_alg : EffectiveBooleanAlgebra A P) {r : CRegex P} (hf : r.IsFlat)
    {B : ℕ} (hbound_of_inv : ∀ h, CConfigInv useSparse r h → ScopeSizeBound r B h)
    {f g : CConfig (PosState r)} {reps : PosState r → ℕ}
    (hinv_f : CConfigInv useSparse r f) (hinv_g : CConfigInv useSparse r g)
    {ts : List (Transition (PosState r) P (CounterVar r))}
    (hts : ∀ t ∈ ts, t ∈ (positionCA B_alg r).transitions) :
    (applyTransListM useSparse r f reps g ts).time ≤ (6 * B + 3) * ts.length := by
  induction ts generalizing g with
  | nil => simp [applyTransListM_nil]
  | cons t ts ih =>
    simp only [applyTransListM_cons, TimeM.time_bind, List.length_cons]
    have ht := hts t List.mem_cons_self
    have hstep := applyTransM_time_le_size useSparse B_alg hf
      (hbound_of_inv f hinv_f) (hbound_of_inv g hinv_g) ht (reps := reps)
    have hinv_g' := applyTransM_inv useSparse B_alg hf ht hinv_f hinv_g (reps := reps)
    have hrec := ih hinv_g' (fun t' ht' ↦ hts t' (List.mem_cons_of_mem _ ht'))
    nlinarith

private theorem stepCConfigM_time_le_size (useSparse : Bool)
    (B_alg : EffectiveBooleanAlgebra A P) [∀ σ, DecidablePred (· ∈ B_alg.denote σ)]
    {r : CRegex P} (hf : r.IsFlat) {B : ℕ}
    (hbound_of_inv : ∀ h, CConfigInv useSparse r h → ScopeSizeBound r B h)
    {f : CConfig (PosState r)} (hinv : CConfigInv useSparse r f) (a : A) :
    (stepCConfigM useSparse B_alg r f a).time ≤
      2 * (allPosStateList r).length + (6 * B + 4) * (positionCA B_alg r).transitions.length := by
  rw [stepCConfigM_time]
  have hsub : ∀ t ∈ (positionCA B_alg r).transitions.filter (isActiveTrans B_alg r f a),
      t ∈ (positionCA B_alg r).transitions := fun t ht ↦ (List.mem_filter.mp ht).1
  have hloop := applyTransListM_time_le_size useSparse B_alg hf hbound_of_inv hinv
    (g := fun _ ↦ none) (fun _ _ h ↦ by cases h) hsub
    (reps := replicationCount r
      ((positionCA B_alg r).transitions.filter (isActiveTrans B_alg r f a)))
  have hfilt : ((positionCA B_alg r).transitions.filter (isActiveTrans B_alg r f a)).length ≤
      (positionCA B_alg r).transitions.length := List.length_filter_le _ _
  nlinarith

private theorem runCConfigLoopM_time_le_size (useSparse : Bool)
    (B_alg : EffectiveBooleanAlgebra A P) [∀ σ, DecidablePred (· ∈ B_alg.denote σ)]
    {r : CRegex P} (hf : r.IsFlat) {B : ℕ}
    (hbound_of_inv : ∀ h, CConfigInv useSparse r h → ScopeSizeBound r B h)
    {f : CConfig (PosState r)} (hinv : CConfigInv useSparse r f) (w : List A) :
    (runCConfigLoopM useSparse B_alg r f w).time ≤
      w.length * (2 * (allPosStateList r).length +
        (6 * B + 4) * (positionCA B_alg r).transitions.length) := by
  induction w generalizing f with
  | nil => simp [runCConfigLoopM_nil]
  | cons a w ih =>
    simp only [runCConfigLoopM_cons, TimeM.time_bind, List.length_cons]
    have hstep := stepCConfigM_time_le_size useSparse B_alg hf hbound_of_inv hinv a
    have hrec := ih (stepCConfigM_inv useSparse B_alg hf hinv a)
    nlinarith

private theorem matchM_time_le_size (useSparse : Bool)
    (B_alg : EffectiveBooleanAlgebra A P) [∀ σ, DecidablePred (· ∈ B_alg.denote σ)]
    {r : CRegex P} (hf : r.IsFlat) {B : ℕ}
    (hbound_of_inv : ∀ h, CConfigInv useSparse r h → ScopeSizeBound r B h) (w : List A) :
    (do let f ← runCConfigM useSparse B_alg r w; acceptsCConfigM B_alg r f).time ≤
      18 * (B + 1) * (r.predCount + 1) ^ 2 * (w.length + 1) := by
  simp only [TimeM.time_bind, runCConfigM_time, acceptsCConfigM_time]
  have hloop := runCConfigLoopM_time_le_size useSparse B_alg hf hbound_of_inv
    (initCConfig_inv useSparse r) w
  have hQ : (allPosStateList r).length = r.predCount + 1 := length_allPosStateList r
  have hD : (positionCA B_alg r).transitions.length ≤ 3 * (r.predCount + 1) ^ 2 :=
    positionCA_transitions_length_le B_alg r
  set m := r.predCount + 1
  have hm1 : 1 ≤ m := by omega
  have hm2 : m ≤ m ^ 2 := by nlinarith
  have hstep_le : 2 * (allPosStateList r).length +
      (6 * B + 4) * (positionCA B_alg r).transitions.length ≤ 18 * (B + 1) * m ^ 2 := by
    rw [hQ]
    nlinarith
  have hbase_le : 1 + (allPosStateList r).length ≤ 18 * (B + 1) * m ^ 2 := by
    rw [hQ]
    nlinarith
  have hw_le : w.length * (2 * (allPosStateList r).length +
      (6 * B + 4) * (positionCA B_alg r).transitions.length) ≤
      w.length * (18 * (B + 1) * m ^ 2) := Nat.mul_le_mul_left _ hstep_le
  nlinarith

/-! ### Amortized Potential Analysis for Non-Replicating CAs (`main.tex:887-928`, `1179-1184`) -/

/-- Offset contributed by a single c-config entry (`0` if absent). -/
@[expose]
def entryOffset : Option CountingSet → ℕ
  | none => 0
  | some s => s.offset

/-- Potential function `Φ(f) = ∑_{q ∈ Q} offset(f(q))` over all position-CA states. -/
@[expose]
def potential (r : CRegex P) (f : CConfig (PosState r)) : ℕ :=
  ((allPosStateList r).map (fun q ↦ entryOffset (f q))).sum

private theorem list_sum_update_nodup {α : Type*} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    {q : α} (hq : q ∈ l) (w : α → ℕ) (v : ℕ) :
    (l.map (Function.update w q v)).sum + w q = (l.map w).sum + v := by
  induction l with
  | nil => cases hq
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons]
    by_cases hxq : x = q
    · subst hxq
      have hmap : xs.map (Function.update w x v) = xs.map w := by
        apply List.map_congr_left
        intro y hy
        exact Function.update_of_ne (fun (hyx : y = x) ↦ hnd.1 (hyx ▸ hy)) _ _
      rw [Function.update_self, hmap]
      omega
    · have hqxs : q ∈ xs := by
        rcases List.mem_cons.mp hq with rfl | h
        · exact absurd rfl hxq
        · exact h
      rw [Function.update_of_ne hxq]
      have hrec := ih hnd.2 hqxs
      omega

theorem potential_update (r : CRegex P) (g : CConfig (PosState r)) (q : PosState r)
    (v : Option CountingSet) :
    potential r (Function.update g q v) + entryOffset (g q) = potential r g + entryOffset v := by
  have hfun : (fun x ↦ entryOffset (Function.update g q v x)) =
      Function.update (fun x ↦ entryOffset (g x)) q (entryOffset v) := by
    funext x
    by_cases h : x = q
    · subst h; simp
    · simp [h]
  unfold potential
  rw [hfun]
  exact list_sum_update_nodup (nodup_allPosStateList r) (mem_allPosStateList r q)
    (fun x ↦ entryOffset (g x)) (entryOffset v)

theorem potential_empty (r : CRegex P) : potential r (fun _ ↦ none) = 0 := by
  unfold potential
  simp [entryOffset]

theorem potential_init (r : CRegex P) : potential r (initCConfig r) = 0 := by
  unfold potential
  have h : (allPosStateList r).map (fun q ↦ entryOffset (initCConfig r q)) =
      (allPosStateList r).map (fun _ ↦ 0) := by
    apply List.map_congr_left
    intro q _
    cases q <;> rfl
  rw [h]
  simp

private theorem list_sum_le_of_pointwise {α : Type*} (l : List α) {u v : α → ℕ}
    (h : ∀ x ∈ l, u x ≤ v x) : (l.map u).sum ≤ (l.map v).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h x List.mem_cons_self
    have h2 := ih (fun y hy ↦ h y (List.mem_cons_of_mem _ hy))
    omega

theorem potential_prune_le (r : CRegex P) (g : CConfig (PosState r)) :
    potential r (CConfig.prune g) ≤ potential r g := by
  unfold potential
  apply list_sum_le_of_pointwise
  intro q _
  cases hgq : g q with
  | none => rw [CConfig.prune_none hgq]
  | some s =>
    rw [CConfig.prune_some hgq]
    dsimp only [entryOffset]
    split_ifs <;> simp

private theorem list_sum_nodup_subset_le {α : Type*} {ps qs : List α}
    (hnd : ps.Nodup) (hsub : ∀ x ∈ ps, x ∈ qs) (w : α → ℕ) :
    (ps.map w).sum ≤ (qs.map w).sum := by
  classical
  induction ps generalizing qs with
  | nil => simp
  | cons p ps ih =>
    rw [List.nodup_cons] at hnd
    have hp_in : p ∈ qs := hsub p List.mem_cons_self
    have hperm : (p :: qs.erase p).Perm qs := (List.perm_cons_erase hp_in).symm
    have hsum_eq : w p + ((qs.erase p).map w).sum = (qs.map w).sum := by
      have := (hperm.map w).sum_eq
      simpa using this
    have hsub' : ∀ x ∈ ps, x ∈ qs.erase p := fun x hx ↦
      (List.mem_erase_of_ne (fun (hxp : x = p) ↦ hnd.1 (hxp ▸ hx))).mpr
        (hsub x (List.mem_cons_of_mem _ hx))
    have hrec := ih hnd.2 hsub'
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem filter_map_nodup_of_pairwise {α β : Type*} {l : List α} {p : α → Bool}
    {k : α → β}
    (hpair : ∀ (i j : Fin l.length), i ≠ j → p l[i] = true → p l[j] = true → k l[i] ≠ k l[j]) :
    ((l.filter p).map k).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hpair_xs : ∀ (i j : Fin xs.length), i ≠ j → p xs[i] = true → p xs[j] = true →
        k xs[i] ≠ k xs[j] := by
      intro i j hij hi hj
      exact hpair i.succ j.succ (fun h ↦ hij (Fin.succ_inj.mp h)) hi hj
    simp only [List.filter_cons]
    cases hpx : p x with
    | false => exact ih hpair_xs
    | true =>
      simp only [↓reduceIte, List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hpair_xs⟩
      intro hmem
      rw [List.mem_map] at hmem
      obtain ⟨y, hy, hky⟩ := hmem
      rw [List.mem_filter] at hy
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy.1
      have hne := hpair ⟨0, by simp⟩ ⟨j + 1, by simp; omega⟩ (by simp) hpx hy.2
      exact hne hky.symm

/-- For a non-replicating position CA, the active `{nop, inc}` transitions on any character `a`
have pairwise distinct source states. -/
theorem nonReplicating_copyOps_nodup (B : EffectiveBooleanAlgebra A P)
    [∀ σ, DecidablePred (· ∈ B.denote σ)] {r : CRegex P} (hf : r.IsFlat)
    (hnr : ¬ (positionCA B r).IsReplicating) (f : CConfig (PosState r)) (a : A) :
    ((((positionCA B r).transitions.filter (isActiveTrans B r f a)).filter
      (fun t ↦ isCopyOp (transOp r t))).map Transition.src).Nodup := by
  rw [List.filter_filter]
  apply filter_map_nodup_of_pairwise
  intro i j hij hi hj hsrc_eq
  simp only [Bool.and_eq_true] at hi hj
  obtain ⟨hi_copy, hi_act⟩ := hi
  obtain ⟨hj_copy, hj_act⟩ := hj
  set ti := (positionCA B r).transitions[i]
  set tj := (positionCA B r).transitions[j]
  have hti_mem : ti ∈ (positionCA B r).transitions := List.getElem_mem i.isLt
  have htj_mem : tj ∈ (positionCA B r).transitions := List.getElem_mem j.isLt
  have ha_i : a ∈ B.denote ti.pred := isActiveTrans_pred_of_true hi_act
  have ha_j : a ∈ B.denote tj.pred := isActiveTrans_pred_of_true hj_act
  cases hdi : ti.dst.bind (owner r) with
  | none => rw [transOp_of_none hdi, isCopyOp_inact] at hi_copy; cases hi_copy
  | some ci =>
    cases hdj : tj.dst.bind (owner r) with
    | none => rw [transOp_of_none hdj, isCopyOp_inact] at hj_copy; cases hj_copy
    | some cj =>
      rw [transOp_of_some hdi] at hi_copy
      rw [transOp_of_some hdj] at hj_copy
      have hact_i : ti.action ci = .nop ∨ ti.action ci = .inc := isCopyOp_eq_true_iff.mp hi_copy
      have hact_j : tj.action cj = .nop ∨ tj.action cj = .inc := isCopyOp_eq_true_iff.mp hj_copy
      have hsi := trans_src_owner_of_copyOp B hf hti_mem hdi hact_i
      have hsj := trans_src_owner_of_copyOp B hf htj_mem hdj hact_j
      rw [hsrc_eq] at hsi
      rw [hsi] at hsj
      have hcc : ci = cj := Option.some.inj hsj
      subst hcc
      have hin : (positionCA B r).InScope ci ti.src :=
        (positionCA_inScope_iff B hf ci ti.src).mpr (hsrc_eq ▸ hsi)
      exact hnr ⟨ci, ti.src, hin, i, j, hij, rfl, hsrc_eq.symm, hact_i, hact_j, ⟨a, ha_i, ha_j⟩⟩

theorem replicationCount_le_one_of_nodup {r : CRegex P}
    {active : List (Transition (PosState r) P (CounterVar r))}
    (hnd : ((active.filter (fun t ↦ isCopyOp (transOp r t))).map Transition.src).Nodup)
    (p : PosState r) : replicationCount r active p ≤ 1 := by
  rw [replicationCount_eq_count, List.Nodup.count hnd]
  split_ifs <;> omega

private theorem mergeIntoM_potential (useSparse : Bool) {cur : Option CountingSet}
    {s : CountingSet}
    (hcur : ∀ x, cur = some x → x.WellFormed ∧ x.PosValues)
    (hs_wf : s.WellFormed) (hs_pos : s.PosValues) :
    (mergeIntoM useSparse cur s).time + 5 * (mergeIntoM useSparse cur s).ret.offset ≤
      5 * entryOffset cur + 5 * s.offset + 1 := by
  cases cur with
  | none => rw [mergeIntoM_none]; simp [entryOffset]
  | some x =>
    obtain ⟨hx_wf, hx_pos⟩ := hcur x rfl
    dsimp only [entryOffset]
    cases useSparse with
    | false =>
      have ht := CountingSet.mergeM_time_le_min_offset hx_wf hs_wf hx_pos hs_pos
      have ho := CountingSet.mergeM_offset x s
      rw [mergeIntoM_some_false, ho]
      have hmm : max x.offset s.offset + min x.offset s.offset = x.offset + s.offset :=
        max_add_min x.offset s.offset
      omega
    | true =>
      have ht := CountingSet.sparseMergeM_time_le_min_offset hx_wf hs_wf hx_pos hs_pos
      have ho := CountingSet.sparseMergeM_offset x s
      rw [mergeIntoM_some_true, ho]
      have hmm : max x.offset s.offset + min x.offset s.offset = x.offset + s.offset :=
        max_add_min x.offset s.offset
      omega

private theorem applyTransM_potential (useSparse : Bool) (B : EffectiveBooleanAlgebra A P)
    {r : CRegex P} (hf : r.IsFlat) {f g : CConfig (PosState r)} {reps : PosState r → ℕ}
    (hreps : ∀ p, reps p ≤ 1)
    (hinv_f : CConfigInv useSparse r f) (hinv_g : CConfigInv useSparse r g)
    {t : Transition (PosState r) P (CounterVar r)} (ht : t ∈ (positionCA B r).transitions) :
    (applyTransM useSparse r f reps g t).time +
        5 * potential r (applyTransM useSparse r f reps g t).ret ≤
      5 * potential r g +
        (if isCopyOp (transOp r t) then 5 * entryOffset (f t.src) else 0) + 8 := by
  cases hdst : t.dst.bind (owner r) with
  | none =>
    rw [applyTransM_of_none _ _ _ _ _ hdst]
    simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, TimeM.ret_bind, TimeM.ret_pure]
    have hpot := potential_update r g t.dst (some (CountingSet.init 0 0))
    have h0 : entryOffset (some (CountingSet.init 0 0)) = 0 := rfl
    rw [h0] at hpot
    omega
  | some c =>
    have hcur : ∀ x, g t.dst = some x → x.WellFormed ∧ x.PosValues := fun x hx ↦ by
      have h := hinv_g t.dst x hx; simp only [hdst] at h; exact ⟨h.1, h.2.1⟩
    cases hact : t.action c with
    | inact =>
      rw [applyTransM_of_some_inact _ _ _ _ _ hdst hact]
      simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, TimeM.ret_bind, TimeM.ret_pure]
      omega
    | reset =>
      rw [applyTransM_of_some_reset _ _ _ _ _ hdst hact]
      simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, TimeM.ret_bind, TimeM.ret_pure]
      cases hgq : g t.dst with
      | none =>
        dsimp only
        have hpot := potential_update r g t.dst
          (some (CountingSet.init (effLow r c) (effHigh r c)).inc)
        rw [hgq] at hpot
        have h0 : entryOffset none = 0 := rfl
        have h1 : entryOffset (some (CountingSet.init (effLow r c) (effHigh r c)).inc) = 1 := rfl
        rw [h0, h1] at hpot
        omega
      | some cur =>
        dsimp only
        have hpot := potential_update r g t.dst
          (some (if useSparse then cur.sparseAddOne else cur.addOne))
        rw [hgq] at hpot
        have hoff : entryOffset (some (if useSparse then cur.sparseAddOne else cur.addOne)) =
            entryOffset (some cur) := by
          cases useSparse <;> rfl
        rw [hoff] at hpot
        omega
    | nop =>
      rw [applyTransM_of_some_nop _ _ _ _ _ hdst hact]
      have hcopy : isCopyOp (transOp r t) = true := by
        rw [transOp_of_some hdst, hact, isCopyOp_nop]
      have hsrc := trans_src_owner_of_copyOp B hf ht hdst (Or.inl hact)
      rw [hcopy]; simp only [↓reduceIte]
      cases hfsrc : f t.src with
      | none =>
        dsimp only
        simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
          TimeM.ret_bind, TimeM.ret_pure]
        omega
      | some s₀ =>
        dsimp only
        have hs₀ := hinv_f t.src s₀ hfsrc
        simp only [hsrc] at hs₀
        have hnr_rep : ¬ reps t.src > 1 := by have := hreps t.src; omega
        simp only [hnr_rep, ↓reduceIte, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
          TimeM.ret_bind, TimeM.ret_pure]
        have hm := mergeIntoM_potential useSparse hcur hs₀.1 hs₀.2.1
        have hpot := potential_update r g t.dst (some (mergeIntoM useSparse (g t.dst) s₀).ret)
        dsimp only [entryOffset] at hm hpot ⊢
        omega
    | inc =>
      rw [applyTransM_of_some_inc _ _ _ _ _ hdst hact]
      have hcopy : isCopyOp (transOp r t) = true := by
        rw [transOp_of_some hdst, hact, isCopyOp_inc]
      have hsrc := trans_src_owner_of_copyOp B hf ht hdst (Or.inr hact)
      rw [hcopy]; simp only [↓reduceIte]
      cases hfsrc : f t.src with
      | none =>
        dsimp only
        simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
          TimeM.ret_bind, TimeM.ret_pure]
        omega
      | some s₀ =>
        dsimp only
        have hs₀ := hinv_f t.src s₀ hfsrc
        simp only [hsrc] at hs₀
        have hnr_rep : ¬ reps t.src > 1 := by have := hreps t.src; omega
        simp only [hnr_rep, ↓reduceIte, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
          TimeM.ret_bind, TimeM.ret_pure]
        have hm := mergeIntoM_potential useSparse hcur
          (CountingSet.inc_wellFormed hs₀.1) (CountingSet.inc_posValues hs₀.1)
        have hinc_off : s₀.inc.offset = s₀.offset + 1 := rfl
        rw [hinc_off] at hm
        have hpot := potential_update r g t.dst (some (mergeIntoM useSparse (g t.dst) s₀.inc).ret)
        dsimp only [entryOffset] at hm hpot ⊢
        omega

private theorem applyTransListM_potential (useSparse : Bool) (B : EffectiveBooleanAlgebra A P)
    {r : CRegex P} (hf : r.IsFlat) {f g : CConfig (PosState r)} {reps : PosState r → ℕ}
    (hreps : ∀ p, reps p ≤ 1)
    (hinv_f : CConfigInv useSparse r f) (hinv_g : CConfigInv useSparse r g)
    {ts : List (Transition (PosState r) P (CounterVar r))}
    (hts : ∀ t ∈ ts, t ∈ (positionCA B r).transitions) :
    (applyTransListM useSparse r f reps g ts).time +
        5 * potential r (applyTransListM useSparse r f reps g ts).ret ≤
      5 * potential r g +
        5 * (((ts.filter (fun t ↦ isCopyOp (transOp r t))).map Transition.src).map
          (fun p ↦ entryOffset (f p))).sum +
        8 * ts.length := by
  induction ts generalizing g with
  | nil => simp [applyTransListM_nil]
  | cons t ts ih =>
    simp only [applyTransListM_cons, TimeM.time_bind, TimeM.ret_bind, List.length_cons,
      List.filter_cons]
    have ht := hts t List.mem_cons_self
    have hstep := applyTransM_potential useSparse B hf hreps hinv_f hinv_g ht
    have hinv_g' := applyTransM_inv useSparse B hf ht hinv_f hinv_g (reps := reps)
    have hrec := ih hinv_g' (fun t' ht' ↦ hts t' (List.mem_cons_of_mem _ ht'))
    cases hc : isCopyOp (transOp r t) with
    | false =>
      simp only [hc, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hstep ⊢
      omega
    | true =>
      simp only [hc, ↓reduceIte, List.map_cons, List.sum_cons] at hstep ⊢
      omega

private theorem stepCConfigM_potential (useSparse : Bool) (B : EffectiveBooleanAlgebra A P)
    [∀ σ, DecidablePred (· ∈ B.denote σ)] {r : CRegex P} (hf : r.IsFlat)
    (hnr : ¬ (positionCA B r).IsReplicating) {f : CConfig (PosState r)}
    (hinv : CConfigInv useSparse r f) (a : A) :
    (stepCConfigM useSparse B r f a).time + 5 * potential r (stepCConfigM useSparse B r f a).ret ≤
      5 * potential r f + 2 * (allPosStateList r).length +
        9 * (positionCA B r).transitions.length := by
  rw [stepCConfigM_time, stepCConfigM_ret]
  set active := (positionCA B r).transitions.filter (isActiveTrans B r f a)
  have hnd : ((active.filter (fun t ↦ isCopyOp (transOp r t))).map Transition.src).Nodup :=
    nonReplicating_copyOps_nodup B hf hnr f a
  have hreps : ∀ p, replicationCount r active p ≤ 1 := replicationCount_le_one_of_nodup hnd
  have hsub : ∀ t ∈ active, t ∈ (positionCA B r).transitions :=
    fun t ht ↦ (List.mem_filter.mp ht).1
  have hloop := applyTransListM_potential useSparse B hf hreps hinv
    (g := fun _ ↦ none) (fun _ _ h ↦ by cases h) hsub
  rw [potential_empty, Nat.mul_zero, Nat.zero_add] at hloop
  have hsum_le :
      (((active.filter (fun t ↦ isCopyOp (transOp r t))).map Transition.src).map
        (fun p ↦ entryOffset (f p))).sum ≤ potential r f :=
    list_sum_nodup_subset_le hnd (fun p _ ↦ mem_allPosStateList r p) (fun p ↦ entryOffset (f p))
  have hprune := potential_prune_le r
    (applyTransListM useSparse r f (replicationCount r active) (fun _ ↦ none) active).ret
  have hlen : active.length ≤ (positionCA B r).transitions.length := List.length_filter_le _ _
  omega

private theorem runCConfigLoopM_potential (useSparse : Bool) (B : EffectiveBooleanAlgebra A P)
    [∀ σ, DecidablePred (· ∈ B.denote σ)] {r : CRegex P} (hf : r.IsFlat)
    (hnr : ¬ (positionCA B r).IsReplicating) {f : CConfig (PosState r)}
    (hinv : CConfigInv useSparse r f) (w : List A) :
    (runCConfigLoopM useSparse B r f w).time +
        5 * potential r (runCConfigLoopM useSparse B r f w).ret ≤
      5 * potential r f +
        w.length * (2 * (allPosStateList r).length + 9 * (positionCA B r).transitions.length) := by
  induction w generalizing f with
  | nil => simp [runCConfigLoopM_nil]
  | cons a w ih =>
    simp only [runCConfigLoopM_cons, TimeM.time_bind, TimeM.ret_bind, List.length_cons]
    have hstep := stepCConfigM_potential useSparse B hf hnr hinv a
    have hrec := ih (stepCConfigM_inv useSparse B hf hinv a)
    nlinarith

theorem matchM_time_nonReplicating (useSparse : Bool) (B : EffectiveBooleanAlgebra A P)
    [∀ σ, DecidablePred (· ∈ B.denote σ)] {r : CRegex P} (hf : r.IsFlat)
    (hnr : ¬ (positionCA B r).IsReplicating) (w : List A) :
    (do let f ← runCConfigM useSparse B r w; acceptsCConfigM B r f).time ≤
      29 * (r.predCount + 1) ^ 2 * (w.length + 1) := by
  simp only [TimeM.time_bind, runCConfigM_time, acceptsCConfigM_time]
  have hloop := runCConfigLoopM_potential useSparse B hf hnr (initCConfig_inv useSparse r) w
  rw [potential_init, Nat.mul_zero, Nat.zero_add] at hloop
  have hQ : (allPosStateList r).length = r.predCount + 1 := length_allPosStateList r
  have hD : (positionCA B r).transitions.length ≤ 3 * (r.predCount + 1) ^ 2 :=
    positionCA_transitions_length_le B r
  set m := r.predCount + 1
  have hm1 : 1 ≤ m := by omega
  have hm2 : m ≤ m ^ 2 := by nlinarith
  have hstep_le : 2 * (allPosStateList r).length + 9 * (positionCA B r).transitions.length ≤
      29 * m ^ 2 := by
    rw [hQ]; nlinarith
  have hbase_le : 1 + (allPosStateList r).length ≤ 29 * m ^ 2 := by
    rw [hQ]; nlinarith
  have hw_le : w.length * (2 * (allPosStateList r).length +
      9 * (positionCA B r).transitions.length) ≤ w.length * (29 * m ^ 2) :=
    Nat.mul_le_mul_left _ hstep_le
  nlinarith

/-! ### Headline Theorems: Proposition 1 and Theorem 1 -/

/-- **Proposition 1** (`proposition:replicating`, `main.tex:924-928`): for any flat c-regex `r` and
string `w`, Algorithm 1 (with `r^{l, ∞}` rewritten as `r^{l, l} r^*` via `r.rewriteInf`,
`main.tex:918-922`) decides `w ∈ L(r)` in `O((H(r) + 1) · (|r|_Σ + 1)^2 · (|w| + 1))` time, and
if `r` is non-replicating, in `O((|r|_Σ + 1)^2 · (|w| + 1))` time. -/
theorem proposition_replicating (B : EffectiveBooleanAlgebra A P)
    [∀ σ, DecidablePred (· ∈ B.denote σ)] {r : CRegex P} (hf : r.IsFlat) (w : List A) :
    ((matchCountingSetM B r.rewriteInf w).ret = true ↔ w ∈ r.language B) ∧
    (matchCountingSetM B r.rewriteInf w).time ≤
      72 * (r.maxFiniteBound + 1) * (r.predCount + 1) ^ 2 * (w.length + 1) ∧
    (¬ (positionCA B r).IsReplicating →
      (matchCountingSetM B r.rewriteInf w).time ≤
        116 * (r.predCount + 1) ^ 2 * (w.length + 1)) := by
  have hflat : r.rewriteInf.IsFlat := rewriteInf_isFlat hf
  have hfin : r.rewriteInf.AllFiniteBounds := rewriteInf_allFiniteBounds r
  have hmax : r.rewriteInf.maxFiniteBound = r.maxFiniteBound := rewriteInf_maxFiniteBound r
  have hpc : r.rewriteInf.predCount ≤ 2 * r.predCount := rewriteInf_predCount_le hf
  have hsq : (r.rewriteInf.predCount + 1) ^ 2 ≤ 4 * (r.predCount + 1) ^ 2 := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [matchCountingSetM_ret_iff B hflat w, rewriteInf_language]
  · have ht := matchM_time_le_size false B hflat
      (fun _ hinv ↦ scopeSizeBound_of_allFiniteBounds hfin hinv) w
    rw [hmax] at ht
    have hmul : 18 * (r.maxFiniteBound + 1) * (r.rewriteInf.predCount + 1) ^ 2 ≤
        72 * (r.maxFiniteBound + 1) * (r.predCount + 1) ^ 2 := by nlinarith
    exact le_trans ht (Nat.mul_le_mul_right _ hmul)
  · intro hnr
    have hnr' : ¬ (positionCA B r.rewriteInf).IsReplicating :=
      rewriteInf_not_isReplicating B hf hnr
    have ht := matchM_time_nonReplicating false B hflat hnr' w
    have hmul : 29 * (r.rewriteInf.predCount + 1) ^ 2 ≤ 116 * (r.predCount + 1) ^ 2 := by nlinarith
    exact le_trans ht (Nat.mul_le_mul_right _ hmul)

/-- **Theorem 1** (`thm:sparse-matching-bound`, `main.tex:1179-1184`): for any `d`-sparse flat
c-regex `r` and string `w`, Algorithm 1 with sparse counting-sets decides `w ∈ L(r)` in
`O((d + 1) · (|r|_Σ + 1)^2 · (|w| + 1))` time, and if `r` is non-replicating, in
`O((|r|_Σ + 1)^2 · (|w| + 1))` time. -/
theorem thm_sparse_matching_bound (B : EffectiveBooleanAlgebra A P)
    [∀ σ, DecidablePred (· ∈ B.denote σ)] {r : CRegex P} {d : ℕ}
    (hd : r.IsDSparse d) (w : List A) :
    ((matchSparseCountingSetM B r w).ret = true ↔ w ∈ r.language B) ∧
    (matchSparseCountingSetM B r w).time ≤
      18 * (d + 1) * (r.predCount + 1) ^ 2 * (w.length + 1) ∧
    (¬ (positionCA B r).IsReplicating →
      (matchSparseCountingSetM B r w).time ≤
        29 * (r.predCount + 1) ^ 2 * (w.length + 1)) := by
  refine ⟨matchSparseCountingSetM_ret_iff B hd.1 w, ?_, ?_⟩
  · exact matchM_time_le_size true B hd.1 (fun _ hinv ↦ scopeSizeBound_of_isDSparse hd hinv) w
  · intro hnr
    exact matchM_time_nonReplicating true B hd.1 hnr w

end Complexity

end Papers.arxiv_2606_26679
