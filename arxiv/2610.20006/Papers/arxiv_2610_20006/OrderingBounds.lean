module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Behtash, Syo Kamata,
   "Multi-Instantons and Exact-WKB Stokes Jumps in Multi-Well Quantum Mechanics",
   arXiv:2610.20006 (v1), https://arxiv.org/abs/2610.20006v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_20006.Quantization
public import Papers.arxiv_2610_20006.EventSequences
public import Mathlib.Data.List.Rotate

import Mathlib.Tactic.IntervalCases

/-!
# Exhaustive Non-Existence Bounds for Ordering Degeneracy

Formalizes the exhaustive combinatorial sharpness bounds of Section 8.3 (`subsec:tripleHigher`) of
Behtash and Kamata (`arXiv:2610.20006v1`):

* `no_ordering_degeneracy_lt_five`: for every chain length $N$ and every pair of closed event
  sequences of bion grade $k < 5$ with equal count signature $(\mathbf{k}, \mathbf{R}, \mathbf{X})$,
  the two sequences are equivalent under cyclic rotation and time reversal.
* `no_ordering_degeneracy_tripleWell_lt_six`: in the triple well ($N = 3$), no ordering
  degeneracy occurs below grade $k = 6$.
* `no_primitive_ordering_degeneracy_tripleWell_lt_seven`: among primitive ($\mathsf{s}(w) = 1$)
  triple-well sequences, no ordering degeneracy occurs below grade $k = 7$.

## Source correspondence

`arXiv:2610.20006v1`, `ddp_qmi_matching_final_v1.tex`: Section 8.3 (`subsec:tripleHigher`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_20006

open Finset

/-! ### Part 1: Rotation/Reversal Helpers -/

section RotationHelpers

private theorem reverse_rotate_eq_rotate_reverse {α : Type*} (l : List α) (s : ℕ)
    (hpos : 0 < l.length) :
    (l.rotate s).reverse = l.reverse.rotate (l.length - s % l.length) := by
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  have hi : i < l.length := by simpa using h1
  simp only [List.getElem_reverse, List.getElem_rotate, List.length_rotate, List.length_reverse]
  congr 1
  set r := s % l.length
  have hr : r < l.length := Nat.mod_lt s hpos
  have hmod1 : (l.length - 1 - i + s) % l.length = (l.length - 1 - i + r) % l.length := by
    rw [Nat.add_comm _ s, ← Nat.mod_add_mod, Nat.add_comm r]
  rw [hmod1]
  by_cases hle : r ≤ i
  · have hm : (i + (l.length - r)) % l.length = i - r := by
      rw [show i + (l.length - r) = (i - r) + l.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [hm, Nat.mod_eq_of_lt (by omega : l.length - 1 - i + r < l.length)]
    omega
  · have hm : (i + (l.length - r)) % l.length = i + (l.length - r) :=
      Nat.mod_eq_of_lt (by omega)
    rw [hm, show l.length - 1 - i + r = (l.length - 1 - i + r - l.length) + l.length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

private theorem isRotated_reverse_of_rotate_reverse {α : Type*} {l₁ l₂ : List α} (s : ℕ)
    (hpos : 0 < l₂.length) (h : l₁.IsRotated (l₂.rotate s).reverse) :
    l₁.IsRotated l₂.reverse := by
  obtain ⟨k, hk⟩ := h
  rw [reverse_rotate_eq_rotate_reverse l₂ s hpos] at hk
  refine ⟨(k + (l₂.length - (l₂.length - s % l₂.length) % l₂.length)) % l₁.length, ?_⟩
  have hl1 : l₁.length = l₂.length := by
    have := congrArg List.length hk
    simpa using this
  have hrot : l₁.rotate (k + (l₂.length - (l₂.length - s % l₂.length) % l₂.length)) =
      (l₂.reverse.rotate (l₂.length - s % l₂.length)).rotate
        (l₂.length - (l₂.length - s % l₂.length) % l₂.length) := by
    rw [← List.rotate_rotate, hk]
  rw [List.rotate_rotate, ← List.rotate_mod l₂.reverse, List.length_reverse] at hrot
  have hsum : ((l₂.length - s % l₂.length) +
      (l₂.length - (l₂.length - s % l₂.length) % l₂.length)) % l₂.length = 0 := by
    have hlt := Nat.mod_lt (l₂.length - s % l₂.length) hpos
    rw [← Nat.mod_add_mod,
      show (l₂.length - s % l₂.length) % l₂.length +
        (l₂.length - (l₂.length - s % l₂.length) % l₂.length) = l₂.length by omega,
      Nat.mod_self]
  rw [hsum, List.rotate_zero] at hrot
  rw [← List.rotate_mod l₁, Nat.mod_mod, List.rotate_mod, hrot]

private theorem rotate_of_isRotated_rotate {α : Type*} {l₁ l₂ : List α} {s₁ s₂ : ℕ}
    (hpos : 0 < l₂.length) (h : (l₁.rotate s₁).IsRotated (l₂.rotate s₂)) :
    l₁.IsRotated l₂ := by
  obtain ⟨k, hk⟩ := h
  rw [List.rotate_rotate] at hk
  have h2 := congrArg (fun x ↦ x.rotate (l₂.length - s₂ % l₂.length)) hk
  rw [List.rotate_rotate l₂, ← List.rotate_mod l₂] at h2
  have hsum : (s₂ + (l₂.length - s₂ % l₂.length)) % l₂.length = 0 := by
    have hlt := Nat.mod_lt s₂ hpos
    rw [← Nat.mod_add_mod, show s₂ % l₂.length + (l₂.length - s₂ % l₂.length) = l₂.length by
      omega, Nat.mod_self]
  rw [hsum, List.rotate_zero, List.rotate_rotate] at h2
  exact ⟨_, h2⟩

end RotationHelpers

/-! ### Part 2: Exhaustive Non-Existence Bounds (`k < 5` General $N$; `N = 3` Sharpness) -/

section ExhaustiveNonExistence

private def fastBarrier (l : List ℕ) (e : ℕ) : ℕ :=
  (l.zip (l.rotate 1)).countP fun p ↦ p.1 == e && p.2 == e + 1

private def fastRefl (l : List ℕ) (v : ℕ) : ℕ :=
  ((l.rotate (l.length - 1)).zip (l.zip (l.rotate 1))).countP fun t ↦
    t.2.1 == v && t.1 == t.2.2

private def fastTrans (l : List ℕ) (v : ℕ) : ℕ :=
  ((l.rotate (l.length - 1)).zip (l.zip (l.rotate 1))).countP fun t ↦
    t.2.1 == v && t.1 != t.2.2

private def fastSig (cap : ℕ) (l : List ℕ) : List ℕ :=
  ((List.range cap).map (fastBarrier l)) ++
    ((List.range (cap + 1)).map (fastRefl l)) ++
    ((List.range (cap + 1)).map (fastTrans l))

private def rotOrRevNat (l₁ l₂ : List ℕ) : Bool :=
  (List.range l₁.length).any fun m ↦ l₁.rotate m == l₂ || l₁.rotate m == l₂.reverse

private def stepExt (cap : ℕ) (pref : List ℕ) (cur : ℕ) : List (List ℕ) :=
  let up := if cur + 1 ≤ cap then [pref ++ [cur + 1]] else []
  let down := if 0 < cur then [pref ++ [cur - 1]] else []
  up ++ down

private def genPrefixes (cap : ℕ) : ℕ → List (List ℕ)
  | 0 => [[0]]
  | n + 1 => (genPrefixes cap n).flatMap fun pref ↦
      match pref.getLast? with
      | none => []
      | some cur => stepExt cap pref cur

private def genNormWalks (k : ℕ) : List (List ℕ) :=
  (genPrefixes k (2 * k - 1)).filter fun l ↦ l.getLast? == some 1

private theorem mem_genPrefixes (cap n : ℕ) :
    ∀ l : List ℕ, l.length = n + 1 → l[0]? = some 0 → (∀ v ∈ l, v ≤ cap) →
      (∀ j, j + 1 < l.length → l[j]! + 1 = l[j + 1]! ∨ l[j + 1]! + 1 = l[j]!) →
      l ∈ genPrefixes cap n := by
  induction n with
  | zero =>
    intro l hlen h0 _ _
    rcases l with _ | ⟨x, xs⟩
    · simp at hlen
    · have hxs : xs = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
      subst hxs
      have hx : x = 0 := by simpa using h0
      subst hx; simp [genPrefixes]
  | succ n ih =>
    intro l hlen h0 hcap hadj
    have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
    let pref := l.dropLast
    let x := l.getLast hne
    have hsplit : l = pref ++ [x] := (List.dropLast_append_getLast hne).symm
    have hplen : pref.length = n + 1 := by simp [pref, hlen]
    have hp_get : ∀ i (hi : i < pref.length), pref[i] = l[i]'(by omega) := fun i hi ↦ by
      have hi' : i < pref.length := hi
      have h1 := congrArg (fun u : List ℕ ↦ u[i]?) hsplit
      rw [List.getElem?_append_left hi', List.getElem?_eq_getElem hi',
        List.getElem?_eq_getElem (by omega : i < l.length)] at h1
      exact Option.some.inj h1.symm
    have hp0 : pref[0]? = some 0 := by
      rw [List.getElem?_eq_getElem (by omega : 0 < pref.length), hp_get 0 (by omega),
        ← List.getElem?_eq_getElem (by omega : 0 < l.length)]
      exact h0
    have hpcap : ∀ v ∈ pref, v ≤ cap := fun v hv ↦ by
      apply hcap v; rw [hsplit]; exact List.mem_append_left _ hv
    have hpadj : ∀ j, j + 1 < pref.length →
        pref[j]! + 1 = pref[j + 1]! ∨ pref[j + 1]! + 1 = pref[j]! := fun j hj ↦ by
      have h1 := hadj j (by omega)
      have hj1 : pref[j]! = l[j]! := by
        rw [getElem!_pos pref j (by omega), getElem!_pos l j (by omega), hp_get j (by omega)]
      have hj2 : pref[j + 1]! = l[j + 1]! := by
        rw [getElem!_pos pref (j + 1) hj, getElem!_pos l (j + 1) (by omega),
          hp_get (j + 1) hj]
      rwa [hj1, hj2]
    have hpmem : pref ∈ genPrefixes cap n := ih pref hplen hp0 hpcap hpadj
    rw [genPrefixes, List.mem_flatMap]
    refine ⟨pref, hpmem, ?_⟩
    have hplast : pref.getLast? = some (pref[n]'(by omega)) := by
      rw [List.getLast?_eq_getElem?]
      simp [hplen]
    rw [hplast]
    dsimp only
    suffices hmem : pref ++ [x] ∈ stepExt cap pref (pref[n]'(by omega)) from
      (congrArg (fun u : List ℕ ↦ u ∈ stepExt cap pref (pref[n]'(by omega))) hsplit).mpr hmem
    set cur := pref[n]'(by omega)
    have hcur_eq : cur = l[n]'(by omega) := hp_get n (by omega)
    have hx_eq : x = l[n + 1]'(by omega) := by
      have h1 := congrArg (fun u : List ℕ ↦ u[n + 1]?) hsplit
      rw [List.getElem?_eq_getElem (by omega : n + 1 < l.length),
        List.getElem?_append_right (by omega : pref.length ≤ n + 1),
        show n + 1 - pref.length = 0 by omega, List.getElem?_cons_zero,
        Option.some.injEq] at h1
      exact h1.symm
    have hstep := hadj n (by omega)
    have hl1 : l[n]! = cur := by rw [getElem!_pos l n (by omega), hcur_eq]
    have hl2 : l[n + 1]! = x := by rw [getElem!_pos l (n + 1) (by omega), hx_eq]
    rw [hl1, hl2] at hstep
    have hxcap : x ≤ cap := hcap x (by rw [hsplit]; simp)
    rcases hstep with hup | hdn
    · have hle : cur + 1 ≤ cap := by omega
      dsimp only [stepExt]
      simp only [hle, ↓reduceIte]
      rw [List.mem_append, List.mem_singleton]
      exact Or.inl (by rw [hup])
    · have hpos : 0 < cur := by omega
      have hsub : cur - 1 = x := by omega
      dsimp only [stepExt]
      simp only [hpos, ↓reduceIte]
      rw [List.mem_append, List.mem_singleton]
      exact Or.inr (by rw [hsub])

private theorem countP_ofFn {α : Type*} (n : ℕ) (f : Fin n → α) (p : α → Bool) :
    (List.ofFn f).countP p = (Finset.univ.filter fun j : Fin n ↦ p (f j) = true).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.countP_cons, ih (fun i ↦ f i.succ)]
    symm
    rw [Finset.card_filter, Fin.sum_univ_succ, ← Finset.card_filter, add_comm]

private theorem wellAt_bound_step {N : ℕ} (w : ClosedEventSeq N) (a s : ℕ) :
    (w.wellAt (a + s)).val ≤ (w.wellAt a).val + s ∧
      (w.wellAt a).val ≤ (w.wellAt (a + s)).val + s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hadj := w.step_adj_wellAt (a + s)
    rw [← Nat.add_assoc]
    rcases hadj with h | h <;> exact ⟨by omega, by omega⟩

private theorem norm_bound_le_grade {N : ℕ} (w : ClosedEventSeq N) (m : ℕ)
    (j₀ : Fin w.wells.length) (hj₀ : w.wells[j₀].val = m) (j : Fin w.wells.length) :
    w.wells[j].val - m ≤ w.grade := by
  let L := w.wells.length
  have hL : 0 < L := w.length_pos
  have h2k : 2 * w.grade = L := w.two_mul_grade
  let d := (j.val + L - j₀.val) % L
  have hd_lt : d < L := Nat.mod_lt _ hL
  have hj_mod : (j₀.val + d) % L = j.val := by
    dsimp only [d]
    rw [Nat.add_mod_mod, show j₀.val + (j.val + L - j₀.val) = j.val + L by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  have hback : (j.val + (L - d)) % L = j₀.val := by
    rw [← hj_mod, Nat.mod_add_mod, show j₀.val + d + (L - d) = j₀.val + L by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt j₀.isLt]
  have hf := (wellAt_bound_step w j₀.val d).1
  have hb := (wellAt_bound_step w j.val (L - d)).2
  have h0 : w.wellAt j₀.val = w.wells[j₀] := w.wellAt_fin j₀
  have h1 : w.wellAt (j₀.val + d) = w.wells[j] := by
    rw [← w.wellAt_fin j, ClosedEventSeq.wellAt_def, ClosedEventSeq.wellAt_def]
    have hfin : (⟨(j₀.val + d) % w.wells.length, Nat.mod_lt _ w.length_pos⟩ :
        Fin w.wells.length) = ⟨j.val % w.wells.length, Nat.mod_lt _ w.length_pos⟩ :=
      Fin.ext (by dsimp only [L] at hj_mod ⊢; rw [hj_mod, Nat.mod_eq_of_lt j.isLt])
    exact congrArg (fun k : Fin w.wells.length ↦ w.wells[k.val]'k.isLt) hfin
  have h2 : w.wellAt (j.val + (L - d)) = w.wells[j₀] := by
    rw [← w.wellAt_fin j₀, ClosedEventSeq.wellAt_def, ClosedEventSeq.wellAt_def]
    have hfin : (⟨(j.val + (L - d)) % w.wells.length, Nat.mod_lt _ w.length_pos⟩ :
        Fin w.wells.length) = ⟨j₀.val % w.wells.length, Nat.mod_lt _ w.length_pos⟩ :=
      Fin.ext (by dsimp only [L] at hback ⊢; rw [hback, Nat.mod_eq_of_lt j₀.isLt])
    exact congrArg (fun k : Fin w.wells.length ↦ w.wells[k.val]'k.isLt) hfin
  have h1' : w.wellAt j.val = w.wells[j] := w.wellAt_fin j
  rw [h0, hj₀] at hf; rw [h1] at hf
  rw [h1'] at hb; rw [h2, hj₀] at hb
  omega

private theorem exists_min_well {N : ℕ} (w : ClosedEventSeq N) :
    ∃ m : ℕ, ∃ j₀ : Fin w.wells.length, w.wells[j₀].val = m ∧
      ∀ j : Fin w.wells.length, m ≤ w.wells[j].val := by
  have hne : (Finset.univ : Finset (Fin w.wells.length)).Nonempty :=
    ⟨⟨0, w.length_pos⟩, Finset.mem_univ _⟩
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_min_image Finset.univ (fun j : Fin w.wells.length ↦
    w.wells[j].val) hne
  exact ⟨w.wells[j₀].val, j₀, rfl, fun j ↦ hj₀ j (Finset.mem_univ j)⟩

private theorem mem_wells_iff_refl_add_trans_pos {N : ℕ} (w : ClosedEventSeq N) (v : Fin N) :
    (∃ j : Fin w.wells.length, w.wells[j] = v) ↔ 0 < w.reflCount v + w.transCount v := by
  have hcard : w.reflCount v + w.transCount v =
      (Finset.univ.filter fun j : Fin w.wells.length ↦ w.wellAt j.val = v).card := by
    rw [ClosedEventSeq.reflCount_def, ClosedEventSeq.transCount_def,
      ← Finset.card_union_of_disjoint]
    · congr 1; ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    · rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h2.2 h1.2
  rw [hcard, Finset.card_pos]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [w.wellAt_fin j, hj]⟩⟩
  · rintro ⟨j, hj⟩
    exact ⟨j, by rw [← w.wellAt_fin j]; exact (Finset.mem_filter.mp hj).2⟩

private theorem fastBarrier_norm {N : ℕ} (w : ClosedEventSeq N) (m : ℕ)
    (hm : ∀ j : Fin w.wells.length, m ≤ w.wells[j].val) (e : ℕ) :
    fastBarrier (w.wells.map fun v ↦ v.val - m) e =
      if h : e + m < N - 1 then w.barrierCount ⟨e + m, h⟩ else 0 := by
  let l := w.wells.map fun v : Fin N ↦ v.val - m
  have hlen : l.length = w.wells.length := List.length_map _
  have hl_ofFn : l = List.ofFn fun j : Fin w.wells.length ↦ w.wells[j].val - m := by
    refine List.ext_getElem (by simp [l]) fun i h1 h2 ↦ ?_
    simp [l]
  have hrot_ofFn : l.rotate 1 =
      List.ofFn fun j : Fin w.wells.length ↦ w.wells[(w.nextIdx j).val].val - m := by
    refine List.ext_getElem (by simp [l]) fun i h1 h2 ↦ ?_
    simp only [List.getElem_rotate, List.getElem_ofFn, ClosedEventSeq.nextIdx_val, l,
      List.getElem_map, hlen]
  have hzip : l.zip (l.rotate 1) =
      List.ofFn fun j : Fin w.wells.length ↦
        (w.wells[j].val - m, w.wells[(w.nextIdx j).val].val - m) := by
    rw [hrot_ofFn, hl_ofFn]
    refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
    simp
  rw [fastBarrier, hzip, countP_ofFn]
  split_ifs with h
  · rw [ClosedEventSeq.barrierCount_def, ClosedEventSeq.forwardBarrierCount_def]
    congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, beq_iff_eq]
    have hw0 : w.wellAt j.val = w.wells[j] := w.wellAt_fin j
    have hwN : w.wellAt (j.val + 1) = w.wells[(w.nextIdx j).val]'(w.nextIdx j).isLt := by
      rw [← w.wellAt_nextIdx, w.wellAt_fin]; rfl
    rw [w.eventAt_eq_true_iff j ⟨e + m, h⟩, hw0, hwN]
    have hj1 : m ≤ w.wells[j].val := hm j
    have hj2 : m ≤ (w.wells[(w.nextIdx j).val]'(w.nextIdx j).isLt).val := hm (w.nextIdx j)
    dsimp only
    omega
  · simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
      Bool.and_eq_true, beq_iff_eq, not_and, true_implies]
    intro j he1 he2
    have hlt := w.wells[(w.nextIdx j).val].isLt
    have hm1 := hm j
    omega

private theorem fastRefl_norm {N : ℕ} (w : ClosedEventSeq N) (m : ℕ)
    (hm : ∀ j : Fin w.wells.length, m ≤ w.wells[j].val) (v : ℕ) :
    fastRefl (w.wells.map fun u ↦ u.val - m) v =
      if h : v + m < N then w.reflCount ⟨v + m, h⟩ else 0 := by
  let l := w.wells.map fun u : Fin N ↦ u.val - m
  have hlen : l.length = w.wells.length := List.length_map _
  have hl_ofFn : l = List.ofFn fun j : Fin w.wells.length ↦ w.wells[j].val - m := by
    refine List.ext_getElem (by simp [l]) fun i h1 h2 ↦ ?_
    simp [l]
  have hrot1 : l.rotate 1 =
      List.ofFn fun j : Fin w.wells.length ↦ w.wells[(w.nextIdx j).val].val - m := by
    refine List.ext_getElem (by simp [l]) fun i h1 h2 ↦ ?_
    simp only [List.getElem_rotate, List.getElem_ofFn, ClosedEventSeq.nextIdx_val, l,
      List.getElem_map, hlen]
  have hrotP : l.rotate (l.length - 1) =
      List.ofFn fun j : Fin w.wells.length ↦ w.wells[(w.prevIdx j).val].val - m := by
    refine List.ext_getElem (by simp [l]) fun i h1 h2 ↦ ?_
    simp only [List.getElem_rotate, List.getElem_ofFn, ClosedEventSeq.prevIdx_val, l,
      List.getElem_map, hlen]
  have hzip : (l.rotate (l.length - 1)).zip (l.zip (l.rotate 1)) =
      List.ofFn fun j : Fin w.wells.length ↦
        (w.wells[(w.prevIdx j).val].val - m,
          (w.wells[j].val - m, w.wells[(w.nextIdx j).val].val - m)) := by
    rw [hrotP, hrot1, hl_ofFn]
    refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
    simp
  rw [fastRefl, hzip, countP_ofFn]
  split_ifs with h
  · rw [ClosedEventSeq.reflCount_def]; congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, beq_iff_eq]
    have hw0 : w.wellAt j.val = w.wells[j] := w.wellAt_fin j
    have hwP : w.wellAt (w.prevIdx j).val = w.wells[(w.prevIdx j).val]'(w.prevIdx j).isLt := by
      rw [w.wellAt_fin]; rfl
    have hwN : w.wellAt (j.val + 1) = w.wells[(w.nextIdx j).val]'(w.nextIdx j).isLt := by
      rw [← w.wellAt_nextIdx, w.wellAt_fin]; rfl
    rw [ClosedEventSeq.isReflAt_def, hw0, hwP, hwN, Fin.ext_iff, Fin.ext_iff]
    have hj0 : m ≤ w.wells[j].val := hm j
    have hjP : m ≤ (w.wells[(w.prevIdx j).val]'(w.prevIdx j).isLt).val := hm (w.prevIdx j)
    have hjN : m ≤ (w.wells[(w.nextIdx j).val]'(w.nextIdx j).isLt).val := hm (w.nextIdx j)
    dsimp only
    omega
  · simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
      Bool.and_eq_true, beq_iff_eq, not_and, true_implies]
    intro j hv _
    have hlt := w.wells[j].isLt
    have hj0 := hm j
    omega

private theorem fastTrans_norm {N : ℕ} (w : ClosedEventSeq N) (m : ℕ)
    (hm : ∀ j : Fin w.wells.length, m ≤ w.wells[j].val) (v : ℕ) :
    fastTrans (w.wells.map fun u ↦ u.val - m) v =
      if h : v + m < N then w.transCount ⟨v + m, h⟩ else 0 := by
  let l := w.wells.map fun u : Fin N ↦ u.val - m
  have hlen : l.length = w.wells.length := List.length_map _
  have hl_ofFn : l = List.ofFn fun j : Fin w.wells.length ↦ w.wells[j].val - m := by
    refine List.ext_getElem (by simp [l]) fun i h1 h2 ↦ ?_
    simp [l]
  have hrot1 : l.rotate 1 =
      List.ofFn fun j : Fin w.wells.length ↦ w.wells[(w.nextIdx j).val].val - m := by
    refine List.ext_getElem (by simp [l]) fun i h1 h2 ↦ ?_
    simp only [List.getElem_rotate, List.getElem_ofFn, ClosedEventSeq.nextIdx_val, l,
      List.getElem_map, hlen]
  have hrotP : l.rotate (l.length - 1) =
      List.ofFn fun j : Fin w.wells.length ↦ w.wells[(w.prevIdx j).val].val - m := by
    refine List.ext_getElem (by simp [l]) fun i h1 h2 ↦ ?_
    simp only [List.getElem_rotate, List.getElem_ofFn, ClosedEventSeq.prevIdx_val, l,
      List.getElem_map, hlen]
  have hzip : (l.rotate (l.length - 1)).zip (l.zip (l.rotate 1)) =
      List.ofFn fun j : Fin w.wells.length ↦
        (w.wells[(w.prevIdx j).val].val - m,
          (w.wells[j].val - m, w.wells[(w.nextIdx j).val].val - m)) := by
    rw [hrotP, hrot1, hl_ofFn]
    refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
    simp
  rw [fastTrans, hzip, countP_ofFn]
  split_ifs with h
  · rw [ClosedEventSeq.transCount_def]; congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, beq_iff_eq,
      bne_iff_ne]
    have hw0 : w.wellAt j.val = w.wells[j] := w.wellAt_fin j
    have hwP : w.wellAt (w.prevIdx j).val = w.wells[(w.prevIdx j).val]'(w.prevIdx j).isLt := by
      rw [w.wellAt_fin]; rfl
    have hwN : w.wellAt (j.val + 1) = w.wells[(w.nextIdx j).val]'(w.nextIdx j).isLt := by
      rw [← w.wellAt_nextIdx, w.wellAt_fin]; rfl
    rw [ClosedEventSeq.isReflAt_def, hw0, hwP, hwN, Fin.ext_iff, Fin.ext_iff]
    have hj0 : m ≤ w.wells[j].val := hm j
    have hjP : m ≤ (w.wells[(w.prevIdx j).val]'(w.prevIdx j).isLt).val := hm (w.prevIdx j)
    have hjN : m ≤ (w.wells[(w.nextIdx j).val]'(w.nextIdx j).isLt).val := hm (w.nextIdx j)
    dsimp only
    omega
  · simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
      Bool.and_eq_true, beq_iff_eq, bne_iff_ne, not_and, true_implies]
    intro j hv _
    have hlt := w.wells[j].isLt
    have hj0 := hm j
    omega

private theorem fastSig_rotate_eq (cap : ℕ) (l : List ℕ) (s : ℕ) :
    fastSig cap (l.rotate s) = fastSig cap l := by
  by_cases h0 : l.length = 0
  · simp [List.length_eq_zero_iff.mp h0]
  have hpos : 0 < l.length := Nat.pos_of_ne_zero h0
  let ψ : Fin l.length → Fin l.length :=
    fun i ↦ ⟨(i.val + s) % l.length, Nat.mod_lt _ hpos⟩
  have hψ_inj : Function.Injective ψ := fun a b h ↦ by
    have hv := congrArg Fin.val h; dsimp [ψ] at hv
    have hr := Nat.mod_lt s hpos
    have h1 := congrArg (fun x ↦ (x + (l.length - s % l.length)) % l.length) hv
    rw [Nat.mod_add_mod, Nat.mod_add_mod] at h1
    have ha : (a.val + s + (l.length - s % l.length)) % l.length = a.val := by
      have hdiv := Nat.mod_add_div s l.length
      rw [Nat.mul_comm] at hdiv
      rw [show a.val + s + (l.length - s % l.length) =
          a.val + (1 + s / l.length) * l.length by
        rw [Nat.add_mul, one_mul]; omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.isLt]
    have hb : (b.val + s + (l.length - s % l.length)) % l.length = b.val := by
      have hdiv := Nat.mod_add_div s l.length
      rw [Nat.mul_comm] at hdiv
      rw [show b.val + s + (l.length - s % l.length) =
          b.val + (1 + s / l.length) * l.length by
        rw [Nat.add_mul, one_mul]; omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.isLt]
    rw [ha, hb] at h1
    exact Fin.ext h1
  have hψ_surj : Function.Surjective ψ := fun k ↦ by
    refine ⟨⟨(k.val + (l.length - s % l.length)) % l.length, Nat.mod_lt _ hpos⟩, Fin.ext ?_⟩
    dsimp [ψ]
    rw [Nat.mod_add_mod]
    have hr := Nat.mod_lt s hpos
    have hdiv := Nat.mod_add_div s l.length
    rw [Nat.mul_comm] at hdiv
    rw [show k.val + (l.length - s % l.length) + s =
        k.val + (1 + s / l.length) * l.length by
      rw [Nat.add_mul, one_mul]; omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.isLt]
  have hb_eq : ∀ e, fastBarrier (l.rotate s) e = fastBarrier l e := fun e ↦ by
    have hzip1 : (l.rotate s).zip ((l.rotate s).rotate 1) =
        List.ofFn fun i : Fin l.length ↦
          (l[(ψ i).val], l[((ψ i).val + 1) % l.length]'(Nat.mod_lt _ hpos)) := by
      refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
      simp only [List.getElem_zip, List.getElem_ofFn, List.getElem_rotate, List.length_rotate, ψ]
      have hadd : ((i + 1) % l.length + s) % l.length =
          ((i + s) % l.length + 1) % l.length := by
        rw [Nat.mod_add_mod, Nat.mod_add_mod, Nat.add_right_comm]
      exact Prod.ext rfl (by simp only [hadd])
    have hzip2 : l.zip (l.rotate 1) =
        List.ofFn fun j : Fin l.length ↦
          (l[j.val], l[(j.val + 1) % l.length]'(Nat.mod_lt _ hpos)) := by
      refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
      simp [List.getElem_rotate]
    rw [fastBarrier, fastBarrier, hzip1, hzip2, countP_ofFn, countP_ofFn]
    refine Finset.card_bij (fun i _ ↦ ψ i)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h ↦ hψ_inj h)
      (fun j hj ↦ let ⟨i, hi⟩ := hψ_surj j
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [hi]; exact (Finset.mem_filter.mp hj).2⟩, hi⟩)
  have htri : ∀ p : ℕ × ℕ × ℕ → Bool,
      (((l.rotate s).rotate ((l.rotate s).length - 1)).zip
        ((l.rotate s).zip ((l.rotate s).rotate 1))).countP p =
      ((l.rotate (l.length - 1)).zip (l.zip (l.rotate 1))).countP p := fun p ↦ by
    have hz1 : ((l.rotate s).rotate ((l.rotate s).length - 1)).zip
          ((l.rotate s).zip ((l.rotate s).rotate 1)) =
        List.ofFn fun i : Fin l.length ↦
          (l[((ψ i).val + (l.length - 1)) % l.length]'(Nat.mod_lt _ hpos),
            (l[(ψ i).val], l[((ψ i).val + 1) % l.length]'(Nat.mod_lt _ hpos))) := by
      refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
      simp only [List.getElem_zip, List.getElem_ofFn, List.getElem_rotate, List.length_rotate, ψ]
      have ha : ((i + (l.length - 1)) % l.length + s) % l.length =
          ((i + s) % l.length + (l.length - 1)) % l.length := by
        rw [Nat.mod_add_mod, Nat.mod_add_mod, Nat.add_right_comm]
      have hb : ((i + 1) % l.length + s) % l.length =
          ((i + s) % l.length + 1) % l.length := by
        rw [Nat.mod_add_mod, Nat.mod_add_mod, Nat.add_right_comm]
      exact Prod.ext (by simp only [ha]) (Prod.ext rfl (by simp only [hb]))
    have hz2 : (l.rotate (l.length - 1)).zip (l.zip (l.rotate 1)) =
        List.ofFn fun j : Fin l.length ↦
          (l[(j.val + (l.length - 1)) % l.length]'(Nat.mod_lt _ hpos),
            (l[j.val], l[(j.val + 1) % l.length]'(Nat.mod_lt _ hpos))) := by
      refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
      simp [List.getElem_rotate]
    rw [hz1, hz2, countP_ofFn, countP_ofFn]
    refine Finset.card_bij (fun i _ ↦ ψ i)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h ↦ hψ_inj h)
      (fun j hj ↦ let ⟨i, hi⟩ := hψ_surj j
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [hi]; exact (Finset.mem_filter.mp hj).2⟩, hi⟩)
  dsimp only [fastSig]
  congr 1
  · congr 1
    · exact List.map_congr_left fun e _ ↦ hb_eq e
    · exact List.map_congr_left fun v _ ↦ htri _
  · exact List.map_congr_left fun v _ ↦ htri _

private theorem checkNormWalks_one :
    let xs := (genNormWalks 1).map fun l ↦ (l, fastSig 1 l)
    xs.all fun p₁ ↦ xs.all fun p₂ ↦ p₁.2 != p₂.2 || rotOrRevNat p₁.1 p₂.1 := by
  decide

private theorem checkNormWalks_two :
    let xs := (genNormWalks 2).map fun l ↦ (l, fastSig 2 l)
    xs.all fun p₁ ↦ xs.all fun p₂ ↦ p₁.2 != p₂.2 || rotOrRevNat p₁.1 p₂.1 := by
  decide

private theorem checkNormWalks_three :
    let xs := (genNormWalks 3).map fun l ↦ (l, fastSig 3 l)
    xs.all fun p₁ ↦ xs.all fun p₂ ↦ p₁.2 != p₂.2 || rotOrRevNat p₁.1 p₂.1 := by
  decide

private theorem checkNormWalks_four :
    let xs := (genNormWalks 4).map fun l ↦ (l, fastSig 4 l)
    xs.all fun p₁ ↦ xs.all fun p₂ ↦ p₁.2 != p₂.2 || rotOrRevNat p₁.1 p₂.1 := by
  decide

private theorem rotOrRev_of_lt_five (k : ℕ) (hk : 1 ≤ k ∧ k < 5) (l₁ l₂ : List ℕ)
    (hl1 : l₁ ∈ genNormWalks k) (hl2 : l₂ ∈ genNormWalks k) (hsig : fastSig k l₁ = fastSig k l₂) :
    l₁.IsRotated l₂ ∨ l₁.IsRotated l₂.reverse := by
  have hall : (let xs := (genNormWalks k).map fun l ↦ (l, fastSig k l)
      xs.all fun p₁ ↦ xs.all fun p₂ ↦ p₁.2 != p₂.2 || rotOrRevNat p₁.1 p₂.1) = true := by
    rcases hk with ⟨hk1, hk5⟩
    interval_cases k
    · exact checkNormWalks_one
    · exact checkNormWalks_two
    · exact checkNormWalks_three
    · exact checkNormWalks_four
  simp only [List.all_eq_true, List.mem_map, Prod.forall, Bool.or_eq_true,
    bne_iff_ne, ne_eq] at hall
  have hpair := hall l₁ (fastSig k l₁) ⟨l₁, hl1, rfl⟩ l₂ (fastSig k l₂) ⟨l₂, hl2, rfl⟩
  rcases hpair with hne | hrr
  · exact absurd hsig hne
  · simp only [rotOrRevNat, List.any_eq_true, List.mem_range, Bool.or_eq_true,
      beq_iff_eq] at hrr
    rcases hrr with ⟨m, _, hm | hm⟩
    · exact Or.inl ⟨m, hm⟩
    · exact Or.inr ⟨m, hm⟩

private theorem norm_to_closedEventSeq {N : ℕ} (w : ClosedEventSeq N) (m : ℕ)
    (hm : ∀ j : Fin w.wells.length, m ≤ w.wells[j].val) (j₀ : Fin w.wells.length)
    (hj₀ : w.wells[j₀].val = m) (hk : 1 ≤ w.grade) :
    (w.wells.rotate j₀.val).map (fun v ↦ v.val - m) ∈ genNormWalks w.grade := by
  let l := (w.wells.rotate j₀.val).map (fun v : Fin N ↦ v.val - m)
  have hlen : l.length = 2 * w.grade := by simp [l, w.two_mul_grade]
  have h0 : l[0]? = some 0 := by
    have hlt0 : 0 < l.length := by omega
    rw [List.getElem?_eq_getElem hlt0]
    simp only [l, List.getElem_map, List.getElem_rotate, Nat.zero_add,
      Nat.mod_eq_of_lt j₀.isLt, Option.some.injEq]
    change w.wells[j₀].val - m = 0; omega
  have hcap : ∀ v ∈ l, v ≤ w.grade := by
    intro v hv
    simp only [l, List.mem_map] at hv
    rcases hv with ⟨u, hu, rfl⟩
    rw [List.mem_rotate] at hu
    obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hu
    exact norm_bound_le_grade w m j₀ hj₀ ⟨j, hj_lt⟩
  have hadj : ∀ j, j + 1 < l.length →
      l[j]! + 1 = l[j + 1]! ∨ l[j + 1]! + 1 = l[j]! := by
    intro j hj
    have hj1 : j < l.length := by omega
    have hj2 : j + 1 < l.length := hj
    simp only [getElem!_pos, hj1, hj2, l, List.getElem_map, List.getElem_rotate]
    have hidx1 : (j + j₀.val) % w.wells.length < w.wells.length := Nat.mod_lt _ w.length_pos
    have hidx2 : (j + 1 + j₀.val) % w.wells.length < w.wells.length := Nat.mod_lt _ w.length_pos
    have hs := w.step_adj ⟨(j + j₀.val) % w.wells.length, hidx1⟩
    simp only [Fin.getElem_fin, Nat.mod_add_mod,
      show (j + j₀.val + 1) % w.wells.length = (j + 1 + j₀.val) % w.wells.length by
        congr 1; omega] at hs
    have hm1 := hm ⟨(j + j₀.val) % w.wells.length, hidx1⟩
    have hm2 := hm ⟨(j + 1 + j₀.val) % w.wells.length, hidx2⟩
    simp only [Fin.getElem_fin] at hm1 hm2
    rcases hs with h | h <;> [left; right] <;> omega
  have hpref := mem_genPrefixes w.grade (2 * w.grade - 1) l (by omega) h0 hcap hadj
  rw [genNormWalks, List.mem_filter]
  refine ⟨hpref, ?_⟩
  have hlt_len : 2 * w.grade - 1 < l.length := by omega
  rw [List.getLast?_eq_getElem?, show l.length - 1 = 2 * w.grade - 1 by rw [hlen],
    List.getElem?_eq_getElem hlt_len, beq_iff_eq, Option.some.injEq]
  simp only [l, List.getElem_map, List.getElem_rotate]
  have hidxL : (2 * w.grade - 1 + j₀.val) % w.wells.length < w.wells.length :=
    Nat.mod_lt _ w.length_pos
  have hs := w.step_adj ⟨(2 * w.grade - 1 + j₀.val) % w.wells.length, hidxL⟩
  simp only [Fin.getElem_fin, Nat.mod_add_mod] at hs
  have hwrap : (2 * w.grade - 1 + j₀.val + 1) % w.wells.length = j₀.val := by
    rw [show 2 * w.grade - 1 + j₀.val + 1 = j₀.val + w.wells.length by
      have := w.two_mul_grade; omega, Nat.add_mod_right, Nat.mod_eq_of_lt j₀.isLt]
  simp only [hwrap] at hs
  have hmL := hm ⟨(2 * w.grade - 1 + j₀.val) % w.wells.length, hidxL⟩
  simp only [Fin.getElem_fin] at hmL
  have hj₀' : (w.wells[j₀.val]'j₀.isLt).val = m := hj₀
  rcases hs with h | h <;> omega

private theorem map_sub_inj_rotate {N : ℕ} {a b : List (Fin N)} (m : ℕ)
    (ha : ∀ x ∈ a, m ≤ x.val) (hb : ∀ y ∈ b, m ≤ y.val)
    (hmap : a.map (fun v ↦ v.val - m) = b.map (fun v ↦ v.val - m)) : a = b := by
  have hlen : a.length = b.length := by
    have := congrArg List.length hmap; simpa using this
  refine List.ext_getElem hlen fun i h1 h2 ↦ ?_
  have h1' : i < (a.map fun v ↦ v.val - m).length := by simpa using h1
  have h2' : i < (b.map fun v ↦ v.val - m).length := by simpa using h2
  have hget := congrArg (fun l : List ℕ ↦ l[i]?) hmap
  rw [List.getElem?_eq_getElem h1', List.getElem?_eq_getElem h2', List.getElem_map,
    List.getElem_map] at hget
  have hv := Option.some.inj hget
  have ha' := ha a[i] (List.getElem_mem h1)
  have hb' := hb b[i] (List.getElem_mem h2)
  exact Fin.ext (by omega)

private theorem fastSig_eq_of_countSignature {N : ℕ} (cap : ℕ) {w₁ w₂ : ClosedEventSeq N}
    (m : ℕ) (hm1 : ∀ j : Fin w₁.wells.length, m ≤ w₁.wells[j].val)
    (hm2 : ∀ j : Fin w₂.wells.length, m ≤ w₂.wells[j].val)
    (hsig : w₁.countSignature = w₂.countSignature) :
    fastSig cap (w₁.wells.map fun v ↦ v.val - m) =
      fastSig cap (w₂.wells.map fun v ↦ v.val - m) := by
  have hbar := ClosedEventSeq.barrierCount_eq_of_countSignature hsig
  have href := ClosedEventSeq.reflCount_eq_of_countSignature hsig
  have htr := ClosedEventSeq.transCount_eq_of_countSignature hsig
  dsimp only [fastSig]
  congr 1
  · congr 1
    · refine List.map_congr_left fun e _ ↦ ?_
      rw [fastBarrier_norm w₁ m hm1 e, fastBarrier_norm w₂ m hm2 e]
      split_ifs with h <;> [rw [hbar]; rfl]
    · refine List.map_congr_left fun v _ ↦ ?_
      rw [fastRefl_norm w₁ m hm1 v, fastRefl_norm w₂ m hm2 v]
      split_ifs with h <;> [rw [href]; rfl]
  · refine List.map_congr_left fun v _ ↦ ?_
    rw [fastTrans_norm w₁ m hm1 v, fastTrans_norm w₂ m hm2 v]
    split_ifs with h <;> [rw [htr]; rfl]

/-- **Exhaustive non-existence below grade 5 for all $N$** (`subsec:tripleHigher`):
for every $N$ and every pair of closed event sequences of bion grade $< 5$ with equal count
signature, the two sequences are equal up to cyclic rotation and time reversal. -/
theorem no_ordering_degeneracy_lt_five {N : ℕ} {w₁ w₂ : ClosedEventSeq N}
    (hk : w₁.grade < 5) (hsig : w₁.countSignature = w₂.countSignature) :
    w₁.wells.IsRotated w₂.wells ∨ w₁.wells.IsRotated w₂.rev.wells := by
  have hk2 : w₁.grade = w₂.grade := by
    rw [← w₁.sum_barrierCount_eq_grade, ← w₂.sum_barrierCount_eq_grade,
      ClosedEventSeq.barrierCount_eq_of_countSignature hsig]
  obtain ⟨m₁, j₁, hj₁, hm₁⟩ := exists_min_well w₁
  obtain ⟨m₂, j₂, hj₂, hm₂⟩ := exists_min_well w₂
  have hm_eq : m₁ = m₂ := by
    have hr := ClosedEventSeq.reflCount_eq_of_countSignature hsig
    have ht := ClosedEventSeq.transCount_eq_of_countSignature hsig
    have hv1 : ∃ j : Fin w₂.wells.length, w₂.wells[j] = w₁.wells[j₁] := by
      rw [mem_wells_iff_refl_add_trans_pos, ← hr, ← ht, ← mem_wells_iff_refl_add_trans_pos]
      exact ⟨j₁, rfl⟩
    have hv2 : ∃ j : Fin w₁.wells.length, w₁.wells[j] = w₂.wells[j₂] := by
      rw [mem_wells_iff_refl_add_trans_pos, hr, ht, ← mem_wells_iff_refl_add_trans_pos]
      exact ⟨j₂, rfl⟩
    obtain ⟨a, ha⟩ := hv1; obtain ⟨b, hb⟩ := hv2
    have hle1 := hm₂ a; rw [ha, hj₁] at hle1
    have hle2 := hm₁ b; rw [hb, hj₂] at hle2
    omega
  subst hm_eq
  let l₁ := (w₁.wells.rotate j₁.val).map (fun v ↦ v.val - m₁)
  let l₂ := (w₂.wells.rotate j₂.val).map (fun v ↦ v.val - m₁)
  have hl1_mem : l₁ ∈ genNormWalks w₁.grade := norm_to_closedEventSeq w₁ m₁ hm₁ j₁ hj₁ w₁.grade_pos
  have hl2_mem : l₂ ∈ genNormWalks w₁.grade := by
    rw [hk2]; exact norm_to_closedEventSeq w₂ m₁ hm₂ j₂ hj₂ w₂.grade_pos
  have hfs1 : fastSig w₁.grade l₁ = fastSig w₁.grade (w₁.wells.map fun v ↦ v.val - m₁) := by
    dsimp only [l₁]; rw [List.map_rotate]; exact fastSig_rotate_eq w₁.grade _ j₁.val
  have hfs2 : fastSig w₁.grade l₂ = fastSig w₁.grade (w₂.wells.map fun v ↦ v.val - m₁) := by
    dsimp only [l₂]; rw [List.map_rotate]; exact fastSig_rotate_eq w₁.grade _ j₂.val
  have hfs_eq : fastSig w₁.grade l₁ = fastSig w₁.grade l₂ := by
    rw [hfs1, hfs2]
    exact fastSig_eq_of_countSignature w₁.grade m₁ hm₁ hm₂ hsig
  rcases rotOrRev_of_lt_five w₁.grade ⟨w₁.grade_pos, hk⟩ l₁ l₂ hl1_mem hl2_mem hfs_eq with
    hrot | hrev
  · left
    obtain ⟨r, hr⟩ := hrot
    have hmap : ((w₁.wells.rotate j₁.val).rotate r).map (fun v ↦ v.val - m₁) =
        (w₂.wells.rotate j₂.val).map (fun v ↦ v.val - m₁) := by
      simpa [l₁, l₂, List.map_rotate] using hr
    have heq := map_sub_inj_rotate m₁
      (fun x hx ↦ by
        rw [List.mem_rotate, List.mem_rotate] at hx
        obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hx
        exact hm₁ ⟨j, hj_lt⟩)
      (fun y hy ↦ by
        rw [List.mem_rotate] at hy
        obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hy
        exact hm₂ ⟨j, hj_lt⟩)
      hmap
    exact rotate_of_isRotated_rotate w₂.length_pos ⟨r, heq⟩
  · right
    obtain ⟨r, hr⟩ := hrev
    have hmap : ((w₁.wells.rotate j₁.val).rotate r).map (fun v ↦ v.val - m₁) =
        ((w₂.wells.rotate j₂.val).reverse).map (fun v ↦ v.val - m₁) := by
      simpa [l₁, l₂, List.map_rotate, List.map_reverse] using hr
    have heq := map_sub_inj_rotate m₁
      (fun x hx ↦ by
        rw [List.mem_rotate, List.mem_rotate] at hx
        obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hx
        exact hm₁ ⟨j, hj_lt⟩)
      (fun y hy ↦ by
        rw [List.mem_reverse, List.mem_rotate] at hy
        obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hy
        exact hm₂ ⟨j, hj_lt⟩)
      hmap
    rw [ClosedEventSeq.rev_wells]
    exact isRotated_reverse_of_rotate_reverse j₂.val w₂.length_pos
      ⟨j₁.val + r, by rw [← List.rotate_rotate]; exact heq⟩

private def twExpand (b : List Bool) : List ℕ :=
  b.flatMap fun x ↦ [1, if x then 2 else 0]

private theorem twExpand_length (bs : List Bool) : (twExpand bs).length = 2 * bs.length := by
  induction bs with
  | nil => rfl
  | cons x xs ih =>
    change ([1, if x then 2 else 0] ++ twExpand xs).length = 2 * (xs.length + 1)
    rw [List.length_append, ih]
    simp only [List.length_cons, List.length_nil]
    omega

private def genBoolLists : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (genBoolLists n).flatMap fun b ↦ [false :: b, true :: b]

private def primBool (b : List Bool) : Bool :=
  (List.range' 1 (b.length - 1)).all fun r ↦ b.rotate r != b

private theorem mem_genBoolLists (n : ℕ) (b : List Bool) (hb : b.length = n) :
    b ∈ genBoolLists n := by
  induction n generalizing b with
  | zero => simp [genBoolLists, List.length_eq_zero_iff.mp hb]
  | succ n ih =>
    rcases b with _ | ⟨x, xs⟩
    · simp at hb
    · rw [genBoolLists, List.mem_flatMap]
      refine ⟨xs, ih xs (by simpa using hb), ?_⟩
      cases x <;> simp

private theorem tw_well_alternate (w : ClosedEventSeq 3) :
    ∃ s : ℕ, ∃ b : List Bool, b.length = w.grade ∧
      (w.wells.rotate s).map Fin.val = twExpand b := by
  have h1 : (w.wellAt 0).val = 1 ∨ (w.wellAt 1).val = 1 := by
    have hadj := w.step_adj_wellAt 0
    simp only [Nat.zero_add] at hadj
    have ha := (w.wellAt 0).isLt; have hb := (w.wellAt 1).isLt
    rcases hadj with h | h <;> omega
  obtain ⟨s, hs⟩ : ∃ s : ℕ, (w.wellAt s).val = 1 := by
    rcases h1 with h | h <;> [exact ⟨0, h⟩; exact ⟨1, h⟩]
  have heven : ∀ i : ℕ, (w.wellAt (s + 2 * i)).val = 1 := by
    intro i; induction i with
    | zero => simpa using hs
    | succ i ih =>
      have h1 := w.step_adj_wellAt (s + 2 * i)
      have h2 := w.step_adj_wellAt (s + 2 * i + 1)
      have hlt1 := (w.wellAt (s + 2 * i + 1)).isLt
      have hlt2 := (w.wellAt (s + 2 * (i + 1))).isLt
      rw [show s + 2 * (i + 1) = s + 2 * i + 1 + 1 by omega]
      rw [ih] at h1
      rcases h1 with ha | ha <;> rcases h2 with hb | hb <;> omega
  let u := w.wells.rotate s
  have hu_len : u.length = 2 * w.grade := by simp [u, w.two_mul_grade]
  let b : List Bool := (List.finRange w.grade).map fun i ↦
    decide ((u[2 * i.val + 1]'(by omega)).val = 2)
  refine ⟨s, b, by simp [b], ?_⟩
  have htw_len : (twExpand b).length = 2 * w.grade := by
    rw [twExpand_length]; simp [b]
  have htw_get : ∀ i : ℕ, (hi : i < w.grade) →
      (twExpand b)[2 * i]'(by omega) = 1 ∧
      (twExpand b)[2 * i + 1]'(by omega) =
        if b[i]'(by simp only [b, List.length_map, List.length_finRange]; exact hi)
        then 2 else 0 := by
    intro i hi
    have haux : ∀ (bs : List Bool) (j : ℕ) (hj : j < bs.length),
        (twExpand bs)[2 * j]'(by rw [twExpand_length]; omega) = 1 ∧
        (twExpand bs)[2 * j + 1]'(by rw [twExpand_length]; omega) = if bs[j]'hj then 2 else 0 := by
      intro bs j hj
      induction bs generalizing j with
      | nil => simp at hj
      | cons x xs ihx =>
        cases j with
        | zero => simp [twExpand]
        | succ j =>
          have h := ihx j (by simpa using hj)
          refine ⟨?_, ?_⟩
          · simpa [twExpand, Nat.mul_succ, Nat.add_comm 2] using h.1
          · simpa [twExpand, Nat.mul_succ, Nat.add_comm 2] using h.2
    exact haux b i (by simp only [b, List.length_map, List.length_finRange]; exact hi)
  refine List.ext_getElem (by simp [w.two_mul_grade, htw_len]) fun idx h1 h2 ↦ ?_
  have hidx : idx < 2 * w.grade := by rw [← htw_len]; exact h2
  rcases Nat.even_or_odd' idx with ⟨i, rfl | rfl⟩
  · have hi : i < w.grade := by omega
    rw [(htw_get i hi).1, List.getElem_map, List.getElem_rotate]
    have hw := heven i
    rw [ClosedEventSeq.wellAt_def, Nat.add_comm s (2 * i)] at hw
    exact hw
  · have hi : i < w.grade := by omega
    rw [(htw_get i hi).2, List.getElem_map]
    have hbi : b[i]'(by simp only [b, List.length_map, List.length_finRange]; exact hi) =
        decide ((u[2 * i + 1]'(by omega)).val = 2) := by
      dsimp only [b]; rw [List.getElem_map, List.getElem_finRange]; rfl
    rw [hbi]
    have hprev := heven i
    have hadj := w.step_adj_wellAt (s + 2 * i)
    rw [hprev] at hadj
    have hcur : w.wellAt (s + 2 * i + 1) = u[2 * i + 1]'(by omega) := by
      rw [ClosedEventSeq.wellAt_def, show s + 2 * i + 1 = 2 * i + 1 + s by omega]
      simp [u, List.getElem_rotate]
    have hlt := (u[2 * i + 1]'(by omega)).isLt
    rw [hcur] at hadj
    change (u[2 * i + 1]'(by omega)).val =
      if decide ((u[2 * i + 1]'(by omega)).val = 2) = true then 2 else 0
    split_ifs with hdec
    · simp only [decide_eq_true_eq] at hdec; exact hdec
    · simp only [decide_eq_true_eq] at hdec; rcases hadj with ha | ha <;> omega

private theorem tw_fastSig_eq (w : ClosedEventSeq 3) {s : ℕ} {b : List Bool}
    (hb : (w.wells.rotate s).map Fin.val = twExpand b) :
    fastSig 2 (twExpand b) = fastSig 2 (w.wells.map fun v : Fin 3 ↦ v.val - 0) := by
  have hm : (w.wells.map fun v : Fin 3 ↦ v.val - 0) = w.wells.map Fin.val := by simp
  rw [hm, ← hb, List.map_rotate, fastSig_rotate_eq]

private theorem tw_prim_implies_primBool {w : ClosedEventSeq 3} (hprim : w.IsPrimitive)
    {s : ℕ} {b : List Bool} (hb_len : b.length = w.grade)
    (hb : (w.wells.rotate s).map Fin.val = twExpand b) :
    primBool b = true := by
  by_contra hnp
  simp only [primBool, List.all_eq_true, List.mem_range', not_forall, not_not,
    bne_iff_ne] at hnp
  obtain ⟨r, ⟨hr1, hr2⟩, hrot⟩ := hnp
  have htw_rot : (twExpand b).rotate (2 * r) = twExpand (b.rotate r) := by
    have h1 : ∀ l : List Bool, (twExpand l).rotate 2 = twExpand (l.rotate 1) := fun l ↦ by
      cases l with
      | nil => simp [twExpand]
      | cons x xs =>
        simp only [twExpand, List.flatMap_cons, List.cons_append]
        rw [List.rotate_cons_succ, List.cons_append, List.rotate_cons_succ, List.rotate_zero,
          List.rotate_cons_succ, List.rotate_zero]
        simp
    have hpow : ∀ t (l : List Bool), (twExpand l).rotate (2 * t) = twExpand (l.rotate t) := by
      intro t l; induction t generalizing l with
      | zero => simp
      | succ t ih =>
        rw [Nat.mul_succ, ← List.rotate_rotate, ih, h1, List.rotate_rotate]
    exact hpow r b
  rw [hrot] at htw_rot
  have hmap_rot : ((w.wells.rotate s).rotate (2 * r)).map Fin.val =
      (w.wells.rotate s).map Fin.val := by
    rw [List.map_rotate, hb, htw_rot]
  have heq : (w.wells.rotate s).rotate (2 * r) = w.wells.rotate s :=
    List.map_injective_iff.mpr Fin.val_injective hmap_rot
  have hrot_w : w.wells.rotate (2 * r) = w.wells := by
    have h2 : (w.wells.rotate (2 * r)).rotate s = w.wells.rotate s := by
      rw [List.rotate_rotate, Nat.add_comm (2 * r) s, ← List.rotate_rotate]
      exact heq
    have h3 := congrArg (fun x : List (Fin 3) ↦
      x.rotate (w.wells.length - s % w.wells.length)) h2
    have hcancel : ∀ l : List (Fin 3), l.length = w.wells.length →
        (l.rotate s).rotate (w.wells.length - s % w.wells.length) = l := fun l hl ↦ by
      rw [List.rotate_rotate, ← List.rotate_mod l, hl]
      have := Nat.mod_lt s w.length_pos
      rw [← Nat.mod_add_mod,
        show s % w.wells.length + (w.wells.length - s % w.wells.length) = w.wells.length by
          omega,
        Nat.mod_self, List.rotate_zero]
    rw [hcancel _ (List.length_rotate _ _), hcancel _ rfl] at h3
    exact h3
  have hr_lt : 2 * r < w.wells.length := by
    have := w.two_mul_grade; rw [hb_len] at hr2; omega
  have hcard : 2 ≤ w.cyclicSymmetry := by
    rw [ClosedEventSeq.cyclicSymmetry_def]
    let z : Fin w.wells.length := ⟨0, w.length_pos⟩
    let ridx : Fin w.wells.length := ⟨2 * r, hr_lt⟩
    have hsub : ({z, ridx} : Finset _) ⊆
        Finset.univ.filter fun m : Fin w.wells.length ↦ w.wells.rotate m.val = w.wells := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · simp [z]
      · simp [ridx, hrot_w]
    have hne : z ≠ ridx := by
      intro h; have := congrArg Fin.val h; dsimp [z, ridx] at this; omega
    calc
      2 = ({z, ridx} : Finset _).card := (Finset.card_pair hne).symm
      _ ≤ (Finset.univ.filter fun m : Fin w.wells.length ↦ w.wells.rotate m.val = w.wells).card :=
          Finset.card_le_card hsub
  have hp : w.cyclicSymmetry = 1 := hprim
  omega

private theorem checkTWFive :
    let xs := (genBoolLists 5).map fun b ↦ (twExpand b, fastSig 2 (twExpand b))
    xs.all fun p₁ ↦ xs.all fun p₂ ↦ p₁.2 != p₂.2 || rotOrRevNat p₁.1 p₂.1 := by
  decide

private theorem checkTWSixPrim :
    let xs := ((genBoolLists 6).filter primBool).map fun b ↦ (twExpand b, fastSig 2 (twExpand b))
    xs.all fun p₁ ↦ xs.all fun p₂ ↦ p₁.2 != p₂.2 || rotOrRevNat p₁.1 p₂.1 := by
  decide

private theorem tw_rot_or_rev_from_bool {w₁ w₂ : ClosedEventSeq 3}
    {s₁ s₂ : ℕ} {b₁ b₂ : List Bool}
    (hb1 : (w₁.wells.rotate s₁).map Fin.val = twExpand b₁)
    (hb2 : (w₂.wells.rotate s₂).map Fin.val = twExpand b₂)
    (hrr : (twExpand b₁).IsRotated (twExpand b₂) ∨
      (twExpand b₁).IsRotated (twExpand b₂).reverse) :
    w₁.wells.IsRotated w₂.wells ∨ w₁.wells.IsRotated w₂.rev.wells := by
  rcases hrr with ⟨k, hk⟩ | ⟨k, hk⟩
  · left
    have hmap : ((w₁.wells.rotate s₁).rotate k).map Fin.val =
        (w₂.wells.rotate s₂).map Fin.val := by
      rw [List.map_rotate, hb1, hk, hb2]
    exact rotate_of_isRotated_rotate w₂.length_pos
      ⟨k, List.map_injective_iff.mpr Fin.val_injective hmap⟩
  · right
    have hmap : ((w₁.wells.rotate s₁).rotate k).map Fin.val =
        ((w₂.wells.rotate s₂).reverse).map Fin.val := by
      rw [List.map_rotate, hb1, hk, ← hb2, List.map_reverse]
    rw [ClosedEventSeq.rev_wells]
    exact isRotated_reverse_of_rotate_reverse s₂ w₂.length_pos
      ⟨s₁ + k, by rw [← List.rotate_rotate]
                  exact List.map_injective_iff.mpr Fin.val_injective hmap⟩

private theorem tw_same_fastSig {w₁ w₂ : ClosedEventSeq 3} {s₁ s₂ : ℕ} {b₁ b₂ : List Bool}
    (hb1 : (w₁.wells.rotate s₁).map Fin.val = twExpand b₁)
    (hb2 : (w₂.wells.rotate s₂).map Fin.val = twExpand b₂)
    (hsig : w₁.countSignature = w₂.countSignature) :
    fastSig 2 (twExpand b₁) = fastSig 2 (twExpand b₂) := by
  rw [tw_fastSig_eq w₁ hb1, tw_fastSig_eq w₂ hb2]
  have hm1 : ∀ j : Fin w₁.wells.length, 0 ≤ w₁.wells[j].val := fun _ ↦ Nat.zero_le _
  have hm2 : ∀ j : Fin w₂.wells.length, 0 ≤ w₂.wells[j].val := fun _ ↦ Nat.zero_le _
  exact fastSig_eq_of_countSignature 2 0 hm1 hm2 hsig

/-- **Exhaustive non-existence below grade 6 in the triple well** (`subsec:tripleHigher`):
every pair of triple-well closed event sequences of grade $< 6$ with equal count signature agrees
up to cyclic rotation and time reversal. -/
theorem no_ordering_degeneracy_tripleWell_lt_six {w₁ w₂ : ClosedEventSeq 3}
    (hk : w₁.grade < 6) (hsig : w₁.countSignature = w₂.countSignature) :
    w₁.wells.IsRotated w₂.wells ∨ w₁.wells.IsRotated w₂.rev.wells := by
  by_cases h5 : w₁.grade < 5
  · exact no_ordering_degeneracy_lt_five h5 hsig
  · have hg1 : w₁.grade = 5 := by omega
    have hg2 : w₂.grade = 5 := by
      rw [← w₂.sum_barrierCount_eq_grade,
        ← ClosedEventSeq.barrierCount_eq_of_countSignature hsig,
        w₁.sum_barrierCount_eq_grade, hg1]
    obtain ⟨s₁, b₁, hb1_len, hb1⟩ := tw_well_alternate w₁
    obtain ⟨s₂, b₂, hb2_len, hb2⟩ := tw_well_alternate w₂
    have hfs := tw_same_fastSig hb1 hb2 hsig
    have hall := checkTWFive
    simp only [List.all_eq_true, List.mem_map, Prod.forall, Bool.or_eq_true,
      bne_iff_ne, ne_eq] at hall
    have hpair := hall (twExpand b₁) (fastSig 2 (twExpand b₁))
      ⟨b₁, mem_genBoolLists 5 b₁ (by omega), rfl⟩
      (twExpand b₂) (fastSig 2 (twExpand b₂))
      ⟨b₂, mem_genBoolLists 5 b₂ (by omega), rfl⟩
    rcases hpair with hne | hrr
    · exact absurd hfs hne
    · simp only [rotOrRevNat, List.any_eq_true, List.mem_range, Bool.or_eq_true,
        beq_iff_eq] at hrr
      rcases hrr with ⟨m, _, hm | hm⟩
      · exact tw_rot_or_rev_from_bool hb1 hb2 (Or.inl ⟨m, hm⟩)
      · exact tw_rot_or_rev_from_bool hb1 hb2 (Or.inr ⟨m, hm⟩)

/-- **Exhaustive non-existence for primitive triple-well words below grade 7**
(`subsec:tripleHigher`): grade 6 admits only the non-primitive/primitive pair
$(\varpi_1, \varpi_2)$; no pair of primitive triple-well sequences of grade $< 7$ with equal
count signature can be rotation/reversal-inequivalent. -/
theorem no_primitive_ordering_degeneracy_tripleWell_lt_seven {w₁ w₂ : ClosedEventSeq 3}
    (hk : w₁.grade < 7) (hp1 : w₁.IsPrimitive) (hp2 : w₂.IsPrimitive)
    (hsig : w₁.countSignature = w₂.countSignature) :
    w₁.wells.IsRotated w₂.wells ∨ w₁.wells.IsRotated w₂.rev.wells := by
  by_cases h6 : w₁.grade < 6
  · exact no_ordering_degeneracy_tripleWell_lt_six h6 hsig
  · have hg1 : w₁.grade = 6 := by omega
    have hg2 : w₂.grade = 6 := by
      rw [← w₂.sum_barrierCount_eq_grade,
        ← ClosedEventSeq.barrierCount_eq_of_countSignature hsig,
        w₁.sum_barrierCount_eq_grade, hg1]
    obtain ⟨s₁, b₁, hb1_len, hb1⟩ := tw_well_alternate w₁
    obtain ⟨s₂, b₂, hb2_len, hb2⟩ := tw_well_alternate w₂
    have hpb1 := tw_prim_implies_primBool hp1 hb1_len hb1
    have hpb2 := tw_prim_implies_primBool hp2 hb2_len hb2
    have hfs := tw_same_fastSig hb1 hb2 hsig
    have hall := checkTWSixPrim
    simp only [List.all_eq_true, List.mem_map, List.mem_filter, Prod.forall, Bool.or_eq_true,
      bne_iff_ne, ne_eq] at hall
    have hpair := hall (twExpand b₁) (fastSig 2 (twExpand b₁))
      ⟨b₁, ⟨mem_genBoolLists 6 b₁ (by omega), hpb1⟩, rfl⟩
      (twExpand b₂) (fastSig 2 (twExpand b₂))
      ⟨b₂, ⟨mem_genBoolLists 6 b₂ (by omega), hpb2⟩, rfl⟩
    rcases hpair with hne | hrr
    · exact absurd hfs hne
    · simp only [rotOrRevNat, List.any_eq_true, List.mem_range, Bool.or_eq_true,
        beq_iff_eq] at hrr
      rcases hrr with ⟨m, _, hm | hm⟩
      · exact tw_rot_or_rev_from_bool hb1 hb2 (Or.inl ⟨m, hm⟩)
      · exact tw_rot_or_rev_from_bool hb1 hb2 (Or.inr ⟨m, hm⟩)

end ExhaustiveNonExistence

end Papers.arxiv_2610_20006
