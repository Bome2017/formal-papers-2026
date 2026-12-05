module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Pighizzini, "Turn Complexity and
   Bounded Languages", arXiv:2608.24259, https://arxiv.org/abs/2608.24259, DOI:
   https://doi.org/10.4204/EPTCS.451.18. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Computability.DFA
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Perm
public import Papers.arxiv_2608_24259.CFG
public import Papers.arxiv_2608_24259.PDA

import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# Free-Monoid Combinatorics, Counting Bounds, and Bounded-Language DFAs

This module supplies the word-combinatorial and finite-automaton primitives used in the
decidability theorems (`Theorem \ref{theorem:decLetterBounded}` and
`Theorem \ref{theorem:decWordBounded}`):

- `wordPow`, `comm_exists_common_root`, `primitiveRoot`, `comm_primitiveRoot_mem_kstar`:
  free-monoid commutation and computable primitive roots.
- `prefix_wordPow_mem_wordBoundedLang`: every prefix of a power `p^k` lies in the explicit
  word-bounded language `p* (p.take 0)* ⋯ (p.take (|p|-1))*`.
- `not_isWordBounded_of_block_code`: counting obstruction proving that any language containing
  `2^k` words of length `O(k)` with distinct equal-length prefix or suffix blocks is not
  word-bounded.
- `complDFA`, `wordStarDFA`, `letterBoundedDFA`, `decideStrictlyLetterBounded`: computable DFAs
  for `{p}*` and `a₁* ⋯ aₘ*` and a decision procedure for strict letter-boundedness of a CFG.
-/

public section

namespace Papers.arxiv_2608_24259

/-! ### Powers, commutation, and primitive roots in the free monoid -/

/-- `k`-fold concatenation `p^k` of a word `p`. -/
abbrev wordPow {T : Type*} (p : List T) (k : ℕ) : List T :=
  (List.replicate k p).flatten

theorem wordPow_zero {T : Type*} (p : List T) : wordPow p 0 = [] := rfl

theorem wordPow_one {T : Type*} (p : List T) : wordPow p 1 = p := by
  simp [wordPow]

theorem wordPow_succ {T : Type*} (p : List T) (k : ℕ) :
    wordPow p (k + 1) = p ++ wordPow p k := by
  simp [wordPow, List.replicate_succ]

theorem wordPow_add {T : Type*} (p : List T) (a b : ℕ) :
    wordPow p (a + b) = wordPow p a ++ wordPow p b := by
  induction a with
  | zero => simp [wordPow]
  | succ a ih => simp [wordPow_succ, Nat.succ_add, ih, List.append_assoc]

theorem wordPow_mul {T : Type*} (p : List T) (a b : ℕ) :
    wordPow p (a * b) = wordPow (wordPow p a) b := by
  induction b with
  | zero => simp [wordPow]
  | succ b ih =>
    rw [Nat.mul_succ, wordPow_add, ih]
    have h1 : wordPow (wordPow p a) (b + 1) = wordPow (wordPow p a) b ++ wordPow p a := by
      rw [wordPow_add, wordPow_one]
    exact h1.symm

theorem length_wordPow {T : Type*} (p : List T) (k : ℕ) :
    (wordPow p k).length = k * p.length := by
  induction k with
  | zero => simp [wordPow]
  | succ k ih =>
    rw [wordPow_succ, List.length_append, ih, Nat.succ_mul]
    omega

/-- Two commuting words share a common root `p`. -/
theorem comm_exists_common_root {T : Type*} (u v : List T) (h : u ++ v = v ++ u) :
    ∃ p : List T, (∃ a, u = wordPow p a) ∧ (∃ b, v = wordPow p b) := by
  have haux : ∀ n (u v : List T), u.length + v.length ≤ n → u ++ v = v ++ u →
      ∃ p : List T, (∃ a, u = wordPow p a) ∧ (∃ b, v = wordPow p b) := by
    intro n
    induction n with
    | zero =>
      intro u v hlen _
      have hu : u = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hv : v = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hu hv
      exact ⟨[], ⟨0, rfl⟩, ⟨0, rfl⟩⟩
    | succ n ih =>
      intro u v hlen hcomm
      by_cases hu : u = []
      · subst hu
        exact ⟨v, ⟨0, rfl⟩, ⟨1, by simp [wordPow]⟩⟩
      · by_cases hv : v = []
        · subst hv
          exact ⟨u, ⟨1, by simp [wordPow]⟩, ⟨0, rfl⟩⟩
        · have hu_pos : 0 < u.length := List.length_pos_of_ne_nil hu
          have hv_pos : 0 < v.length := List.length_pos_of_ne_nil hv
          by_cases hle : u.length ≤ v.length
          · have hv_pref : u = v.take u.length := by
              have h1 := congrArg (List.take u.length) hcomm
              rw [List.take_left, List.take_append_of_le_length hle] at h1
              exact h1
            let v' := v.drop u.length
            have hv_split : v = u ++ v' := by
              rw [hv_pref]; exact (List.take_append_drop _ _).symm
            have hcomm' : u ++ v' = v' ++ u := by
              have h1 : u ++ (u ++ v') = u ++ (v' ++ u) := by
                rw [← hv_split, hcomm, hv_split, List.append_assoc]
              exact List.append_cancel_left h1
            have hlen' : u.length + v'.length ≤ n := by
              have : v.length = u.length + v'.length := by
                rw [hv_split, List.length_append]
              omega
            rcases ih u v' hlen' hcomm' with ⟨p, ⟨a, rfl⟩, ⟨b, hb⟩⟩
            refine ⟨p, ⟨a, rfl⟩, ⟨a + b, ?_⟩⟩
            rw [hv_split, hb, wordPow_add]
          · have hlt : v.length ≤ u.length := by omega
            have hu_pref : v = u.take v.length := by
              have h1 := congrArg (List.take v.length) hcomm.symm
              rw [List.take_left, List.take_append_of_le_length hlt] at h1
              exact h1
            let u' := u.drop v.length
            have hu_split : u = v ++ u' := by
              rw [hu_pref]; exact (List.take_append_drop _ _).symm
            have hcomm' : u' ++ v = v ++ u' := by
              have h1 : v ++ (u' ++ v) = v ++ (v ++ u') := by
                rw [← List.append_assoc, ← hu_split, hcomm, hu_split]
              exact List.append_cancel_left h1
            have hlen' : u'.length + v.length ≤ n := by
              have : u.length = v.length + u'.length := by
                rw [hu_split, List.length_append]
              omega
            rcases ih u' v hlen' hcomm' with ⟨p, ⟨a, ha⟩, ⟨b, rfl⟩⟩
            refine ⟨p, ⟨b + a, ?_⟩, ⟨b, rfl⟩⟩
            rw [hu_split, ha, wordPow_add]
  exact haux (u.length + v.length) u v le_rfl h

private lemma drop_take_wordPow {T : Type*} (p : List T) (k m : ℕ) (hm : m ≤ k * p.length) :
    ((wordPow p (k + 1)).drop p.length).take m = (wordPow p (k + 1)).take m := by
  have hdrop : (wordPow p (k + 1)).drop p.length = wordPow p k := by
    rw [wordPow_succ, List.drop_left]
  have h1 : wordPow p (k + 1) = wordPow p k ++ p := by
    rw [wordPow_add, wordPow_one]
  rw [hdrop, h1, List.take_append_of_le_length (by rw [length_wordPow]; exact hm)]

/-- If two positive powers of words coincide (`p^a = q^b` with `a, b ≥ 1`), then `p` and `q`
commute. -/
theorem eq_wordPow_comm {T : Type*} {p q : List T} {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (heq : wordPow p a = wordPow q b) :
    p ++ q = q ++ p := by
  rcases Nat.eq_or_lt_of_le ha with rfl | ha2
  · rw [wordPow_one] at heq
    rw [heq]
    calc wordPow q b ++ q = wordPow q (b + 1) := by rw [wordPow_add, wordPow_one]
      _ = q ++ wordPow q b := wordPow_succ q b
  · rcases Nat.eq_or_lt_of_le hb with rfl | hb2
    · rw [wordPow_one] at heq
      rw [← heq]
      calc p ++ wordPow p a = wordPow p (a + 1) := (wordPow_succ p a).symm
        _ = wordPow p a ++ p := by rw [wordPow_add, wordPow_one]
    · set w := wordPow p a
      have hwq : w = wordPow q b := heq
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      have hlen : (a' + 1) * p.length = (b' + 1) * q.length := by
        simpa [w, length_wordPow] using congrArg List.length heq
      have hlen_p : p.length ≤ b' * q.length := by nlinarith
      have hlen_q : q.length ≤ a' * p.length := by nlinarith
      have hp_eq : w.take p.length = p := by
        change (wordPow p (a' + 1)).take p.length = p
        rw [wordPow_succ, List.take_left]
      have hq_eq : w.take q.length = q := by
        rw [hwq, wordPow_succ, List.take_left]
      have h1 : w.take (p.length + q.length) = p ++ q := by
        rw [List.take_add, hp_eq]
        congr 1
        exact (drop_take_wordPow p a' q.length hlen_q).trans hq_eq
      have h2 : w.take (q.length + p.length) = q ++ p := by
        rw [List.take_add, hq_eq]
        congr 1
        rw [hwq]
        exact (drop_take_wordPow q b' p.length hlen_p).trans (hwq ▸ hp_eq)
      rw [← h1, Nat.add_comm, h2]

/-- Computable primitive root of a word `w` (`[]` if `w = []`, else the shortest nonempty prefix
`p` of `w` such that `w = p^(|w| / |p|)`). -/
def primitiveRoot {T : Type*} [DecidableEq T] (w : List T) : List T :=
  if w = [] then []
  else
    let d :=
      (((List.range w.length).map (· + 1)).find? fun d ↦
        decide (d ∣ w.length ∧ wordPow (w.take d) (w.length / d) = w)).getD w.length
    w.take d

private lemma primitiveRoot_spec {T : Type*} [DecidableEq T] {w : List T} (hw : w ≠ []) :
    (primitiveRoot w).length ∣ w.length ∧
    0 < (primitiveRoot w).length ∧
    wordPow (primitiveRoot w) (w.length / (primitiveRoot w).length) = w ∧
    ∀ d, 0 < d → d ∣ w.length → wordPow (w.take d) (w.length / d) = w →
      (primitiveRoot w).length ≤ d := by
  have hlen_pos : 0 < w.length := List.length_pos_of_ne_nil hw
  let pred : ℕ → Bool := fun d ↦ decide (d ∣ w.length ∧ wordPow (w.take d) (w.length / d) = w)
  let ds : List ℕ := (List.range w.length).map (· + 1)
  have hmem_len : w.length ∈ ds := by
    simp only [ds, List.mem_map, List.mem_range]
    exact ⟨w.length - 1, by omega, by omega⟩
  have hpred_len : pred w.length = true := by
    simp only [pred, decide_eq_true_eq, dvd_refl, List.take_length, Nat.div_self hlen_pos,
      wordPow_one, and_self]
  have hsome : (ds.find? pred).isSome := List.find?_isSome.2 ⟨w.length, hmem_len, hpred_len⟩
  rcases Option.isSome_iff_exists.1 hsome with ⟨d₀, hd₀⟩
  have hd₀_mem : d₀ ∈ ds := List.mem_of_find?_eq_some hd₀
  have hd₀_pred : pred d₀ = true := List.find?_some hd₀
  simp only [ds, List.mem_map, List.mem_range] at hd₀_mem
  rcases hd₀_mem with ⟨k₀, hk₀, rfl⟩
  simp only [pred, decide_eq_true_eq] at hd₀_pred
  have hpr : primitiveRoot w = w.take (k₀ + 1) := by
    rw [primitiveRoot]
    simp only [hw, ↓reduceIte]
    change w.take ((ds.find? pred).getD w.length) = w.take (k₀ + 1)
    rw [hd₀]
    rfl
  have hpr_len : (primitiveRoot w).length = k₀ + 1 := by
    rw [hpr, List.length_take_of_le (by omega)]
  refine ⟨hpr_len ▸ hd₀_pred.1, by omega, ?_, ?_⟩
  · rw [hpr_len, hpr]; exact hd₀_pred.2
  · intro d hd_pos hd_dvd hd_pow
    have hd_le : d ≤ w.length := Nat.le_of_dvd hlen_pos hd_dvd
    by_contra hlt
    have hd_lt : d - 1 < k₀ := by omega
    have hidx : ds[d - 1]'(by simp [ds]; omega) = d := by
      simp [ds]; omega
    have hfind := List.find?_eq_some_iff_getElem.1 hd₀
    rcases hfind with ⟨_, i₀, hi₀, hi₀_eq, hmin⟩
    have hi₀_val : i₀ = k₀ := by
      simp only [ds, List.getElem_map, List.getElem_range] at hi₀_eq
      omega
    have hfalse := hmin (d - 1) (by omega)
    rw [hidx] at hfalse
    have htrue : pred d = true := by
      simp only [pred, decide_eq_true_eq]
      exact ⟨hd_dvd, hd_pow⟩
    rw [htrue] at hfalse
    cases hfalse

/-- Every word `w` is a power of its primitive root `primitiveRoot w`. -/
theorem word_mem_kstar_primitiveRoot {T : Type*} [DecidableEq T] (w : List T) :
    w ∈ KStar.kstar ({primitiveRoot w} : Language T) := by
  rw [mem_kstar_singleton_iff]
  by_cases hw : w = []
  · subst hw; exact ⟨0, rfl⟩
  · exact ⟨w.length / (primitiveRoot w).length, (primitiveRoot_spec hw).2.2.1.symm⟩

/-- Key primitive-root theorem: if `w ≠ []` commutes with `u`, then `u ∈ (primitiveRoot w)*`. -/
theorem comm_primitiveRoot_mem_kstar {T : Type*} [DecidableEq T] {w u : List T}
    (hw : w ≠ []) (hcomm : w ++ u = u ++ w) :
    u ∈ KStar.kstar ({primitiveRoot w} : Language T) := by
  rw [mem_kstar_singleton_iff]
  rcases comm_exists_common_root w u hcomm with ⟨q, ⟨a, hwa⟩, ⟨b, hub⟩⟩
  have ha_pos : 1 ≤ a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    rw [ha0, wordPow_zero] at hwa
    exact hw hwa
  set p := primitiveRoot w
  have hp_spec := primitiveRoot_spec hw
  set c := w.length / p.length
  have hc_pos : 1 ≤ c := by
    have hle : p.length ≤ w.length := Nat.le_of_dvd (List.length_pos_of_ne_nil hw) hp_spec.1
    exact Nat.div_pos hle hp_spec.2.1
  have hpow_eq : wordPow p c = wordPow q a := hp_spec.2.2.1.trans hwa
  have hpq_comm : p ++ q = q ++ p := eq_wordPow_comm hc_pos ha_pos hpow_eq
  rcases comm_exists_common_root p q hpq_comm with ⟨r, ⟨i, hpi⟩, ⟨j, hqj⟩⟩
  have hr_pos : 0 < r.length := by
    by_contra h0
    have hr0 : r.length = 0 := by omega
    have hp0 : p.length = 0 := by rw [hpi, length_wordPow, hr0, mul_zero]
    exact absurd hp0 (Nat.ne_of_gt hp_spec.2.1)
  have hi_pos : 1 ≤ i := by
    by_contra h0
    have hi0 : i = 0 := by omega
    have hp0 : p.length = 0 := by rw [hpi, hi0, length_wordPow, zero_mul]
    exact absurd hp0 (Nat.ne_of_gt hp_spec.2.1)
  have hw_r : wordPow r (i * c) = w := by
    rw [wordPow_mul, ← hpi]
    exact hp_spec.2.2.1
  have hr_dvd : r.length ∣ w.length := by
    refine ⟨i * c, ?_⟩
    rw [← hw_r, length_wordPow, mul_comm]
  have hw_div : w.length / r.length = i * c := by
    rw [← hw_r, length_wordPow, Nat.mul_div_cancel _ hr_pos]
  have hr_take : w.take r.length = r := by
    have hic_pos : 1 ≤ i * c := Nat.mul_pos hi_pos hc_pos
    obtain ⟨m, hm⟩ : ∃ m, i * c = m + 1 := ⟨i * c - 1, by omega⟩
    rw [← hw_r, hm, wordPow_succ, List.take_left]
  have hp_le_r : p.length ≤ r.length :=
    hp_spec.2.2.2 r.length hr_pos hr_dvd (by rw [hr_take, hw_div, hw_r])
  have hi_eq_one : i = 1 := by
    have hlen_p : p.length = i * r.length := by rw [hpi, length_wordPow]
    nlinarith
  have hrp : r = p := by
    rw [hpi, hi_eq_one, wordPow_one]
  refine ⟨j * b, ?_⟩
  rw [hub, hqj, hrp, ← wordPow_mul]

/-- Every prefix `w` of a power `p^k` lies in the explicit word-bounded language
`p* (p.take 0)* ⋯ (p.take (p.length - 1))*`. -/
theorem prefix_wordPow_mem_wordBoundedLang {T : Type*} {p w x : List T} {k : ℕ}
    (h : w ++ x = wordPow p k) :
    w ∈ wordBoundedLang (p :: (List.range p.length).map p.take) := by
  by_cases hp : p = []
  · subst hp
    have hnil : w ++ x = [] := by
      simpa [wordPow] using h
    have hw : w = [] := (List.append_eq_nil_iff.1 hnil).1
    subst hw
    exact nil_mem_wordBoundedLang _
  · have hp_pos : 0 < p.length := List.length_pos_of_ne_nil hp
    let q := w.length / p.length
    let r := w.length % p.length
    have hr_lt : r < p.length := Nat.mod_lt _ hp_pos
    have hlen_le : w.length ≤ k * p.length := by
      have := congrArg List.length h
      rw [List.length_append, length_wordPow] at this
      omega
    have hq_le : q ≤ k := Nat.div_le_of_le_mul (by rwa [mul_comm])
    have hw_eq : w = wordPow p q ++ p.take r := by
      have hw_take : w = (wordPow p k).take w.length := by
        rw [← h, List.take_left]
      have hdiv : w.length = q * p.length + r :=
        (Nat.div_add_mod w.length p.length).symm.trans (by rw [mul_comm])
      rw [hw_take, hdiv]
      have hsplit : wordPow p k = wordPow p q ++ wordPow p (k - q) := by
        rw [← wordPow_add, Nat.add_sub_of_le hq_le]
      rw [hsplit, List.take_append, length_wordPow,
        List.take_of_length_le (by rw [length_wordPow]; omega),
        Nat.add_sub_cancel_left]
      congr 1
      by_cases hr0 : r = 0
      · simp [hr0]
      · have hq_lt : q < k := by
          have h1 : q * p.length < k * p.length := by omega
          exact Nat.lt_of_mul_lt_mul_right h1
        have hkq : 1 ≤ k - q := by omega
        obtain ⟨m, hm⟩ : ∃ m, k - q = m + 1 := ⟨k - q - 1, by omega⟩
        rw [hm, wordPow_succ, List.take_append_of_le_length (by omega)]
    rw [hw_eq]
    change wordPow p q ++ p.take r ∈
      KStar.kstar ({p} : Language T) * wordBoundedLang ((List.range p.length).map p.take)
    rw [Language.mem_mul]
    refine ⟨wordPow p q, mem_kstar_singleton_iff.2 ⟨q, rfl⟩, p.take r, ?_, rfl⟩
    rw [mem_wordBoundedLang_iff]
    let ws := (List.range p.length).map p.take
    have hlen_ws : ws.length = p.length := by simp [ws]
    let rFin : Fin ws.length := ⟨r, hlen_ws.symm ▸ hr_lt⟩
    have hget : ws.get rFin = p.take r := by
      simp [ws, rFin]
    have hfl : ∀ (n : ℕ) (f : Fin n → List T) (i₀ : Fin n),
        (∀ i, i ≠ i₀ → f i = []) → (List.ofFn f).flatten = f i₀ := by
      intro n f i₀ hzero
      induction n with
      | zero => exact Fin.elim0 i₀
      | succ n ih =>
        rw [List.ofFn_succ, List.flatten_cons]
        cases i₀ using Fin.cases with
        | zero =>
          have htail : (List.ofFn fun i : Fin n ↦ f i.succ).flatten = [] := by
            rw [List.flatten_eq_nil_iff]
            intro l hl
            rw [List.mem_ofFn] at hl
            rcases hl with ⟨j, rfl⟩
            exact hzero j.succ (Fin.succ_ne_zero j)
          rw [htail, List.append_nil]
        | succ j₀ =>
          rw [hzero 0 (Fin.succ_ne_zero j₀).symm, List.nil_append]
          exact ih (fun i ↦ f i.succ) j₀ (fun i hi ↦ hzero i.succ (fun h ↦ hi (Fin.succ_inj.1 h)))
    refine ⟨fun i ↦ if i = rFin then 1 else 0, ?_⟩
    rw [hfl ws.length _ rFin (fun i hi ↦ by simp [hi])]
    simp only [↓reduceIte, List.replicate_one, List.flatten_singleton]
    exact hget.symm

/-! ### Counting bound for word-bounded languages and exponential obstruction -/

/-- Filtering out `[]` from `ws` preserves `wordBoundedLang ws`. -/
theorem wordBoundedLang_filter_nonempty {T : Type*} (ws : List (List T)) :
    wordBoundedLang (ws.filter fun w ↦ !w.isEmpty) = wordBoundedLang ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    cases w with
    | nil =>
      simp only [List.filter_cons, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        ih, wordBoundedLang_cons]
      have hk : KStar.kstar ({([] : List T)} : Language T) = 1 := by
        ext x
        rw [mem_kstar_singleton_iff, Language.mem_one]
        constructor
        · rintro ⟨k, rfl⟩; simp
        · rintro rfl; exact ⟨0, rfl⟩
      rw [hk, one_mul]
    | cons a rest =>
      simp only [List.filter_cons, List.isEmpty_cons, Bool.not_false, ↓reduceIte,
        wordBoundedLang_cons, ih]

/-- Pure `ℕ` exponential dominance: `A * n + B < 2 ^ n` for some `n`. -/
private lemma exists_linear_lt_two_pow (A B : ℕ) : ∃ n : ℕ, A * n + B < 2 ^ n := by
  let s := A + B + 2
  refine ⟨3 * s, ?_⟩
  have h2s : s + 1 ≤ 2 ^ s := by
    have : ∀ m : ℕ, m + 1 ≤ 2 ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.pow_succ]
        omega
    exact this s
  have hpow : (s + 1) ^ 3 ≤ 2 ^ (3 * s) := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left h2s 3
  have hlin : A * (3 * s) + B < (s + 1) ^ 3 := by
    have hA : A + 2 ≤ s := by omega
    have hB : B + 2 ≤ s := by omega
    have hexp : (s + 1) ^ 3 = s * s * s + 3 * s * s + 3 * s + 1 := by ring
    have h1 : A * (3 * s) ≤ 3 * s * s := by nlinarith
    have h2 : 1 ≤ s * s * s := by nlinarith
    nlinarith
  exact lt_of_lt_of_le hlin hpow

/-- Pure `ℕ` polynomial-vs-exponential bound: `(A * k + B) ^ m < 2 ^ k` for some `k`. -/
theorem exists_poly_lt_two_pow (A B m : ℕ) : ∃ k : ℕ, (A * k + B) ^ m < 2 ^ k := by
  rcases exists_linear_lt_two_pow m (m * (A + B + 1)) with ⟨n, hn⟩
  refine ⟨2 ^ n, ?_⟩
  have h2n_pos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hbase : A * 2 ^ n + B ≤ 2 ^ (n + (A + B + 1)) := by
    have h1 : A * 2 ^ n + B ≤ (A + B + 1) * 2 ^ n := by nlinarith
    have h2 : A + B + 1 ≤ 2 ^ (A + B + 1) := by
      have : ∀ x : ℕ, x ≤ 2 ^ x := fun x ↦ Nat.le_of_lt Nat.lt_two_pow_self
      exact this _
    calc A * 2 ^ n + B ≤ (A + B + 1) * 2 ^ n := h1
      _ ≤ 2 ^ (A + B + 1) * 2 ^ n := Nat.mul_le_mul_right _ h2
      _ = 2 ^ (n + (A + B + 1)) := by rw [mul_comm, ← pow_add]
  calc (A * 2 ^ n + B) ^ m ≤ (2 ^ (n + (A + B + 1))) ^ m := Nat.pow_le_pow_left hbase m
    _ = 2 ^ (m * n + m * (A + B + 1)) := by rw [← pow_mul]; congr 1; ring
    _ < 2 ^ (2 ^ n) := Nat.pow_lt_pow_right (by omega) hn

/-- Any `Finset` of words of length `≤ N` inside `wordBoundedLang ws` (all `w ∈ ws` nonempty) has
cardinality at most `(N + 1) ^ ws.length`. -/
theorem card_finset_subset_wordBoundedLang_le {T : Type*}
    {ws : List (List T)} (hne : ∀ w ∈ ws, w ≠ []) (N : ℕ) (S : Finset (List T))
    (hS : ∀ x ∈ S, x ∈ wordBoundedLang ws ∧ x.length ≤ N) :
    S.card ≤ (N + 1) ^ ws.length := by
  classical
  let eval : (Fin ws.length → Fin (N + 1)) → List T := fun e ↦
    (List.ofFn fun i : Fin ws.length ↦ (List.replicate (e i).val (ws.get i)).flatten).flatten
  have hsub : S ⊆ Finset.univ.image eval := by
    intro x hx
    rcases hS x hx with ⟨hmem, hlen⟩
    rw [mem_wordBoundedLang_iff] at hmem
    rcases hmem with ⟨e, rfl⟩
    have hbound : ∀ i : Fin ws.length, e i < N + 1 := by
      intro i
      have hi_pos : 1 ≤ (ws.get i).length := List.length_pos_of_ne_nil (hne _ (List.get_mem ws i))
      let L : List (List T) := List.ofFn fun j : Fin ws.length ↦
        (List.replicate (e j) (ws.get j)).flatten
      have hmemL : (List.replicate (e i) (ws.get i)).flatten ∈ L :=
        List.mem_ofFn.2 ⟨i, rfl⟩
      have hterm : (List.replicate (e i) (ws.get i)).flatten.length ≤ L.flatten.length := by
        conv_rhs => rw [List.length_flatten]
        exact List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) hmemL)
      change (wordPow (ws.get i) (e i)).length ≤ _ at hterm
      rw [length_wordPow] at hterm
      nlinarith
    exact Finset.mem_image.2 ⟨fun i ↦ ⟨e i, hbound i⟩, Finset.mem_univ _, rfl⟩
  calc S.card ≤ (Finset.univ.image eval).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin ws.length → Fin (N + 1))).card := Finset.card_image_le
    _ = (N + 1) ^ ws.length := by simp

/-- Block-code uniqueness: concatenating equal-length distinct blocks `p ≠ q` is injective on
boolean tuples. -/
theorem blockCode_injective {T : Type*} {p q : List T} (hlen : p.length = q.length) (hne : p ≠ q)
    (k : ℕ) :
    Function.Injective fun bs : Fin k → Bool ↦
      ((List.ofFn bs).map fun b ↦ if b then p else q).flatten := by
  induction k with
  | zero =>
    intro bs₁ bs₂ _
    funext i
    exact Fin.elim0 i
  | succ k ih =>
    intro bs₁ bs₂ hEq
    simp only [List.ofFn_succ, List.map_cons, List.flatten_cons] at hEq
    have hlen1 : (if bs₁ 0 then p else q).length = (if bs₂ 0 then p else q).length := by
      cases bs₁ 0 <;> cases bs₂ 0 <;> simp [hlen]
    have hhead : (if bs₁ 0 then p else q) = (if bs₂ 0 then p else q) := by
      have h1 := congrArg (List.take (if bs₁ 0 then p else q).length) hEq
      rw [List.take_left, hlen1, List.take_left] at h1
      exact h1
    have h0 : bs₁ 0 = bs₂ 0 := by
      cases h1 : bs₁ 0 <;> cases h2 : bs₂ 0
      · rfl
      · rw [h1, h2] at hhead
        exact absurd hhead.symm hne
      · rw [h1, h2] at hhead
        exact absurd hhead hne
      · rfl
    have htail : ((List.ofFn fun i : Fin k ↦ bs₁ i.succ).map fun b ↦ if b then p else q).flatten =
        ((List.ofFn fun i : Fin k ↦ bs₂ i.succ).map fun b ↦ if b then p else q).flatten := by
      rw [hhead] at hEq
      exact List.append_cancel_left hEq
    have hs := ih htail
    funext i
    cases i using Fin.cases with
    | zero => exact h0
    | succ j => exact congrFun hs j

/-- Counting obstruction: if a language `L` contains a family `f_k : (Fin k → Bool) → List T` of
injective words of linear length `≤ A * k + B` for every `k`, then `L` is not word-bounded. -/
theorem not_isWordBounded_of_exp_family {T : Type*} {L : Language T} (A B : ℕ)
    (hfam : ∀ k : ℕ, ∃ f : (Fin k → Bool) → List T,
      Function.Injective f ∧ ∀ bs, f bs ∈ L ∧ (f bs).length ≤ A * k + B) :
    ¬ IsWordBounded L := by
  classical
  rw [isWordBounded_iff]
  rintro ⟨ws, hws⟩
  let ws' := ws.filter fun w ↦ !w.isEmpty
  have hws' : L ≤ wordBoundedLang ws' := by
    rw [wordBoundedLang_filter_nonempty]; exact hws
  have hne : ∀ w ∈ ws', w ≠ [] := by
    intro w hw
    simp only [ws', List.mem_filter, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hw
    exact hw.2
  rcases exists_poly_lt_two_pow A (B + 1) ws'.length with ⟨k, hk⟩
  rcases hfam k with ⟨f, hinj, hf⟩
  let S : Finset (List T) := Finset.univ.image f
  have hcardS : S.card = 2 ^ k := by
    rw [Finset.card_image_of_injective _ hinj]
    simp
  have hle := card_finset_subset_wordBoundedLang_le hne (A * k + B) S fun x hx ↦ by
    rcases Finset.mem_image.1 hx with ⟨bs, _, rfl⟩
    exact ⟨hws' (hf bs).1, (hf bs).2⟩
  rw [hcardS] at hle
  have hEq : A * k + B + 1 = A * k + (B + 1) := by omega
  rw [hEq] at hle
  omega

/-! ### Computable DFAs for `{p}*` and `a₁* ⋯ aₘ*` -/

/-- Complement DFA over the same state type. -/
@[expose] def complDFA {T S : Type} (D : DFA T S) : DFA T S where
  step := D.step
  start := D.start
  accept := D.acceptᶜ

instance instDecidableMemComplDFAAccept {T S : Type} (D : DFA T S)
    [DecidablePred (· ∈ D.accept)] : DecidablePred (· ∈ (complDFA D).accept) := fun s ↦
  inferInstanceAs (Decidable (s ∉ D.accept))

theorem mem_complDFA_accepts {T S : Type} (D : DFA T S) (w : List T) :
    w ∈ (complDFA D).accepts ↔ w ∉ D.accepts := Iff.rfl

/-- Minimal cyclic DFA accepting `{p}*` for a nonempty word `p` (`hp : 0 < p.length`). -/
@[expose] def wordStarNonemptyDFA {T : Type} [DecidableEq T] (p : List T) (hp : 0 < p.length) :
    DFA T (Option (Fin p.length)) where
  start := some ⟨0, hp⟩
  accept := {some ⟨0, hp⟩}
  step
    | none, _ => none
    | some i, a =>
        if a = p[i] then
          if h : i.val + 1 < p.length then some ⟨i.val + 1, h⟩ else some ⟨0, hp⟩
        else none

instance instDecidableMemWordStarNonemptyDFAAccept {T : Type} [DecidableEq T]
    (p : List T) (hp : 0 < p.length) :
    DecidablePred (· ∈ (wordStarNonemptyDFA p hp).accept) := fun s ↦
  decidable_of_iff (s = some ⟨0, hp⟩) (by simp [wordStarNonemptyDFA])

private lemma evalFrom_wordStarNonemptyDFA_none {T : Type} [DecidableEq T]
    (p : List T) (hp : 0 < p.length) (w : List T) :
    (wordStarNonemptyDFA p hp).evalFrom none w = none := by
  induction w with
  | nil => rfl
  | cons a rest ih => simpa [DFA.evalFrom_cons, wordStarNonemptyDFA] using ih

private lemma evalFrom_wordStarNonemptyDFA_eq_start_iff {T : Type} [DecidableEq T]
    (p : List T) (hp : 0 < p.length) (w : List T) :
    ∀ (i : Fin p.length),
      (wordStarNonemptyDFA p hp).evalFrom (some i) w = some ⟨0, hp⟩ ↔
        (i.val = 0 ∧ w = []) ∨ ∃ k : ℕ, w = p.drop i.val ++ wordPow p k := by
  have haux : ∀ n (w : List T) (i : Fin p.length), w.length ≤ n →
      ((wordStarNonemptyDFA p hp).evalFrom (some i) w = some ⟨0, hp⟩ ↔
        (i.val = 0 ∧ w = []) ∨ ∃ k : ℕ, w = p.drop i.val ++ wordPow p k) := by
    intro n
    induction n with
    | zero =>
      intro w i hw
      have hnil : w = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      simp only [DFA.evalFrom_nil, Option.some.injEq, Fin.ext_iff, and_true]
      constructor
      · intro h; left; exact h
      · rintro (h | ⟨k, hEq⟩)
        · exact h
        · have hlen := congrArg List.length hEq
          simp only [List.length_nil, List.length_append, List.length_drop, length_wordPow] at hlen
          omega
    | succ n ih =>
      intro w i hlen
      cases w with
      | nil =>
        simp only [DFA.evalFrom_nil, Option.some.injEq, Fin.ext_iff, and_true]
        constructor
        · intro h; left; exact h
        · rintro (h | ⟨k, hEq⟩)
          · exact h
          · have hl := congrArg List.length hEq
            simp only [List.length_nil, List.length_append, List.length_drop, length_wordPow] at hl
            omega
      | cons a rest =>
        rw [DFA.evalFrom_cons]
        have hdrop : p.drop i.val = p[i] :: p.drop (i.val + 1) :=
          (List.cons_getElem_drop_succ (h := i.isLt)).symm
        by_cases ha : a = p[i]
        · rw [ha]
          by_cases hlt : i.val + 1 < p.length
          · have hstep : (wordStarNonemptyDFA p hp).step (some i) p[i] = some ⟨i.val + 1, hlt⟩ := by
              simp [wordStarNonemptyDFA, hlt]
            rw [hstep, ih rest ⟨i.val + 1, hlt⟩ (by simp at hlen; omega)]
            constructor
            · rintro (⟨h0, _⟩ | ⟨k, rfl⟩)
              · simp at h0
              · right; refine ⟨k, ?_⟩; rw [hdrop, List.cons_append]
            · rintro (⟨_, hnil⟩ | ⟨k, hEq⟩)
              · cases hnil
              · right
                rw [hdrop, List.cons_append, List.cons.injEq] at hEq
                exact ⟨k, hEq.2⟩
          · have hstep : (wordStarNonemptyDFA p hp).step (some i) p[i] = some ⟨0, hp⟩ := by
              simp [wordStarNonemptyDFA, hlt]
            have hdrop1 : p.drop (i.val + 1) = [] := List.drop_eq_nil_of_le (by omega)
            rw [hstep, ih rest ⟨0, hp⟩ (by simp at hlen; omega)]
            constructor
            · rintro (⟨_, rfl⟩ | ⟨k, rfl⟩)
              · right; refine ⟨0, ?_⟩; rw [hdrop, hdrop1]; simp [wordPow]
              · right; refine ⟨k + 1, ?_⟩
                rw [hdrop, hdrop1, List.drop_zero, wordPow_succ]; rfl
            · rintro (⟨_, hnil⟩ | ⟨k, hEq⟩)
              · cases hnil
              · rw [hdrop, hdrop1, List.singleton_append, List.cons.injEq] at hEq
                cases k with
                | zero => left; exact ⟨rfl, by simpa [wordPow] using hEq.2⟩
                | succ k' =>
                  right
                  refine ⟨k', ?_⟩
                  simpa [wordPow_succ] using hEq.2
        · have hstep : (wordStarNonemptyDFA p hp).step (some i) a = none := by
            change (if a = p[i] then _ else none) = none
            exact ite_eq_right ha
          rw [hstep, evalFrom_wordStarNonemptyDFA_none]
          simp only [reduceCtorEq, false_iff, not_or, not_and, not_exists]
          refine ⟨fun _ h ↦ h, fun k hEq ↦ ?_⟩
          rw [hdrop, List.cons_append, List.cons.injEq] at hEq
          exact ha hEq.1
  intro i
  exact haux w.length w i le_rfl

/-- Exact acceptance characterization of `wordStarNonemptyDFA p hp`. -/
theorem mem_wordStarNonemptyDFA_accepts {T : Type} [DecidableEq T] (p : List T) (hp : 0 < p.length)
    (w : List T) :
    w ∈ (wordStarNonemptyDFA p hp).accepts ↔ w ∈ KStar.kstar ({p} : Language T) := by
  rw [DFA.mem_accepts, DFA.eval, mem_kstar_singleton_iff]
  change (wordStarNonemptyDFA p hp).evalFrom (some ⟨0, hp⟩) w = some ⟨0, hp⟩ ↔ _
  rw [evalFrom_wordStarNonemptyDFA_eq_start_iff p hp w ⟨0, hp⟩]
  simp only [true_and, List.drop_zero]
  constructor
  · rintro (rfl | ⟨k, rfl⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨k + 1, (wordPow_succ p k).symm⟩
  · rintro ⟨k, rfl⟩
    cases k with
    | zero => exact Or.inl rfl
    | succ k' => exact Or.inr ⟨k', wordPow_succ p k'⟩

/-- Computable test whether a CFG language lies in `{p}*` for a fixed word `p`. -/
def isSubsetWordStarCFG {T NT : Type} [Fintype NT] [DecidableEq NT] [DecidableEq T]
    (G : FinCFG T NT) (p : List T) : Bool :=
  if hp : 0 < p.length then
    FinCFG.isEmptyCFG (FinCFG.interDFA G (complDFA (wordStarNonemptyDFA p hp)))
  else
    FinCFG.isEmptyCFG (FinCFG.interDFA G (FinCFG.nonemptyDFA T))

/-- Exact soundness and completeness of `isSubsetWordStarCFG`. -/
theorem isSubsetWordStarCFG_eq_true_iff {T NT : Type} [Fintype NT] [DecidableEq NT] [DecidableEq T]
    (G : FinCFG T NT) (p : List T) :
    isSubsetWordStarCFG G p = true ↔ G.toCFG.language ≤ KStar.kstar ({p} : Language T) := by
  unfold isSubsetWordStarCFG
  split_ifs with hp
  · rw [FinCFG.isEmptyCFG_eq_true_iff]
    constructor
    · intro hemp w hw
      by_contra hnot
      have hmem : w ∈ (FinCFG.interDFA G (complDFA (wordStarNonemptyDFA p hp))).toCFG.language := by
        rw [FinCFG.mem_interDFA_language, mem_complDFA_accepts, mem_wordStarNonemptyDFA_accepts]
        exact ⟨hw, hnot⟩
      rw [hemp] at hmem
      exact Language.notMem_zero w hmem
    · intro hsub
      ext w
      simp only [Language.notMem_zero, iff_false]
      rw [FinCFG.mem_interDFA_language, mem_complDFA_accepts, mem_wordStarNonemptyDFA_accepts]
      rintro ⟨hw, hnot⟩
      exact hnot (hsub hw)
  · have hpnil : p = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hpnil
    rw [FinCFG.isEmptyCFG_eq_true_iff]
    constructor
    · intro hemp w hw
      have hwnil : w = [] := by
        by_contra hne
        have hmem : w ∈ (FinCFG.interDFA G (FinCFG.nonemptyDFA T)).toCFG.language := by
          rw [FinCFG.mem_interDFA_language, FinCFG.mem_nonemptyDFA_accepts]
          exact ⟨hw, hne⟩
        rw [hemp] at hmem
        exact Language.notMem_zero w hmem
      subst hwnil
      exact mem_kstar_singleton_iff.2 ⟨0, rfl⟩
    · intro hsub
      ext w
      simp only [Language.notMem_zero, iff_false]
      rw [FinCFG.mem_interDFA_language, FinCFG.mem_nonemptyDFA_accepts]
      rintro ⟨hw, hne⟩
      rcases mem_kstar_singleton_iff.1 (hsub hw) with ⟨k, rfl⟩
      exact hne (by simp)

/-- Computable test deciding whether `∃ p, L(G) ≤ p*`, returning `some p` when true. -/
def findCyclicRoot {T NT : Type} [Fintype NT] [DecidableEq NT] [LinearOrder T]
    (G : FinCFG T NT) : Option (List T) :=
  match FinCFG.findNonemptyWordCFG G with
  | none => some []
  | some w₀ =>
      let p := primitiveRoot w₀
      if isSubsetWordStarCFG G p then some p else none

theorem findCyclicRoot_sound {T NT : Type} [Fintype NT] [DecidableEq NT] [LinearOrder T]
    (G : FinCFG T NT) {p : List T} (h : findCyclicRoot G = some p) :
    G.toCFG.language ≤ KStar.kstar ({p} : Language T) := by
  unfold findCyclicRoot at h
  cases hne : FinCFG.findNonemptyWordCFG G with
  | none =>
    simp only [hne, Option.some.injEq] at h
    subst h
    intro w hw
    have hnil := (FinCFG.findNonemptyWordCFG_eq_none_iff G).1 hne w hw
    subst hnil
    exact mem_kstar_singleton_iff.2 ⟨0, rfl⟩
  | some w₀ =>
    simp only [hne] at h
    split_ifs at h with hsub
    · simp only [Option.some.injEq] at h
      subst h
      exact (isSubsetWordStarCFG_eq_true_iff G _).1 hsub

/-- If `findCyclicRoot G = none`, then `L(G)` contains two non-commuting words `w₀, w₁`. -/
theorem findCyclicRoot_none_exists_noncomm {T NT : Type} [Fintype NT] [DecidableEq NT]
    [LinearOrder T] (G : FinCFG T NT) (h : findCyclicRoot G = none) :
    ∃ w₀ w₁ : List T, w₀ ∈ G.toCFG.language ∧ w₁ ∈ G.toCFG.language ∧ w₀ ++ w₁ ≠ w₁ ++ w₀ := by
  unfold findCyclicRoot at h
  cases hne : FinCFG.findNonemptyWordCFG G with
  | none => simp [hne] at h
  | some w₀ =>
    simp only [hne] at h
    by_cases hsub : isSubsetWordStarCFG G (primitiveRoot w₀) = true
    · simp [hsub] at h
    · rcases FinCFG.findNonemptyWordCFG_sound G hne with ⟨hw₀_mem, hw₀_ne⟩
      have hnot_sub : ¬ G.toCFG.language ≤ KStar.kstar ({primitiveRoot w₀} : Language T) := by
        intro hle
        exact hsub ((isSubsetWordStarCFG_eq_true_iff G _).2 hle)
      have hex : ∃ w₁, w₁ ∈ G.toCFG.language ∧
          w₁ ∉ KStar.kstar ({primitiveRoot w₀} : Language T) := by
        by_contra hall
        push Not at hall
        exact hnot_sub fun x hx ↦ hall x hx
      rcases hex with ⟨w₁, hw₁_mem, hw₁_not⟩
      refine ⟨w₀, w₁, hw₀_mem, hw₁_mem, fun hcomm ↦ ?_⟩
      exact hw₁_not (comm_primitiveRoot_mem_kstar hw₀_ne hcomm)

/-! ### DFA for `letterBoundedLang as` and strict letter-boundedness decidability -/

/-- Find the smallest index `j ≥ i` with `as[j] = a`, if any exists. -/
def nextLetterIdx {T : Type} [DecidableEq T] (as : List T) (i : Fin (as.length + 1)) (a : T) :
    Option (Fin (as.length + 1)) :=
  ((List.finRange as.length).find? fun j ↦ decide (i.val ≤ j.val ∧ as.get j = a)).map Fin.castSucc

/-- Computable DFA accepting `letterBoundedLang as = a₁* ⋯ aₘ*`. -/
@[expose] def letterBoundedDFA {T : Type} [DecidableEq T] (as : List T) :
    DFA T (Option (Fin (as.length + 1))) where
  start := some ⟨0, Nat.zero_lt_succ _⟩
  accept := {s | s.isSome}
  step
    | none, _ => none
    | some i, a => nextLetterIdx as i a

instance instDecidableMemLetterBoundedDFAAccept {T : Type} [DecidableEq T] (as : List T) :
    DecidablePred (· ∈ (letterBoundedDFA as).accept) := fun s ↦
  decidable_of_iff (s.isSome = true) (by simp [letterBoundedDFA])

private lemma evalFrom_letterBoundedDFA_none {T : Type} [DecidableEq T] (as : List T) (w : List T) :
    (letterBoundedDFA as).evalFrom none w = none := by
  induction w with
  | nil => rfl
  | cons a rest ih => simpa [DFA.evalFrom_cons, letterBoundedDFA] using ih

private lemma evalFrom_letterBoundedDFA_mono {T : Type} [DecidableEq T] (as : List T) :
    ∀ (w : List T) (i₁ i₂ : Fin (as.length + 1)), i₁.val ≤ i₂.val →
      ((letterBoundedDFA as).evalFrom (some i₂) w).isSome →
      ((letterBoundedDFA as).evalFrom (some i₁) w).isSome := by
  intro w
  induction w with
  | nil => intro _ _ _ _; rfl
  | cons a rest ih =>
    intro i₁ i₂ hle h2
    rw [DFA.evalFrom_cons] at h2 ⊢
    change ((letterBoundedDFA as).evalFrom (nextLetterIdx as i₂ a) rest).isSome at h2
    change ((letterBoundedDFA as).evalFrom (nextLetterIdx as i₁ a) rest).isSome
    cases hn₂ : nextLetterIdx as i₂ a with
    | none =>
      rw [hn₂, evalFrom_letterBoundedDFA_none] at h2
      simp at h2
    | some j₂ =>
      rw [hn₂] at h2
      unfold nextLetterIdx at hn₂
      rcases Option.map_eq_some_iff.1 hn₂ with ⟨k₂, hk₂, rfl⟩
      have hk₂_pred := List.find?_some hk₂
      simp only [decide_eq_true_eq] at hk₂_pred
      have hsome₁ : ((List.finRange as.length).find? fun j ↦
          decide (i₁.val ≤ j.val ∧ as.get j = a)).isSome :=
        List.find?_isSome.2 ⟨k₂, List.mem_finRange k₂,
          decide_eq_true ⟨le_trans hle hk₂_pred.1, hk₂_pred.2⟩⟩
      rcases Option.isSome_iff_exists.1 hsome₁ with ⟨k₁, hk₁⟩
      have hk₁_le : k₁.val ≤ k₂.val := by
        rcases List.find?_eq_some_iff_getElem.1 hk₁ with ⟨_, idx₁, hidx₁, hget₁, hmin₁⟩
        have hidx₁_eq : idx₁ = k₁.val := by
          simpa using congrArg Fin.val hget₁
        by_contra hgt
        have hfalse := hmin₁ k₂.val (by omega)
        have hget₂ : (List.finRange as.length)[k₂.val]'(by simp) = k₂ := by simp
        rw [hget₂] at hfalse
        have htrue : decide (i₁.val ≤ k₂.val ∧ as.get k₂ = a) = true :=
          decide_eq_true ⟨le_trans hle hk₂_pred.1, hk₂_pred.2⟩
        rw [htrue] at hfalse
        cases hfalse
      have hn₁ : nextLetterIdx as i₁ a = some k₁.castSucc := by
        unfold nextLetterIdx
        rw [hk₁]
        rfl
      rw [hn₁]
      exact ih k₁.castSucc k₂.castSucc hk₁_le h2

private lemma evalFrom_letterBoundedDFA_iff {T : Type} [DecidableEq T] (as : List T) (w : List T)
    (i : Fin (as.length + 1)) :
    ((letterBoundedDFA as).evalFrom (some i) w).isSome ↔ w ∈ letterBoundedLang (as.drop i.val) := by
  induction w generalizing i with
  | nil =>
    simp only [DFA.evalFrom_nil, Option.isSome_some, true_iff]
    exact nil_mem_wordBoundedLang _
  | cons a rest ih =>
    rw [DFA.evalFrom_cons]
    change ((letterBoundedDFA as).evalFrom (nextLetterIdx as i a) rest).isSome ↔ _
    constructor
    · intro h
      cases hn : nextLetterIdx as i a with
      | none =>
        rw [hn, evalFrom_letterBoundedDFA_none] at h
        simp at h
      | some j =>
        rw [hn] at h
        unfold nextLetterIdx at hn
        rcases Option.map_eq_some_iff.1 hn with ⟨k, hk, rfl⟩
        have hk_pred := List.find?_some hk
        simp only [decide_eq_true_eq] at hk_pred
        have hrest : rest ∈ letterBoundedLang (as.drop k.val) := (ih k.castSucc).1 h
        have hsplit : as.drop i.val = (as.drop i.val).take (k.val - i.val) ++ as.drop k.val := by
          have htd := (List.take_append_drop (k.val - i.val) (as.drop i.val)).symm
          rwa [List.drop_drop, Nat.add_sub_cancel' hk_pred.1] at htd
        have hdropk : as.drop k.val = a :: as.drop (k.val + 1) := by
          have h1 := (List.cons_getElem_drop_succ (l := as) (n := k.val) (h := k.isLt)).symm
          rwa [show as[k.val] = a from hk_pred.2] at h1
        rw [hsplit]
        change a :: rest ∈ letterBoundedLang _
        rw [letterBoundedLang_eq_wordBoundedLang, List.map_append]
        refine wordBoundedLang_le_append_right _ _ ?_
        change a :: rest ∈ letterBoundedLang (as.drop k.val)
        rw [hdropk] at hrest ⊢
        change a :: rest ∈ KStar.kstar ({[a]} : Language T) *
          letterBoundedLang (as.drop (k.val + 1))
        change rest ∈ KStar.kstar ({[a]} : Language T) *
          letterBoundedLang (as.drop (k.val + 1)) at hrest
        rw [Language.mem_mul] at hrest ⊢
        rcases hrest with ⟨u, hu, v, hv, rfl⟩
        rcases mem_kstar_singleton_iff.1 hu with ⟨c, rfl⟩
        refine ⟨wordPow [a] (c + 1), mem_kstar_singleton_iff.2 ⟨c + 1, rfl⟩, v, hv, ?_⟩
        rw [wordPow_succ]; rfl
    · intro hmem
      rw [mem_letterBoundedLang_iff] at hmem
      rcases hmem with ⟨e, he⟩
      have hex : ∃ idx : Fin (as.drop i.val).length, 0 < e idx ∧
          (∀ idx' : Fin (as.drop i.val).length, idx'.val < idx.val → e idx' = 0) ∧
          (as.drop i.val).get idx = a ∧
          rest ∈ letterBoundedLang (as.drop (i.val + idx.val)) := by
        have haux : ∀ (bs : List T) (e : Fin bs.length → ℕ),
            a :: rest = letterWord bs e →
            ∃ idx : Fin bs.length, 0 < e idx ∧
              (∀ idx' : Fin bs.length, idx'.val < idx.val → e idx' = 0) ∧
              bs.get idx = a ∧ rest ∈ letterBoundedLang (bs.drop idx.val) := by
          intro bs
          induction bs with
          | nil => intro e hEq; rw [letterWord_nil] at hEq; cases hEq
          | cons b bs ihbs =>
            intro e hEq
            rw [letterWord_cons] at hEq
            cases he0 : e 0 with
            | zero =>
              simp only [he0, List.replicate_zero, List.nil_append] at hEq
              rcases ihbs (fun j ↦ e j.succ) hEq with ⟨idx, hpos, hzero, hget, hrest⟩
              refine ⟨idx.succ, hpos, ?_, hget, hrest⟩
              intro idx' hlt
              cases idx' using Fin.cases with
              | zero => exact he0
              | succ j => exact hzero j (by simpa using hlt)
            | succ c =>
              simp only [he0, List.replicate_succ, List.cons_append, List.cons.injEq] at hEq
              refine ⟨0, by omega, fun idx' hlt ↦ by simp at hlt, hEq.1.symm, ?_⟩
              change rest ∈ letterBoundedLang ((b :: bs).drop 0)
              rw [List.drop_zero, mem_letterBoundedLang_iff]
              refine ⟨Fin.cons c (fun j ↦ e j.succ), ?_⟩
              rw [letterWord_cons]
              simpa using hEq.2
        rcases haux (as.drop i.val) e he with ⟨idx, hpos, hzero, hget, hrest⟩
        refine ⟨idx, hpos, hzero, hget, ?_⟩
        simpa [List.drop_drop] using hrest
      rcases hex with ⟨idx, _, _, hget, hrest⟩
      have hk_lt : i.val + idx.val < as.length := by
        have h1 := idx.isLt
        simp only [List.length_drop] at h1
        omega
      let k : Fin as.length := ⟨i.val + idx.val, hk_lt⟩
      have hk_eq : as.get k = a := by
        simpa [k, List.get_eq_getElem] using hget
      have hsome : ((List.finRange as.length).find? fun j ↦
          decide (i.val ≤ j.val ∧ as.get j = a)).isSome :=
        List.find?_isSome.2 ⟨k, List.mem_finRange k, decide_eq_true ⟨by simp [k], hk_eq⟩⟩
      rcases Option.isSome_iff_exists.1 hsome with ⟨k₀, hk₀⟩
      have hk₀_le : k₀.val ≤ k.val := by
        rcases List.find?_eq_some_iff_getElem.1 hk₀ with ⟨_, idx₀, hidx₀, hget₀, hmin₀⟩
        have hidx₀_eq : idx₀ = k₀.val := by
          simpa using congrArg Fin.val hget₀
        by_contra hgt
        have hfalse := hmin₀ k.val (by omega)
        have hgetk : (List.finRange as.length)[k.val]'(by simp) = k := by simp
        rw [hgetk] at hfalse
        have htrue : decide (i.val ≤ k.val ∧ as.get k = a) = true :=
          decide_eq_true ⟨by simp [k], hk_eq⟩
        rw [htrue] at hfalse
        cases hfalse
      have hn : nextLetterIdx as i a = some k₀.castSucc := by
        unfold nextLetterIdx
        rw [hk₀]
        rfl
      rw [hn]
      exact evalFrom_letterBoundedDFA_mono as rest k₀.castSucc k.castSucc hk₀_le
        ((ih k.castSucc).2 hrest)

/-- Exact acceptance characterization of `letterBoundedDFA as`. -/
theorem mem_letterBoundedDFA_accepts {T : Type} [DecidableEq T] (as : List T) (w : List T) :
    w ∈ (letterBoundedDFA as).accepts ↔ w ∈ letterBoundedLang as := by
  rw [DFA.mem_accepts, DFA.eval]
  change ((letterBoundedDFA as).evalFrom (some ⟨0, Nat.zero_lt_succ _⟩) w).isSome ↔ _
  simpa using evalFrom_letterBoundedDFA_iff as w ⟨0, Nat.zero_lt_succ _⟩

/-- Computable test checking whether `L(G) ≤ letterBoundedLang as`. -/
def isSubsetLetterBoundedCFG {T NT : Type} [Fintype NT] [DecidableEq NT] [DecidableEq T]
    (G : FinCFG T NT) (as : List T) : Bool :=
  FinCFG.isEmptyCFG (FinCFG.interDFA G (complDFA (letterBoundedDFA as)))

theorem isSubsetLetterBoundedCFG_eq_true_iff {T NT : Type} [Fintype NT] [DecidableEq NT]
    [DecidableEq T] (G : FinCFG T NT) (as : List T) :
    isSubsetLetterBoundedCFG G as = true ↔ G.toCFG.language ≤ letterBoundedLang as := by
  unfold isSubsetLetterBoundedCFG
  rw [FinCFG.isEmptyCFG_eq_true_iff]
  constructor
  · intro hemp w hw
    by_contra hnot
    have hmem : w ∈ (FinCFG.interDFA G (complDFA (letterBoundedDFA as))).toCFG.language := by
      rw [FinCFG.mem_interDFA_language, mem_complDFA_accepts, mem_letterBoundedDFA_accepts]
      exact ⟨hw, hnot⟩
    rw [hemp] at hmem
    exact Language.notMem_zero w hmem
  · intro hsub
    ext w
    simp only [Language.notMem_zero, iff_false]
    rw [FinCFG.mem_interDFA_language, mem_complDFA_accepts, mem_letterBoundedDFA_accepts]
    rintro ⟨hw, hnot⟩
    exact hnot (hsub hw)

/-- Computable canonical listing of a finite ordered alphabet `α` via `Finset.sort`. -/
def sortedAlphabet (α : Type) [Fintype α] [LinearOrder α] : List α :=
  (Finset.univ : Finset α).sort (· ≤ ·)

theorem sortedAlphabet_length (α : Type) [Fintype α] [LinearOrder α] :
    (sortedAlphabet α).length = Fintype.card α := by
  simp [sortedAlphabet]

theorem sortedAlphabet_nodup (α : Type) [Fintype α] [LinearOrder α] :
    (sortedAlphabet α).Nodup :=
  Finset.sort_nodup _ _

theorem mem_sortedAlphabet (α : Type) [Fintype α] [LinearOrder α] (a : α) :
    a ∈ sortedAlphabet α := by
  simp [sortedAlphabet]

/-- Computable decision procedure for strict letter-boundedness of a CFG over a finite ordered
alphabet `α`. -/
def decideStrictlyLetterBoundedCFG {α NT : Type} [Fintype α] [LinearOrder α]
    [Fintype NT] [DecidableEq NT] (G : FinCFG α NT) : Bool :=
  let base := sortedAlphabet α
  decide (∃ σ : Equiv.Perm (Fin base.length),
    isSubsetLetterBoundedCFG G (List.ofFn fun i ↦ base.get (σ i)) = true)

/-- Soundness and completeness of `decideStrictlyLetterBoundedCFG`. -/
theorem decideStrictlyLetterBoundedCFG_eq_true_iff {α NT : Type} [Fintype α] [LinearOrder α]
    [Fintype NT] [DecidableEq NT] (G : FinCFG α NT) :
    decideStrictlyLetterBoundedCFG G = true ↔ IsStrictlyLetterBounded G.toCFG.language := by
  unfold decideStrictlyLetterBoundedCFG
  dsimp only
  simp only [decide_eq_true_eq, isSubsetLetterBoundedCFG_eq_true_iff]
  rw [isStrictlyLetterBounded_iff_exists_perm]
  let base := sortedAlphabet α
  constructor
  · rintro ⟨σ, hsub⟩
    refine ⟨List.ofFn fun i ↦ base.get (σ i), ?_, ?_, hsub⟩
    · rw [List.nodup_ofFn]
      exact (List.nodup_iff_injective_get.1 (sortedAlphabet_nodup α)).comp σ.injective
    · intro a
      rcases List.mem_iff_get.1 (mem_sortedAlphabet α a) with ⟨j, rfl⟩
      rw [List.mem_ofFn]
      exact ⟨σ.symm j, by simp [base]⟩
  · rintro ⟨as, hnodup, hall, hsub⟩
    have hlen : as.length = base.length := by
      have h1 : as.toFinset = Finset.univ := by
        ext a; simp [hall a]
      have h2 : as.length = Fintype.card α := by
        rw [← List.toFinset_card_of_nodup hnodup, h1, Finset.card_univ]
      rw [h2, sortedAlphabet_length]
    have hbij : Function.Bijective (fun i : Fin base.length ↦ base.get i) := by
      refine ⟨List.nodup_iff_injective_get.1 (sortedAlphabet_nodup α), fun a ↦ ?_⟩
      exact List.mem_iff_get.1 (mem_sortedAlphabet α a)
    let eBase : Fin base.length ≃ α := Equiv.ofBijective _ hbij
    have hbijAs : Function.Bijective (fun i : Fin base.length ↦ as.get (i.cast hlen.symm)) := by
      refine ⟨fun i j hij ↦ Fin.ext ?_, fun a ↦ ?_⟩
      · have := List.nodup_iff_injective_get.1 hnodup hij
        simpa using congrArg Fin.val this
      · rcases List.mem_iff_get.1 (hall a) with ⟨j, rfl⟩
        exact ⟨j.cast hlen, by simp⟩
    let eAs : Fin base.length ≃ α := Equiv.ofBijective _ hbijAs
    let σ : Equiv.Perm (Fin base.length) := eAs.trans eBase.symm
    refine ⟨σ, ?_⟩
    have hlist : (List.ofFn fun i ↦ base.get (σ i)) = as := by
      refine List.ext_get (by simp [hlen]) fun i hi₁ hi₂ ↦ ?_
      rw [List.get_ofFn]
      change eBase (eBase.symm (eAs ⟨i, by omega⟩)) = as.get ⟨i, hi₂⟩
      rw [Equiv.apply_symm_apply]
      rfl
    rwa [hlist]

end Papers.arxiv_2608_24259
