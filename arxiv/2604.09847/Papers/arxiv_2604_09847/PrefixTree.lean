module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fred Sun, Anton Borissov, "A
   Logarithmic-Depth Quantum Multiplier", arXiv:2604.09847, https://arxiv.org/abs/2604.09847.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2604_09847.Circuits
public import Mathlib.Data.Nat.Log
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Draper Carry-Lookahead Prefix Tree (`draperPrefixCircuit`)

This module formalizes the parallel Draper `P`/`G`/`C`/`P⁻¹` prefix-carry tree
(`draperPrefixCircuit`) used by both `qclaCircuit` (`QCLA.lean`) and `carryPropCircuit`
(`ModifiedAdder.lean`), together with its ancilla-count, depth, and Toffoli-count bounds and
wire-disjoint 4-phase commutation reduction.

## Main definitions

* `Papers.arxiv_2604_09847.pLevelCount`, `Papers.arxiv_2604_09847.pLevelOffset`,
  `Papers.arxiv_2604_09847.draperAncCount`: `P`-tree ancilla indexing and count.
* `Papers.arxiv_2604_09847.pRound`, `Papers.arxiv_2604_09847.gRound`,
  `Papers.arxiv_2604_09847.cRound`: parallel `P`, `G`, and `C` Toffoli layers.
* `Papers.arxiv_2604_09847.draperPrefixCircuit`: parallel `P`/`G`/`C`/`P⁻¹` prefix-carry tree.

## Main results

* `Papers.arxiv_2604_09847.draperPrefixCircuit_valid`: validity on `W` qubits.
* `Papers.arxiv_2604_09847.draperPrefixCircuit_depth_le`: depth `≤ 2 * Nat.log 2 q + 2`.
* `Papers.arxiv_2604_09847.draperPrefixCircuit_toffoliCount_le`: Toffoli count
  `≤ 4 * q - 3 * Nat.log 2 q - 4` for `q ≥ 2`.
* `Papers.arxiv_2604_09847.exec_draper_eq_four_phase`: wire-disjoint commutation reduction to
  the sequential 4-phase schedule `P → G → C → P⁻¹`.
-/

public section

namespace Papers.arxiv_2604_09847

open Cslib.Quantum

private theorem getD_eq {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

/-! ### Draper `P`-tree layout and round builders -/

/-- Number of internal `P`-tree nodes at level `t ≥ 1` for prefix size `q`. -/
def pLevelCount (q t : ℕ) : ℕ := q / 2 ^ t - 1

theorem pLevelCount_eq (q t : ℕ) : pLevelCount q t = q / 2 ^ t - 1 := by rfl

/-- Starting index in the `P`-tree ancilla register for level `t ≥ 1`. -/
def pLevelOffset (q t : ℕ) : ℕ :=
  ((List.range (t - 1)).map fun i => pLevelCount q (i + 1)).sum

/-- Total number of `P`-tree ancilla qubits required by `draperPrefixCircuit` of size `q`. -/
def draperAncCount (q : ℕ) : ℕ := pLevelOffset q (Nat.log 2 q)

theorem pLevelOffset_one (q : ℕ) : pLevelOffset q 1 = 0 := by
  simp [pLevelOffset]

theorem pLevelOffset_succ {q t : ℕ} (ht : 1 ≤ t) :
    pLevelOffset q (t + 1) = pLevelOffset q t + pLevelCount q t := by
  have h1 : t + 1 - 1 = (t - 1) + 1 := by omega
  have h2 : (t - 1) + 1 = t := by omega
  rw [pLevelOffset, pLevelOffset, h1, List.range_succ, List.map_append, List.map_singleton,
    List.sum_append, List.sum_singleton, h2]

theorem pLevelOffset_mono {q t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    pLevelOffset q t₁ ≤ pLevelOffset q t₂ := by
  have hsub : t₁ - 1 ≤ t₂ - 1 := Nat.sub_le_sub_right h 1
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hsub
  simp only [pLevelOffset, hd, List.range_add, List.map_append, List.sum_append]
  omega

/-- Wire index for propagate node `(t, k)`: level `0` lives in `P0[k]`, and levels `t ≥ 1`
live in `anc[pLevelOffset q t + (k - 1)]`. -/
def pWire (q : ℕ) (P0 anc : List ℕ) (t k : ℕ) : ℕ :=
  if t = 0 then P0.getD k 0 else anc.getD (pLevelOffset q t + (k - 1)) 0

@[simp] theorem pWire_zero (q : ℕ) (P0 anc : List ℕ) (k : ℕ) :
    pWire q P0 anc 0 k = P0.getD k 0 := by rfl

/-- Single `P`-round at level `t ≥ 1`: computes `P[t, m] ^= P[t - 1, 2m] ∧ P[t - 1, 2m + 1]`. -/
def pRound (q : ℕ) (P0 anc : List ℕ) (t : ℕ) : RevLayer :=
  (List.range' 1 (pLevelCount q t)).map fun m =>
    RevGate.toffoli (pWire q P0 anc (t - 1) (2 * m))
      (pWire q P0 anc (t - 1) (2 * m + 1))
      (pWire q P0 anc t m)

theorem mem_pRound_iff {q t : ℕ} {P0 anc : List ℕ} {g : RevGate} :
    g ∈ pRound q P0 anc t ↔ ∃ m, 1 ≤ m ∧ m < 1 + pLevelCount q t ∧
      g = RevGate.toffoli (pWire q P0 anc (t - 1) (2 * m))
        (pWire q P0 anc (t - 1) (2 * m + 1)) (pWire q P0 anc t m) := by
  simp only [pRound, List.mem_map, List.mem_range'_1]
  exact ⟨fun ⟨m, ⟨h1, h2⟩, hg⟩ => ⟨m, h1, h2, hg.symm⟩,
    fun ⟨m, h1, h2, hg⟩ => ⟨m, ⟨h1, h2⟩, hg.symm⟩⟩

/-- Single `G`-round at level `s ≥ 1`: merges adjacent blocks of width `2 ^ (s - 1)` into
`Z[(2m + 2) * 2 ^ (s - 1)]`. -/
def gRound (q : ℕ) (P0 Z anc : List ℕ) (s : ℕ) : RevLayer :=
  (List.range (q / 2 ^ s)).map fun m =>
    RevGate.toffoli (Z.getD ((2 * m + 1) * 2 ^ (s - 1)) 0)
      (pWire q P0 anc (s - 1) (2 * m + 1))
      (Z.getD ((2 * m + 2) * 2 ^ (s - 1)) 0)

theorem mem_gRound_iff {q s : ℕ} {P0 Z anc : List ℕ} {g : RevGate} :
    g ∈ gRound q P0 Z anc s ↔ ∃ m, m < q / 2 ^ s ∧
      g = RevGate.toffoli (Z.getD ((2 * m + 1) * 2 ^ (s - 1)) 0)
        (pWire q P0 anc (s - 1) (2 * m + 1)) (Z.getD ((2 * m + 2) * 2 ^ (s - 1)) 0) := by
  simp only [gRound, List.mem_map, List.mem_range]
  exact ⟨fun ⟨m, h, hg⟩ => ⟨m, h, hg.symm⟩, fun ⟨m, h, hg⟩ => ⟨m, h, hg.symm⟩⟩

/-- Single `C`-round at level `t ≥ 1`: propagates prefix carries into odd blocks
`Z[(2m + 1) * 2 ^ (t - 1)]` (`m ≥ 1`). -/
def cRound (q : ℕ) (P0 Z anc : List ℕ) (t : ℕ) : RevLayer :=
  (List.range' 1 ((q / 2 ^ (t - 1) - 1) / 2)).map fun m =>
    RevGate.toffoli (Z.getD (2 * m * 2 ^ (t - 1)) 0)
      (pWire q P0 anc (t - 1) (2 * m))
      (Z.getD ((2 * m + 1) * 2 ^ (t - 1)) 0)

theorem mem_cRound_iff {q t : ℕ} {P0 Z anc : List ℕ} {g : RevGate} :
    g ∈ cRound q P0 Z anc t ↔ ∃ m, 1 ≤ m ∧ m < 1 + (q / 2 ^ (t - 1) - 1) / 2 ∧
      g = RevGate.toffoli (Z.getD (2 * m * 2 ^ (t - 1)) 0)
        (pWire q P0 anc (t - 1) (2 * m)) (Z.getD ((2 * m + 1) * 2 ^ (t - 1)) 0) := by
  simp only [cRound, List.mem_map, List.mem_range'_1]
  exact ⟨fun ⟨m, ⟨h1, h2⟩, hg⟩ => ⟨m, h1, h2, hg.symm⟩,
    fun ⟨m, h1, h2, hg⟩ => ⟨m, ⟨h1, h2⟩, hg.symm⟩⟩

/-- Parallel Draper prefix-carry circuit of size `q` on propagate register `P0`, generate/carry
register `Z` (`Z[1..q]`), and `P`-tree ancillas `anc`. Interleaves `P`/`G` forward rounds and
`C`/`P⁻¹` backward rounds on disjoint wire levels for depth `≤ 2 * Nat.log 2 q + 2`. -/
def draperPrefixCircuit (q : ℕ) (P0 Z anc : List ℕ) : LayeredCircuit :=
  let L := Nat.log 2 q
  if L = 0 then []
  else if L = 1 then
    if 3 ≤ q then [gRound q P0 Z anc 1, cRound q P0 Z anc 1]
    else [gRound q P0 Z anc 1]
  else
    let cMax := if 3 * 2 ^ (L - 1) ≤ q then L else L - 1
    let fwdPG := (List.range (L - 2)).map fun i =>
      pRound q P0 anc (i + 2) ++ gRound q P0 Z anc (i + 1)
    let bwdCP := ((List.range cMax).reverse).map fun i =>
      let r := i + 1
      cRound q P0 Z anc r ++ if r + 1 ≤ L - 1 then pRound q P0 anc (r + 1) else []
    [pRound q P0 anc 1] ++ fwdPG ++ [gRound q P0 Z anc (L - 1), gRound q P0 Z anc L] ++
      bwdCP ++ [pRound q P0 anc 1]

/-! ### Arithmetic bounds for `draperAncCount` and Draper gate/depth counts -/

private theorem sum_div_two_pow_le (q K : ℕ) :
    ((List.range K).map fun i => q / 2 ^ (i + 1)).sum ≤ q - 1 := by
  induction K generalizing q with
  | zero => simp
  | succ K ih =>
    cases q with
    | zero =>
      simp only [Nat.zero_div, Nat.zero_sub, Nat.le_zero]
      exact List.sum_eq_zero fun x hx => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; rfl
    | succ q =>
      have hshift :
          ((List.range (K + 1)).map fun i => (q + 1) / 2 ^ (i + 1)).sum =
          (q + 1) / 2 + ((List.range K).map fun i => ((q + 1) / 2) / 2 ^ (i + 1)).sum := by
        rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
        congr 1
        refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
        simp only [Function.comp_apply, Nat.div_div_eq_div_mul, pow_succ']
      rw [hshift]
      have hih := ih ((q + 1) / 2)
      omega

private theorem sum_pLevelCount_add (q L : ℕ) (hL : 1 ≤ L) (hpow : 2 ^ L ≤ q) :
    ((List.range (L - 1)).map fun i => pLevelCount q (i + 1)).sum + (L - 1) =
      ((List.range (L - 1)).map fun i => q / 2 ^ (i + 1)).sum := by
  have hge : ∀ i ∈ List.range (L - 1), 1 ≤ q / 2 ^ (i + 1) := by
    intro i hi
    have hilt : i < L - 1 := List.mem_range.mp hi
    have hle : 2 ^ (i + 1) ≤ q :=
      le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hpow
    exact Nat.div_pos hle (Nat.two_pow_pos _)
  have hgen : ∀ (ks : List ℕ), (∀ i ∈ ks, 1 ≤ q / 2 ^ (i + 1)) →
      (ks.map fun i => pLevelCount q (i + 1)).sum + ks.length =
      (ks.map fun i => q / 2 ^ (i + 1)).sum := by
    intro ks hks
    induction ks with
    | nil => simp
    | cons k ks ih =>
      have hk := hks k (List.mem_cons_self ..)
      have hks' := ih fun i hi => hks i (List.mem_cons_of_mem _ hi)
      simp only [List.map_cons, List.sum_cons, List.length_cons, pLevelCount] at hks' ⊢
      omega
  simpa using hgen (List.range (L - 1)) hge

/-- Upper bound on `P`-tree ancillas: `draperAncCount q ≤ q - Nat.log 2 q - 1` for `q ≥ 2`,
and `0` for `q ≤ 3`. -/
theorem draperAncCount_le_sub (q : ℕ) (hq : 2 ≤ q) :
    draperAncCount q ≤ q - Nat.log 2 q - 1 := by
  set L := Nat.log 2 q
  have hL : 1 ≤ L := Nat.le_log_of_pow_le (by omega) (by simpa using hq)
  have hpow : 2 ^ L ≤ q := Nat.pow_log_le_self 2 (by omega)
  have hdivL : 1 ≤ q / 2 ^ L := Nat.div_pos hpow (Nat.two_pow_pos L)
  have hfull : ((List.range L).map fun i => q / 2 ^ (i + 1)).sum ≤ q - 1 :=
    sum_div_two_pow_le q L
  have hsplit : ((List.range L).map fun i => q / 2 ^ (i + 1)).sum =
      ((List.range (L - 1)).map fun i => q / 2 ^ (i + 1)).sum + q / 2 ^ L := by
    have hL' : L = (L - 1) + 1 := by omega
    conv_lhs => rw [hL', List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, ← hL']
  have hsum := sum_pLevelCount_add q L hL hpow
  change pLevelOffset q L ≤ q - L - 1
  simp only [pLevelOffset]
  omega

/-- Coarse ancilla bound: `draperAncCount q ≤ q - 1` for all `q`. -/
theorem draperAncCount_le (q : ℕ) : draperAncCount q ≤ q - 1 := by
  by_cases hq : 2 ≤ q
  · have := draperAncCount_le_sub q hq; omega
  · have hL : Nat.log 2 q = 0 := by
      cases q with
      | zero => simp
      | succ q =>
        have : q = 0 := by omega
        subst this; simp
    simp [draperAncCount, hL, pLevelOffset]

theorem draperAncCount_mono {q₁ q₂ : ℕ} (h : q₁ ≤ q₂) :
    draperAncCount q₁ ≤ draperAncCount q₂ := by
  have hL : Nat.log 2 q₁ ≤ Nat.log 2 q₂ := Nat.log_mono_right h
  have h1 : pLevelOffset q₁ (Nat.log 2 q₁) ≤ pLevelOffset q₂ (Nat.log 2 q₁) := by
    simp only [pLevelOffset]
    generalize List.range (Nat.log 2 q₁ - 1) = ks
    induction ks with
    | nil => simp
    | cons k ks ih =>
      simp only [List.map_cons, List.sum_cons, pLevelCount] at ih ⊢
      have hd : q₁ / 2 ^ (k + 1) ≤ q₂ / 2 ^ (k + 1) := Nat.div_le_div_right h
      omega
  exact le_trans h1 (pLevelOffset_mono hL)

/-! ### Wire-containment, validity, and resource bounds of `draperPrefixCircuit` -/

private theorem pWire_anc_lt {q t k : ℕ} (ht1 : 1 ≤ t) (htL : t < Nat.log 2 q)
    (hk1 : 1 ≤ k) (hk2 : k ≤ pLevelCount q t) :
    pLevelOffset q t + (k - 1) < draperAncCount q := by
  have hstep : pLevelOffset q t + (k - 1) < pLevelOffset q (t + 1) := by
    rw [pLevelOffset_succ ht1]; omega
  exact lt_of_lt_of_le hstep (pLevelOffset_mono htL)

private theorem pWire_anc_inj {q t₁ t₂ k₁ k₂ : ℕ}
    (ht1 : 1 ≤ t₁) (hk1 : 1 ≤ k₁) (hk1' : k₁ ≤ pLevelCount q t₁)
    (ht2 : 1 ≤ t₂) (hk2 : 1 ≤ k₂) (hk2' : k₂ ≤ pLevelCount q t₂)
    (heq : pLevelOffset q t₁ + (k₁ - 1) = pLevelOffset q t₂ + (k₂ - 1)) :
    t₁ = t₂ ∧ k₁ = k₂ := by
  by_cases hlt : t₁ < t₂
  · have h1 : pLevelOffset q t₁ + (k₁ - 1) < pLevelOffset q (t₁ + 1) := by
      rw [pLevelOffset_succ ht1]; omega
    have h2 : pLevelOffset q (t₁ + 1) ≤ pLevelOffset q t₂ := pLevelOffset_mono hlt
    omega
  · by_cases hgt : t₂ < t₁
    · have h1 : pLevelOffset q t₂ + (k₂ - 1) < pLevelOffset q (t₂ + 1) := by
        rw [pLevelOffset_succ ht2]; omega
      have h2 : pLevelOffset q (t₂ + 1) ≤ pLevelOffset q t₁ := pLevelOffset_mono hgt
      omega
    · have ht : t₁ = t₂ := by omega
      subst ht; omega

theorem pWire_mem {q : ℕ} {P0 anc : List ℕ} {t k : ℕ}
    (hP0 : q ≤ P0.length) (hanc : draperAncCount q ≤ anc.length)
    (ht : t < Nat.log 2 q) (hk1 : 1 ≤ k) (hk2 : (k + 1) * 2 ^ t ≤ q) :
    (t = 0 ∧ pWire q P0 anc t k ∈ P0) ∨
    (1 ≤ t ∧ pWire q P0 anc t k ∈ anc ∧
      pLevelOffset q t + (k - 1) < draperAncCount q) := by
  cases t with
  | zero =>
    left
    refine ⟨rfl, ?_⟩
    have hkq : k < P0.length := by simp at hk2; omega
    simp only [pWire, ↓reduceIte, getD_eq P0 0 hkq]
    exact List.getElem_mem hkq
  | succ t =>
    right
    have hdiv : k + 1 ≤ q / 2 ^ (t + 1) := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr hk2
    have hk_le : k ≤ pLevelCount q (t + 1) := by simp only [pLevelCount]; omega
    have hidx := pWire_anc_lt (Nat.succ_le_succ (Nat.zero_le t)) ht hk1 hk_le
    have hlt : pLevelOffset q (t + 1) + (k - 1) < anc.length := lt_of_lt_of_le hidx hanc
    refine ⟨Nat.succ_le_succ (Nat.zero_le t), ?_, hidx⟩
    simp only [pWire, Nat.succ_ne_zero, ↓reduceIte, getD_eq anc 0 hlt]
    exact List.getElem_mem hlt

private theorem pWire_eq_iff {q : ℕ} {P0 anc : List ℕ}
    (hP0 : q ≤ P0.length) (hanc : draperAncCount q ≤ anc.length)
    (hnd : (P0 ++ anc).Nodup)
    {t₁ k₁ t₂ k₂ : ℕ}
    (ht₁ : t₁ < Nat.log 2 q) (hk₁ : 1 ≤ k₁) (hk₁' : (k₁ + 1) * 2 ^ t₁ ≤ q)
    (ht₂ : t₂ < Nat.log 2 q) (hk₂ : 1 ≤ k₂) (hk₂' : (k₂ + 1) * 2 ^ t₂ ≤ q) :
    pWire q P0 anc t₁ k₁ = pWire q P0 anc t₂ k₂ ↔ t₁ = t₂ ∧ k₁ = k₂ := by
  constructor
  · intro heq
    have hdisj := (List.nodup_append.mp hnd).2.2
    have hndP := (List.nodup_append.mp hnd).1
    have hndA := (List.nodup_append.mp hnd).2.1
    cases t₁ with
    | zero =>
      cases t₂ with
      | zero =>
        have h1 : k₁ < P0.length := by simp at hk₁'; omega
        have h2 : k₂ < P0.length := by simp at hk₂'; omega
        simp only [pWire, ↓reduceIte, getD_eq P0 0 h1, getD_eq P0 0 h2] at heq
        exact ⟨rfl, (List.Nodup.getElem_inj_iff hndP).mp heq⟩
      | succ t₂ =>
        rcases pWire_mem hP0 hanc ht₁ hk₁ hk₁' with ⟨_, hm1⟩ | ⟨h0, _⟩
        · rcases pWire_mem hP0 hanc ht₂ hk₂ hk₂' with ⟨h0, _⟩ | ⟨_, hm2, _⟩
          · omega
          · exact absurd heq (hdisj _ hm1 _ hm2)
        · omega
    | succ t₁ =>
      cases t₂ with
      | zero =>
        rcases pWire_mem hP0 hanc ht₁ hk₁ hk₁' with ⟨h0, _⟩ | ⟨_, hm1, _⟩
        · omega
        · rcases pWire_mem hP0 hanc ht₂ hk₂ hk₂' with ⟨_, hm2⟩ | ⟨h0, _⟩
          · exact absurd heq.symm (hdisj _ hm2 _ hm1)
          · omega
      | succ t₂ =>
        have hd1 : k₁ ≤ pLevelCount q (t₁ + 1) := by
          have := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr hk₁'
          simp only [pLevelCount]; omega
        have hd2 : k₂ ≤ pLevelCount q (t₂ + 1) := by
          have := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr hk₂'
          simp only [pLevelCount]; omega
        have hi1 := pWire_anc_lt (by omega) ht₁ hk₁ hd1
        have hi2 := pWire_anc_lt (by omega) ht₂ hk₂ hd2
        have hl1 : pLevelOffset q (t₁ + 1) + (k₁ - 1) < anc.length := lt_of_lt_of_le hi1 hanc
        have hl2 : pLevelOffset q (t₂ + 1) + (k₂ - 1) < anc.length := lt_of_lt_of_le hi2 hanc
        simp only [pWire, Nat.succ_ne_zero, ↓reduceIte, getD_eq anc 0 hl1, getD_eq anc 0 hl2] at heq
        have hidx := (List.Nodup.getElem_inj_iff hndA).mp heq
        exact pWire_anc_inj (by omega) hk₁ hd1 (by omega) hk₂ hd2 hidx
  · rintro ⟨rfl, rfl⟩; rfl

/-- Predicate characterizing wires belonging to propagate level `t`: `P0[1..q-1]` when `t = 0`,
or the slice of `anc` at level `t` when `1 ≤ t < Nat.log 2 q`. -/
def pLevelMem (q : ℕ) (P0 anc : List ℕ) (t w : ℕ) : Prop :=
  ∃ k, 1 ≤ k ∧ (k + 1) * 2 ^ t ≤ q ∧ w = pWire q P0 anc t k

theorem pLevelMem_iff {q : ℕ} {P0 anc : List ℕ} {t w : ℕ} :
    pLevelMem q P0 anc t w ↔ ∃ k, 1 ≤ k ∧ (k + 1) * 2 ^ t ≤ q ∧ w = pWire q P0 anc t k :=
  Iff.rfl

theorem pLevelMem_disjoint {q : ℕ} {P0 anc : List ℕ}
    (hP0 : q ≤ P0.length) (hanc : draperAncCount q ≤ anc.length)
    (hnd : (P0 ++ anc).Nodup) {t₁ t₂ w : ℕ}
    (ht₁ : t₁ < Nat.log 2 q) (ht₂ : t₂ < Nat.log 2 q) (hne : t₁ ≠ t₂)
    (h₁ : pLevelMem q P0 anc t₁ w) (h₂ : pLevelMem q P0 anc t₂ w) : False := by
  obtain ⟨k₁, hk₁, hk₁', rfl⟩ := h₁
  obtain ⟨k₂, hk₂, hk₂', heq⟩ := h₂
  exact hne ((pWire_eq_iff hP0 hanc hnd ht₁ hk₁ hk₁' ht₂ hk₂ hk₂').mp heq).1

theorem pLevelMem_subset {q : ℕ} {P0 anc : List ℕ}
    (hP0 : q ≤ P0.length) (hanc : draperAncCount q ≤ anc.length)
    {t w : ℕ} (ht : t < Nat.log 2 q) (hw : pLevelMem q P0 anc t w) :
    w ∈ P0 ++ anc := by
  obtain ⟨k, hk1, hk2, rfl⟩ := hw
  rcases pWire_mem hP0 hanc ht hk1 hk2 with ⟨_, hm⟩ | ⟨_, hm, _⟩
  · exact List.mem_append_left _ hm
  · exact List.mem_append_right _ hm

theorem pRound_wires_mem {q t w : ℕ} {P0 anc : List ℕ} (ht : 1 ≤ t)
    (hw : w ∈ RevLayer.wires (pRound q P0 anc t)) :
    pLevelMem q P0 anc (t - 1) w ∨ pLevelMem q P0 anc t w := by
  rw [RevLayer.mem_wires_iff] at hw
  obtain ⟨g, hg, hgw⟩ := hw
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hg
  rw [List.mem_range'_1] at hm
  obtain ⟨hm1, hm2⟩ := hm
  have hmul : (m + 1) * 2 ^ t ≤ q := by
    have hdiv : m + 1 ≤ q / 2 ^ t := by simp only [pLevelCount] at hm2; omega
    exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos t)).mp hdiv
  have hpow : 2 ^ t = 2 * 2 ^ (t - 1) := by
    have : t = (t - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have hpos : 0 < 2 ^ (t - 1) := Nat.two_pow_pos _
  simp only [RevGate.wires_toffoli, List.mem_cons, List.not_mem_nil, or_false] at hgw
  rcases hgw with rfl | rfl | rfl
  · exact Or.inr ⟨m, hm1, hmul, rfl⟩
  · left; refine ⟨2 * m, by omega, ?_, rfl⟩; rw [hpow] at hmul; nlinarith
  · left; refine ⟨2 * m + 1, by omega, ?_, rfl⟩; rw [hpow] at hmul; nlinarith

private theorem gRound_wires_mem {q s w : ℕ} {P0 Z anc : List ℕ} (hs : 1 ≤ s)
    (hZ : q + 1 ≤ Z.length)
    (hw : w ∈ RevLayer.wires (gRound q P0 Z anc s)) :
    w ∈ Z ∨ pLevelMem q P0 anc (s - 1) w := by
  rw [RevLayer.mem_wires_iff] at hw
  obtain ⟨g, hg, hgw⟩ := hw
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hg
  have hm' := List.mem_range.mp hm
  have hmul : (m + 1) * 2 ^ s ≤ q :=
    (Nat.le_div_iff_mul_le (Nat.two_pow_pos s)).mp (Nat.succ_le_of_lt hm')
  have hpow : 2 ^ s = 2 * 2 ^ (s - 1) := by
    have : s = (s - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have h2m2 : (2 * m + 2) * 2 ^ (s - 1) ≤ q := by rw [hpow] at hmul; linarith
  have h2m1 : (2 * m + 1) * 2 ^ (s - 1) ≤ q := by
    have := Nat.two_pow_pos (s - 1); nlinarith
  simp only [RevGate.wires_toffoli, List.mem_cons, List.not_mem_nil, or_false] at hgw
  rcases hgw with rfl | rfl | rfl
  · left; rw [getD_eq Z 0 (by omega)]; exact List.getElem_mem (by omega)
  · left; rw [getD_eq Z 0 (by omega)]; exact List.getElem_mem (by omega)
  · right; exact ⟨2 * m + 1, by omega, by linarith, rfl⟩

private theorem cRound_wires_mem {q t w : ℕ} {P0 Z anc : List ℕ} (_ht : 1 ≤ t)
    (hZ : q + 1 ≤ Z.length)
    (hw : w ∈ RevLayer.wires (cRound q P0 Z anc t)) :
    w ∈ Z ∨ pLevelMem q P0 anc (t - 1) w := by
  rw [RevLayer.mem_wires_iff] at hw
  obtain ⟨g, hg, hgw⟩ := hw
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hg
  rw [List.mem_range'_1] at hm
  have h2m1_div : 2 * m + 1 ≤ q / 2 ^ (t - 1) := by omega
  have h2m1 : (2 * m + 1) * 2 ^ (t - 1) ≤ q :=
    (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mp h2m1_div
  have h2m : 2 * m * 2 ^ (t - 1) ≤ q := by
    have := Nat.two_pow_pos (t - 1); nlinarith
  simp only [RevGate.wires_toffoli, List.mem_cons, List.not_mem_nil, or_false] at hgw
  rcases hgw with rfl | rfl | rfl
  · left; rw [getD_eq Z 0 (by omega)]; exact List.getElem_mem (by omega)
  · left; rw [getD_eq Z 0 (by omega)]; exact List.getElem_mem (by omega)
  · right; exact ⟨2 * m, by omega, h2m1, rfl⟩

theorem pRound_valid {W q t : ℕ} {P0 anc : List ℕ}
    (hP0 : q ≤ P0.length) (hanc : draperAncCount q ≤ anc.length)
    (hnd : (P0 ++ anc).Nodup) (hlt : ∀ w ∈ P0 ++ anc, w < W)
    (ht1 : 1 ≤ t) (htL : t < Nat.log 2 q) :
    RevLayer.Valid W (pRound q P0 anc t) := by
  have hpow : 2 ^ t = 2 * 2 ^ (t - 1) := by
    have : t = (t - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have hpos : 0 < 2 ^ (t - 1) := Nat.two_pow_pos _
  refine RevLayer.valid_iff.mpr ⟨?_, ?_⟩
  · have hgen : ∀ (ms : List ℕ), ms.Nodup → (∀ m ∈ ms, 1 ≤ m ∧ (m + 1) * 2 ^ t ≤ q) →
        (RevLayer.wires (ms.map fun m =>
          RevGate.toffoli (pWire q P0 anc (t - 1) (2 * m))
            (pWire q P0 anc (t - 1) (2 * m + 1)) (pWire q P0 anc t m))).Nodup := by
      intro ms hms hmb
      induction ms with
      | nil => simp
      | cons m ms ih =>
        rw [List.nodup_cons] at hms
        obtain ⟨hm1, hm2⟩ := hmb m (List.mem_cons_self ..)
        have hm2_2m : (2 * m + 1) * 2 ^ (t - 1) ≤ q := by rw [hpow] at hm2; nlinarith
        have hm2_2m1 : (2 * m + 1 + 1) * 2 ^ (t - 1) ≤ q := by rw [hpow] at hm2; nlinarith
        have hms' : ∀ m' ∈ ms, 1 ≤ m' ∧ (m' + 1) * 2 ^ t ≤ q :=
          fun m' hm' => hmb m' (List.mem_cons_of_mem _ hm')
        rw [List.map_cons, RevLayer.wires_cons, List.nodup_append]
        have heq := fun {a b c d} ha hb hc hd he hf =>
          pWire_eq_iff hP0 hanc hnd (t₁ := a) (k₁ := b) (t₂ := c) (k₂ := d) ha hb hc hd he hf
        refine ⟨?_, ih hms.2 hms', ?_⟩
        · simp only [RevGate.wires_toffoli, List.nodup_cons, List.mem_cons, List.not_mem_nil,
            or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · intro h; have := (heq htL hm1 hm2 (by omega) (by omega) hm2_2m).mp h; omega
          · intro h; have := (heq htL hm1 hm2 (by omega) (by omega) hm2_2m1).mp h; omega
          · intro h; have := (heq (by omega) (by omega) hm2_2m (by omega) (by omega) hm2_2m1).mp h
            omega
        · intro a ha b hb hab
          subst hab
          rw [RevLayer.mem_wires_iff] at hb
          obtain ⟨g, hg, hga⟩ := hb
          obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hg
          obtain ⟨hm'1, hm'2⟩ := hms' m' hm'
          have hm'2_2m : (2 * m' + 1) * 2 ^ (t - 1) ≤ q := by rw [hpow] at hm'2; nlinarith
          have hm'2_2m1 : (2 * m' + 1 + 1) * 2 ^ (t - 1) ≤ q := by rw [hpow] at hm'2; nlinarith
          simp only [RevGate.wires_toffoli, List.mem_cons, List.not_mem_nil, or_false] at ha hga
          rcases ha with rfl | rfl | rfl <;> rcases hga with h | h | h
          · exact hms.1 (((heq htL hm1 hm2 htL hm'1 hm'2).mp h).2 ▸ hm')
          · have := (heq htL hm1 hm2 (by omega) (by omega) hm'2_2m).mp h; omega
          · have := (heq htL hm1 hm2 (by omega) (by omega) hm'2_2m1).mp h; omega
          · have := (heq (by omega) (by omega) hm2_2m htL hm'1 hm'2).mp h; omega
          · have h' := (heq (by omega) (by omega) hm2_2m (by omega) (by omega) hm'2_2m).mp h
            exact hms.1 ((show m = m' by omega) ▸ hm')
          · have := (heq (by omega) (by omega) hm2_2m (by omega) (by omega) hm'2_2m1).mp h; omega
          · have := (heq (by omega) (by omega) hm2_2m1 htL hm'1 hm'2).mp h; omega
          · have := (heq (by omega) (by omega) hm2_2m1 (by omega) (by omega) hm'2_2m).mp h; omega
          · have h' := (heq (by omega) (by omega) hm2_2m1 (by omega) (by omega) hm'2_2m1).mp h
            exact hms.1 ((show m = m' by omega) ▸ hm')
    refine hgen _ List.nodup_range' fun m hm => ?_
    rw [List.mem_range'_1] at hm
    refine ⟨hm.1, ?_⟩
    have hdiv : m + 1 ≤ q / 2 ^ t := by simp only [pLevelCount] at hm; omega
    exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos t)).mp hdiv
  · intro w hw
    rcases pRound_wires_mem ht1 hw with h1 | h2
    · exact hlt w (pLevelMem_subset hP0 hanc (by omega) h1)
    · exact hlt w (pLevelMem_subset hP0 hanc htL h2)

private theorem nodup_append3 {P0 Z anc : List ℕ} (hnd : (P0 ++ Z ++ anc).Nodup) :
    (P0 ++ anc).Nodup ∧ Z.Nodup ∧ (∀ a ∈ Z, ∀ b ∈ P0 ++ anc, a ≠ b) := by
  rw [List.append_assoc, List.nodup_append] at hnd
  have hZA := List.nodup_append.mp hnd.2.1
  refine ⟨List.nodup_append.mpr ⟨hnd.1, hZA.2.1, fun a ha b hb =>
    hnd.2.2 a ha b (List.mem_append_right _ hb)⟩, hZA.1, fun a ha b hb => ?_⟩
  rcases List.mem_append.mp hb with hbP | hbA
  · exact (hnd.2.2 b hbP a (List.mem_append_left _ ha)).symm
  · exact hZA.2.2 a ha b hbA

private theorem nodup_toffoli_map {ms : List ℕ} {c₁ c₂ t : ℕ → ℕ} (hms : ms.Nodup)
    (hself : ∀ m ∈ ms, t m ≠ c₁ m ∧ t m ≠ c₂ m ∧ c₁ m ≠ c₂ m)
    (hpair : ∀ m₁ ∈ ms, ∀ m₂ ∈ ms, m₁ ≠ m₂ →
      ∀ a ∈ [t m₁, c₁ m₁, c₂ m₁], ∀ b ∈ [t m₂, c₁ m₂, c₂ m₂], a ≠ b) :
    (RevLayer.wires (ms.map fun m => RevGate.toffoli (c₁ m) (c₂ m) (t m))).Nodup := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    rw [List.nodup_cons] at hms
    obtain ⟨h1, h2, h3⟩ := hself m (List.mem_cons_self ..)
    rw [List.map_cons, RevLayer.wires_cons, List.nodup_append]
    refine ⟨by simp [h1, h2, h3], ih hms.2 (fun m' hm' => hself m' (List.mem_cons_of_mem _ hm'))
      (fun m₁ h₁ m₂ h₂ => hpair m₁ (List.mem_cons_of_mem _ h₁) m₂ (List.mem_cons_of_mem _ h₂)), ?_⟩
    intro a ha b hb hab
    subst hab
    rw [RevLayer.mem_wires_iff] at hb
    obtain ⟨g, hg, hga⟩ := hb
    obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hg
    rw [RevGate.wires_toffoli] at ha hga
    exact hpair m (List.mem_cons_self ..) m' (List.mem_cons_of_mem _ hm')
      (fun h => hms.1 (h ▸ hm')) a ha a hga rfl

theorem gRound_valid {W q s : ℕ} {P0 Z anc : List ℕ}
    (hP0 : q ≤ P0.length) (hZ : q + 1 ≤ Z.length) (hanc : draperAncCount q ≤ anc.length)
    (hnd : (P0 ++ Z ++ anc).Nodup) (hlt : ∀ w ∈ P0 ++ Z ++ anc, w < W)
    (hs1 : 1 ≤ s) (hsL : s ≤ Nat.log 2 q) :
    RevLayer.Valid W (gRound q P0 Z anc s) := by
  obtain ⟨hndPA, hndZ, hdisjZPA⟩ := nodup_append3 hnd
  have hpow : 2 ^ s = 2 * 2 ^ (s - 1) := by
    have : s = (s - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have hpos : 0 < 2 ^ (s - 1) := Nat.two_pow_pos _
  have hmB (m : ℕ) (hm : m ∈ List.range (q / 2 ^ s)) : (2 * m + 2) * 2 ^ (s - 1) ≤ q := by
    have hmul := (Nat.le_div_iff_mul_le (Nat.two_pow_pos s)).mp
      (Nat.succ_le_of_lt (List.mem_range.mp hm))
    rw [hpow] at hmul; linarith
  refine RevLayer.valid_iff.mpr ⟨?_, ?_⟩
  · refine nodup_toffoli_map List.nodup_range (fun m hm => ?_) (fun m₁ h₁ m₂ h₂ hne a ha b hb => ?_)
    · have h2 := hmB m hm
      have h1 : (2 * m + 1) * 2 ^ (s - 1) ≤ q := by nlinarith
      have hZ2 : Z.getD ((2 * m + 2) * 2 ^ (s - 1)) 0 ∈ Z := by
        rw [getD_eq Z 0 (by omega)]; exact List.getElem_mem _
      have hZ1 : Z.getD ((2 * m + 1) * 2 ^ (s - 1)) 0 ∈ Z := by
        rw [getD_eq Z 0 (by omega)]; exact List.getElem_mem _
      have hPm : pWire q P0 anc (s - 1) (2 * m + 1) ∈ P0 ++ anc :=
        pLevelMem_subset hP0 hanc (by omega) ⟨2 * m + 1, by omega, by linarith, rfl⟩
      refine ⟨?_, hdisjZPA _ hZ2 _ hPm, hdisjZPA _ hZ1 _ hPm⟩
      rw [getD_eq Z 0 (by omega), getD_eq Z 0 (by omega), ne_eq, List.Nodup.getElem_inj_iff hndZ]
      nlinarith
    · have hb1 := hmB m₁ h₁; have hb2 := hmB m₂ h₂
      have ha1 : (2 * m₁ + 1) * 2 ^ (s - 1) ≤ q := by nlinarith
      have ha2 : (2 * m₂ + 1) * 2 ^ (s - 1) ≤ q := by nlinarith
      have hZ1b : Z.getD ((2 * m₁ + 2) * 2 ^ (s - 1)) 0 ∈ Z := by
        rw [getD_eq Z 0 (by omega)]; exact List.getElem_mem _
      have hZ1a : Z.getD ((2 * m₁ + 1) * 2 ^ (s - 1)) 0 ∈ Z := by
        rw [getD_eq Z 0 (by omega)]; exact List.getElem_mem _
      have hZ2b : Z.getD ((2 * m₂ + 2) * 2 ^ (s - 1)) 0 ∈ Z := by
        rw [getD_eq Z 0 (by omega)]; exact List.getElem_mem _
      have hZ2a : Z.getD ((2 * m₂ + 1) * 2 ^ (s - 1)) 0 ∈ Z := by
        rw [getD_eq Z 0 (by omega)]; exact List.getElem_mem _
      have hP1 : pWire q P0 anc (s - 1) (2 * m₁ + 1) ∈ P0 ++ anc :=
        pLevelMem_subset hP0 hanc (by omega) ⟨2 * m₁ + 1, by omega, by linarith, rfl⟩
      have hP2 : pWire q P0 anc (s - 1) (2 * m₂ + 1) ∈ P0 ++ anc :=
        pLevelMem_subset hP0 hanc (by omega) ⟨2 * m₂ + 1, by omega, by linarith, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · intro h
        rw [getD_eq Z 0 (by omega), getD_eq Z 0 (by omega), List.Nodup.getElem_inj_iff hndZ] at h
        have := Nat.eq_of_mul_eq_mul_right hpos h; omega
      · intro h
        rw [getD_eq Z 0 (by omega), getD_eq Z 0 (by omega), List.Nodup.getElem_inj_iff hndZ] at h
        have := Nat.eq_of_mul_eq_mul_right hpos h; omega
      · exact hdisjZPA _ hZ1b _ hP2
      · intro h
        rw [getD_eq Z 0 (by omega), getD_eq Z 0 (by omega), List.Nodup.getElem_inj_iff hndZ] at h
        have := Nat.eq_of_mul_eq_mul_right hpos h; omega
      · intro h
        rw [getD_eq Z 0 (by omega), getD_eq Z 0 (by omega), List.Nodup.getElem_inj_iff hndZ] at h
        have := Nat.eq_of_mul_eq_mul_right hpos h; omega
      · exact hdisjZPA _ hZ1a _ hP2
      · exact (hdisjZPA _ hZ2b _ hP1).symm
      · exact (hdisjZPA _ hZ2a _ hP1).symm
      · intro h
        have := (pWire_eq_iff hP0 hanc hndPA (by omega) (by omega) (by linarith)
          (by omega) (by omega) (by linarith)).mp h
        omega
  · intro w hw
    rcases gRound_wires_mem hs1 hZ hw with hmemZ | hmemP
    · exact hlt w (List.mem_append_left _ (List.mem_append_right _ hmemZ))
    · rcases List.mem_append.mp (pLevelMem_subset hP0 hanc (by omega) hmemP) with hP | hA
      · exact hlt w (List.mem_append_left _ (List.mem_append_left _ hP))
      · exact hlt w (List.mem_append_right _ hA)

theorem cRound_valid {W q t : ℕ} {P0 Z anc : List ℕ}
    (hP0 : q ≤ P0.length) (hZ : q + 1 ≤ Z.length) (hanc : draperAncCount q ≤ anc.length)
    (hnd : (P0 ++ Z ++ anc).Nodup) (hlt : ∀ w ∈ P0 ++ Z ++ anc, w < W)
    (ht1 : 1 ≤ t) (htL : t ≤ Nat.log 2 q) :
    RevLayer.Valid W (cRound q P0 Z anc t) := by
  obtain ⟨hndPA, hndZ, hdisjZPA⟩ := nodup_append3 hnd
  have hpos : 0 < 2 ^ (t - 1) := Nat.two_pow_pos _
  have hmB (m : ℕ) (hm : m ∈ List.range' 1 ((q / 2 ^ (t - 1) - 1) / 2)) :
      1 ≤ m ∧ (2 * m + 1) * 2 ^ (t - 1) ≤ q := by
    rw [List.mem_range'_1] at hm
    exact ⟨hm.1, (Nat.le_div_iff_mul_le hpos).mp (by omega)⟩
  refine RevLayer.valid_iff.mpr ⟨?_, ?_⟩
  · refine nodup_toffoli_map List.nodup_range'
      (fun m hm => ?_) (fun m₁ h₁ m₂ h₂ hne a ha b hb => ?_)
    · obtain ⟨hm1, hm2⟩ := hmB m hm
      have h0 : 2 * m * 2 ^ (t - 1) ≤ q := by nlinarith
      have hZ1 : Z.getD ((2 * m + 1) * 2 ^ (t - 1)) 0 ∈ Z := by
        rw [getD_eq Z 0 (by omega)]; exact List.getElem_mem _
      have hZ0 : Z.getD (2 * m * 2 ^ (t - 1)) 0 ∈ Z := by
        rw [getD_eq Z 0 (by omega)]; exact List.getElem_mem _
      have hPm : pWire q P0 anc (t - 1) (2 * m) ∈ P0 ++ anc :=
        pLevelMem_subset hP0 hanc (by omega) ⟨2 * m, by omega, hm2, rfl⟩
      refine ⟨?_, hdisjZPA _ hZ1 _ hPm, hdisjZPA _ hZ0 _ hPm⟩
      rw [getD_eq Z 0 (by omega), getD_eq Z 0 (by omega), ne_eq, List.Nodup.getElem_inj_iff hndZ]
      nlinarith
    · obtain ⟨hm1, hb1⟩ := hmB m₁ h₁; obtain ⟨hm2, hb2⟩ := hmB m₂ h₂
      have ha1 : 2 * m₁ * 2 ^ (t - 1) ≤ q := by nlinarith
      have ha2 : 2 * m₂ * 2 ^ (t - 1) ≤ q := by nlinarith
      have hZ1b : Z.getD ((2 * m₁ + 1) * 2 ^ (t - 1)) 0 ∈ Z := by
        rw [getD_eq Z 0 (by omega)]; exact List.getElem_mem _
      have hZ1a : Z.getD (2 * m₁ * 2 ^ (t - 1)) 0 ∈ Z := by
        rw [getD_eq Z 0 (by omega)]; exact List.getElem_mem _
      have hZ2b : Z.getD ((2 * m₂ + 1) * 2 ^ (t - 1)) 0 ∈ Z := by
        rw [getD_eq Z 0 (by omega)]; exact List.getElem_mem _
      have hZ2a : Z.getD (2 * m₂ * 2 ^ (t - 1)) 0 ∈ Z := by
        rw [getD_eq Z 0 (by omega)]; exact List.getElem_mem _
      have hP1 : pWire q P0 anc (t - 1) (2 * m₁) ∈ P0 ++ anc :=
        pLevelMem_subset hP0 hanc (by omega) ⟨2 * m₁, by omega, hb1, rfl⟩
      have hP2 : pWire q P0 anc (t - 1) (2 * m₂) ∈ P0 ++ anc :=
        pLevelMem_subset hP0 hanc (by omega) ⟨2 * m₂, by omega, hb2, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · intro h
        rw [getD_eq Z 0 (by omega), getD_eq Z 0 (by omega), List.Nodup.getElem_inj_iff hndZ] at h
        have := Nat.eq_of_mul_eq_mul_right hpos h; omega
      · intro h
        rw [getD_eq Z 0 (by omega), getD_eq Z 0 (by omega), List.Nodup.getElem_inj_iff hndZ] at h
        have := Nat.eq_of_mul_eq_mul_right hpos h; omega
      · exact hdisjZPA _ hZ1b _ hP2
      · intro h
        rw [getD_eq Z 0 (by omega), getD_eq Z 0 (by omega), List.Nodup.getElem_inj_iff hndZ] at h
        have := Nat.eq_of_mul_eq_mul_right hpos h; omega
      · intro h
        rw [getD_eq Z 0 (by omega), getD_eq Z 0 (by omega), List.Nodup.getElem_inj_iff hndZ] at h
        have := Nat.eq_of_mul_eq_mul_right hpos h; omega
      · exact hdisjZPA _ hZ1a _ hP2
      · exact (hdisjZPA _ hZ2b _ hP1).symm
      · exact (hdisjZPA _ hZ2a _ hP1).symm
      · intro h
        have := (pWire_eq_iff hP0 hanc hndPA (by omega) (by omega) hb1
          (by omega) (by omega) hb2).mp h
        omega
  · intro w hw
    rcases cRound_wires_mem ht1 hZ hw with hmemZ | hmemP
    · exact hlt w (List.mem_append_left _ (List.mem_append_right _ hmemZ))
    · rcases List.mem_append.mp (pLevelMem_subset hP0 hanc (by omega) hmemP) with hP | hA
      · exact hlt w (List.mem_append_left _ (List.mem_append_left _ hP))
      · exact hlt w (List.mem_append_right _ hA)

private theorem pRound_disjoint_gRound {q t s : ℕ} {P0 Z anc : List ℕ}
    (hP0 : q ≤ P0.length) (hZ : q + 1 ≤ Z.length) (hanc : draperAncCount q ≤ anc.length)
    (hnd : (P0 ++ Z ++ anc).Nodup)
    (ht1 : 1 ≤ t) (htL : t < Nat.log 2 q) (hs1 : 1 ≤ s) (hslt : s < t) :
    ∀ w ∈ RevLayer.wires (pRound q P0 anc t), w ∉ RevLayer.wires (gRound q P0 Z anc s) := by
  obtain ⟨hndPA, _, hdisjZPA⟩ := nodup_append3 hnd
  intro w hwP hwG
  rcases gRound_wires_mem hs1 hZ hwG with hZ' | hPg
  · rcases pRound_wires_mem ht1 hwP with hP1 | hP2
    · exact hdisjZPA w hZ' w (pLevelMem_subset hP0 hanc (by omega) hP1) rfl
    · exact hdisjZPA w hZ' w (pLevelMem_subset hP0 hanc htL hP2) rfl
  · rcases pRound_wires_mem ht1 hwP with hP1 | hP2
    · exact pLevelMem_disjoint hP0 hanc hndPA (by omega) (by omega) (by omega) hP1 hPg
    · exact pLevelMem_disjoint hP0 hanc hndPA htL (by omega) (by omega) hP2 hPg

private theorem pRound_disjoint_cRound {q t r : ℕ} {P0 Z anc : List ℕ}
    (hP0 : q ≤ P0.length) (hZ : q + 1 ≤ Z.length) (hanc : draperAncCount q ≤ anc.length)
    (hnd : (P0 ++ Z ++ anc).Nodup)
    (ht1 : 1 ≤ t) (htL : t < Nat.log 2 q) (hr1 : 1 ≤ r) (hrlt : r < t) :
    ∀ w ∈ RevLayer.wires (pRound q P0 anc t), w ∉ RevLayer.wires (cRound q P0 Z anc r) := by
  obtain ⟨hndPA, _, hdisjZPA⟩ := nodup_append3 hnd
  intro w hwP hwC
  rcases cRound_wires_mem hr1 hZ hwC with hZ' | hPc
  · rcases pRound_wires_mem ht1 hwP with hP1 | hP2
    · exact hdisjZPA w hZ' w (pLevelMem_subset hP0 hanc (by omega) hP1) rfl
    · exact hdisjZPA w hZ' w (pLevelMem_subset hP0 hanc htL hP2) rfl
  · rcases pRound_wires_mem ht1 hwP with hP1 | hP2
    · exact pLevelMem_disjoint hP0 hanc hndPA (by omega) (by omega) (by omega) hP1 hPc
    · exact pLevelMem_disjoint hP0 hanc hndPA htL (by omega) (by omega) hP2 hPc

/-- Every wire touched by `draperPrefixCircuit` lies in `P0 ++ Z ++ anc`. -/
theorem draperPrefixCircuit_wires_subset {q : ℕ} {P0 Z anc : List ℕ}
    (hP0 : q ≤ P0.length) (hZ : q + 1 ≤ Z.length) (hanc : draperAncCount q ≤ anc.length) :
    ∀ w ∈ LayeredCircuit.wires (draperPrefixCircuit q P0 Z anc), w ∈ P0 ++ Z ++ anc := by
  have hp_mem : ∀ t, 1 ≤ t → t < Nat.log 2 q →
      ∀ w ∈ RevLayer.wires (pRound q P0 anc t), w ∈ P0 ++ Z ++ anc := by
    intro t ht1 htL w hw
    have hpa : w ∈ P0 ++ anc := by
      rcases pRound_wires_mem ht1 hw with h1 | h2
      · exact pLevelMem_subset hP0 hanc (by omega) h1
      · exact pLevelMem_subset hP0 hanc htL h2
    rcases List.mem_append.mp hpa with hP | hA
    · exact List.mem_append_left _ (List.mem_append_left _ hP)
    · exact List.mem_append_right _ hA
  have hg_mem : ∀ s, 1 ≤ s → s ≤ Nat.log 2 q →
      ∀ w ∈ RevLayer.wires (gRound q P0 Z anc s), w ∈ P0 ++ Z ++ anc := by
    intro s hs1 hsL w hw
    rcases gRound_wires_mem hs1 hZ hw with hZm | hPm
    · exact List.mem_append_left _ (List.mem_append_right _ hZm)
    · rcases List.mem_append.mp (pLevelMem_subset hP0 hanc (by omega) hPm) with hP | hA
      · exact List.mem_append_left _ (List.mem_append_left _ hP)
      · exact List.mem_append_right _ hA
  have hc_mem : ∀ t, 1 ≤ t → t ≤ Nat.log 2 q →
      ∀ w ∈ RevLayer.wires (cRound q P0 Z anc t), w ∈ P0 ++ Z ++ anc := by
    intro t ht1 htL w hw
    rcases cRound_wires_mem ht1 hZ hw with hZm | hPm
    · exact List.mem_append_left _ (List.mem_append_right _ hZm)
    · rcases List.mem_append.mp (pLevelMem_subset hP0 hanc (by omega) hPm) with hP | hA
      · exact List.mem_append_left _ (List.mem_append_left _ hP)
      · exact List.mem_append_right _ hA
  intro w hw
  rw [LayeredCircuit.mem_wires_iff] at hw
  obtain ⟨L', hL', hwL⟩ := hw
  unfold draperPrefixCircuit at hL'
  dsimp only at hL'
  by_cases h0 : Nat.log 2 q = 0
  · rw [ite_eq_left h0] at hL'; simp at hL'
  · rw [ite_eq_right h0] at hL'
    by_cases h1 : Nat.log 2 q = 1
    · rw [ite_eq_left h1] at hL'
      by_cases h3 : 3 ≤ q
      · rw [ite_eq_left h3] at hL'
        rcases List.mem_cons.mp hL' with rfl | hL'
        · exact hg_mem 1 le_rfl (by omega) w hwL
        · rcases List.mem_singleton.mp hL' with rfl
          exact hc_mem 1 le_rfl (by omega) w hwL
      · rw [ite_eq_right h3] at hL'
        rcases List.mem_singleton.mp hL' with rfl
        exact hg_mem 1 le_rfl (by omega) w hwL
    · rw [ite_eq_right h1] at hL'
      have hLge : 2 ≤ Nat.log 2 q := by omega
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hL'
      rcases hL' with ((((rfl | hfwd) | rfl | rfl) | hbwd) | rfl)
      · exact hp_mem 1 le_rfl (by omega) w hwL
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hfwd
        have hilt := List.mem_range.mp hi
        rw [RevLayer.wires_append, List.mem_append] at hwL
        rcases hwL with hw1 | hw2
        · exact hp_mem (i + 2) (by omega) (by omega) w hw1
        · exact hg_mem (i + 1) (by omega) (by omega) w hw2
      · exact hg_mem (Nat.log 2 q - 1) (by omega) (by omega) w hwL
      · exact hg_mem (Nat.log 2 q) (by omega) le_rfl w hwL
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hbwd
        have hilt : i < (if 3 * 2 ^ (Nat.log 2 q - 1) ≤ q then Nat.log 2 q else Nat.log 2 q - 1) :=
          List.mem_range.mp (List.mem_reverse.mp hi)
        rw [RevLayer.wires_append, List.mem_append] at hwL
        rcases hwL with hw1 | hw2
        · exact hc_mem (i + 1) (by omega) (by split_ifs at hilt <;> omega) w hw1
        · split_ifs at hw2 with hr
          · exact hp_mem (i + 2) (by omega) (by omega) w hw2
          · simp at hw2
      · exact hp_mem 1 le_rfl (by omega) w hwL

/-- `draperPrefixCircuit` is valid on `W` qubits when `P0`, `Z`, `anc` are disjoint and `< W`. -/
theorem draperPrefixCircuit_valid {W q : ℕ} {P0 Z anc : List ℕ}
    (hP0 : q ≤ P0.length) (hZ : q + 1 ≤ Z.length) (hanc : draperAncCount q ≤ anc.length)
    (hnd : (P0 ++ Z ++ anc).Nodup) (hlt : ∀ w ∈ P0 ++ Z ++ anc, w < W) :
    LayeredCircuit.Valid W (draperPrefixCircuit q P0 Z anc) := by
  have hndPA : (P0 ++ anc).Nodup := by
    rw [List.append_assoc, List.nodup_append] at hnd
    rw [List.nodup_append] at hnd
    exact List.nodup_append.mpr ⟨hnd.1, hnd.2.1.2.1, fun a ha b hb =>
      hnd.2.2 a ha b (List.mem_append_right _ hb)⟩
  have hltPA : ∀ w ∈ P0 ++ anc, w < W := fun w hw => by
    rcases List.mem_append.mp hw with hP | hA
    · exact hlt w (List.mem_append_left _ (List.mem_append_left _ hP))
    · exact hlt w (List.mem_append_right _ hA)
  refine LayeredCircuit.valid_iff.mpr fun L' hL' => ?_
  unfold draperPrefixCircuit at hL'
  dsimp only at hL'
  by_cases h0 : Nat.log 2 q = 0
  · rw [ite_eq_left h0] at hL'; simp at hL'
  · rw [ite_eq_right h0] at hL'
    by_cases h1 : Nat.log 2 q = 1
    · rw [ite_eq_left h1] at hL'
      by_cases h3 : 3 ≤ q
      · rw [ite_eq_left h3] at hL'
        rcases List.mem_cons.mp hL' with rfl | hL'
        · exact gRound_valid hP0 hZ hanc hnd hlt le_rfl (by omega)
        · rcases List.mem_singleton.mp hL' with rfl
          exact cRound_valid hP0 hZ hanc hnd hlt le_rfl (by omega)
      · rw [ite_eq_right h3] at hL'
        rcases List.mem_singleton.mp hL' with rfl
        exact gRound_valid hP0 hZ hanc hnd hlt le_rfl (by omega)
    · rw [ite_eq_right h1] at hL'
      have hLge : 2 ≤ Nat.log 2 q := by omega
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hL'
      rcases hL' with ((((rfl | hfwd) | rfl | rfl) | hbwd) | rfl)
      · exact pRound_valid hP0 hanc hndPA hltPA le_rfl (by omega)
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hfwd
        have hilt := List.mem_range.mp hi
        exact (pRound_valid hP0 hanc hndPA hltPA (by omega) (by omega)).append
          (gRound_valid hP0 hZ hanc hnd hlt (by omega) (by omega))
          (pRound_disjoint_gRound hP0 hZ hanc hnd (by omega) (by omega) (by omega) (by omega))
      · exact gRound_valid hP0 hZ hanc hnd hlt (by omega) (by omega)
      · exact gRound_valid hP0 hZ hanc hnd hlt (by omega) le_rfl
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hbwd
        have hilt : i < (if 3 * 2 ^ (Nat.log 2 q - 1) ≤ q then Nat.log 2 q else Nat.log 2 q - 1) :=
          List.mem_range.mp (List.mem_reverse.mp hi)
        have hiL : i < Nat.log 2 q := by split_ifs at hilt <;> omega
        have hc := cRound_valid (t := i + 1) hP0 hZ hanc hnd hlt (by omega) (by omega)
        by_cases hr : i + 1 + 1 ≤ Nat.log 2 q - 1
        · rw [ite_eq_left hr]
          refine hc.append
            (pRound_valid (t := i + 1 + 1) hP0 hanc hndPA hltPA (by omega) (by omega)) ?_
          intro w hwC hwP
          exact pRound_disjoint_cRound hP0 hZ hanc hnd (by omega) (by omega) (by omega) (by omega)
            w hwP hwC
        · rw [ite_eq_right hr, List.append_nil]
          exact hc
      · exact pRound_valid hP0 hanc hndPA hltPA le_rfl (by omega)

/-- Depth bound of `draperPrefixCircuit`: `≤ 2 * Nat.log 2 q + 2` (and `0` for `q ≤ 1`,
`≤ 2` for `q ≤ 3`). -/
theorem draperPrefixCircuit_depth_le (q : ℕ) (P0 Z anc : List ℕ) :
    LayeredCircuit.depth (draperPrefixCircuit q P0 Z anc) ≤
      if q ≤ 1 then 0 else 2 * Nat.log 2 q + 2 := by
  have hq2_of_log_ne : Nat.log 2 q ≠ 0 → ¬(q ≤ 1) := by
    intro hne hle
    apply hne
    cases q with
    | zero => simp
    | succ q =>
      have hq0 : q = 0 := by omega
      subst hq0; simp
  unfold draperPrefixCircuit
  dsimp only
  by_cases h0 : Nat.log 2 q = 0
  · rw [ite_eq_left h0, LayeredCircuit.depth_nil]; omega
  · rw [ite_eq_right h0, ite_eq_right (hq2_of_log_ne h0)]
    by_cases h1 : Nat.log 2 q = 1
    · rw [ite_eq_left h1]
      split_ifs <;> simp [LayeredCircuit.depth_eq_length, h1]
    · rw [ite_eq_right h1, LayeredCircuit.depth_eq_length]
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
        List.length_reverse, List.length_range]
      split_ifs <;> omega

/-- Every gate in `draperPrefixCircuit` is a Toffoli gate, so `gateCount = toffoliCount`. -/
theorem draperPrefixCircuit_gateCount_eq_toffoliCount (q : ℕ) (P0 Z anc : List ℕ) :
    LayeredCircuit.gateCount (draperPrefixCircuit q P0 Z anc) =
      LayeredCircuit.toffoliCount (draperPrefixCircuit q P0 Z anc) := by
  have hall : ∀ L ∈ draperPrefixCircuit q P0 Z anc, ∀ g ∈ L, g.isToffoli = true := by
    have hp : ∀ t g, g ∈ pRound q P0 anc t → g.isToffoli = true := fun t g hg => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; exact RevGate.isToffoli_toffoli _ _ _
    have hg' : ∀ s g, g ∈ gRound q P0 Z anc s → g.isToffoli = true := fun s g hg => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; exact RevGate.isToffoli_toffoli _ _ _
    have hc : ∀ t g, g ∈ cRound q P0 Z anc t → g.isToffoli = true := fun t g hg => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; exact RevGate.isToffoli_toffoli _ _ _
    intro L hL g hg
    unfold draperPrefixCircuit at hL
    dsimp only at hL
    by_cases h0 : Nat.log 2 q = 0
    · rw [ite_eq_left h0] at hL; simp at hL
    · rw [ite_eq_right h0] at hL
      by_cases h1 : Nat.log 2 q = 1
      · rw [ite_eq_left h1] at hL
        by_cases h3 : 3 ≤ q
        · rw [ite_eq_left h3] at hL
          rcases List.mem_cons.mp hL with rfl | hL
          · exact hg' 1 g hg
          · rcases List.mem_singleton.mp hL with rfl; exact hc 1 g hg
        · rw [ite_eq_right h3] at hL
          rcases List.mem_singleton.mp hL with rfl; exact hg' 1 g hg
      · rw [ite_eq_right h1] at hL
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hL
        rcases hL with ((((rfl | hfwd) | rfl | rfl) | hbwd) | rfl)
        · exact hp 1 g hg
        · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hfwd
          rcases List.mem_append.mp hg with h1' | h2'
          · exact hp _ g h1'
          · exact hg' _ g h2'
        · exact hg' _ g hg
        · exact hg' _ g hg
        · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hbwd
          rcases List.mem_append.mp hg with h1' | h2'
          · exact hc _ g h1'
          · split_ifs at h2'
            · exact hp _ g h2'
            · simp at h2'
        · exact hp 1 g hg
  have hgen : ∀ (C : LayeredCircuit), (∀ L ∈ C, ∀ g ∈ L, g.isToffoli = true) →
      LayeredCircuit.gateCount C = LayeredCircuit.toffoliCount C := by
    intro C hC
    induction C with
    | nil => simp
    | cons L Cs ih =>
      simp only [LayeredCircuit.gateCount_cons, LayeredCircuit.toffoliCount_cons]
      have hL : RevLayer.toffoliCount L = L.length := by
        have h' := hC L (List.mem_cons_self ..)
        clear ih hC
        induction L with
        | nil => simp
        | cons g gs ihg =>
          simp only [RevLayer.toffoliCount_cons, h' g (List.mem_cons_self ..), ↓reduceIte,
            List.length_cons]
          rw [ihg fun g' hg' => h' g' (List.mem_cons_of_mem _ hg')]
          omega
      rw [hL, ih fun L' hL' => hC L' (List.mem_cons_of_mem _ hL')]
  exact hgen _ hall

/-- Exact Draper Toffoli-count upper bound: for `q ≥ 2`, `toffoliCount ≤ 4 * q - 3 * log₂ q - 4`. -/
theorem draperPrefixCircuit_toffoliCount_le {q : ℕ} (hq : 2 ≤ q) (P0 Z anc : List ℕ) :
    LayeredCircuit.toffoliCount (draperPrefixCircuit q P0 Z anc) ≤
      4 * q - 3 * Nat.log 2 q - 4 := by
  rw [← draperPrefixCircuit_gateCount_eq_toffoliCount]
  set L := Nat.log 2 q
  have hL : 1 ≤ L := Nat.le_log_of_pow_le (by omega) (by simpa using hq)
  have hpow : 2 ^ L ≤ q := Nat.pow_log_le_self 2 (by omega)
  have hp_len (t : ℕ) : (pRound q P0 anc t).length = pLevelCount q t := by simp [pRound]
  have hg_len (s : ℕ) : (gRound q P0 Z anc s).length = q / 2 ^ s := by simp [gRound]
  have hc_len (t : ℕ) : (cRound q P0 Z anc t).length = (q / 2 ^ (t - 1) - 1) / 2 := by
    simp [cRound]
  unfold draperPrefixCircuit
  dsimp only
  have h0 : L ≠ 0 := by omega
  rw [ite_eq_right h0]
  by_cases h1 : L = 1
  · rw [ite_eq_left h1]
    have hqlt : q < 4 := by
      have : q < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by omega) q
      rw [h1] at this; exact this
    by_cases h3 : 3 ≤ q
    · have hq3 : q = 3 := by omega
      rw [ite_eq_left h3]
      simp only [LayeredCircuit.gateCount_cons, LayeredCircuit.gateCount_nil, hg_len, hc_len]
      rw [hq3, h1]; decide
    · have hq2 : q = 2 := by omega
      rw [ite_eq_right h3]
      simp only [LayeredCircuit.gateCount_cons, LayeredCircuit.gateCount_nil, hg_len]
      rw [hq2, h1]; decide
  · rw [ite_eq_right h1]
    have hLge : 2 ≤ L := by omega
    have hgc : ∀ t, 1 ≤ t → t ≤ L →
        q / 2 ^ t + (q / 2 ^ (t - 1) - 1) / 2 = q / 2 ^ (t - 1) - 1 := by
      intro t ht1 htL
      have hdiv : q / 2 ^ t = (q / 2 ^ (t - 1)) / 2 := by
        have ht' : t = (t - 1) + 1 := by omega
        conv_lhs => rw [ht', pow_succ, ← Nat.div_div_eq_div_mul]
      have hge1 : 1 ≤ q / 2 ^ (t - 1) :=
        Nat.div_pos (le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hpow)
          (Nat.two_pow_pos _)
      rw [hdiv]; omega
    have hc_zero : ¬(3 * 2 ^ (L - 1) ≤ q) → (q / 2 ^ (L - 1) - 1) / 2 = 0 := by
      intro hlt
      have hdiv_lt : q / 2 ^ (L - 1) < 3 := by
        by_contra hge
        have : 3 * 2 ^ (L - 1) ≤ q :=
          (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mp (by omega)
        exact hlt this
      omega
    have hsum_map_add (l : List ℕ) (f g : ℕ → ℕ) :
        (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
      induction l with
      | nil => simp
      | cons x xs ih => simp [ih]; omega
    have hfwd_sum : LayeredCircuit.gateCount ((List.range (L - 2)).map fun i =>
          pRound q P0 anc (i + 2) ++ gRound q P0 Z anc (i + 1)) =
        ((List.range (L - 2)).map fun i => pLevelCount q (i + 2)).sum +
        ((List.range (L - 2)).map fun i => q / 2 ^ (i + 1)).sum := by
      rw [LayeredCircuit.gateCount_eq_sum]
      simp only [List.map_map, Function.comp_def, List.length_append, hp_len, hg_len]
      exact hsum_map_add _ _ _
    set cMax := if 3 * 2 ^ (L - 1) ≤ q then L else L - 1
    have hbwd_sum : LayeredCircuit.gateCount (((List.range cMax).reverse).map fun i =>
          cRound q P0 Z anc (i + 1) ++
            if i + 1 + 1 ≤ L - 1 then pRound q P0 anc (i + 1 + 1) else []) =
        ((List.range cMax).map fun i => (q / 2 ^ i - 1) / 2).sum +
        ((List.range (L - 2)).map fun i => pLevelCount q (i + 2)).sum := by
      rw [LayeredCircuit.gateCount_eq_sum]
      simp only [List.map_map, Function.comp_def, List.length_append, hc_len, Nat.add_sub_cancel,
        List.map_reverse, List.sum_reverse]
      rw [hsum_map_add]
      congr 1
      have hcm : L - 2 ≤ cMax := by simp only [cMax]; split_ifs <;> omega
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hcm
      rw [hd, List.range_add, List.map_append, List.sum_append]
      have h1' : ((List.range (L - 2)).map fun i =>
          (if i + 1 + 1 ≤ L - 1 then pRound q P0 anc (i + 1 + 1) else []).length) =
          (List.range (L - 2)).map fun i => pLevelCount q (i + 2) := by
        refine List.map_congr_left fun i hi => ?_
        have hilt := List.mem_range.mp hi
        simp [show i + 1 + 1 ≤ L - 1 by omega, hp_len]
      have h2' : (((List.range d).map fun x => L - 2 + x).map fun i =>
          (if i + 1 + 1 ≤ L - 1 then pRound q P0 anc (i + 1 + 1) else []).length).sum = 0 := by
        refine List.sum_eq_zero fun x hx => ?_
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy
        simp [show ¬(L - 2 + z + 1 + 1 ≤ L - 1) by omega]
      rw [h1', h2', add_zero]
    have hc_full : ((List.range cMax).map fun i => (q / 2 ^ i - 1) / 2).sum =
        ((List.range L).map fun i => (q / 2 ^ i - 1) / 2).sum := by
      simp only [cMax]
      split_ifs with h3'
      · rfl
      · have hL' : L = (L - 1) + 1 := by omega
        conv_rhs => rw [hL', List.range_succ, List.map_append, List.map_singleton,
          List.sum_append, List.sum_singleton]
        rw [hc_zero h3', add_zero]
    have hp_all : pLevelCount q 1 + ((List.range (L - 2)).map fun i => pLevelCount q (i + 2)).sum =
        draperAncCount q := by
      have hL1 : L - 1 = (L - 2) + 1 := by omega
      change pLevelCount q 1 + ((List.range (L - 2)).map fun i => pLevelCount q (i + 2)).sum =
        pLevelOffset q L
      rw [pLevelOffset, hL1, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
      rfl
    have hg_all : ((List.range (L - 2)).map fun i => q / 2 ^ (i + 1)).sum +
          q / 2 ^ (L - 1) + q / 2 ^ L =
        ((List.range L).map fun i => q / 2 ^ (i + 1)).sum := by
      have hL1 : L = (L - 2) + 1 + 1 := by omega
      have h1' : L - 2 + 1 = L - 1 := by omega
      have h2' : L - 1 + 1 = L := by omega
      conv_rhs => rw [hL1, List.range_succ, List.map_append, List.map_singleton,
        List.sum_append, List.sum_singleton, List.range_succ, List.map_append,
        List.map_singleton, List.sum_append, List.sum_singleton]
      rw [h1', h2']
    have hgc_sum : ((List.range L).map fun i => q / 2 ^ (i + 1)).sum +
          ((List.range L).map fun i => (q / 2 ^ i - 1) / 2).sum =
        (q - 1) + draperAncCount q := by
      rw [← hsum_map_add]
      have hcongr : ((List.range L).map fun i => q / 2 ^ (i + 1) + (q / 2 ^ i - 1) / 2) =
          (List.range L).map fun i => q / 2 ^ i - 1 := by
        refine List.map_congr_left fun i hi => ?_
        have hilt := List.mem_range.mp hi
        simpa using hgc (i + 1) (by omega) (by omega)
      rw [hcongr]
      have hL1 : L = (L - 1) + 1 := by omega
      conv_lhs => rw [hL1, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
      simp only [pow_zero, Nat.div_one, Function.comp_def]
      change (q - 1) + ((List.range (L - 1)).map fun i => q / 2 ^ (i + 1) - 1).sum =
        (q - 1) + pLevelOffset q L
      rfl
    have htot : LayeredCircuit.gateCount
        ([pRound q P0 anc 1] ++
          ((List.range (L - 2)).map fun i =>
            pRound q P0 anc (i + 2) ++ gRound q P0 Z anc (i + 1)) ++
          [gRound q P0 Z anc (L - 1), gRound q P0 Z anc L] ++
          (((List.range cMax).reverse).map fun i =>
            cRound q P0 Z anc (i + 1) ++
              if i + 1 + 1 ≤ L - 1 then pRound q P0 anc (i + 1 + 1) else []) ++
          [pRound q P0 anc 1]) = (q - 1) + 3 * draperAncCount q := by
      simp only [LayeredCircuit.gateCount_append, hfwd_sum, hbwd_sum, hc_full,
        LayeredCircuit.gateCount_cons, LayeredCircuit.gateCount_nil, hp_len, hg_len, add_zero]
      omega
    rw [htot]
    have hanc : draperAncCount q ≤ q - L - 1 := draperAncCount_le_sub q hq
    have hLle : L ≤ q - 1 := by
      have : L < 2 ^ L := Nat.lt_two_pow_self
      omega
    change q - 1 + 3 * draperAncCount q ≤ 4 * q - 3 * L - 4
    omega

theorem draperPrefixCircuit_toffoliCount_le_four (q : ℕ) (P0 Z anc : List ℕ) :
    LayeredCircuit.toffoliCount (draperPrefixCircuit q P0 Z anc) ≤ 4 * q := by
  by_cases hq : 2 ≤ q
  · have := draperPrefixCircuit_toffoliCount_le hq P0 Z anc; omega
  · have hL : Nat.log 2 q = 0 := by
      cases q with
      | zero => simp
      | succ q =>
        have hq0 : q = 0 := by omega
        subst hq0; simp
    simp [draperPrefixCircuit, hL]

/-- The per-layer `hasToffoli` mask of `draperPrefixCircuit` depends only on `q` (independent of
wire lists). -/
theorem draperPrefixCircuit_hasToffoli_map (q : ℕ) (P0 Z anc P0' Z' anc' : List ℕ) :
    (draperPrefixCircuit q P0 Z anc).map RevLayer.hasToffoli =
      (draperPrefixCircuit q P0' Z' anc').map RevLayer.hasToffoli := by
  have hp (t : ℕ) : RevLayer.hasToffoli (pRound q P0 anc t) =
      RevLayer.hasToffoli (pRound q P0' anc' t) := by
    simp [RevLayer.hasToffoli_eq_any, pRound, Function.comp_def]
  have hg (s : ℕ) : RevLayer.hasToffoli (gRound q P0 Z anc s) =
      RevLayer.hasToffoli (gRound q P0' Z' anc' s) := by
    simp [RevLayer.hasToffoli_eq_any, gRound, Function.comp_def]
  have hc (t : ℕ) : RevLayer.hasToffoli (cRound q P0 Z anc t) =
      RevLayer.hasToffoli (cRound q P0' Z' anc' t) := by
    simp [RevLayer.hasToffoli_eq_any, cRound, Function.comp_def]
  unfold draperPrefixCircuit
  dsimp only
  by_cases h0 : Nat.log 2 q = 0
  · rw [ite_eq_left h0, ite_eq_left h0]
  · rw [ite_eq_right h0, ite_eq_right h0]
    by_cases h1 : Nat.log 2 q = 1
    · rw [ite_eq_left h1, ite_eq_left h1]
      split_ifs <;> simp [hg, hc]
    · rw [ite_eq_right h1, ite_eq_right h1]
      simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def,
        RevLayer.hasToffoli_append, hp, hg, hc]
      congr 2
      refine List.map_congr_left fun i _ => ?_
      split_ifs <;> simp [hp]

/-! ### 4-phase commutation reduction of `draperPrefixCircuit` -/

/-- Wire-disjoint commutation reduction: executing `draperPrefixCircuit q P0 Z anc` yields the
exact same computational basis state as the sequential 4-phase circuit
`pFwd ++ gAll ++ cAll ++ pBwd`. -/
theorem exec_draper_eq_four_phase {W q : ℕ} {P0 Z anc : List ℕ}
    (hP0 : q ≤ P0.length) (hZ : q + 1 ≤ Z.length) (hanc : draperAncCount q ≤ anc.length)
    (hnd : (P0 ++ Z ++ anc).Nodup) (x : Fin W → Bool) :
    let L := Nat.log 2 q
    let pFwd : LayeredCircuit := (List.range (L - 1)).map fun i => pRound q P0 anc (i + 1)
    let gAll : LayeredCircuit := (List.range L).map fun i => gRound q P0 Z anc (i + 1)
    let cAll : LayeredCircuit := ((List.range L).reverse).map fun i => cRound q P0 Z anc (i + 1)
    let pBwd : LayeredCircuit := ((List.range (L - 1)).reverse).map fun i => pRound q P0 anc (i + 1)
    LayeredCircuit.exec (draperPrefixCircuit q P0 Z anc) x =
      LayeredCircuit.exec (pFwd ++ gAll ++ cAll ++ pBwd) x := by
  dsimp only
  set L := Nat.log 2 q
  have hcomm_pg (t s : ℕ) (ht1 : 1 ≤ t) (htL : t < L) (hs1 : 1 ≤ s) (hslt : s < t)
      (y : Fin W → Bool) :
      LayeredCircuit.exec [pRound q P0 anc t] (LayeredCircuit.exec [gRound q P0 Z anc s] y) =
      LayeredCircuit.exec [gRound q P0 Z anc s] (LayeredCircuit.exec [pRound q P0 anc t] y) := by
    refine LayeredCircuit.exec_comm_of_disjoint ?_ y
    intro w hwP hwG
    simp only [LayeredCircuit.wires_cons, LayeredCircuit.wires_nil, List.append_nil] at hwP hwG
    exact pRound_disjoint_gRound hP0 hZ hanc hnd ht1 htL hs1 hslt w hwP hwG
  have hcomm_pc (t r : ℕ) (ht1 : 1 ≤ t) (htL : t < L) (hr1 : 1 ≤ r) (hrlt : r < t)
      (y : Fin W → Bool) :
      LayeredCircuit.exec [cRound q P0 Z anc r] (LayeredCircuit.exec [pRound q P0 anc t] y) =
      LayeredCircuit.exec [pRound q P0 anc t] (LayeredCircuit.exec [cRound q P0 Z anc r] y) := by
    refine LayeredCircuit.exec_comm_of_disjoint ?_ y
    intro w hwC hwP
    simp only [LayeredCircuit.wires_cons, LayeredCircuit.wires_nil, List.append_nil] at hwC hwP
    exact pRound_disjoint_cRound hP0 hZ hanc hnd ht1 htL hr1 hrlt w hwP hwC
  have hcomm_p_glist (t k : ℕ) (ht1 : 1 ≤ t) (htL : t < L) (hkt : k < t) (y : Fin W → Bool) :
      LayeredCircuit.exec [pRound q P0 anc t]
        (LayeredCircuit.exec ((List.range k).map fun i => gRound q P0 Z anc (i + 1)) y) =
      LayeredCircuit.exec ((List.range k).map fun i => gRound q P0 Z anc (i + 1))
        (LayeredCircuit.exec [pRound q P0 anc t] y) := by
    induction k generalizing y with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, LayeredCircuit.exec_append,
        LayeredCircuit.exec_append, hcomm_pg t (k + 1) ht1 htL (by omega) (by omega),
        ih (by omega) y]
  have hcomm_p_clist (t k : ℕ) (ht1 : 1 ≤ t) (htL : t < L) (hkt : k < t) (y : Fin W → Bool) :
      LayeredCircuit.exec ((List.range k).reverse.map fun i => cRound q P0 Z anc (i + 1))
        (LayeredCircuit.exec [pRound q P0 anc t] y) =
      LayeredCircuit.exec [pRound q P0 anc t]
        (LayeredCircuit.exec
          ((List.range k).reverse.map fun i => cRound q P0 Z anc (i + 1)) y) := by
    induction k generalizing y with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.map_cons,
        LayeredCircuit.exec_cons (cRound q P0 Z anc (k + 1))
          ((List.range k).reverse.map fun i => cRound q P0 Z anc (i + 1)),
        LayeredCircuit.exec_cons (cRound q P0 Z anc (k + 1))
          ((List.range k).reverse.map fun i => cRound q P0 Z anc (i + 1)),
        hcomm_pc t (k + 1) ht1 htL (by omega) (by omega), ih (by omega)]
  unfold draperPrefixCircuit
  dsimp only
  by_cases h0 : L = 0
  · rw [ite_eq_left h0]
    simp [h0]
  · rw [ite_eq_right h0]
    by_cases h1 : L = 1
    · rw [ite_eq_left h1]
      by_cases h3 : 3 ≤ q
      · rw [ite_eq_left h3]
        simp [h1, List.range_succ]
      · rw [ite_eq_right h3]
        have hc0 : cRound q P0 Z anc 1 = [] := by simp [cRound]; omega
        simp only [h1, Nat.sub_self, List.range_zero, List.range_one, List.reverse_nil,
          List.reverse_singleton, List.map_nil, List.map_cons, List.nil_append, List.append_nil,
          List.singleton_append, Nat.zero_add, hc0]
        rw [LayeredCircuit.exec_cons (gRound q P0 Z anc 1) [[]], LayeredCircuit.exec_singleton_nil]
    · rw [ite_eq_right h1]
      have hLge : 2 ≤ L := by omega
      have hfwd_ind (k : ℕ) (hk : k ≤ L - 2) (y : Fin W → Bool) :
          LayeredCircuit.exec ((List.range k).map fun i =>
              pRound q P0 anc (i + 2) ++ gRound q P0 Z anc (i + 1)) y =
          LayeredCircuit.exec ((List.range k).map fun i => gRound q P0 Z anc (i + 1))
            (LayeredCircuit.exec ((List.range k).map fun i => pRound q P0 anc (i + 2)) y) := by
        induction k generalizing y with
        | zero => simp
        | succ k ih =>
          rw [List.range_succ, List.map_append, List.map_singleton, LayeredCircuit.exec_append,
            ih (by omega) y, LayeredCircuit.exec_singleton_append,
            hcomm_p_glist (k + 2) k (by omega) (by omega) (by omega),
            List.map_append, List.map_singleton, LayeredCircuit.exec_append,
            List.map_append, List.map_singleton, LayeredCircuit.exec_append]
      have hfwd_all (y : Fin W → Bool) :
          LayeredCircuit.exec ([pRound q P0 anc 1] ++
            ((List.range (L - 2)).map fun i =>
              pRound q P0 anc (i + 2) ++ gRound q P0 Z anc (i + 1)) ++
            [gRound q P0 Z anc (L - 1), gRound q P0 Z anc L]) y =
          LayeredCircuit.exec (((List.range (L - 1)).map fun i => pRound q P0 anc (i + 1)) ++
            ((List.range L).map fun i => gRound q P0 Z anc (i + 1))) y := by
        rw [LayeredCircuit.exec_append, LayeredCircuit.exec_append, hfwd_ind (L - 2) le_rfl,
          LayeredCircuit.exec_append]
        have hp_eq : [pRound q P0 anc 1] ++
            ((List.range (L - 2)).map fun i => pRound q P0 anc (i + 2)) =
            (List.range (L - 1)).map fun i => pRound q P0 anc (i + 1) := by
          have h1' : L - 1 = (L - 2) + 1 := by omega
          conv_rhs => rw [h1', List.range_succ_eq_map, List.map_cons, List.map_map]
          simp only [List.singleton_append, List.cons.injEq, true_and]
          refine List.map_congr_left fun i _ => ?_
          simp [Nat.add_assoc]
        have hg_eq : ((List.range (L - 2)).map fun i => gRound q P0 Z anc (i + 1)) ++
            [gRound q P0 Z anc (L - 1), gRound q P0 Z anc L] =
            (List.range L).map fun i => gRound q P0 Z anc (i + 1) := by
          have h1' : L = (L - 2) + 1 + 1 := by omega
          have h2' : L - 2 + 1 = L - 1 := by omega
          have h3' : L - 1 + 1 = L := by omega
          conv_rhs => rw [h1', List.range_succ, List.map_append, List.map_singleton,
            List.range_succ, List.map_append, List.map_singleton]
          rw [h2', h3']
          simp [List.append_assoc]
        rw [← LayeredCircuit.exec_append [pRound q P0 anc 1], hp_eq,
          ← LayeredCircuit.exec_append _ [gRound q P0 Z anc (L - 1), gRound q P0 Z anc L], hg_eq]
      have hbwd_ind (k : ℕ) (hk : k ≤ L - 2) (y : Fin W → Bool) :
          LayeredCircuit.exec (((List.range k).reverse).map fun i =>
              cRound q P0 Z anc (i + 1) ++
                if i + 1 + 1 ≤ L - 1 then pRound q P0 anc (i + 1 + 1) else []) y =
          LayeredCircuit.exec (((List.range k).reverse).map fun i => pRound q P0 anc (i + 2))
            (LayeredCircuit.exec (((List.range k).reverse).map fun i =>
              cRound q P0 Z anc (i + 1)) y) := by
        induction k generalizing y with
        | zero => simp
        | succ k ih =>
          rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
            List.map_cons,
            LayeredCircuit.exec_cons (cRound q P0 Z anc (k + 1) ++ _)
              ((List.range k).reverse.map _),
            ite_eq_left (show k + 1 + 1 ≤ L - 1 by omega), LayeredCircuit.exec_singleton_append,
            ih (by omega), hcomm_p_clist (k + 2) k (by omega) (by omega) (by omega),
            List.map_cons,
            LayeredCircuit.exec_cons (pRound q P0 anc (k + 2))
              ((List.range k).reverse.map fun i => pRound q P0 anc (i + 2)),
            List.map_cons,
            LayeredCircuit.exec_cons (cRound q P0 Z anc (k + 1))
              ((List.range k).reverse.map fun i => cRound q P0 Z anc (i + 1))]
      set cMax := if 3 * 2 ^ (L - 1) ≤ q then L else L - 1
      have hbwd_all (y : Fin W → Bool) :
          LayeredCircuit.exec ((((List.range cMax).reverse).map fun i =>
              cRound q P0 Z anc (i + 1) ++
                if i + 1 + 1 ≤ L - 1 then pRound q P0 anc (i + 1 + 1) else []) ++
            [pRound q P0 anc 1]) y =
          LayeredCircuit.exec ((((List.range L).reverse).map fun i => cRound q P0 Z anc (i + 1)) ++
            (((List.range (L - 1)).reverse).map fun i => pRound q P0 anc (i + 1))) y := by
        have hp_bwd : (((List.range (L - 2)).reverse).map fun i => pRound q P0 anc (i + 2)) ++
            [pRound q P0 anc 1] =
            ((List.range (L - 1)).reverse).map fun i => pRound q P0 anc (i + 1) := by
          have h1' : L - 1 = (L - 2) + 1 := by omega
          conv_rhs => rw [h1', List.range_succ_eq_map, List.reverse_cons, List.map_append,
            List.map_singleton, ← List.map_reverse, List.map_map]
          rfl
        have hL1 : L - 1 = (L - 2) + 1 := by omega
        have hL2 : L = (L - 1) + 1 := by omega
        have hsplit_Lm1 (z : Fin W → Bool) :
            LayeredCircuit.exec (((List.range (L - 1)).reverse).map fun i =>
              cRound q P0 Z anc (i + 1) ++
                if i + 1 + 1 ≤ L - 1 then pRound q P0 anc (i + 1 + 1) else []) z =
            LayeredCircuit.exec
              (((List.range (L - 2)).reverse).map fun i => pRound q P0 anc (i + 2))
              (LayeredCircuit.exec (((List.range (L - 1)).reverse).map fun i =>
                cRound q P0 Z anc (i + 1)) z) := by
          have hstep1 : (((List.range (L - 1)).reverse).map fun i =>
              cRound q P0 Z anc (i + 1) ++
                if i + 1 + 1 ≤ L - 1 then pRound q P0 anc (i + 1 + 1) else []) =
              cRound q P0 Z anc (L - 1) ::
              (((List.range (L - 2)).reverse).map fun i =>
                cRound q P0 Z anc (i + 1) ++
                  if i + 1 + 1 ≤ L - 1 then pRound q P0 anc (i + 1 + 1) else []) := by
            have hr : (List.range (L - 1)).reverse = (L - 2) :: (List.range (L - 2)).reverse := by
              conv_lhs => rw [hL1, List.range_succ, List.reverse_append, List.reverse_singleton,
                List.singleton_append]
            rw [hr, List.map_cons, ← hL1, ite_eq_right (show ¬(L - 1 + 1 ≤ L - 1) by omega),
              List.append_nil]
          have hstep2 : (((List.range (L - 1)).reverse).map fun i => cRound q P0 Z anc (i + 1)) =
              cRound q P0 Z anc (L - 1) ::
              (((List.range (L - 2)).reverse).map fun i => cRound q P0 Z anc (i + 1)) := by
            have hr : (List.range (L - 1)).reverse = (L - 2) :: (List.range (L - 2)).reverse := by
              conv_lhs => rw [hL1, List.range_succ, List.reverse_append, List.reverse_singleton,
                List.singleton_append]
            rw [hr, List.map_cons, ← hL1]
          rw [hstep1, hstep2,
            LayeredCircuit.exec_cons (cRound q P0 Z anc (L - 1))
              ((List.range (L - 2)).reverse.map _),
            LayeredCircuit.exec_cons (cRound q P0 Z anc (L - 1))
              ((List.range (L - 2)).reverse.map _),
            hbwd_ind (L - 2) le_rfl]
        simp only [cMax]
        split_ifs with h3'
        · rw [LayeredCircuit.exec_append _ [pRound q P0 anc 1]]
          have hstepL : (((List.range L).reverse).map fun i =>
              cRound q P0 Z anc (i + 1) ++
                if i + 1 + 1 ≤ L - 1 then pRound q P0 anc (i + 1 + 1) else []) =
              cRound q P0 Z anc L ::
              (((List.range (L - 1)).reverse).map fun i =>
                cRound q P0 Z anc (i + 1) ++
                  if i + 1 + 1 ≤ L - 1 then pRound q P0 anc (i + 1 + 1) else []) := by
            have hr : (List.range L).reverse = (L - 1) :: (List.range (L - 1)).reverse := by
              conv_lhs => rw [hL2, List.range_succ, List.reverse_append, List.reverse_singleton,
                List.singleton_append]
            rw [hr, List.map_cons, ← hL2, ite_eq_right (show ¬(L + 1 ≤ L - 1) by omega),
              List.append_nil]
          have hstepC : (((List.range L).reverse).map fun i => cRound q P0 Z anc (i + 1)) =
              cRound q P0 Z anc L ::
              (((List.range (L - 1)).reverse).map fun i => cRound q P0 Z anc (i + 1)) := by
            have hr : (List.range L).reverse = (L - 1) :: (List.range (L - 1)).reverse := by
              conv_lhs => rw [hL2, List.range_succ, List.reverse_append, List.reverse_singleton,
                List.singleton_append]
            rw [hr, List.map_cons, ← hL2]
          rw [hstepL,
            LayeredCircuit.exec_cons (cRound q P0 Z anc L) ((List.range (L - 1)).reverse.map _),
            hsplit_Lm1, ← LayeredCircuit.exec_append _ [pRound q P0 anc 1], hp_bwd,
            LayeredCircuit.exec_append, hstepC,
            LayeredCircuit.exec_cons (cRound q P0 Z anc L) ((List.range (L - 1)).reverse.map _)]
        · have hcL0 : cRound q P0 Z anc L = [] := by
            have hdiv_lt : q / 2 ^ (L - 1) < 3 := by
              by_contra hge
              exact h3' ((Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mp (by omega))
            have hcnt : (q / 2 ^ (L - 1) - 1) / 2 = 0 := by omega
            simp [cRound, hcnt]
          have hstepC : (((List.range L).reverse).map fun i => cRound q P0 Z anc (i + 1)) =
              cRound q P0 Z anc L ::
              (((List.range (L - 1)).reverse).map fun i => cRound q P0 Z anc (i + 1)) := by
            have hr : (List.range L).reverse = (L - 1) :: (List.range (L - 1)).reverse := by
              conv_lhs => rw [hL2, List.range_succ, List.reverse_append, List.reverse_singleton,
                List.singleton_append]
            rw [hr, List.map_cons, ← hL2]
          rw [LayeredCircuit.exec_append _ [pRound q P0 anc 1], hsplit_Lm1,
            ← LayeredCircuit.exec_append _ [pRound q P0 anc 1], hp_bwd,
            LayeredCircuit.exec_append, hstepC,
            LayeredCircuit.exec_cons (cRound q P0 Z anc L) ((List.range (L - 1)).reverse.map _),
            hcL0, LayeredCircuit.exec_singleton_nil]
      rw [LayeredCircuit.exec_append _ [pRound q P0 anc 1],
        LayeredCircuit.exec_append _ (((List.range cMax).reverse).map _),
        ← LayeredCircuit.exec_append (((List.range cMax).reverse).map _) [pRound q P0 anc 1],
        hbwd_all, hfwd_all]
      simp only [LayeredCircuit.exec_append]

end Papers.arxiv_2604_09847
