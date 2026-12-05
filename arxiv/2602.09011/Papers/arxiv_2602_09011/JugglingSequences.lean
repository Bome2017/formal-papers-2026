module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henry Ashley, Håvard Bakke Bjerkevik,
   Justin Curry, Riley Decker, Robert Green, "Counting Barcodes with the same Betti Curve",
   arXiv:2602.09011, https://arxiv.org/abs/2602.09011v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_09011.Barcodes
public import Mathlib.Data.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Magic Juggling Sequences, Barcode Differential, and Truncation

This module formalizes Section 2.4 and Section 3 (Definitions 3.1–3.3 and Lemma 3.4) of
*Counting Barcodes with the same Betti Curve* (`arXiv:2602.09011v1`) under standard Lean axioms:
zero-padded integer juggling states and magic juggling sequences, the entrywise characterization
of valid magic juggling sequences, finiteness of juggling sequence fibers with prescribed
endpoints, the differential $\delta(\beta)$ of a Betti curve, the $i$-truncation $\tau_i(B)$ of a
barcode, the juggling map $\sigma(B)$, its boundary and multiplicity-extraction identities, and the
$j = 0$ counterexample to Lemma 3.4(iii).

## Main declarations

* `Papers.arxiv_2602_09011.JugglingState`, `Papers.arxiv_2602_09011.IsJugglingState`,
  `Papers.arxiv_2602_09011.IsValidTransition`, `Papers.arxiv_2602_09011.IsMagicJugglingSeq`:
  zero-padded integer juggling states (`ℕ →₀ ℤ`) and valid magic juggling sequences.
* `Papers.arxiv_2602_09011.isMagicJugglingSeq_iff` and
  `Papers.arxiv_2602_09011.isMagicJugglingSeq_iff_of_isJugglingState`: entrywise characterizations
  of magic juggling sequences via constant total ball count and $s^{i-1}_{k+1} \le s^i_k$.
* `Papers.arxiv_2602_09011.MagicJugglingSeq` and `Papers.arxiv_2602_09011.MagicJugglingSeqLe`:
  subtypes of magic juggling sequences with fixed endpoints or bounded initial support, together
  with `instFintypeMagicJugglingSeq`.
* `Papers.arxiv_2602_09011.bettiDiff`, `Papers.arxiv_2602_09011.bettiDiffState`,
  `Papers.arxiv_2602_09011.truncateBarcode`, and
  `Papers.arxiv_2602_09011.jugglingSeqOfBarcode`: the differential $\delta(\beta)$,
  $i$-truncation $\tau_i(B)$, and juggling map $\sigma(B)$.
* `Papers.arxiv_2602_09011.jugglingSeqOfBarcode_zero`,
  `Papers.arxiv_2602_09011.jugglingSeqOfBarcode_last`,
  `Papers.arxiv_2602_09011.jugglingSeqOfBarcode_succ_sub`, and
  `Papers.arxiv_2602_09011.jugglingSeqOfBarcode_sub_of_pos`: boundary identities and multiplicity
  extraction $s^i_j - s^{i-1}_{j+1} = b_{i, i+j}$ for $j \ge 1$.
* `Papers.arxiv_2602_09011.jugglingSeqOfBarcode_j_zero_eq` and
  `Papers.arxiv_2602_09011.lemma_bijection_j_zero_counterexample`: general $j = 0$
  formula and counterexample for Lemma 3.4(iii) at $j = 0$.

## Source correspondence

`arxiv-version-v1.tex`:
* `\label{sec_juggling}`: Definition 2.8 (`JugglingState`, `IsJugglingState`,
  `IsValidTransition`, `IsMagicJugglingSeq`), Observation 2.9 (`\label{obs_valid_sequence}`,
  `isMagicJugglingSeq_iff`, `isMagicJugglingSeq_iff_of_isJugglingState`), and Definition 2.10
  (`MagicJugglingSeq`, `MagicJugglingSeqLe`).
* `\label{sec:bijection}`: Definition 3.1 (`bettiDiff`, `bettiDiffState`), Definition 3.2
  (`truncateBarcode`), Definition 3.3 (`jugglingSeqOfBarcode`), and Lemma 3.4
  (`\label{lemma_bijection}`, `jugglingSeqOfBarcode_zero`, `truncateBarcode_self_eq_zero`,
  `jugglingSeqOfBarcode_last`, `jugglingSeqOfBarcode_succ_sub`, `jugglingSeqOfBarcode_sub_of_pos`).

## Formalization notes

* Index-range note for Lemma 3.4(iii) (`\label{lemma_bijection}` in `arXiv:2602.09011v1`):
  the paper states $s^i_j - s^{i-1}_{j+1} = b_{i, i+j}$ for $i \in \{1, \ldots, n\}$ and all
  $j \ge 0$, using the convention $s^i_k = 0$ for $k < 1$. At $j = 0$, $s^i_0 = 0$ while
  $s^{i-1}_1 = \delta(\barc^{i-1})_1$ counts bars starting at $i$, so
  $s^i_0 - s^{i-1}_1 = -(\text{bars starting at } i) \le 0$ whereas $b_{i, i} = 0$ because
  half-open intervals $[a, b)$ satisfy $a < b$. The identity holds for all $j \ge 1$
  (`jugglingSeqOfBarcode_succ_sub`, `jugglingSeqOfBarcode_sub_of_pos`), and the $j = 0$ boundary
  case is recorded in `jugglingSeqOfBarcode_j_zero_eq` and `lemma_bijection_j_zero_counterexample`.
-/

public section

namespace Papers.arxiv_2602_09011

open Multiset

/-! ### Juggling States and Magic Juggling Sequences -/

/-- A zero-padded integer juggling state `⟨s₀, s₁, ...⟩`, where 0-indexed `k : ℕ` corresponds
to 1-indexed entry `s_{k+1}`. -/
abbrev JugglingState : Type := ℕ →₀ ℤ

/-- A vector `s : ℕ →₀ ℤ` is a juggling state when the sum of its entries is nonnegative. -/
@[expose] def IsJugglingState (s : JugglingState) : Prop :=
  0 ≤ s.sum fun _ v ↦ v

theorem isJugglingState_def (s : JugglingState) :
    IsJugglingState s ↔ 0 ≤ s.sum fun _ v ↦ v := Iff.rfl

/-- A valid magic juggling transition from `s` to `s'` redistributes the `s 0` balls at the
bottom height into nonnegative throws `t k` at height `k + 1`, shifting existing balls down. -/
@[expose] def IsValidTransition (s s' : JugglingState) : Prop :=
  ∃ t : ℕ →₀ ℕ, (t.sum fun _ v ↦ (v : ℤ)) = s 0 ∧ ∀ k : ℕ, s' k = s (k + 1) + (t k : ℤ)

/-- A sequence `S` of `n + 1` juggling states is a magic juggling sequence of length `n` when
every state has nonnegative total sum and consecutive states are related by valid transitions. -/
@[expose] def IsMagicJugglingSeq (n : ℕ) (S : Fin (n + 1) → JugglingState) : Prop :=
  (∀ i : Fin (n + 1), IsJugglingState (S i)) ∧
    ∀ i : Fin n, IsValidTransition (S i.castSucc) (S i.succ)

/-- Express the sum of a finitely supported integer state vanishing from `N` onward as a finite
range sum over `Finset.range N`. -/
theorem finsupp_sum_eq_sum_range (s : JugglingState) {N : ℕ}
    (hN : ∀ k : ℕ, N ≤ k → s k = 0) :
    s.sum (fun _ v ↦ v) = ∑ k ∈ Finset.range N, s k := by
  refine Finsupp.sum_of_support_subset s (fun k hk ↦ ?_) _ (fun _ _ ↦ rfl)
  rw [Finset.mem_range]; by_contra hlt
  exact Finsupp.mem_support_iff.mp hk (hN k (not_lt.mp hlt))

private lemma finsupp_nat_sum_eq_sum_range (t : ℕ →₀ ℕ) {N : ℕ}
    (hN : ∀ k : ℕ, N ≤ k → t k = 0) :
    t.sum (fun _ v ↦ (v : ℤ)) = ∑ k ∈ Finset.range N, (t k : ℤ) := by
  refine Finsupp.sum_of_support_subset t (fun k hk ↦ ?_) _ (fun _ _ ↦ rfl)
  rw [Finset.mem_range]; by_contra hlt
  exact Finsupp.mem_support_iff.mp hk (hN k (not_lt.mp hlt))

private lemma shift_add_sum_eq (s s' : JugglingState) (t : ℕ →₀ ℕ)
    (ht_eq : ∀ k : ℕ, s' k = s (k + 1) + (t k : ℤ)) :
    s'.sum (fun _ v ↦ v) + s 0 = s.sum (fun _ v ↦ v) + t.sum (fun _ v ↦ (v : ℤ)) := by
  have hbound : ∀ (u : ℕ →₀ ℤ) (M : Finset ℕ), u.support ⊆ M →
      ∀ k : ℕ, M.sup (fun x ↦ x) + 2 ≤ k → u k = 0 := fun u M hM k hk ↦ by
    by_contra h
    have := Finset.le_sup (s := M) (f := fun x : ℕ ↦ x) (hM (Finsupp.mem_support_iff.mpr h)); omega
  let M : Finset ℕ := s.support ∪ s'.support ∪ t.support
  let N : ℕ := M.sup (fun x ↦ x) + 2
  have hsN := hbound s M (fun _ h ↦ Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hs'N := hbound s' M (fun _ h ↦ Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have htN : ∀ k : ℕ, N ≤ k → t k = 0 := fun k hk ↦ by
    by_contra h
    have := Finset.le_sup (s := M) (f := fun x : ℕ ↦ x)
      (Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr h)); omega
  rw [finsupp_sum_eq_sum_range s' hs'N,
    finsupp_sum_eq_sum_range s (N := N + 1) (fun k hk ↦ hsN k (by omega)),
    Finset.sum_range_succ' (fun k ↦ s k) N, finsupp_nat_sum_eq_sum_range t htN]
  simp_rw [ht_eq]; rw [Finset.sum_add_distrib]; ring

/-- Entrywise characterization of a single valid magic juggling transition: `s'` has the same
total entry sum as `s` and satisfies `s (k + 1) ≤ s' k` for all `k`. -/
theorem isValidTransition_iff (s s' : JugglingState) :
    IsValidTransition s s' ↔
      s'.sum (fun _ v ↦ v) = s.sum (fun _ v ↦ v) ∧ ∀ k : ℕ, s (k + 1) ≤ s' k := by
  constructor
  · rintro ⟨t, ht_sum, ht_eq⟩
    have h := shift_add_sum_eq s s' t ht_eq
    exact ⟨by linarith, fun k ↦ by rw [ht_eq k]; omega⟩
  · rintro ⟨hsum, hle⟩
    let supp : Finset ℕ := s'.support ∪ s.support.image (· - 1)
    let t : ℕ →₀ ℕ := Finsupp.onFinset supp (fun k ↦ (s' k - s (k + 1)).toNat) (fun k hk ↦ by
      rw [Finset.mem_union, Finset.mem_image]
      by_cases hs' : s' k = 0
      · right; refine ⟨k + 1, Finsupp.mem_support_iff.mpr fun h0 ↦ ?_, by omega⟩
        simp [hs', h0] at hk
      · exact Or.inl (Finsupp.mem_support_iff.mpr hs'))
    have ht_eq : ∀ k : ℕ, s' k = s (k + 1) + (t k : ℤ) := fun k ↦ by
      have hk := hle k; simp only [t, Finsupp.onFinset_apply]; omega
    have h := shift_add_sum_eq s s' t ht_eq
    exact ⟨t, by linarith, ht_eq⟩

/-- Entrywise characterization of magic juggling sequences: `S` is a magic juggling sequence if
and only if `S 0` is a juggling state, all states have the same entry sum, and
`S i (k + 1) ≤ S (i + 1) k` for every step `i` and height `k`. -/
theorem isMagicJugglingSeq_iff {n : ℕ} (S : Fin (n + 1) → JugglingState) :
    IsMagicJugglingSeq n S ↔
      IsJugglingState (S 0) ∧
        (∀ i j : Fin (n + 1), (S i).sum (fun _ v ↦ v) = (S j).sum (fun _ v ↦ v)) ∧
        (∀ (i : Fin n) (k : ℕ), S i.castSucc (k + 1) ≤ S i.succ k) := by
  constructor
  · rintro ⟨hstate, htrans⟩
    have hstep : ∀ i : Fin n,
        (S i.succ).sum (fun _ v ↦ v) = (S i.castSucc).sum (fun _ v ↦ v) :=
      fun i ↦ ((isValidTransition_iff _ _).mp (htrans i)).1
    have hconst0 : ∀ (m : ℕ) (hm : m < n + 1),
        (S ⟨m, hm⟩).sum (fun _ v ↦ v) = (S 0).sum (fun _ v ↦ v) := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ m ih => intro hm; exact (hstep ⟨m, Nat.lt_of_succ_lt_succ hm⟩).trans (ih _)
    exact ⟨hstate 0, fun i j ↦ (hconst0 i.val i.isLt).trans (hconst0 j.val j.isLt).symm,
      fun i k ↦ ((isValidTransition_iff _ _).mp (htrans i)).2 k⟩
  · rintro ⟨h0, hconst, hle⟩
    refine ⟨fun i ↦ ?_, fun i ↦ (isValidTransition_iff _ _).mpr ⟨hconst i.succ i.castSucc, hle i⟩⟩
    rw [isJugglingState_def, hconst i 0]; exact h0

/-- Entrywise characterization of magic juggling sequences for a sequence already consisting of
juggling states. -/
theorem isMagicJugglingSeq_iff_of_isJugglingState {n : ℕ} {S : Fin (n + 1) → JugglingState}
    (hstate : ∀ i : Fin (n + 1), IsJugglingState (S i)) :
    IsMagicJugglingSeq n S ↔
      (∀ i j : Fin (n + 1), (S i).sum (fun _ v ↦ v) = (S j).sum (fun _ v ↦ v)) ∧
        (∀ (i : Fin n) (k : ℕ), S i.castSucc (k + 1) ≤ S i.succ k) := by
  rw [isMagicJugglingSeq_iff]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hstate 0, h⟩⟩

/-- The set `JS(a, b, n)` of magic juggling sequences of length `n` from initial state `a` to
terminal state `b`. -/
abbrev MagicJugglingSeq (a b : JugglingState) (n : ℕ) : Type :=
  {S : Fin (n + 1) → JugglingState // IsMagicJugglingSeq n S ∧ S 0 = a ∧ S (Fin.last n) = b}

/-- The set `JS(≤ h, b, n)` of magic juggling sequences of length `n` with terminal state `b`
whose initial state vanishes at all indices `k ≥ h`. -/
abbrev MagicJugglingSeqLe (h : ℕ) (b : JugglingState) (n : ℕ) : Type :=
  {S : Fin (n + 1) → JugglingState //
    IsMagicJugglingSeq n S ∧ (∀ k : ℕ, h ≤ k → S 0 k = 0) ∧ S (Fin.last n) = b}

/-- Lower bound `S 0 (k + i) ≤ S i k` propagated forward along a magic juggling sequence. -/
theorem le_of_isMagicJugglingSeq_upward {n : ℕ} {S : Fin (n + 1) → JugglingState}
    (hS : IsMagicJugglingSeq n S) (i : Fin (n + 1)) (k : ℕ) :
    S 0 (k + i.val) ≤ S i k := by
  have hle := ((isMagicJugglingSeq_iff S).mp hS).2.2
  suffices h : ∀ (m : ℕ) (hm : m < n + 1) (r : ℕ), S 0 (r + m) ≤ S ⟨m, hm⟩ r from
    h i.val i.isLt k
  intro m; induction m with
  | zero => intro _ r; simp
  | succ m ih =>
    intro hm r
    have hidx : r + (m + 1) = (r + 1) + m := by omega
    rw [hidx]; exact (ih (Nat.lt_of_succ_lt hm) (r +
      1)).trans (hle ⟨m, Nat.lt_of_succ_lt_succ hm⟩ r)

/-- Upper bound `S i k ≤ S n (k - (n - i))` propagated backward from the terminal state of a magic
juggling sequence. -/
theorem le_of_isMagicJugglingSeq_downward {n : ℕ} {S : Fin (n + 1) → JugglingState}
    (hS : IsMagicJugglingSeq n S) :
    ∀ (d : ℕ) (i : Fin (n + 1)), n - i.val = d → ∀ (k : ℕ), d ≤ k →
      S i k ≤ S (Fin.last n) (k - d) := by
  have hle := ((isMagicJugglingSeq_iff S).mp hS).2.2
  intro d; induction d with
  | zero =>
    intro i hi k _
    have hilast : i = Fin.last n := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
    subst hilast; simp
  | succ d ih =>
    intro i hi k hk
    let i' : Fin n := ⟨i.val, by omega⟩
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hih := ih i'.succ (by simp [i']; omega) k' (by omega)
    have hidx : k' - d = k' + 1 - (d + 1) := by omega
    rw [hidx] at hih; exact (hle i' k').trans hih

/-- Every intermediate state of a magic juggling sequence vanishes at heights `k ≥ H + n` when
the initial and terminal states vanish from `H` onward. -/
theorem eq_zero_of_isMagicJugglingSeq_large {n : ℕ} {S : Fin (n + 1) → JugglingState}
    (hS : IsMagicJugglingSeq n S) {H : ℕ}
    (h0 : ∀ k : ℕ, H ≤ k → S 0 k = 0) (hn : ∀ k : ℕ, H ≤ k → S (Fin.last n) k = 0)
    (i : Fin (n + 1)) (k : ℕ) (hk : H + n ≤ k) :
    S i k = 0 := by
  have hlow : 0 ≤ S i k := by
    have h := le_of_isMagicJugglingSeq_upward hS i k; rwa [h0 (k + i.val) (by omega)] at h
  have hhigh : S i k ≤ 0 := by
    have h := le_of_isMagicJugglingSeq_downward hS (n - i.val) i rfl k (by omega)
    rwa [hn (k - (n - i.val)) (by omega)] at h
  omega

/-- Existence of a `Fintype` instance on `MagicJugglingSeq a b n`. -/
theorem exists_fintype_magicJugglingSeq (a b : JugglingState) (n : ℕ) :
    Nonempty (Fintype (MagicJugglingSeq a b n)) := by
  classical
  let H : ℕ := max (a.support.sup (fun x ↦ x) + 1) (b.support.sup (fun x ↦ x) + 1)
  let N : ℕ := H + n
  let L : ℤ := - (∑ r ∈ Finset.range N, |a r|)
  let U : ℤ := a.sum (fun _ v ↦ v) - (N : ℤ) * L
  have haH : ∀ k : ℕ, H ≤ k → a k = 0 := fun k hk ↦ by
    by_contra h
    have := Finset.le_sup (s := a.support) (f := fun x : ℕ ↦ x) (Finsupp.mem_support_iff.mpr h)
    omega
  have hbH : ∀ k : ℕ, H ≤ k → b k = 0 := fun k hk ↦ by
    by_contra h
    have := Finset.le_sup (s := b.support) (f := fun x : ℕ ↦ x) (Finsupp.mem_support_iff.mpr h)
    omega
  have hL0 : L ≤ 0 := by
    simp only [L, Left.neg_nonpos_iff]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hlow_all : ∀ (S : MagicJugglingSeq a b n) (i : Fin (n + 1)) (r : ℕ), L ≤ S.1 i r := by
    intro S i r
    have h1 := le_of_isMagicJugglingSeq_upward S.2.1 i r; rw [S.2.2.1] at h1
    by_cases hlt : r + i.val < N
    · have h2 : -|a (r + i.val)| ≤ a (r + i.val) := neg_abs_le _
      have h3 : |a (r + i.val)| ≤ ∑ j ∈ Finset.range N, |a j| :=
        Finset.single_le_sum (f := fun j ↦ |a j|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr hlt)
      linarith
    · have h0 : a (r + i.val) = 0 := haH _ (by omega); linarith
  have hmem : ∀ (S : MagicJugglingSeq a b n) (i : Fin (n + 1)) (k : Fin N),
      S.1 i k.val ∈ Finset.Icc L U := by
    intro S i k; rw [Finset.mem_Icc]; refine ⟨hlow_all S i k.val, ?_⟩
    have hsupp : ∀ r : ℕ, N ≤ r → S.1 i r = 0 :=
      eq_zero_of_isMagicJugglingSeq_large S.2.1
        (fun r hr ↦ by rw [S.2.2.1]; exact haH r hr)
        (fun r hr ↦ by rw [S.2.2.2]; exact hbH r hr) i
    have hsum : ∑ r ∈ Finset.range N, S.1 i r = a.sum (fun _ v ↦ v) := by
      rw [← finsupp_sum_eq_sum_range (S.1 i) hsupp,
        ((isMagicJugglingSeq_iff S.1).mp S.2.1).2.1 i 0, S.2.2.1]
    have hsplit := Finset.add_sum_erase (Finset.range N) (fun r ↦ S.1 i r)
      (Finset.mem_range.mpr k.isLt)
    have hrest : (((Finset.range N).erase k.val).card : ℤ) * L ≤
        ∑ r ∈ (Finset.range N).erase k.val, S.1 i r := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum fun r _ ↦ hlow_all S i r
    have hcard : (((Finset.range N).erase k.val).card : ℤ) ≤ (N : ℤ) := by
      have hc : ((Finset.range N).erase k.val).card ≤ N := by
        rw [Finset.card_erase_of_mem (Finset.mem_range.mpr k.isLt), Finset.card_range]; omega
      exact_mod_cast hc
    have hmul : (N : ℤ) * L ≤ (((Finset.range N).erase k.val).card : ℤ) * L :=
      mul_le_mul_of_nonpos_right hcard hL0
    dsimp only [U]; linarith
  refine ⟨Fintype.ofInjective
    (fun (S : MagicJugglingSeq a b n) (p : Fin (n + 1) × Fin N) ↦
      (⟨S.1 p.1 p.2.val, hmem S p.1 p.2⟩ : Finset.Icc L U))
    fun S₁ S₂ heq ↦ Subtype.ext (funext fun i ↦ Finsupp.ext fun k ↦ ?_)⟩
  by_cases hk : k < N
  · exact congrArg Subtype.val (congrFun heq ⟨i, ⟨k, hk⟩⟩)
  · rw [eq_zero_of_isMagicJugglingSeq_large S₁.2.1 (fun r hr ↦ by rw [S₁.2.2.1]; exact haH r hr)
      (fun r hr ↦ by rw [S₁.2.2.2]; exact hbH r hr) i k (by omega),
      eq_zero_of_isMagicJugglingSeq_large S₂.2.1 (fun r hr ↦ by rw [S₂.2.2.1]; exact haH r hr)
      (fun r hr ↦ by rw [S₂.2.2.2]; exact hbH r hr) i k (by omega)]

/-- Every fiber `MagicJugglingSeq a b n` is finite. -/
noncomputable instance instFintypeMagicJugglingSeq (a b : JugglingState) (n : ℕ) :
    Fintype (MagicJugglingSeq a b n) :=
  Classical.choice (exists_fintype_magicJugglingSeq a b n)

/-! ### Differential, Truncation, and the Barcode-to-Juggling Map -/

/-- Auxiliary integer extension of a Betti curve `β` by `0` outside `Fin n`. -/
@[expose] def bettiValNat {n : ℕ} (β : BettiCurve n) (k : ℕ) : ℤ :=
  if hk : k < n then (β ⟨k, hk⟩ : ℤ) else 0

/-- Embed a finite vector `v : Fin m → ℤ` as a computable zero-padded `JugglingState`. -/
@[expose] def stateOfFin (m : ℕ) (v : Fin m → ℤ) : JugglingState where
  support := (Finset.range m).filter (fun k ↦ if hk : k < m then v ⟨k, hk⟩ ≠ 0 else false)
  toFun k := if hk : k < m then v ⟨k, hk⟩ else 0
  mem_support_toFun k := by
    simp only [Finset.mem_filter, Finset.mem_range]; split_ifs <;> simp_all

@[simp]
theorem stateOfFin_apply (m : ℕ) (v : Fin m → ℤ) (k : ℕ) :
    stateOfFin m v k = if hk : k < m then v ⟨k, hk⟩ else 0 := rfl

/-- The sum of all entries in `stateOfFin m v` equals the finite sum `∑ i : Fin m, v i`. -/
theorem stateOfFin_sum (m : ℕ) (v : Fin m → ℤ) :
    (stateOfFin m v).sum (fun _ x ↦ x) = ∑ i : Fin m, v i := by
  rw [finsupp_sum_eq_sum_range (stateOfFin m v) (N := m) (fun k hk ↦ by simp [Nat.not_lt.mpr hk])]
  have hv : ∑ i : Fin m, v i = ∑ i : Fin m, (if hk : i.val < m then v ⟨i.val, hk⟩ else 0) :=
    Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
  rw [hv, Fin.sum_univ_eq_sum_range (fun k ↦ if hk : k < m then v ⟨k, hk⟩ else 0)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_; have hlt := Finset.mem_range.mp hk; simp [hlt]

/-- The differential `δ(β) : Fin (n + 1) → ℤ` of a Betti curve `β`. -/
@[expose] def bettiDiff {n : ℕ} (β : BettiCurve n) : Fin (n + 1) → ℤ :=
  fun i ↦ bettiValNat β i.val - (if i.val = 0 then 0 else bettiValNat β (i.val - 1))

theorem bettiDiff_def {n : ℕ} (β : BettiCurve n) :
    bettiDiff β =
      fun i ↦ bettiValNat β i.val - (if i.val = 0 then 0 else bettiValNat β (i.val - 1)) :=
  rfl

@[simp]
theorem bettiDiff_zero {n : ℕ} (β : BettiCurve (n + 1)) :
    bettiDiff β 0 = (β 0 : ℤ) := by
  simp [bettiDiff, bettiValNat]

@[simp]
theorem bettiDiff_castSucc_succ {n : ℕ} (β : BettiCurve (n + 1)) (i : Fin n) :
    bettiDiff β i.castSucc.succ = (β i.succ : ℤ) - (β i.castSucc : ℤ) := by
  have h1 : i.val + 1 < n + 1 := by omega
  have h2 : i.val < n + 1 := by omega
  simp [bettiDiff, bettiValNat, h1, h2]
  rfl

@[simp]
theorem bettiDiff_last {n : ℕ} (β : BettiCurve (n + 1)) :
    bettiDiff β (Fin.last (n + 1)) = -(β (Fin.last n) : ℤ) := by
  simp [bettiDiff, bettiValNat]; rfl

/-- The zero-padded juggling state `⟨δ(β)⟩` associated to a Betti curve `β`. -/
@[expose] def bettiDiffState {n : ℕ} (β : BettiCurve n) : JugglingState :=
  stateOfFin (n + 1) (bettiDiff β)

@[simp]
theorem bettiDiffState_sum {n : ℕ} (β : BettiCurve n) :
    (bettiDiffState β).sum (fun _ x ↦ x) = 0 := by
  rw [bettiDiffState, stateOfFin_sum]
  have hv : ∑ i : Fin (n + 1), bettiDiff β i =
      ∑ i : Fin (n + 1), (if hk : i.val < n + 1 then bettiDiff β ⟨i.val, hk⟩ else 0) :=
    Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
  rw [hv,
    Fin.sum_univ_eq_sum_range (fun k ↦ if hk : k < n + 1 then bettiDiff β ⟨k, hk⟩ else 0),
    Finset.sum_range_succ' (fun k ↦ if hk : k < n + 1 then bettiDiff β ⟨k, hk⟩ else 0) n]
  have h0 : (if hk : 0 < n + 1 then bettiDiff β ⟨0, hk⟩ else 0) = bettiValNat β 0 := by
    simp [bettiDiff]
  have htele : ∑ k ∈ Finset.range n,
      (if hk : k + 1 < n + 1 then bettiDiff β ⟨k + 1, hk⟩ else 0) =
      bettiValNat β n - bettiValNat β 0 := by
    rw [← Finset.sum_range_sub (fun k ↦ bettiValNat β k) n]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k + 1 < n + 1 := by have := Finset.mem_range.mp hk; omega
    simp [hk', bettiDiff]
  have hn : bettiValNat β n = 0 := by simp [bettiValNat]
  rw [htele, hn, h0]; ring

/-- The map `β ↦ bettiDiffState β` from Betti curves to juggling states is injective. -/
theorem bettiDiffState_injective (n : ℕ) :
    Function.Injective (bettiDiffState (n := n)) := by
  intro β₁ β₂ h
  have hsum : ∀ (β : BettiCurve n) (m : ℕ) (hm : m < n),
      ∑ k ∈ Finset.range (m + 1), bettiDiffState β k = (β ⟨m, hm⟩ : ℤ) := by
    intro β m; induction m with
    | zero => intro hm; simp [bettiDiffState, bettiDiff, bettiValNat, hm]
    | succ m ih =>
      intro hm; have hm1 : m + 1 < n + 1 := by omega
      rw [Finset.sum_range_succ, ih (Nat.lt_of_succ_lt hm)]
      simp [bettiDiffState, bettiDiff, bettiValNat, hm, hm1, Nat.lt_of_succ_lt hm]
  ext i
  have h1 := congrArg (fun s ↦ ∑ k ∈ Finset.range (i.val + 1), s k) h
  rw [hsum β₁ i.val i.isLt, hsum β₂ i.val i.isLt] at h1; exact_mod_cast h1

/-- Shift an interval `[a, b)` left by `i` steps when `i ≤ a`. -/
@[expose] def Interval.shiftLeft {n : ℕ} (i : ℕ) (I : Interval n) (hi : i ≤ I.birth.val) :
    Interval n :=
  Interval.mk'
    ⟨I.birth.val - i, by have := I.birth.isLt; omega⟩
    ⟨I.death.val - i, by have := I.death.isLt; omega⟩
    (by simp only [Fin.lt_def]; have := I.birth_lt_death; omega)

/-- The `i`-truncation `τᵢ(B)` of a barcode `B`. -/
@[expose] def truncateBarcode {n : ℕ} (i : ℕ) (B : Barcode n) : Barcode n :=
  B.filterMap fun I ↦ if hi : i ≤ I.birth.val then some (I.shiftLeft i hi) else none

@[simp]
theorem truncateBarcode_zero {n : ℕ} (B : Barcode n) : truncateBarcode 0 B = B := by
  have h : (fun I : Interval n ↦
      if hi : 0 ≤ I.birth.val then some (I.shiftLeft 0 hi) else none) = some := by
    funext I; rw [dite_eq_left (Nat.zero_le _)]; congr 1
  rw [truncateBarcode, h, Multiset.filterMap_some]

@[simp]
theorem truncateBarcode_self_eq_zero {n : ℕ} (B : Barcode n) : truncateBarcode n B = 0 := by
  induction B using Multiset.induction_on with
  | empty => simp [truncateBarcode]
  | cons I B ih =>
    have hn : ¬ (n ≤ I.birth.val) := by have := I.birth_lt_death; have := I.death.isLt; omega
    dsimp only [truncateBarcode] at ih ⊢; rw [Multiset.filterMap_cons]; simp [hn, ih]

@[simp]
theorem truncateBarcode_add {n : ℕ} (i : ℕ) (B₁ B₂ : Barcode n) :
    truncateBarcode i (B₁ + B₂) = truncateBarcode i B₁ + truncateBarcode i B₂ := by
  simp [truncateBarcode, Multiset.filterMap_add]

theorem truncateBarcode_singleton {n : ℕ} (i : ℕ) (I : Interval n) :
    truncateBarcode i ({I} : Barcode n) =
      if hi : i ≤ I.birth.val then {I.shiftLeft i hi} else 0 := by
  rw [truncateBarcode, ← Multiset.cons_zero, Multiset.filterMap_cons, Multiset.filterMap_zero]
  by_cases hi : i ≤ I.birth.val <;> simp [hi]

/-- The juggling map `σ` sending a barcode `B` to `(⟨δ(τ₀(B))⟩, ..., ⟨δ(τₙ(B))⟩)`. -/
@[expose] def jugglingSeqOfBarcode {n : ℕ} (B : Barcode n) : Fin (n + 1) → JugglingState :=
  fun i ↦ bettiDiffState (bettiCurve (truncateBarcode i.val B))

@[simp]
theorem jugglingSeqOfBarcode_zero {n : ℕ} (B : Barcode n) :
    jugglingSeqOfBarcode B 0 = bettiDiffState (bettiCurve B) := by
  simp [jugglingSeqOfBarcode]

@[simp]
theorem jugglingSeqOfBarcode_last {n : ℕ} (B : Barcode n) :
    jugglingSeqOfBarcode B (Fin.last n) = 0 := by
  simp only [jugglingSeqOfBarcode, Fin.val_last, truncateBarcode_self_eq_zero, bettiCurve_zero]
  ext k; simp [bettiDiffState, bettiDiff, bettiValNat]

private lemma card_filter_eq_sum_ite {n : ℕ} (B : Barcode n)
    (r : Interval n → Prop) [DecidablePred r] :
    ((B.filter r).card : ℤ) = (B.map fun I ↦ if r I then (1 : ℤ) else 0).sum := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons I B ih => by_cases hr : r I <;> simp [hr, ih, add_comm]

private lemma multiset_indicator_identity {n : ℕ} (B : Barcode n) (f g : Interval n → ℤ)
    (hfg : ∀ I : Interval n, f I = g I) :
    (B.map f).sum = (B.map g).sum := by
  congr 1; exact Multiset.map_congr rfl fun I _ ↦ hfg I

private lemma bettiValNat_bettiCurve_truncate {n : ℕ} (i m : ℕ) (B : Barcode n) :
    bettiValNat (bettiCurve (truncateBarcode i B)) m =
      ((B.filter (fun I ↦
        i ≤ I.birth.val ∧ I.birth.val ≤ i + m ∧ i + m < I.death.val)).card : ℤ) := by
  induction B using Multiset.induction_on with
  | empty => simp [truncateBarcode, bettiValNat]
  | cons I B ih =>
    by_cases hi : i ≤ I.birth.val
    · have htr : truncateBarcode i (I ::ₘ B) = I.shiftLeft i hi ::ₘ truncateBarcode i B := by
        simp [truncateBarcode, hi]
      rw [htr]
      by_cases hm : m < n
      · simp only [bettiValNat, hm, ↓reduceDIte, bettiCurve_cons, Multiset.filter_cons] at ih ⊢
        by_cases hc : (I.shiftLeft i hi).contains ⟨m, hm⟩ <;>
          by_cases hp : i ≤ I.birth.val ∧ I.birth.val ≤ i + m ∧ i + m < I.death.val
        · simp only [hc, ↓reduceIte, hp, true_and, Multiset.singleton_add, Multiset.card_cons,
            Nat.cast_add, Nat.cast_one]; linarith
        · exfalso; simp only [Interval.contains_def, Interval.shiftLeft, Interval.mk'_birth,
            Interval.mk'_death, Fin.le_def, Fin.lt_def, Fin.val_castSucc] at hc; omega
        · exfalso; simp only [Interval.contains_def, Interval.shiftLeft, Interval.mk'_birth,
            Interval.mk'_death, Fin.le_def, Fin.lt_def, Fin.val_castSucc] at hc; omega
        · simp only [hc, ↓reduceIte, hp, zero_add]; exact ih
      · have hnot : ¬ (i ≤ I.birth.val ∧ I.birth.val ≤ i + m ∧ i + m < I.death.val) := by
          have := I.death.isLt; omega
        simp only [bettiValNat, hm, ↓reduceDIte, Multiset.filter_cons, hnot, ↓reduceIte,
          zero_add] at ih ⊢; exact ih
    · have htr : truncateBarcode i (I ::ₘ B) = truncateBarcode i B := by simp [truncateBarcode, hi]
      have hnot : ¬ (i ≤ I.birth.val ∧ I.birth.val ≤ i + m ∧ i + m < I.death.val) := by omega
      simp only [htr, Multiset.filter_cons, hnot, ↓reduceIte, zero_add]; exact ih

/-- The bottom entry `jugglingSeqOfBarcode B i 0` counts bars in `B` born at `i`. -/
theorem jugglingSeqOfBarcode_apply_zero {n : ℕ} (B : Barcode n) (i : Fin (n + 1)) :
    jugglingSeqOfBarcode B i 0 =
      ((B.filter fun I ↦ I.birth.val = i.val).card : ℤ) := by
  have h0 : 0 < n + 1 := Nat.zero_lt_succ n
  simp only [jugglingSeqOfBarcode, bettiDiffState, stateOfFin_apply, h0, ↓reduceDIte,
    bettiDiff, ↓reduceIte, sub_zero, bettiValNat_bettiCurve_truncate, Nat.add_zero]
  congr 2; refine Multiset.filter_congr fun I _ ↦ ?_; have := I.birth_lt_death; omega

/-- The `(k + 1)`-st entry `jugglingSeqOfBarcode B i (k + 1)` equals the number of bars born at
`i + k + 1` minus the number of bars born at or after `i` and dying at `i + k + 1`. -/
theorem jugglingSeqOfBarcode_apply_succ {n : ℕ} (B : Barcode n) (i : Fin (n + 1)) (k : ℕ) :
    jugglingSeqOfBarcode B i (k + 1) =
      ((B.filter fun I ↦ I.birth.val = i.val + k + 1).card : ℤ) -
        ((B.filter fun I ↦ i.val ≤ I.birth.val ∧ I.death.val = i.val + k + 1).card : ℤ) := by
  by_cases hk : k + 1 < n + 1
  · simp only [jugglingSeqOfBarcode, bettiDiffState, stateOfFin_apply, hk, ↓reduceDIte,
      bettiDiff, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      bettiValNat_bettiCurve_truncate, card_filter_eq_sum_ite, ← Multiset.sum_map_sub]
    refine multiset_indicator_identity B _ _ fun I ↦ ?_
    have hbd := I.birth_lt_death; split_ifs <;> omega
  · simp only [jugglingSeqOfBarcode, bettiDiffState, stateOfFin_apply, hk, ↓reduceDIte]
    have h1 : B.filter (fun I ↦ I.birth.val = i.val + k + 1) = 0 :=
      Multiset.filter_eq_nil.mpr fun a _ ↦ by
        have hlt := a.birth_lt_death; have hd := a.death.isLt; omega
    have h2 : B.filter (fun I ↦ i.val ≤ I.birth.val ∧ I.death.val = i.val + k + 1) = 0 :=
      Multiset.filter_eq_nil.mpr fun a _ ↦ by have hd := a.death.isLt; omega
    rw [h1, h2]; simp

/-- Multiplicity extraction for `σ(B)`: for `i : Fin n` and `k : ℕ`,
`s^{i+1}_k - s^i_{k+1}` equals the multiplicity of `[i, i + k + 1)` in `B`. -/
theorem jugglingSeqOfBarcode_succ_sub {n : ℕ} (B : Barcode n) (i : Fin n) (k : ℕ) :
    jugglingSeqOfBarcode B i.succ k - jugglingSeqOfBarcode B i.castSucc (k + 1) =
      ((B.filter fun I ↦ I.birth.val = i.val ∧ I.death.val = i.val + k + 1).card : ℤ) := by
  cases k with
  | zero =>
    rw [jugglingSeqOfBarcode_apply_zero, jugglingSeqOfBarcode_apply_succ]
    simp only [card_filter_eq_sum_ite, ← Multiset.sum_map_sub, Fin.val_succ, Fin.val_castSucc]
    refine multiset_indicator_identity B _ _ fun I ↦ ?_
    have hbd := I.birth_lt_death; split_ifs <;> omega
  | succ m =>
    rw [jugglingSeqOfBarcode_apply_succ, jugglingSeqOfBarcode_apply_succ]
    simp only [card_filter_eq_sum_ite, ← Multiset.sum_map_sub, Fin.val_succ, Fin.val_castSucc]
    refine multiset_indicator_identity B _ _ fun I ↦ ?_
    split_ifs <;> omega

/-- One-indexed multiplicity extraction for `σ(B)`: for `i : Fin n` and `j ≥ 1`,
`s^{i+1}_{j-1} - s^i_j` equals the multiplicity of `[i, i + j)` in `B`. -/
theorem jugglingSeqOfBarcode_sub_of_pos {n : ℕ} (B : Barcode n) (i : Fin n) {j : ℕ} (hj : 1 ≤ j) :
    jugglingSeqOfBarcode B i.succ (j - 1) - jugglingSeqOfBarcode B i.castSucc j =
      ((B.filter fun I ↦ I.birth.val = i.val ∧ I.death.val = i.val + j).card : ℤ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  simpa [Nat.add_assoc] using jugglingSeqOfBarcode_succ_sub B i k

/-- General `j = 0` boundary formula: with the paper's zero-out-of-range convention `s^{i+1}_0 = 0`,
`0 - s^i_1` equals minus the number of bars in `B` born at `i`. -/
theorem jugglingSeqOfBarcode_j_zero_eq {n : ℕ} (B : Barcode n) (i : Fin n) :
    (0 : ℤ) - jugglingSeqOfBarcode B i.castSucc 0 =
      -((B.filter fun I ↦ I.birth.val = i.val).card : ℤ) := by
  rw [jugglingSeqOfBarcode_apply_zero]; simp

/-- Counterexample showing that at `j = 0` the boundary expression `0 - s^i_1` differs from
`b_{i, i}` for a single unit bar. -/
theorem lemma_bijection_j_zero_counterexample :
    let B : Barcode 1 := {Interval.unit ⟨0, Nat.zero_lt_one⟩}
    (0 : ℤ) - jugglingSeqOfBarcode B ⟨0, Nat.zero_lt_succ 1⟩ 0 = -1 ∧
      ((B.filter fun I ↦ I.birth.val = 0 ∧ I.death.val = 0).card : ℤ) = 0 ∧
      (0 : ℤ) - jugglingSeqOfBarcode B ⟨0, Nat.zero_lt_succ 1⟩ 0 ≠
        ((B.filter fun I ↦ I.birth.val = 0 ∧ I.death.val = 0).card : ℤ) := by
  dsimp only
  have h0 := jugglingSeqOfBarcode_j_zero_eq (n := 1) {Interval.unit ⟨0, Nat.zero_lt_one⟩}
    ⟨0, Nat.zero_lt_one⟩
  have h1 : (0 : ℤ) - jugglingSeqOfBarcode {Interval.unit ⟨0, Nat.zero_lt_one⟩}
      ⟨0, Nat.zero_lt_succ 1⟩ 0 = -1 := by
    simpa [Multiset.filter_singleton] using h0
  have h2 : ((({Interval.unit ⟨0, Nat.zero_lt_one⟩} : Barcode 1).filter
      fun I ↦ I.birth.val = 0 ∧ I.death.val = 0).card : ℤ) = 0 := by
    simp [Multiset.filter_singleton]
  exact ⟨h1, h2, by rw [h1, h2]; omega⟩

end Papers.arxiv_2602_09011
