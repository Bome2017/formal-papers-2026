module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wan Fokkink, Georgios Karlos, Andy S.
   Tatman, "A Fault-Tolerant Version of Safra's Termination Detection Algorithm",
   arXiv:2602.00272, https://arxiv.org/abs/2602.00272. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_00272.FaultTolerantInvariants
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Filter

/-!
# Inductive Safety Invariant and Non-Token Step Preservation (Theorem 2, Safety Part 1)

This module defines the ghost-free inductive safety invariant `FTFullInv` for Algorithms 5–10
(`Papers.arxiv_2602_00272.FaultTolerantSafra`) and proves preservation under initialization,
basic communication, crashes, and failure-detector events (`main.tex:519-534`). Token reception
and the final Safety theorem live in `Papers.arxiv_2602_00272.FaultTolerantSafety`.

## Main definitions

* `Papers.arxiv_2602_00272.FTCutValid`: admissibility predicate for a crashed-node exclusion set
  `C` and progress cutoff `c` relative to an active in-transit token `(dst, tok)`.
* `Papers.arxiv_2602_00272.FTFullInv`: complete ghost-free inductive safety invariant extending
  `FTBaseInv` with global crash-set monotonicity (`knownCrashed_mono`), stored-token properties
  (`lastTok_prop`), active-token arc propagation (`activeTok_arc`), and cutoff excess invariants
  (`activeTok_good`).

## Main results

* `Papers.arxiv_2602_00272.cutExcess_good_of_all_le`: conservation lemma proving both `Φ_FT` and
  `Ψ_FT` whenever every node outside `C` satisfies `nodeNext ≤ c`.
* `Papers.arxiv_2602_00272.ftFullInv_init`, `Papers.arxiv_2602_00272.ftFullInv_step_fd`,
  and sibling step lemmas preserving `FTFullInv` across non-token transitions.
-/

public section

namespace Papers.arxiv_2602_00272

open Cslib

section FTCutAndFullInv

variable {N : ℕ}

/-- Admissibility conditions for an excluded crashed-node set `C` and progress cutoff `c` relative
to an in-transit token `(dst, tok)`. -/
@[expose]
def FTCutValid (s : FTState N) (dst : Fin N) (tok : FTToken N)
    (C : Finset (Fin N)) (c : ℕ) : Prop :=
  tok.crashed ⊆ C ∧
  C ⊆ s.crashed ∧
  FTState.tokHorizon dst tok ≤ c ∧
  (∀ j : Fin N, j ∉ C → FTState.tokProg dst tok ≤ s.nodeNext j) ∧
  (∀ j : Fin N, j ∉ C → s.nodeNext j ≤ c →
    (s.node j).knownCrashed ⊆ C ∧ s.nodeHorizon j ≤ c) ∧
  (∀ j : Fin N, j ∉ C → c < s.nodeNext j → (s.node j).knownCrashed = C)

/-- Complete ghost-free inductive safety invariant for Algorithms 5–10. -/
structure FTFullInv [NeZero N] (s : FTState N) : Prop where
  /-- Foundational structural and conservation invariant. -/
  base : FTBaseInv s
  /-- Any announced state is genuinely terminated. -/
  announced_terminated : s.announced.isSome → s.Terminated
  /-- Global monotonicity of `knownCrashed` along increasing `nodeNext` among unexcluded nodes. -/
  knownCrashed_mono : s.announced = none →
    ∀ x j k : Fin N, s.nodeNext k < s.nodeNext j →
      k ∉ (s.node j).knownCrashed →
      x ∈ (s.node k).knownCrashed → x ∈ (s.node j).knownCrashed
  /-- Stored `lastTok` properties for nodes that have forwarded at least one token (`seq > 0`):
  any crash already removed from `lastTok.crashed` is known by every alive node, and any node
  strictly behind `nodeNext i - N` is in `knownCrashed_i`. -/
  lastTok_prop : s.announced = none →
    ∀ i : Fin N, 0 < (s.node i).seq →
      (∀ x : Fin N, x ∈ (s.node i).knownCrashed → x ∉ (s.node i).lastTok.crashed →
        ∀ a : Fin N, a ∉ s.crashed → x ∈ (s.node a).knownCrashed) ∧
      (∀ x : Fin N, s.nodeNext x + N < s.nodeNext i → x ∈ (s.node i).knownCrashed)
  /-- Crash-propagation and progress-arc invariants for every active (current) in-transit token. -/
  activeTok_arc : s.announced = none →
    ∀ p ∈ s.tokens, s.IsCurrentTok p.1 p.2 →
      (∀ x k : Fin N, k ∉ (s.node p.1).knownCrashed ∪ p.2.crashed →
        x ∈ (s.node k).knownCrashed → x ∉ (s.node p.1).knownCrashed → x ∈ p.2.crashed) ∧
      (∀ x : Fin N, x ∉ (s.node p.1).knownCrashed ∪ p.2.crashed →
        FTState.tokProg p.1 p.2 ≤ s.nodeNext x) ∧
      (∀ x k : Fin N, x ∈ p.2.crashed → x ∉ (s.node k).knownCrashed →
        k ∉ (s.node p.1).knownCrashed ∪ p.2.crashed →
        s.nodeNext k ≤ FTState.tokHorizon p.1 p.2)
  /-- Cutoff excess safety invariants (`Φ_FT` and `Ψ_FT`) for every active in-transit token. -/
  activeTok_good : s.announced = none →
    ∀ p ∈ s.tokens, s.IsCurrentTok p.1 p.2 →
      ∀ (C : Finset (Fin N)) (c : ℕ), FTCutValid s p.1 p.2 C c →
        0 ≤ s.cutExcess p.2 C c ∧
        (((∃ j : Fin N, j ∉ C ∧ c < s.nodeNext j ∧ (s.node j).active = true) ∨
          (∃ m ∈ s.basicMsgs, m.src ∉ C ∧ m.dst ∉ C ∧ c < m.sendProgress)) →
          1 ≤ s.cutExcess p.2 C c)

end FTCutAndFullInv

section FTSafetyHelpers

variable {N : ℕ}

private theorem card_filter_split_le {α : Type*} (M : Multiset α) (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] :
    (M.filter p).card =
      (M.filter fun a => p a ∧ q a).card + (M.filter fun a => p a ∧ ¬ q a).card := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.filter_cons]
    by_cases hp : p a <;> by_cases hq : q a
    · simp only [hp, hq, and_true, not_true_eq_false, and_false, ↓reduceIte,
        Multiset.card_add, Multiset.card_singleton, zero_add]; omega
    · simp only [hp, hq, and_false, not_false_eq_true, and_true, ↓reduceIte,
        Multiset.card_add, Multiset.card_singleton, zero_add]; omega
    · simp only [hp, hq, false_and, ↓reduceIte, zero_add]; exact ih
    · simp only [hp, hq, false_and, ↓reduceIte, zero_add]; exact ih

private theorem sum_update_add {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℤ)
    (a : α) (d : ℤ) (ha : a ∈ S) :
    ∑ x ∈ S, Function.update f a (f a + d) x = (∑ x ∈ S, f x) + d := by
  rw [← Finset.add_sum_erase _ _ ha, Function.update_self]
  have hrest : ∑ x ∈ S.erase a, Function.update f a (f a + d) x = ∑ x ∈ S.erase a, f x :=
    Finset.sum_congr rfl fun x hx => Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _
  rw [hrest, ← Finset.add_sum_erase _ f ha]
  omega

/-- Master conservation lemma: whenever every node outside `C` has `nodeNext ≤ c` and
`knownCrashed ⊆ C`, `cutExcess` equals the nonnegative count of post-cutoff messages within
`Finset.univ \ C`, yielding both `Φ_FT` and `Ψ_FT` immediately. -/
theorem cutExcess_good_of_all_le [NeZero N] {s : FTState N} (hinv : FTBaseInv s)
    (tok : FTToken N) (C : Finset (Fin N)) (c : ℕ)
    (hle : ∀ j : Fin N, j ∉ C → s.nodeNext j ≤ c)
    (hkc : ∀ j : Fin N, j ∉ C → (s.node j).knownCrashed ⊆ C) :
    0 ≤ s.cutExcess tok C c ∧
      (((∃ j : Fin N, j ∉ C ∧ c < s.nodeNext j ∧ (s.node j).active = true) ∨
        (∃ m ∈ s.basicMsgs, m.src ∉ C ∧ m.dst ∉ C ∧ c < m.sendProgress)) →
        1 ≤ s.cutExcess tok C c) := by
  let U : Finset (Fin N) := Finset.univ \ C
  have hU_mem : ∀ j : Fin N, j ∈ U ↔ j ∉ C := fun j => by simp [U]
  have hf1 : U.filter (fun j => c < s.nodeNext j) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro j hj
    exact Nat.not_lt.mpr (hle j ((hU_mem j).mp hj))
  have hf2 : U.filter (fun j => s.nodeNext j ≤ c) = U := by
    rw [Finset.filter_eq_self]
    intro j hj
    exact hle j ((hU_mem j).mp hj)
  have hsum : s.cutSum tok C c =
      ((s.basicMsgs.filter fun m => m.src ∉ C ∧ m.dst ∉ C).card : ℤ) := by
    rw [FTState.cutSum_eq_sum_add_sum]
    change (∑ j ∈ U.filter (fun j => c < s.nodeNext j), tok.count j) +
      (∑ j ∈ U.filter (fun j => s.nodeNext j ≤ c), ∑ u ∈ U, (s.node j).count u) = _
    rw [hf1, hf2, Finset.sum_empty, zero_add]
    rw [hinv.sum_count_eq_card_basicMsgs U (fun i hi j hj hmem =>
      (hU_mem j).mp hj (hkc i ((hU_mem i).mp hi) hmem))]
    have hmf : (s.basicMsgs.filter fun m => m.src ∈ U ∧ m.dst ∈ U) =
        s.basicMsgs.filter fun m => m.src ∉ C ∧ m.dst ∉ C := by
      congr 1; funext m; simp [U]
    rw [hmf]
  have hsplit := card_filter_split_le s.basicMsgs
    (fun m => m.src ∉ C ∧ m.dst ∉ C) (fun m => m.sendProgress ≤ c)
  have hfilt_le : (s.basicMsgs.filter fun m => (m.src ∉ C ∧ m.dst ∉ C) ∧ m.sendProgress ≤ c) =
      s.basicMsgs.filter fun m => m.src ∉ C ∧ m.dst ∉ C ∧ m.sendProgress ≤ c := by
    congr 1; funext m; simp [and_assoc]
  have hfilt_gt : (s.basicMsgs.filter fun m => (m.src ∉ C ∧ m.dst ∉ C) ∧ ¬ m.sendProgress ≤ c) =
      s.basicMsgs.filter fun m => m.src ∉ C ∧ m.dst ∉ C ∧ c < m.sendProgress := by
    congr 1; funext m; simp [and_assoc]
  rw [hfilt_le, hfilt_gt] at hsplit
  have hex : s.cutExcess tok C c =
      ((s.basicMsgs.filter fun m => m.src ∉ C ∧ m.dst ∉ C ∧ c < m.sendProgress).card : ℤ) := by
    rw [FTState.cutExcess_eq_cutSum_sub, hsum, hsplit]
    omega
  rw [hex]
  refine ⟨Int.natCast_nonneg _, ?_⟩
  rintro (⟨j, hj, hlt, _⟩ | ⟨m, hm, h1, h2, h3⟩)
  · exact absurd hlt (Nat.not_lt.mpr (hle j hj))
  · have hpos :
        0 < (s.basicMsgs.filter fun m => m.src ∉ C ∧ m.dst ∉ C ∧ c < m.sendProgress).card :=
      Multiset.card_pos_iff_exists_mem.mpr ⟨m, Multiset.mem_filter.mpr ⟨hm, h1, h2, h3⟩⟩
    omega

/-- Under `FTCutValid`, every node outside `C` has `knownCrashed ⊆ C`. -/
theorem ftCutValid_known_sub {s : FTState N} {dst : Fin N} {tok : FTToken N}
    {C : Finset (Fin N)} {c : ℕ} (hcv : FTCutValid s dst tok C c) {j : Fin N} (hj : j ∉ C) :
    (s.node j).knownCrashed ⊆ C := by
  by_cases hle : s.nodeNext j ≤ c
  · exact (hcv.2.2.2.2.1 j hj hle).1
  · rw [hcv.2.2.2.2.2 j hj (Nat.lt_of_not_le hle)]

private theorem ftCutValid_of_black_le {s s1 : FTState N}
    {dst : Fin N} {tok : FTToken N} {C : Finset (Fin N)} {c : ℕ}
    (hcr : s1.crashed = s.crashed)
    (hnn : ∀ k, s1.nodeNext k = s.nodeNext k)
    (hkc : ∀ k, (s1.node k).knownCrashed = (s.node k).knownCrashed)
    (hhor : ∀ k, s.nodeHorizon k ≤ s1.nodeHorizon k)
    (hcv : FTCutValid s1 dst tok C c) :
    FTCutValid s dst tok C c := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hcv
  exact ⟨h1, hcr ▸ h2, h3, fun j hj => hnn j ▸ h4 j hj,
    fun j hj hle =>
      ⟨hkc j ▸ (h5 j hj (by rw [hnn]; exact hle)).1,
       le_trans (hhor j) (h5 j hj (by rw [hnn]; exact hle)).2⟩,
    fun j hj hlt => hkc j ▸ h6 j hj (by rw [hnn]; exact hlt)⟩

private theorem cutSum_eq_of_eq {s s1 : FTState N} {tok : FTToken N}
    {C : Finset (Fin N)} {c : ℕ}
    (hnn : ∀ k, s1.nodeNext k = s.nodeNext k)
    (hcnt : ∀ j, j ∉ C → s.nodeNext j ≤ c → ∀ u, u ∉ C →
      (s1.node j).count u = (s.node j).count u) :
    s1.cutSum tok C c = s.cutSum tok C c := by
  rw [FTState.cutSum_eq_sum_add_sum, FTState.cutSum_eq_sum_add_sum]
  have h1 : ((Finset.univ \ C).filter fun j => c < s1.nodeNext j) =
      (Finset.univ \ C).filter fun j => c < s.nodeNext j := by
    congr 1; funext j; simp [hnn j]
  have h2 : ((Finset.univ \ C).filter fun j => s1.nodeNext j ≤ c) =
      (Finset.univ \ C).filter fun j => s.nodeNext j ≤ c := by
    congr 1; funext j; simp [hnn j]
  rw [h1, h2]
  congr 1
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun u hu => ?_
  have hj' := Finset.mem_filter.mp hj
  exact hcnt j (by simpa using hj'.1) hj'.2 u (by simpa using hu)

private theorem cutSum_single_count_add {s s1 : FTState N} {tok : FTToken N}
    {C : Finset (Fin N)} {c : ℕ} (a b : Fin N) (d : ℤ)
    (haC : a ∉ C) (hbC : b ∉ C) (hle : s.nodeNext a ≤ c)
    (hnn : ∀ k, s1.nodeNext k = s.nodeNext k)
    (hcnt_other : ∀ j, j ≠ a → ∀ u, (s1.node j).count u = (s.node j).count u)
    (hcnt_a : (s1.node a).count = Function.update (s.node a).count b ((s.node a).count b + d)) :
    s1.cutSum tok C c = s.cutSum tok C c + d := by
  rw [FTState.cutSum_eq_sum_add_sum, FTState.cutSum_eq_sum_add_sum]
  have hf1 : ((Finset.univ \ C).filter fun j => c < s1.nodeNext j) =
      (Finset.univ \ C).filter fun j => c < s.nodeNext j := by
    congr 1; funext j; simp [hnn j]
  have hf2 : ((Finset.univ \ C).filter fun j => s1.nodeNext j ≤ c) =
      (Finset.univ \ C).filter fun j => s.nodeNext j ≤ c := by
    congr 1; funext j; simp [hnn j]
  rw [hf1, hf2]
  have hmem_a : a ∈ (Finset.univ \ C).filter (fun j => s.nodeNext j ≤ c) :=
    Finset.mem_filter.mpr ⟨by simp [haC], hle⟩
  have hmem_b : b ∈ (Finset.univ \ C) := by simp [hbC]
  have hrow : ∑ j ∈ (Finset.univ \ C).filter (fun j => s.nodeNext j ≤ c),
      ∑ u ∈ Finset.univ \ C, (s1.node j).count u =
      (∑ j ∈ (Finset.univ \ C).filter (fun j => s.nodeNext j ≤ c),
        ∑ u ∈ Finset.univ \ C, (s.node j).count u) + d := by
    rw [← Finset.add_sum_erase _ _ hmem_a, ← Finset.add_sum_erase _ _ hmem_a]
    have hrest : ∑ j ∈ ((Finset.univ \ C).filter (fun j => s.nodeNext j ≤ c)).erase a,
        ∑ u ∈ Finset.univ \ C, (s1.node j).count u =
        ∑ j ∈ ((Finset.univ \ C).filter (fun j => s.nodeNext j ≤ c)).erase a,
        ∑ u ∈ Finset.univ \ C, (s.node j).count u :=
      Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun u _ =>
        hcnt_other j (Finset.ne_of_mem_erase hj) u
    rw [hrest, hcnt_a, sum_update_add (Finset.univ \ C) (s.node a).count b d hmem_b]
    omega
  rw [hrow]; omega

private theorem nodeNext_add_N_eq_add_ringDist {s : FTState N} {i a : Fin N}
    (hlt1 : s.nodeNext i < s.nodeNext a + N) (hlt2 : s.nodeNext a + N < s.nodeNext i + N) :
    s.nodeNext a + N = s.nodeNext i + ringDist i a := by
  rw [FTState.nodeNext_eq_seq_mul_add, FTState.nodeNext_eq_seq_mul_add] at hlt1 hlt2 ⊢
  have hltN_a := a.isLt; have hltN_i := i.isLt
  by_cases hia : i.val ≤ a.val
  · rw [ringDist_of_le hia]
    have hseq_eq : (s.node a).seq + 1 = (s.node i).seq := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h1 | h2
      · have := Nat.mul_le_mul_right N (show (s.node a).seq + 2 ≤ (s.node i).seq from h1)
        rw [Nat.add_mul] at this; omega
      · have := Nat.mul_le_mul_right N (show (s.node i).seq ≤ (s.node a).seq by omega)
        omega
    have := congrArg (· * N) hseq_eq
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  · rw [ringDist_of_gt (Nat.lt_of_not_le hia)]
    have hseq_eq : (s.node a).seq = (s.node i).seq := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h1 | h2
      · have := Nat.mul_le_mul_right N (show (s.node a).seq + 1 ≤ (s.node i).seq from h1)
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      · have := Nat.mul_le_mul_right N (show (s.node i).seq + 1 ≤ (s.node a).seq from h2)
        rw [Nat.add_mul, Nat.one_mul] at this; omega
    rw [hseq_eq]; omega

/-- Shared transfer helper for transitions preserving `crashed`, `announced`, `tokens`, `seq`,
`knownCrashed`, and `lastTok`. -/
private theorem ftFullInv_of_same_seq_kc_lt [NeZero N] {s s1 : FTState N} (hfull : FTFullInv s)
    (hbase1 : FTBaseInv s1) (hterm1 : s1.announced.isSome → s1.Terminated)
    (hcr : s1.crashed = s.crashed) (hann : s1.announced = s.announced)
    (htoks : s1.tokens = s.tokens)
    (hseq : ∀ k, (s1.node k).seq = (s.node k).seq)
    (hkc : ∀ k, (s1.node k).knownCrashed = (s.node k).knownCrashed)
    (hlt : ∀ k, (s1.node k).lastTok = (s.node k).lastTok)
    (hgood : s1.announced = none →
      ∀ p ∈ s1.tokens, s1.IsCurrentTok p.1 p.2 →
        ∀ (C : Finset (Fin N)) (c : ℕ), FTCutValid s1 p.1 p.2 C c →
          0 ≤ s1.cutExcess p.2 C c ∧
          (((∃ j : Fin N, j ∉ C ∧ c < s1.nodeNext j ∧ (s1.node j).active = true) ∨
            (∃ m ∈ s1.basicMsgs, m.src ∉ C ∧ m.dst ∉ C ∧ c < m.sendProgress)) →
            1 ≤ s1.cutExcess p.2 C c)) :
    FTFullInv s1 := by
  have hnn : ∀ k, s1.nodeNext k = s.nodeNext k := fun k => by
    rw [FTState.nodeNext_eq_seq_mul_add, FTState.nodeNext_eq_seq_mul_add, hseq k]
  exact
    { base := hbase1
      announced_terminated := hterm1
      knownCrashed_mono := fun ha x j k hlt' hkn hx => by
        rw [hnn, hnn] at hlt'; rw [hkc] at hkn hx ⊢
        exact hfull.knownCrashed_mono (hann ▸ ha) x j k hlt' hkn hx
      lastTok_prop := fun ha u hpos => by
        rw [hseq] at hpos
        obtain ⟨h1, h2⟩ := hfull.lastTok_prop (hann ▸ ha) u hpos
        exact ⟨fun x hx1 hx2 a ha' => by
            rw [hkc] at hx1 ⊢; rw [hlt] at hx2; exact h1 x hx1 hx2 a (hcr ▸ ha'),
          fun x hlt' => by rw [hnn, hnn] at hlt'; rw [hkc]; exact h2 x hlt'⟩
      activeTok_arc := fun ha p hp hcur => by
        have hcur' : s.IsCurrentTok p.1 p.2 := ⟨hcr ▸ hcur.1, by rw [← hnn]; exact hcur.2⟩
        obtain ⟨h1, h2, h3⟩ := hfull.activeTok_arc (hann ▸ ha) p (htoks ▸ hp) hcur'
        exact ⟨fun x k hk hx1 hx2 => by rw [hkc] at hk hx1 hx2; exact h1 x k hk hx1 hx2,
          fun x hx => by rw [hkc] at hx; rw [hnn]; exact h2 x hx,
          fun x k hx1 hx2 hk => by rw [hkc] at hx2 hk; rw [hnn]; exact h3 x k hx1 hx2 hk⟩
      activeTok_good := hgood }

/-- The initial configuration `ftInitState initActive` satisfies `FTFullInv`. -/
theorem ftFullInv_init [NeZero N] (initActive : Fin N → Bool) :
    FTFullInv (ftInitState initActive) := by
  have hbase := ftBaseInv_init (N := N) initActive
  refine
    { base := hbase
      announced_terminated := fun h => by simp at h
      knownCrashed_mono := fun _ _ _ _ _ _ hx => by simp at hx
      lastTok_prop := fun _ _ hpos => by simp at hpos
      activeTok_arc := fun _ p hp _ => by
        simp only [ftInitState_tokens, Multiset.mem_singleton] at hp
        subst hp
        refine ⟨fun x k _ hx => by simp at hx,
          fun x _ => by
            rw [FTState.tokProg_eq_pred_mul_add, FTState.nodeNext_eq_seq_mul_add]; simp,
          fun x _ hx => by simp at hx⟩
      activeTok_good := fun _ p hp _ C c hcv => by
        simp only [ftInitState_tokens, Multiset.mem_singleton] at hp
        subst hp
        have hhor : FTState.tokHorizon (0 : Fin N) (ftInitToken N) = N - 1 := by
          rw [FTState.tokHorizon_eq_add_ringDist, FTState.tokProg_eq_pred_mul_add,
            ringDist_of_le (Nat.zero_le _)]
          simp
        have hle : ∀ j : Fin N, j ∉ C → (ftInitState initActive).nodeNext j ≤ c := fun j _ => by
          have := hcv.2.2.1; rw [hhor] at this
          rw [FTState.nodeNext_eq_seq_mul_add]
          simp only [ftInitState_node, Nat.zero_mul, Nat.zero_add]
          have := j.isLt; omega
        exact cutExcess_good_of_all_le hbase _ C c hle (fun _ _ => by simp) }

/-- `FTFullInv` is preserved across a `becomePassive` transition. -/
theorem ftFullInv_step_becomePassive [NeZero N] {s : FTState N} (hfull : FTFullInv s)
    {i : Fin N} (htr : (ftLTS N).Tr s (.becomePassive i) (s.becomePassiveState i)) :
    FTFullInv (s.becomePassiveState i) := by
  let s1 := s.becomePassiveState i
  have hseq : ∀ k, (s1.node k).seq = (s.node k).seq := fun k => by
    by_cases hk : k = i <;> simp [s1, hk]
  have hkc : ∀ k, (s1.node k).knownCrashed = (s.node k).knownCrashed := fun k => by
    by_cases hk : k = i <;> simp [s1, hk]
  have hlt : ∀ k, (s1.node k).lastTok = (s.node k).lastTok := fun k => by
    by_cases hk : k = i <;> simp [s1, hk]
  have hblk : ∀ k, (s1.node k).black = (s.node k).black := fun k => by
    by_cases hk : k = i <;> simp [s1, hk]
  have hcnt : ∀ k, (s1.node k).count = (s.node k).count := fun k => by
    by_cases hk : k = i <;> simp [s1, hk]
  have hnn : ∀ k, s1.nodeNext k = s.nodeNext k := fun k => by
    rw [FTState.nodeNext_eq_seq_mul_add, FTState.nodeNext_eq_seq_mul_add, hseq k]
  have hhor : ∀ k, s1.nodeHorizon k = s.nodeHorizon k := fun k => by
    rw [FTState.nodeHorizon_eq_add_ringDist, FTState.nodeHorizon_eq_add_ringDist, hnn k, hblk k]
  change FTFullInv s1
  refine ftFullInv_of_same_seq_kc_lt hfull (ftBaseInv_trInv _ _ _ htr hfull.base)
    (fun hann => (hfull.announced_terminated hann).step htr) rfl rfl rfl hseq hkc hlt ?_
  intro ha p hp hcur C c hcv
  have hcur' : s.IsCurrentTok p.1 p.2 := ⟨hcur.1, by rw [← hnn]; exact hcur.2⟩
  have hcv' : FTCutValid s p.1 p.2 C c :=
    ftCutValid_of_black_le (rfl : s1.crashed = s.crashed) hnn hkc
      (fun k => le_of_eq (hhor k).symm) hcv
  obtain ⟨hphi, hpsi⟩ := hfull.activeTok_good ha p hp hcur' C c hcv'
  have hex : s1.cutExcess p.2 C c = s.cutExcess p.2 C c := by
    rw [FTState.cutExcess_eq_cutSum_sub, FTState.cutExcess_eq_cutSum_sub,
      cutSum_eq_of_eq hnn fun j _ _ u _ => by rw [hcnt j]]; rfl
  rw [hex]
  refine ⟨hphi, fun hor => hpsi ?_⟩
  rcases hor with ⟨j, hj, hlt', hact⟩ | hm
  · refine Or.inl ⟨j, hj, by rwa [← hnn], ?_⟩
    by_cases hji : j = i
    · subst hji; simp [s1] at hact
    · simpa [s1, hji] using hact
  · exact Or.inr hm

/-- `FTFullInv` is preserved across a `sendBasic` transition. -/
theorem ftFullInv_step_sendBasic [NeZero N] {s : FTState N} (hfull : FTFullInv s)
    {src dst : Fin N} (hsrc_alive : src ∉ s.crashed) (hsrc_act : (s.node src).active = true)
    (htr : (ftLTS N).Tr s (.sendBasic src dst) (s.sendBasicState src dst)) :
    FTFullInv (s.sendBasicState src dst) := by
  let s1 := s.sendBasicState src dst
  have hseq : ∀ k, (s1.node k).seq = (s.node k).seq := fun k => by
    by_cases hk : k = src <;> simp [s1, hk]
  have hkc : ∀ k, (s1.node k).knownCrashed = (s.node k).knownCrashed := fun k => by
    by_cases hk : k = src <;> simp [s1, hk]
  have hlt : ∀ k, (s1.node k).lastTok = (s.node k).lastTok := fun k => by
    by_cases hk : k = src <;> simp [s1, hk]
  have hblk : ∀ k, (s1.node k).black = (s.node k).black := fun k => by
    by_cases hk : k = src <;> simp [s1, hk]
  have hact : ∀ k, (s1.node k).active = (s.node k).active := fun k => by
    by_cases hk : k = src <;> simp [s1, hk]
  have hnn : ∀ k, s1.nodeNext k = s.nodeNext k := fun k => by
    rw [FTState.nodeNext_eq_seq_mul_add, FTState.nodeNext_eq_seq_mul_add, hseq k]
  have hhor : ∀ k, s1.nodeHorizon k = s.nodeHorizon k := fun k => by
    rw [FTState.nodeHorizon_eq_add_ringDist, FTState.nodeHorizon_eq_add_ringDist, hnn k, hblk k]
  change FTFullInv s1
  refine ftFullInv_of_same_seq_kc_lt hfull (ftBaseInv_trInv _ _ _ htr hfull.base)
    (fun hann => (hfull.announced_terminated hann).step htr) rfl rfl rfl hseq hkc hlt ?_
  intro ha p hp hcur C c hcv
  have hcur' : s.IsCurrentTok p.1 p.2 := ⟨hcur.1, by rw [← hnn]; exact hcur.2⟩
  have hcv' : FTCutValid s p.1 p.2 C c :=
    ftCutValid_of_black_le (rfl : s1.crashed = s.crashed) hnn hkc
      (fun k => le_of_eq (hhor k).symm) hcv
  obtain ⟨hphi, hpsi⟩ := hfull.activeTok_good ha p hp hcur' C c hcv'
  have hsrc_notC : src ∉ C := fun h => hsrc_alive (hcv'.2.1 h)
  have hex_eq : s1.cutExcess p.2 C c = s.cutExcess p.2 C c := by
    by_cases hdstC : dst ∈ C
    · have hcs : s1.cutSum p.2 C c = s.cutSum p.2 C c :=
        cutSum_eq_of_eq hnn fun j _ _ u hu => by
          by_cases hjs : j = src
          · subst hjs
            have hud : u ≠ dst := fun h => hu (h ▸ hdstC)
            simp [s1, hud]
          · simp [s1, hjs]
      rw [FTState.cutExcess_eq_cutSum_sub, FTState.cutExcess_eq_cutSum_sub, hcs]
      have hf : (s1.basicMsgs.filter fun m => m.src ∉ C ∧ m.dst ∉ C ∧ m.sendProgress ≤ c) =
          s.basicMsgs.filter fun m => m.src ∉ C ∧ m.dst ∉ C ∧ m.sendProgress ≤ c := by
        simp [s1, hdstC]
      rw [hf]
    · by_cases hle : s.nodeNext src ≤ c
      · have hcs : s1.cutSum p.2 C c = s.cutSum p.2 C c + 1 :=
          cutSum_single_count_add src dst 1 hsrc_notC hdstC hle hnn
            (fun j hj u => by simp [s1, hj])
            (by simp [s1])
        rw [FTState.cutExcess_eq_cutSum_sub, FTState.cutExcess_eq_cutSum_sub, hcs]
        have hf :
            (s1.basicMsgs.filter fun m => m.src ∉ C ∧ m.dst ∉ C ∧ m.sendProgress ≤ c).card =
            (s.basicMsgs.filter fun m => m.src ∉ C ∧ m.dst ∉ C ∧ m.sendProgress ≤ c).card + 1 := by
          simp only [s1, FTState.sendBasicState_basicMsgs, Multiset.filter_cons]
          have hmsp :
              ({ src := src, dst := dst, seq := (s.node src).seq } : BasicMsg N).sendProgress
                ≤ c := hle
          simp only [hsrc_notC, hdstC, not_false_eq_true, hmsp, and_self, ↓reduceIte,
            Multiset.card_add, Multiset.card_singleton]; omega
        rw [hf]; omega
      · have hcs : s1.cutSum p.2 C c = s.cutSum p.2 C c :=
          cutSum_eq_of_eq hnn fun j _ hjle u _ => by
            have hjs : j ≠ src := fun h => hle (h ▸ hjle)
            simp [s1, hjs]
        rw [FTState.cutExcess_eq_cutSum_sub, FTState.cutExcess_eq_cutSum_sub, hcs]
        have hmsp :
            ¬ ({ src := src, dst := dst, seq := (s.node src).seq } : BasicMsg N).sendProgress
              ≤ c := hle
        have hf : (s1.basicMsgs.filter fun m => m.src ∉ C ∧ m.dst ∉ C ∧ m.sendProgress ≤ c) =
            s.basicMsgs.filter fun m => m.src ∉ C ∧ m.dst ∉ C ∧ m.sendProgress ≤ c := by
          simp only [s1, FTState.sendBasicState_basicMsgs, Multiset.filter_cons, hmsp, and_false,
            ↓reduceIte, zero_add]
        rw [hf]
  rw [hex_eq]
  refine ⟨hphi, fun hor => hpsi ?_⟩
  rcases hor with ⟨j, hj, hlt', hactj⟩ | ⟨m, hm, h1, h2, h3⟩
  · exact Or.inl ⟨j, hj, by rwa [← hnn], by rwa [← hact]⟩
  · simp only [s1, FTState.sendBasicState_basicMsgs, Multiset.mem_cons] at hm
    rcases hm with rfl | hm'
    · exact Or.inl ⟨src, hsrc_notC, h3, hsrc_act⟩
    · exact Or.inr ⟨m, hm', h1, h2, h3⟩

/-- `FTFullInv` is preserved across a `recvBasic` transition. -/
theorem ftFullInv_step_recvBasic [NeZero N] {s : FTState N} (hfull : FTFullInv s)
    {src dst : Fin N} {mSeq : ℕ} (hdst_alive : dst ∉ s.crashed)
    (hmem : ⟨src, dst, mSeq⟩ ∈ s.basicMsgs)
    (htr : (ftLTS N).Tr s (.recvBasic src dst mSeq) (s.recvBasicState src dst mSeq)) :
    FTFullInv (s.recvBasicState src dst mSeq) := by
  have hbase' := ftBaseInv_trInv _ _ _ htr hfull.base
  have hterm' : (s.recvBasicState src dst mSeq).announced.isSome →
      (s.recvBasicState src dst mSeq).Terminated := fun hann => by
    rw [FTState.recvBasicState_announced] at hann
    exact (hfull.announced_terminated hann).step htr
  by_cases hign : src ∈ (s.node dst).knownCrashed
  · have hrb_eq := FTState.recvBasicState_of_known s src dst mSeq hign
    rw [hrb_eq] at hbase' hterm' ⊢
    let s1 : FTState N := { s with basicMsgs := s.basicMsgs.erase ⟨src, dst, mSeq⟩ }
    change FTFullInv s1
    refine
      { base := hbase'
        announced_terminated := hterm'
        knownCrashed_mono := hfull.knownCrashed_mono
        lastTok_prop := hfull.lastTok_prop
        activeTok_arc := hfull.activeTok_arc
        activeTok_good := fun ha p hp hcur C c hcv => ?_ }
    have hdst_notC : dst ∉ C := fun h => hdst_alive (hcv.2.1 h)
    have hsrc_inC : src ∈ C := ftCutValid_known_sub hcv hdst_notC hign
    obtain ⟨hphi, hpsi⟩ := hfull.activeTok_good ha p hp hcur C c hcv
    have hf : (s1.basicMsgs.filter fun m => m.src ∉ C ∧ m.dst ∉ C ∧ m.sendProgress ≤ c) =
        s.basicMsgs.filter fun m => m.src ∉ C ∧ m.dst ∉ C ∧ m.sendProgress ≤ c := by
      conv_rhs => rw [← Multiset.cons_erase hmem, Multiset.filter_cons]
      simp [s1, hsrc_inC]
    have hex : s1.cutExcess p.2 C c = s.cutExcess p.2 C c := by
      rw [FTState.cutExcess_eq_cutSum_sub, FTState.cutExcess_eq_cutSum_sub, hf]; rfl
    rw [hex]
    refine ⟨hphi, fun hor => hpsi ?_⟩
    rcases hor with hj | ⟨m, hm, h1, h2, h3⟩
    · exact Or.inl hj
    · exact Or.inr ⟨m, Multiset.mem_of_mem_erase hm, h1, h2, h3⟩
  · have hrb_eq := FTState.recvBasicState_of_not_known s src dst mSeq hign
    rw [hrb_eq] at hbase' hterm' ⊢
    let nd' : FTNodeState N :=
      { s.node dst with
        active := true
        count := Function.update (s.node dst).count src ((s.node dst).count src - 1)
        black := if SafraState.isOffending dst src (s.node dst).seq mSeq then
          furthest dst (s.node dst).black src else (s.node dst).black }
    let s1 : FTState N :=
      { s with node := Function.update s.node dst nd',
               basicMsgs := s.basicMsgs.erase ⟨src, dst, mSeq⟩ }
    have hseq : ∀ k, (s1.node k).seq = (s.node k).seq := fun k => by
      by_cases hk : k = dst <;> simp [s1, nd', hk]
    have hkc : ∀ k, (s1.node k).knownCrashed = (s.node k).knownCrashed := fun k => by
      by_cases hk : k = dst <;> simp [s1, nd', hk]
    have hlt : ∀ k, (s1.node k).lastTok = (s.node k).lastTok := fun k => by
      by_cases hk : k = dst <;> simp [s1, nd', hk]
    have hnn : ∀ k, s1.nodeNext k = s.nodeNext k := fun k => by
      rw [FTState.nodeNext_eq_seq_mul_add, FTState.nodeNext_eq_seq_mul_add, hseq k]
    have hhor_le : ∀ k, s.nodeHorizon k ≤ s1.nodeHorizon k := fun k => by
      rw [FTState.nodeHorizon_eq_add_ringDist, FTState.nodeHorizon_eq_add_ringDist, hnn k]
      by_cases hk : k = dst
      · subst hk; simp only [s1, Function.update_self, nd']
        split_ifs
        · exact Nat.add_le_add_left (by rw [ringDist_furthest]; exact le_max_left _ _) _
        · exact le_rfl
      · simp [s1, hk]
    change FTFullInv s1
    refine ftFullInv_of_same_seq_kc_lt hfull hbase' hterm' rfl rfl rfl hseq hkc hlt ?_
    intro ha p hp hcur C c hcv
    have hcur' : s.IsCurrentTok p.1 p.2 := ⟨hcur.1, by rw [← hnn]; exact hcur.2⟩
    have hcv' : FTCutValid s p.1 p.2 C c :=
      ftCutValid_of_black_le (rfl : s1.crashed = s.crashed) hnn hkc hhor_le hcv
    obtain ⟨hphi, hpsi⟩ := hfull.activeTok_good ha p hp hcur' C c hcv'
    have hdst_notC : dst ∉ C := fun h => hdst_alive (hcv'.2.1 h)
    by_cases hsrcC : src ∈ C
    · have hdst_le : s.nodeNext dst ≤ c := by
        by_contra hgt
        have hEq := hcv'.2.2.2.2.2 dst hdst_notC (Nat.lt_of_not_le hgt)
        exact hign (hEq ▸ hsrcC)
      have hcs : s1.cutSum p.2 C c = s.cutSum p.2 C c :=
        cutSum_eq_of_eq hnn fun j _ _ u hu => by
          by_cases hjd : j = dst
          · subst hjd
            have hus : u ≠ src := fun h => hu (h ▸ hsrcC)
            simp [s1, nd', hus]
          · simp [s1, hjd]
      have hf : (s1.basicMsgs.filter fun m => m.src ∉ C ∧ m.dst ∉ C ∧ m.sendProgress ≤ c) =
          s.basicMsgs.filter fun m => m.src ∉ C ∧ m.dst ∉ C ∧ m.sendProgress ≤ c := by
        conv_rhs => rw [← Multiset.cons_erase hmem, Multiset.filter_cons]
        simp [s1, hsrcC]
      have hex : s1.cutExcess p.2 C c = s.cutExcess p.2 C c := by
        rw [FTState.cutExcess_eq_cutSum_sub, FTState.cutExcess_eq_cutSum_sub, hcs, hf]
      rw [hex]
      refine ⟨hphi, fun hor => hpsi ?_⟩
      rcases hor with ⟨j, hj, hlt', hactj⟩ | ⟨m, hm, h1, h2, h3⟩
      · have hjd : j ≠ dst := fun h => by rw [h, hnn] at hlt'; omega
        exact Or.inl ⟨j, hj, by rwa [← hnn], by simpa [s1, hjd] using hactj⟩
      · exact Or.inr ⟨m, Multiset.mem_of_mem_erase hm, h1, h2, h3⟩
    · by_cases hdst_le : s.nodeNext dst ≤ c
      · by_cases hmsp : ({ src := src, dst := dst, seq := mSeq } : BasicMsg N).sendProgress ≤ c
        · have hcs : s1.cutSum p.2 C c = s.cutSum p.2 C c + (-1) :=
            cutSum_single_count_add dst src (-1) hdst_notC hsrcC hdst_le hnn
              (fun j hj u => by simp [s1, hj])
              (by
                simp only [s1, Function.update_self, nd']
                funext u
                by_cases hu : u = src
                · subst hu; simp; omega
                · simp [hu])
          have hf :
              (s.basicMsgs.filter fun m => m.src ∉ C ∧ m.dst ∉ C ∧ m.sendProgress ≤ c).card =
              (s1.basicMsgs.filter fun m =>
                m.src ∉ C ∧ m.dst ∉ C ∧ m.sendProgress ≤ c).card + 1 := by
            conv_lhs => rw [← Multiset.cons_erase hmem, Multiset.filter_cons]
            simp only [hsrcC, hdst_notC, not_false_eq_true, hmsp, and_self, ↓reduceIte,
              Multiset.card_add, Multiset.card_singleton, s1]; omega
          have hex : s1.cutExcess p.2 C c = s.cutExcess p.2 C c := by
            rw [FTState.cutExcess_eq_cutSum_sub, FTState.cutExcess_eq_cutSum_sub, hcs]; omega
          rw [hex]
          refine ⟨hphi, fun hor => hpsi ?_⟩
          rcases hor with ⟨j, hj, hlt', hactj⟩ | ⟨m, hm, h1, h2, h3⟩
          · have hjd : j ≠ dst := fun h => by rw [h, hnn] at hlt'; omega
            exact Or.inl ⟨j, hj, by rwa [← hnn], by simpa [s1, hjd] using hactj⟩
          · exact Or.inr ⟨m, Multiset.mem_of_mem_erase hm, h1, h2, h3⟩
        · exfalso
          have hlt_m : s.nodeNext dst <
              ({ src := src, dst := dst, seq := mSeq } : BasicMsg N).sendProgress := by omega
          obtain ⟨hoff, hdist⟩ :=
            hfull.base.offending_of_nodeNext_lt_sendProgress hmem hdst_alive hlt_m
          dsimp only at hdist
          have hhor_c : s1.nodeHorizon dst ≤ c :=
            (hcv.2.2.2.2.1 dst hdst_notC (by rw [hnn]; exact hdst_le)).2
          have hhor_ge : s.nodeNext dst + ringDist dst src ≤ s1.nodeHorizon dst := by
            rw [FTState.nodeHorizon_eq_add_ringDist, hnn]
            simp only [s1, Function.update_self, nd', hoff, ↓reduceIte, ringDist_furthest]
            exact Nat.add_le_add_left (le_max_right _ _) _
          omega
      · have hcs : s1.cutSum p.2 C c = s.cutSum p.2 C c :=
          cutSum_eq_of_eq hnn fun j _ hjle _ _ => by
            have hjd : j ≠ dst := fun h => hdst_le (h ▸ hjle)
            simp [s1, hjd]
        by_cases hmsp : ({ src := src, dst := dst, seq := mSeq } : BasicMsg N).sendProgress ≤ c
        · have hf :
              (s.basicMsgs.filter fun m => m.src ∉ C ∧ m.dst ∉ C ∧ m.sendProgress ≤ c).card =
              (s1.basicMsgs.filter fun m =>
                m.src ∉ C ∧ m.dst ∉ C ∧ m.sendProgress ≤ c).card + 1 := by
            conv_lhs => rw [← Multiset.cons_erase hmem, Multiset.filter_cons]
            simp only [hsrcC, hdst_notC, not_false_eq_true, hmsp, and_self, ↓reduceIte,
              Multiset.card_add, Multiset.card_singleton, s1]; omega
          have hex : s1.cutExcess p.2 C c = s.cutExcess p.2 C c + 1 := by
            rw [FTState.cutExcess_eq_cutSum_sub, FTState.cutExcess_eq_cutSum_sub, hcs]; omega
          exact ⟨by omega, fun _ => by omega⟩
        · have hf : (s1.basicMsgs.filter fun m => m.src ∉ C ∧ m.dst ∉ C ∧ m.sendProgress ≤ c) =
              s.basicMsgs.filter fun m => m.src ∉ C ∧ m.dst ∉ C ∧ m.sendProgress ≤ c := by
            conv_rhs => rw [← Multiset.cons_erase hmem, Multiset.filter_cons]
            simp only [s1, hmsp, and_false, ↓reduceIte, zero_add]
          have hex : s1.cutExcess p.2 C c = s.cutExcess p.2 C c := by
            rw [FTState.cutExcess_eq_cutSum_sub, FTState.cutExcess_eq_cutSum_sub, hcs, hf]
          have h1 : 1 ≤ s.cutExcess p.2 C c :=
            hpsi (Or.inr ⟨⟨src, dst, mSeq⟩, hmem, hsrcC, hdst_notC, Nat.lt_of_not_le hmsp⟩)
          exact ⟨by omega, fun _ => by omega⟩

/-- `FTFullInv` is preserved across a `crash` transition. -/
theorem ftFullInv_step_crash [NeZero N] {s : FTState N} (hfull : FTFullInv s)
    {c : Fin N} (hc_alive : c ∉ s.crashed)
    (htr : (ftLTS N).Tr s (.crash c) (s.crashState c)) :
    FTFullInv (s.crashState c) := by
  have hbase' := ftBaseInv_trInv _ _ _ htr hfull.base
  have hsub : s.crashed ⊆ insert c s.crashed := Finset.subset_insert c s.crashed
  refine
    { base := hbase'
      announced_terminated := fun hann => (hfull.announced_terminated hann).step htr
      knownCrashed_mono := hfull.knownCrashed_mono
      lastTok_prop := fun ha i hpos =>
        ⟨fun x hx1 hx2 a ha' =>
          (hfull.lastTok_prop ha i hpos).1 x hx1 hx2 a (fun h => ha' (hsub h)),
         (hfull.lastTok_prop ha i hpos).2⟩
      activeTok_arc := fun ha p hp hcur =>
        hfull.activeTok_arc ha p hp ⟨fun h => hcur.1 (hsub h), hcur.2⟩
      activeTok_good := fun ha p hp hcur C cut hcv => ?_ }
  by_cases hcC : c ∈ C
  · have hall_le : ∀ j : Fin N, j ∉ C → (s.crashState c).nodeNext j ≤ cut := by
      intro j hj
      by_contra hgt
      have hEq := hcv.2.2.2.2.2 j hj (Nat.lt_of_not_le hgt)
      exact hc_alive (hfull.base.known_sub_crashed j (Finset.mem_union_left _ (hEq ▸ hcC)))
    exact cutExcess_good_of_all_le hbase' p.2 C cut hall_le
      (fun j hj => ftCutValid_known_sub hcv hj)
  · have hC_old : C ⊆ s.crashed := by
      intro x hx
      have hmem := hcv.2.1 hx
      simp only [FTState.crashState_crashed, Finset.mem_insert] at hmem
      exact hmem.resolve_left fun h => hcC (h ▸ hx)
    have hcv' : FTCutValid s p.1 p.2 C cut :=
      ⟨hcv.1, hC_old, hcv.2.2.1, hcv.2.2.2.1, hcv.2.2.2.2.1, hcv.2.2.2.2.2⟩
    exact hfull.activeTok_good ha p hp ⟨fun h => hcur.1 (hsub h), hcur.2⟩ C cut hcv'

/-- `FTFullInv` is preserved across a `failureDetector` transition. -/
theorem ftFullInv_step_fd [NeZero N] {s : FTState N} (hfull : FTFullInv s)
    {i j : Fin N} (hi_alive : i ∉ s.crashed) (hj_cr : j ∈ s.crashed)
    (hj_new : j ∉ (s.node i).knownCrashed ∪ (s.node i).report)
    (htr : (ftLTS N).Tr s (.failureDetector i j) (s.failureDetectorState i j)) :
    FTFullInv (s.failureDetectorState i j) := by
  have hbase' := ftBaseInv_trInv _ _ _ htr hfull.base
  have hterm' : (s.failureDetectorState i j).announced.isSome →
      (s.failureDetectorState i j).Terminated := fun hann => by
    rw [FTState.failureDetectorState_announced] at hann
    exact (hfull.announced_terminated hann).step htr
  let nd := s.node i
  let rep1 := insert j nd.report
  let nxt1 := nextAliveFrom nd.next (nd.knownCrashed ∪ rep1)
  let blk1 := if nd.black ≠ i then furthest i nd.black nxt1 else nd.black
  let newTok : FTToken N :=
    { count := nd.lastTok.count, black := i,
      seq := if nxt1 < i then nd.seq + 1 else nd.lastTok.seq,
      crashed := nd.lastTok.crashed ∪ rep1 }
  have hj_ne_i : j ≠ i := fun h => hi_alive (h ▸ hj_cr)
  have hrep_sub : nd.knownCrashed ∪ rep1 ⊆ s.crashed := by
    intro x hx
    simp only [rep1, Finset.mem_union, Finset.mem_insert] at hx
    rcases hx with hkc | rfl | hrp
    · exact hfull.base.known_sub_crashed i (Finset.mem_union_left _ hkc)
    · exact hj_cr
    · exact hfull.base.known_sub_crashed i (Finset.mem_union_right _ hrp)
  have hself_i : i ∉ nd.knownCrashed ∪ rep1 := fun h => hi_alive (hrep_sub h)
  have hblk_le : ringDist i nd.black ≤ ringDist i blk1 := by
    unfold blk1
    split_ifs
    · rw [ringDist_furthest]; exact le_max_left _ _
    · exact le_rfl
  have hno_tok_helper : ∀ (nd' : FTNodeState N),
      nd'.seq = nd.seq → nd'.knownCrashed = nd.knownCrashed → nd'.lastTok = nd.lastTok →
      nd'.count = nd.count → nd'.active = nd.active → ringDist i nd.black ≤ ringDist i nd'.black →
      s.failureDetectorState i j = { s with node := Function.update s.node i nd' } →
      FTFullInv { s with node := Function.update s.node i nd' } := by
    intro nd' hseq' hkc' hlt' hcnt' hact' hble' hfd_eq
    have hb' : FTBaseInv { s with node := Function.update s.node i nd' } := hfd_eq ▸ hbase'
    have ht' : ({ s with node := Function.update s.node i nd' }).announced.isSome →
        ({ s with node := Function.update s.node i nd' }).Terminated := hfd_eq ▸ hterm'
    let s1 : FTState N := { s with node := Function.update s.node i nd' }
    have hseq : ∀ k, (s1.node k).seq = (s.node k).seq := fun k => by
      by_cases hk : k = i <;> simp [s1, hk, hseq', nd]
    have hkc : ∀ k, (s1.node k).knownCrashed = (s.node k).knownCrashed := fun k => by
      by_cases hk : k = i <;> simp [s1, hk, hkc', nd]
    have hlt : ∀ k, (s1.node k).lastTok = (s.node k).lastTok := fun k => by
      by_cases hk : k = i <;> simp [s1, hk, hlt', nd]
    have hcnt : ∀ k, (s1.node k).count = (s.node k).count := fun k => by
      by_cases hk : k = i <;> simp [s1, hk, hcnt', nd]
    have hact : ∀ k, (s1.node k).active = (s.node k).active := fun k => by
      by_cases hk : k = i <;> simp [s1, hk, hact', nd]
    have hnn : ∀ k, s1.nodeNext k = s.nodeNext k := fun k => by
      rw [FTState.nodeNext_eq_seq_mul_add, FTState.nodeNext_eq_seq_mul_add, hseq k]
    have hhor : ∀ k, s.nodeHorizon k ≤ s1.nodeHorizon k := fun k => by
      rw [FTState.nodeHorizon_eq_add_ringDist, FTState.nodeHorizon_eq_add_ringDist, hnn k]
      by_cases hk : k = i
      · subst hk; simpa [s1] using Nat.add_le_add_left hble' (s.nodeNext k)
      · simp [s1, hk]
    change FTFullInv s1
    refine ftFullInv_of_same_seq_kc_lt hfull hb' ht' rfl rfl rfl hseq hkc hlt ?_
    intro ha p hp hcur C c hcv
    have hcur' : s.IsCurrentTok p.1 p.2 := ⟨hcur.1, by rw [← hnn]; exact hcur.2⟩
    have hcv' : FTCutValid s p.1 p.2 C c :=
      ftCutValid_of_black_le (s := s) (s1 := s1) rfl hnn hkc hhor hcv
    obtain ⟨hphi, hpsi⟩ := hfull.activeTok_good ha p hp hcur' C c hcv'
    have hex : s1.cutExcess p.2 C c = s.cutExcess p.2 C c := by
      rw [FTState.cutExcess_eq_cutSum_sub, FTState.cutExcess_eq_cutSum_sub,
        cutSum_eq_of_eq hnn fun u _ _ v _ => by rw [hcnt u]]
    rw [hex]
    refine ⟨hphi, fun hor => hpsi ?_⟩
    rcases hor with ⟨u, hu, hlt', hactu⟩ | hm
    · exact Or.inl ⟨u, hu, by rwa [← hnn], by rwa [← hact]⟩
    · exact Or.inr hm
  by_cases hj_next : j = nd.next
  · have hspec : nxt1 ∉ nd.knownCrashed ∪ rep1 ∧
        (∀ x, RingBetween i nxt1 x → x ∈ nd.knownCrashed ∪ rep1) ∧
        (nxt1 = i → ∀ x, x ≠ i → x ∈ nd.knownCrashed ∪ rep1) ∧
        (nxt1 ≠ i → ringDist i nd.next < ringDist i nxt1) :=
      nextAliveFrom_spec (i := i) (start := nd.next) (skip := nd.knownCrashed ∪ rep1) hself_i
        (fun x hx => Finset.union_subset_union_right (Finset.subset_insert j nd.report)
          (hfull.base.next_between_mem i x hx))
        (Or.inr (Finset.mem_union_right _ (by simp [rep1, hj_next])))
    obtain ⟨hnxt_notMem, hnxt_bet, _, hnxt_gt⟩ := hspec
    by_cases hnxt_eq_i : nxt1 = i
    · have hfd_eq := FTState.failureDetectorState_of_sole s i j hj_next hnxt_eq_i
      rw [hfd_eq]
      exact hno_tok_helper { nd with next := i, report := rep1 } rfl rfl rfl rfl rfl le_rfl hfd_eq
    · have hdist_lt : ringDist i nd.next < ringDist i nxt1 := hnxt_gt hnxt_eq_i
      have hnot_old_lt : ¬ nxt1 < i → ¬ nd.next < i := by
        intro hge hlt
        have hge' : i.val ≤ nxt1.val := by rw [Fin.lt_def] at hge; omega
        have hlt' : nd.next.val < i.val := by rw [Fin.lt_def] at hlt; exact hlt
        rw [ringDist_of_le hge', ringDist_of_gt hlt'] at hdist_lt
        have := nxt1.isLt; omega
      have hnd_next_ne_i : nd.next ≠ i := fun h => hj_ne_i (hj_next.trans h)
      by_cases hsend_cond : nd.seq > 0 ∨ nxt1 < i
      · let nd' : FTNodeState N :=
          { nd with black := blk1, next := nxt1, report := rep1, lastTok := newTok }
        let s1 : FTState N :=
          { s with node := Function.update s.node i nd', tokens := (nxt1, newTok) ::ₘ s.tokens }
        have hfd_eq : s.failureDetectorState i j = s1 :=
          FTState.failureDetectorState_of_resend s i j hj_next hnxt_eq_i hsend_cond
        rw [hfd_eq]
        have hbase1 : FTBaseInv s1 := hfd_eq ▸ hbase'
        have hterm1 : s1.announced.isSome → s1.Terminated := hfd_eq ▸ hterm'
        have hseq : ∀ k, (s1.node k).seq = (s.node k).seq := fun k => by
          by_cases hk : k = i <;> simp [s1, nd', hk, nd]
        have hkc : ∀ k, (s1.node k).knownCrashed = (s.node k).knownCrashed := fun k => by
          by_cases hk : k = i <;> simp [s1, nd', hk, nd]
        have hcnt : ∀ k, (s1.node k).count = (s.node k).count := fun k => by
          by_cases hk : k = i <;> simp [s1, nd', hk, nd]
        have hact : ∀ k, (s1.node k).active = (s.node k).active := fun k => by
          by_cases hk : k = i <;> simp [s1, nd', hk, nd]
        have hnn : ∀ k, s1.nodeNext k = s.nodeNext k := fun k => by
          rw [FTState.nodeNext_eq_seq_mul_add, FTState.nodeNext_eq_seq_mul_add, hseq k]
        have hhor : ∀ k, s.nodeHorizon k ≤ s1.nodeHorizon k := fun k => by
          rw [FTState.nodeHorizon_eq_add_ringDist, FTState.nodeHorizon_eq_add_ringDist, hnn k]
          by_cases hk : k = i
          · subst hk; simpa [s1, nd'] using Nat.add_le_add_left hblk_le (s.nodeNext k)
          · simp [s1, hk]
        have hnewTok_seq_eq : 0 < nd.seq →
            newTok.seq = nd.seq + if nxt1 < i then 1 else 0 := fun hseq_pos => by
          unfold newTok; dsimp only
          by_cases hlt' : nxt1 < i
          · simp [hlt']
          · simp only [hlt', ↓reduceIte, add_zero]
            have hlt_eq := hfull.base.lastTok_seq_eq i hseq_pos hnd_next_ne_i
            have hnot_old := hnot_old_lt hlt'
            dsimp only [nd] at hlt_eq hnot_old ⊢
            rw [hlt_eq]; simp [hnot_old]
        have hnewTok_prog_pos : 0 < nd.seq →
            FTState.tokProg nxt1 newTok + N = s.nodeNext i + ringDist i nxt1 := fun hseq_pos => by
          rw [FTState.tokProg_eq_pred_mul_add, FTState.nodeNext_eq_seq_mul_add,
            hnewTok_seq_eq hseq_pos]
          have h1 := progress_add_ringDist i nxt1 (nd.seq - 1)
          have hsub : (nd.seq - 1) * N + N = nd.seq * N := by
            have hadd1 : nd.seq - 1 + 1 = nd.seq := by omega
            conv_rhs => rw [← hadd1, Nat.add_mul, Nat.one_mul]
          by_cases hlt' : nxt1 < i
          · simp only [hlt', ↓reduceIte] at h1 ⊢
            rw [Nat.add_sub_cancel]
            have hadd1 : nd.seq - 1 + 1 = nd.seq := by omega
            rw [hadd1] at h1; dsimp only [nd] at h1 hsub ⊢; omega
          · simp only [hlt', ↓reduceIte, add_zero] at h1 ⊢
            dsimp only [nd] at h1 hsub ⊢; omega
        have hnewTok_hor_pos : 0 < nd.seq → FTState.tokHorizon nxt1 newTok = s.nodeNext i :=
          fun hseq_pos => by
            have hprog := hnewTok_prog_pos hseq_pos
            have hsymm := ringDist_add_symm (Ne.symm hnxt_eq_i)
            have hblk_nt : newTok.black = i := rfl
            rw [FTState.tokHorizon_eq_add_ringDist, hblk_nt]; omega
        have hnewTok_dom : s.announced = none → s.IsCurrentTok nxt1 newTok →
            ∀ k : Fin N, k ∉ (s.node nxt1).knownCrashed ∪ newTok.crashed →
              s.nodeNext k ≤ FTState.tokHorizon nxt1 newTok := by
          intro ha hcur k hk
          have hk_kc : k ∉ (s.node nxt1).knownCrashed := fun h => hk (Finset.mem_union_left _ h)
          have hk_tc : k ∉ newTok.crashed := fun h => hk (Finset.mem_union_right _ h)
          rcases Nat.eq_zero_or_pos nd.seq with hseq0 | hseq_pos
          · have hlt' : nxt1 < i := hsend_cond.resolve_left (by omega)
            have hprog : FTState.tokProg nxt1 newTok = nxt1.val := by
              rw [FTState.tokProg_eq_pred_mul_add]; simp [newTok, hlt', hseq0]
            have hhor_eq : FTState.tokHorizon nxt1 newTok = i.val := by
              rw [FTState.tokHorizon_eq_add_ringDist, hprog]
              dsimp only [newTok]
              rw [ringDist_of_le (Nat.le_of_lt hlt')]; omega
            rw [hhor_eq]
            have hkc_i0 : nd.knownCrashed = ∅ := hfull.base.seq_zero_known i hseq0 ha
            have hmem_pair := mem_of_lt_of_ringBetween hnxt_bet hlt'
            have hk_le_i : k.val ≤ i.val := by
              by_contra hgt
              have hmem := hmem_pair.1 k (by rw [Fin.lt_def]; omega)
              rw [hkc_i0, Finset.empty_union] at hmem
              exact hk_tc (Finset.mem_union_right _ hmem)
            have hnxt_le_k : nxt1.val ≤ k.val := by
              by_contra hlt_k
              have hmem := hmem_pair.2 k (by rw [Fin.lt_def]; omega)
              rw [hkc_i0, Finset.empty_union] at hmem
              exact hk_tc (Finset.mem_union_right _ hmem)
            have hk_seq0 : (s.node k).seq = 0 := by
              have hwin := hfull.base.progress_window k nxt1 hcur.1
              have hnn_nxt : s.nodeNext nxt1 = nxt1.val := hcur.2.symm.trans hprog
              rw [hnn_nxt, FTState.nodeNext_eq_seq_mul_add] at hwin
              by_contra hnz
              have := Nat.mul_le_mul_right N (Nat.pos_of_ne_zero hnz)
              omega
            rw [FTState.nodeNext_eq_seq_mul_add, hk_seq0, Nat.zero_mul, Nat.zero_add]; exact hk_le_i
          · rw [hnewTok_hor_pos hseq_pos]
            by_contra hgt
            have hlt1 : s.nodeNext i < s.nodeNext k := Nat.lt_of_not_le hgt
            have hwin := hfull.base.progress_window k nxt1 hcur.1
            have hprog := hnewTok_prog_pos hseq_pos
            have hlt2 : s.nodeNext k < s.nodeNext i + ringDist i nxt1 := by
              have := hcur.2; omega
            have hdist := ftNodeNext_eq_add_ringDist (le_of_lt hlt1) (by
              have := ringDist_lt i nxt1; omega)
            have hki : k ≠ i := fun h => by rw [h] at hlt1; exact Nat.lt_irrefl _ hlt1
            have hmem := hnxt_bet k ⟨(ringDist_pos_iff i k).mpr hki, by omega⟩
            rcases Finset.mem_union.mp hmem with hkkc | hkrp
            · have hk_not_lt : k ∉ nd.lastTok.crashed := fun h =>
                hk_tc (Finset.mem_union_left _ h)
              exact hk_kc ((hfull.lastTok_prop ha i hseq_pos).1 k hkkc hk_not_lt nxt1 hcur.1)
            · exact hk_tc (Finset.mem_union_right _ hkrp)
        change FTFullInv s1
        refine
          { base := hbase1
            announced_terminated := hterm1
            knownCrashed_mono := fun ha x u v hlt' hkn hx => by
              rw [hnn, hnn] at hlt'; rw [hkc] at hkn hx ⊢
              exact hfull.knownCrashed_mono ha x u v hlt' hkn hx
            lastTok_prop := fun ha u hpos => by
              rw [hseq] at hpos
              obtain ⟨h1, h2⟩ := hfull.lastTok_prop ha u hpos
              refine ⟨fun x hx1 hx2 a ha' => ?_,
                fun x hlt' => by rw [hnn, hnn] at hlt'; rw [hkc]; exact h2 x hlt'⟩
              rw [hkc] at hx1 ⊢
              by_cases hui : u = i
              · subst hui
                have hx_not_old : x ∉ nd.lastTok.crashed := fun h => by
                  simp only [s1, Function.update_self, nd', newTok] at hx2
                  exact hx2 (Finset.mem_union_left _ h)
                exact h1 x hx1 hx_not_old a ha'
              · simp only [s1, Function.update_of_ne hui] at hx2
                exact h1 x hx1 hx2 a ha'
            activeTok_arc := fun ha p hp hcur => ?_
            activeTok_good := fun ha p hp hcur C c hcv => ?_ }
        · simp only [s1, Multiset.mem_cons] at hp
          have hcur' : s.IsCurrentTok p.1 p.2 := ⟨hcur.1, by rw [← hnn]; exact hcur.2⟩
          rcases hp with rfl | hp'
          · refine ⟨?_, ?_, fun _ k _ _ hk => by
              rw [hnn]; rw [hkc] at hk; exact hnewTok_dom ha hcur' k hk⟩
            · intro x k hk hx1 hx2
              rw [hkc] at hk hx1 hx2
              have hk_kc : k ∉ (s.node nxt1).knownCrashed := fun h => hk (Finset.mem_union_left _ h)
              have hk_tc : k ∉ newTok.crashed := fun h => hk (Finset.mem_union_right _ h)
              rcases Nat.eq_zero_or_pos nd.seq with hseq0 | hseq_pos
              · exfalso
                have hk_seq_pos : 0 < (s.node k).seq := by
                  by_contra hz
                  have h0 : (s.node k).seq = 0 := by omega
                  have := hfull.base.seq_zero_known k h0 ha
                  rw [this] at hx1; simp at hx1
                have hlt' : nxt1 < i := hsend_cond.resolve_left (by omega)
                have hprog : FTState.tokProg nxt1 newTok = nxt1.val := by
                  rw [FTState.tokProg_eq_pred_mul_add]; simp [newTok, hlt', hseq0]
                have hkc_i0 : nd.knownCrashed = ∅ := hfull.base.seq_zero_known i hseq0 ha
                have hnxt_le_k : nxt1.val ≤ k.val := by
                  by_contra hlt_k
                  have hmem :=
                    (mem_of_lt_of_ringBetween hnxt_bet hlt').2 k (by rw [Fin.lt_def]; omega)
                  rw [hkc_i0, Finset.empty_union] at hmem
                  exact hk_tc (Finset.mem_union_right _ hmem)
                have hwin := hfull.base.progress_window k nxt1 hcur'.1
                have hnn_nxt : s.nodeNext nxt1 = nxt1.val := hcur'.2.symm.trans hprog
                rw [hnn_nxt, FTState.nodeNext_eq_seq_mul_add] at hwin
                have := Nat.mul_le_mul_right N hk_seq_pos
                omega
              · have hk_le_i : s.nodeNext k ≤ s.nodeNext i := by
                  rw [← hnewTok_hor_pos hseq_pos]
                  exact hnewTok_dom ha hcur' k hk
                have hx_in_i : x ∈ (s.node i).knownCrashed := by
                  by_cases hki : k = i
                  · subst hki; exact hx1
                  · have hlt_ki : s.nodeNext k < s.nodeNext i :=
                      lt_of_le_of_ne hk_le_i fun h => hki (ftNodeNext_injective_mod h)
                    have hk_not_i : k ∉ (s.node i).knownCrashed := by
                      intro hki_mem
                      have hk_not_lt : k ∉ nd.lastTok.crashed := fun h =>
                        hk_tc (Finset.mem_union_left _ h)
                      exact hk_kc ((hfull.lastTok_prop ha i hseq_pos).1 k hki_mem hk_not_lt
                        nxt1 hcur'.1)
                    exact hfull.knownCrashed_mono ha x i k hlt_ki hk_not_i hx1
                by_contra hx_not_tc
                have hx_not_lt : x ∉ nd.lastTok.crashed := fun h =>
                  hx_not_tc (Finset.mem_union_left _ h)
                exact hx2 ((hfull.lastTok_prop ha i hseq_pos).1 x hx_in_i hx_not_lt nxt1 hcur'.1)
            · intro x hx; rw [hkc] at hx; rw [hnn]
              have hx_kc : x ∉ (s.node nxt1).knownCrashed := fun h => hx (Finset.mem_union_left _ h)
              have hx_tc : x ∉ newTok.crashed := fun h => hx (Finset.mem_union_right _ h)
              rcases Nat.eq_zero_or_pos nd.seq with hseq0 | hseq_pos
              · have hlt' : nxt1 < i := hsend_cond.resolve_left (by omega)
                have hprog : FTState.tokProg nxt1 newTok = nxt1.val := by
                  rw [FTState.tokProg_eq_pred_mul_add]; simp [newTok, hlt', hseq0]
                rw [hprog]
                have hkc_i0 : nd.knownCrashed = ∅ := hfull.base.seq_zero_known i hseq0 ha
                have hnxt_le_x : nxt1.val ≤ x.val := by
                  by_contra hlt_x
                  have hmem :=
                    (mem_of_lt_of_ringBetween hnxt_bet hlt').2 x (by rw [Fin.lt_def]; omega)
                  rw [hkc_i0, Finset.empty_union] at hmem
                  exact hx_tc (Finset.mem_union_right _ hmem)
                rw [FTState.nodeNext_eq_seq_mul_add]; omega
              · by_contra hlt_x
                dsimp only at hlt_x
                have hprog := hnewTok_prog_pos hseq_pos
                by_cases hlt_back : s.nodeNext x + N < s.nodeNext i
                · have hx_in_i := (hfull.lastTok_prop ha i hseq_pos).2 x hlt_back
                  have hx_not_lt : x ∉ nd.lastTok.crashed := fun h =>
                    hx_tc (Finset.mem_union_left _ h)
                  exact hx_kc ((hfull.lastTok_prop ha i hseq_pos).1 x hx_in_i hx_not_lt
                    nxt1 hcur'.1)
                · have hne_eq : s.nodeNext x + N ≠ s.nodeNext i := by
                    intro heq
                    have hmod := congrArg (· % N) heq
                    rw [FTState.nodeNext_eq_seq_mul_add, FTState.nodeNext_eq_seq_mul_add] at hmod
                    have hxi : x = i := Fin.ext (by
                      simp only [Nat.add_mod_right, Nat.mul_add_mod_self_right,
                        Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt i.isLt] at hmod; exact hmod)
                    subst hxi; have := Nat.pos_of_ne_zero (NeZero.ne N); omega
                  have hlt1 : s.nodeNext i < s.nodeNext x + N := by omega
                  have hlt2 : s.nodeNext x + N < s.nodeNext i + ringDist i nxt1 := by omega
                  have hadd := nodeNext_add_N_eq_add_ringDist hlt1 (by
                    have := ringDist_lt i nxt1; omega)
                  have hxi : x ≠ i := fun h => by
                    subst h; have := ringDist_lt x nxt1; omega
                  have hmem := hnxt_bet x ⟨(ringDist_pos_iff i x).mpr hxi, by omega⟩
                  rcases Finset.mem_union.mp hmem with hxkc | hxrp
                  · have hx_not_lt : x ∉ nd.lastTok.crashed := fun h =>
                      hx_tc (Finset.mem_union_left _ h)
                    exact hx_kc ((hfull.lastTok_prop ha i hseq_pos).1 x hxkc hx_not_lt nxt1 hcur'.1)
                  · exact hx_tc (Finset.mem_union_right _ hxrp)
          · obtain ⟨h1, h2, h3⟩ := hfull.activeTok_arc ha p hp' hcur'
            exact ⟨fun x k hk hx1 hx2 => by rw [hkc] at hk hx1 hx2; exact h1 x k hk hx1 hx2,
              fun x hx => by rw [hkc] at hx; rw [hnn]; exact h2 x hx,
              fun x k hx1 hx2 hk => by rw [hkc] at hx2 hk; rw [hnn]; exact h3 x k hx1 hx2 hk⟩
        · simp only [s1, Multiset.mem_cons] at hp
          have hcur' : s.IsCurrentTok p.1 p.2 := ⟨hcur.1, by rw [← hnn]; exact hcur.2⟩
          rcases hp with rfl | hp'
          · have hall_le : ∀ k : Fin N, k ∉ C → s1.nodeNext k ≤ c := by
              intro k hk
              have hnxt_notC : nxt1 ∉ C := fun h => hcur'.1 (hcv.2.1 h)
              have hk_not_union : k ∉ (s.node nxt1).knownCrashed ∪ newTok.crashed := by
                intro hmem
                rcases Finset.mem_union.mp hmem with hkkc | hktc
                · exact hk (ftCutValid_known_sub hcv hnxt_notC (by rwa [hkc]))
                · exact hk (hcv.1 hktc)
              rw [hnn]
              exact le_trans (hnewTok_dom ha hcur' k hk_not_union) hcv.2.2.1
            exact cutExcess_good_of_all_le hbase1 newTok C c hall_le
              (fun k hk => ftCutValid_known_sub hcv hk)
          · have hcv' : FTCutValid s p.1 p.2 C c :=
              ftCutValid_of_black_le (s := s) (s1 := s1) rfl hnn hkc hhor hcv
            obtain ⟨hphi, hpsi⟩ := hfull.activeTok_good ha p hp' hcur' C c hcv'
            have hex : s1.cutExcess p.2 C c = s.cutExcess p.2 C c := by
              rw [FTState.cutExcess_eq_cutSum_sub, FTState.cutExcess_eq_cutSum_sub,
                cutSum_eq_of_eq hnn fun u _ _ v _ => by rw [hcnt u]]
            rw [hex]
            refine ⟨hphi, fun hor => hpsi ?_⟩
            rcases hor with ⟨u, hu, hlt', hactu⟩ | hm
            · exact Or.inl ⟨u, hu, by rwa [← hnn], by rwa [← hact]⟩
            · exact Or.inr hm
      · have hfd_eq := FTState.failureDetectorState_of_no_resend s i j hj_next hnxt_eq_i hsend_cond
        rw [hfd_eq]
        exact hno_tok_helper { nd with black := blk1, next := nxt1, report := rep1 }
          rfl rfl rfl rfl rfl hblk_le hfd_eq
  · have hfd_eq := FTState.failureDetectorState_of_ne_next s i j hj_next
    rw [hfd_eq]
    exact hno_tok_helper { nd with report := rep1 } rfl rfl rfl rfl rfl le_rfl hfd_eq


end FTSafetyHelpers

end Papers.arxiv_2602_00272
