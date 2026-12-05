module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenjing Chen, Yixin Chen, Victoria G.
   Crawford, "Bicriteria Algorithms for Submodular Cover with Partition and Fairness
   Constraints", arXiv:2601.11755, https://arxiv.org/abs/2601.11755. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Submodular.MatroidGreedy
public import Papers.arxiv_2601_11755.RandBlockGreedy
import CslibFrontier.Foundations.Data.List.EraseDups
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block-Greedy Framework for Monotone and Non-Monotone SMP

This module formalizes the block-greedy algorithms and guarantees of Appendix E
(`main.tex:999-1138, 1187-1276`) of *Bicriteria Algorithms for Submodular Cover with Partition and
Fairness Constraints*:

1. **Lemma `lem:partial_OPT`** (`main.tex:1119-1138`): for any (possibly non-monotone) submodular
   function `f` with `0 ≤ f ∅`, rounding capacities `k_j` down to `c * ⌊k_j / c⌋` loses at most a
   `c / (c + 1)` factor in optimal value whenever `k_j - c ⌊k_j / c⌋ ≤ ⌊k_j / c⌋`.
2. **Non-monotone `Block-Greedy`** (`alg:blocknonmono`, Lemma `lem:nonmono`, Theorem
   `thm:chunkgreedynonmono`, `main.tex:1020-1117`): achieves expected approximation ratio
   `1 / e - 3 / (e (φ + 1))` where `φ = ⌊√k_min⌋ - 1`.
3. **Monotone `Block-Greedy`** (Theorem `thm:chunkgreedy`, Theorem `thm:greedy-gcd`, Corollary
   `coro:mono`, `main.tex:1187-1215`): deterministic block-greedy achieving
   `1 - 1 / e - 1 / (φ + 1)` in general, `1 - 1 / e - 1 / c` for any common divisor `c` of
   `k_1, ..., k_N` (in particular `c = gcd`), and `1 - 1 / e - 1 / k` for uniform capacities.
4. **Standard-Greedy Post-Processing** (`alg:greedy`, Theorem `thm:standard_greedy`,
   `main.tex:1220-1275`): running `submodularMatroidGreedy` on the residual partition matroid after
   monotone `Block-Greedy` achieves `max (1 / 2) (1 - 1 / e - 1 / (φ + 1))`.

## Main definitions

* `Papers.arxiv_2601_11755.blockPhi`: parameter `φ = Nat.sqrt k_min - 1`.
* `Papers.arxiv_2601_11755.blockGreedyNonmono`: randomized non-monotone `Block-Greedy`.
* `Papers.arxiv_2601_11755.blockGreedyMono`: deterministic monotone `Block-Greedy`.
* `Papers.arxiv_2601_11755.postGreedy`: Algorithm `alg:greedy` post-processing via
  `Cslib.Algorithms.Lean.Submodular.submodularMatroidGreedy`.

## Main results

* `Papers.arxiv_2601_11755.partial_opt_ratio`: **Lemma `lem:partial_OPT`**.
* `Papers.arxiv_2601_11755.block_nonmono_part_lemma`: **Lemma `lem:nonmono`**.
* `Papers.arxiv_2601_11755.block_greedy_nonmono_guarantee`: **Theorem `thm:chunkgreedynonmono`**.
* `Papers.arxiv_2601_11755.block_greedy_mono_guarantee`: **Theorem `thm:chunkgreedy`**.
* `Papers.arxiv_2601_11755.block_greedy_mono_gcd`: **Theorem `thm:greedy-gcd`**.
* `Papers.arxiv_2601_11755.block_greedy_mono_uniform`: **Corollary `coro:mono`**.
* `Papers.arxiv_2601_11755.block_greedy_then_standard_greedy_guarantee`:
  **Theorem `thm:standard_greedy`**.
-/

public section

namespace Papers.arxiv_2601_11755

open Cslib.Algorithms.Lean.Matroid
open Cslib.Algorithms.Lean.Submodular

/-! ## Lemma `lem:partial_OPT` (`main.tex:1119-1138`) -/

section PartialOPT

variable {α ι : Type*} [DecidableEq α] [Fintype ι]

/-- Partition any `S` satisfying `IsPartitionCapFeasible P (fun j => m * r j)` (`1 ≤ m`) into `m`
pairwise disjoint sets `B : Fin m → Finset α`, each satisfying `IsPartitionCapFeasible P r`. -/
private theorem partition_cap_split {P : DisjointPartition α ι} {r : ι → ℕ} {m : ℕ} (hm : 1 ≤ m)
    {S : Finset α} (hS : IsPartitionCapFeasible P (fun j => m * r j) S) :
    ∃ B : Fin m → Finset α,
      Finset.univ.biUnion B = S ∧
      (∀ a b : Fin m, a ≠ b → Disjoint (B a) (B b)) ∧
      (∀ a : Fin m, IsPartitionCapFeasible P r (B a)) := by
  classical
  have hmpos : 0 < m := by omega
  let B : Fin m → Finset α := fun a =>
    Finset.univ.biUnion fun j : ι =>
      (S ∩ P.part j).filter fun x => ((S ∩ P.part j).toList.idxOf x) % m = a.val
  refine ⟨B, ?_, ?_, ?_⟩
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, B, Finset.mem_filter,
      Finset.mem_inter]
    constructor
    · rintro ⟨_, _, ⟨hxS, _⟩, _⟩
      exact hxS
    · intro hxS
      obtain ⟨j, hxj⟩ := P.mem_ground_iff.mp (hS.subset hxS)
      exact ⟨⟨((S ∩ P.part j).toList.idxOf x) % m, Nat.mod_lt _ hmpos⟩, j, ⟨hxS, hxj⟩, rfl⟩
  · intro a b hab
    refine Finset.disjoint_left.mpr fun x hxa hxb => hab ?_
    simp only [B, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
      Finset.mem_inter] at hxa hxb
    obtain ⟨j₁, ⟨_, hxj₁⟩, hm₁⟩ := hxa
    obtain ⟨j₂, ⟨_, hxj₂⟩, hm₂⟩ := hxb
    have hj : j₁ = j₂ := by
      by_contra hne
      exact Finset.disjoint_left.mp (P.pairwise_disjoint hne) hxj₁ hxj₂
    subst hj
    exact Fin.ext (hm₁.symm.trans hm₂)
  · intro a
    refine ⟨?_, fun j => ?_⟩
    · intro x hx
      simp only [B, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
        Finset.mem_inter] at hx
      obtain ⟨_, ⟨hxS, _⟩, _⟩ := hx
      exact hS.subset hxS
    · have hinter : B a ∩ P.part j =
          (S ∩ P.part j).filter fun x => ((S ∩ P.part j).toList.idxOf x) % m = a.val := by
        ext x
        simp only [B, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_filter]
        constructor
        · rintro ⟨⟨j', ⟨hxS, hxj'⟩, hmod⟩, hxj⟩
          have hj : j' = j := by
            by_contra hne
            exact Finset.disjoint_left.mp (P.pairwise_disjoint hne) hxj' hxj
          subst hj
          exact ⟨⟨hxS, hxj⟩, hmod⟩
        · rintro ⟨⟨hxS, hxj⟩, hmod⟩
          exact ⟨⟨j, ⟨hxS, hxj⟩, hmod⟩, hxj⟩
      rw [hinter]
      set L := (S ∩ P.part j).toList
      have hmaps : Set.MapsTo (fun x => L.idxOf x / m)
          (((S ∩ P.part j).filter fun x => (L.idxOf x) % m = a.val) : Set α)
          ((Finset.range (r j)) : Set ℕ) := by
        intro x hx
        have hxSj := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1
        have hlt_len : L.idxOf x < L.length :=
          List.idxOf_lt_length_of_mem (Finset.mem_toList.mpr hxSj)
        have hlen_eq : L.length = (S ∩ P.part j).card := Finset.length_toList _
        have hlt_mul : L.idxOf x < m * r j := by
          have := hS.cap j
          omega
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.div_lt_of_lt_mul hlt_mul))
      have hinj : Set.InjOn (fun x => L.idxOf x / m)
          (((S ∩ P.part j).filter fun x => (L.idxOf x) % m = a.val) : Set α) := by
        intro x hx y hy hdiv
        have hx' := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
        have hy' := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
        have hq : L.idxOf x / m = L.idxOf y / m := hdiv
        have hr : L.idxOf x % m = L.idxOf y % m := hx'.2.trans hy'.2.symm
        have h1 := Nat.div_add_mod (L.idxOf x) m
        have h2 := Nat.div_add_mod (L.idxOf y) m
        have hidx_eq : L.idxOf x = L.idxOf y := by rw [hq, hr] at h1; omega
        have hxL : L.idxOf x < L.length :=
          List.idxOf_lt_length_of_mem (Finset.mem_toList.mpr hx'.1)
        have hyL : L.idxOf y < L.length :=
          List.idxOf_lt_length_of_mem (Finset.mem_toList.mpr hy'.1)
        calc x = L[L.idxOf x] := (List.getElem_idxOf hxL).symm
          _ = L[L.idxOf y] := by simp [hidx_eq]
          _ = y := List.getElem_idxOf hyL
      have hle := Finset.card_le_card_of_injOn (fun x => L.idxOf x / m) hmaps hinj
      simpa using hle

/-- **Lemma `lem:partial_OPT`** (`main.tex:1119-1138`):
For any (possibly non-monotone) submodular function `f` with `0 ≤ f ∅`, partition `P`, capacities
`k : ι → ℕ`, and integer `c ≥ 1` such that `k j - c * (k j / c) ≤ k j / c` for all `j`, every
`OPT` satisfying `IsPartitionCapFeasible P k OPT` admits a subset `S'` satisfying
`IsPartitionCapFeasible P (fun j => c * (k j / c)) S'` with
`(c / (c + 1)) * f OPT ≤ f S'`. -/
theorem partial_opt_ratio {P : DisjointPartition α ι} {f : Finset α → ℝ}
    (hf : IsSubmodular f) (hf0 : 0 ≤ f ∅) {k : ι → ℕ} {c : ℕ} (hc : 1 ≤ c)
    (hrem : ∀ j : ι, k j - c * (k j / c) ≤ k j / c)
    {OPT : Finset α} (hOPT : IsPartitionCapFeasible P k OPT) :
    ∃ S' : Finset α, IsPartitionCapFeasible P (fun j => c * (k j / c)) S' ∧
      ((c : ℝ) / ((c : ℝ) + 1)) * f OPT ≤ f S' := by
  classical
  let r : ι → ℕ := fun j => k j / c
  have hOPT_P1 : IsPartitionCapFeasible P (fun j => (c + 1) * r j) OPT := by
    refine ⟨hOPT.subset, fun j => ?_⟩
    have h1 := hOPT.cap j
    have h2 := hrem j
    have hmul : (c + 1) * r j = c * r j + r j := by ring
    dsimp only [r] at hmul ⊢
    omega
  obtain ⟨B, hB_union, hB_disj, hB_feas⟩ := partition_cap_split (by omega : 1 ≤ c + 1) hOPT_P1
  -- Greedily choose indices in `Fin (c + 1)` maximizing `setMarginalGain f (I.biUnion B) (B a)`
  let step : Finset (Fin (c + 1)) → Finset (Fin (c + 1)) := fun I =>
    if h : (Finset.univ \ I).Nonempty then
      insert (Finset.exists_max_image (Finset.univ \ I)
        (fun a => setMarginalGain f (I.biUnion B) (B a)) h).choose I
    else I
  let I : ℕ → Finset (Fin (c + 1)) := fun t => step^[t] ∅
  let A : ℕ → Finset α := fun t => (I t).biUnion B
  have hI_card : ∀ t ≤ c + 1, (I t).card = t := by
    intro t
    induction t with
    | zero => intro _; simp [I]
    | succ t ih =>
      intro ht
      have hcard_t : (I t).card = t := ih (by omega)
      have hne : (Finset.univ \ I t).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : (Finset.univ : Finset (Fin (c + 1))) ⊆ I t :=
          Finset.sdiff_eq_empty_iff_subset.mp hemp
        have hge : c + 1 ≤ (I t).card := by
          simpa using Finset.card_le_card hsub
        omega
      have hsucc : I (t + 1) = step (I t) := Function.iterate_succ_apply' step t ∅
      rw [hsucc]
      dsimp only [step]
      simp only [hne, ↓reduceDIte]
      set m := (Finset.exists_max_image (Finset.univ \ I t)
        (fun a => setMarginalGain f (I t |>.biUnion B) (B a)) hne).choose
      have hm_mem : m ∈ Finset.univ \ I t :=
        (Finset.exists_max_image (Finset.univ \ I t)
          (fun a => setMarginalGain f (I t |>.biUnion B) (B a)) hne).choose_spec.1
      rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hm_mem).2, hcard_t]
  have hI_mono : ∀ {s t : ℕ}, s ≤ t → I s ⊆ I t := by
    intro s t hst
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hst
    clear hst
    induction d with
    | zero => simp
    | succ d ih =>
      have hstep_sub : ∀ J : Finset (Fin (c + 1)), J ⊆ step J := fun J => by
        dsimp only [step]
        split_ifs
        · exact Finset.subset_insert _ J
        · exact Finset.Subset.refl J
      have hsucc : I (s + d + 1) = step (I (s + d)) := Function.iterate_succ_apply' step (s + d) ∅
      rw [show s + (d + 1) = s + d + 1 by omega, hsucc]
      exact ih.trans (hstep_sub _)
  have hIc1_univ : I (c + 1) = Finset.univ := by
    refine Finset.eq_univ_of_card (I (c + 1)) ?_
    rw [hI_card (c + 1) le_rfl, Fintype.card_fin]
  have hAc1 : A (c + 1) = OPT := by
    dsimp only [A]
    rw [hIc1_univ, hB_union]
  -- Pick the unique remaining index `m_last ∈ Finset.univ \ I c`
  have hrem_ne : (Finset.univ \ I c).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hge : c + 1 ≤ (I c).card := by
      simpa using Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    have := hI_card c (by omega)
    omega
  obtain ⟨m_last, hm_last_mem⟩ := hrem_ne
  have hm_last_not : m_last ∉ I c := (Finset.mem_sdiff.mp hm_last_mem).2
  have hIc_insert : insert m_last (I c) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_insert_of_notMem hm_last_not, hI_card c (by omega), Fintype.card_fin]
  have hOPT_eq : A c ∪ B m_last = OPT := by
    dsimp only [A]
    rw [← hB_union, ← hIc_insert, Finset.biUnion_insert, Finset.union_comm]
  -- Key step bound: for each `t < c`, `f OPT - f (A c) ≤ f (A (t + 1)) - f (A t)`
  have hstep_ge : ∀ t < c, f OPT - f (A c) ≤ f (A (t + 1)) - f (A t) := by
    intro t ht
    have hne : (Finset.univ \ I t).Nonempty :=
      ⟨m_last, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hm_last_not (hI_mono ht.le h)⟩⟩
    have hsucc : I (t + 1) = step (I t) := Function.iterate_succ_apply' step t ∅
    set hspec := (Finset.exists_max_image (Finset.univ \ I t)
      (fun a => setMarginalGain f (A t) (B a)) hne).choose_spec
    set m_t := (Finset.exists_max_image (Finset.univ \ I t)
      (fun a => setMarginalGain f (A t) (B a)) hne).choose
    have hAt1_eq : A (t + 1) = A t ∪ B m_t := by
      dsimp only [A]
      rw [hsucc]
      dsimp only [step]
      rw [dite_eq_left_of_eq_true (eq_true hne), Finset.biUnion_insert, Finset.union_comm]
    have hmax_t : setMarginalGain f (A t) (B m_last) ≤ setMarginalGain f (A t) (B m_t) :=
      hspec.2 m_last (Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _, fun h => hm_last_not (hI_mono ht.le h)⟩)
    have hAt_sub_Ac : A t ⊆ A c := Finset.biUnion_subset_biUnion_of_subset_left B (hI_mono ht.le)
    have hdisj_last : Disjoint (A c \ A t) (B m_last) := by
      refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
      have hxAc : x ∈ A c := (Finset.mem_sdiff.mp hx1).1
      obtain ⟨a, haIc, hxa⟩ := Finset.mem_biUnion.mp hxAc
      have hne_am : a ≠ m_last := fun heq => hm_last_not (heq ▸ haIc)
      exact Finset.disjoint_left.mp (hB_disj a m_last hne_am) hxa hx2
    have hanti := submodular_setMarginalGain_disjoint_antitone hf hAt_sub_Ac hdisj_last
    have hmg_last : setMarginalGain f (A c) (B m_last) = f OPT - f (A c) := by
      rw [setMarginalGain_eq, hOPT_eq]
    have hmg_mt : setMarginalGain f (A t) (B m_t) = f (A (t + 1)) - f (A t) := by
      rw [setMarginalGain_eq, hAt1_eq]
    linarith
  have hsum_ineq : (c : ℝ) * (f OPT - f (A c)) ≤ f (A c) - f ∅ := by
    have htel : ∑ t ∈ Finset.range c, (f (A (t + 1)) - f (A t)) = f (A c) - f (A 0) :=
      Finset.sum_range_sub (fun t => f (A t)) c
    have hA0 : A 0 = ∅ := by simp [A, I]
    rw [hA0] at htel
    calc (c : ℝ) * (f OPT - f (A c))
        = ∑ _t ∈ Finset.range c, (f OPT - f (A c)) := by simp [mul_sub]
      _ ≤ ∑ t ∈ Finset.range c, (f (A (t + 1)) - f (A t)) :=
          Finset.sum_le_sum fun t ht => hstep_ge t (Finset.mem_range.mp ht)
      _ = f (A c) - f ∅ := htel
  -- Feasibility of `A c` in `P'` (union of `c` sets in `P_0`)
  have hAc_feas : IsPartitionCapFeasible P (fun j => c * r j) (A c) := by
    refine ⟨?_, fun j => ?_⟩
    · intro x hx
      obtain ⟨a, _, hxa⟩ := Finset.mem_biUnion.mp hx
      exact (hB_feas a).subset hxa
    · have hinter : A c ∩ P.part j = (I c).biUnion (fun a => B a ∩ P.part j) := by
        ext x
        simp only [A, Finset.mem_inter, Finset.mem_biUnion]
        exact ⟨fun ⟨⟨a, ha, hxa⟩, hxj⟩ => ⟨a, ha, hxa, hxj⟩,
          fun ⟨a, ha, hxa, hxj⟩ => ⟨⟨a, ha, hxa⟩, hxj⟩⟩
      rw [hinter]
      calc ((I c).biUnion fun a => B a ∩ P.part j).card
          ≤ ∑ a ∈ I c, (B a ∩ P.part j).card := Finset.card_biUnion_le
        _ ≤ ∑ _a ∈ I c, r j := Finset.sum_le_sum fun a _ => (hB_feas a).cap j
        _ = (I c).card * r j := by simp
        _ = c * r j := by rw [hI_card c (by omega)]
  refine ⟨A c, hAc_feas, ?_⟩
  have hlin : (c : ℝ) * f OPT ≤ ((c : ℝ) + 1) * f (A c) := by linarith
  have hpos : (0 : ℝ) < (c : ℝ) + 1 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
  linarith

end PartialOPT

/-! ## Non-Monotone `Block-Greedy` (`alg:blocknonmono`, `lem:nonmono`, `thm:chunkgreedynonmono`) -/

section BlockGreedyNonmono

variable {α : Type*} [DecidableEq α]

/-- Block parameter `φ = ⌊√k_min⌋ - 1` (`main.tex:1020, 1041, 1190, 1235`). -/
def blockPhi (k_min : ℕ) : ℕ :=
  Nat.sqrt k_min - 1

theorem one_le_blockPhi {k_min : ℕ} (hk : 4 ≤ k_min) : 1 ≤ blockPhi k_min := by
  dsimp only [blockPhi]
  have h2 : 2 ≤ Nat.sqrt k_min := (Nat.le_sqrt).mpr (by omega)
  omega

theorem two_le_blockPhi {k_min : ℕ} (hk : 9 ≤ k_min) : 2 ≤ blockPhi k_min := by
  dsimp only [blockPhi]
  have h3 : 3 ≤ Nat.sqrt k_min := (Nat.le_sqrt).mpr (by omega)
  omega

theorem blockPhi_rem_le {k_min k_j : ℕ} (hk4 : 4 ≤ k_min) (hkle : k_min ≤ k_j) :
    k_j - blockPhi k_min * (k_j / blockPhi k_min) ≤ k_j / blockPhi k_min := by
  set φ := blockPhi k_min
  have hφ1 : 1 ≤ φ := one_le_blockPhi hk4
  have hs : Nat.sqrt k_min = φ + 1 := by
    have h2 : 2 ≤ Nat.sqrt k_min := (Nat.le_sqrt).mpr (by omega)
    dsimp only [φ, blockPhi]
    omega
  have hsq : (φ + 1) * (φ + 1) ≤ k_j := by
    have h1 := Nat.sqrt_le k_min
    rw [hs] at h1
    omega
  have hφ_le_div : φ ≤ k_j / φ := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
  have hmod_lt : k_j % φ < φ := Nat.mod_lt k_j (by omega)
  have hdm := Nat.div_add_mod k_j φ
  omega

/-- Randomized non-monotone `Block-Greedy` (`alg:blocknonmono`, `main.tex:1020-1042`):
runs `φ = blockPhi k_min` outer rounds of `randBlockPart` with `r_j = k_j / φ`. -/
noncomputable def blockGreedyNonmono {N : ℕ} (P : DisjointPartition α (Fin N))
    (f : Finset α → ℝ) (k : Fin N → ℕ) (k_min : ℕ) (hk4 : 4 ≤ k_min) : PMF (Finset α) :=
  randBlockGreedy P f (fun j => k j / blockPhi k_min) (blockPhi k_min)
    (by have := one_le_blockPhi hk4; omega)

/-- **Lemma `lem:nonmono`** (`main.tex:1053-1076`):
for any partition `j`, input `S ⊆ P.ground`, and `O_j ⊆ P.part j` with `|O_j| ≤ φ * r_j`,
one call to `randBlockPart` (`alg:blocknonmono`) satisfies
`(1 / φ) * E[Δf(S', O_j)] ≤ E[f(S') - f(S)]`. -/
theorem block_nonmono_part_lemma {ι : Type*} [Fintype ι] {P : DisjointPartition α ι}
    {f : Finset α → ℝ} (hf : IsSubmodular f) {j : ι} {φ r : ℕ} (hφ : 0 < φ)
    {S : Finset α} (hS : S ⊆ P.ground)
    {O_j : Finset α} (hOj : O_j ⊆ P.part j) (hOj_card : O_j.card ≤ φ * r) :
    (1 / (φ : ℝ)) * pmfExpect P (randBlockPart f (P.part j) φ r hφ S)
      (fun S' => setMarginalGain f S' O_j) ≤
      pmfExpect P (randBlockPart f (P.part j) φ r hφ S) (fun S' => f S' - f S) :=
  randBlockPart_gain_bound hf hφ hS hOj hOj_card

/-- **Theorem `thm:chunkgreedynonmono`** (`main.tex:1036-1117`):
For any non-monotone nonnegative submodular function `f` on a partition matroid with capacities
`k j ≥ k_min ≥ 4`, `blockGreedyNonmono` is supported on `IsPartitionCapFeasible P k` and satisfies
`(1 / e - 3 / (e * (φ + 1))) * f OPT ≤ E[f(S)]` where `φ = ⌊√k_min⌋ - 1`. -/
theorem block_greedy_nonmono_guarantee {N : ℕ} {P : DisjointPartition α (Fin N)}
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hf_nonneg : ∀ S ⊆ P.ground, 0 ≤ f S)
    {k : Fin N → ℕ} {k_min : ℕ} (hk4 : 4 ≤ k_min) (hk_min : ∀ j : Fin N, k_min ≤ k j)
    {OPT : Finset α} (hOPT : IsPartitionCapFeasible P k OPT) :
    let φ := blockPhi k_min
    let μ := blockGreedyNonmono P f k k_min hk4
    (∀ S ∈ μ.support, IsPartitionCapFeasible P k S) ∧
    (1 / Real.exp 1 - 3 / (Real.exp 1 * ((φ : ℝ) + 1))) * f OPT ≤ pmfExpect P μ f := by
  set φ := blockPhi k_min
  have hφ1 : 1 ≤ φ := one_le_blockPhi hk4
  have hφ0 : 0 < φ := by omega
  have hsupp_feas : ∀ S ∈ (blockGreedyNonmono P f k k_min hk4).support,
      IsPartitionCapFeasible P k S := by
    intro S hS
    have hcap := randBlockGreedy_cap hφ0 hS
    refine ⟨hcap.subset, fun j => (hcap.cap j).trans (Nat.mul_div_le (k j) φ)⟩
  refine ⟨hsupp_feas, ?_⟩
  by_cases hφ2 : 2 ≤ φ
  · have hf0 : 0 ≤ f ∅ := hf_nonneg ∅ (Finset.empty_subset _)
    obtain ⟨OPT', hOPT'_feas, hOPT'_val⟩ :=
      partial_opt_ratio hf hf0 hφ1 (fun j => blockPhi_rem_le hk4 (hk_min j)) hOPT
    have hmain := randBlockGreedy_expect_ge hf hf_nonneg hφ2 hOPT'_feas
    have hfOPT_nn : 0 ≤ f OPT := hf_nonneg OPT hOPT.subset
    have hcoef_nn : 0 ≤ (1 / Real.exp 1) * (1 - 2 / ((φ : ℝ) + 1)) := by
      have hφ2r : (2 : ℝ) ≤ φ := by exact_mod_cast hφ2
      have h1 : 2 / ((φ : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      exact mul_nonneg (by positivity) (by linarith)
    have hcomb :
        (1 / Real.exp 1) * (1 - 2 / ((φ : ℝ) + 1)) * ((φ : ℝ) / ((φ : ℝ) + 1)) * f OPT ≤
          pmfExpect P (blockGreedyNonmono P f k k_min hk4) f := by
      calc (1 / Real.exp 1) * (1 - 2 / ((φ : ℝ) + 1)) * ((φ : ℝ) / ((φ : ℝ) + 1)) * f OPT
          = (1 / Real.exp 1) * (1 - 2 / ((φ : ℝ) + 1)) *
              (((φ : ℝ) / ((φ : ℝ) + 1)) * f OPT) := by ring
        _ ≤ (1 / Real.exp 1) * (1 - 2 / ((φ : ℝ) + 1)) * f OPT' :=
            mul_le_mul_of_nonneg_left hOPT'_val hcoef_nn
        _ ≤ pmfExpect P (blockGreedyNonmono P f k k_min hk4) f := hmain
    have hratio_ge :
        1 / Real.exp 1 - 3 / (Real.exp 1 * ((φ : ℝ) + 1)) ≤
          (1 / Real.exp 1) * (1 - 2 / ((φ : ℝ) + 1)) * ((φ : ℝ) / ((φ : ℝ) + 1)) := by
      have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
      have hden_pos : (0 : ℝ) < (φ : ℝ) + 1 := by positivity
      have hdiff :
          (1 / Real.exp 1) * (1 - 2 / ((φ : ℝ) + 1)) * ((φ : ℝ) / ((φ : ℝ) + 1)) -
            (1 / Real.exp 1 - 3 / (Real.exp 1 * ((φ : ℝ) + 1))) =
          2 / (Real.exp 1 * ((φ : ℝ) + 1) ^ 2) := by
        field_simp
        ring
      have hpos_term : 0 ≤ 2 / (Real.exp 1 * ((φ : ℝ) + 1) ^ 2) := by positivity
      linarith
    exact (mul_le_mul_of_nonneg_right hratio_ge hfOPT_nn).trans hcomb
  · -- When `φ = 1`, `1 / e - 3 / (2 e) < 0 ≤ E[f(S)]` trivially
    have hφeq1 : φ = 1 := by omega
    have hneg_coef : 1 / Real.exp 1 - 3 / (Real.exp 1 * ((φ : ℝ) + 1)) ≤ 0 := by
      rw [hφeq1]
      have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
      have hval : 1 / Real.exp 1 - 3 / (Real.exp 1 * ((1 : ℕ) + 1)) = -(1 / (2 * Real.exp 1)) := by
        push_cast; field_simp; ring
      rw [hval]
      have : 0 ≤ 1 / (2 * Real.exp 1) := by positivity
      linarith
    have hfOPT_nn : 0 ≤ f OPT := hf_nonneg OPT hOPT.subset
    have hlhs_le0 : (1 / Real.exp 1 - 3 / (Real.exp 1 * ((φ : ℝ) + 1))) * f OPT ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg_coef hfOPT_nn
    have hrhs_ge0 : 0 ≤ pmfExpect P (blockGreedyNonmono P f k k_min hk4) f := by
      rw [pmfExpect_eq]
      exact Finset.sum_nonneg fun S hS =>
        mul_nonneg ENNReal.toReal_nonneg (hf_nonneg S (Finset.mem_powerset.mp hS))
    exact hlhs_le0.trans hrhs_ge0

end BlockGreedyNonmono

/-! ## Monotone `Block-Greedy` (`thm:chunkgreedy`, `thm:greedy-gcd`, `coro:mono`) -/

section BlockGreedyMono

variable {α : Type*} [DecidableEq α]

/-- One deterministic greedy step inside `part`: insert an element of `part \ S` maximizing
`marginalGain f S x` (no-op if `part \ S = ∅`). -/
noncomputable def detGreedyStep (f : Finset α → ℝ) (part S : Finset α) : Finset α :=
  if h : (part \ S).Nonempty then
    insert (Finset.exists_max_image (part \ S) (fun x => marginalGain f S x) h).choose S
  else S

/-- Run `r` deterministic greedy steps inside `part` (`\blockmono`, `main.tex:1190`). -/
noncomputable def detBlockPart (f : Finset α → ℝ) (part : Finset α) (r : ℕ) (S : Finset α) :
    Finset α :=
  (detGreedyStep f part)^[r] S

/-- Prefix of one outer round of deterministic monotone `Block-Greedy` over partitions `0..k-1`. -/
noncomputable def detBlockRoundPrefix {N : ℕ} (P : DisjointPartition α (Fin N))
    (f : Finset α → ℝ) (r : Fin N → ℕ) : (k : ℕ) → k ≤ N → Finset α → Finset α
  | 0, _, S => S
  | k + 1, hk, S =>
      let S₁ := detBlockRoundPrefix P f r k (Nat.le_of_succ_le hk) S
      detBlockPart f (P.part ⟨k, hk⟩) (r ⟨k, hk⟩) S₁

/-- One complete outer round of deterministic monotone `Block-Greedy`. -/
noncomputable def detBlockRound {N : ℕ} (P : DisjointPartition α (Fin N))
    (f : Finset α → ℝ) (r : Fin N → ℕ) (S : Finset α) : Finset α :=
  detBlockRoundPrefix P f r N le_rfl S

/-- Prefix after `i` outer rounds of deterministic monotone `Block-Greedy`. -/
noncomputable def blockGreedyMonoPrefix {N : ℕ} (P : DisjointPartition α (Fin N))
    (f : Finset α → ℝ) (r : Fin N → ℕ) : ℕ → Finset α
  | 0 => ∅
  | i + 1 => detBlockRound P f r (blockGreedyMonoPrefix P f r i)

/-- Deterministic monotone `Block-Greedy` (`\chunkgreedy` with `\blockmono`, `main.tex:1190-1215`):
runs `φ` outer rounds, taking `r j` greedy steps per partition `j` in each round. -/
noncomputable def blockGreedyMono {N : ℕ} (P : DisjointPartition α (Fin N))
    (f : Finset α → ℝ) (r : Fin N → ℕ) (φ : ℕ) : Finset α :=
  blockGreedyMonoPrefix P f r φ

private theorem detGreedyStep_spec (f : Finset α → ℝ) (part S : Finset α) :
    S ⊆ detGreedyStep f part S ∧
    detGreedyStep f part S \ S ⊆ part ∧
    (detGreedyStep f part S \ S).card ≤ 1 := by
  classical
  dsimp only [detGreedyStep]
  split_ifs with h
  · set x := (Finset.exists_max_image (part \ S) (fun y => marginalGain f S y) h).choose
    have hx : x ∈ part \ S :=
      (Finset.exists_max_image (part \ S) (fun y => marginalGain f S y) h).choose_spec.1
    refine ⟨Finset.subset_insert x S, ?_, ?_⟩
    · intro y hy
      rw [Finset.mem_sdiff, Finset.mem_insert] at hy
      rcases hy.1 with rfl | hyS
      · exact (Finset.mem_sdiff.mp hx).1
      · exact absurd hyS hy.2
    · have hsub : insert x S \ S ⊆ {x} := by
        intro y hy
        rw [Finset.mem_sdiff, Finset.mem_insert] at hy
        exact Finset.mem_singleton.mpr (hy.1.resolve_right hy.2)
      exact (Finset.card_le_card hsub).trans (by simp)
  · simp

private theorem detGreedyStep_gain_ge {f : Finset α → ℝ} (hmono : Monotone f)
    (part S : Finset α) {a : α} (ha : a ∈ part) :
    marginalGain f S a ≤ f (detGreedyStep f part S) - f S := by
  classical
  dsimp only [detGreedyStep]
  split_ifs with h
  · by_cases haS : a ∈ S
    · rw [marginalGain_of_mem haS]
      exact sub_nonneg.mpr (hmono (Finset.subset_insert _ S))
    · have ha_mem : a ∈ part \ S := Finset.mem_sdiff.mpr ⟨ha, haS⟩
      have hmax :=
        (Finset.exists_max_image (part \ S) (fun y => marginalGain f S y) h).choose_spec.2 a ha_mem
      simpa [marginalGain] using hmax
  · have haS : a ∈ S := by
      by_contra hnot
      exact h ⟨a, Finset.mem_sdiff.mpr ⟨ha, hnot⟩⟩
    rw [marginalGain_of_mem haS, sub_self]

private theorem detBlockPart_spec (f : Finset α → ℝ) (part : Finset α) :
    ∀ (r : ℕ) (S : Finset α),
      S ⊆ detBlockPart f part r S ∧
      detBlockPart f part r S \ S ⊆ part ∧
      (detBlockPart f part r S \ S).card ≤ r := by
  intro r
  induction r with
  | zero => intro S; simp [detBlockPart]
  | succ r ih =>
    intro S
    have hsucc : detBlockPart f part (r + 1) S = detGreedyStep f part (detBlockPart f part r S) :=
      Function.iterate_succ_apply' (detGreedyStep f part) r S
    rw [hsucc]
    obtain ⟨hsub1, hpart1, hcard1⟩ := ih S
    obtain ⟨hsub2, hpart2, hcard2⟩ := detGreedyStep_spec f part (detBlockPart f part r S)
    set T := detBlockPart f part r S
    set T' := detGreedyStep f part T
    have hsplit : T' \ S ⊆ (T' \ T) ∪ (T \ S) := by
      intro x hx
      rw [Finset.mem_sdiff] at hx
      by_cases hxT : x ∈ T
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxT, hx.2⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx.1, hxT⟩)
    refine ⟨hsub1.trans hsub2, hsplit.trans (Finset.union_subset hpart2 hpart1), ?_⟩
    calc (T' \ S).card
        ≤ ((T' \ T) ∪ (T \ S)).card := Finset.card_le_card hsplit
      _ ≤ (T' \ T).card + (T \ S).card := Finset.card_union_le _ _
      _ ≤ 1 + r := Nat.add_le_add hcard2 hcard1
      _ = r + 1 := by omega

/-- Per-partition deterministic gain bound for `detBlockPart` (`main.tex:1062-1075, 1241-1246`). -/
theorem detBlockPart_gain_bound {f : Finset α → ℝ} (hf : IsSubmodular f) (hmono : Monotone f)
    {part S O_j : Finset α} {φ r : ℕ} (hφ : 0 < φ)
    (hOj : O_j ⊆ part) (hOj_card : O_j.card ≤ φ * r) :
    (1 / (φ : ℝ)) * setMarginalGain f (detBlockPart f part r S) O_j ≤
      f (detBlockPart f part r S) - f S := by
  by_cases hr : 0 < r
  · set S' := detBlockPart f part r S
    have hstep_ge : ∀ t < r,
        (1 / ((φ : ℝ) * (r : ℝ))) * setMarginalGain f S' O_j ≤
          f (detBlockPart f part (t + 1) S) - f (detBlockPart f part t S) := by
      intro t ht
      have hsub : detBlockPart f part t S ⊆ S' := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ht.le
        have hcomp : detBlockPart f part r S =
            detBlockPart f part d (detBlockPart f part t S) := by
          dsimp only [detBlockPart]
          rw [hd, add_comm, Function.iterate_add_apply]
        dsimp only [S']
        rw [hcomp]
        exact (detBlockPart_spec f part d _).1
      have hsucc : detBlockPart f part (t + 1) S =
          detGreedyStep f part (detBlockPart f part t S) :=
        Function.iterate_succ_apply' (detGreedyStep f part) t S
      rw [hsucc]
      have hgain_nn : 0 ≤ f (detGreedyStep f part (detBlockPart f part t S)) -
          f (detBlockPart f part t S) :=
        sub_nonneg.mpr (hmono (detGreedyStep_spec f part _).1)
      have hsum_le : setMarginalGain f S' O_j ≤
          ((φ : ℝ) * (r : ℝ)) * (f (detGreedyStep f part (detBlockPart f part t S)) -
            f (detBlockPart f part t S)) := by
        calc setMarginalGain f S' O_j
            ≤ ∑ a ∈ O_j, marginalGain f S' a :=
              submodular_setMarginalGain_le_sum_marginalGain hf S' O_j
          _ ≤ ∑ a ∈ O_j, marginalGain f (detBlockPart f part t S) a :=
              Finset.sum_le_sum fun a _ => hf.marginalGain_le_of_monotone hmono a hsub
          _ ≤ ∑ _a ∈ O_j, (f (detGreedyStep f part (detBlockPart f part t S)) -
                f (detBlockPart f part t S)) :=
              Finset.sum_le_sum fun a ha => detGreedyStep_gain_ge hmono part _ (hOj ha)
          _ = (O_j.card : ℝ) * (f (detGreedyStep f part (detBlockPart f part t S)) -
                f (detBlockPart f part t S)) := by simp [mul_sub]
          _ ≤ ((φ : ℝ) * (r : ℝ)) * (f (detGreedyStep f part (detBlockPart f part t S)) -
                f (detBlockPart f part t S)) := by
              refine mul_le_mul_of_nonneg_right ?_ hgain_nn
              exact_mod_cast hOj_card
      have hden_pos : (0 : ℝ) < (φ : ℝ) * (r : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 1 / ((φ : ℝ) * (r : ℝ)))
      rwa [← mul_assoc, one_div_mul_cancel hden_pos.ne', one_mul] at hmul
    have htel : ∑ t ∈ Finset.range r,
        (f (detBlockPart f part (t + 1) S) - f (detBlockPart f part t S)) = f S' - f S := by
      simpa [detBlockPart, S'] using Finset.sum_range_sub (fun t => f (detBlockPart f part t S)) r
    have hsum := Finset.sum_le_sum fun t ht => hstep_ge t (Finset.mem_range.mp ht)
    rw [htel, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    have hcoef : (r : ℝ) * ((1 / ((φ : ℝ) * (r : ℝ))) * setMarginalGain f S' O_j) =
        (1 / (φ : ℝ)) * setMarginalGain f S' O_j := by
      have hrne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hr)
      have hφne : (φ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hφ)
      field_simp
    rwa [hcoef] at hsum
  · have hr0 : r = 0 := by omega
    subst hr0
    have hOj0 : O_j = ∅ := by simpa [Nat.mul_zero] using hOj_card
    subst hOj0
    simp [detBlockPart, setMarginalGain_eq]

private theorem detBlockRoundPrefix_spec {N : ℕ} (P : DisjointPartition α (Fin N))
    (f : Finset α → ℝ) (r : Fin N → ℕ) :
    ∀ (k : ℕ) (hk : k ≤ N) (S : Finset α),
      S ⊆ detBlockRoundPrefix P f r k hk S ∧
      (∀ j : Fin N, ((detBlockRoundPrefix P f r k hk S \ S) ∩ P.part j).card ≤
        if j.val < k then r j else 0) ∧
      (∀ x ∈ detBlockRoundPrefix P f r k hk S \ S, ∃ j : Fin N, j.val < k ∧ x ∈ P.part j) := by
  intro k
  induction k with
  | zero => intro _ S; simp [detBlockRoundPrefix]
  | succ k ih =>
    intro hk S
    have hk_le : k ≤ N := Nat.le_of_succ_le hk
    set S₁ := detBlockRoundPrefix P f r k hk_le S
    set S' := detBlockPart f (P.part ⟨k, hk⟩) (r ⟨k, hk⟩) S₁
    obtain ⟨hsub1, hcap1, hloc1⟩ := ih hk_le S
    obtain ⟨hsub2, hpart2, hcard2⟩ := detBlockPart_spec f (P.part ⟨k, hk⟩) (r ⟨k, hk⟩) S₁
    refine ⟨hsub1.trans hsub2, fun j => ?_, fun x hx => ?_⟩
    · change ((S' \ S) ∩ P.part j).card ≤ if j.val < k + 1 then r j else 0
      have hsplit : (S' \ S) ∩ P.part j ⊆ ((S' \ S₁) ∩ P.part j) ∪ ((S₁ \ S) ∩ P.part j) := by
        intro x hx
        rw [Finset.mem_inter, Finset.mem_sdiff] at hx
        by_cases hx1 : x ∈ S₁
        · exact Finset.mem_union_right _
            (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hx1, hx.1.2⟩, hx.2⟩)
        · exact Finset.mem_union_left _
            (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hx.1.1, hx1⟩, hx.2⟩)
      by_cases hjk : j.val = k
      · have hj_eq : j = ⟨k, hk⟩ := Fin.ext hjk
        subst hj_eq
        have h10 : ((S₁ \ S) ∩ P.part ⟨k, hk⟩).card = 0 := by
          have hcap := hcap1 ⟨k, hk⟩
          simp only [lt_self_iff_false, ↓reduceIte, nonpos_iff_eq_zero] at hcap
          exact hcap
        have h2le : ((S' \ S₁) ∩ P.part ⟨k, hk⟩).card ≤ r ⟨k, hk⟩ :=
          (Finset.card_le_card Finset.inter_subset_left).trans hcard2
        have hle : ((S' \ S) ∩ P.part ⟨k, hk⟩).card ≤ r ⟨k, hk⟩ := by
          calc ((S' \ S) ∩ P.part ⟨k, hk⟩).card
              ≤ (((S' \ S₁) ∩ P.part ⟨k, hk⟩) ∪ ((S₁ \ S) ∩ P.part ⟨k, hk⟩)).card :=
                Finset.card_le_card hsplit
            _ ≤ ((S' \ S₁) ∩ P.part ⟨k, hk⟩).card + ((S₁ \ S) ∩ P.part ⟨k, hk⟩).card :=
                Finset.card_union_le _ _
            _ ≤ r ⟨k, hk⟩ + 0 := Nat.add_le_add h2le h10.le
            _ = r ⟨k, hk⟩ := Nat.add_zero _
        simpa using hle
      · have hdisj : Disjoint (S' \ S₁) (P.part j) :=
          (P.pairwise_disjoint (show (⟨k, hk⟩ : Fin N) ≠ j from fun heq =>
            hjk (congrArg Fin.val heq).symm)).mono_left hpart2
        have h20 : (S' \ S₁) ∩ P.part j = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hdisj
        have hsub' : (S' \ S) ∩ P.part j ⊆ (S₁ \ S) ∩ P.part j := by simpa [h20] using hsplit
        have hcap := (Finset.card_le_card hsub').trans (hcap1 j)
        by_cases hlt : j.val < k
        · have hlt' : j.val < k + 1 := Nat.lt_succ_of_lt hlt
          simpa [hlt, hlt'] using hcap
        · have hnot' : ¬ j.val < k + 1 := by omega
          simpa [hlt, hnot'] using hcap
    · by_cases hx1 : x ∈ S₁
      · obtain ⟨j, hjlt, hxj⟩ := hloc1 x (Finset.mem_sdiff.mpr ⟨hx1, (Finset.mem_sdiff.mp hx).2⟩)
        exact ⟨j, Nat.lt_succ_of_lt hjlt, hxj⟩
      · exact ⟨⟨k, hk⟩, Nat.lt_succ_self k,
          hpart2 (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1, hx1⟩)⟩

theorem blockGreedyMonoPrefix_cap {N : ℕ} {P : DisjointPartition α (Fin N)}
    {f : Finset α → ℝ} {r : Fin N → ℕ} :
    ∀ i : ℕ, IsPartitionCapFeasible P (fun j => i * r j) (blockGreedyMonoPrefix P f r i) := by
  intro i
  induction i with
  | zero => exact ⟨Finset.empty_subset _, fun _ => by simp [blockGreedyMonoPrefix]⟩
  | succ i ih =>
    set Si := blockGreedyMonoPrefix P f r i
    set S' := detBlockRound P f r Si
    obtain ⟨hsub, hcap_diff, hloc⟩ := detBlockRoundPrefix_spec P f r N le_rfl Si
    refine ⟨fun x hx => ?_, fun j => ?_⟩
    · by_cases hx1 : x ∈ Si
      · exact ih.subset hx1
      · obtain ⟨j, _, hxj⟩ := hloc x (Finset.mem_sdiff.mpr ⟨hx, hx1⟩)
        exact P.part_subset_ground j hxj
    · have hsplit : S' ∩ P.part j ⊆ (Si ∩ P.part j) ∪ ((S' \ Si) ∩ P.part j) := by
        intro x hx
        rw [Finset.mem_inter] at hx
        by_cases hx1 : x ∈ Si
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx1, hx.2⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hx.1, hx1⟩, hx.2⟩)
      have hdiff := hcap_diff j
      simp only [j.isLt, ↓reduceIte] at hdiff
      calc (S' ∩ P.part j).card
          ≤ ((Si ∩ P.part j) ∪ ((S' \ Si) ∩ P.part j)).card := Finset.card_le_card hsplit
        _ ≤ (Si ∩ P.part j).card + ((S' \ Si) ∩ P.part j).card := Finset.card_union_le _ _
        _ ≤ i * r j + r j := Nat.add_le_add (ih.cap j) hdiff
        _ = (i + 1) * r j := by ring

theorem blockGreedyMonoPrefix_mono {N : ℕ} {P : DisjointPartition α (Fin N)}
    {f : Finset α → ℝ} {r : Fin N → ℕ} :
    Monotone (blockGreedyMonoPrefix P f r) := by
  refine monotone_nat_of_le_succ fun i => ?_
  exact (detBlockRoundPrefix_spec P f r N le_rfl (blockGreedyMonoPrefix P f r i)).1

/-- Per-round gain bound for deterministic monotone `Block-Greedy` (`main.tex:1241-1246`):
for any `O` satisfying `IsPartitionCapFeasible P (fun j => φ * r j) O`,
`(1 / φ) * Δf(S', O) ≤ f(S') - f(S)`. -/
theorem detBlockRound_gain_bound {N : ℕ} {P : DisjointPartition α (Fin N)}
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hmono : Monotone f)
    {r : Fin N → ℕ} {φ : ℕ} (hφ : 0 < φ) (S : Finset α)
    {O : Finset α} (hO : IsPartitionCapFeasible P (fun j => φ * r j) O) :
    (1 / (φ : ℝ)) * setMarginalGain f (detBlockRound P f r S) O ≤
      f (detBlockRound P f r S) - f S := by
  have hpref : ∀ (k : ℕ) (hk : k ≤ N),
      (1 / (φ : ℝ)) * (∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val < k),
        setMarginalGain f (detBlockRoundPrefix P f r k hk S) (O ∩ P.part j)) ≤
      f (detBlockRoundPrefix P f r k hk S) - f S := by
    intro k
    induction k with
    | zero => intro _; simp [detBlockRoundPrefix]
    | succ k ih =>
      intro hk
      have hk_le : k ≤ N := Nat.le_of_succ_le hk
      set Sk := detBlockRoundPrefix P f r k hk_le S
      set j₀ : Fin N := ⟨k, hk⟩
      set Sk1 := detBlockPart f (P.part j₀) (r j₀) Sk
      have hSk_sub : Sk ⊆ Sk1 := (detBlockPart_spec f (P.part j₀) (r j₀) Sk).1
      have hfilt : Finset.univ.filter (fun j : Fin N => j.val < k + 1) =
          insert j₀ (Finset.univ.filter (fun j : Fin N => j.val < k)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, j₀]
        omega
      have hj₀_not : j₀ ∉ Finset.univ.filter (fun j : Fin N => j.val < k) := by simp [j₀]
      have hprev_anti :
          (∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val < k),
            setMarginalGain f Sk1 (O ∩ P.part j)) ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val < k),
            setMarginalGain f Sk (O ∩ P.part j) :=
        Finset.sum_le_sum fun j _ =>
          submodular_setMarginalGain_antitone_of_monotone hf hmono hSk_sub
      have hnew := detBlockPart_gain_bound hf hmono hφ Finset.inter_subset_right (hO.cap j₀)
        (S := Sk)
      have hih := ih hk_le
      have hsum_split :
          (∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val < k + 1),
            setMarginalGain f Sk1 (O ∩ P.part j)) =
          setMarginalGain f Sk1 (O ∩ P.part j₀) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val < k),
            setMarginalGain f Sk1 (O ∩ P.part j) := by
        rw [hfilt, Finset.sum_insert hj₀_not]
      change (1 / (φ : ℝ)) * (∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val < k + 1),
        setMarginalGain f Sk1 (O ∩ P.part j)) ≤ f Sk1 - f S
      rw [hsum_split, mul_add]
      have hprev_scaled := mul_le_mul_of_nonneg_left hprev_anti (by positivity : (0 : ℝ) ≤ 1 / φ)
      linarith
  have hall := hpref N le_rfl
  have hfilt_univ : Finset.univ.filter (fun j : Fin N => j.val < N) = Finset.univ := by
    ext j; simp
  rw [hfilt_univ] at hall
  have hsubadd : setMarginalGain f (detBlockRound P f r S) O ≤
      ∑ j : Fin N, setMarginalGain f (detBlockRound P f r S) (O ∩ P.part j) := by
    conv_lhs => rw [← P.biUnion_inter_part hO.subset]
    exact submodular_setMarginalGain_biUnion_le_sum hf _ Finset.univ (fun j => O ∩ P.part j)
      (fun i _ j _ hij => P.pairwise_disjoint_inter O hij)
  exact (mul_le_mul_of_nonneg_left hsubadd (by positivity)).trans hall

/-- Equation `(eqn:result_of_block_g)` (`main.tex:1250`): for any `O` feasible in `P'`,
`Δf(S, O) ≤ f(S) - f(∅)`. -/
theorem blockGreedyMono_marginal_bound {N : ℕ} {P : DisjointPartition α (Fin N)}
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hmono : Monotone f)
    {r : Fin N → ℕ} {φ : ℕ} (hφ : 0 < φ)
    {O : Finset α} (hO : IsPartitionCapFeasible P (fun j => φ * r j) O) :
    setMarginalGain f (blockGreedyMono P f r φ) O ≤ f (blockGreedyMono P f r φ) - f ∅ := by
  set S := blockGreedyMono P f r φ
  have hstep : ∀ i < φ,
      (1 / (φ : ℝ)) * setMarginalGain f S O ≤
        f (blockGreedyMonoPrefix P f r (i + 1)) - f (blockGreedyMonoPrefix P f r i) := by
    intro i hi
    have hsub : blockGreedyMonoPrefix P f r (i + 1) ⊆ S :=
      blockGreedyMonoPrefix_mono (Nat.succ_le_of_lt hi)
    have hanti := submodular_setMarginalGain_antitone_of_monotone hf hmono hsub (C := O)
    have hround := detBlockRound_gain_bound hf hmono hφ (blockGreedyMonoPrefix P f r i) hO
    exact (mul_le_mul_of_nonneg_left hanti (by positivity)).trans hround
  have htel : ∑ i ∈ Finset.range φ,
      (f (blockGreedyMonoPrefix P f r (i + 1)) - f (blockGreedyMonoPrefix P f r i)) = f S - f ∅ :=
    Finset.sum_range_sub (fun i => f (blockGreedyMonoPrefix P f r i)) φ
  have hsum := Finset.sum_le_sum fun i hi => hstep i (Finset.mem_range.mp hi)
  rw [htel, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hφne : (φ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hφ)
  have hcoef : (φ : ℝ) * ((1 / (φ : ℝ)) * setMarginalGain f S O) = setMarginalGain f S O := by
    field_simp
  rwa [hcoef] at hsum

/-- Master value guarantee for deterministic monotone `Block-Greedy` (`main.tex:1204`):
for any `O` feasible in `P'`, `(1 - (φ / (φ + 1))^φ) * f O ≤ f (blockGreedyMono P f r φ)`. -/
theorem blockGreedyMono_value_ge {N : ℕ} {P : DisjointPartition α (Fin N)}
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hmono : Monotone f) (hf0 : 0 ≤ f ∅)
    {r : Fin N → ℕ} {φ : ℕ} (hφ : 0 < φ)
    {O : Finset α} (hO : IsPartitionCapFeasible P (fun j => φ * r j) O) :
    (1 - ((φ : ℝ) / ((φ : ℝ) + 1)) ^ φ) * f O ≤ f (blockGreedyMono P f r φ) := by
  have hgap : ∀ i : ℕ,
      f O - f (blockGreedyMonoPrefix P f r i) ≤
        ((φ : ℝ) / ((φ : ℝ) + 1)) ^ i * (f O - f ∅) := by
    intro i
    induction i with
    | zero => simp [blockGreedyMonoPrefix]
    | succ i ih =>
      set Si := blockGreedyMonoPrefix P f r i
      set Si1 := blockGreedyMonoPrefix P f r (i + 1)
      have hround := detBlockRound_gain_bound hf hmono hφ Si hO
      have hmg : f O - f Si1 ≤ setMarginalGain f Si1 O := by
        rw [setMarginalGain_eq]
        exact sub_le_sub_right (hmono Finset.subset_union_right) _
      have hφpos : (0 : ℝ) < φ := Nat.cast_pos.mpr hφ
      have hmul : f O - f Si1 ≤ (φ : ℝ) * (f Si1 - f Si) := by
        have h1 := (mul_le_mul_of_nonneg_left hmg (by positivity : (0 : ℝ) ≤ 1 / φ)).trans hround
        have h2 := mul_le_mul_of_nonneg_left h1 hφpos.le
        rwa [← mul_assoc, mul_one_div_cancel hφpos.ne', one_mul] at h2
      have hlin : ((φ : ℝ) + 1) * (f O - f Si1) ≤ (φ : ℝ) * (f O - f Si) := by linarith
      have hdiv_pos : (0 : ℝ) < (φ : ℝ) + 1 := by positivity
      have hstep : f O - f Si1 ≤ ((φ : ℝ) / ((φ : ℝ) + 1)) * (f O - f Si) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hdiv_pos]
        linarith
      calc f O - f Si1
          ≤ ((φ : ℝ) / ((φ : ℝ) + 1)) * (f O - f Si) := hstep
        _ ≤ ((φ : ℝ) / ((φ : ℝ) + 1)) * (((φ : ℝ) / ((φ : ℝ) + 1)) ^ i * (f O - f ∅)) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = ((φ : ℝ) / ((φ : ℝ) + 1)) ^ (i + 1) * (f O - f ∅) := by ring
  have hfin := hgap φ
  have hpow_le : ((φ : ℝ) / ((φ : ℝ) + 1)) ^ φ ≤ 1 :=
    pow_le_one₀ (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))
  have hterm : 0 ≤ ((φ : ℝ) / ((φ : ℝ) + 1)) ^ φ * f ∅ := mul_nonneg (by positivity) hf0
  dsimp only [blockGreedyMono]
  linarith

/-- **Theorem `thm:chunkgreedy`** (`main.tex:1190, 1215, 1239`):
For monotone submodular `f` with `0 ≤ f ∅` and capacities `k j ≥ k_min ≥ 4`, deterministic
`blockGreedyMono` with `φ = blockPhi k_min` and `r j = k j / φ` returns `S ∈ P` satisfying
`(1 - 1 / e - 1 / (φ + 1)) * f OPT ≤ f S`. -/
theorem block_greedy_mono_guarantee {N : ℕ} {P : DisjointPartition α (Fin N)}
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hmono : Monotone f) (hf0 : 0 ≤ f ∅)
    {k : Fin N → ℕ} {k_min : ℕ} (hk4 : 4 ≤ k_min) (hk_min : ∀ j : Fin N, k_min ≤ k j)
    {OPT : Finset α} (hOPT : IsPartitionCapFeasible P k OPT) :
    let φ := blockPhi k_min
    let S := blockGreedyMono P f (fun j => k j / φ) φ
    IsPartitionCapFeasible P k S ∧
    (1 - 1 / Real.exp 1 - 1 / ((φ : ℝ) + 1)) * f OPT ≤ f S := by
  set φ := blockPhi k_min
  have hφ1 : 1 ≤ φ := one_le_blockPhi hk4
  have hφ0 : 0 < φ := by omega
  have hfeas_P' := blockGreedyMonoPrefix_cap (P := P) (f := f) (r := fun j => k j / φ) φ
  have hfeas : IsPartitionCapFeasible P k (blockGreedyMono P f (fun j => k j / φ) φ) :=
    ⟨hfeas_P'.subset, fun j => (hfeas_P'.cap j).trans (Nat.mul_div_le (k j) φ)⟩
  obtain ⟨OPT', hOPT'_feas, hOPT'_val⟩ :=
    partial_opt_ratio hf hf0 hφ1 (fun j => blockPhi_rem_le hk4 (hk_min j)) hOPT
  have hval := blockGreedyMono_value_ge hf hmono hf0 hφ0 hOPT'_feas
  have hpow_le : ((φ : ℝ) / ((φ : ℝ) + 1)) ^ φ ≤ 1 :=
    pow_le_one₀ (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))
  have hfOPT_nn : 0 ≤ f OPT := hf0.trans (hmono (Finset.empty_subset OPT))
  have hexp := div_succ_pow_succ_le_exp_neg_one φ
  rw [Real.exp_neg, ← one_div] at hexp
  have halg : (1 - ((φ : ℝ) / ((φ : ℝ) + 1)) ^ φ) * ((φ : ℝ) / ((φ : ℝ) + 1)) =
      1 - 1 / ((φ : ℝ) + 1) - ((φ : ℝ) / ((φ : ℝ) + 1)) ^ (φ + 1) := by
    have hden : (φ : ℝ) + 1 ≠ 0 := by positivity
    rw [pow_succ]
    field_simp
    ring
  have hcoef_ge : 1 - 1 / Real.exp 1 - 1 / ((φ : ℝ) + 1) ≤
      (1 - ((φ : ℝ) / ((φ : ℝ) + 1)) ^ φ) * ((φ : ℝ) / ((φ : ℝ) + 1)) := by
    rw [halg]
    linarith
  refine ⟨hfeas, ?_⟩
  calc (1 - 1 / Real.exp 1 - 1 / ((φ : ℝ) + 1)) * f OPT
      ≤ (1 - ((φ : ℝ) / ((φ : ℝ) + 1)) ^ φ) * ((φ : ℝ) / ((φ : ℝ) + 1)) * f OPT :=
        mul_le_mul_of_nonneg_right hcoef_ge hfOPT_nn
    _ = (1 - ((φ : ℝ) / ((φ : ℝ) + 1)) ^ φ) * (((φ : ℝ) / ((φ : ℝ) + 1)) * f OPT) := by ring
    _ ≤ (1 - ((φ : ℝ) / ((φ : ℝ) + 1)) ^ φ) * f OPT' :=
        mul_le_mul_of_nonneg_left hOPT'_val (by linarith)
    _ ≤ f (blockGreedyMono P f (fun j => k j / φ) φ) := hval

/-- **Theorem `thm:greedy-gcd`** (`main.tex:1194-1211`):
If `c ≥ 1` divides every partition capacity `k j` (in particular `c = Finset.univ.gcd k`),
running `blockGreedyMono` with `φ = c` and `r j = k j / c` returns `S ∈ P` satisfying
`(1 - 1 / e - 1 / c) * f OPT ≤ f S`. -/
theorem block_greedy_mono_gcd {N : ℕ} {P : DisjointPartition α (Fin N)}
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hmono : Monotone f) (hf0 : 0 ≤ f ∅)
    {k : Fin N → ℕ} {c : ℕ} (hc : 1 ≤ c) (hdvd : ∀ j : Fin N, c ∣ k j)
    {OPT : Finset α} (hOPT : IsPartitionCapFeasible P k OPT) :
    let S := blockGreedyMono P f (fun j => k j / c) c
    IsPartitionCapFeasible P k S ∧
    (1 - 1 / Real.exp 1 - 1 / (c : ℝ)) * f OPT ≤ f S := by
  have hmul_eq : ∀ j : Fin N, c * (k j / c) = k j := fun j => Nat.mul_div_cancel' (hdvd j)
  have hOPT' : IsPartitionCapFeasible P (fun j => c * (k j / c)) OPT :=
    ⟨hOPT.subset, fun j => by rw [hmul_eq j]; exact hOPT.cap j⟩
  have hfeas' := blockGreedyMonoPrefix_cap (P := P) (f := f) (r := fun j => k j / c) c
  have hfeas : IsPartitionCapFeasible P k (blockGreedyMono P f (fun j => k j / c) c) :=
    ⟨hfeas'.subset, fun j => by rw [← hmul_eq j]; exact hfeas'.cap j⟩
  have hval := blockGreedyMono_value_ge hf hmono hf0 (by omega) hOPT'
  have hcoef := one_sub_div_succ_pow_ge hc
  have hfOPT_nn : 0 ≤ f OPT := hf0.trans (hmono (Finset.empty_subset OPT))
  exact ⟨hfeas, (mul_le_mul_of_nonneg_right hcoef hfOPT_nn).trans hval⟩

/-- Explicit `Finset.univ.gcd k` specialization of **Theorem `thm:greedy-gcd`**. -/
theorem block_greedy_mono_finset_gcd {N : ℕ} {P : DisjointPartition α (Fin N)}
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hmono : Monotone f) (hf0 : 0 ≤ f ∅)
    {k : Fin N → ℕ} (hgcd : 1 ≤ Finset.univ.gcd k)
    {OPT : Finset α} (hOPT : IsPartitionCapFeasible P k OPT) :
    let c := Finset.univ.gcd k
    let S := blockGreedyMono P f (fun j => k j / c) c
    IsPartitionCapFeasible P k S ∧
    (1 - 1 / Real.exp 1 - 1 / (c : ℝ)) * f OPT ≤ f S :=
  block_greedy_mono_gcd hf hmono hf0 hgcd (fun j => Finset.gcd_dvd (Finset.mem_univ j)) hOPT

/-- **Corollary `coro:mono`** (`main.tex:1213`):
For uniform partition capacities `k j = k₀` (`1 ≤ k₀`), `blockGreedyMono` with `φ = k₀` and
`r j = 1` achieves `(1 - 1 / e - 1 / k₀) * f OPT ≤ f S`. -/
theorem block_greedy_mono_uniform {N : ℕ} {P : DisjointPartition α (Fin N)}
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hmono : Monotone f) (hf0 : 0 ≤ f ∅)
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    {OPT : Finset α} (hOPT : IsPartitionCapFeasible P (fun _ => k₀) OPT) :
    let S := blockGreedyMono P f (fun _ => 1) k₀
    IsPartitionCapFeasible P (fun _ => k₀) S ∧
    (1 - 1 / Real.exp 1 - 1 / (k₀ : ℝ)) * f OPT ≤ f S := by
  have h := block_greedy_mono_gcd hf hmono hf0 hk₀ (k := fun _ => k₀) (fun _ => dvd_refl k₀) hOPT
  have hdiv : (fun _ : Fin N => k₀ / k₀) = (fun _ : Fin N => 1) := by
    funext _; exact Nat.div_self (by omega)
  simpa only [hdiv] using h

end BlockGreedyMono

/-! ## Algorithm `alg:greedy` and Theorem `thm:standard_greedy` (`main.tex:1220-1275`) -/

section PostGreedy

variable {α ι : Type*} [DecidableEq α] [Fintype ι]

/-- Partition obtained by contracting (removing) a partial solution `S` from every block. -/
def contractedPartition (P : DisjointPartition α ι) (S : Finset α) : DisjointPartition α ι where
  ground := P.ground \ S
  part j := P.part j \ S
  biUnion_part := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff, P.mem_ground_iff]
    exact ⟨fun ⟨j, hxj, hxS⟩ => ⟨⟨j, hxj⟩, hxS⟩, fun ⟨⟨j, hxj⟩, hxS⟩ => ⟨j, hxj, hxS⟩⟩
  pairwise_disjoint := fun i j hij =>
    (P.pairwise_disjoint hij).mono Finset.sdiff_subset Finset.sdiff_subset

/-- Boolean independence oracle for the contracted partition matroid `P / S` with residual
capacities `k j - |S ∩ U_j|`. -/
noncomputable def contractedIndepBool (P : DisjointPartition α ι) (k : ι → ℕ)
    (S B : Finset α) : Bool :=
  @decide (IsPartitionCapFeasible (contractedPartition P S)
    (fun j => k j - (S ∩ P.part j).card) B) (Classical.propDecidable _)

theorem contractedIndepBool_eq_true_iff (P : DisjointPartition α ι) (k : ι → ℕ) (S B : Finset α) :
    contractedIndepBool P k S B = true ↔
      IsPartitionCapFeasible (contractedPartition P S) (fun j => k j - (S ∩ P.part j).card) B := by
  simp only [contractedIndepBool, decide_eq_true_eq]

/-- **Algorithm `alg:greedy`** (`main.tex:1220-1231`): starting from a feasible partial solution
`S`, runs `submodularMatroidGreedy` on the residual objective `X ↦ f (S ∪ X)` over the contracted
partition matroid `P / S`. -/
noncomputable def postGreedy (P : DisjointPartition α ι) (f : Finset α → ℝ) (k : ι → ℕ)
    (S : Finset α) : Finset α :=
  S ∪ submodularMatroidGreedy (fun X => f (S ∪ X)) (contractedIndepBool P k S)
    (P.ground \ S).toList

/-- Post-processing guarantee (`main.tex:1253-1262`):
for monotone submodular `f` and `S` feasible in `P`, `A = postGreedy P f k S` satisfies
`S ⊆ A`, `IsPartitionCapFeasible P k A`, and `Δf(A, O') ≤ f(A) - f(S)` for every `O'` feasible in
the contracted partition matroid `P / S`. -/
theorem postGreedy_spec {P : DisjointPartition α ι} {f : Finset α → ℝ}
    (hf : IsSubmodular f) (hmono : Monotone f) {k : ι → ℕ} {S : Finset α}
    (hS : IsPartitionCapFeasible P k S) :
    let A := postGreedy P f k S
    S ⊆ A ∧
    IsPartitionCapFeasible P k A ∧
    ∀ O' : Finset α,
      IsPartitionCapFeasible (contractedPartition P S) (fun j => k j - (S ∩ P.part j).card) O' →
        setMarginalGain f A O' ≤ f A - f S := by
  set P' := contractedPartition P S
  set k' : ι → ℕ := fun j => k j - (S ∩ P.part j).card
  set g : Finset α → ℝ := fun X => f (S ∪ X)
  set indep := contractedIndepBool P k S
  set xs := (P.ground \ S).toList
  set B := submodularMatroidGreedy g indep xs
  set A := S ∪ B
  have hg_sub : IsSubmodular g := isSubmodular_union_left hf S
  have hg_mono : Monotone g := monotone_union_left hmono S
  have hsys : IsPSystem (fun X : Finset α => indep X = true) 1 :=
    (isPSystem_matroid (P'.toPartitionMatroid k')).of_iff fun X => by
      rw [contractedIndepBool_eq_true_iff, isPartitionCapFeasible_iff_indep]
  have hB_ind : indep B = true := indep_submodularMatroidGreedy hsys.indep_empty xs
  have hB_feas : IsPartitionCapFeasible P' k' B :=
    (contractedIndepBool_eq_true_iff P k S B).mp hB_ind
  have hA_feas : IsPartitionCapFeasible P k A := by
    refine ⟨Finset.union_subset hS.subset (hB_feas.subset.trans Finset.sdiff_subset), fun j => ?_⟩
    have hdisj : Disjoint (S ∩ P.part j) (B ∩ P.part j) :=
      Finset.disjoint_left.mpr fun x hxS hxB =>
        (Finset.mem_sdiff.mp (hB_feas.subset (Finset.mem_inter.mp hxB).1)).2
          (Finset.mem_inter.mp hxS).1
    have hB_inter : B ∩ P.part j = B ∩ P'.part j := by
      ext x
      simp only [Finset.mem_inter, P', contractedPartition, Finset.mem_sdiff]
      exact ⟨fun ⟨hxB, hxj⟩ => ⟨hxB, hxj, (Finset.mem_sdiff.mp (hB_feas.subset hxB)).2⟩,
        fun ⟨hxB, hxj, _⟩ => ⟨hxB, hxj⟩⟩
    have hunion : A ∩ P.part j = (S ∩ P.part j) ∪ (B ∩ P.part j) := by
      ext x; simp [A, Finset.mem_inter, Finset.mem_union]; tauto
    rw [hunion, Finset.card_union_of_disjoint hdisj, hB_inter]
    have h1 := hS.cap j
    have h2 := hB_feas.cap j
    dsimp only [k'] at h2
    omega
  refine ⟨Finset.subset_union_left, hA_feas, fun O' hO' => ?_⟩
  set u := xs.eraseDups
  have hu_fin : u.toFinset = P.ground \ S := by
    simp only [u, xs, List.toFinset_eraseDups, Finset.toList_toFinset]
  have hn : u.length = u.toFinset.card := by
    simp only [u, List.length_eraseDups, List.toFinset_eraseDups]
  have hB_eq : B = submodularMatroidGreedyChain g indep u u.toFinset.card := by
    dsimp only [B, u]
    rw [submodularMatroidGreedy_eq_chain, hn]
  have hO'_ind : indep O' = true := (contractedIndepBool_eq_true_iff P k S O').mpr hO'
  have hO'_sub_u : O' ⊆ u.toFinset := by
    rw [hu_fin]
    exact hO'.subset
  have hchain := sum_le_nsmul_sub_of_submodularMatroidGreedyChain hg_mono hsys hO'_ind hO'_sub_u
    (c := fun o => marginalGain g B o) fun o ho t ht hoS hind => by
      have hsub_t : submodularMatroidGreedyChain g indep u t ⊆ B := by
        rw [hB_eq]
        exact monotone_submodularMatroidGreedyChain g indep u ht.le
      calc marginalGain g B o
          ≤ marginalGain g (submodularMatroidGreedyChain g indep u t) o :=
            hg_sub.marginalGain_le_of_monotone hg_mono o hsub_t
        _ ≤ g (submodularMatroidGreedyChain g indep u (t + 1)) -
              g (submodularMatroidGreedyChain g indep u t) :=
            sub_le_sub_right (le_submodularMatroidGreedyChain_succ
              (List.mem_toFinset.mp (hO'_sub_u ho)) hoS hind) _
  rw [← hB_eq, one_nsmul] at hchain
  have hg_empty : g ∅ = f S := by simp [g]
  have hmg_eq : setMarginalGain f A O' = setMarginalGain g B O' := by
    simp only [setMarginalGain_eq, g, A, Finset.union_assoc]
  dsimp only [postGreedy]
  change setMarginalGain f A O' ≤ f A - f S
  rw [hmg_eq]
  calc setMarginalGain g B O'
      ≤ ∑ o ∈ O', marginalGain g B o := submodular_setMarginalGain_le_sum_marginalGain hg_sub B O'
    _ ≤ g B - g ∅ := hchain
    _ = f A - f S := by rw [hg_empty]

/-- **Theorem `thm:standard_greedy`** (`main.tex:1233-1275`):
Running Algorithm `alg:greedy` (`postGreedy`) on the output `S` of monotone `blockGreedyMono`
(with `φ = blockPhi k_min` and `r j = k j / φ`) returns `A ∈ P` satisfying
`max (1 / 2) (1 - 1 / e - 1 / (φ + 1)) * f OPT ≤ f A`. -/
theorem block_greedy_then_standard_greedy_guarantee {N : ℕ} {P : DisjointPartition α (Fin N)}
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hmono : Monotone f) (hf0 : 0 ≤ f ∅)
    {k : Fin N → ℕ} {k_min : ℕ} (hk4 : 4 ≤ k_min) (hk_min : ∀ j : Fin N, k_min ≤ k j)
    {OPT : Finset α} (hOPT : IsPartitionCapFeasible P k OPT) :
    let φ := blockPhi k_min
    let S := blockGreedyMono P f (fun j => k j / φ) φ
    let A := postGreedy P f k S
    IsPartitionCapFeasible P k A ∧
    max (1 / 2 : ℝ) (1 - 1 / Real.exp 1 - 1 / ((φ : ℝ) + 1)) * f OPT ≤ f A := by
  classical
  set φ := blockPhi k_min
  set r : Fin N → ℕ := fun j => k j / φ
  set S := blockGreedyMono P f r φ
  set A := postGreedy P f k S
  have hφ1 : 1 ≤ φ := one_le_blockPhi hk4
  have hφ0 : 0 < φ := by omega
  have hblock := block_greedy_mono_guarantee hf hmono hf0 hk4 hk_min hOPT
  have hS_P' : IsPartitionCapFeasible P (fun j => φ * r j) S :=
    blockGreedyMonoPrefix_cap φ
  have hpost := postGreedy_spec hf hmono hblock.1
  refine ⟨hpost.2.1, ?_⟩
  have hbound_block : (1 - 1 / Real.exp 1 - 1 / ((φ : ℝ) + 1)) * f OPT ≤ f A :=
    hblock.2.trans (hmono hpost.1)
  -- Split `OPT` into `O ∈ P'` (`|O ∩ U_j| ≤ φ * r_j`) and `O'' ∈ P / S`
  let O_part : Fin N → Finset α := fun j => ((OPT ∩ P.part j).toList.take (φ * r j)).toFinset
  let O : Finset α := Finset.univ.biUnion O_part
  let O'' : Finset α := (OPT \ O) \ S
  have hO_sub_OPT : O ⊆ OPT := by
    intro x hx
    obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hx
    have hmem := List.mem_of_mem_take (List.mem_toFinset.mp hxj)
    exact (Finset.mem_inter.mp (Finset.mem_toList.mp hmem)).1
  have hO_part_sub : ∀ j : Fin N, O_part j ⊆ OPT ∩ P.part j := fun j x hx =>
    Finset.mem_toList.mp (List.mem_of_mem_take (List.mem_toFinset.mp hx))
  have hO_inter : ∀ j : Fin N, O ∩ P.part j = O_part j := by
    intro j
    ext x
    simp only [O, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨j', hxj'⟩, hxj⟩
      have hj' : j' = j := by
        by_contra hne
        exact Finset.disjoint_left.mp (P.pairwise_disjoint hne)
          (Finset.mem_inter.mp (hO_part_sub j' hxj')).2 hxj
      exact hj' ▸ hxj'
    · intro hxj
      exact ⟨⟨j, hxj⟩, (Finset.mem_inter.mp (hO_part_sub j hxj)).2⟩
  have hO_P' : IsPartitionCapFeasible P (fun j => φ * r j) O := by
    refine ⟨hO_sub_OPT.trans hOPT.subset, fun j => ?_⟩
    rw [hO_inter j]
    exact (List.toFinset_card_le _).trans (List.length_take_le _ _)
  have hO''_feas :
      IsPartitionCapFeasible (contractedPartition P S)
        (fun j => k j - (S ∩ P.part j).card) O'' := by
    refine ⟨?_, fun j => ?_⟩
    · intro x hx
      rw [Finset.mem_sdiff] at hx
      exact Finset.mem_sdiff.mpr ⟨hOPT.subset (Finset.mem_sdiff.mp hx.1).1, hx.2⟩
    · have hsub_diff : O'' ∩ (contractedPartition P S).part j ⊆ (OPT ∩ P.part j) \ O_part j := by
        intro x hx
        rw [Finset.mem_inter, contractedPartition, Finset.mem_sdiff] at hx
        have hx1 := Finset.mem_sdiff.mp hx.1.1
        have hx2 := Finset.mem_sdiff.mp hx.2
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hx1.1, hx2.1⟩, fun hmem => hx1.2 ?_⟩
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hmem⟩
      have hcard_part : (O_part j).card = min (φ * r j) (OPT ∩ P.part j).card := by
        dsimp only [O_part]
        rw [List.toFinset_card_of_nodup (Finset.nodup_toList _).take,
          List.length_take, Finset.length_toList]
      have hcard_sdiff : ((OPT ∩ P.part j) \ O_part j).card =
          (OPT ∩ P.part j).card - (O_part j).card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (hO_part_sub j)]
      have hcapOPT := hOPT.cap j
      have hcapS := hS_P'.cap j
      have hle1 : (O'' ∩ (contractedPartition P S).part j).card ≤
          ((OPT ∩ P.part j) \ O_part j).card := Finset.card_le_card hsub_diff
      omega
  have hblock_mg : setMarginalGain f A O ≤ f S - f ∅ :=
    (submodular_setMarginalGain_antitone_of_monotone hf hmono hpost.1 (C := O)).trans
      (blockGreedyMono_marginal_bound hf hmono hφ0 hO_P')
  have hpost_mg : setMarginalGain f A O'' ≤ f A - f S := hpost.2.2 O'' hO''_feas
  have hOPT_sub_union : OPT ⊆ A ∪ (O'' ∪ O) := by
    intro x hxOPT
    by_cases hxO : x ∈ O
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ hxO)
    · by_cases hxS : x ∈ S
      · exact Finset.mem_union_left _ (hpost.1 hxS)
      · exact Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hxOPT, hxO⟩, hxS⟩))
  have hcomb_mg : f OPT - f A ≤ setMarginalGain f A O'' + setMarginalGain f A O := by
    have h1 : f OPT - f A ≤ setMarginalGain f A (O'' ∪ O) := by
      rw [setMarginalGain_eq]
      exact sub_le_sub_right (hmono hOPT_sub_union) _
    have h2 : setMarginalGain f A (O'' ∪ O) ≤ setMarginalGain f A O'' + setMarginalGain f A O := by
      have hsub := hf (A ∪ O'') (A ∪ O)
      have hunion : (A ∪ O'') ∪ (A ∪ O) = A ∪ (O'' ∪ O) := by ext x; simp; tauto
      have hinter : A ⊆ (A ∪ O'') ∩ (A ∪ O) :=
        Finset.subset_inter Finset.subset_union_left Finset.subset_union_left
      have hmono_inter : f A ≤ f ((A ∪ O'') ∩ (A ∪ O)) := hmono hinter
      rw [hunion] at hsub
      simp only [setMarginalGain_eq]
      linarith
    exact h1.trans h2
  have hbound_half : (1 / 2 : ℝ) * f OPT ≤ f A := by linarith
  rcases le_total (1 / 2 : ℝ) (1 - 1 / Real.exp 1 - 1 / ((φ : ℝ) + 1)) with hle | hle
  · rw [max_eq_right hle]; exact hbound_block
  · rw [max_eq_left hle]; exact hbound_half

end PostGreedy

end Papers.arxiv_2601_11755
