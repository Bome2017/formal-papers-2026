module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Carlucci, Andrea D'Amico, "An
   equivalent form of Hindman's Theorem", arXiv:2609.37159, https://arxiv.org/abs/2609.37159.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2609_37159.Defs

import PaperLib.Combinatorics.IPSet.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Hindman
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Pairwise
import Mathlib.Data.Set.Finite.Basic

/-!
# Equivalence of Hindman's Finite Sums Theorem and Theorem A

This module proves the equivalence between Hindman's finite sums theorem and Theorem A from
Carlucci and D'Amico, *An equivalent form of Hindman's Theorem* (`arXiv:2609.37159`), together
with unconditional proofs of both theorems under standard Lean axioms and the cardinality-2-and-4
refined implication from Section 4.

## Main declarations

- `Papers.arxiv_2609_37159.hindman_implies_theoremA`:
  proof that Hindman's finite sums theorem implies Theorem A via prefix sums.
- `Papers.arxiv_2609_37159.exists_intervalBlocks_of_nonempty`:
  decomposition of any non-empty `Finset ℕ` into maximal contiguous intervals.
- `Papers.arxiv_2609_37159.theoremA_implies_hindman`:
  proof that Theorem A implies Hindman's finite sums theorem via consecutive differences.
- `Papers.arxiv_2609_37159.hindman_iff_theoremA`:
  equivalence `HindmanFiniteSums ↔ TheoremA`.
- `Papers.arxiv_2609_37159.hindmanFiniteSums_holds`,
  `Papers.arxiv_2609_37159.theoremA_holds`:
  unconditional proofs of Hindman's finite sums theorem and Theorem A in Lean with standard
  axioms.
- `Papers.arxiv_2609_37159.TheoremARestricted24`,
  `Papers.arxiv_2609_37159.HindmanAtMostTwo`,
  `Papers.arxiv_2609_37159.hindmanAtMostTwo_iff_single_and_pair`,
  `Papers.arxiv_2609_37159.theoremARestricted24_implies_hindmanAtMostTwo`:
  Section 4 refinement showing Theorem A restricted to cardinalities `2` and `4` implies Hindman's
  theorem restricted to sums of at most two elements.

## Source correspondence

Corresponds to Sections 1--4 of `ht_eq_noap.tex`:
- Section 2 Proposition: `hindman_implies_theoremA`.
- Section 3 Proposition: `theoremA_implies_hindman`.
- Section 1 Theorem: `hindman_iff_theoremA`.
- Section 4 Conclusion remark: `TheoremARestricted24`, `HindmanAtMostTwo`,
  `hindmanAtMostTwo_iff_single_and_pair`, `theoremARestricted24_implies_hindmanAtMostTwo`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2609_37159

/-! ### 1. Section 2: Hindman's finite sums theorem implies Theorem A -/

private lemma prefixSum_sub_eq {x : ℕ → ℕ+} {a b : ℕ} (hab : a < b) :
    (∑ w ∈ Finset.range (b + 1), (x w : ℕ)) - (∑ w ∈ Finset.range (a + 1), (x w : ℕ)) =
      ∑ w ∈ Finset.Ico (a + 1) (b + 1), (x w : ℕ) := by
  have hsub : Finset.range (a + 1) ⊆ Finset.range (b + 1) :=
    Finset.range_mono (Nat.succ_le_succ hab.le)
  have hsdiff : (Finset.range (b + 1)) \ (Finset.range (a + 1)) = Finset.Ico (a + 1) (b + 1) := by
    ext w
    simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ico]
    omega
  have hadd := Finset.sum_sdiff (f := fun w ↦ (x w : ℕ)) hsub
  rw [hsdiff] at hadd
  rw [← hadd, Nat.add_sub_cancel_right]

/-- **Section 2 Proposition**: Hindman's finite sums theorem implies Theorem A. -/
theorem hindman_implies_theoremA : HindmanFiniteSums → TheoremA := by
  classical
  intro hHT k f hf_inv
  let c : ℕ+ → Fin k := fun x ↦ f {0, (x : ℕ)}
  obtain ⟨x, cStar, hx_mono, hx_const⟩ := hHT k c
  let sNat : ℕ → ℕ := fun j ↦ ∑ w ∈ Finset.range (j + 1), (x w : ℕ)
  have hsNat_pos : ∀ j : ℕ, 0 < sNat j := fun j ↦
    lt_of_lt_of_le (x j).2
      (Finset.single_le_sum (f := fun w ↦ (x w : ℕ)) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.lt_succ_self j)))
  have hsNat_mono : StrictMono sNat := by
    refine strictMono_nat_of_lt_succ fun j ↦ ?_
    change sNat j < ∑ w ∈ Finset.range (j + 1 + 1), (x w : ℕ)
    rw [Finset.sum_range_succ]
    exact lt_add_of_pos_right _ (x (j + 1)).2
  let s : ℕ → ℕ+ := fun j ↦ ⟨sNat j, hsNat_pos j⟩
  have hs_mono : StrictMono s := fun a b hab ↦ hsNat_mono hab
  refine ⟨s, cStar, hs_mono, fun Y hY ↦ ?_⟩
  have hY_range : Y ∈ evenFiniteSubsets (Set.range sNat) := hY
  obtain ⟨n, j, hn_pos, hj_mono, hA_eq⟩ :=
    exists_strictMono_indices_altDiffSum hsNat_mono hY_range
  let block : Fin n → Finset ℕ :=
    fun i ↦ Finset.Ico (j ⟨2 * i.1, by omega⟩ + 1) (j ⟨2 * i.1 + 1, by omega⟩ + 1)
  have hdisj : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint block := by
    intro i₁ _ i₂ _ hne
    change Disjoint (block i₁) (block i₂)
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    simp only [block, Finset.mem_Ico] at hw₁ hw₂
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hidx : (⟨2 * i₁.1 + 1, by omega⟩ : Fin (2 * n)) < ⟨2 * i₂.1, by omega⟩ :=
        Fin.mk_lt_mk.mpr (by omega)
      have hj_lt := hj_mono hidx
      omega
    · have hidx : (⟨2 * i₂.1 + 1, by omega⟩ : Fin (2 * n)) < ⟨2 * i₁.1, by omega⟩ :=
        Fin.mk_lt_mk.mpr (by omega)
      have hj_lt := hj_mono hidx
      omega
  let F : Finset ℕ := Finset.univ.biUnion block
  have hF_ne : F.Nonempty := by
    let i0 : Fin n := ⟨0, hn_pos⟩
    have hj_lt : j ⟨2 * i0.1, by omega⟩ < j ⟨2 * i0.1 + 1, by omega⟩ :=
      hj_mono (Fin.mk_lt_mk.mpr (by omega))
    exact ⟨j ⟨2 * i0.1, by omega⟩ + 1,
      Finset.mem_biUnion.mpr ⟨i0, Finset.mem_univ i0,
        Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩⟩
  have hsum_F : ∑ w ∈ F, (x w : ℕ) = altDiffSum Y := by
    rw [Finset.sum_biUnion hdisj, hA_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hj_lt : j ⟨2 * i.1, by omega⟩ < j ⟨2 * i.1 + 1, by omega⟩ :=
      hj_mono (Fin.mk_lt_mk.mpr (by omega))
    exact (prefixSum_sub_eq hj_lt).symm
  have hA_pos : 0 < altDiffSum Y := altDiffSum_pos hY.1 hY.2.1
  let m : ℕ+ := ⟨altDiffSum Y, hA_pos⟩
  have hm_mem : m ∈ finiteSumsPNat (Set.range x) :=
    (mem_finiteSumsPNat_range_iff_of_injective hx_mono.injective).mpr ⟨F, hF_ne, hsum_F⟩
  have hcm : c m = cStar := hx_const m hm_mem
  have hpair_mem : ({0, altDiffSum Y} : Finset ℕ) ∈ evenFiniteSubsets Set.univ :=
    ⟨⟨0, by simp⟩, ⟨1, Finset.card_pair hA_pos.ne⟩, Set.subset_univ _⟩
  have hpair_alt : altDiffSum ({0, altDiffSum Y} : Finset ℕ) = altDiffSum Y :=
    altDiffSum_zero_pair hA_pos
  have hinv_eq : f Y = f {0, altDiffSum Y} :=
    hf_inv (evenFiniteSubsets_mono (Set.subset_univ _) hY) hpair_mem hpair_alt.symm
  exact hinv_eq.trans hcm

/-! ### 2. Section 3: Contiguous interval blocks, subsequence extraction, and Theorem A → HT -/

/-- Decomposition of any non-empty `Finset ℕ` into `n ≥ 1` maximal contiguous intervals
`Finset.Icc (a v) (b v)` separated by `b v₁ + 1 < a v₂`. -/
theorem exists_intervalBlocks_of_nonempty {F : Finset ℕ} (hF : F.Nonempty) :
    ∃ (n : ℕ) (a b : Fin n → ℕ),
      0 < n ∧
      (∀ v : Fin n, a v ≤ b v) ∧
      (∀ v₁ v₂ : Fin n, v₁ < v₂ → b v₁ + 1 < a v₂) ∧
      F = Finset.univ.biUnion (fun v : Fin n ↦ Finset.Icc (a v) (b v)) ∧
      (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
        (fun v ↦ Finset.Icc (a v) (b v)) := by
  classical
  induction hcard : F.card using Nat.strong_induction_on generalizing F with
  | ind k ih =>
    let a₀ := F.min' hF
    let M := F.max' hF
    have ha₀_le_M : a₀ ≤ M := F.min'_le M (F.max'_mem hF)
    have hM1_notMem : M + 1 ∉ F := by
      intro hmem
      have hle := F.le_max' (M + 1) hmem
      omega
    let S_out : Finset ℕ := (Finset.Icc a₀ (M + 1)).filter (· ∉ F)
    have hS_ne : S_out.Nonempty :=
      ⟨M + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hM1_notMem⟩⟩
    let m := S_out.min' hS_ne
    have hm_mem := Finset.min'_mem S_out hS_ne
    have hm_Icc : a₀ ≤ m ∧ m ≤ M + 1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hm_mem).1
    have hm_notMem : m ∉ F := (Finset.mem_filter.mp hm_mem).2
    have ha₀_lt_m : a₀ < m := by
      rcases eq_or_lt_of_le hm_Icc.1 with heq | hlt
      · exact absurd (heq ▸ F.min'_mem hF) hm_notMem
      · exact hlt
    let b₀ := m - 1
    have ha₀_le_b₀ : a₀ ≤ b₀ := by omega
    have hb₀1_notMem : b₀ + 1 ∉ F := by
      have heq : b₀ + 1 = m := by omega
      rwa [heq]
    have hIcc_sub : Finset.Icc a₀ b₀ ⊆ F := by
      intro z hz
      rw [Finset.mem_Icc] at hz
      by_contra hz_not
      have hz_Sout : z ∈ S_out :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hz.1, by omega⟩, hz_not⟩
      have hm_le := S_out.min'_le z hz_Sout
      omega
    let F' := F \ Finset.Icc a₀ b₀
    have hF'_gt : ∀ z ∈ F', b₀ + 1 < z := by
      intro z hz
      rw [Finset.mem_sdiff, Finset.mem_Icc] at hz
      have hza₀ : a₀ ≤ z := F.min'_le z hz.1
      have hzb₀ : b₀ < z := by omega
      have hzne : z ≠ b₀ + 1 := fun heq ↦ hb₀1_notMem (heq ▸ hz.1)
      omega
    rcases F'.eq_empty_or_nonempty with hF'_empty | hF'_ne
    · have hF_eq : F = Finset.Icc a₀ b₀ := by
        apply Finset.Subset.antisymm _ hIcc_sub
        intro z hz
        by_contra hz_not
        have hzF' : z ∈ F' := Finset.mem_sdiff.mpr ⟨hz, hz_not⟩
        rw [hF'_empty] at hzF'
        exact Finset.notMem_empty z hzF'
      refine ⟨1, fun _ ↦ a₀, fun _ ↦ b₀, Nat.zero_lt_one, fun _ ↦ ha₀_le_b₀, ?_, ?_, ?_⟩
      · intro v₁ v₂ hlt
        omega
      · ext z
        simp [hF_eq]
      · intro v₁ _ v₂ _ hne
        exact absurd (Subsingleton.elim v₁ v₂) hne
    · have ha₀_in_Icc : a₀ ∈ Finset.Icc a₀ b₀ := Finset.mem_Icc.mpr ⟨le_rfl, ha₀_le_b₀⟩
      have hF'_ssub : F' ⊂ F := by
        rw [Finset.ssubset_iff_of_subset Finset.sdiff_subset]
        exact ⟨a₀, F.min'_mem hF, fun hmem ↦ (Finset.mem_sdiff.mp hmem).2 ha₀_in_Icc⟩
      have hF'_lt : F'.card < k := hcard ▸ Finset.card_lt_card hF'_ssub
      obtain ⟨n', a', b', hn'_pos, hab', hsep', hF'_eq, hdisj'⟩ :=
        ih F'.card hF'_lt hF'_ne rfl
      let a : Fin (n' + 1) → ℕ := Fin.cons a₀ a'
      let b : Fin (n' + 1) → ℕ := Fin.cons b₀ b'
      have hab : ∀ v : Fin (n' + 1), a v ≤ b v := by
        intro v
        refine Fin.cases ?_ ?_ v
        · exact ha₀_le_b₀
        · intro v'
          exact hab' v'
      have hsep : ∀ v₁ v₂ : Fin (n' + 1), v₁ < v₂ → b v₁ + 1 < a v₂ := by
        intro v₁ v₂ hlt
        refine Fin.cases (motive := fun v₁ ↦ ∀ v₂, v₁ < v₂ → b v₁ + 1 < a v₂)
          (fun v₂ hlt0 ↦ ?_) (fun v₁' v₂ hltS ↦ ?_) v₁ v₂ hlt
        · refine Fin.cases (motive := fun v₂ ↦ (0 : Fin (n' + 1)) < v₂ → b 0 + 1 < a v₂)
            (fun h ↦ absurd h (lt_irrefl 0)) (fun v₂' _ ↦ ?_) v₂ hlt0
          have ha'_mem : a' v₂' ∈ F' := by
            rw [hF'_eq]
            exact Finset.mem_biUnion.mpr
              ⟨v₂', Finset.mem_univ v₂', Finset.mem_Icc.mpr ⟨le_rfl, hab' v₂'⟩⟩
          exact hF'_gt (a' v₂') ha'_mem
        · refine Fin.cases (motive := fun v₂ ↦ v₁'.succ < v₂ → b v₁'.succ + 1 < a v₂)
            (fun h ↦ absurd h (Fin.not_lt_zero _))
            (fun v₂' hlt' ↦ hsep' v₁' v₂' (Fin.succ_lt_succ_iff.mp hlt')) v₂ hltS
      have hF_union : F = Finset.Icc a₀ b₀ ∪ F' := by
        ext z
        simp only [F', Finset.mem_union, Finset.mem_sdiff]
        constructor
        · intro hz
          by_cases hzI : z ∈ Finset.Icc a₀ b₀
          · exact Or.inl hzI
          · exact Or.inr ⟨hz, hzI⟩
        · rintro (hzI | ⟨hzF, _⟩)
          · exact hIcc_sub hzI
          · exact hzF
      have hF_eq : F = Finset.univ.biUnion (fun v : Fin (n' + 1) ↦ Finset.Icc (a v) (b v)) := by
        ext z
        rw [hF_union, Finset.mem_union, hF'_eq]
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_succ]
        rfl
      have hdisj : (↑(Finset.univ : Finset (Fin (n' + 1))) : Set (Fin (n' + 1))).PairwiseDisjoint
          (fun v ↦ Finset.Icc (a v) (b v)) := by
        intro v₁ _ v₂ _ hne
        change Disjoint (Finset.Icc (a v₁) (b v₁)) (Finset.Icc (a v₂) (b v₂))
        rw [Finset.disjoint_left]
        intro z hz₁ hz₂
        rw [Finset.mem_Icc] at hz₁ hz₂
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have := hsep v₁ v₂ hlt
          omega
        · have := hsep v₂ v₁ hlt
          omega
      exact ⟨n' + 1, a, b, Nat.succ_pos n', hab, hsep, hF_eq, hdisj⟩

private lemma card_blocks_le_card {F : Finset ℕ} {n : ℕ} {a b : Fin n → ℕ}
    (hab : ∀ v : Fin n, a v ≤ b v)
    (hF_eq : F = Finset.univ.biUnion (fun v : Fin n ↦ Finset.Icc (a v) (b v)))
    (hdisj : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
      (fun v ↦ Finset.Icc (a v) (b v))) :
    n ≤ F.card := by
  have hcard_F : F.card = ∑ v : Fin n, (Finset.Icc (a v) (b v)).card := by
    rw [hF_eq, Finset.card_biUnion hdisj]
  have hle : ∑ _v : Fin n, 1 ≤ ∑ v : Fin n, (Finset.Icc (a v) (b v)).card := by
    refine Finset.sum_le_sum fun v _ ↦ ?_
    rw [Nat.card_Icc]
    have := hab v
    omega
  simpa [hcard_F] using hle

private lemma strictMono_add_sub_le {f : ℕ → ℕ} (hf : StrictMono f) :
    ∀ a b : ℕ, a ≤ b → f a + (b - a) ≤ f b := by
  intro a b hab
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    have hlt : f (a + d) < f (a + (d + 1)) := hf (by omega)
    omega

private def diffMonoSubseq (s : ℕ → ℕ+) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | j + 2 =>
    diffMonoSubseq s (j + 1) +
      ((s (diffMonoSubseq s (j + 1)) : ℕ) - (s (diffMonoSubseq s j) : ℕ)) + 1

private lemma strictMono_diffMonoSubseq (s : ℕ → ℕ+) : StrictMono (diffMonoSubseq s) := by
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  rcases j with _ | j
  · dsimp only [diffMonoSubseq]
    exact Nat.zero_lt_one
  · change diffMonoSubseq s (j + 1) <
      diffMonoSubseq s (j + 1) +
        ((s (diffMonoSubseq s (j + 1)) : ℕ) - (s (diffMonoSubseq s j) : ℕ)) + 1
    omega

private lemma exists_subseq_strictMono_diff {s : ℕ → ℕ+} (hs : StrictMono s) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ x : ℕ → ℕ+, StrictMono x ∧
        ∀ j : ℕ, (x j : ℕ) = (s (φ (j + 1)) : ℕ) - (s (φ j) : ℕ) := by
  let φ := diffMonoSubseq s
  have hφ : StrictMono φ := strictMono_diffMonoSubseq s
  have hs_coe : StrictMono (fun n ↦ (s n : ℕ)) := fun a b hab ↦ hs hab
  have hx_pos : ∀ j : ℕ, 0 < (s (φ (j + 1)) : ℕ) - (s (φ j) : ℕ) := fun j ↦
    Nat.sub_pos_of_lt (hs_coe (hφ (Nat.lt_succ_self j)))
  let x : ℕ → ℕ+ := fun j ↦ ⟨(s (φ (j + 1)) : ℕ) - (s (φ j) : ℕ), hx_pos j⟩
  have hx_mono : StrictMono x := by
    refine strictMono_nat_of_lt_succ fun j ↦ ?_
    change (s (φ (j + 1)) : ℕ) - (s (φ j) : ℕ) <
      (s (φ (j + 2)) : ℕ) - (s (φ (j + 1)) : ℕ)
    have hle := strictMono_add_sub_le hs_coe (φ (j + 1)) (φ (j + 2))
      (hφ (Nat.lt_succ_self (j + 1))).le
    have hstep : φ (j + 2) - φ (j + 1) =
        ((s (φ (j + 1)) : ℕ) - (s (φ j) : ℕ)) + 1 := by
      dsimp only [φ, diffMonoSubseq]
      omega
    omega
  exact ⟨φ, hφ, x, hx_mono, fun _ ↦ rfl⟩

private lemma sum_Icc_sub_eq {g : ℕ → ℕ} (hg : StrictMono g) {p q : ℕ} (hpq : p ≤ q) :
    ∑ w ∈ Finset.Icc p q, (g (w + 1) - g w) = g (q + 1) - g p := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpq
  induction d with
  | zero => simp
  | succ d ih =>
    have hIcc : Finset.Icc p (p + (d + 1)) = insert (p + d + 1) (Finset.Icc p (p + d)) := by
      ext w
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnot : p + d + 1 ∉ Finset.Icc p (p + d) := by
      rw [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnot, ih (by omega)]
    have h1 : g p < g (p + d + 1) := hg (by omega)
    have h2 : g (p + d + 1) < g (p + d + 1 + 1) := hg (by omega)
    have hidx : p + (d + 1) + 1 = p + d + 1 + 1 := by omega
    rw [hidx]
    omega

private lemma exists_evenSubset_altDiffSum_eq_sum
    {s : ℕ → ℕ+} {φ : ℕ → ℕ} (hs : StrictMono s) (hφ : StrictMono φ)
    {x : ℕ → ℕ+} (hx_eq : ∀ j : ℕ, (x j : ℕ) = (s (φ (j + 1)) : ℕ) - (s (φ j) : ℕ))
    {F : Finset ℕ} (hF_ne : F.Nonempty) :
    ∃ (n : ℕ) (Y : Finset ℕ),
      0 < n ∧ n ≤ F.card ∧ Y.card = 2 * n ∧
      Y ∈ evenFiniteSubsets (Set.range (fun j ↦ (s j : ℕ))) ∧
      altDiffSum Y = ∑ w ∈ F, (x w : ℕ) := by
  classical
  let s' : ℕ → ℕ+ := fun j ↦ s (φ j)
  have hs'_mono : StrictMono s' := hs.comp hφ
  obtain ⟨n, a, b, hn_pos, hab, hsep, hF_eq, hdisj⟩ :=
    exists_intervalBlocks_of_nonempty hF_ne
  have hn_le : n ≤ F.card := card_blocks_le_card hab hF_eq hdisj
  have hsum_block :
      ∑ w ∈ F, (x w : ℕ) = ∑ v : Fin n, ((s' (b v + 1) : ℕ) - (s' (a v) : ℕ)) := by
    rw [hF_eq, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hcongr : ∑ w ∈ Finset.Icc (a v) (b v), (x w : ℕ) =
        ∑ w ∈ Finset.Icc (a v) (b v), ((s' (w + 1) : ℕ) - (s' w : ℕ)) :=
      Finset.sum_congr rfl fun w _ ↦ hx_eq w
    rw [hcongr]
    exact sum_Icc_sub_eq (fun j₁ j₂ hj ↦ hs'_mono hj) (hab v)
  let u : Fin n → ℕ := fun v ↦ (s' (a v) : ℕ)
  let w : Fin n → ℕ := fun v ↦ (s' (b v + 1) : ℕ)
  have huw : ∀ v : Fin n, u v < w v := fun v ↦
    hs'_mono (Nat.lt_succ_of_le (hab v))
  have hsep_uw : ∀ v₁ v₂ : Fin n, v₁ < v₂ → w v₁ < u v₂ := fun v₁ v₂ hv ↦
    hs'_mono (hsep v₁ v₂ hv)
  let Y : Finset ℕ := Finset.univ.biUnion (fun v : Fin n ↦ ({u v, w v} : Finset ℕ))
  obtain ⟨hY_card, hY_alt⟩ := altDiffSum_biUnion_pairs u w huw hsep_uw
  change Y.card = 2 * n at hY_card
  change altDiffSum Y = ∑ v : Fin n, (w v - u v) at hY_alt
  have hY_ne : Y.Nonempty := Finset.card_pos.mp (by omega)
  have hY_even : Even Y.card := ⟨n, by omega⟩
  have hY_sub : (Y : Set ℕ) ⊆ Set.range (fun j ↦ (s j : ℕ)) := by
    intro z hz
    rw [Finset.mem_coe, Finset.mem_biUnion] at hz
    obtain ⟨v, _, hzv⟩ := hz
    rcases Finset.mem_insert.mp hzv with rfl | hzw
    · exact ⟨φ (a v), rfl⟩
    · rw [Finset.mem_singleton] at hzw
      subst hzw
      exact ⟨φ (b v + 1), rfl⟩
  exact ⟨n, Y, hn_pos, hn_le, hY_card, ⟨hY_ne, hY_even, hY_sub⟩, hY_alt.trans hsum_block.symm⟩

/-- **Section 3 Proposition**: Theorem A implies Hindman's finite sums
theorem. -/
theorem theoremA_implies_hindman : TheoremA → HindmanFiniteSums := by
  classical
  intro hA k c
  let f : Finset ℕ → Fin k := fun Y ↦
    if h : 0 < altDiffSum Y then c ⟨altDiffSum Y, h⟩ else c 1
  have hf_inv : IsAltSumInvariant f := by
    intro Y Z hY hZ hEq
    have hY_pos : 0 < altDiffSum Y := altDiffSum_pos hY.1 hY.2.1
    have hZ_pos : 0 < altDiffSum Z := altDiffSum_pos hZ.1 hZ.2.1
    simp only [f, hY_pos, hZ_pos, ↓reduceDIte]
    congr 1
    exact PNat.coe_inj.mp hEq
  obtain ⟨s, cStar, hs_mono, hs_const⟩ := hA k f hf_inv
  obtain ⟨φ, hφ_mono, x, hx_mono, hx_eq⟩ := exists_subseq_strictMono_diff hs_mono
  refine ⟨x, cStar, hx_mono, fun m hm ↦ ?_⟩
  obtain ⟨F, hF_ne, hsum_F⟩ :=
    (mem_finiteSumsPNat_range_iff_of_injective hx_mono.injective).mp hm
  obtain ⟨_, Y, _, _, _, hY_mem, hY_alt⟩ :=
    exists_evenSubset_altDiffSum_eq_sum hs_mono hφ_mono hx_eq hF_ne
  have hfY : f Y = cStar := hs_const Y hY_mem
  have hA_eq : altDiffSum Y = (m : ℕ) := hY_alt.trans hsum_F
  have hA_pos : 0 < altDiffSum Y := altDiffSum_pos hY_mem.1 hY_mem.2.1
  simp only [f, hA_pos, ↓reduceDIte] at hfY
  have hm_eq : (⟨altDiffSum Y, hA_pos⟩ : ℕ+) = m := PNat.coe_inj.mp hA_eq
  rwa [hm_eq] at hfY

/-! ### 3. Section 1 Main Theorem and unconditional proofs under standard Lean axioms -/

/-- **Main Theorem**: Hindman's finite sums theorem is equivalent to
Theorem A. -/
theorem hindman_iff_theoremA : HindmanFiniteSums ↔ TheoremA :=
  ⟨hindman_implies_theoremA, theoremA_implies_hindman⟩

private noncomputable def strictMonoBlockBounds (a : Stream' ℕ+) : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | n + 1 =>
    let p := strictMonoBlockBounds a n
    (p.1 + p.2, (∑ i ∈ Finset.Ico p.1 (p.1 + p.2), (a.get i : ℕ)) + 1)

private lemma strictMonoBlockBounds_len_pos (a : Stream' ℕ+) (n : ℕ) :
    0 < (strictMonoBlockBounds a n).2 := by
  cases n with
  | zero => exact Nat.zero_lt_one
  | succ n =>
    dsimp only [strictMonoBlockBounds]
    exact Nat.succ_pos _

private lemma strictMonoBlockBounds_start_mono (a : Stream' ℕ+) :
    Monotone (fun n ↦ (strictMonoBlockBounds a n).1) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  change (strictMonoBlockBounds a n).1 ≤
    (strictMonoBlockBounds a n).1 + (strictMonoBlockBounds a n).2
  exact Nat.le_add_right _ _

/-- **Unconditional Hindman's finite sums theorem**: proved under standard Lean axioms from
`Mathlib.Combinatorics.Hindman`. -/
theorem hindmanFiniteSums_holds : HindmanFiniteSums := by
  classical
  intro k c
  let s : Set (Set ℕ+) := Set.range (fun i : Fin k ↦ {n : ℕ+ | c n = i})
  have hs_fin : s.Finite := Set.finite_range _
  have hs_cov : (⊤ : Set ℕ+) ⊆ ⋃₀ s := by
    intro n _
    exact Set.mem_sUnion.mpr ⟨{m : ℕ+ | c m = c n}, ⟨c n, rfl⟩, rfl⟩
  obtain ⟨C, ⟨cStar, rfl⟩, a, ha⟩ := Hindman.exists_FS_of_finite_cover s hs_fin hs_cov
  let I : ℕ → Finset ℕ := fun n ↦
    Finset.Ico (strictMonoBlockBounds a n).1
      ((strictMonoBlockBounds a n).1 + (strictMonoBlockBounds a n).2)
  have hI_ne : ∀ n : ℕ, (I n).Nonempty := fun n ↦
    ⟨(strictMonoBlockBounds a n).1, Finset.mem_Ico.mpr
      ⟨le_rfl, Nat.lt_add_of_pos_right (strictMonoBlockBounds_len_pos a n)⟩⟩
  let blockSum : ℕ → ℕ := fun n ↦ ∑ i ∈ I n, (a.get i : ℕ)
  have hblockSum_pos : ∀ n : ℕ, 0 < blockSum n := fun n ↦ by
    obtain ⟨i₀, hi₀⟩ := hI_ne n
    exact lt_of_lt_of_le (a.get i₀).2
      (Finset.single_le_sum (f := fun i ↦ (a.get i : ℕ)) (fun _ _ ↦ Nat.zero_le _) hi₀)
  let x : ℕ → ℕ+ := fun n ↦ ⟨blockSum n, hblockSum_pos n⟩
  have hx_mono : StrictMono x := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    change blockSum n < blockSum (n + 1)
    have hge : ∑ _i ∈ I (n + 1), 1 ≤ ∑ i ∈ I (n + 1), (a.get i : ℕ) :=
      Finset.sum_le_sum fun i _ ↦ (a.get i).2
    have hcard_I : (I (n + 1)).card = blockSum n + 1 := by
      dsimp only [I, strictMonoBlockBounds, blockSum]
      rw [Nat.card_Ico]
      omega
    simp only [Finset.sum_const, smul_eq_mul, mul_one, hcard_I] at hge
    change blockSum n + 1 ≤ blockSum (n + 1) at hge
    omega
  have hdisj : (Set.univ : Set ℕ).PairwiseDisjoint I := by
    intro n₁ _ n₂ _ hne
    change Disjoint (I n₁) (I n₂)
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [I, Finset.mem_Ico] at hi₁ hi₂
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hle := strictMonoBlockBounds_start_mono a (Nat.succ_le_of_lt hlt)
      change (strictMonoBlockBounds a n₁).1 + (strictMonoBlockBounds a n₁).2 ≤
        (strictMonoBlockBounds a n₂).1 at hle
      omega
    · have hle := strictMonoBlockBounds_start_mono a (Nat.succ_le_of_lt hlt)
      change (strictMonoBlockBounds a n₂).1 + (strictMonoBlockBounds a n₂).2 ≤
        (strictMonoBlockBounds a n₁).1 at hle
      omega
  refine ⟨x, cStar, hx_mono, fun m hm ↦ ?_⟩
  obtain ⟨F, hF_ne, hsum_F⟩ :=
    (mem_finiteSumsPNat_range_iff_of_injective hx_mono.injective).mp hm
  let H : Finset ℕ := F.biUnion I
  have hH_ne : H.Nonempty := by
    obtain ⟨n₀, hn₀⟩ := hF_ne
    obtain ⟨i₀, hi₀⟩ := hI_ne n₀
    exact ⟨i₀, Finset.mem_biUnion.mpr ⟨n₀, hn₀, hi₀⟩⟩
  have hH_sum : ∑ i ∈ H, (a.get i : ℕ) = (m : ℕ) := by
    rw [Finset.sum_biUnion (fun n₁ _ n₂ _ hne ↦ hdisj (Set.mem_univ n₁) (Set.mem_univ n₂) hne)]
    exact hsum_F
  exact ha m (Hindman.fs_pnat_iff_exists_finsetSum.mpr ⟨H, hH_ne, hH_sum⟩)

/-- **Unconditional Theorem A**: proved under standard Lean axioms from `hindmanFiniteSums_holds`
and `hindman_implies_theoremA`. -/
theorem theoremA_holds : TheoremA :=
  hindman_implies_theoremA hindmanFiniteSums_holds

/-! ### 4. Section 4 Conclusion: Cardinality-2-and-4 restriction implies sums of at most 2 -/

/-- Invariance of a coloring `f : Finset ℕ → α` restricted to sets in `E(ℕ)` of cardinality
`2` or `4`. -/
def IsAltSumInvariantOn24 {α : Type*} (f : Finset ℕ → α) : Prop :=
  ∀ ⦃Y Z : Finset ℕ⦄,
    Y ∈ evenFiniteSubsets Set.univ →
    Z ∈ evenFiniteSubsets Set.univ →
    (Y.card = 2 ∨ Y.card = 4) →
    (Z.card = 2 ∨ Z.card = 4) →
    altDiffSum Y = altDiffSum Z →
    f Y = f Z

/-- Definitional equality for `IsAltSumInvariantOn24`. -/
theorem isAltSumInvariantOn24_def {α : Type*} (f : Finset ℕ → α) :
    IsAltSumInvariantOn24 f =
      (∀ ⦃Y Z : Finset ℕ⦄,
        Y ∈ evenFiniteSubsets Set.univ →
        Z ∈ evenFiniteSubsets Set.univ →
        (Y.card = 2 ∨ Y.card = 4) →
        (Z.card = 2 ∨ Z.card = 4) →
        altDiffSum Y = altDiffSum Z →
        f Y = f Z) :=
  rfl

/-- Restriction of Theorem A to subsets of cardinality equal to `2` and `4`. -/
def TheoremARestricted24 : Prop :=
  ∀ (k : ℕ) (f : Finset ℕ → Fin k), IsAltSumInvariantOn24 f →
    ∃ (s : ℕ → ℕ+) (cStar : Fin k), StrictMono s ∧
      ∀ Y ∈ evenFiniteSubsets (Set.range (fun j ↦ (s j : ℕ))),
        (Y.card = 2 ∨ Y.card = 4) → f Y = cStar

/-- Definitional equality for `TheoremARestricted24`. -/
theorem theoremARestricted24_def :
    TheoremARestricted24 =
      (∀ (k : ℕ) (f : Finset ℕ → Fin k), IsAltSumInvariantOn24 f →
        ∃ (s : ℕ → ℕ+) (cStar : Fin k), StrictMono s ∧
          ∀ Y ∈ evenFiniteSubsets (Set.range (fun j ↦ (s j : ℕ))),
            (Y.card = 2 ∨ Y.card = 4) → f Y = cStar) :=
  rfl

/-- Restriction of Hindman's finite sums theorem to non-empty sums of at most two distinct
elements from the sequence `x : ℕ → ℕ+`. -/
def HindmanAtMostTwo : Prop :=
  ∀ (k : ℕ) (c : ℕ+ → Fin k),
    ∃ (x : ℕ → ℕ+) (cStar : Fin k), StrictMono x ∧
      ∀ (F : Finset ℕ+), F.Nonempty → F.card ≤ 2 → (F : Set ℕ+) ⊆ Set.range x →
        ∀ m : ℕ+, (m : ℕ) = ∑ y ∈ F, (y : ℕ) → c m = cStar

/-- Definitional equality for `HindmanAtMostTwo`. -/
theorem hindmanAtMostTwo_def :
    HindmanAtMostTwo =
      (∀ (k : ℕ) (c : ℕ+ → Fin k),
        ∃ (x : ℕ → ℕ+) (cStar : Fin k), StrictMono x ∧
          ∀ (F : Finset ℕ+), F.Nonempty → F.card ≤ 2 → (F : Set ℕ+) ⊆ Set.range x →
            ∀ m : ℕ+, (m : ℕ) = ∑ y ∈ F, (y : ℕ) → c m = cStar) :=
  rfl

/-- Equivalence between `HindmanAtMostTwo` and monochromaticity on all singletons `x i`
and all two-element sums `x i + x j` (`i < j`). -/
theorem hindmanAtMostTwo_iff_single_and_pair :
    HindmanAtMostTwo ↔
      ∀ (k : ℕ) (c : ℕ+ → Fin k),
        ∃ (x : ℕ → ℕ+) (cStar : Fin k), StrictMono x ∧
          (∀ i : ℕ, c (x i) = cStar) ∧
          (∀ i j : ℕ, i < j → c (x i + x j) = cStar) := by
  classical
  rw [hindmanAtMostTwo_def]
  constructor
  · intro h k c
    obtain ⟨x, cStar, hx_mono, hx_const⟩ := h k c
    refine ⟨x, cStar, hx_mono, fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · exact hx_const {x i} (Finset.singleton_nonempty _) (by simp)
        (by simp) (x i) (by simp)
    · have hne : x i ≠ x j := fun heq ↦ hij.ne (hx_mono.injective heq)
      have hcard : ({x i, x j} : Finset ℕ+).card ≤ 2 :=
        (Finset.card_pair hne).le
      have hsub : (({x i, x j} : Finset ℕ+) : Set ℕ+) ⊆ Set.range x := by
        intro z hz
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · exact ⟨i, rfl⟩
        · exact ⟨j, rfl⟩
      have hsum : ((x i + x j : ℕ+) : ℕ) =
          ∑ y ∈ ({x i, x j} : Finset ℕ+), (y : ℕ) := by
        rw [Finset.sum_pair hne, PNat.add_coe]
      exact hx_const {x i, x j} ⟨x i, by simp⟩ hcard hsub (x i + x j) hsum
  · intro h k c
    obtain ⟨x, cStar, hx_mono, h1, h2⟩ := h k c
    refine ⟨x, cStar, hx_mono, fun F hF_ne hF_card hF_sub m hm_sum ↦ ?_⟩
    have hcard_pos : 0 < F.card := Finset.card_pos.mpr hF_ne
    have hcard_cases : F.card = 1 ∨ F.card = 2 := by omega
    rcases hcard_cases with hcard1 | hcard2
    · obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hcard1
      obtain ⟨i, hi⟩ := hF_sub (Finset.mem_singleton_self y)
      rw [← hi, Finset.sum_singleton] at hm_sum
      have hm_eq : m = x i := PNat.coe_inj.mp hm_sum
      subst hm_eq
      exact h1 i
    · obtain ⟨y₁, y₂, hne, rfl⟩ := Finset.card_eq_two.mp hcard2
      obtain ⟨i₁, hi₁⟩ := hF_sub (Finset.mem_insert_self y₁ _)
      obtain ⟨i₂, hi₂⟩ := hF_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y₂))
      rw [← hi₁, ← hi₂] at hne hm_sum
      have hij_ne : i₁ ≠ i₂ := fun heq ↦ hne (congrArg x heq)
      rw [Finset.sum_pair hne] at hm_sum
      rcases lt_or_gt_of_ne hij_ne with hij | hij
      · have hm_eq : m = x i₁ + x i₂ := PNat.coe_inj.mp (by rw [hm_sum, PNat.add_coe])
        subst hm_eq
        exact h2 i₁ i₂ hij
      · have hm_eq : m = x i₂ + x i₁ :=
          PNat.coe_inj.mp (by rw [hm_sum, Nat.add_comm, PNat.add_coe])
        subst hm_eq
        exact h2 i₂ i₁ hij

/-- **Section 4 Conclusion remark**: Theorem A restricted to sets of cardinality equal to `2` and
`4` implies the restriction of Hindman's theorem to sums of at most two elements. -/
theorem theoremARestricted24_implies_hindmanAtMostTwo :
    TheoremARestricted24 → HindmanAtMostTwo := by
  classical
  intro hA24 k c
  let f : Finset ℕ → Fin k := fun Y ↦
    if h : 0 < altDiffSum Y then c ⟨altDiffSum Y, h⟩ else c 1
  have hf_inv : IsAltSumInvariantOn24 f := by
    intro Y Z hY hZ _ _ hEq
    have hY_pos : 0 < altDiffSum Y := altDiffSum_pos hY.1 hY.2.1
    have hZ_pos : 0 < altDiffSum Z := altDiffSum_pos hZ.1 hZ.2.1
    simp only [f, hY_pos, hZ_pos, ↓reduceDIte]
    congr 1
    exact PNat.coe_inj.mp hEq
  obtain ⟨s, cStar, hs_mono, hs_const⟩ := hA24 k f hf_inv
  obtain ⟨φ, hφ_mono, x, hx_mono, hx_eq⟩ := exists_subseq_strictMono_diff hs_mono
  refine ⟨x, cStar, hx_mono, fun G hG_ne hG_card hG_sub m hm_sum ↦ ?_⟩
  have hsub : ∀ y ∈ G, ∃ j : ℕ, x j = y := fun y hy ↦ hG_sub hy
  choose g hg using fun y : G ↦ hsub y.1 y.2
  let F : Finset ℕ := G.attach.image g
  have hF_ne : F.Nonempty := by
    obtain ⟨y, hy⟩ := hG_ne
    exact ⟨g ⟨y, hy⟩, Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach G _, rfl⟩⟩
  have hF_card : F.card ≤ 2 :=
    (Finset.card_image_le.trans (by simp)).trans hG_card
  have himg : F.image x = G := by
    ext y
    simp only [F, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨j, ⟨z, hz, rfl⟩, rfl⟩
      rw [hg ⟨z, hz⟩]
      exact hz
    · intro hy
      exact ⟨g ⟨y, hy⟩, ⟨y, hy, rfl⟩, hg ⟨y, hy⟩⟩
  have hsum_F : ∑ w ∈ F, (x w : ℕ) = (m : ℕ) := by
    rw [← himg, Finset.sum_image (fun a _ b _ hab ↦ hx_mono.injective hab)] at hm_sum
    exact hm_sum.symm
  obtain ⟨n, Y, hn_pos, hn_le, hY_card, hY_mem, hY_alt⟩ :=
    exists_evenSubset_altDiffSum_eq_sum hs_mono hφ_mono hx_eq hF_ne
  have hY_card24 : Y.card = 2 ∨ Y.card = 4 := by omega
  have hfY : f Y = cStar := hs_const Y hY_mem hY_card24
  have hA_eq : altDiffSum Y = (m : ℕ) := hY_alt.trans hsum_F
  have hA_pos : 0 < altDiffSum Y := altDiffSum_pos hY_mem.1 hY_mem.2.1
  simp only [f, hA_pos, ↓reduceDIte] at hfY
  have hm_eq : (⟨altDiffSum Y, hA_pos⟩ : ℕ+) = m := PNat.coe_inj.mp hA_eq
  rwa [hm_eq] at hfY

end Papers.arxiv_2609_37159
