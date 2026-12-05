module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jae Oh Woo, "Rényi stability of $B_h$ sets:
   a two-order phase diagram and sharp deletion principles", arXiv:2609.23922,
   https://arxiv.org/abs/2609.23922. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Papers.arxiv_2609_23922.BlockTemplate

import Mathlib.Data.Finset.Sym
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Multiset.Filter

/-!
# Exact Invariants of the Separated-Block Template

Exact invariants of the separated-block template $Y^{(q)}_{F,N}$ on $\mathbb{Z}$ and of its
pure-block support $A_{F,N}$ from Jae Oh Woo, *"Rényi stability of $B_h$ sets: a two-order phase
diagram and sharp deletion principles"* (`arXiv:2609.23922`).

## Main declarations

* `Papers.arxiv_2609_23922.nonempty_of_not_isAddSidonOfOrder`,
  `Papers.arxiv_2609_23922.tupleMultiplicity_map_of_injOn`,
  `Papers.arxiv_2609_23922.symSum_map_blockAtom`: multiplicity and affine block-sum lemmas.
* `Papers.arxiv_2609_23922.symSum_eq_on_separatedBlock_union_iff`,
  `Papers.arxiv_2609_23922.symSum_eq_on_separatedBlockSet_iff`,
  `Papers.arxiv_2609_23922.heavyBlockAtom_notMem_of_symSum_eq`,
  `Papers.arxiv_2609_23922.multisetLaw_separatedBlockPMF_map_blockAtom`:
  base-$B$ no-carry fibre structure and pure-block multiset weights $\nu_T r^h$.
* `Papers.arxiv_2609_23922.isAddSidonOfOrder_subset_separatedBlock_union_iff`,
  `Papers.arxiv_2609_23922.isAddSidonOfOrder_subset_separatedBlockSet_iff`,
  `Papers.arxiv_2609_23922.maxSidonSubcard_separatedBlockSet`,
  `Papers.arxiv_2609_23922.sidonDeletionCost_separatedBlockPMF`,
  `Papers.arxiv_2609_23922.sidonDeletionCost_separatedBlockPMF_eq_mul_blockDeletionFrac`,
  `Papers.arxiv_2609_23922.sidonDeletionCost_separatedBlockPMF_pos`:
  blockwise $B_h[g]$ characterization, $b_{h,g}(A_{F,N}) = N b_{h,g}(F)$, and deletion cost.
* `Papers.arxiv_2609_23922.pmfShannonEntropy_separatedBlockPMF_ne_top`,
  `Papers.arxiv_2609_23922.toReal_pmfShannonEntropy_separatedBlockPMF`,
  `Papers.arxiv_2609_23922.powerSum_separatedBlockPMF_ne_top`,
  `Papers.arxiv_2609_23922.renyiDeficitWellDefined_separatedBlockPMF`,
  `Papers.arxiv_2609_23922.realPowerSum_separatedBlockPMF`:
  exact entropy and power-sum budget formulas.

## Source correspondence

* `\label{lem:blocks}` Parts 1–3 of `arXiv:2609.23922`.

## Formalization Notes

None.
-/

public section

open Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2609_23922

section Preliminaries

/-- Any finite set that is not $B_h[g]$ for $h \ge 1$ is nonempty. -/
theorem nonempty_of_not_isAddSidonOfOrder {G : Type*} [AddCommMonoid G] {h g : ℕ} (hh : 1 ≤ h)
    {F : Finset G} (hnot : ¬ Set.IsAddSidonOfOrder (F : Set G) h g) : F.Nonempty :=
  Finset.nonempty_iff_ne_empty.mpr fun hemp ↦
    hnot (by rw [hemp, Finset.coe_empty]; exact Set.isAddSidonOfOrder_empty hh)

/-- Invariance of `tupleMultiplicity` under a map injective on the elements of `T`. -/
theorem tupleMultiplicity_map_of_injOn {α β : Type*} {h : ℕ} {T : Sym α h} {f : α → β}
    (hf : ∀ x ∈ T, ∀ y ∈ T, f x = f y → x = y) :
    tupleMultiplicity (T.map f) = tupleMultiplicity T := by
  have hmap_tup (a : Fin h → α) : tupleToSym h (fun i ↦ f (a i)) = (tupleToSym h a).map f := by
    apply Sym.ext; rw [Sym.coe_map, tupleToSym_coe, tupleToSym_coe, Multiset.map_coe, List.map_ofFn]
    rfl
  let φ : { a : Fin h → α // tupleToSym h a = T } →
      { b : Fin h → β // tupleToSym h b = T.map f } :=
    fun a ↦ ⟨fun i ↦ f (a.1 i), (hmap_tup a.1).trans (congrArg (Sym.map f) a.2)⟩
  have hbij : Function.Bijective φ := by
    refine ⟨fun ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ heq ↦ Subtype.ext (funext fun i ↦ ?_), fun ⟨b, hb⟩ ↦ ?_⟩
    · exact hf (a₁ i) (by rw [← ha₁, mem_tupleToSym_iff]; exact ⟨i, rfl⟩)
        (a₂ i) (by rw [← ha₂, mem_tupleToSym_iff]; exact ⟨i, rfl⟩)
        (congrFun (Subtype.mk.inj heq) i)
    · choose a haT hfa using fun i : Fin h ↦
        Sym.mem_map.mp (show b i ∈ T.map f by rw [← hb, mem_tupleToSym_iff]; exact ⟨i, rfl⟩)
      have ha_eq : tupleToSym h a = T := sym_map_injOn (s := { x : α | x ∈ T })
        (fun x hx y hy ↦ hf x hx y hy)
        (fun x hx ↦ by obtain ⟨i, rfl⟩ := (mem_tupleToSym_iff a x).mp hx; exact haT i)
        (fun _ hx ↦ hx) ((hmap_tup a).symm.trans ((congrArg (tupleToSym h) (funext hfa)).trans hb))
      exact ⟨⟨a, ha_eq⟩, Subtype.ext (funext hfa)⟩
  rw [tupleMultiplicity_def, tupleMultiplicity_def]
  exact (Nat.card_congr (Equiv.ofBijective φ hbij)).symm

private lemma multiset_sum_map_blockAtom (B : ℤ) (N k : ℕ) (m : Multiset ℤ) :
    (m.map (blockAtom B N k)).sum = m.sum * B ^ k + (m.card : ℤ) * B ^ (N + k) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, Multiset.card_cons, ih,
      blockAtom_def]; push_cast; ring

/-- Affine action of `blockAtom B N k` on `symSum h` of an $h$-multiset. -/
theorem symSum_map_blockAtom (B : ℤ) (N k h : ℕ) (T : Sym ℤ h) :
    symSum h (T.map (blockAtom B N k)) = symSum h T * B ^ k + (h : ℤ) * B ^ (N + k) := by
  rw [symSum_def, symSum_def, Sym.coe_map, multiset_sum_map_blockAtom, Sym.card_coe]

end Preliminaries

/-! ### Part 1: Fibre Structure and Multiset Weights -/

section FibreStructure

private def extractBlockParam {F : Finset ℤ} {N : ℕ} (k : Fin N) :
    Option (↥F × Fin N) → Option ↥F
  | none => none
  | some (a, j) => if j = k then some a else none

private def blockParamMultiset {F : Finset ℤ} {N : ℕ} (m : Multiset (Option (↥F × Fin N)))
    (k : Fin N) : Multiset ↥F := m.filterMap (extractBlockParam k)

@[simp] private lemma blockParamMultiset_zero {F : Finset ℤ} {N : ℕ} (k : Fin N) :
    blockParamMultiset (0 : Multiset (Option (↥F × Fin N))) k = 0 := rfl

@[simp] private lemma blockParamMultiset_cons_none {F : Finset ℤ} {N : ℕ}
    (m : Multiset (Option (↥F × Fin N))) (k : Fin N) :
    blockParamMultiset (none ::ₘ m) k = blockParamMultiset m k :=
  Multiset.filterMap_cons_none none m rfl

private lemma blockParamMultiset_cons_some {F : Finset ℤ} {N : ℕ} (b : ↥F) (j : Fin N)
    (m : Multiset (Option (↥F × Fin N))) (k : Fin N) :
    blockParamMultiset (some (b, j) ::ₘ m) k =
      if k = j then b ::ₘ blockParamMultiset m k else blockParamMultiset m k := by
  unfold blockParamMultiset; by_cases hkj : k = j
  · subst hkj; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
    exact Multiset.filterMap_cons_some _ (some (b, k)) m (by simp [extractBlockParam])
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hkj h)]
    exact Multiset.filterMap_cons_none (some (b, j)) m (by simp [extractBlockParam, Ne.symm hkj])

private lemma count_blockParamMultiset {F : Finset ℤ} {N : ℕ}
    (m : Multiset (Option (↥F × Fin N))) (k : Fin N) (a : ↥F) :
    Multiset.count a (blockParamMultiset m k) = Multiset.count (some (a, k)) m := by
  classical
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x m ih =>
    rcases x with _ | ⟨b, j⟩
    · rw [blockParamMultiset_cons_none,
        Multiset.count_cons_of_ne (show some (a, k) ≠ none by simp) m, ih]
    · rw [blockParamMultiset_cons_some]; by_cases hkj : k = j
      · subst hkj; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl), Multiset.count_cons,
          Multiset.count_cons, ih]; simp
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hkj h),
          Multiset.count_cons_of_ne (by simp [hkj]) m, ih]

private lemma card_sum_blockParamMultiset {F : Finset ℤ} {N : ℕ}
    (m : Multiset (Option (↥F × Fin N))) :
    (∑ k : Fin N, (blockParamMultiset m k).card) + Multiset.count none m = m.card := by
  classical
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x m ih =>
    rcases x with _ | ⟨b, j⟩
    · simp only [blockParamMultiset_cons_none, Multiset.count_cons_self, Multiset.card_cons]; omega
    · have hcard (k : Fin N) : (blockParamMultiset (some (b, j) ::ₘ m) k).card =
          (blockParamMultiset m k).card + if k = j then 1 else 0 := by
        rw [blockParamMultiset_cons_some]; split_ifs <;> simp
      simp only [hcard, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        Multiset.count_cons_of_ne (show none ≠ some (b, j) by simp) m, Multiset.card_cons]; omega

private lemma sum_map_separatedBlockEmbed {F : Finset ℤ} {B : ℤ} {N : ℕ}
    (m : Multiset (Option (↥F × Fin N))) :
    (m.map (separatedBlockEmbed F B N)).sum =
      (∑ k : Fin N, ((blockParamMultiset m k).map Subtype.val).sum * B ^ k.1) +
        (∑ k : Fin N, ((blockParamMultiset m k).card : ℤ) * B ^ (N + k.1)) +
        (Multiset.count none m : ℤ) * B ^ (2 * N + 1) := by
  classical
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x m ih =>
    rcases x with _ | ⟨b, j⟩
    · rw [Multiset.map_cons, Multiset.sum_cons, separatedBlockEmbed_none, heavyBlockAtom_def, ih,
        Multiset.count_cons_self]; simp only [blockParamMultiset_cons_none]; push_cast; ring
    · have hval (k : Fin N) :
          ((blockParamMultiset (some (b, j) ::ₘ m) k).map Subtype.val).sum * B ^ k.1 =
          ((blockParamMultiset m k).map Subtype.val).sum * B ^ k.1 +
            if k = j then b.1 * B ^ j.1 else 0 := by
        rw [blockParamMultiset_cons_some]; split_ifs with hkj
        · subst hkj; rw [Multiset.map_cons, Multiset.sum_cons]; ring
        · ring
      have hcnt (k : Fin N) :
          ((blockParamMultiset (some (b, j) ::ₘ m) k).card : ℤ) * B ^ (N + k.1) =
          ((blockParamMultiset m k).card : ℤ) * B ^ (N + k.1) +
            if k = j then B ^ (N + j.1) else 0 := by
        rw [blockParamMultiset_cons_some]; split_ifs with hkj
        · subst hkj; rw [Multiset.card_cons]; push_cast; ring
        · ring
      rw [Multiset.map_cons, Multiset.sum_cons, separatedBlockEmbed_some, blockAtom_def, ih,
        Multiset.count_cons_of_ne (show none ≠ some (b, j) by simp) m,
        Finset.sum_congr rfl fun k _ ↦ hval k, Finset.sum_congr rfl fun k _ ↦ hcnt k,
        Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
        ite_eq_left_iff.mpr fun h ↦ False.elim (h (Finset.mem_univ j)),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h (Finset.mem_univ j))]; ring

private lemma sum_blockParamMultiset_bounds {M : ℕ} {F : Finset ℤ}
    (hFM : ∀ a ∈ F, (1 : ℤ) ≤ a ∧ a ≤ M) (t : Multiset ↥F) :
    0 ≤ (t.map Subtype.val).sum ∧ (t.map Subtype.val).sum ≤ (t.card : ℤ) * M := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]; push_cast
    exact ⟨by linarith [ih.1, (hFM a.1 a.2).1], by linarith [ih.2, (hFM a.1 a.2).2]⟩

private lemma count_map_some_block {F : Finset ℤ} {N : ℕ} (t : Multiset ↥F) (k : Fin N) (a : ↥F) :
    Multiset.count (some (a, k)) (t.map (fun b ↦ (some (b, k) : Option (↥F × Fin N)))) =
      Multiset.count a t := by
  classical
  induction t using Multiset.induction_on with
  | empty => simp
  | cons b t ih => rw [Multiset.map_cons, Multiset.count_cons, Multiset.count_cons, ih]; simp

private lemma eq_map_some_of_single_block {F : Finset ℤ} {N : ℕ}
    (m : Multiset (Option (↥F × Fin N))) (k : Fin N) (hnone : Multiset.count none m = 0)
    (hother : ∀ j : Fin N, j ≠ k → (blockParamMultiset m j).card = 0) :
    m = (blockParamMultiset m k).map (fun a ↦ some (a, k)) := by
  classical
  ext x; rcases x with _ | ⟨a, j⟩
  · rw [hnone, Multiset.count_eq_zero.mpr]; intro hmem
    obtain ⟨_, _, h_eq⟩ := Multiset.mem_map.mp hmem; cases h_eq
  · by_cases hjk : j = k
    · subst hjk; rw [← count_blockParamMultiset m j a, count_map_some_block]
    · rw [← count_blockParamMultiset m j a, Multiset.card_eq_zero.mp (hother j hjk),
        Multiset.count_zero, eq_comm, Multiset.count_eq_zero]
      intro hmem; obtain ⟨_, _, h_eq⟩ := Multiset.mem_map.mp hmem
      injection h_eq with hp; exact hjk (Prod.mk.inj hp).2.symm

/-- Membership in $A_{F,N} \cup \{y\}$ is equivalent to lying in the range of
`separatedBlockEmbed`. -/
theorem mem_union_heavy_iff_exists_embed {F : Finset ℤ} {B : ℤ} {N : ℕ} {z : ℤ} :
    z ∈ (separatedBlockSet F B N ∪ {heavyBlockAtom B N} : Finset ℤ) ↔
      ∃ x : Option (↥F × Fin N), separatedBlockEmbed F B N x = z := by
  rw [Finset.mem_union, mem_separatedBlockSet_iff, Finset.mem_singleton]; refine ⟨?_, ?_⟩
  · rintro (⟨a, ha, k, hk, rfl⟩ | rfl)
    · exact ⟨some (⟨a, ha⟩, ⟨k, hk⟩), separatedBlockEmbed_some F B N _⟩
    · exact ⟨none, separatedBlockEmbed_none F B N⟩
  · rintro ⟨_ | ⟨⟨a, ha⟩, ⟨k, hk⟩⟩, rfl⟩
    · exact Or.inr (separatedBlockEmbed_none F B N)
    · exact Or.inl ⟨a, ha, k, hk, (separatedBlockEmbed_some F B N (⟨a, ha⟩, ⟨k, hk⟩)).symm⟩

private lemma exists_lift_sym_embed {F : Finset ℤ} {B : ℤ} {N h : ℕ} {u : Sym ℤ h}
    (hu : u ∈ (separatedBlockSet F B N ∪ {heavyBlockAtom B N}).sym h) :
    ∃ v : Sym (Option (↥F × Fin N)) h, v.map (separatedBlockEmbed F B N) = u := by
  obtain ⟨⟨a, rfl⟩, _⟩ := (Nat.card_pos_iff (α := { a : Fin h → ℤ // tupleToSym h a = u })).mp
    (tupleMultiplicity_pos u)
  choose x hx using fun i : Fin h ↦ mem_union_heavy_iff_exists_embed.mp
    (Finset.mem_sym_iff.mp hu (a i) ((mem_tupleToSym_iff a (a i)).mpr ⟨i, rfl⟩))
  refine ⟨tupleToSym h x, Sym.ext ?_⟩
  rw [Sym.coe_map, tupleToSym_coe, tupleToSym_coe, Multiset.map_coe, List.map_ofFn]
  exact congrArg Multiset.ofList (List.ofFn_inj.mpr (funext hx))

/-- Fibre structure of $s$ on $h$-multisets in $A_{F,N} \cup \{y\}$: two distinct $h$-multisets
have equal sums if and only if, for a single block `k`, both consist of $h$ atoms from block `k`
whose $F$-parameter multisets are distinct and have equal sums. -/
theorem symSum_eq_on_separatedBlock_union_iff {h M : ℕ} (hh : 2 ≤ h) {F : Finset ℤ}
    (hF : F.Nonempty) (hFM : ∀ a ∈ F, (1 : ℤ) ≤ a ∧ a ≤ M)
    (hFh1 : Set.IsAddSidonOfOrder (F : Set ℤ) (h - 1) 1) {B : ℤ} (hB : (h * M : ℤ) < B) {N : ℕ}
    {u₁ u₂ : Sym ℤ h} (hu₁ : u₁ ∈ (separatedBlockSet F B N ∪ {heavyBlockAtom B N}).sym h)
    (hu₂ : u₂ ∈ (separatedBlockSet F B N ∪ {heavyBlockAtom B N}).sym h) :
    u₁ ≠ u₂ ∧ symSum h u₁ = symSum h u₂ ↔
      ∃ (k : Fin N) (T₁ T₂ : Sym ℤ h),
        T₁ ∈ F.sym h ∧ T₂ ∈ F.sym h ∧ T₁ ≠ T₂ ∧ symSum h T₁ = symSum h T₂ ∧
        u₁ = T₁.map (blockAtom B N k.1) ∧ u₂ = T₂.map (blockAtom B N k.1) := by
  obtain ⟨a₀, ha₀⟩ := hF
  have hM1 : (1 : ℤ) ≤ M := (hFM a₀ ha₀).1.trans (hFM a₀ ha₀).2
  have hh2 : (2 : ℤ) ≤ h := by exact_mod_cast hh
  have hB2 : (2 : ℤ) ≤ B := by nlinarith
  have hhB : (h : ℤ) < B := by nlinarith
  constructor
  · rintro ⟨hne, hsum⟩
    obtain ⟨v₁, rfl⟩ := exists_lift_sym_embed hu₁
    obtain ⟨v₂, rfl⟩ := exists_lift_sym_embed hu₂
    have hv_ne : v₁ ≠ v₂ := fun hv ↦ hne (congrArg _ hv)
    let S₁ (k : Fin N) : ℤ := ((blockParamMultiset v₁.1 k).map Subtype.val).sum
    let S₂ (k : Fin N) : ℤ := ((blockParamMultiset v₂.1 k).map Subtype.val).sum
    have hcnt₁_le := (card_sum_blockParamMultiset v₁.1).trans v₁.2
    have hcnt₂_le := (card_sum_blockParamMultiset v₂.1).trans v₂.2
    have hcard₁_le (k : Fin N) : (blockParamMultiset v₁.1 k).card ≤ h :=
      (Finset.single_le_sum (f := fun j ↦ (blockParamMultiset v₁.1 j).card)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)).trans (by omega)
    have hcard₂_le (k : Fin N) : (blockParamMultiset v₂.1 k).card ≤ h :=
      (Finset.single_le_sum (f := fun j ↦ (blockParamMultiset v₂.1 j).card)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)).trans (by omega)
    have hS₁_bd (k : Fin N) : 0 ≤ S₁ k ∧ S₁ k ≤ (h * M : ℤ) :=
      ⟨(sum_blockParamMultiset_bounds hFM _).1, (sum_blockParamMultiset_bounds hFM _).2.trans
        (by exact_mod_cast Nat.mul_le_mul_right M (hcard₁_le k))⟩
    have hS₂_bd (k : Fin N) : 0 ≤ S₂ k ∧ S₂ k ≤ (h * M : ℤ) :=
      ⟨(sum_blockParamMultiset_bounds hFM _).1, (sum_blockParamMultiset_bounds hFM _).2.trans
        (by exact_mod_cast Nat.mul_le_mul_right M (hcard₂_le k))⟩
    have hrad : (∑ k : Fin N, ((S₁ k).toNat : ℤ) * B ^ k.1) +
          (∑ k : Fin N, ((blockParamMultiset v₁.1 k).card : ℤ) * B ^ (N + k.1)) +
          (Multiset.count none v₁.1 : ℤ) * B ^ (2 * N + 1) =
        (∑ k : Fin N, ((S₂ k).toNat : ℤ) * B ^ k.1) +
          (∑ k : Fin N, ((blockParamMultiset v₂.1 k).card : ℤ) * B ^ (N + k.1)) +
          (Multiset.count none v₂.1 : ℤ) * B ^ (2 * N + 1) := by
      have hs : (v₁.1.map (separatedBlockEmbed F B N)).sum =
          (v₂.1.map (separatedBlockEmbed F B N)).sum := by
        simpa [symSum_def, Sym.coe_map] using hsum
      rw [sum_map_separatedBlockEmbed, sum_map_separatedBlockEmbed] at hs
      simpa only [fun k ↦ Int.toNat_of_nonneg (hS₁_bd k).1,
        fun k ↦ Int.toNat_of_nonneg (hS₂_bd k).1] using hs
    obtain ⟨hVal_eq, hCnt_eq, hY_eq⟩ := eq_of_block_radix_sum_eq hB2
      (fun k ↦ (Int.toNat_of_nonneg (hS₁_bd k).1).trans_lt ((hS₁_bd k).2.trans_lt hB))
      (fun k ↦ (Int.toNat_of_nonneg (hS₂_bd k).1).trans_lt ((hS₂_bd k).2.trans_lt hB))
      (fun k ↦ (Nat.cast_le.mpr (hcard₁_le k)).trans_lt hhB)
      (fun k ↦ (Nat.cast_le.mpr (hcard₂_le k)).trans_lt hhB)
      ((Nat.cast_le.mpr (by omega : Multiset.count none v₁.1 ≤ h)).trans_lt hhB)
      ((Nat.cast_le.mpr (by omega : Multiset.count none v₂.1 ≤ h)).trans_lt hhB) hrad
    obtain ⟨k, hk_ne⟩ : ∃ k : Fin N, blockParamMultiset v₁.1 k ≠ blockParamMultiset v₂.1 k := by
      by_contra! hall; refine hv_ne (Sym.ext (Multiset.ext.mpr fun x ↦ ?_))
      rcases x with _ | ⟨a, k⟩
      · exact hY_eq
      · exact (count_blockParamMultiset v₁.1 k a).symm.trans
          ((congrArg (Multiset.count a) (hall k)).trans (count_blockParamMultiset v₂.1 k a))
    have hCk_eq : (blockParamMultiset v₁.1 k).card = (blockParamMultiset v₂.1 k).card :=
      congrFun hCnt_eq k
    have hSk_eq : S₁ k = S₂ k := by
      have hv : ((S₁ k).toNat : ℤ) = ((S₂ k).toNat : ℤ) := congrArg Nat.cast (congrFun hVal_eq k)
      rwa [Int.toNat_of_nonneg (hS₁_bd k).1, Int.toNat_of_nonneg (hS₂_bd k).1] at hv
    have hCk_h : (blockParamMultiset v₁.1 k).card = h := by
      have hle_h := hcard₁_le k; by_contra hne_h
      let r := h - 1 - (blockParamMultiset v₁.1 k).card
      let P₁ : Sym ℤ (h - 1) :=
        ⟨(blockParamMultiset v₁.1 k).map Subtype.val + Multiset.replicate r a₀, by
          dsimp only [r]; rw [Multiset.card_add, Multiset.card_map, Multiset.card_replicate]; omega⟩
      let P₂ : Sym ℤ (h - 1) :=
        ⟨(blockParamMultiset v₂.1 k).map Subtype.val + Multiset.replicate r a₀, by
          dsimp only [r]
          rw [Multiset.card_add, Multiset.card_map, Multiset.card_replicate, ← hCk_eq]; omega⟩
      have hP_ne : P₁ ≠ P₂ := fun heq ↦ hk_ne (Multiset.map_injective Subtype.val_injective
        (add_right_cancel (Sym.ext_iff.mp heq)))
      have hP_sum : symSum (h - 1) P₁ = symSum (h - 1) P₂ := by
        change P₁.1.sum = P₂.1.sum; dsimp only [P₁, P₂]; rw [Multiset.sum_add, Multiset.sum_add]
        exact congrArg (· + (Multiset.replicate r a₀).sum) hSk_eq
      have hP_mem (t : Multiset ↥F) (a : ℤ)
          (ha : a ∈ t.map Subtype.val + Multiset.replicate r a₀) : a ∈ (F : Set ℤ) := by
        rcases Multiset.mem_add.mp ha with h1 | h2
        · obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp h1; exact b.2
        · rw [Multiset.eq_of_mem_replicate h2]; exact ha₀
      have hcard_le := hFh1 (symSum (h - 1) P₁) {P₁, P₂} fun u hu ↦ by
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact ⟨fun a ha ↦ hP_mem _ a (Sym.mem_coe.mpr ha), rfl⟩
        · obtain rfl := Finset.mem_singleton.mp hu'
          exact ⟨fun a ha ↦ hP_mem _ a (Sym.mem_coe.mpr ha), hP_sum.symm⟩
      rw [Finset.card_pair hP_ne] at hcard_le; omega
    have hnone₁ : Multiset.count none v₁.1 = 0 := by
      have := Finset.single_le_sum (f := fun j ↦ (blockParamMultiset v₁.1 j).card)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k); omega
    have hother₁ (j : Fin N) (hjk : j ≠ k) : (blockParamMultiset v₁.1 j).card = 0 := by
      have hp : ({k, j} : Finset (Fin N)).sum (fun i ↦ (blockParamMultiset v₁.1 i).card) ≤
          ∑ i : Fin N, (blockParamMultiset v₁.1 i).card :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      rw [Finset.sum_pair hjk.symm] at hp; omega
    have hv₁_eq := eq_map_some_of_single_block v₁.1 k hnone₁ hother₁
    have hv₂_eq := eq_map_some_of_single_block v₂.1 k (by omega)
      (fun j hjk ↦ (congrFun hCnt_eq j).symm.trans (hother₁ j hjk))
    let T₁ : Sym ℤ h := ⟨(blockParamMultiset v₁.1 k).map Subtype.val,
      (Multiset.card_map _ _).trans hCk_h⟩
    let T₂ : Sym ℤ h := ⟨(blockParamMultiset v₂.1 k).map Subtype.val,
      (Multiset.card_map _ _).trans (hCk_eq.symm.trans hCk_h)⟩
    refine ⟨k, T₁, T₂, ?_, ?_, ?_, hSk_eq, ?_, ?_⟩
    · rw [Finset.mem_sym_iff]; intro a ha
      obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp (Sym.mem_coe.mpr ha); exact b.2
    · rw [Finset.mem_sym_iff]; intro a ha
      obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp (Sym.mem_coe.mpr ha); exact b.2
    · exact fun hT_eq ↦ hk_ne (Multiset.map_injective Subtype.val_injective (Sym.ext_iff.mp hT_eq))
    · apply Sym.ext
      change v₁.1.map (separatedBlockEmbed F B N) =
        ((blockParamMultiset v₁.1 k).map Subtype.val).map (blockAtom B N k.1)
      conv_lhs => rw [hv₁_eq, Multiset.map_map]
      rw [Multiset.map_map]; exact Multiset.map_congr rfl fun a _ ↦ separatedBlockEmbed_some F B N _
    · apply Sym.ext
      change v₂.1.map (separatedBlockEmbed F B N) =
        ((blockParamMultiset v₂.1 k).map Subtype.val).map (blockAtom B N k.1)
      conv_lhs => rw [hv₂_eq, Multiset.map_map]
      rw [Multiset.map_map]; exact Multiset.map_congr rfl fun a _ ↦ separatedBlockEmbed_some F B N _
  · rintro ⟨k, T₁, T₂, hT₁, hT₂, hT_ne, hT_sum, rfl, rfl⟩
    refine ⟨fun heq ↦ hT_ne ?_, by rw [symSum_map_blockAtom, symSum_map_blockAtom, hT_sum]⟩
    exact sym_map_injOn
      (fun a₁ ha₁ a₂ ha₂ h12 ↦ (blockAtom_injOn hh hFM hB ha₁ ha₂ k.2 k.2 h12).1)
      (fun a ha ↦ Finset.mem_coe.mpr (Finset.mem_sym_iff.mp hT₁ a ha))
      (fun a ha ↦ Finset.mem_coe.mpr (Finset.mem_sym_iff.mp hT₂ a ha)) heq

/-- Pure-block fibre structure of $s$ on $h$-multisets in $A_{F,N}$. -/
theorem symSum_eq_on_separatedBlockSet_iff {h M : ℕ} (hh : 2 ≤ h) {F : Finset ℤ}
    (hF : F.Nonempty) (hFM : ∀ a ∈ F, (1 : ℤ) ≤ a ∧ a ≤ M)
    (hFh1 : Set.IsAddSidonOfOrder (F : Set ℤ) (h - 1) 1) {B : ℤ} (hB : (h * M : ℤ) < B) {N : ℕ}
    {u₁ u₂ : Sym ℤ h} (hu₁ : u₁ ∈ (separatedBlockSet F B N).sym h)
    (hu₂ : u₂ ∈ (separatedBlockSet F B N).sym h) :
    u₁ ≠ u₂ ∧ symSum h u₁ = symSum h u₂ ↔
      ∃ (k : Fin N) (T₁ T₂ : Sym ℤ h),
        T₁ ∈ F.sym h ∧ T₂ ∈ F.sym h ∧ T₁ ≠ T₂ ∧ symSum h T₁ = symSum h T₂ ∧
        u₁ = T₁.map (blockAtom B N k.1) ∧ u₂ = T₂.map (blockAtom B N k.1) := by
  have hsub {u : Sym ℤ h} (hu : u ∈ (separatedBlockSet F B N).sym h) :
      u ∈ (separatedBlockSet F B N ∪ {heavyBlockAtom B N}).sym h :=
    Finset.mem_sym_iff.mpr fun a ha ↦ Finset.mem_union_left _ (Finset.mem_sym_iff.mp hu a ha)
  exact symSum_eq_on_separatedBlock_union_iff hh hF hFM hFh1 hB (hsub hu₁) (hsub hu₂)

/-- No nonsingleton sum fibre on $A_{F,N} \cup \{y\}$ involves the heavy atom $y = B^{2N+1}$. -/
theorem heavyBlockAtom_notMem_of_symSum_eq {h M : ℕ} (hh : 2 ≤ h) {F : Finset ℤ}
    (hF : F.Nonempty) (hFM : ∀ a ∈ F, (1 : ℤ) ≤ a ∧ a ≤ M)
    (hFh1 : Set.IsAddSidonOfOrder (F : Set ℤ) (h - 1) 1) {B : ℤ} (hB : (h * M : ℤ) < B) {N : ℕ}
    {u₁ u₂ : Sym ℤ h} (hu₁ : u₁ ∈ (separatedBlockSet F B N ∪ {heavyBlockAtom B N}).sym h)
    (hu₂ : u₂ ∈ (separatedBlockSet F B N ∪ {heavyBlockAtom B N}).sym h)
    (hne : u₁ ≠ u₂) (hsum : symSum h u₁ = symSum h u₂) :
    heavyBlockAtom B N ∉ u₁ ∧ heavyBlockAtom B N ∉ u₂ := by
  obtain ⟨k, T₁, T₂, hT₁, hT₂, _, _, rfl, rfl⟩ :=
    (symSum_eq_on_separatedBlock_union_iff hh hF hFM hFh1 hB hu₁ hu₂).mp ⟨hne, hsum⟩
  have hnot := heavyBlockAtom_notMem_separatedBlockSet hh hFM hB N
  refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
  · obtain ⟨a, ha, heq⟩ := Sym.mem_map.mp hm
    exact hnot (heq ▸ blockAtom_mem_separatedBlockSet k (Finset.mem_sym_iff.mp hT₁ a ha))
  · obtain ⟨a, ha, heq⟩ := Sym.mem_map.mp hm
    exact hnot (heq ▸ blockAtom_mem_separatedBlockSet k (Finset.mem_sym_iff.mp hT₂ a ha))

/-- Pure-block multiset weight formula under `separatedBlockPMF`: for `k : Fin N` and
`T ∈ F.sym h`, `T.map (blockAtom B N k.1)` carries probability mass $\nu_T (q / (|F| N))^h$. -/
theorem multisetLaw_separatedBlockPMF_map_blockAtom {h M : ℕ} (hh : 2 ≤ h) {F : Finset ℤ}
    (hF : F.Nonempty) (hFM : ∀ a ∈ F, (1 : ℤ) ≤ a ∧ a ≤ M) {B : ℤ} (hB : (h * M : ℤ) < B)
    {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (k : Fin N) {T : Sym ℤ h} (hT : T ∈ F.sym h) :
    multisetLaw (separatedBlockPMF F hF B hN hq0 hq1) h (T.map (blockAtom B N k.1)) =
      (tupleMultiplicity T : ℝ≥0∞) * ENNReal.ofReal ((q / (F.card * N)) ^ h) := by
  rw [multisetLaw_apply, tupleMultiplicity_map_of_injOn fun a₁ ha₁ a₂ ha₂ heq ↦
    (blockAtom_injOn hh hFM hB (Finset.mem_sym_iff.mp hT a₁ ha₁)
      (Finset.mem_sym_iff.mp hT a₂ ha₂) k.2 k.2 heq).1]
  congr 1
  have hmc := Multiset.map_congr (s := (T : Multiset ℤ))
    (f := ⇑(separatedBlockPMF F hF B hN hq0 hq1) ∘ blockAtom B N k.1)
    (g := fun _ ↦ ENNReal.ofReal (q / (F.card * N))) rfl fun a ha ↦
    separatedBlockPMF_apply_blockAtom hh hF hFM hB hN hq0 hq1 k.2
      (Finset.mem_sym_iff.mp hT a (Sym.mem_coe.mp ha))
  rw [Sym.coe_map, Multiset.map_map, hmc, Multiset.map_const', Sym.card_coe,
    Multiset.prod_replicate, ← ENNReal.ofReal_pow (div_nonneg hq0 (by positivity))]

end FibreStructure

/-! ### Part 2: Blockwise $B_h[g]$ Characterization and Deletion Cost -/

section DeletionCost

/-- Equality of embedded block $h$-multisets identifies both the block index and the parameter
multiset in `F.sym h`. -/
theorem blockSym_eq_iff {h M : ℕ} (hh : 2 ≤ h) {F : Finset ℤ}
    (hFM : ∀ a ∈ F, (1 : ℤ) ≤ a ∧ a ≤ M) {B : ℤ} (hB : (h * M : ℤ) < B) {N : ℕ}
    {k₁ k₂ : Fin N} {T₁ T₂ : Sym ℤ h} (hT₁ : T₁ ∈ F.sym h) (hT₂ : T₂ ∈ F.sym h)
    (heq : T₁.map (blockAtom B N k₁.1) = T₂.map (blockAtom B N k₂.1)) :
    k₁ = k₂ ∧ T₁ = T₂ := by
  obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp (by rw [T₁.2]; omega)
  have ha₁ : x ∈ T₁ := Sym.mem_coe.mp hx
  obtain ⟨a₂, ha₂, hatom⟩ := Sym.mem_map.mp (heq ▸ Sym.mem_map.mpr ⟨x, ha₁, rfl⟩)
  have hk : k₁ = k₂ := Fin.ext ((blockAtom_injOn hh hFM hB
    (Finset.mem_sym_iff.mp hT₁ x ha₁) (Finset.mem_sym_iff.mp hT₂ a₂ ha₂) k₁.2 k₂.2 hatom.symm).2)
  subst hk
  exact ⟨rfl, sym_map_injOn
    (fun x₁ hx₁ x₂ hx₂ h12 ↦ (blockAtom_injOn hh hFM hB hx₁ hx₂ k₁.2 k₁.2 h12).1)
    (fun y hy ↦ Finset.mem_coe.mpr (Finset.mem_sym_iff.mp hT₁ y hy))
    (fun y hy ↦ Finset.mem_coe.mpr (Finset.mem_sym_iff.mp hT₂ y hy)) heq⟩

/-- A subset $S \subseteq A_{F,N} \cup \{y\}$ is $B_h[g]$ if and only if for each block
$0 \le k < N$, the parameter set $\{a \in F : a B^k + B^{N+k} \in S\}$ is $B_h[g]$. -/
theorem isAddSidonOfOrder_subset_separatedBlock_union_iff {h g M : ℕ} (hh : 2 ≤ h) (hg : 1 ≤ g)
    {F : Finset ℤ} (hF : F.Nonempty) (hFM : ∀ a ∈ F, (1 : ℤ) ≤ a ∧ a ≤ M)
    (hFh1 : Set.IsAddSidonOfOrder (F : Set ℤ) (h - 1) 1) {B : ℤ} (hB : (h * M : ℤ) < B) {N : ℕ}
    {S : Set ℤ}
    (hS : S ⊆ ((separatedBlockSet F B N ∪ {heavyBlockAtom B N} : Finset ℤ) : Set ℤ)) :
    Set.IsAddSidonOfOrder S h g ↔
      ∀ k : Fin N, Set.IsAddSidonOfOrder { a ∈ (F : Set ℤ) | blockAtom B N k.1 a ∈ S } h g := by
  have hB_ne (k : ℕ) : (B : ℤ) ^ k ≠ 0 := by
    obtain ⟨a₀, ha₀⟩ := hF
    have hM1 : (1 : ℤ) ≤ M := (hFM a₀ ha₀).1.trans (hFM a₀ ha₀).2
    have hh2 : (2 : ℤ) ≤ h := by exact_mod_cast hh
    exact pow_ne_zero k (by nlinarith)
  refine ⟨fun hSidon k z A hA ↦ ?_, fun hBlocks w U hU ↦ ?_⟩
  · have hinj_A : Set.InjOn (Sym.map (blockAtom B N k.1)) (A : Set (Sym ℤ h)) :=
      fun T₁ hT₁ T₂ hT₂ ↦ sym_map_injOn
        (fun x₁ hx₁ x₂ hx₂ h12 ↦ (blockAtom_injOn hh hFM hB hx₁ hx₂ k.2 k.2 h12).1)
        (fun a ha ↦ ((hA T₁ hT₁).1 a ha).1) (fun a ha ↦ ((hA T₂ hT₂).1 a ha).1)
    rw [← Finset.card_image_of_injOn hinj_A]
    refine hSidon (z * B ^ k.1 + (h : ℤ) * B ^ (N + k.1))
      (A.image (Sym.map (blockAtom B N k.1))) fun u hu ↦ ?_
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hu
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · obtain ⟨a, ha, rfl⟩ := Sym.mem_map.mp hx; exact ((hA T hT).1 a ha).2
    · change symSum h (T.map (blockAtom B N k.1)) = _
      rw [symSum_map_blockAtom, symSum_def, (hA T hT).2]
  · by_cases hU1 : U.card ≤ 1
    · omega
    · obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := Finset.one_lt_card.mp (not_le.mp hU1)
      have hmem_supp (u) (hu : u ∈ U) :
          u ∈ (separatedBlockSet F B N ∪ {heavyBlockAtom B N}).sym h :=
        Finset.mem_sym_iff.mpr fun x hx ↦ Finset.mem_coe.mp (hS ((hU u hu).1 x hx))
      obtain ⟨k, T₁, _, hT₁, _, _, _, hu₁_eq, _⟩ :=
        (symSum_eq_on_separatedBlock_union_iff hh hF hFM hFh1 hB
          (hmem_supp u₁ hu₁) (hmem_supp u₂ hu₂)).mp ⟨hne, (hU u₁ hu₁).2.trans (hU u₂ hu₂).2.symm⟩
      have hall_k (u) (hu : u ∈ U) : ∃ T ∈ F.sym h, u = T.map (blockAtom B N k.1) := by
        by_cases hu_eq : u = u₁
        · exact ⟨T₁, hT₁, hu_eq.trans hu₁_eq⟩
        · obtain ⟨k', T, T₁', hT, hT₁', _, _, rfl, hu₁_eq'⟩ :=
            (symSum_eq_on_separatedBlock_union_iff hh hF hFM hFh1 hB (hmem_supp u hu)
              (hmem_supp u₁ hu₁)).mp ⟨hu_eq, (hU u hu).2.trans (hU u₁ hu₁).2.symm⟩
          obtain ⟨rfl, _⟩ := blockSym_eq_iff hh hFM hB hT₁ hT₁' (hu₁_eq.symm.trans hu₁_eq')
          exact ⟨T, hT, rfl⟩
      choose param hparamF hparamEq using hall_k
      let A : Finset (Sym ℤ h) := U.attach.image fun u ↦ param u.1 u.2
      have hcard_eq : U.card = A.card := by
        rw [← U.card_attach]
        refine (Finset.card_image_of_injOn fun (x₁ : { x // x ∈ U }) _ (x₂ : { x // x ∈ U }) _
            (hp : param x₁.1 x₁.2 = param x₂.1 x₂.2) ↦ Subtype.ext ?_).symm
        rw [hparamEq x₁.1 x₁.2, hparamEq x₂.1 x₂.2, hp]
      rw [hcard_eq]; refine hBlocks k (symSum h T₁) A fun T hTA ↦ ?_
      obtain ⟨⟨u, hu⟩, _, rfl⟩ := Finset.mem_image.mp hTA
      refine ⟨fun a ha ↦ ⟨Finset.mem_coe.mpr (Finset.mem_sym_iff.mp (hparamF u hu) a ha),
        (hU u hu).1 _ ((hparamEq u hu).symm ▸ Sym.mem_map.mpr ⟨a, ha, rfl⟩)⟩, ?_⟩
      have hs : symSum h ((param u hu).map (blockAtom B N k.1)) =
          symSum h (T₁.map (blockAtom B N k.1)) := by
        rw [← hparamEq u hu, ← hu₁_eq]; exact (hU u hu).2.trans (hU u₁ hu₁).2.symm
      rw [symSum_map_blockAtom, symSum_map_blockAtom] at hs
      exact mul_right_cancel₀ (hB_ne k.1) (add_right_cancel hs)

/-- Blockwise $B_h[g]$ characterization for subsets $S \subseteq A_{F,N}$. -/
theorem isAddSidonOfOrder_subset_separatedBlockSet_iff {h g M : ℕ} (hh : 2 ≤ h) (hg : 1 ≤ g)
    {F : Finset ℤ} (hF : F.Nonempty) (hFM : ∀ a ∈ F, (1 : ℤ) ≤ a ∧ a ≤ M)
    (hFh1 : Set.IsAddSidonOfOrder (F : Set ℤ) (h - 1) 1) {B : ℤ} (hB : (h * M : ℤ) < B) {N : ℕ}
    {S : Set ℤ} (hS : S ⊆ (separatedBlockSet F B N : Set ℤ)) :
    Set.IsAddSidonOfOrder S h g ↔
      ∀ k : Fin N, Set.IsAddSidonOfOrder { a ∈ (F : Set ℤ) | blockAtom B N k.1 a ∈ S } h g :=
  isAddSidonOfOrder_subset_separatedBlock_union_iff hh hg hF hFM hFh1 hB
    (hS.trans (Finset.coe_subset.mpr Finset.subset_union_left))

/-- Exact largest $B_h[g]$-subset cardinality $b_{h,g}(A_{F,N}) = N b_{h,g}(F)$. -/
theorem maxSidonSubcard_separatedBlockSet {h g M : ℕ} (hh : 2 ≤ h) (hg : 1 ≤ g) {F : Finset ℤ}
    (hF : F.Nonempty) (hFM : ∀ a ∈ F, (1 : ℤ) ≤ a ∧ a ≤ M)
    (hFh1 : Set.IsAddSidonOfOrder (F : Set ℤ) (h - 1) 1) {B : ℤ} (hB : (h * M : ℤ) < B) (N : ℕ) :
    maxSidonSubcard h g (separatedBlockSet F B N) = N * maxSidonSubcard h g F := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS_sub, hS_sidon, hS_card⟩ :=
      exists_subset_isAddSidonOfOrder_card_eq h hg (separatedBlockSet F B N)
    rw [← hS_card]
    have hBlocks := (isAddSidonOfOrder_subset_separatedBlockSet_iff hh hg hF hFM hFh1 hB
      (Finset.coe_subset.mpr hS_sub)).mp hS_sidon
    let Fk (k : Fin N) : Finset ℤ := F.filter fun a ↦ blockAtom B N k.1 a ∈ S
    have hS_eq : S ⊆ Finset.univ.biUnion fun k : Fin N ↦ (Fk k).image (blockAtom B N k.1) := by
      intro x hx; obtain ⟨a, ha, k, hk, rfl⟩ := mem_separatedBlockSet_iff.mp (hS_sub hx)
      exact Finset.mem_biUnion.mpr ⟨⟨k, hk⟩, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hx⟩, rfl⟩⟩
    have hFk_le (k : Fin N) : (Fk k).card ≤ maxSidonSubcard h g F := by
      refine le_maxSidonSubcard (Finset.filter_subset _ F) ?_
      have hset : ((Fk k : Finset ℤ) : Set ℤ) =
          { a ∈ (F : Set ℤ) | blockAtom B N k.1 a ∈ (S : Set ℤ) } := by ext a; simp [Fk]
      rw [hset]; exact hBlocks k
    exact (Finset.card_le_card hS_eq).trans (Finset.card_biUnion_le.trans
      ((Finset.sum_le_sum fun k _ ↦ Finset.card_image_le.trans (hFk_le k)).trans_eq (by simp)))
  · obtain ⟨B₀, hB₀F, hB₀_sidon, hB₀_card⟩ := exists_subset_isAddSidonOfOrder_card_eq h hg F
    let S₀ := separatedBlockSet B₀ B N
    have hS₀_sub : S₀ ⊆ separatedBlockSet F B N := fun x hx ↦ by
      obtain ⟨a, ha, k, hk, heq⟩ := mem_separatedBlockSet_iff.mp hx
      exact mem_separatedBlockSet_iff.mpr ⟨a, hB₀F ha, k, hk, heq⟩
    have hS₀_sidon : Set.IsAddSidonOfOrder (S₀ : Set ℤ) h g := by
      refine (isAddSidonOfOrder_subset_separatedBlockSet_iff hh hg hF hFM hFh1 hB
        (Finset.coe_subset.mpr hS₀_sub)).mpr fun k ↦ ?_
      have hset : { a ∈ (F : Set ℤ) | blockAtom B N k.1 a ∈ (S₀ : Set ℤ) } = (B₀ : Set ℤ) := by
        ext a; simp only [Set.mem_ofPred_eq, Finset.mem_coe, mem_separatedBlockSet_iff, S₀]
        exact ⟨fun ⟨haF, a', ha'B₀, k', hk', heq⟩ ↦
          (blockAtom_injOn hh hFM hB (hB₀F ha'B₀) haF hk' k.2 heq).1 ▸ ha'B₀,
          fun haB₀ ↦ ⟨hB₀F haB₀, a, haB₀, k.1, k.2, rfl⟩⟩
      rwa [hset]
    have hcard_S₀ : S₀.card = N * maxSidonSubcard h g F := by
      rw [card_separatedBlockSet hh (fun a ha ↦ hFM a (hB₀F ha)) hB N, hB₀_card, mul_comm]
    rw [← hcard_S₀]; exact le_maxSidonSubcard hS₀_sub hS₀_sidon

/-- At $q = 1$, `separatedBlockPMF` coincides with the uniform law on `separatedBlockSet F B N`. -/
theorem separatedBlockPMF_one_eq_uniform {h M : ℕ} (hh : 2 ≤ h) {F : Finset ℤ}
    (hF : F.Nonempty) (hFM : ∀ a ∈ F, (1 : ℤ) ≤ a ∧ a ≤ M) {B : ℤ} (hB : (h * M : ℤ) < B)
    {N : ℕ} (hN : 1 ≤ N) (hAN : (separatedBlockSet F B N).Nonempty) :
    separatedBlockPMF F hF B hN zero_le_one le_rfl =
      uniformFinsetPMF (separatedBlockSet F B N) hAN := by
  ext z; rw [uniformFinsetPMF_apply]
  by_cases hz : z ∈ separatedBlockSet F B N
  · obtain ⟨a, ha, k, hk, rfl⟩ := mem_separatedBlockSet_iff.mp hz
    rw [Set.indicator_of_mem (Finset.mem_coe.mpr hz),
      separatedBlockPMF_apply_blockAtom hh hF hFM hB hN zero_le_one le_rfl hk ha,
      card_separatedBlockSet hh hFM hB N, one_div,
      ENNReal.ofReal_inv_of_pos (mul_pos (Nat.cast_pos.mpr hF.card_pos)
        (Nat.cast_pos.mpr (by omega))),
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
      Nat.cast_mul]
  · rw [Set.indicator_of_notMem (Finset.mem_coe.not.mpr hz)]
    by_cases hy : z = heavyBlockAtom B N
    · subst hy; rw [separatedBlockPMF_apply_heavyBlockAtom hh hF hFM hB hN zero_le_one le_rfl,
        sub_self, ENNReal.ofReal_zero]
    · rw [separatedBlockPMF_def, PMF.map_apply]
      refine (tsum_congr fun x ↦ ?_).trans tsum_zero; split_ifs with hx
      · rcases x with _ | ⟨⟨a, ha⟩, ⟨k, hk⟩⟩
        · exact False.elim (hy (hx.trans (separatedBlockEmbed_none F B N)))
        · exact False.elim (hz (mem_separatedBlockSet_iff.mpr
            ⟨a, ha, k, hk, (separatedBlockEmbed_some F B N _).symm.trans hx.symm⟩))
      · rfl

/-- Exact $B_h[g]$-deletion cost $\delta_{h,g}(Y^{(q)}_{F,N}) = q(1 - b_{h,g}(F)/|F|)$. -/
theorem sidonDeletionCost_separatedBlockPMF {h g M : ℕ} (hh : 2 ≤ h) (hg : 1 ≤ g) {F : Finset ℤ}
    (hF : F.Nonempty) (hFM : ∀ a ∈ F, (1 : ℤ) ≤ a ∧ a ≤ M)
    (hFh1 : Set.IsAddSidonOfOrder (F : Set ℤ) (h - 1) 1) {B : ℤ} (hB : (h * M : ℤ) < B)
    {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    sidonDeletionCost g h (separatedBlockPMF F hF B hN hq0 hq1) =
      q * (1 - (maxSidonSubcard h g F : ℝ) / F.card) := by
  let Y := separatedBlockPMF F hF B hN hq0 hq1
  have hF_pos : (0 : ℝ) < F.card := Nat.cast_pos.mpr hF.card_pos
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hFN_pos : (0 : ℝ) < (F.card : ℝ) * N := mul_pos hF_pos hN_pos
  rcases eq_or_lt_of_le hq0 with rfl | hq0_pos
  · rw [zero_mul]
    have hsupp_sub : Y.support ⊆ {heavyBlockAtom B N} := by
      intro z hz; dsimp only [Y] at hz
      rw [PMF.mem_support_iff, separatedBlockPMF_def, PMF.map_apply] at hz; by_contra hne
      refine hz ((tsum_congr fun x ↦ ?_).trans tsum_zero); rcases x with _ | _
      · split_ifs with hx
        · exact False.elim (hne (hx.trans (separatedBlockEmbed_none F B N)))
        · rfl
      · simp
    have hsub : Y.support.Subsingleton :=
      fun _ hx _ hy ↦ Set.subsingleton_singleton (hsupp_sub hx) (hsupp_sub hy)
    exact sidonDeletionCost_eq_zero_of_isAddSidonOfOrder (hsub.isAddSidonOfOrder hg)
  rcases eq_or_lt_of_le hq1 with rfl | hq1_lt
  · obtain ⟨a₀, ha₀⟩ := hF
    have hAN : (separatedBlockSet F B N).Nonempty :=
      ⟨blockAtom B N 0 a₀, mem_separatedBlockSet_iff.mpr ⟨a₀, ha₀, 0, hN, rfl⟩⟩
    rw [one_mul]; change sidonDeletionCost g h
      (separatedBlockPMF F ⟨a₀, ha₀⟩ B hN zero_le_one le_rfl) = _
    rw [separatedBlockPMF_one_eq_uniform hh ⟨a₀, ha₀⟩ hFM hB hN hAN,
      sidonDeletionCost_uniformFinsetPMF,
      maxSidonSubcard_separatedBlockSet hh hg ⟨a₀, ha₀⟩ hFM hFh1 hB N,
      card_separatedBlockSet hh hFM hB N]
    push_cast; rw [mul_comm (N : ℝ), mul_div_mul_right _ _ hN_pos.ne']
  have hY_supp : Y.support =
      ((separatedBlockSet F B N ∪ {heavyBlockAtom B N} : Finset ℤ) : Set ℤ) :=
    support_separatedBlockPMF F hF B hN hq0_pos hq1_lt
  have hy_not := heavyBlockAtom_notMem_separatedBlockSet hh hFM hB N
  have hY_atom (x) (hx : x ∈ separatedBlockSet F B N) : (Y x).toReal = q / (F.card * N) := by
    obtain ⟨a, ha, k, hk, rfl⟩ := mem_separatedBlockSet_iff.mp hx
    rw [separatedBlockPMF_apply_blockAtom hh hF hFM hB hN hq0 hq1 hk ha,
      ENNReal.toReal_ofReal (div_nonneg hq0 hFN_pos.le)]
  have hY_heavy : (Y (heavyBlockAtom B N)).toReal = 1 - q := by
    rw [separatedBlockPMF_apply_heavyBlockAtom hh hF hFM hB hN hq0 hq1,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hq1)]
  obtain ⟨B₀, hB₀F, hB₀_sidon, hB₀_card⟩ := exists_subset_isAddSidonOfOrder_card_eq h hg F
  have hsub_B₀ : separatedBlockSet B₀ B N ⊆ separatedBlockSet F B N := fun x hx ↦ by
    obtain ⟨a, ha, k, hk, heq⟩ := mem_separatedBlockSet_iff.mp hx
    exact mem_separatedBlockSet_iff.mpr ⟨a, hB₀F ha, k, hk, heq⟩
  let S₀ : Finset ℤ := separatedBlockSet B₀ B N ∪ {heavyBlockAtom B N}
  have hS₀_sub : (S₀ : Set ℤ) ⊆ Y.support :=
    hY_supp ▸ Finset.coe_subset.mpr (Finset.union_subset_union_left hsub_B₀)
  have hS₀_sidon : Set.IsAddSidonOfOrder (S₀ : Set ℤ) h g := by
    refine (isAddSidonOfOrder_subset_separatedBlock_union_iff hh hg hF hFM hFh1 hB
      (hY_supp ▸ hS₀_sub)).mpr fun k ↦ ?_
    have hset : { a ∈ (F : Set ℤ) | blockAtom B N k.1 a ∈ (S₀ : Set ℤ) } = (B₀ : Set ℤ) := by
      ext a; simp only [Set.mem_ofPred_eq, Finset.mem_coe, S₀, Finset.mem_union,
        mem_separatedBlockSet_iff, Finset.mem_singleton]
      refine ⟨fun ⟨haF, hmem⟩ ↦ ?_, fun haB₀ ↦ ⟨hB₀F haB₀, Or.inl ⟨a, haB₀, k.1, k.2, rfl⟩⟩⟩
      rcases hmem with ⟨a', ha'B₀, k', hk', heq⟩ | heq_y
      · exact (blockAtom_injOn hh hFM hB (hB₀F ha'B₀) haF hk' k.2 heq).1 ▸ ha'B₀
      · exact False.elim (hy_not (heq_y ▸ blockAtom_mem_separatedBlockSet k haF))
    rwa [hset]
  have hS₀_mass : ∑ x ∈ S₀, (Y x).toReal = 1 - q * (1 - (maxSidonSubcard h g F : ℝ) / F.card) := by
    rw [Finset.sum_union (Finset.disjoint_singleton_right.mpr fun hm ↦ hy_not (hsub_B₀ hm)),
      Finset.sum_singleton, hY_heavy, Finset.sum_congr rfl fun x hx ↦ hY_atom x (hsub_B₀ hx),
      Finset.sum_const, nsmul_eq_mul, card_separatedBlockSet hh (fun a ha ↦ hFM a (hB₀F ha)) hB N,
      hB₀_card]; push_cast; field_simp [hF_pos.ne', hN_pos.ne']; ring
  refine le_antisymm ?_ ?_
  · rw [sidonDeletionCost_def]
    exact (deletionCostOn_le_of_finset (symSum h) g Y
      (isAdmissible_symSum_iff.mpr hS₀_sidon)).trans_eq (by rw [hS₀_mass]; ring)
  · rw [sidonDeletionCost_def, deletionCostOn_def]
    have hsup_le : sSup { r : ℝ | ∃ S' ⊆ Y.support, IsAdmissible (symSum h) g S' ∧
        r = (Y.toOuterMeasure S').toReal } ≤
        1 - q * (1 - (maxSidonSubcard h g F : ℝ) / F.card) := by
      refine csSup_le ⟨_, S₀, hS₀_sub, isAdmissible_symSum_iff.mpr hS₀_sidon, rfl⟩
        fun r ⟨S', hS'supp, hS'adm, hr⟩ ↦ ?_
      have hS'fin : S'.Finite :=
        (separatedBlockSet F B N ∪ {heavyBlockAtom B N}).finite_toSet.subset (hY_supp ▸ hS'supp)
      let S_fin : Finset ℤ := hS'fin.toFinset
      have hS_coe : (S_fin : Set ℤ) = S' := hS'fin.coe_toFinset
      rw [hr, ← hS_coe, Y.toOuterMeasure_apply_finset,
        ENNReal.toReal_sum fun x _ ↦ Y.apply_ne_top x]
      let S_blk : Finset ℤ := S_fin.filter (· ∈ separatedBlockSet F B N)
      have hS_blk_sub : S_blk ⊆ separatedBlockSet F B N := fun _ hx ↦ (Finset.mem_filter.mp hx).2
      have hcard_blk : S_blk.card ≤ N * maxSidonSubcard h g F :=
        (le_maxSidonSubcard hS_blk_sub ((isAdmissible_symSum_iff.mp hS'adm).mono
          (hS_coe ▸ Finset.coe_subset.mpr (Finset.filter_subset _ S_fin)))).trans_eq
          (maxSidonSubcard_separatedBlockSet hh hg hF hFM hFh1 hB N)
      have hsub_u : S_fin ⊆ S_blk ∪ {heavyBlockAtom B N} := fun x hx ↦ by
        rcases Finset.mem_union.mp
          (Finset.mem_coe.mp (hY_supp ▸ hS'supp (hS_coe ▸ Finset.mem_coe.mpr hx))) with hA | hy
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hx, hA⟩))
        · exact Finset.mem_union.mpr (Or.inr hy)
      have hsum_le : ∑ x ∈ S_fin, (Y x).toReal ≤
          (1 - q) + (S_blk.card : ℝ) * (q / (F.card * N)) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub_u fun _ _ _ ↦ ENNReal.toReal_nonneg).trans_eq
          (by rw [Finset.sum_union
                (Finset.disjoint_singleton_right.mpr fun hm ↦ hy_not (hS_blk_sub hm)),
                Finset.sum_singleton, hY_heavy,
                Finset.sum_congr rfl fun x hx ↦ hY_atom x (hS_blk_sub hx),
                Finset.sum_const, nsmul_eq_mul, add_comm])
      have hmul := mul_le_mul_of_nonneg_right
        (show (S_blk.card : ℝ) ≤ (N : ℝ) * maxSidonSubcard h g F by exact_mod_cast hcard_blk)
        (div_nonneg hq0 hFN_pos.le)
      have hid : (1 - q) + (N : ℝ) * (maxSidonSubcard h g F : ℝ) * (q / (F.card * N)) =
          1 - q * (1 - (maxSidonSubcard h g F : ℝ) / F.card) := by
        field_simp [hF_pos.ne', hN_pos.ne']; ring
      linarith
    linarith

/-- Deletion cost of `separatedBlockPMF` via `blockDeletionFrac`. -/
theorem sidonDeletionCost_separatedBlockPMF_eq_mul_blockDeletionFrac {h g M : ℕ} (hh : 2 ≤ h)
    (hg : 1 ≤ g) {F : Finset ℤ} (hF : F.Nonempty) (hFM : ∀ a ∈ F, (1 : ℤ) ≤ a ∧ a ≤ M)
    (hFh1 : Set.IsAddSidonOfOrder (F : Set ℤ) (h - 1) 1) {B : ℤ} (hB : (h * M : ℤ) < B)
    {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    sidonDeletionCost g h (separatedBlockPMF F hF B hN hq0 hq1) = q * blockDeletionFrac h g F := by
  rw [sidonDeletionCost_separatedBlockPMF hh hg hF hFM hFh1 hB hN hq0 hq1, blockDeletionFrac_def]

/-- Strict positivity $\delta_{h,g}(Y^{(q)}_{F,N}) > 0$ when $F$ is not $B_h[g]$ and $q > 0$. -/
theorem sidonDeletionCost_separatedBlockPMF_pos {h g M : ℕ} (hh : 2 ≤ h) (hg : 1 ≤ g)
    {F : Finset ℤ} (hFM : ∀ a ∈ F, (1 : ℤ) ≤ a ∧ a ≤ M)
    (hFh1 : Set.IsAddSidonOfOrder (F : Set ℤ) (h - 1) 1)
    (hnot : ¬ Set.IsAddSidonOfOrder (F : Set ℤ) h g) {B : ℤ} (hB : (h * M : ℤ) < B)
    {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    0 < sidonDeletionCost g h (separatedBlockPMF F
      (nonempty_of_not_isAddSidonOfOrder (by omega) hnot) B hN hq0.le hq1) := by
  have hF := nonempty_of_not_isAddSidonOfOrder (by omega : 1 ≤ h) hnot
  rw [sidonDeletionCost_separatedBlockPMF_eq_mul_blockDeletionFrac hh hg hF hFM hFh1 hB hN
    hq0.le hq1]
  exact mul_pos hq0 ((blockDeletionFrac_pos_iff_not_isAddSidonOfOrder hg hF).mpr hnot)

end DeletionCost

/-! ### Part 3: Entropy and Power-Sum Budget -/

section EntropyBudget

/-- Finiteness of the Shannon entropy $H(Y^{(q)}_{F,N}) < \infty$. -/
theorem pmfShannonEntropy_separatedBlockPMF_ne_top {h M : ℕ} (hh : 2 ≤ h) {F : Finset ℤ}
    (hF : F.Nonempty) (hFM : ∀ a ∈ F, (1 : ℤ) ≤ a ∧ a ≤ M) {B : ℤ} (hB : (h * M : ℤ) < B)
    {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    InformationTheory.pmfShannonEntropy (separatedBlockPMF F hF B hN hq0 hq1) ≠ ⊤ := by
  rw [separatedBlockPMF_def, ← InformationTheory.pmfRenyiEntropy_one,
    pmfRenyiEntropy_map_of_injOn _ (separatedBlockEmbed_injective hh hFM hB N).injOn 1,
    InformationTheory.pmfRenyiEntropy_one, InformationTheory.pmfShannonEntropy_fintype]
  exact ENNReal.ofReal_ne_top

/-- Exact Shannon entropy formula $H(Y^{(q)}_{F,N}) = \eta(q) + q \log(|F| N)$. -/
theorem toReal_pmfShannonEntropy_separatedBlockPMF {h M : ℕ} (hh : 2 ≤ h) {F : Finset ℤ}
    (hF : F.Nonempty) (hFM : ∀ a ∈ F, (1 : ℤ) ≤ a ∧ a ≤ M) {B : ℤ} (hB : (h * M : ℤ) < B)
    {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (InformationTheory.pmfShannonEntropy (separatedBlockPMF F hF B hN hq0 hq1)).toReal =
      Real.binEntropy q + q * Real.log (F.card * N) := by
  let p₀ := separatedBlockBasePMF F hF hN hq0 hq1
  rw [separatedBlockPMF_def, ← InformationTheory.pmfRenyiEntropy_one,
    pmfRenyiEntropy_map_of_injOn p₀ (separatedBlockEmbed_injective hh hFM hB N).injOn 1,
    InformationTheory.pmfRenyiEntropy_one, InformationTheory.pmfShannonEntropy_fintype]
  simp_rw [fun x ↦ (congrFun Real.negMulLog_def (p₀ x).toReal).symm]
  rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun x _ ↦ Real.negMulLog_nonneg
    ENNReal.toReal_nonneg (ENNReal.toReal_mono ENNReal.one_ne_top (p₀.coe_le_one x))),
    Fintype.sum_option]; dsimp only [p₀]
  rw [separatedBlockBasePMF_apply_none, ENNReal.toReal_ofReal (sub_nonneg.mpr hq1)]
  have hFN_pos : (0 : ℝ) < (F.card : ℝ) * N :=
    mul_pos (Nat.cast_pos.mpr hF.card_pos) (Nat.cast_pos.mpr (by omega))
  rw [Finset.sum_congr rfl fun x _ ↦ by
      rw [separatedBlockBasePMF_apply_some, ENNReal.toReal_ofReal (div_nonneg hq0 hFN_pos.le)],
    Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul, div_eq_mul_inv, Real.negMulLog_mul,
    congrFun Real.negMulLog_def ((F.card : ℝ) * N)⁻¹, Real.log_inv,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]; field_simp [hFN_pos.ne']; ring

/-- Finiteness of the $\alpha$-power sum $P_\alpha(Y^{(q)}_{F,N}) < \infty$ for $\alpha > 0$. -/
theorem powerSum_separatedBlockPMF_ne_top {h M : ℕ} (hh : 2 ≤ h) {F : Finset ℤ}
    (hF : F.Nonempty) (hFM : ∀ a ∈ F, (1 : ℤ) ≤ a ∧ a ≤ M) {B : ℤ} (hB : (h * M : ℤ) < B)
    {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {α : ℝ} (hα : 0 < α) :
    powerSum α (separatedBlockPMF F hF B hN hq0 hq1) ≠ ⊤ := by
  let p₀ := separatedBlockBasePMF F hF hN hq0 hq1
  rw [powerSum_def, ← renyiMoment_def, separatedBlockPMF_def,
    renyiMoment_map_of_injOn p₀ (separatedBlockEmbed_injective hh hFM hB N).injOn hα,
    renyiMoment_def, tsum_fintype]
  exact ENNReal.sum_ne_top.mpr fun x _ ↦ ENNReal.rpow_ne_top_of_nonneg hα.le (p₀.apply_ne_top x)

/-- Well-definedness `RenyiDeficitWellDefined α h` for `separatedBlockPMF` at every $\alpha > 0$. -/
theorem renyiDeficitWellDefined_separatedBlockPMF {h M : ℕ} (hh : 2 ≤ h) {F : Finset ℤ}
    (hF : F.Nonempty) (hFM : ∀ a ∈ F, (1 : ℤ) ≤ a ∧ a ≤ M) {B : ℤ} (hB : (h * M : ℤ) < B)
    {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {α : ℝ} (hα : 0 < α) :
    RenyiDeficitWellDefined α h (separatedBlockPMF F hF B hN hq0 hq1) := by
  rw [renyiDeficitWellDefined_def]; split_ifs with hα1
  · exact pmfShannonEntropy_separatedBlockPMF_ne_top hh hF hFM hB hN hq0 hq1
  · let p₀ := separatedBlockBasePMF F hF hN hq0 hq1
    have hsym_inj : Set.InjOn (Sym.map (separatedBlockEmbed F B N)) (multisetLaw p₀ h).support :=
      fun _ _ _ _ ↦ sym_map_injOn (s := Set.univ) (separatedBlockEmbed_injective hh hFM hB N).injOn
        (fun _ _ ↦ Set.mem_univ _) (fun _ _ ↦ Set.mem_univ _)
    rw [separatedBlockPMF_def, multisetLaw_map,
      renyiMoment_map_of_injOn (multisetLaw p₀ h) hsym_inj hα, renyiMoment_def, tsum_fintype]
    exact ENNReal.sum_ne_top.mpr fun u _ ↦
      ENNReal.rpow_ne_top_of_nonneg hα.le ((multisetLaw p₀ h).apply_ne_top u)

/-- Exact $\alpha$-power sum
$P_\alpha(Y^{(q)}_{F,N}) = (1-q)^\alpha + (|F| N)^{1-\alpha} q^\alpha$. -/
theorem realPowerSum_separatedBlockPMF {h M : ℕ} (hh : 2 ≤ h) {F : Finset ℤ}
    (hF : F.Nonempty) (hFM : ∀ a ∈ F, (1 : ℤ) ≤ a ∧ a ≤ M) {B : ℤ} (hB : (h * M : ℤ) < B)
    {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {α : ℝ} (hα : 0 < α) :
    realPowerSum α (separatedBlockPMF F hF B hN hq0 hq1) =
      (1 - q) ^ α + (F.card * N : ℝ) ^ (1 - α) * q ^ α := by
  let p₀ := separatedBlockBasePMF F hF hN hq0 hq1
  have hp_eq : powerSum α (separatedBlockPMF F hF B hN hq0 hq1) =
      ∑ x : Option (↥F × Fin N), p₀ x ^ α := by
    rw [powerSum_def, ← renyiMoment_def, separatedBlockPMF_def,
      renyiMoment_map_of_injOn p₀ (separatedBlockEmbed_injective hh hFM hB N).injOn hα,
      renyiMoment_def, tsum_fintype]
  rw [realPowerSum_def, hp_eq,
    ENNReal.toReal_sum fun x _ ↦ ENNReal.rpow_ne_top_of_nonneg hα.le (p₀.apply_ne_top x),
    Finset.sum_congr rfl fun x _ ↦ (ENNReal.toReal_rpow (p₀ x) α).symm, Fintype.sum_option]
  dsimp only [p₀]; rw [separatedBlockBasePMF_apply_none, ENNReal.toReal_ofReal (sub_nonneg.mpr hq1)]
  have hFN_pos : (0 : ℝ) < (F.card : ℝ) * N :=
    mul_pos (Nat.cast_pos.mpr hF.card_pos) (Nat.cast_pos.mpr (by omega))
  rw [Finset.sum_congr rfl fun x _ ↦ by
      rw [separatedBlockBasePMF_apply_some, ENNReal.toReal_ofReal (div_nonneg hq0 hFN_pos.le)],
    Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul]
  congr 1; rw [Real.div_rpow hq0 hFN_pos.le, mul_div_left_comm, mul_comm (q ^ α)]; congr 1
  conv_lhs => arg 1; rw [← Real.rpow_one ((F.card : ℝ) * N)]
  exact (Real.rpow_sub hFN_pos 1 α).symm

end EntropyBudget

end Papers.arxiv_2609_23922
end
