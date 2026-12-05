module

/- Source paper attribution (adapted work):
   Creators: Bill Jackson, Shin-ichi Tanigawa
   Title: Symmetric Powers of Matroids
   Source: arXiv:2607.06228 (https://arxiv.org/abs/2607.06228), arXiv math.CO (2026)
   Copyright: Copyright © 2026 Bill Jackson, Shin-ichi Tanigawa
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
   Disclaimer: Distributed without warranties of any kind (CC BY 4.0 Section 5).
   Modifications: This Lean 4 file is an AI-generated formalization adapted from the source.
   Non-endorsement: Neither the authors nor licensors endorse this adaptation. -/

public import PaperLib.Combinatorics.Matroid.GenericMatrix
public import Papers.arxiv_2607_06228.DualAndMainPositive

/-!
# Counterexamples to Mason's Conjecture

This module formalizes Section 4 of Bill Jackson and Shin-ichi
Tanigawa, *Symmetric Powers of Matroids* (`arXiv:2607.06228`), constructing counterexamples
showing that the cyclic and dual symmetric quasi-power conditions do not force `RRP` (and
hence, by duality, do not force Mason's rank conjecture):

1. **Section 4.1: `k ≥ 3` and rank-zero `M`**:
   `rankZeroCounterexampleMatroid` on `Sym V k` (rank-one uniform matroid on words of support
   size `≥ 2`, with support-size `1` words as loops) and `thm_rank_zero`.
2. **Section 4.2: `k = 4` and uniform `M = U_n^1` (`n ≥ 4`)**:
   - `rowMatroid`, `incidenceCoeffField`, `genericIncidenceMatrix`, and `prop_edmonds`.
   - `augmentedSupport`, `augmentedCoeffField`, `augmentedIncidenceMatrix`, and
     `augmentedIncidenceMatroid`.
   - `incidenceMatroid_cycP` (`\eqref{eq:counter1}`), `claim_counter1`,
     `claim_counter2`, contraction identities (`\eqref{eq:45}`), and
     `thm_counterexample`.

## Main declarations

- `rankZeroCounterexampleMatroid`, `rankZeroCounterexampleMatroid_ground`,
  `rankZeroCounterexampleMatroid_indep_iff`, `rankZeroCounterexampleMatroid_rank`,
  `thm_rank_zero`.
- `rowMatroid`, `incidenceCoeffField`, `genericIncidenceMatrix`,
  `rowMatroid_eq_incidenceMatroid_of_isGeneric`, `prop_edmonds`.
- `augmentedSupport`, `augmentedCoeffField`, `augmentedIncidenceMatrix`,
  `augmentedIncidenceMatroid`, `augmentedIncidenceMatroid_eq_transversalMatroid`.
- `incidenceMatroid_cycP`, `augmentedIncidenceMatroid_restrict_rank`,
  `augmentedIncidenceMatroid_rank`, `augmentedIncidenceMatroid_contract_symOn_eq`,
  `claim_counter1`, `incidenceMatroid_restrict_three_contract`,
  `augmentedIncidenceMatroid_restrict_three_contract`, `claim_counter2`, `thm_counterexample`.

## Source correspondence

In Bill Jackson and Shin-ichi Tanigawa, *Symmetric Powers of Matroids* (`arXiv:2607.06228`,
Section 4):

- `\label{thm:rank_zero}`: `rankZeroCounterexampleMatroid`, `thm_rank_zero`.
- `\label{prop:edmonds}`: `rowMatroid`, `genericIncidenceMatrix`, `prop_edmonds`.
- `\eqref{eq:counter1}`: `incidenceMatroid_cycP`.
- `\label{claim:counter1}`: `claim_counter1`.
- `\label{claim:counter2}` & `\eqref{eq:45}`: `claim_counter2`,
  `incidenceMatroid_restrict_three_contract`, `augmentedIncidenceMatroid_restrict_three_contract`.
- `\label{thm:counterexample}`: `thm_counterexample`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Function Matroid
open scoped Matrix

namespace Papers.arxiv_2607_06228

section SharedHelpers

private lemma suppSet_finite {V : Type*} {k : ℕ} (s : Sym V k) : (suppSet s).Finite := by
  classical
  rw [← coe_supp s]
  exact Finset.finite_toSet _

private lemma two_le_ncard_suppSet {V : Type*} {k : ℕ} {e : Sym V k} {a b : V}
    (hab : a ≠ b) (ha : a ∈ e) (hb : b ∈ e) : 2 ≤ (suppSet e).ncard := by
  have hsub : ({a, b} : Set V) ⊆ suppSet e := fun x hx ↦ by
    rw [mem_suppSet]
    rcases mem_insert_iff.mp hx with rfl | hxb
    · exact ha
    · rwa [mem_singleton_iff.mp hxb]
  have hle := Set.ncard_le_ncard hsub (suppSet_finite e)
  rwa [Set.ncard_pair hab] at hle

private lemma ncard_triple_eq_three {V : Type*} {u v w : V}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) : ({u, v, w} : Set V).ncard = 3 := by
  have hu_not : u ∉ ({v, w} : Set V) := fun h ↦
    (mem_insert_iff.mp h).elim huv fun h' ↦ huw (mem_singleton_iff.mp h')
  rw [Set.ncard_insert_of_notMem hu_not ((Set.finite_singleton w).insert v), Set.ncard_pair hvw]

private lemma isCyclic_iff_forall_not_restrict_isColoop {α : Type*} {M : Matroid α}
    {X : Set α} (hXE : X ⊆ M.E) :
    M.IsCyclic X ↔ ∀ e ∈ X, ¬ (M ↾ X).IsColoop e := by
  constructor
  · intro hCyc e he hcol
    have hec : e ∈ M.cyclicCore X := by rwa [hCyc.cyclicCore_eq]
    obtain ⟨C, hC, hCX, heC⟩ := mem_cyclicCore_iff.mp hec
    exact (isColoop_iff_forall_notMem_isCircuit (by simpa using he)).mp hcol
      ((restrict_isCircuit_iff hXE).mpr ⟨hC, hCX⟩) heC
  · intro h
    refine isCyclic_iff_subset_cyclicCore.mpr ⟨hXE, fun e he ↦ ?_⟩
    obtain ⟨C, hC, heC⟩ := exists_mem_isCircuit_of_not_isColoop (by simpa using he) (h e he)
    obtain ⟨hCM, hCX⟩ := (restrict_isCircuit_iff hXE).mp hC
    exact mem_cyclicCore_iff.mpr ⟨C, hCM, hCX, heC⟩

private lemma isCyclic_of_restrict_eq {α : Type*} {M N : Matroid α} {X : Set α}
    (hXME : X ⊆ M.E) (hXNE : X ⊆ N.E) (heq : M ↾ X = N ↾ X)
    (hM : M.IsCyclic X) : N.IsCyclic X :=
  (isCyclic_iff_forall_not_restrict_isColoop hXNE).mpr fun e he ↦ by
    rw [← heq]; exact (isCyclic_iff_forall_not_restrict_isColoop hXME).mp hM e he

private lemma loopyOn_comap {α β : Type*} (E : Set β) (f : α → β) :
    (loopyOn E).comap f = loopyOn (f ⁻¹' E) := by
  refine ext_indep (by simp) fun I _ ↦ ?_
  rw [comap_indep_iff, loopyOn_indep_iff, loopyOn_indep_iff, Set.image_eq_empty]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ Set.injOn_empty f⟩⟩

private lemma contract_eq_loopyOn_of_isBase_subset {α : Type*} {M : Matroid α} {B C : Set α}
    (hB : M.IsBase B) (hBC : B ⊆ C) (hCE : C ⊆ M.E) :
    M ／ C = loopyOn (M.E \ C) := by
  have hBasis : M.IsBasis B C := hB.indep.isBasis_of_forall_insert hBC fun e ⟨heC, heB⟩ ↦ by
    rw [dep_iff]
    refine ⟨fun hins ↦ ?_, insert_subset (hCE heC) hB.subset_ground⟩
    exact heB ((hB.eq_of_subset_indep hins (subset_insert e B)) ▸ mem_insert e B)
  refine ext_indep (by simp) fun I hI ↦ ?_
  rw [contract_ground] at hI
  have hdisj : Disjoint C I := Set.disjoint_left.mpr fun _ hxC hxI ↦ (hI hxI).2 hxC
  rw [hBasis.contract_indep_iff, and_iff_left hdisj, loopyOn_indep_iff]
  constructor
  · intro hInd
    have hIC : I ⊆ C := (subset_union_left.trans
      (hB.eq_of_subset_indep hInd subset_union_right).symm.subset).trans hBC
    exact Set.eq_empty_of_forall_notMem fun x hxI ↦ hdisj.notMem_of_mem_left (hIC hxI) hxI
  · rintro rfl; simpa using hB.indep

private lemma loopyOn_isBase_empty {α : Type*} (E : Set α) : (loopyOn E).IsBase ∅ :=
  isBase_iff_maximal_indep.mpr
    ⟨by rw [loopyOn_indep_iff], fun J hJ _ ↦ by rw [loopyOn_indep_iff] at hJ; exact hJ.subset⟩

private lemma loopyOn_coloops_eq_empty {α : Type*} (E : Set α) : (loopyOn E).coloops = ∅ := by
  ext e; simp only [← isColoop_iff_mem_coloops, mem_empty_iff_false, iff_false]
  exact fun he ↦ he.mem_of_isBase (loopyOn_isBase_empty E)

private lemma loopyOn_rank_eq_zero {α : Type*} (E : Set α) : (loopyOn E).rank = 0 := by
  rw [rank_def, ← (loopyOn_isBase_empty E).encard_eq_eRank, Set.encard_empty]; rfl

private lemma unifOn_univ_one_coloops_eq_empty (V : Type*) [Finite V] (hV : 2 ≤ Nat.card V) :
    (unifOn (Set.univ : Set V) 1).coloops = ∅ := by
  ext v; simp only [← isColoop_iff_mem_coloops, mem_empty_iff_false, iff_false]; intro hv
  have _ : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w, hw⟩ := exists_ne v
  have hle : (1 : ℕ∞) ≤ (Set.univ : Set V).encard := by
    rw [← Set.finite_univ.cast_ncard_eq, Set.ncard_univ]; exact Nat.cast_le.mpr (by omega)
  have hB : (unifOn (Set.univ : Set V) 1).IsBase {w} :=
    (unifOn_isBase_iff_of_le hle).mpr ⟨subset_univ _, encard_singleton w⟩
  exact hw (mem_singleton_iff.mp (hB.coloops_subset hv)).symm

private lemma unifOn_one_isCyclic_iff (V : Type*) [Finite V] {Y : Set V} :
    (unifOn (Set.univ : Set V) 1).IsCyclic Y ↔ Y = ∅ ∨ 2 ≤ Y.ncard := by
  constructor
  · intro hY
    rcases Y.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
    · exact Or.inl rfl
    · right
      obtain ⟨C, hC, hCY, _⟩ := mem_cyclicCore_iff.mp (hY.cyclicCore_eq ▸ hy)
      have hCc := (unifOn_isCircuit_iff.mp hC).2
      have hC2 : C.ncard = 2 := by
        rw [← Nat.cast_inj (R := ℕ∞), (Set.finite_of_encard_eq_coe hCc).cast_ncard_eq, hCc]; rfl
      have hle := Set.ncard_le_ncard hCY (Set.toFinite Y); omega
  · rintro (rfl | hY2)
    · exact isCyclic_empty _
    · refine isCyclic_iff_subset_cyclicCore.mpr ⟨subset_univ _, fun y hy ↦ ?_⟩
      have hstep := Set.ncard_sdiff_singleton_add_one hy (Set.toFinite Y)
      obtain ⟨z, hz⟩ := (Set.ncard_pos (Set.toFinite (Y \ {y}))).mp (by omega)
      have hyz : y ≠ z := fun h ↦ hz.2 (mem_singleton_iff.mpr h.symm)
      have hC : (unifOn (Set.univ : Set V) 1).IsCircuit {y, z} :=
        unifOn_isCircuit_iff.mpr ⟨subset_univ _, by rw [Set.encard_pair hyz]; rfl⟩
      exact mem_cyclicCore_iff.mpr ⟨{y, z}, hC, pair_subset hy hz.1, mem_insert y {z}⟩

private lemma exists_three_distinct_mem {V : Type*} [Finite V] {S : Set V} (hS : 3 ≤ S.ncard) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨a, ha⟩ := (Set.ncard_pos (Set.toFinite S)).mp (by omega)
  have h1 := Set.ncard_sdiff_singleton_add_one ha (Set.toFinite S)
  obtain ⟨b, hb⟩ := (Set.ncard_pos (Set.toFinite (S \ {a}))).mp (by omega)
  have h2 := Set.ncard_sdiff_singleton_add_one hb (Set.toFinite (S \ {a}))
  obtain ⟨c, hc⟩ := (Set.ncard_pos (Set.toFinite ((S \ {a}) \ {b}))).mp (by omega)
  exact ⟨a, ha, b, hb.1, c, hc.1.1, Ne.symm hb.2, Ne.symm hc.1.2, Ne.symm hc.2⟩

end SharedHelpers

section RankZeroCounterexample

/-- The counterexample matroid `N` on `Sym V k` (`k ≥ 3`) from Section 4.1: the disjoint sum of
the rank-one uniform matroid on
`{e : Sym V k | 2 ≤ |supp(e)|}` and the loopy matroid on `{e : Sym V k | |supp(e)| ≤ 1}`. -/
def rankZeroCounterexampleMatroid (V : Type*) (k : ℕ) :
    Matroid (Sym V k) :=
  (unifOn { e : Sym V k | 2 ≤ (suppSet e).ncard } 1).disjointSum
    (loopyOn { e : Sym V k | (suppSet e).ncard ≤ 1 })
    (Set.disjoint_left.mpr fun _ h1 h2 ↦ by
      rw [unifOn_ground, mem_ofPred_eq] at h1; rw [loopyOn_ground, mem_ofPred_eq] at h2; omega)

lemma rankZeroCounterexampleMatroid_def (V : Type*) (k : ℕ) :
    rankZeroCounterexampleMatroid V k =
      (unifOn { e : Sym V k | 2 ≤ (suppSet e).ncard } 1).disjointSum
        (loopyOn { e : Sym V k | (suppSet e).ncard ≤ 1 })
        (Set.disjoint_left.mpr fun _ h1 h2 ↦ by
          rw [unifOn_ground, mem_ofPred_eq] at h1
          rw [loopyOn_ground, mem_ofPred_eq] at h2; omega) := rfl

@[simp]
lemma rankZeroCounterexampleMatroid_ground (V : Type*) (k : ℕ) :
    (rankZeroCounterexampleMatroid V k).E = Set.univ := by
  rw [rankZeroCounterexampleMatroid_def, disjointSum_ground_eq, unifOn_ground, loopyOn_ground]
  ext e; simp only [mem_union, mem_ofPred_eq, mem_univ, iff_true]; omega

@[simp]
lemma rankZeroCounterexampleMatroid_indep_iff (V : Type*) (k : ℕ)
    {I : Set (Sym V k)} :
    (rankZeroCounterexampleMatroid V k).Indep I ↔
      I = ∅ ∨ ∃ e, 2 ≤ (suppSet e).ncard ∧ I = {e} := by
  rw [rankZeroCounterexampleMatroid_def, disjointSum_indep_iff, unifOn_indep_iff, unifOn_ground,
    loopyOn_indep_iff, loopyOn_ground]
  constructor
  · rintro ⟨⟨-, hcard⟩, hloop, -⟩
    have hsub : I ⊆ { e : Sym V k | 2 ≤ (suppSet e).ncard } := fun e he ↦ by
      by_contra hlt; rw [mem_ofPred_eq] at hlt
      have hmem : e ∈ I ∩ { e : Sym V k | (suppSet e).ncard ≤ 1 } :=
        ⟨he, mem_ofPred_eq.mpr (by omega)⟩
      rw [hloop] at hmem; exact hmem
    rw [Set.inter_eq_self_of_subset_left hsub] at hcard
    rcases I.eq_empty_or_nonempty with rfl | ⟨e, he⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨e, hsub he, ?_⟩
      have hss := Set.encard_le_one_iff_subsingleton.mp hcard
      exact Subset.antisymm (fun x hx ↦ hss hx he) (singleton_subset_iff.mpr he)
  · rintro (rfl | ⟨e, he, rfl⟩)
    · simp
    · have hT : ({e} : Set (Sym V k)) ∩ { x | (suppSet x).ncard ≤ 1 } = ∅ :=
        Set.eq_empty_of_forall_notMem fun x ⟨hxe, hx2⟩ ↦ by
          rw [mem_singleton_iff.mp hxe, mem_ofPred_eq] at hx2; omega
      have hS : ({e} : Set (Sym V k)) ∩ { x | 2 ≤ (suppSet x).ncard } = {e} :=
        Set.inter_eq_self_of_subset_left (singleton_subset_iff.mpr he)
      refine ⟨⟨?_, ?_⟩, hT, singleton_subset_iff.mpr (Or.inl he)⟩
      · rw [hS]; exact singleton_subset_iff.mpr he
      · rw [hS, encard_singleton]; exact le_rfl

lemma rankZeroCounterexampleMatroid_isBase_singleton (V : Type*) (k : ℕ)
    {e : Sym V k} (he : 2 ≤ (suppSet e).ncard) :
    (rankZeroCounterexampleMatroid V k).IsBase {e} := by
  refine isBase_iff_maximal_indep.mpr
    ⟨(rankZeroCounterexampleMatroid_indep_iff V k).mpr (Or.inr ⟨e, he, rfl⟩),
      fun J hJ heJ ↦ ?_⟩
  rcases (rankZeroCounterexampleMatroid_indep_iff V k).mp hJ with rfl | ⟨e', _, rfl⟩
  · exact (heJ rfl).elim
  · have heq : e = e' := heJ rfl; subst heq; exact Subset.rfl

private lemma exists_word_supp_ge_two (V : Type*) [Finite V] (hV : 2 ≤ Nat.card V)
    (k : ℕ) (hk : 2 ≤ k) : ∃ e : Sym V k, 2 ≤ (suppSet e).ncard := by
  have _ : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a, b, hab⟩ := exists_pair_ne V
  let e : Sym V k :=
    symConcat (by omega : 1 + (k - 1) = k) (symSingleton a) (Sym.replicate (k - 1) b)
  exact ⟨e, two_le_ncard_suppSet hab (mem_symConcat.mpr (Or.inl (mem_symSingleton.mpr rfl)))
    (mem_symConcat.mpr (Or.inr (Sym.mem_replicate.mpr ⟨by omega, rfl⟩)))⟩

lemma rankZeroCounterexampleMatroid_rank (V : Type*) [Finite V] (hV : 2 ≤ Nat.card V)
    (k : ℕ) (hk : 3 ≤ k) : (rankZeroCounterexampleMatroid V k).rank = 1 := by
  obtain ⟨e, he⟩ := exists_word_supp_ge_two V hV k (by omega)
  have hB := rankZeroCounterexampleMatroid_isBase_singleton V k he
  rw [rank_def, ← hB.encard_eq_eRank, Set.encard_singleton]; rfl

private lemma exists_avoiding_word_supp_ge_two {V : Type*} [Finite V] (hV : 3 ≤ Nat.card V)
    {i k : ℕ} (hi : 1 ≤ i) (hk : 3 ≤ k) (α : Sym V i) :
    ∃ e : Sym V k, 2 ≤ (suppSet e).ncard ∧ ¬ IsSubword α e := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  obtain ⟨a, ha⟩ := Sym.exists_mem (Sym.cast hm α)
  have haα : a ∈ α := by rwa [← Sym.mem_coe, ← Sym.coe_cast, Sym.mem_coe]
  have hcompl_card : ({a}ᶜ : Set V).ncard = Nat.card V - 1 := by
    have hstep := Set.ncard_sdiff_singleton_add_one (mem_univ a) Set.finite_univ
    rw [Set.ncard_univ, ← compl_eq_univ_sdiff] at hstep; omega
  obtain ⟨b, hb, c, hc, hbc⟩ := Set.one_lt_ncard_iff_nontrivial.mp
    (by omega : 1 < ({a}ᶜ : Set V).ncard)
  let e : Sym V k :=
    symConcat (by omega : 1 + (k - 1) = k) (symSingleton b) (Sym.replicate (k - 1) c)
  have hcard : 2 ≤ (suppSet e).ncard := two_le_ncard_suppSet hbc
    (mem_symConcat.mpr (Or.inl (mem_symSingleton.mpr rfl)))
    (mem_symConcat.mpr (Or.inr (Sym.mem_replicate.mpr ⟨by omega, rfl⟩)))
  have ha_not : a ∉ e := fun hae ↦ (mem_symConcat.mp hae).elim
    (fun h1 ↦ hb (mem_symSingleton.mp h1).symm)
    (fun h2 ↦ hc (Sym.mem_replicate.mp h2).2.symm)
  exact ⟨e, hcard, fun hsubw ↦ ha_not (hsubw.mem haα)⟩

/-- Counterexample for `k ≥ 3` and a rank-zero matroid:
when `3 ≤ Nat.card V` and `3 ≤ k`, `rankZeroCounterexampleMatroid V k` satisfies
`DualSymQPower` and `CycP` with respect to `loopyOn Set.univ`, but fails `RRP`. -/
theorem thm_rank_zero (V : Type*) [Finite V] (hV : 3 ≤ Nat.card V) (k : ℕ) (hk : 3 ≤ k) :
    let M := loopyOn (Set.univ : Set V)
    let N := rankZeroCounterexampleMatroid V k
    DualSymQPower N M (by omega) ∧ CycP N M ∧ ¬ RRP N M := by
  intro M N
  have hk1 : 1 ≤ k := by omega
  have hDSQ : DualSymQPower N M hk1 := by
    refine ⟨fun i hi1 hik α₁ _ α₂ _ ↦ ?_, ?_, fun τ v hv ↦ ?_⟩
    · have h_eq : ∀ α : Sym V i,
          (N ／ (symMul (Nat.add_sub_of_le (Nat.le_trans hik (Nat.sub_le k 1)))
            {α} Set.univ)ᶜ).comap
            (symConcat (Nat.add_sub_of_le (Nat.le_trans hik (Nat.sub_le k 1))) α) =
          loopyOn Set.univ := fun α ↦ by
        obtain ⟨e, he_supp, he_nsub⟩ := exists_avoiding_word_supp_ge_two hV hi1 hk α
        have he_mem : e ∈ (symMul (Nat.add_sub_of_le (Nat.le_trans hik (Nat.sub_le k 1)))
            {α} Set.univ)ᶜ := fun hmul ↦ by
          obtain ⟨α', hα', β, -, rfl⟩ := (mem_symMul).mp hmul
          rw [mem_singleton_iff.mp hα'] at he_nsub
          exact he_nsub (isSubword_symConcat_left _ _ _)
        have hB := rankZeroCounterexampleMatroid_isBase_singleton V k he_supp
        rw [contract_eq_loopyOn_of_isBase_subset hB (singleton_subset_iff.mpr he_mem)
          (by rw [rankZeroCounterexampleMatroid_ground]; exact subset_univ _),
          rankZeroCounterexampleMatroid_ground, ← compl_eq_univ_sdiff, compl_compl, loopyOn_comap]
        congr 1; ext β
        simp only [mem_preimage, mem_symMul, mem_singleton_iff, mem_univ, iff_true]
        exact ⟨α, rfl, β, trivial, rfl⟩
      rw [h_eq α₁, h_eq α₂]
    · intro τ _
      obtain ⟨e, he_supp, he_nsub⟩ :=
        exists_avoiding_word_supp_ge_two hV (by omega : 1 ≤ k - 1) hk τ
      have he_mem : e ∈ (symSlice hk1 τ Set.univ)ᶜ := fun hmem ↦
        he_nsub ((mem_symSlice_univ_iff hk1).mp hmem)
      have hB := rankZeroCounterexampleMatroid_isBase_singleton V k he_supp
      rw [contract_eq_loopyOn_of_isBase_subset hB (singleton_subset_iff.mpr he_mem)
        (by rw [rankZeroCounterexampleMatroid_ground]; exact subset_univ _),
        rankZeroCounterexampleMatroid_ground, ← compl_eq_univ_sdiff, compl_compl, loopyOn_comap]
      congr 1; ext v
      simp only [mem_preimage, mem_symSlice, mem_univ, true_and, iff_true]; exact ⟨v, rfl⟩
    · rw [loopyOn_coloops_eq_empty] at hv; exact hv.elim
  have hCyc : CycP N M := by
    intro Y _
    have hcirc_one : ∀ e : Sym V k, (suppSet e).ncard ≤ 1 → N.IsCircuit {e} := fun e he ↦ by
      rw [isCircuit_iff, dep_iff, rankZeroCounterexampleMatroid_ground,
        rankZeroCounterexampleMatroid_indep_iff]
      refine ⟨⟨?_, subset_univ _⟩, fun D hD hDe ↦ ?_⟩
      · rintro (h0 | ⟨e', he', heq⟩)
        · exact (Set.singleton_ne_empty e) h0
        · have he_eq : e = e' := singleton_subset_iff.mp heq.subset; subst he_eq; omega
      · rcases D.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
        · exact (hD.not_indep N.empty_indep).elim
        · exact Subset.antisymm hDe (singleton_subset_iff.mpr ((hDe hx) ▸ hx))
    have hcirc_two : ∀ e₁ e₂ : Sym V k, e₁ ≠ e₂ →
        2 ≤ (suppSet e₁).ncard → 2 ≤ (suppSet e₂).ncard → N.IsCircuit {e₁, e₂} :=
      fun e₁ e₂ hne h1 h2 ↦ by
        rw [isCircuit_iff, dep_iff, rankZeroCounterexampleMatroid_ground,
          rankZeroCounterexampleMatroid_indep_iff]
        refine ⟨⟨?_, subset_univ _⟩, fun D hD hDsub ↦ ?_⟩
        · rintro (h0 | ⟨e', _, heq⟩)
          · exact (Set.insert_nonempty e₁ {e₂}).ne_empty h0
          · exact hne ((mem_singleton_iff.mp (heq ▸ mem_insert e₁ {e₂})).trans
              (mem_singleton_iff.mp (heq ▸ mem_insert_of_mem e₁ (mem_singleton e₂))).symm)
        · by_cases he₁ : e₁ ∈ D <;> by_cases he₂ : e₂ ∈ D
          · exact Subset.antisymm hDsub (insert_subset he₁ (singleton_subset_iff.mpr he₂))
          · exfalso
            exact hD.not_indep ((rankZeroCounterexampleMatroid_indep_iff V k).mpr
              (Or.inr ⟨e₁, h1, Subset.antisymm (fun z hz ↦ (mem_insert_iff.mp (hDsub hz)).elim id
                fun h ↦ (he₂ ((mem_singleton_iff.mp h) ▸ hz)).elim)
                (singleton_subset_iff.mpr he₁)⟩))
          · exfalso
            exact hD.not_indep ((rankZeroCounterexampleMatroid_indep_iff V k).mpr
              (Or.inr ⟨e₂, h2, Subset.antisymm (fun z hz ↦ (mem_insert_iff.mp (hDsub hz)).elim
                (fun h ↦ (he₁ (h ▸ hz)).elim) id) (singleton_subset_iff.mpr he₂)⟩))
          · exfalso
            have hDeq : D = ∅ := Set.eq_empty_of_forall_notMem fun z hz ↦
              (mem_insert_iff.mp (hDsub hz)).elim (fun h ↦ he₁ (h ▸ hz))
                (fun h ↦ he₂ ((mem_singleton_iff.mp h) ▸ hz))
            exact hD.not_indep (hDeq ▸ N.empty_indep)
    rcases Nat.lt_trichotomy Y.ncard 1 with h0 | h1 | h2
    · have hY0 : Y = ∅ := (Set.ncard_eq_zero (Set.toFinite Y)).mp (by omega)
      rw [hY0, symOn_empty (by omega)]; exact isCyclic_empty _
    · obtain ⟨y, rfl⟩ := Set.ncard_eq_one.mp h1
      refine isCyclic_iff_subset_cyclicCore.mpr
        ⟨by rw [rankZeroCounterexampleMatroid_ground]; exact subset_univ _, fun e he ↦ ?_⟩
      have hcard1 : (suppSet e).ncard ≤ 1 := by
        rw [Sym.eq_replicate.mpr fun u hu ↦ he u hu, ncard_supp_replicate hk1]
      exact mem_cyclicCore_iff.mpr ⟨{e}, hcirc_one e hcard1, singleton_subset_iff.mpr he, rfl⟩
    · obtain ⟨u, hu, v, hv, huv⟩ := Set.one_lt_ncard_iff_nontrivial.mp h2
      let e₁ : Sym V k :=
        symConcat (by omega : 2 + (k - 2) = k) (symPair u u) (Sym.replicate (k - 2) v)
      let e₂ : Sym V k :=
        symConcat (by omega : 2 + (k - 2) = k) (symPair u v) (Sym.replicate (k - 2) v)
      have he₁_mem : e₁ ∈ symOn Y k := fun x hx ↦ (mem_symConcat.mp hx).elim
        (fun hx1 ↦ by rcases mem_symPair.mp hx1 with rfl | rfl <;> exact hu)
        (fun hx2 ↦ (Sym.mem_replicate.mp hx2).2 ▸ hv)
      have he₂_mem : e₂ ∈ symOn Y k := fun x hx ↦ (mem_symConcat.mp hx).elim
        (fun hx1 ↦ by rcases mem_symPair.mp hx1 with rfl | rfl <;> assumption)
        (fun hx2 ↦ (Sym.mem_replicate.mp hx2).2 ▸ hv)
      have he₁_supp : 2 ≤ (suppSet e₁).ncard := two_le_ncard_suppSet huv
        (mem_symConcat.mpr (Or.inl (mem_symPair.mpr (Or.inl rfl))))
        (mem_symConcat.mpr (Or.inr (Sym.mem_replicate.mpr ⟨by omega, rfl⟩)))
      have he₂_supp : 2 ≤ (suppSet e₂).ncard := two_le_ncard_suppSet huv
        (mem_symConcat.mpr (Or.inl (mem_symPair.mpr (Or.inl rfl))))
        (mem_symConcat.mpr (Or.inr (Sym.mem_replicate.mpr ⟨by omega, rfl⟩)))
      have he12 : e₁ ≠ e₂ := fun heq ↦ by
        have hv_mem : v ∈ symPair u u := by
          rw [(symConcat_inj_left _ _).mp heq]; exact mem_symPair.mpr (Or.inr rfl)
        rcases mem_symPair.mp hv_mem with hvu | hvu <;> exact huv hvu.symm
      refine isCyclic_iff_subset_cyclicCore.mpr
        ⟨by rw [rankZeroCounterexampleMatroid_ground]; exact subset_univ _, fun e he ↦ ?_⟩
      by_cases hcard : (suppSet e).ncard ≤ 1
      · exact mem_cyclicCore_iff.mpr ⟨{e}, hcirc_one e hcard, singleton_subset_iff.mpr he, rfl⟩
      · have he2 : 2 ≤ (suppSet e).ncard := by omega
        by_cases heq1 : e = e₁
        · exact mem_cyclicCore_iff.mpr ⟨{e, e₂}, hcirc_two e e₂ (heq1 ▸ he12) he2 he₂_supp,
            pair_subset he he₂_mem, mem_insert e {e₂}⟩
        · exact mem_cyclicCore_iff.mpr ⟨{e, e₁}, hcirc_two e e₁ heq1 he2 he₁_supp,
            pair_subset he he₁_mem, mem_insert e {e₁}⟩
  have hnotRRP : ¬ RRP N M := by
    intro hRRP; have hr : N.rank = binomDiff (Nat.card V) k M.rank := hRRP
    rw [rankZeroCounterexampleMatroid_rank V (by omega) k hk, loopyOn_rank_eq_zero,
      binomDiff_zero_right] at hr; omega
  exact ⟨hDSQ, hCyc, hnotRRP⟩

end RankZeroCounterexample

section GenericIncidenceAndAugmented

/-- The row matroid of a matrix `A : Matrix m n K` over a division ring `K`, defined as the
column matroid of `Aᵀ`. -/
def rowMatroid {K m n : Type*} [DivisionRing K] (A : Matrix m n K) : Matroid m :=
  Aᵀ.colMatroid

lemma rowMatroid_def {K m n : Type*} [DivisionRing K] (A : Matrix m n K) :
    rowMatroid A = Aᵀ.colMatroid := rfl

@[simp, grind =]
lemma rowMatroid_ground {K m n : Type*} [DivisionRing K] (A : Matrix m n K) :
    (rowMatroid A).E = Set.univ := rfl

@[simp, grind =]
lemma rowMatroid_indep_iff {K m n : Type*} [DivisionRing K] (A : Matrix m n K) {I : Set m} :
    (rowMatroid A).Indep I ↔ LinearIndependent K (fun i : I ↦ fun j ↦ A i j) := by
  rw [rowMatroid_def, Matrix.colMatroid_indep_iff]; rfl

/-- Field of rational functions in the nonzero entries of the `k`-th incidence matrix over `ℚ`. -/
abbrev incidenceCoeffField (V : Type*) (k : ℕ) (hk : 1 ≤ k) : Type _ :=
  FractionRing (MvPolynomial
    {p : Sym V (k - 1) × Sym V k // p.2 ∈ incidenceSupport V k hk p.1} ℚ)

/-- The `k`-th generic incidence matrix `I_{n,k}` with rows indexed by `Sym V k`, columns indexed
by `Sym V (k - 1)`, and algebraically independent entries at subword pairs `(β, α)`. -/
noncomputable def genericIncidenceMatrix (V : Type*) (k : ℕ) (hk : 1 ≤ k) :
    Matrix (Sym V k) (Sym V (k - 1)) (incidenceCoeffField V k hk) :=
  (@Matrix.genericFracMatrix ℚ _ _ _ (incidenceSupport V k hk) (fun _ ↦ Classical.decPred _))ᵀ

/-- General Edmonds transversal-representation theorem: for any matrix `A` whose transpose is
generic for `incidenceSupport V k hk` over a nontrivial commutative ring, `rowMatroid A` equals
`incidenceMatroid V k hk`. -/
theorem rowMatroid_eq_incidenceMatroid_of_isGeneric
    {k₀ F : Type*} [CommRing k₀] [Nontrivial k₀] [Field F] [Algebra k₀ F]
    {V : Type*} [Finite V] {k : ℕ} (hk : 1 ≤ k)
    {A : Matrix (Sym V k) (Sym V (k - 1)) F}
    (hA : Aᵀ.IsGenericForSupport k₀ (incidenceSupport V k hk)) :
    rowMatroid A = incidenceMatroid V k hk := by
  rw [rowMatroid_def, incidenceMatroid_def]; exact hA.colMatroid_eq_transversalMatroid

/-- Edmonds' representation theorem: `incidenceMatroid V k hk` is the
row matroid of the generic incidence matrix `genericIncidenceMatrix V k hk`. -/
theorem prop_edmonds (V : Type*) [Finite V] (k : ℕ) (hk : 1 ≤ k) :
    rowMatroid (genericIncidenceMatrix V k hk) = incidenceMatroid V k hk := by
  refine rowMatroid_eq_incidenceMatroid_of_isGeneric hk (k₀ := ℚ) ?_
  change (@Matrix.genericFracMatrix ℚ _ _ _ (incidenceSupport V k hk)
    (fun _ ↦ Classical.decPred _)).IsGenericForSupport ℚ (incidenceSupport V k hk)
  exact @Matrix.isGenericForSupport_genericFracMatrix ℚ _ _ _ _
    (incidenceSupport V k hk) (fun _ ↦ Classical.decPred _)

/-- Support pattern of the augmented `k = 4` incidence matrix `I'_{n,4}`: the original
`incidenceSupport V 4` columns on `Sum.inl β`, plus the special column `Sum.inr ()` (`♠`)
supported on words `α : Sym V 4` with `3 ≤ (suppSet α).ncard`. -/
def augmentedSupport (V : Type*) : Sym V 3 ⊕ Unit → Set (Sym V 4)
  | Sum.inl β => incidenceSupport V 4 (by omega) β
  | Sum.inr () => { α : Sym V 4 | 3 ≤ (suppSet α).ncard }

@[simp]
lemma augmentedSupport_inl (V : Type*) (β : Sym V 3) :
    augmentedSupport V (Sum.inl β) = incidenceSupport V 4 (by omega) β := rfl

@[simp]
lemma augmentedSupport_inr (V : Type*) :
    augmentedSupport V (Sum.inr ()) = { α : Sym V 4 | 3 ≤ (suppSet α).ncard } := rfl

/-- Field of rational functions in the nonzero entries of the augmented incidence matrix `I'_{n,4}`
over `ℚ`. -/
abbrev augmentedCoeffField (V : Type*) : Type _ :=
  FractionRing (MvPolynomial
    {p : (Sym V 3 ⊕ Unit) × Sym V 4 // p.2 ∈ augmentedSupport V p.1} ℚ)

/-- The augmented generic incidence matrix `I'_{n,4}` obtained by appending the special column
`Sum.inr ()` (`♠`) supported on `{α : Sym V 4 | 3 ≤ |supp(α)|}`. -/
noncomputable def augmentedIncidenceMatrix (V : Type*) :
    Matrix (Sym V 4) (Sym V 3 ⊕ Unit) (augmentedCoeffField V) :=
  (@Matrix.genericFracMatrix ℚ _ _ _ (augmentedSupport V) (fun _ ↦ Classical.decPred _))ᵀ

lemma augmentedIncidenceMatrix_apply_inr_eq_zero (V : Type*) {α : Sym V 4}
    (hα : (suppSet α).ncard ≤ 2) :
    augmentedIncidenceMatrix V α (Sum.inr ()) = 0 := by
  change (@Matrix.genericFracMatrix ℚ _ _ _ (augmentedSupport V)
    (fun _ ↦ Classical.decPred _)) (Sum.inr ()) α = 0
  rw [@Matrix.genericFracMatrix_apply_of_notMem ℚ _ _ _ (augmentedSupport V)
    (fun _ ↦ Classical.decPred _)]
  rw [augmentedSupport_inr, mem_ofPred_eq]
  omega

/-- The row matroid `M(I'_{n,4})` on `Sym V 4` of the augmented generic incidence matrix. -/
noncomputable def augmentedIncidenceMatroid (V : Type*) : Matroid (Sym V 4) :=
  rowMatroid (augmentedIncidenceMatrix V)

lemma augmentedIncidenceMatroid_def (V : Type*) :
    augmentedIncidenceMatroid V = rowMatroid (augmentedIncidenceMatrix V) := rfl

/-- Transversal representation of `augmentedIncidenceMatroid V`. -/
theorem augmentedIncidenceMatroid_eq_transversalMatroid (V : Type*) [Finite V] :
    augmentedIncidenceMatroid V = Matroid.transversalMatroid Set.univ (augmentedSupport V) := by
  rw [augmentedIncidenceMatroid_def, rowMatroid_def]
  have hgen : (augmentedIncidenceMatrix V)ᵀ.IsGenericForSupport ℚ (augmentedSupport V) := by
    change (@Matrix.genericFracMatrix ℚ _ _ _ (augmentedSupport V)
      (fun _ ↦ Classical.decPred _)).IsGenericForSupport ℚ (augmentedSupport V)
    exact @Matrix.isGenericForSupport_genericFracMatrix ℚ _ _ _ _
      (augmentedSupport V) (fun _ ↦ Classical.decPred _)
  exact hgen.colMatroid_eq_transversalMatroid

@[simp, grind =]
lemma augmentedIncidenceMatroid_ground (V : Type*) :
    (augmentedIncidenceMatroid V).E = Set.univ := rfl

@[simp, grind =]
lemma augmentedIncidenceMatroid_indep_iff (V : Type*) [Finite V] {I : Set (Sym V 4)} :
    (augmentedIncidenceMatroid V).Indep I ↔
      Matroid.IsPartialTransversal (augmentedSupport V) I := by
  rw [augmentedIncidenceMatroid_eq_transversalMatroid, transversalMatroid_indep_iff,
    and_iff_right (subset_univ I)]

/-- Equation `\eqref{eq:counter1}`: for all `k ≥ 1`, `incidenceMatroid V k hk` satisfies `CycP`
with respect to `unifOn Set.univ 1`. -/
theorem incidenceMatroid_cycP (V : Type*) [Finite V] (k : ℕ) (hk : 1 ≤ k) :
    CycP (incidenceMatroid V k hk) (unifOn Set.univ 1) := by
  rcases Nat.eq_or_lt_of_le hk with rfl | hk2
  · rw [incidenceMatroid_one V]; intro Y hY
    rcases (unifOn_one_isCyclic_iff V).mp hY with rfl | hY2
    · rw [symOn_empty (by omega)]; exact isCyclic_empty _
    · refine isCyclic_iff_subset_cyclicCore.mpr ⟨subset_univ _, fun s hs ↦ ?_⟩
      obtain ⟨u, rfl⟩ := Sym.oneEquiv.surjective s
      have huY : u ∈ Y := hs u (by change u ∈ symSingleton u; simp)
      have hstep := Set.ncard_sdiff_singleton_add_one huY (Set.toFinite Y)
      obtain ⟨v, hv⟩ := (Set.ncard_pos (Set.toFinite (Y \ {u}))).mp (by omega)
      have huv : u ≠ v := fun h ↦ hv.2 (mem_singleton_iff.mpr h.symm)
      have hne : Sym.oneEquiv u ≠ Sym.oneEquiv v := fun h ↦ huv (Sym.oneEquiv.injective h)
      have hC : (unifOn (Set.univ : Set (Sym V 1)) 1).IsCircuit
          {Sym.oneEquiv u, Sym.oneEquiv v} :=
        unifOn_isCircuit_iff.mpr ⟨subset_univ _, by rw [Set.encard_pair hne]; rfl⟩
      have hsub : ({Sym.oneEquiv u, Sym.oneEquiv v} : Set (Sym V 1)) ⊆ symOn Y 1 := fun x hx ↦
        (mem_insert_iff.mp hx).elim (fun h ↦ h ▸ hs) fun h ↦ by
          rw [mem_singleton_iff.mp h]; intro w hw
          exact (mem_symSingleton.mp (symSingleton_eq_oneEquiv v ▸ hw)) ▸ hv.1
      exact mem_cyclicCore_iff.mpr ⟨{Sym.oneEquiv u, Sym.oneEquiv v}, hC, hsub,
        mem_insert (Sym.oneEquiv u) _⟩
  · have hDSQ := incidenceMatroid_dualSymQPower V k hk
    have hRRP := incidenceMatroid_rrp V k hk
    have hExt := ((hDSQ.dualMultilinearity).coCP (incidenceMatroid_ground V k hk)).extP
      (unifOn_ground Set.univ 1) (incidenceMatroid_ground V k hk)
    exact (thm_dual_k hk2 (unifOn_ground Set.univ 1) (incidenceMatroid_ground V k hk)
      hRRP hExt).2.1

end GenericIncidenceAndAugmented

section UniversalMatchingAndContraction

private def augMatchMap {V : Type*} [DecidableEq V] (a b c : V) : Sym V 3 ⊕ Unit → Sym V 4
  | Sum.inl β =>
      if β = b ::ₛ c ::ₛ c ::ₛ Sym.nil then b ::ₛ b ::ₛ c ::ₛ c ::ₛ Sym.nil else a ::ₛ β
  | Sum.inr () => a ::ₛ b ::ₛ c ::ₛ c ::ₛ Sym.nil

private lemma augMatchMap_mem_symOn {V : Type*} [DecidableEq V] {S : Set V} {a b c : V}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) :
    augMatchMap a b c (Sum.inr ()) ∈ symOn S 4 ∧
      ∀ β ∈ symOn S 3, augMatchMap a b c (Sum.inl β) ∈ symOn S 4 := by
  refine ⟨fun w hw ↦ ?_, fun β hβ w hw ↦ ?_⟩
  · simp only [augMatchMap, Sym.mem_cons, Sym.notMem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> assumption
  · dsimp only [augMatchMap] at hw
    split_ifs at hw
    · simp only [Sym.mem_cons, Sym.notMem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> assumption
    · rcases Sym.mem_cons.mp hw with rfl | hw'
      · exact ha
      · exact hβ w hw'

private lemma augMatchMap_mem_augmentedSupport {V : Type*} [DecidableEq V] {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    augMatchMap a b c (Sum.inr ()) ∈ augmentedSupport V (Sum.inr ()) ∧
      ∀ β : Sym V 3, augMatchMap a b c (Sum.inl β) ∈ augmentedSupport V (Sum.inl β) := by
  refine ⟨?_, fun β ↦ ?_⟩
  · rw [augmentedSupport_inr, mem_ofPred_eq]
    have hsub : ({a, b, c} : Set V) ⊆ suppSet (augMatchMap a b c (Sum.inr ())) := fun x hx ↦ by
      rw [mem_suppSet, augMatchMap]; rcases hx with rfl | rfl | rfl <;> simp
    have hle := Set.ncard_le_ncard hsub (suppSet_finite _)
    rwa [ncard_triple_eq_three hab hac hbc] at hle
  · rw [augmentedSupport_inl, mem_incidenceSupport, isSubword_def]; dsimp only [augMatchMap]
    split_ifs with hβ
    · rw [hβ]; simp only [Sym.coe_cons, Sym.coe_nil]; exact Multiset.le_cons_self _ _
    · simp only [Sym.coe_cons]; exact Multiset.le_cons_self _ _

private lemma augMatchMap_injective {V : Type*} [DecidableEq V] {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) : Injective (augMatchMap a b c) := by
  have hnot : ∀ (β : Sym V 3), (b ::ₛ b ::ₛ c ::ₛ c ::ₛ Sym.nil : Sym V 4) ≠ a ::ₛ β :=
    fun β heq ↦ by
      have ha_mem : a ∈ (b ::ₛ b ::ₛ c ::ₛ c ::ₛ Sym.nil : Sym V 4) :=
        heq ▸ Sym.mem_cons_self _ _
      simp only [Sym.mem_cons, Sym.notMem_nil, or_false] at ha_mem
      rcases ha_mem with rfl | rfl | rfl | rfl <;> first | exact hab rfl | exact hac rfl
  have hcons : ∀ {β₁ β₂ : Sym V 3}, (a ::ₛ β₁ : Sym V 4) = a ::ₛ β₂ → β₁ = β₂ := fun h ↦ by
    have hcoe := congrArg (fun s : Sym V 4 ↦ (s : Multiset V)) h
    simp only [Sym.coe_cons, Multiset.cons_inj_right] at hcoe; exact Sym.ext hcoe
  rintro (β₁ | ⟨⟩) (β₂ | ⟨⟩) heq
  · dsimp only [augMatchMap] at heq
    split_ifs at heq with h1 h2 h2
    · rw [h1, h2]
    · exact (hnot β₂ heq).elim
    · exact (hnot β₁ heq.symm).elim
    · exact congrArg Sum.inl (hcons heq)
  · dsimp only [augMatchMap] at heq; split_ifs at heq with h1
    · exact (hnot (b ::ₛ c ::ₛ c ::ₛ Sym.nil) heq).elim
    · exact (h1 (hcons heq)).elim
  · dsimp only [augMatchMap] at heq; split_ifs at heq with h2
    · exact (hnot (b ::ₛ c ::ₛ c ::ₛ Sym.nil) heq.symm).elim
    · exact (h2 (hcons heq.symm)).elim
  · rfl

private lemma augmentedIncidenceMatroid_le_rank_symOn (V : Type*) [Finite V] (S : Set V)
    {I : Set (Sym V 4)} (hIS : I ⊆ symOn S 4) (hInd : (augmentedIncidenceMatroid V).Indep I) :
    I.ncard ≤ (symOn S 3).ncard + 1 := by
  classical
  obtain ⟨g, hg, hmem⟩ := (augmentedIncidenceMatroid_indep_iff V).mp hInd
  let Tidx : Set (Sym V 3 ⊕ Unit) := Sum.inl '' symOn S 3 ∪ {Sum.inr ()}
  have hg_mem : ∀ x : I, g x ∈ Tidx := fun x ↦ by
    cases hgx : g x with
    | inr u => cases u; exact Or.inr rfl
    | inl β =>
      refine Or.inl ⟨β, fun w hw ↦ ?_, rfl⟩
      have hsub := hmem x; rw [hgx, augmentedSupport_inl, mem_incidenceSupport] at hsub
      exact hIS x.2 w (hsub.mem hw)
  let _ : Fintype I := (Set.toFinite I).fintype
  let _ : Fintype Tidx := (Set.toFinite Tidx).fintype
  have hle := Fintype.card_le_of_injective (fun x : I ↦ (⟨g x, hg_mem x⟩ : Tidx))
    fun _ _ hab ↦ hg (congrArg Subtype.val hab)
  have hdisj : Disjoint (Sum.inl '' symOn S 3) ({Sum.inr ()} : Set (Sym V 3 ⊕ Unit)) := by
    rw [Set.disjoint_left]; rintro _ ⟨_, _, rfl⟩ h; cases h
  have hT_ncard : Tidx.ncard = (symOn S 3).ncard + 1 := by
    rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.finite_singleton _),
      Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_singleton]
  rwa [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq, Nat.card_coe_set_eq, hT_ncard] at hle

private lemma augmentedIncidenceMatroid_exists_isBasis_symOn (V : Type*) [Finite V] {S : Set V}
    (hS : 3 ≤ S.ncard) :
    ∃ B : Set (Sym V 4), ∃ Tidx : Set (Sym V 3 ⊕ Unit), ∃ e : B ≃ Tidx,
      Tidx = Sum.inl '' symOn S 3 ∪ {Sum.inr ()} ∧
      B ⊆ symOn S 4 ∧ B.ncard = (symOn S 3).ncard + 1 ∧
      (augmentedIncidenceMatroid V).IsBasis B (symOn S 4) ∧
      (∀ b : B, b.1 ∈ augmentedSupport V (e b).1) := by
  classical
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := exists_three_distinct_mem hS
  let Tidx : Set (Sym V 3 ⊕ Unit) := Sum.inl '' symOn S 3 ∪ {Sum.inr ()}
  let f := augMatchMap a b c
  have hf_inj : Injective f := augMatchMap_injective hab hac
  have hmem_S := augMatchMap_mem_symOn ha hb hc
  have hmem_sup := augMatchMap_mem_augmentedSupport hab hac hbc
  let B : Set (Sym V 4) := f '' Tidx
  have hBT : B ⊆ symOn S 4 := by
    rintro _ ⟨x, (⟨β, hβ, rfl⟩ | hx), rfl⟩
    · exact hmem_S.2 β hβ
    · rw [mem_singleton_iff.mp hx]; exact hmem_S.1
  let e₀ : Tidx ≃ B := Equiv.Set.image f Tidx hf_inj
  let e : B ≃ Tidx := e₀.symm
  have he_mem : ∀ y : B, y.1 ∈ augmentedSupport V (e y).1 := fun y ↦ by
    have hfy : f (e y).1 = y.1 := congrArg Subtype.val (e₀.apply_symm_apply y)
    rw [← hfy]
    rcases (e y).1 with β | ⟨⟩
    · exact hmem_sup.2 β
    · exact hmem_sup.1
  have hB_ind : (augmentedIncidenceMatroid V).Indep B :=
    (augmentedIncidenceMatroid_indep_iff V).mpr
      ⟨fun y ↦ (e y).1, Subtype.val_injective.comp e.injective, he_mem⟩
  have hdisj : Disjoint (Sum.inl '' symOn S 3) ({Sum.inr ()} : Set (Sym V 3 ⊕ Unit)) := by
    rw [Set.disjoint_left]; rintro _ ⟨_, _, rfl⟩ h; cases h
  have hB_card : B.ncard = (symOn S 3).ncard + 1 := by
    rw [Set.ncard_image_of_injective _ hf_inj,
      Set.ncard_union_eq hdisj (Set.toFinite _) (Set.finite_singleton _),
      Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_singleton]
  have hB_basis : (augmentedIncidenceMatroid V).IsBasis B (symOn S 4) := by
    refine hB_ind.isBasis_of_forall_insert hBT fun x ⟨hxS, hxB⟩ ↦ ?_
    rw [dep_iff, augmentedIncidenceMatroid_ground]; refine ⟨fun hins ↦ ?_, subset_univ _⟩
    have hle := augmentedIncidenceMatroid_le_rank_symOn V S (insert_subset hxS hBT) hins
    rw [Set.ncard_insert_of_notMem hxB (Set.toFinite B), hB_card] at hle; omega
  exact ⟨B, Tidx, e, rfl, hBT, hB_card, hB_basis, he_mem⟩

/-- Restricted rank of `augmentedIncidenceMatroid V` on `symOn S 4` whenever `3 ≤ S.ncard`. -/
theorem augmentedIncidenceMatroid_restrict_rank (V : Type*) [Finite V] {S : Set V}
    (hS : 3 ≤ S.ncard) :
    ((augmentedIncidenceMatroid V) ↾ symOn S 4).rank = (symOn S 3).ncard + 1 := by
  obtain ⟨B, _, _, _, _, hB_card, hB_basis, -⟩ :=
    augmentedIncidenceMatroid_exists_isBasis_symOn V hS
  have hB_base : ((augmentedIncidenceMatroid V) ↾ symOn S 4).IsBase B :=
    (isBase_restrict_iff (by rw [augmentedIncidenceMatroid_ground]; exact subset_univ _)).mpr
      hB_basis
  rw [← hB_base.ncard_eq_rank, hB_card]

/-- Global rank of `augmentedIncidenceMatroid V` when `3 ≤ Nat.card V` (`= Nat.card (Sym V 3) + 1`).
-/
theorem augmentedIncidenceMatroid_rank (V : Type*) [Finite V] (hV : 3 ≤ Nat.card V) :
    (augmentedIncidenceMatroid V).rank = Nat.card (Sym V 3) + 1 := by
  have hS : 3 ≤ (Set.univ : Set V).ncard := by rwa [Set.ncard_univ]
  have h := augmentedIncidenceMatroid_restrict_rank V hS
  rwa [symOn_univ, ← augmentedIncidenceMatroid_ground V, restrict_ground_eq_self,
    symOn_univ, Set.ncard_univ] at h

private lemma incidenceMatroid_exists_isBasis_symOn (V : Type*) [Finite V] {k : ℕ} (hk : 1 ≤ k)
    {S : Set V} (hS : S.Nonempty) :
    ∃ B : Set (Sym V k), ∃ e : B ≃ (symOn S (k - 1)),
      B ⊆ symOn S k ∧ B.ncard = (symOn S (k - 1)).ncard ∧
      (incidenceMatroid V k hk).IsBasis B (symOn S k) ∧
      (∀ b : B, b.1 ∈ incidenceSupport V k hk (e b).1) := by
  classical
  obtain ⟨a, ha⟩ := hS
  let f : Sym V (k - 1) → Sym V k := fun β ↦ symPrepend hk β a
  have hf_inj : Injective f := fun β₁ β₂ h ↦
    Sym.ext (by simpa only [f, ← Sym.coe_inj, coe_symPrepend, Multiset.cons_inj_right] using h)
  let B : Set (Sym V k) := f '' symOn S (k - 1)
  have hBS : B ⊆ symOn S k := by
    rintro _ ⟨β, hβ, rfl⟩ w hw
    exact ((mem_symPrepend hk).mp hw).elim (fun h ↦ h ▸ ha) (hβ w)
  let e₀ : symOn S (k - 1) ≃ B := Equiv.Set.image f (symOn S (k - 1)) hf_inj
  let e : B ≃ symOn S (k - 1) := e₀.symm
  have he_mem : ∀ y : B, y.1 ∈ incidenceSupport V k hk (e y).1 := fun y ↦ by
    rw [← congrArg Subtype.val (e₀.apply_symm_apply y), mem_incidenceSupport]
    exact isSubword_symPrepend_left hk _ a
  have hB_ind : (incidenceMatroid V k hk).Indep B :=
    (incidenceMatroid_indep_iff V k hk).mpr
      ⟨fun y ↦ (e y).1, Subtype.val_injective.comp e.injective, he_mem⟩
  have hB_card : B.ncard = (symOn S (k - 1)).ncard := Set.ncard_image_of_injective _ hf_inj
  have hle_rk : ∀ {I : Set (Sym V k)}, I ⊆ symOn S k → (incidenceMatroid V k hk).Indep I →
      I.ncard ≤ (symOn S (k - 1)).ncard := fun {I} hIS hInd ↦ by
    obtain ⟨g, hg, hmem⟩ := (incidenceMatroid_indep_iff V k hk).mp hInd
    let _ : Fintype I := (Set.toFinite I).fintype
    let _ : Fintype (symOn S (k - 1)) := (Set.toFinite (symOn S (k - 1))).fintype
    have hle := Fintype.card_le_of_injective
      (fun x : I ↦ (⟨g x, fun w hw ↦
        hIS x.2 w ((mem_incidenceSupport hk _ _ |>.mp (hmem x)).mem hw)⟩ : symOn S (k - 1)))
      fun _ _ hx ↦ hg (congrArg Subtype.val hx)
    rwa [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hle
  have hB_basis : (incidenceMatroid V k hk).IsBasis B (symOn S k) := by
    refine hB_ind.isBasis_of_forall_insert hBS fun x ⟨hxS, hxB⟩ ↦ ?_
    rw [dep_iff, incidenceMatroid_ground]; refine ⟨fun hins ↦ ?_, subset_univ _⟩
    have hle := hle_rk (insert_subset hxS hBS) hins
    rw [Set.ncard_insert_of_notMem hxB (Set.toFinite B), hB_card] at hle; omega
  exact ⟨B, e, hBS, hB_card, hB_basis, he_mem⟩

/-- Restricted rank of `incidenceMatroid V k hk` on `symOn S k` whenever `S.Nonempty`. -/
theorem incidenceMatroid_restrict_rank (V : Type*) [Finite V] {k : ℕ} (hk : 1 ≤ k)
    {S : Set V} (hS : S.Nonempty) :
    ((incidenceMatroid V k hk) ↾ symOn S k).rank = (symOn S (k - 1)).ncard := by
  obtain ⟨B, _, _, hB_card, hB_basis, -⟩ := incidenceMatroid_exists_isBasis_symOn V hk hS
  have hB_base : ((incidenceMatroid V k hk) ↾ symOn S k).IsBase B :=
    (isBase_restrict_iff (by rw [incidenceMatroid_ground]; exact subset_univ _)).mpr hB_basis
  rw [← hB_base.ncard_eq_rank, hB_card]

private lemma isPartialTransversal_union_iff_compl {ι α : Type*} [Finite ι]
    {A : ι → Set α} {Sidx : Set ι} {B J : Set α}
    (e : B ≃ Sidx) (hB_mem : ∀ b : B, b.1 ∈ A (e b).1)
    (hB_only : ∀ b ∈ B, ∀ i, b ∈ A i → i ∈ Sidx) (hdisj : Disjoint J B) :
    Matroid.IsPartialTransversal A (J ∪ B) ↔
      ∃ g : J → ↑(Sidxᶜ : Set ι), Injective g ∧ ∀ x : J, x.1 ∈ A (g x).1 := by
  classical
  constructor
  · rintro ⟨g, hg, hmem⟩
    let gB : B → Sidx := fun b ↦
      ⟨g ⟨b.1, Or.inr b.2⟩, hB_only b.1 b.2 _ (hmem ⟨b.1, Or.inr b.2⟩)⟩
    let _ : Fintype Sidx := (Set.toFinite Sidx).fintype
    have _ : Finite B := Finite.of_equiv Sidx e.symm
    let _ : Fintype B := Fintype.ofFinite B
    have hgB_surj : Surjective gB := ((Fintype.bijective_iff_injective_and_card gB).mpr
      ⟨fun _ _ h ↦ Subtype.ext (Subtype.mk.inj (hg (Subtype.mk.inj h))), Fintype.card_congr e⟩).2
    have hx_not : ∀ x : J, g ⟨x.1, Or.inl x.2⟩ ∉ Sidx := fun x hxS ↦ by
      obtain ⟨b, hb⟩ := hgB_surj ⟨g ⟨x.1, Or.inl x.2⟩, hxS⟩
      exact hdisj.notMem_of_mem_left x.2 ((Subtype.mk.inj (hg (Subtype.mk.inj hb))) ▸ b.2)
    exact ⟨fun x ↦ ⟨g ⟨x.1, Or.inl x.2⟩, hx_not x⟩,
      fun _ _ h ↦ Subtype.ext (Subtype.mk.inj (hg (Subtype.mk.inj h))),
      fun x ↦ hmem ⟨x.1, Or.inl x.2⟩⟩
  · rintro ⟨g, hg, hmem⟩
    let φ : ↑(J ∪ B) → ι := fun y ↦
      if hy : y.1 ∈ J then (g ⟨y.1, hy⟩).1 else (e ⟨y.1, y.2.resolve_left hy⟩).1
    refine ⟨φ, fun y₁ y₂ heq ↦ Subtype.ext ?_, fun y ↦ ?_⟩
    · dsimp only [φ] at heq
      split_ifs at heq with h1 h2 h2
      · exact Subtype.mk.inj (hg (Subtype.ext heq))
      · exact ((g ⟨y₁.1, h1⟩).2 (heq ▸ (e ⟨y₂.1, y₂.2.resolve_left h2⟩).2)).elim
      · exact ((g ⟨y₂.1, h2⟩).2 (heq.symm ▸ (e ⟨y₁.1, y₁.2.resolve_left h1⟩).2)).elim
      · exact Subtype.mk.inj (e.injective (Subtype.ext heq))
    · dsimp only [φ]; split_ifs with hy
      · exact hmem ⟨y.1, hy⟩
      · exact hB_mem ⟨y.1, y.2.resolve_left hy⟩

/-- Contraction equality on complements of `symOn X 4` (`3 ≤ X.ncard`): contracting `symOn X 4`
from `augmentedIncidenceMatroid V` produces the same matroid as contracting `symOn X 4` from
`incidenceMatroid V 4 _`. -/
theorem augmentedIncidenceMatroid_contract_symOn_eq (V : Type*) [Finite V] {X : Set V}
    (hX : 3 ≤ X.ncard) :
    augmentedIncidenceMatroid V ／ symOn X 4 =
      incidenceMatroid V 4 (by omega) ／ symOn X 4 := by
  classical
  have hXne : X.Nonempty := (Set.ncard_pos (Set.toFinite X)).mp (by omega)
  obtain ⟨B, Tidx, e, hTidx, hBX, _, hBasis, he_mem⟩ :=
    augmentedIncidenceMatroid_exists_isBasis_symOn V hX
  obtain ⟨B', e', hB'X, _, hBasis', he'_mem⟩ :=
    incidenceMatroid_exists_isBasis_symOn V (by omega : 1 ≤ 4) hXne
  refine ext_indep (by simp) fun J hJ ↦ ?_
  rw [contract_ground, augmentedIncidenceMatroid_ground] at hJ
  have hdisj_X : Disjoint (symOn X 4) J :=
    Set.disjoint_left.mpr fun _ hx hmem ↦ (hJ hmem).2 hx
  rw [hBasis.contract_indep_iff, hBasis'.contract_indep_iff, and_iff_left hdisj_X,
    and_iff_left hdisj_X, augmentedIncidenceMatroid_indep_iff, incidenceMatroid_indep_iff]
  have hB_only : ∀ b ∈ B, ∀ i, b ∈ augmentedSupport V i → i ∈ Tidx := fun b hb i hbi ↦ by
    rw [hTidx]; cases i with
    | inr u => cases u; exact Or.inr rfl
    | inl β =>
      refine Or.inl ⟨β, fun w hw ↦ ?_, rfl⟩
      rw [augmentedSupport_inl, mem_incidenceSupport] at hbi; exact (hBX hb) w (hbi.mem hw)
  have hB'_only : ∀ b ∈ B', ∀ β, b ∈ incidenceSupport V 4 (by omega) β → β ∈ symOn X 3 :=
    fun b hb β hbi w hw ↦ (hB'X hb) w ((mem_incidenceSupport (by omega) β b |>.mp hbi).mem hw)
  rw [isPartialTransversal_union_iff_compl e he_mem hB_only (hdisj_X.symm.mono_right hBX),
    isPartialTransversal_union_iff_compl e' he'_mem hB'_only (hdisj_X.symm.mono_right hB'X)]
  constructor
  · rintro ⟨g, hg, hmem⟩
    have hg_inl : ∀ x : J, ∃ β : Sym V 3, (g x).1 = Sum.inl β ∧ β ∉ symOn X 3 := fun x ↦ by
      obtain ⟨z, hz⟩ := g x
      rw [mem_compl_iff, hTidx] at hz
      rcases z with β | ⟨⟩
      · exact ⟨β, rfl, fun hβ ↦ hz (Or.inl ⟨β, hβ, rfl⟩)⟩
      · exact (hz (Or.inr rfl)).elim
    refine ⟨fun x ↦ ⟨(hg_inl x).choose, (hg_inl x).choose_spec.2⟩, fun x₁ x₂ heq ↦ ?_,
      fun x ↦ ?_⟩
    · have hch : (hg_inl x₁).choose = (hg_inl x₂).choose := Subtype.mk.inj heq
      apply hg; apply Subtype.ext
      rw [(hg_inl x₁).choose_spec.1, (hg_inl x₂).choose_spec.1, hch]
    · have hx := hmem x; rw [(hg_inl x).choose_spec.1, augmentedSupport_inl] at hx; exact hx
  · rintro ⟨g, hg, hmem⟩
    refine ⟨fun x ↦ ⟨Sum.inl (g x).1, fun h ↦ ?_⟩, fun _ _ heq ↦ ?_, fun x ↦ ?_⟩
    · rw [hTidx] at h
      rcases h with ⟨β, hβ, hEq⟩ | hEq
      · exact (g x).2 (Sum.inl.inj hEq ▸ hβ)
      · exact Sum.inl_ne_inr hEq
    · exact hg (Subtype.ext (Sum.inl.inj (Subtype.mk.inj heq)))
    · rw [augmentedSupport_inl]; exact hmem x

end UniversalMatchingAndContraction

section ClaimsAndMainCounterexample

/-- Claim `claim:counter1`: for distinct `u, v : V`, the restrictions of
`augmentedIncidenceMatroid V` and `incidenceMatroid V 4 _` to `symOn {u, v} 4` coincide,
and `symOn {u, v} 4` is cyclic in `augmentedIncidenceMatroid V`. -/
theorem claim_counter1 (V : Type*) [Finite V] {u v : V} (huv : u ≠ v) :
    (augmentedIncidenceMatroid V) ↾ symOn {u, v} 4 =
      (incidenceMatroid V 4 (by omega)) ↾ symOn {u, v} 4 ∧
    (augmentedIncidenceMatroid V).IsCyclic (symOn {u, v} 4) := by
  have heq : (augmentedIncidenceMatroid V) ↾ symOn {u, v} 4 =
      (incidenceMatroid V 4 (by omega)) ↾ symOn {u, v} 4 := by
    refine ext_indep rfl fun I hI ↦ ?_
    rw [restrict_ground_eq] at hI
    rw [restrict_indep_iff, restrict_indep_iff, and_iff_left hI, and_iff_left hI,
      augmentedIncidenceMatroid_indep_iff, incidenceMatroid_indep_iff]
    constructor
    · rintro ⟨g, hg, hmem⟩
      have hg_inl : ∀ x : I, ∃ β : Sym V 3, g x = Sum.inl β := fun x ↦ by
        cases hgx : g x with
        | inl β => exact ⟨β, rfl⟩
        | inr u₀ =>
          exfalso
          have hx_supp : 3 ≤ (suppSet x.1).ncard := by
            have := hmem x; rwa [hgx, augmentedSupport_inr, mem_ofPred_eq] at this
          have hle := Set.ncard_le_ncard
            (show suppSet x.1 ⊆ ({u, v} : Set V) from fun w hw ↦ hI x.2 w hw)
            ((Set.finite_singleton v).insert u)
          rw [Set.ncard_pair huv] at hle; omega
      refine ⟨fun x ↦ (hg_inl x).choose, fun x₁ x₂ h ↦ ?_, fun x ↦ ?_⟩
      · have h' : (hg_inl x₁).choose = (hg_inl x₂).choose := h
        apply hg; rw [(hg_inl x₁).choose_spec, (hg_inl x₂).choose_spec, h']
      · have hx := hmem x; rw [(hg_inl x).choose_spec, augmentedSupport_inl] at hx; exact hx
    · rintro ⟨g, hg, hmem⟩; exact ⟨Sum.inl ∘ g, Sum.inl_injective.comp hg, fun x ↦ hmem x⟩
  refine ⟨heq, ?_⟩
  have hM_cyc : (unifOn (Set.univ : Set V) 1).IsCyclic {u, v} :=
    (unifOn_one_isCyclic_iff V).mpr (Or.inr (by rw [Set.ncard_pair huv]))
  exact isCyclic_of_restrict_eq (by simp) (by simp) heq.symm
    (incidenceMatroid_cycP V 4 (by omega) {u, v} hM_cyc)

private lemma three_elem_symOn_split {V : Type*} {u v w : V}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    let S : Set V := {u, v, w}
    let T : Set (Sym V 4) := symOn {u, v} 4 ∪ symOn {u, w} 4 ∪ symOn {v, w} 4
    let q₁ : Sym V 4 := u ::ₛ u ::ₛ v ::ₛ w ::ₛ Sym.nil
    let q₂ : Sym V 4 := u ::ₛ v ::ₛ v ::ₛ w ::ₛ Sym.nil
    let q₃ : Sym V 4 := u ::ₛ v ::ₛ w ::ₛ w ::ₛ Sym.nil
    let Q : Set (Sym V 4) := {q₁, q₂, q₃}
    T ∪ Q = symOn S 4 ∧ Disjoint T Q ∧ q₁ ≠ q₂ ∧ q₁ ≠ q₃ ∧ q₂ ≠ q₃ := by
  classical
  dsimp only
  set S : Set V := {u, v, w}
  set T : Set (Sym V 4) := symOn {u, v} 4 ∪ symOn {u, w} 4 ∪ symOn {v, w} 4
  set q₁ : Sym V 4 := u ::ₛ u ::ₛ v ::ₛ w ::ₛ Sym.nil
  set q₂ : Sym V 4 := u ::ₛ v ::ₛ v ::ₛ w ::ₛ Sym.nil
  set q₃ : Sym V 4 := u ::ₛ v ::ₛ w ::ₛ w ::ₛ Sym.nil
  set Q : Set (Sym V 4) := {q₁, q₂, q₃}
  have hTS : T ⊆ symOn S 4 := union_subset
    (union_subset (symOn_mono (fun x hx ↦ by rcases hx with rfl | rfl <;> simp [S]) 4)
      (symOn_mono (fun x hx ↦ by rcases hx with rfl | rfl <;> simp [S]) 4))
    (symOn_mono (fun x hx ↦ by rcases hx with rfl | rfl <;> simp [S]) 4)
  have hQS : Q ⊆ symOn S 4 := fun α hα x hx ↦ by
    rcases hα with rfl | rfl | rfl <;>
      · simp only [q₁, q₂, q₃, Sym.mem_cons, Sym.notMem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> simp [S]
  have hTQ_eq : T ∪ Q = symOn S 4 := by
    refine Subset.antisymm (union_subset hTS hQS) fun α hα ↦ ?_
    by_cases hu : u ∈ α
    · by_cases hv : v ∈ α
      · by_cases hw : w ∈ α
        · right
          obtain ⟨t₁, ht₁⟩ := Sym.exists_cons_of_mem hu
          have hv1 : v ∈ t₁ := (Sym.mem_cons.mp (ht₁ ▸ hv)).resolve_left huv.symm
          obtain ⟨t₂, ht₂⟩ := Sym.exists_cons_of_mem hv1
          have hw2 : w ∈ t₂ := (Sym.mem_cons.mp (ht₂ ▸
            (Sym.mem_cons.mp (ht₁ ▸ hw)).resolve_left huw.symm)).resolve_left hvw.symm
          obtain ⟨t₃, ht₃⟩ := Sym.exists_cons_of_mem hw2
          obtain ⟨x, z, hz⟩ := Sym.exists_eq_cons_of_succ t₃
          rw [Sym.eq_nil_of_card_zero z] at hz
          have hα_eq : α = u ::ₛ v ::ₛ w ::ₛ x ::ₛ Sym.nil := by rw [ht₁, ht₂, ht₃, hz]
          have hxS : x ∈ S := hα x (by rw [hα_eq]; simp)
          rcases mem_insert_iff.mp hxS with hxu | hxv
          · left; rw [hα_eq, hxu]
            exact Sym.ext (Multiset.ext.mpr fun a ↦ by
              simp only [q₁, Sym.coe_cons, Sym.coe_nil, Multiset.count_cons]; split_ifs <;> omega)
          · rcases mem_insert_iff.mp hxv with hxv' | hxw'
            · right; left; rw [hα_eq, hxv']
              exact Sym.ext (Multiset.ext.mpr fun a ↦ by
                simp only [q₂, Sym.coe_cons, Sym.coe_nil, Multiset.count_cons]; split_ifs <;> omega)
            · right; right; rw [hα_eq, mem_singleton_iff.mp hxw']; exact rfl
        · left; left; left; intro z hz; rcases hα z hz with rfl | rfl | rfl <;> simp_all
      · left; left; right; intro z hz; rcases hα z hz with rfl | rfl | rfl <;> simp_all
    · left; right; intro z hz; rcases hα z hz with rfl | rfl | rfl <;> simp_all
  have hdisj : Disjoint T Q := by
    rw [Set.disjoint_left]; intro α hαT hαQ
    have hQ : u ∈ α ∧ v ∈ α ∧ w ∈ α := by rcases hαQ with rfl | rfl | rfl <;> simp [q₁, q₂, q₃]
    rcases hαT with (huv4 | huw4) | hvw4
    · rcases huv4 w hQ.2.2 with rfl | h <;> first | exact huw.symm rfl | exact hvw.symm h
    · rcases huw4 v hQ.2.1 with rfl | h <;> first | exact huv.symm rfl | exact hvw h
    · rcases hvw4 u hQ.1 with rfl | h <;> first | exact huv rfl | exact huw h
  have h12 : q₁ ≠ q₂ := fun heq ↦ by
    have hc := congrArg (fun s : Sym V 4 ↦ Multiset.count u (s : Multiset V)) heq
    simp [q₁, q₂, Sym.coe_cons, Sym.coe_nil, huv, huw] at hc
  have h13 : q₁ ≠ q₃ := fun heq ↦ by
    have hc := congrArg (fun s : Sym V 4 ↦ Multiset.count u (s : Multiset V)) heq
    simp [q₁, q₃, Sym.coe_cons, Sym.coe_nil, huv, huw] at hc
  have h23 : q₂ ≠ q₃ := fun heq ↦ by
    have hc := congrArg (fun s : Sym V 4 ↦ Multiset.count v (s : Multiset V)) heq
    simp [q₂, q₃, Sym.coe_cons, Sym.coe_nil, huv.symm, hvw] at hc
  exact ⟨hTQ_eq, hdisj, h12, h13, h23⟩

private lemma three_elem_block_basis {V : Type*} [Finite V] {u v w : V}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    let S : Set V := {u, v, w}
    let T : Set (Sym V 4) := symOn {u, v} 4 ∪ symOn {u, w} 4 ∪ symOn {v, w} 4
    let β₀ : Sym V 3 := u ::ₛ v ::ₛ w ::ₛ Sym.nil
    let AS : Set (Sym V 3) := symOn S 3 \ {β₀}
    ∃ BT : Set (Sym V 4), ∃ eT : BT ≃ AS,
      BT ⊆ T ∧ BT.ncard = 9 ∧ (∀ b : BT, IsSubword (eT b).1 b.1) ∧
      ((augmentedIncidenceMatroid V) ↾ symOn S 4).IsBasis BT T ∧
      ((incidenceMatroid V 4 (by omega)) ↾ symOn S 4).IsBasis BT T := by
  classical
  dsimp only
  set S : Set V := {u, v, w}
  set T : Set (Sym V 4) := symOn {u, v} 4 ∪ symOn {u, w} 4 ∪ symOn {v, w} 4
  set β₀ : Sym V 3 := u ::ₛ v ::ₛ w ::ₛ Sym.nil
  set AS : Set (Sym V 3) := symOn S 3 \ {β₀}
  have hsym3_card : (symOn S 3).ncard = 10 := by
    rw [ncard_symOn, ncard_triple_eq_three huv huw hvw]; decide
  have hβ₀_mem : β₀ ∈ symOn S 3 := fun x hx ↦ by
    simp only [β₀, Sym.mem_cons, Sym.notMem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simp [S]
  have hAS_card : AS.ncard = 9 := by
    have hstep := Set.ncard_sdiff_singleton_add_one hβ₀_mem (Set.toFinite (symOn S 3))
    change (symOn S 3 \ {β₀}).ncard = 9; omega
  have h_uvw_eq : ∀ β ∈ symOn S 3, u ∈ β → v ∈ β → w ∈ β → β = β₀ := fun β _ hu hv hw ↦ by
    obtain ⟨t₁, ht₁⟩ := Sym.exists_cons_of_mem hu
    obtain ⟨t₂, ht₂⟩ := Sym.exists_cons_of_mem ((Sym.mem_cons.mp (ht₁ ▸ hv)).resolve_left huv.symm)
    have hw2 : w ∈ t₂ := (Sym.mem_cons.mp (ht₂ ▸
      (Sym.mem_cons.mp (ht₁ ▸ hw)).resolve_left huw.symm)).resolve_left hvw.symm
    obtain ⟨t₃, ht₃⟩ := Sym.exists_cons_of_mem hw2
    rw [Sym.eq_nil_of_card_zero t₃] at ht₃; rw [ht₁, ht₂, ht₃]
  let gT : Sym V 3 → Sym V 4 := fun β ↦
    if u ∈ β then (if v ∈ β then v ::ₛ β else u ::ₛ β) else v ::ₛ β
  have hgT_sub : ∀ β : Sym V 3, IsSubword β (gT β) := fun β ↦ by
    rw [isSubword_def]; dsimp only [gT]
    split_ifs <;> simp only [Sym.coe_cons] <;> exact Multiset.le_cons_self _ _
  have hgT_u : ∀ β, u ∈ gT β ↔ u ∈ β := fun β ↦ by
    by_cases hu : u ∈ β <;> by_cases hv : v ∈ β <;> simp [gT, hu, hv, huv, Sym.mem_cons]
  have hgT_v : ∀ β, v ∈ gT β ↔ (u ∉ β ∨ v ∈ β) := fun β ↦ by
    by_cases hu : u ∈ β <;> by_cases hv : v ∈ β <;> simp [gT, hu, hv, huv.symm, Sym.mem_cons]
  have hgT_T : ∀ β ∈ AS, gT β ∈ T := fun β ⟨hβS, hβne⟩ ↦ by
    by_cases hu : u ∈ β
    · by_cases hv : v ∈ β
      · have hw : w ∉ β := fun hw' ↦ hβne (h_uvw_eq β hβS hu hv hw')
        have hEq : gT β = v ::ₛ β := by simp [gT, hu, hv]
        rw [hEq]; left; left; intro z hz
        rcases Sym.mem_cons.mp hz with rfl | hzβ
        · exact Or.inr rfl
        · rcases hβS z hzβ with rfl | rfl | rfl <;> simp_all
      · have hEq : gT β = u ::ₛ β := by simp [gT, hu, hv]
        rw [hEq]; left; right; intro z hz
        rcases Sym.mem_cons.mp hz with rfl | hzβ
        · exact Or.inl rfl
        · rcases hβS z hzβ with rfl | rfl | rfl <;> simp_all
    · have hEq : gT β = v ::ₛ β := by simp [gT, hu]
      rw [hEq]; right; intro z hz
      rcases Sym.mem_cons.mp hz with rfl | hzβ
      · exact Or.inl rfl
      · rcases hβS z hzβ with rfl | rfl | rfl <;> simp_all
  have hgT_inj : AS.InjOn gT := fun β₁ _ β₂ _ heq ↦ by
    have hu_iff : u ∈ β₁ ↔ u ∈ β₂ := by rw [← hgT_u β₁, ← hgT_u β₂, heq]
    have hv_iff : (u ∉ β₁ ∨ v ∈ β₁) ↔ (u ∉ β₂ ∨ v ∈ β₂) := by
      rw [← hgT_v β₁, ← hgT_v β₂, heq]
    by_cases hu1 : u ∈ β₁
    · have hu2 : u ∈ β₂ := hu_iff.mp hu1
      by_cases hv1 : v ∈ β₁
      · have hv2 : v ∈ β₂ := (hv_iff.mp (Or.inr hv1)).resolve_left (not_not_intro hu2)
        simp only [gT, hu1, hv1, hu2, hv2, ↓reduceIte] at heq
        exact Sym.ext (by simpa [← Sym.coe_inj, Sym.coe_cons] using heq)
      · have hv2 : v ∉ β₂ := fun h ↦ hv1 ((hv_iff.mpr (Or.inr h)).resolve_left (not_not_intro hu1))
        simp only [gT, hu1, hv1, hu2, hv2, ↓reduceIte] at heq
        exact Sym.ext (by simpa [← Sym.coe_inj, Sym.coe_cons] using heq)
    · have hu2 : u ∉ β₂ := fun h ↦ hu1 (hu_iff.mpr h)
      simp only [gT, hu1, hu2, ↓reduceIte] at heq
      exact Sym.ext (by simpa [← Sym.coe_inj, Sym.coe_cons] using heq)
  let BT : Set (Sym V 4) := gT '' AS
  let e₀ : AS ≃ BT := Equiv.Set.imageOfInjOn gT AS hgT_inj
  let eT : BT ≃ AS := e₀.symm
  have heT_sub : ∀ b : BT, IsSubword (eT b).1 b.1 := fun b ↦ by
    rw [← congrArg Subtype.val (e₀.apply_symm_apply b)]; exact hgT_sub _
  have hBT_sub : BT ⊆ T := by rintro _ ⟨β, hβ, rfl⟩; exact hgT_T β hβ
  have hBT_card : BT.ncard = 9 := by
    rw [← Nat.card_coe_set_eq BT, Nat.card_congr eT, Nat.card_coe_set_eq, hAS_card]
  have hTS : T ⊆ symOn S 4 := (three_elem_symOn_split huv huw hvw).1 ▸ subset_union_left
  have hBT_S : BT ⊆ symOn S 4 := hBT_sub.trans hTS
  have hBT_indN : (incidenceMatroid V 4 (by omega)).Indep BT :=
    (incidenceMatroid_indep_iff V 4 (by omega)).mpr
      ⟨fun b ↦ (eT b).1, Subtype.val_injective.comp eT.injective,
        fun b ↦ (mem_incidenceSupport (by omega) _ _).mpr (heT_sub b)⟩
  have hBT_indN' : (augmentedIncidenceMatroid V).Indep BT :=
    (augmentedIncidenceMatroid_indep_iff V).mpr
      ⟨fun b ↦ Sum.inl (eT b).1, Sum.inl_injective.comp (Subtype.val_injective.comp eT.injective),
        fun b ↦ (mem_incidenceSupport (by omega) _ _).mpr (heT_sub b)⟩
  have hle_T : ∀ {I : Set (Sym V 4)}, I ⊆ T → (augmentedIncidenceMatroid V).Indep I →
      I.ncard ≤ 9 := fun {I} hIT hInd ↦ by
    obtain ⟨g, hg, hmem⟩ := (augmentedIncidenceMatroid_indep_iff V).mp hInd
    have h_not_inr : ∀ x : I, g x ≠ Sum.inr () := fun x hgx ↦ by
      have hx_supp : 3 ≤ (suppSet x.1).ncard := by
        have := hmem x; rwa [hgx, augmentedSupport_inr, mem_ofPred_eq] at this
      rcases hIT x.2 with (huv4 | huw4) | hvw4
      · have hle := Set.ncard_le_ncard (fun z hz ↦ huv4 z ((mem_suppSet).mp hz))
          ((Set.finite_singleton v).insert u); rw [Set.ncard_pair huv] at hle; omega
      · have hle := Set.ncard_le_ncard (fun z hz ↦ huw4 z ((mem_suppSet).mp hz))
          ((Set.finite_singleton w).insert u); rw [Set.ncard_pair huw] at hle; omega
      · have hle := Set.ncard_le_ncard (fun z hz ↦ hvw4 z ((mem_suppSet).mp hz))
          ((Set.finite_singleton w).insert v); rw [Set.ncard_pair hvw] at hle; omega
    have hg_inl : ∀ x : I, ∃ β ∈ AS, g x = Sum.inl β := fun x ↦ by
      cases hgx : g x with
      | inr u₀ => cases u₀; exact (h_not_inr x hgx).elim
      | inl β =>
        have hsubw : IsSubword β x.1 := by
          have := hmem x; rwa [hgx, augmentedSupport_inl, mem_incidenceSupport] at this
        refine ⟨β, ⟨fun z hz ↦ hTS (hIT x.2) z (hsubw.mem hz), fun hβ₀ ↦ ?_⟩, rfl⟩
        have hu_x : u ∈ x.1 := hsubw.mem (hβ₀ ▸ by simp [β₀])
        have hv_x : v ∈ x.1 := hsubw.mem (hβ₀ ▸ by simp [β₀])
        have hw_x : w ∈ x.1 := hsubw.mem (hβ₀ ▸ by simp [β₀])
        rcases hIT x.2 with (huv4 | huw4) | hvw4
        · rcases huv4 w hw_x with rfl | h <;> first | exact huw.symm rfl | exact hvw.symm h
        · rcases huw4 v hv_x with rfl | h <;> first | exact huv.symm rfl | exact hvw h
        · rcases hvw4 u hu_x with rfl | h <;> first | exact huv rfl | exact huw h
    let _ : Fintype I := (Set.toFinite I).fintype
    let _ : Fintype AS := (Set.toFinite AS).fintype
    have hle := Fintype.card_le_of_injective
      (fun x : I ↦ (⟨(hg_inl x).choose, (hg_inl x).choose_spec.1⟩ : AS))
      fun x₁ x₂ heq ↦ hg (by rw [(hg_inl x₁).choose_spec.2,
        (hg_inl x₂).choose_spec.2, Subtype.mk.inj heq])
    rwa [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq, Nat.card_coe_set_eq, hAS_card] at hle
  have hBasisN' : ((augmentedIncidenceMatroid V) ↾ symOn S 4).IsBasis BT T := by
    refine (restrict_indep_iff.mpr ⟨hBT_indN', hBT_S⟩).isBasis_of_forall_insert hBT_sub
      fun x ⟨hxT, hxBT⟩ ↦ ?_
    rw [dep_iff, restrict_ground_eq, restrict_indep_iff]
    refine ⟨fun ⟨hins, _⟩ ↦ ?_, insert_subset (hTS hxT) hBT_S⟩
    have hle := hle_T (insert_subset hxT hBT_sub) hins
    rw [Set.ncard_insert_of_notMem hxBT (Set.toFinite BT), hBT_card] at hle; omega
  have hBasisN : ((incidenceMatroid V 4 (by omega)) ↾ symOn S 4).IsBasis BT T := by
    refine (restrict_indep_iff.mpr ⟨hBT_indN, hBT_S⟩).isBasis_of_forall_insert hBT_sub
      fun x ⟨hxT, hxBT⟩ ↦ ?_
    rw [dep_iff, restrict_ground_eq, restrict_indep_iff]
    refine ⟨fun ⟨hins, _⟩ ↦ ?_, insert_subset (hTS hxT) hBT_S⟩
    obtain ⟨g, hg, hmem⟩ := (incidenceMatroid_indep_iff V 4 (by omega)).mp hins
    have hle := hle_T (insert_subset hxT hBT_sub) ((augmentedIncidenceMatroid_indep_iff V).mpr
      ⟨Sum.inl ∘ g, Sum.inl_injective.comp hg, fun y ↦ hmem y⟩)
    rw [Set.ncard_insert_of_notMem hxBT (Set.toFinite BT), hBT_card] at hle; omega
  exact ⟨BT, eT, hBT_sub, hBT_card, heT_sub, hBasisN', hBasisN⟩

private lemma isSubword_uvw_of_mem_Q {V : Type*} {u v w : V} {q : Sym V 4}
    (hq : q ∈ ({u ::ₛ u ::ₛ v ::ₛ w ::ₛ Sym.nil,
                u ::ₛ v ::ₛ v ::ₛ w ::ₛ Sym.nil,
                u ::ₛ v ::ₛ w ::ₛ w ::ₛ Sym.nil} : Set (Sym V 4))) :
    IsSubword (u ::ₛ v ::ₛ w ::ₛ Sym.nil) q := by
  classical
  rw [isSubword_def, Multiset.le_iff_count]; intro a
  rcases hq with rfl | rfl | rfl <;>
    · simp only [Sym.coe_cons, Sym.coe_nil, Multiset.count_cons, Multiset.count_zero]
      split_ifs <;> omega

private lemma three_le_supp_of_mem_Q {V : Type*} {u v w : V}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) {q : Sym V 4}
    (hq : q ∈ ({u ::ₛ u ::ₛ v ::ₛ w ::ₛ Sym.nil,
                u ::ₛ v ::ₛ v ::ₛ w ::ₛ Sym.nil,
                u ::ₛ v ::ₛ w ::ₛ w ::ₛ Sym.nil} : Set (Sym V 4))) :
    3 ≤ (suppSet q).ncard := by
  have hsub : ({u, v, w} : Set V) ⊆ suppSet q := fun x hx ↦ by
    rw [mem_suppSet]; rcases hq with rfl | rfl | rfl <;> rcases hx with rfl | rfl | rfl <;> simp
  have hle := Set.ncard_le_ncard hsub (suppSet_finite q)
  rwa [ncard_triple_eq_three huv huw hvw] at hle

private lemma three_elem_union_indep_of_le_one {V : Type*} [Finite V] {u v w : V}
    {BT J : Set (Sym V 4)}
    (eT : BT ≃ ↑(symOn ({u, v, w} : Set V) 3 \ {u ::ₛ v ::ₛ w ::ₛ Sym.nil}))
    (heT_sub : ∀ b : BT, IsSubword (eT b).1 b.1)
    (hJQ : J ⊆ {u ::ₛ u ::ₛ v ::ₛ w ::ₛ Sym.nil,
                u ::ₛ v ::ₛ v ::ₛ w ::ₛ Sym.nil,
                u ::ₛ v ::ₛ w ::ₛ w ::ₛ Sym.nil})
    (hJnc : J.ncard ≤ 1) :
    (incidenceMatroid V 4 (by omega)).Indep (J ∪ BT) := by
  classical
  rw [incidenceMatroid_indep_iff]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hJnc with hJ0 | hJ1
  · have hJe : J = ∅ := (Set.ncard_eq_zero (Set.toFinite J)).mp hJ0
    subst hJe; rw [empty_union]
    exact ⟨fun b ↦ (eT b).1, Subtype.val_injective.comp eT.injective,
      fun b ↦ (mem_incidenceSupport (by omega) _ _).mpr (heT_sub b)⟩
  · obtain ⟨q, rfl⟩ := Set.ncard_eq_one.mp hJ1
    let φ : ↑({q} ∪ BT : Set (Sym V 4)) → Sym V 3 := fun y ↦
      if hy : y.1 = q then u ::ₛ v ::ₛ w ::ₛ Sym.nil else (eT ⟨y.1, y.2.resolve_left hy⟩).1
    refine ⟨φ, fun y₁ y₂ heq ↦ Subtype.ext ?_, fun y ↦ ?_⟩
    · dsimp only [φ] at heq; split_ifs at heq with h1 h2 h2
      · exact h1.trans h2.symm
      · exact ((eT ⟨y₂.1, y₂.2.resolve_left h2⟩).2.2 heq.symm).elim
      · exact ((eT ⟨y₁.1, y₁.2.resolve_left h1⟩).2.2 heq).elim
      · exact Subtype.mk.inj (eT.injective (Subtype.ext heq))
    · dsimp only [φ]; split_ifs with hy
      · rw [hy, mem_incidenceSupport]; exact isSubword_uvw_of_mem_Q (hJQ rfl)
      · exact (mem_incidenceSupport (by omega) _ _).mpr (heT_sub ⟨y.1, y.2.resolve_left hy⟩)

/-- Equation `\eqref{eq:45}` (for `incidenceMatroid`): contracting the support-`≤ 2` words
`T = symOn {u, v} 4 ∪ symOn {u, w} 4 ∪ symOn {v, w} 4` from
`(incidenceMatroid V 4 _) ↾ symOn {u, v, w} 4` yields the rank-`1` uniform matroid on the
remaining `3` words `{uuvw, uvvw, uvww}`. -/
theorem incidenceMatroid_restrict_three_contract (V : Type*) [Finite V] {u v w : V}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    let S : Set V := {u, v, w}
    let T : Set (Sym V 4) := symOn {u, v} 4 ∪ symOn {u, w} 4 ∪ symOn {v, w} 4
    let Q : Set (Sym V 4) :=
      {u ::ₛ u ::ₛ v ::ₛ w ::ₛ Sym.nil,
       u ::ₛ v ::ₛ v ::ₛ w ::ₛ Sym.nil,
       u ::ₛ v ::ₛ w ::ₛ w ::ₛ Sym.nil}
    ((incidenceMatroid V 4 (by omega)) ↾ symOn S 4) ／ T = unifOn Q 1 := by
  classical
  dsimp only
  set S : Set V := {u, v, w}
  set T : Set (Sym V 4) := symOn {u, v} 4 ∪ symOn {u, w} 4 ∪ symOn {v, w} 4
  set Q : Set (Sym V 4) :=
    {u ::ₛ u ::ₛ v ::ₛ w ::ₛ Sym.nil,
     u ::ₛ v ::ₛ v ::ₛ w ::ₛ Sym.nil,
     u ::ₛ v ::ₛ w ::ₛ w ::ₛ Sym.nil}
  obtain ⟨hTQ_eq, hdisj_TQ, -, -, -⟩ := three_elem_symOn_split huv huw hvw
  obtain ⟨BT, eT, hBT_sub, hBT_card, heT_sub, _, hBasis⟩ :=
    three_elem_block_basis (V := V) huv huw hvw
  have hQ_eq : symOn S 4 \ T = Q := by
    rw [← hTQ_eq, union_sdiff_left, hdisj_TQ.symm.sdiff_eq_left]
  have hrk : ((incidenceMatroid V 4 (by omega)) ↾ symOn S 4).rank = 10 := by
    rw [incidenceMatroid_restrict_rank V (by omega : 1 ≤ 4) ⟨u, mem_insert u _⟩,
      ncard_symOn, ncard_triple_eq_three huv huw hvw]; decide
  refine ext_indep (by rw [contract_ground, restrict_ground_eq, unifOn_ground, hQ_eq])
    fun J hJ ↦ ?_
  rw [contract_ground, restrict_ground_eq, hQ_eq] at hJ
  have hdisj_TJ : Disjoint T J := hdisj_TQ.mono_right hJ
  rw [hBasis.contract_indep_iff, and_iff_left hdisj_TJ, restrict_indep_iff,
    unifOn_indep_iff, and_iff_right hJ]
  constructor
  · rintro ⟨hInd, -⟩
    have hle : (J ∪ BT).ncard ≤ 10 := by
      have h1 : ((incidenceMatroid V 4 (by omega)) ↾ symOn S 4).rk (J ∪ BT) ≤ 10 := by
        rw [← hrk]; exact ((incidenceMatroid V 4 (by omega)) ↾ symOn S 4).rk_le_rank _
      have hIndR : ((incidenceMatroid V 4 (by omega)) ↾ symOn S 4).Indep (J ∪ BT) :=
        restrict_indep_iff.mpr ⟨hInd, union_subset (hJ.trans (hTQ_eq ▸ subset_union_right))
          (hBT_sub.trans (hTQ_eq ▸ subset_union_left))⟩
      rwa [hIndR.rk_eq_ncard] at h1
    rw [Set.ncard_union_eq (hdisj_TJ.symm.mono_right hBT_sub) (Set.toFinite J) (Set.toFinite BT),
      hBT_card] at hle
    rw [← (Set.toFinite J).cast_ncard_eq]; exact Nat.cast_le.mpr (by omega)
  · intro hJle
    refine ⟨three_elem_union_indep_of_le_one eT heT_sub hJ
      (Nat.cast_le.mp ((Set.toFinite J).cast_ncard_eq.symm ▸ hJle)),
      union_subset (hJ.trans (hTQ_eq ▸ subset_union_right))
        (hBT_sub.trans (hTQ_eq ▸ subset_union_left))⟩

/-- Equation `\eqref{eq:45}` (for `augmentedIncidenceMatroid`): contracting the support-`≤ 2` words
`T = symOn {u, v} 4 ∪ symOn {u, w} 4 ∪ symOn {v, w} 4` from
`(augmentedIncidenceMatroid V) ↾ symOn {u, v, w} 4` yields the rank-`2` uniform matroid on the
remaining `3` words `{uuvw, uvvw, uvww}`. -/
theorem augmentedIncidenceMatroid_restrict_three_contract (V : Type*) [Finite V] {u v w : V}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    let S : Set V := {u, v, w}
    let T : Set (Sym V 4) := symOn {u, v} 4 ∪ symOn {u, w} 4 ∪ symOn {v, w} 4
    let Q : Set (Sym V 4) :=
      {u ::ₛ u ::ₛ v ::ₛ w ::ₛ Sym.nil,
       u ::ₛ v ::ₛ v ::ₛ w ::ₛ Sym.nil,
       u ::ₛ v ::ₛ w ::ₛ w ::ₛ Sym.nil}
    ((augmentedIncidenceMatroid V) ↾ symOn S 4) ／ T = unifOn Q 2 := by
  classical
  dsimp only
  set S : Set V := {u, v, w}
  set T : Set (Sym V 4) := symOn {u, v} 4 ∪ symOn {u, w} 4 ∪ symOn {v, w} 4
  set β₀ : Sym V 3 := u ::ₛ v ::ₛ w ::ₛ Sym.nil
  set Q : Set (Sym V 4) :=
    {u ::ₛ u ::ₛ v ::ₛ w ::ₛ Sym.nil,
     u ::ₛ v ::ₛ v ::ₛ w ::ₛ Sym.nil,
     u ::ₛ v ::ₛ w ::ₛ w ::ₛ Sym.nil}
  obtain ⟨hTQ_eq, hdisj_TQ, -, -, -⟩ := three_elem_symOn_split huv huw hvw
  obtain ⟨BT, eT, hBT_sub, hBT_card, heT_sub, hBasis, _⟩ :=
    three_elem_block_basis (V := V) huv huw hvw
  have hQ_eq : symOn S 4 \ T = Q := by
    rw [← hTQ_eq, union_sdiff_left, hdisj_TQ.symm.sdiff_eq_left]
  have hrk : ((augmentedIncidenceMatroid V) ↾ symOn S 4).rank = 11 := by
    rw [augmentedIncidenceMatroid_restrict_rank V (by rw [ncard_triple_eq_three huv huw hvw]),
      ncard_symOn, ncard_triple_eq_three huv huw hvw]; decide
  refine ext_indep (by rw [contract_ground, restrict_ground_eq, unifOn_ground, hQ_eq])
    fun J hJ ↦ ?_
  rw [contract_ground, restrict_ground_eq, hQ_eq] at hJ
  have hdisj_TJ : Disjoint T J := hdisj_TQ.mono_right hJ
  rw [hBasis.contract_indep_iff, and_iff_left hdisj_TJ, restrict_indep_iff,
    unifOn_indep_iff, and_iff_right hJ]
  constructor
  · rintro ⟨hInd, -⟩
    have hle : (J ∪ BT).ncard ≤ 11 := by
      have h1 : ((augmentedIncidenceMatroid V) ↾ symOn S 4).rk (J ∪ BT) ≤ 11 := by
        rw [← hrk]; exact ((augmentedIncidenceMatroid V) ↾ symOn S 4).rk_le_rank _
      have hIndR : ((augmentedIncidenceMatroid V) ↾ symOn S 4).Indep (J ∪ BT) :=
        restrict_indep_iff.mpr ⟨hInd, union_subset (hJ.trans (hTQ_eq ▸ subset_union_right))
          (hBT_sub.trans (hTQ_eq ▸ subset_union_left))⟩
      rwa [hIndR.rk_eq_ncard] at h1
    rw [Set.ncard_union_eq (hdisj_TJ.symm.mono_right hBT_sub) (Set.toFinite J) (Set.toFinite BT),
      hBT_card] at hle
    rw [← (Set.toFinite J).cast_ncard_eq]; exact Nat.cast_le.mpr (by omega)
  · intro hJle
    refine ⟨?_, union_subset (hJ.trans (hTQ_eq ▸ subset_union_right))
      (hBT_sub.trans (hTQ_eq ▸ subset_union_left))⟩
    have hJnc : J.ncard ≤ 2 := Nat.cast_le.mp ((Set.toFinite J).cast_ncard_eq.symm ▸ hJle)
    by_cases hJ2 : J.ncard = 2
    · rw [augmentedIncidenceMatroid_indep_iff]
      obtain ⟨x₁, x₂, hx12, rfl⟩ := Set.ncard_eq_two.mp hJ2
      let φ : ↑({x₁, x₂} ∪ BT : Set (Sym V 4)) → Sym V 3 ⊕ Unit := fun y ↦
        if y.1 = x₁ then Sum.inl β₀
        else if y.1 = x₂ then Sum.inr ()
        else if hy : y.1 ∈ BT then Sum.inl (eT ⟨y.1, hy⟩).1
        else Sum.inr ()
      have hBT_of : ∀ y : ↑({x₁, x₂} ∪ BT : Set (Sym V 4)),
          y.1 ≠ x₁ → y.1 ≠ x₂ → y.1 ∈ BT := fun y h1 h2 ↦
        y.2.elim (fun hy ↦ (mem_insert_iff.mp hy).elim (fun h ↦ (h1 h).elim)
          fun h ↦ (h2 (mem_singleton_iff.mp h)).elim) id
      refine ⟨φ, fun y₁ y₂ heq ↦ Subtype.ext ?_, fun y ↦ ?_⟩
      · by_cases h1a : y₁.1 = x₁
        · by_cases h1b : y₂.1 = x₁
          · exact h1a.trans h1b.symm
          · by_cases h2b : y₂.1 = x₂
            · simp only [φ, h1a, h2b, hx12.symm, ↓reduceIte] at heq
              exact (Sum.inl_ne_inr heq).elim
            · have hy2 := hBT_of y₂ h1b h2b
              simp only [φ, h1a, h1b, h2b, hy2, ↓reduceIte, ↓reduceDIte] at heq
              exact ((eT ⟨y₂.1, hy2⟩).2.2 (Sum.inl.inj heq).symm).elim
        · by_cases h2a : y₁.1 = x₂
          · by_cases h1b : y₂.1 = x₁
            · simp only [φ, h2a, hx12.symm, h1b, ↓reduceIte] at heq
              exact (Sum.inr_ne_inl heq).elim
            · by_cases h2b : y₂.1 = x₂
              · exact h2a.trans h2b.symm
              · have hy2 := hBT_of y₂ h1b h2b
                simp only [φ, h2a, hx12.symm, h1b, h2b, hy2, ↓reduceIte, ↓reduceDIte] at heq
                exact (Sum.inr_ne_inl heq).elim
          · have hy1 := hBT_of y₁ h1a h2a
            by_cases h1b : y₂.1 = x₁
            · simp only [φ, h1a, h2a, h1b, hy1, ↓reduceIte, ↓reduceDIte] at heq
              exact ((eT ⟨y₁.1, hy1⟩).2.2 (Sum.inl.inj heq)).elim
            · by_cases h2b : y₂.1 = x₂
              · simp only [φ, h1a, h2a, h2b, hx12.symm, hy1, ↓reduceIte, ↓reduceDIte] at heq
                exact (Sum.inl_ne_inr heq).elim
              · have hy2 := hBT_of y₂ h1b h2b
                simp only [φ, h1a, h2a, h1b, h2b, hy1, hy2, ↓reduceIte, ↓reduceDIte] at heq
                exact Subtype.mk.inj (eT.injective (Subtype.ext (Sum.inl.inj heq)))
      · by_cases h1 : y.1 = x₁
        · simp only [φ, h1, ↓reduceIte, augmentedSupport_inl, mem_incidenceSupport]
          exact isSubword_uvw_of_mem_Q (hJ (mem_insert x₁ {x₂}))
        · by_cases h2 : y.1 = x₂
          · simp only [φ, h2, hx12.symm, ↓reduceIte, augmentedSupport_inr, mem_ofPred_eq]
            exact three_le_supp_of_mem_Q huv huw hvw
              (hJ (mem_insert_of_mem x₁ (mem_singleton x₂)))
          · have hy := hBT_of y h1 h2
            simp only [φ, h1, h2, hy, ↓reduceIte, ↓reduceDIte, augmentedSupport_inl,
              mem_incidenceSupport]
            exact heT_sub ⟨y.1, hy⟩
    · obtain ⟨g, hg, hmem⟩ := (incidenceMatroid_indep_iff V 4 (by omega)).mp
        (three_elem_union_indep_of_le_one eT heT_sub hJ (by omega))
      exact (augmentedIncidenceMatroid_indep_iff V).mpr
        ⟨Sum.inl ∘ g, Sum.inl_injective.comp hg, fun x ↦ hmem x⟩

/-- Claim `claim:counter2`: for pairwise distinct `u, v, w : V`, `symOn {u, v, w} 4` is cyclic
in `augmentedIncidenceMatroid V`, and its restricted rank exceeds that of `incidenceMatroid V 4 _`
by `1`. -/
theorem claim_counter2 (V : Type*) [Finite V] {u v w : V}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    (augmentedIncidenceMatroid V).IsCyclic (symOn {u, v, w} 4) ∧
    ((augmentedIncidenceMatroid V) ↾ symOn {u, v, w} 4).rank =
      ((incidenceMatroid V 4 (by omega)) ↾ symOn {u, v, w} 4).rank + 1 := by
  set S : Set V := {u, v, w}
  set T : Set (Sym V 4) := symOn {u, v} 4 ∪ symOn {u, w} 4 ∪ symOn {v, w} 4
  set Q : Set (Sym V 4) :=
    {u ::ₛ u ::ₛ v ::ₛ w ::ₛ Sym.nil,
     u ::ₛ v ::ₛ v ::ₛ w ::ₛ Sym.nil,
     u ::ₛ v ::ₛ w ::ₛ w ::ₛ Sym.nil}
  have hS_card : S.ncard = 3 := ncard_triple_eq_three huv huw hvw
  have hrk : ((augmentedIncidenceMatroid V) ↾ symOn S 4).rank =
      ((incidenceMatroid V 4 (by omega)) ↾ symOn S 4).rank + 1 := by
    rw [augmentedIncidenceMatroid_restrict_rank V (by omega : 3 ≤ S.ncard),
      incidenceMatroid_restrict_rank V (by omega : 1 ≤ 4) ⟨u, mem_insert u _⟩]
  refine ⟨?_, hrk⟩
  obtain ⟨hTQ_eq, hdisj_TQ, h12, h13, h23⟩ := three_elem_symOn_split huv huw hvw
  have hT_cyc : (augmentedIncidenceMatroid V).IsCyclic T :=
    ((claim_counter1 V huv).2.union (claim_counter1 V huw).2).union (claim_counter1 V hvw).2
  have hQ_card : Q.ncard = 3 := by
    have hq1_not : (u ::ₛ u ::ₛ v ::ₛ w ::ₛ Sym.nil : Sym V 4) ∉
        ({u ::ₛ v ::ₛ v ::ₛ w ::ₛ Sym.nil, u ::ₛ v ::ₛ w ::ₛ w ::ₛ Sym.nil} :
          Set (Sym V 4)) := fun h ↦
      (mem_insert_iff.mp h).elim h12 fun h' ↦ h13 (mem_singleton_iff.mp h')
    rw [Set.ncard_insert_of_notMem hq1_not (Set.toFinite _), Set.ncard_pair h23]
  have hcon := augmentedIncidenceMatroid_restrict_three_contract V huv huw hvw
  refine (isCyclic_iff_forall_not_restrict_isColoop (by simp)).mpr fun e he ↦ ?_
  rw [← hTQ_eq] at he
  rcases he with heT | heQ
  · have hec : e ∈ (augmentedIncidenceMatroid V).cyclicCore T := by rwa [hT_cyc.cyclicCore_eq]
    obtain ⟨C, hC, hCT, heC⟩ := mem_cyclicCore_iff.mp hec
    have hCS : C ⊆ symOn S 4 := hCT.trans (hTQ_eq ▸ subset_union_left)
    intro hcol
    exact (isColoop_iff_forall_notMem_isCircuit (by simpa using hCS heC)).mp hcol
      ((restrict_isCircuit_iff (by simp)).mpr ⟨hC, hCS⟩) heC
  · intro hcol
    have hcol_con : (((augmentedIncidenceMatroid V) ↾ symOn S 4) ／ T).IsColoop e :=
      contract_isColoop_iff.mpr ⟨hcol, fun h ↦ hdisj_TQ.notMem_of_mem_left h heQ⟩
    rw [hcon] at hcol_con
    have hQdiff_card : (Q \ {e}).ncard = 2 := by
      have hstep := Set.ncard_sdiff_singleton_add_one heQ (Set.toFinite Q)
      change (Q \ {e}).ncard + 1 = Q.ncard at hstep; omega
    have hle : (2 : ℕ∞) ≤ Q.encard := by
      rw [← (Set.toFinite Q).cast_ncard_eq, hQ_card]; decide
    have hB : (unifOn Q 2).IsBase (Q \ {e}) := (unifOn_isBase_iff_of_le hle).mpr
      ⟨sdiff_subset, by rw [← (Set.toFinite (Q \ {e})).cast_ncard_eq, hQdiff_card]⟩
    exact (hcol_con.mem_of_isBase hB).2 rfl

/-- Main counterexample for `k = 4` and `M = unifOn Set.univ 1`:
when `4 ≤ Nat.card V`, `augmentedIncidenceMatroid V` satisfies `DualSymQPower` and `CycP` with
respect to `unifOn Set.univ 1`, yet fails `RRP`. -/
theorem thm_counterexample (V : Type*) [Finite V] (hV : 4 ≤ Nat.card V) :
    let N' := augmentedIncidenceMatroid V
    let M := unifOn (Set.univ : Set V) 1
    DualSymQPower N' M (by omega) ∧ CycP N' M ∧ ¬ RRP N' M := by
  intro N' M
  let N := incidenceMatroid V 4 (by omega)
  have hInc := incidenceMatroid_dualSymQPower V 4 (by omega)
  have h_compl_card : ∀ u : V, 3 ≤ ({u}ᶜ : Set V).ncard := fun u ↦ by
    have hstep := Set.ncard_sdiff_singleton_add_one (mem_univ u) Set.finite_univ
    rw [Set.ncard_univ, ← compl_eq_univ_sdiff] at hstep; omega
  have h_contract_mul : ∀ {i : ℕ} (hi : 1 ≤ i) (hik : i ≤ 3) (α : Sym V i),
      N' ／ (symMul (Nat.add_sub_of_le (Nat.le_trans hik (Nat.sub_le 4 1))) {α} Set.univ)ᶜ =
      N ／ (symMul (Nat.add_sub_of_le (Nat.le_trans hik (Nat.sub_le 4 1))) {α} Set.univ)ᶜ := by
    intro i hi hik α
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    obtain ⟨u, hu⟩ := Sym.exists_mem (Sym.cast hm α)
    have huα : u ∈ α := by rwa [← Sym.mem_coe, ← Sym.coe_cast, Sym.mem_coe]
    let C := symOn ({u}ᶜ : Set V) 4
    let K := (symMul (Nat.add_sub_of_le (Nat.le_trans hik (Nat.sub_le 4 1))) {α} Set.univ)ᶜ
    have hCK : C ⊆ K := fun s hs hmul ↦ by
      obtain ⟨α', hα', β, -, rfl⟩ := (mem_symMul).mp hmul
      rw [mem_singleton_iff.mp hα'] at hs
      exact hs u (mem_symConcat.mpr (Or.inl huα)) rfl
    change N' ／ K = N ／ K
    rw [← Set.union_eq_self_of_subset_left hCK, ← contract_contract, ← contract_contract,
      augmentedIncidenceMatroid_contract_symOn_eq V (h_compl_card u)]
  have hDSQ : DualSymQPower N' M (by omega) := by
    refine ⟨fun i hi1 hik α₁ hα₁ α₂ hα₂ ↦ ?_, ?_, fun τ v hv ↦ ?_⟩
    · rw [h_contract_mul hi1 hik α₁, h_contract_mul hi1 hik α₂]
      exact hInc.1 i hi1 hik α₁ hα₁ α₂ hα₂
    · intro τ hτ
      have h_contract_slice : N' ／ (symSlice (by omega : 1 ≤ 4) τ Set.univ)ᶜ =
          N ／ (symSlice (by omega : 1 ≤ 4) τ Set.univ)ᶜ := by
        rw [symSlice_univ_eq_symMul]; exact h_contract_mul (by omega : 1 ≤ 4 - 1) le_rfl τ
      rw [h_contract_slice]; exact hInc.2.1 τ hτ
    · rw [unifOn_univ_one_coloops_eq_empty V (by omega)] at hv; exact hv.elim
  have hCyc : CycP N' M := by
    intro Y hY
    rcases (unifOn_one_isCyclic_iff V).mp hY with rfl | hY2
    · rw [symOn_empty (by omega)]; exact isCyclic_empty _
    · rcases Nat.lt_trichotomy Y.ncard 3 with h2 | h3 | h4
      · obtain ⟨u, v, huv, rfl⟩ := Set.ncard_eq_two.mp (by omega : Y.ncard = 2)
        exact (claim_counter1 V huv).2
      · obtain ⟨u, hu, v, hv, w, hw, huv, huw, hvw⟩ :=
          exists_three_distinct_mem (by omega : 3 ≤ Y.ncard)
        have hcard3 := ncard_triple_eq_three huv huw hvw
        have hYeq : ({u, v, w} : Set V) = Y := Set.eq_of_subset_of_ncard_le
          (insert_subset hu (pair_subset hv hw)) (by omega) (Set.toFinite Y)
        rw [← hYeq]; exact (claim_counter2 V huv huw hvw).1
      · refine (isCyclic_iff_forall_not_restrict_isColoop
            (by rw [augmentedIncidenceMatroid_ground]; exact subset_univ _)).mpr
          fun α hα hcol ↦ ?_
        obtain ⟨u, hu⟩ := Sym.exists_mem α
        let X := Y \ {u}
        have hX_card : 3 ≤ X.ncard := by
          have hstep := Set.ncard_sdiff_singleton_add_one (hα u hu) (Set.toFinite Y)
          change 3 ≤ (Y \ {u}).ncard; omega
        have hsub_XY : symOn X 4 ⊆ symOn Y 4 := symOn_mono sdiff_subset 4
        have hcon_eq : (N' ↾ symOn Y 4) ／ symOn X 4 = (N ↾ symOn Y 4) ／ symOn X 4 := by
          rw [restrict_contract_eq_contract_restrict _ hsub_XY,
            restrict_contract_eq_contract_restrict _ hsub_XY,
            augmentedIncidenceMatroid_contract_symOn_eq V hX_card]
        have hcol_con : ((N ↾ symOn Y 4) ／ symOn X 4).IsColoop α := by
          rw [← hcon_eq]; exact contract_isColoop_iff.mpr ⟨hcol, fun h ↦ (h u hu).2 rfl⟩
        have hN_cyc : N.IsCyclic (symOn Y 4) := incidenceMatroid_cycP V 4 (by omega) Y hY
        exact (isCyclic_iff_forall_not_restrict_isColoop
          (by rw [incidenceMatroid_ground]; exact subset_univ _)).mp hN_cyc α hα
          (contract_isColoop_iff.mp hcol_con).1
  have hnotRRP : ¬ RRP N' M := by
    intro hRRP
    have _ : Nonempty V := Finite.card_pos_iff.mp (by omega)
    have hr1 : N'.rank = binomDiff (Nat.card V) 4 M.rank := hRRP
    have hr2 : N.rank = binomDiff (Nat.card V) 4 M.rank := incidenceMatroid_rrp V 4 (by omega)
    rw [augmentedIncidenceMatroid_rank V (by omega), ← hr2,
      incidenceMatroid_rank V 4 (by omega)] at hr1
    change Nat.card (Sym V 3) + 1 = Nat.card (Sym V 3) at hr1; omega
  exact ⟨hDSQ, hCyc, hnotRRP⟩

end ClaimsAndMainCounterexample

end Papers.arxiv_2607_06228
