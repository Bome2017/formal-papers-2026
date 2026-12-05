module

/- Source paper attribution (adapted work):
   Adapted from: Rafał Filipów, Adam Kwela, and Paolo Leonetti,
   "Sets of Ramsey-limit points and IP-limit points", arXiv:2601.12187 (v1),
   https://arxiv.org/abs/2601.12187 (DOI: https://doi.org/10.1090/proc/17799).
   Copyright (c) 2026 Rafał Filipów, Adam Kwela, and Paolo Leonetti. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2601_12187.Convergence

import Mathlib.Combinatorics.Colex
import Mathlib.Combinatorics.Hindman
import Mathlib.Data.Nat.Nth

/-!
# Finite Sums Function, Hindman's Ideal, Descriptive Regularity, and `P`-Like Properties

This module instantiates `Papers.arxiv_2601_12187.PartitionRegularFun` on the finite-sums
operator `FS : [ℕ]^ω → [ℕ]^ω` (`Set.finiteSums`) under standard Lean axioms:

1. **Hindman partition regularity on `ℕ`**
   (`Papers.arxiv_2601_12187.exists_infinite_finiteSums_subset_and_or`): bridges
   `Hindman.FS_partition_regular` on `ℕ+` to infinite subsets of `ℕ`.
2. **Finite sums function and Hindman ideal** (`Papers.arxiv_2601_12187.finiteSumsFun`,
   `Papers.arxiv_2601_12187.hindmanIdeal`): constructs `FS : [ℕ]^ω → [ℕ]^ω` and the Hindman
   ideal `ℋ` whose positive sets are the `IP`-sets.
3. **Descriptive regularity** (`Papers.arxiv_2601_12187.continuous_toFun_finiteSumsFun`,
   `Papers.arxiv_2601_12187.measurable_toFun_finiteSumsFun`,
   `Papers.arxiv_2601_12187.analyticSet_domain_finiteSumsFun`,
   `Papers.arxiv_2601_12187.analyticSet_coideal_hindmanIdeal`): proves continuity, Borel
   measurability, and analyticity of the domain and coideal `ℋ⁺`.
4. **`P`-like properties** (`Papers.arxiv_2601_12187.isPMinus_finiteSumsFun`,
   `Papers.arxiv_2601_12187.not_isPPlus_finiteSumsFun`): proves that `FS` satisfies property `P⁻`
   and fails property `P⁺`.

## Main declarations

- `Papers.arxiv_2601_12187.exists_infinite_finiteSums_subset_and_or`
- `Papers.arxiv_2601_12187.finiteSumsFun`, `Papers.arxiv_2601_12187.hindmanIdeal`
- `Papers.arxiv_2601_12187.continuous_toFun_finiteSumsFun`,
  `Papers.arxiv_2601_12187.measurable_toFun_finiteSumsFun`,
  `Papers.arxiv_2601_12187.analyticSet_domain_finiteSumsFun`,
  `Papers.arxiv_2601_12187.analyticSet_coideal_hindmanIdeal`
- `Papers.arxiv_2601_12187.isPMinus_finiteSumsFun`,
  `Papers.arxiv_2601_12187.not_isPPlus_finiteSumsFun`

## Source correspondence

- , , :
  `Papers.arxiv_2601_12187.finiteSumsFun`, `Papers.arxiv_2601_12187.hindmanIdeal`
- , :
  `Papers.arxiv_2601_12187.isPMinus_finiteSumsFun`,
  `Papers.arxiv_2601_12187.not_isPPlus_finiteSumsFun`
- , :
  `Papers.arxiv_2601_12187.continuous_toFun_finiteSumsFun`,
  `Papers.arxiv_2601_12187.measurable_toFun_finiteSumsFun`,
  `Papers.arxiv_2601_12187.analyticSet_domain_finiteSumsFun`,
  `Papers.arxiv_2601_12187.analyticSet_coideal_hindmanIdeal`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_12187

open Topology

/-! ### Finite sums function and Hindman ideal -/

private lemma fs_drop_to_finset_sum (a : Stream' ℕ+) :
    ∀ (c : Stream' ℕ+) (m : ℕ+), Hindman.FS c m → ∀ N : ℕ, c = a.drop N →
      ∃ α : Finset ℕ, α.Nonempty ∧ (∀ i ∈ α, N ≤ i) ∧ ∑ i ∈ α, (a.get i : ℕ) = m := by
  intro c m h
  induction h with
  | head c =>
    intro N hc
    have hhead : c.head = a.get N := by rw [hc, Stream'.head_drop]
    exact ⟨{N}, Finset.singleton_nonempty N, fun i hi ↦ by simp_all, by simp [hhead]⟩
  | of_tail c m _ ih =>
    intro N hc
    obtain ⟨α, hne, hge, hsum⟩ := ih (N + 1) (by rw [hc, Stream'.tail_drop'])
    exact ⟨α, hne, fun i hi ↦ Nat.le_trans (Nat.le_succ N) (hge i hi), hsum⟩
  | cons c m _ ih =>
    intro N hc
    obtain ⟨α, hne, hge, hsum⟩ := ih (N + 1) (by rw [hc, Stream'.tail_drop'])
    have hN_notMem : N ∉ α := fun hN ↦ by have := hge N hN; omega
    have hhead : c.head = a.get N := by rw [hc, Stream'.head_drop]
    refine ⟨insert N α, Finset.insert_nonempty N α, fun i hi ↦ ?_,
      by rw [Finset.sum_insert hN_notMem, hsum, PNat.add_coe, hhead]⟩
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact le_rfl
    · exact Nat.le_trans (Nat.le_succ N) (hge i hi')

private lemma fs_map_val_to_fs_pnat :
    ∀ (c : Stream' ℕ) (m : ℕ), Hindman.FS c m → ∀ b : Stream' ℕ+,
      c = b.map (fun p : ℕ+ ↦ (p : ℕ)) → ∃ p : ℕ+, (p : ℕ) = m ∧ Hindman.FS b p := by
  intro c m h; induction h with
  | head c =>
    intro b hc; exact ⟨b.head, (by rw [hc, Stream'.head_map] : c.head = (b.head : ℕ)).symm, .head b⟩
  | of_tail c m _ ih =>
    intro b hc; obtain ⟨p, hp, hFS⟩ := ih b.tail (by rw [hc, Stream'.map_tail])
    exact ⟨p, hp, Hindman.FS.of_tail b p hFS⟩
  | cons c m _ ih =>
    intro b hc; obtain ⟨p, hp, hFS⟩ := ih b.tail (by rw [hc, Stream'.map_tail])
    have hhead : c.head = (b.head : ℕ) := by rw [hc, Stream'.head_map]
    exact ⟨b.head + p, by rw [PNat.add_coe, hp, hhead], Hindman.FS.cons b p hFS⟩

private noncomputable def blockStep (b : Stream' ℕ+) : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | _ + 1 =>
    let p := blockStep b ‹_›
    (p.1 + p.2, (∑ j ∈ Finset.Ico p.1 (p.1 + p.2), (b.get j : ℕ)) + 1)

private lemma blockStep_snd_pos (b : Stream' ℕ+) : ∀ k : ℕ, 0 < (blockStep b k).2
  | 0 => zero_lt_one
  | _ + 1 => Nat.succ_pos _

private lemma blockStep_fst_mono (b : Stream' ℕ+) : Monotone (fun k ↦ (blockStep b k).1) :=
  monotone_nat_of_le_succ fun _ ↦ Nat.le_add_right _ _

/-- Hindman partition regularity on infinite subsets of `ℕ`: if `FS(F) ⊆ A ∪ B` for an infinite
`F ⊆ ℕ`, then some infinite `E ⊆ ℕ` with `0 ∉ E` satisfies `FS(E) ⊆ FS(F)` and either
`FS(E) ⊆ A` or `FS(E) ⊆ B`. -/
theorem exists_infinite_finiteSums_subset_and_or {F : Set ℕ} (hF : F.Infinite) (A B : Set ℕ)
    (hAB : F.finiteSums ⊆ A ∪ B) :
    ∃ E : Set ℕ, E.Infinite ∧ 0 ∉ E ∧ E.finiteSums ⊆ F.finiteSums ∧
      (E.finiteSums ⊆ A ∨ E.finiteSums ⊆ B) := by
  classical
  have hpred_inf : (Set.ofPred (fun n : ℕ ↦ n ∈ F \ {0})).Infinite :=
    hF.sdiff (Set.finite_singleton 0)
  let e : ℕ → ℕ := Nat.nth (· ∈ F \ {0})
  have he_mem : ∀ i : ℕ, e i ∈ F \ {0} := Nat.nth_mem_of_infinite hpred_inf
  have he_strict : StrictMono e := Nat.nth_strictMono hpred_inf
  let a : Stream' ℕ+ := fun i ↦ ⟨e i, Nat.pos_of_ne_zero (he_mem i).2⟩
  have ha_FS : ∀ m : ℕ+, Hindman.FS a m → (m : ℕ) ∈ F.finiteSums := fun m hm ↦ by
    obtain ⟨α, hne, -, hsum⟩ := fs_drop_to_finset_sum a a m hm 0 Stream'.drop_zero.symm
    refine Set.mem_finiteSums_iff.mpr ⟨α.image e, fun x hx ↦
      let ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx); hi ▸ (he_mem i).1,
      hne.image e, by rw [Finset.sum_image (fun _ _ _ _ h ↦ he_strict.injective h)]; exact hsum⟩
  let A' : Set ℕ+ := {m : ℕ+ | (m : ℕ) ∈ A ∩ F.finiteSums}
  let B' : Set ℕ+ := {m : ℕ+ | (m : ℕ) ∈ B ∩ F.finiteSums}
  have hcov : ∀ m : ℕ+, Hindman.FS a m → m ∈ ⋃₀ ({A', B'} : Set (Set ℕ+)) := fun m hm ↦ by
    have hmF : (m : ℕ) ∈ F.finiteSums := ha_FS m hm
    rcases hAB hmF with hmA | hmB
    · exact ⟨A', Set.mem_insert A' {B'}, ⟨hmA, hmF⟩⟩
    · exact ⟨B', Set.mem_insert_of_mem A' (Set.mem_singleton B'), ⟨hmB, hmF⟩⟩
  obtain ⟨c, hc, b, hb⟩ := Hindman.FS_partition_regular a {A', B'} (by simp) hcov
  let I : ℕ → Finset ℕ := fun k ↦
    Finset.Ico (blockStep b k).1 ((blockStep b k).1 + (blockStep b k).2)
  let d : ℕ → ℕ := fun k ↦ ∑ j ∈ I k, (b.get j : ℕ)
  have hI_ne : ∀ k, (I k).Nonempty := fun k ↦ ⟨(blockStep b k).1,
    Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_add_of_pos_right (blockStep_snd_pos b k)⟩⟩
  have hI_disj : Pairwise (fun k l ↦ Disjoint (I k) (I l)) := by
    have hlt : ∀ {k l : ℕ}, k < l → Disjoint (I k) (I l) := fun {k l} hkl ↦
      Finset.disjoint_left.mpr fun j hjk hjl ↦ by
        rw [Finset.mem_Ico] at hjk hjl
        have hle : (blockStep b (k + 1)).1 ≤ (blockStep b l).1 := blockStep_fst_mono b hkl
        change (blockStep b k).1 + (blockStep b k).2 ≤ (blockStep b l).1 at hle; omega
    intro k l hkl; rcases lt_or_gt_of_ne hkl with h | h
    · exact hlt h
    · exact (hlt h).symm
  have hd_strict : StrictMono d := strictMono_nat_of_lt_succ fun k ↦ by
    have hcard : (I (k + 1)).card = (blockStep b (k + 1)).2 := by simp only [I, Nat.card_Ico]; omega
    have hle_len : (blockStep b (k + 1)).2 ≤ d (k + 1) :=
      calc (blockStep b (k + 1)).2 = ∑ _ ∈ I (k + 1), 1 := by simp [hcard]
        _ ≤ ∑ j ∈ I (k + 1), (b.get j : ℕ) := Finset.sum_le_sum fun j _ ↦ PNat.pos (b.get j)
    have hdef_len : (blockStep b (k + 1)).2 = d k + 1 := rfl; omega
  have hd_pos : ∀ k, 0 < d k := fun k ↦ let ⟨j, hj⟩ := hI_ne k
    Nat.lt_of_lt_of_le (PNat.pos (b.get j))
      (Finset.single_le_sum (f := fun j ↦ (b.get j : ℕ)) (fun _ _ ↦ Nat.zero_le _) hj)
  have hFS_c : ∀ m ∈ (Set.range d).finiteSums, ∃ p : ℕ+, (p : ℕ) = m ∧ p ∈ c := by
    intro m hm
    obtain ⟨α, hα, ⟨x₀, hx₀⟩, rfl⟩ := Set.mem_finiteSums_iff.mp hm
    let β : Finset ℕ := α.preimage d hd_strict.injective.injOn
    have hβ_img : β.image d = α := by
      rw [Finset.image_preimage]; exact Finset.filter_true_of_mem fun x hx ↦ hα hx
    obtain ⟨k₀, rfl⟩ := hα hx₀
    let γ : Finset ℕ := β.biUnion I
    have hγ_ne : γ.Nonempty :=
      let ⟨j, hj⟩ := hI_ne k₀; ⟨j, Finset.mem_biUnion.mpr ⟨k₀, Finset.mem_preimage.mpr hx₀, hj⟩⟩
    have hsum_eq : ∑ x ∈ α, x = ∑ j ∈ γ, (b.get j : ℕ) := by
      rw [← hβ_img, Finset.sum_image (fun _ _ _ _ h ↦ hd_strict.injective h),
        Finset.sum_biUnion (fun k _ l _ hkl ↦ hI_disj hkl)]
    obtain ⟨p, hpm, hp⟩ := fs_map_val_to_fs_pnat _ _
      (hsum_eq ▸ Hindman.FS.finsetSum (b.map (fun p : ℕ+ ↦ (p : ℕ))) γ hγ_ne) b rfl
    exact ⟨p, hpm, hb p hp⟩
  refine ⟨Set.range d, Set.infinite_range_of_injective hd_strict.injective,
    fun ⟨k, hk⟩ ↦ (hd_pos k).ne' hk, ?_, ?_⟩
  · intro m hm; obtain ⟨p, rfl, hp⟩ := hFS_c m hm
    rcases hc with rfl | hcb; · exact hp.2
    · rw [Set.mem_singleton_iff] at hcb; subst hcb; exact hp.2
  · rcases hc with rfl | hcb
    · exact Or.inl fun m hm ↦ let ⟨p, hpm, hp⟩ := hFS_c m hm; hpm ▸ hp.1
    · rw [Set.mem_singleton_iff] at hcb; subst hcb
      exact Or.inr fun m hm ↦ let ⟨p, hpm, hp⟩ := hFS_c m hm; hpm ▸ hp.1

/-- Partition regular function `FS : [ℕ]^ω → [ℕ]^ω` sending an infinite subset `D ⊆ ℕ` to
the set `FS(D)` of nonempty finite sums of distinct elements of `D`. -/
def finiteSumsFun : PartitionRegularFun ℕ ℕ where
  domain := Set.univ
  domain_nonempty := Set.univ_nonempty
  sdiff_mem _ _ _ := Set.mem_univ _
  toFun F := finiteSumsSetInf F.1
  monotone' _ _ h := Set.finiteSums_mono h
  ramsey' F A B hAB := by
    obtain ⟨E, hE_inf, -, -, hE⟩ :=
      exists_infinite_finiteSums_subset_and_or F.1.infinite A B hAB.subset
    exact ⟨⟨⟨E, hE_inf⟩, Set.mem_univ _⟩, hE⟩
  separating' F := by
    refine ⟨⟨F.1.sdiffFinset {0}, Set.mem_univ _⟩, F.1.sdiffFinset_subset {0}, fun a _ ↦ ?_⟩
    refine ⟨Finset.range (a + 1), fun ha' ↦ ?_⟩
    rw [mem_finiteSumsSetInf_iff] at ha'
    obtain ⟨α, hα, ⟨n₀, hn₀⟩, hsum⟩ := ha'
    have hn₀_not : n₀ ∉ Finset.range (a + 1) := (InfiniteSubset.mem_sdiffFinset.mp (hα hn₀)).2
    rw [Finset.mem_range] at hn₀_not
    have hle : n₀ ≤ a :=
      hsum ▸ Finset.single_le_sum (f := fun n : ℕ ↦ n) (fun _ _ ↦ Nat.zero_le _) hn₀
    omega

@[simp, grind =] lemma domain_finiteSumsFun : finiteSumsFun.domain = Set.univ := by rfl
@[simp, grind =] lemma toFun_finiteSumsFun (F : finiteSumsFun.domain) :
    finiteSumsFun.toFun F = finiteSumsSetInf F.1 := by rfl

/-- The Hindman ideal `ℋ` on `ℕ` generated by `finiteSumsFun`. -/
def hindmanIdeal : SetIdeal ℕ := finiteSumsFun.generatedIdeal

lemma hindmanIdeal_def : hindmanIdeal = finiteSumsFun.generatedIdeal := by rfl

@[simp, grind =] lemma mem_hindmanIdeal_iff {S : Set ℕ} : S ∈ hindmanIdeal ↔ ¬ IsIPSet S := by
  rw [hindmanIdeal_def, PartitionRegularFun.mem_generatedIdeal_iff, isIPSet_iff]
  refine ⟨fun h ⟨D, hD, hsub⟩ ↦ h ⟨⟨D, hD⟩, by simp⟩ ?_, fun h F hsub ↦ ?_⟩
  · rwa [toFun_finiteSumsFun, coe_finiteSumsSetInf, InfiniteSubset.coe_mk]
  · rw [toFun_finiteSumsFun, coe_finiteSumsSetInf] at hsub
    exact h ⟨F.1, F.1.infinite, hsub⟩

/-- A subset `S ⊆ ℕ` is `ℋ`-positive iff it is an `IP`-set. -/
lemma notMem_hindmanIdeal_iff {S : Set ℕ} : S ∉ hindmanIdeal ↔ IsIPSet S := by
  rw [mem_hindmanIdeal_iff, not_not]

/-- The finite sums function `FS : [ℕ]^ω → [ℕ]^ω` is continuous. -/
@[continuity, fun_prop]
theorem continuous_toFun_finiteSumsFun : Continuous finiteSumsFun.toFun := by
  classical
  rw [InfiniteSubset.continuous_iff_forall_continuous_toCantor]; intro m
  let A : Finset (Finset ℕ) :=
    (Finset.range (m + 1)).powerset.filter (fun α ↦ α.Nonempty ∧ ∑ n ∈ α, n = m)
  let S : Set finiteSumsFun.domain := ⋃ α ∈ A, ⋂ n ∈ α, {F : finiteSumsFun.domain | n ∈ F.1}
  have hS_clopen : IsClopen S := isClopen_biUnion_finset fun α _ ↦ isClopen_biInter_finset
    fun n _ ↦ (InfiniteSubset.isClopen_setOf_mem n).preimage continuous_subtype_val
  have hpre_true : (fun F : finiteSumsFun.domain ↦ (finiteSumsFun.toFun F).toCantor m) ⁻¹'
      {true} = S := by
    ext F; simp only [Set.mem_preimage, Set.mem_singleton_iff, InfiniteSubset.toCantor_eq_true_iff,
      toFun_finiteSumsFun, mem_finiteSumsSetInf_iff, S, Set.mem_iUnion, Set.mem_iInter,
      Set.mem_ofPred_eq]
    refine ⟨fun ⟨α, hα, hne, hsum⟩ ↦ ⟨α, ?_, fun n hn ↦ hα hn⟩, fun ⟨α, hαA, hα⟩ ↦ ?_⟩
    · simp only [A, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨fun n hn ↦ Finset.mem_range.mpr ?_, hne, hsum⟩
      have hle : n ≤ m :=
        hsum ▸ Finset.single_le_sum (f := fun x : ℕ ↦ x) (fun _ _ ↦ Nat.zero_le _) hn
      omega
    · simp only [A, Finset.mem_filter, Finset.mem_powerset] at hαA
      exact ⟨α, fun n hn ↦ hα n hn, hαA.2.1, hαA.2.2⟩
  rw [continuous_discrete_rng]; intro b; cases b
  · have hcompl : (fun F : finiteSumsFun.domain ↦ (finiteSumsFun.toFun F).toCantor m) ⁻¹'
        {false} = Sᶜ := by
      ext F; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, ← hpre_true]
      cases (finiteSumsFun.toFun F).toCantor m <;> simp
    exact hcompl ▸ hS_clopen.isClosed.isOpen_compl
  · exact hpre_true ▸ hS_clopen.isOpen

/-- The finite sums function `FS : [ℕ]^ω → [ℕ]^ω` is Borel measurable. -/
@[fun_prop]
theorem measurable_toFun_finiteSumsFun : Measurable finiteSumsFun.toFun :=
  continuous_toFun_finiteSumsFun.measurable

/-- The domain `[ℕ]^ω` of `finiteSumsFun` is an analytic subset of `[ℕ]^ω`. -/
theorem analyticSet_domain_finiteSumsFun : MeasureTheory.AnalyticSet finiteSumsFun.domain := by
  rw [domain_finiteSumsFun]; exact isClosed_univ.analyticSet

/-- The Hindman coideal `ℋ⁺` is an analytic subset of `[ℕ]^ω`. -/
theorem analyticSet_coideal_hindmanIdeal : MeasureTheory.AnalyticSet hindmanIdeal.coideal := by
  let S : Set (InfiniteSubset ℕ × InfiniteSubset ℕ) :=
    {q | ∀ α : Finset ℕ, α.Nonempty → ((α : Set ℕ) ⊆ q.2 → ∑ n ∈ α, n ∈ q.1)}
  have himg : hindmanIdeal.coideal = Prod.fst '' S := by
    ext G; rw [SetIdeal.mem_coideal_iff, notMem_hindmanIdeal_iff, isIPSet_iff]
    exact ⟨fun ⟨D, hD, hsub⟩ ↦
        ⟨(G, ⟨D, hD⟩), fun α hne hα ↦ hsub (Set.mem_finiteSums_iff.mpr ⟨α, hα, hne, rfl⟩), rfl⟩,
      fun ⟨q, hq, hfst⟩ ↦ ⟨q.2, q.2.infinite, fun m hm ↦ by
        obtain ⟨α, hα, hne, hsum⟩ := Set.mem_finiteSums_iff.mp hm
        rw [← hfst, ← hsum]; exact hq α hne hα⟩⟩
  have hS_closed : IsClosed S := by
    have hEq : S = ⋂ α : Finset ℕ, ⋂ (_ : α.Nonempty),
        ((⋃ n ∈ α, (Prod.snd ⁻¹' {D : InfiniteSubset ℕ | n ∉ D})) ∪
          (Prod.fst ⁻¹' {G : InfiniteSubset ℕ | ∑ n ∈ α, n ∈ G})) := by
      ext q; simp only [S, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_iUnion,
        Set.mem_preimage]
      refine forall₂_congr fun α _ ↦ ⟨fun h ↦ ?_, fun h hsub ↦ ?_⟩
      · by_cases hsub : (α : Set ℕ) ⊆ q.2
        · exact Or.inr (h hsub)
        · obtain ⟨n, hn, hnq⟩ := Set.not_subset.mp hsub; exact Or.inl ⟨n, Finset.mem_coe.mp hn, hnq⟩
      · rcases h with ⟨n, hn, hnq⟩ | hmem
        · exact False.elim (hnq (hsub hn))
        · exact hmem
    rw [hEq]; refine isClosed_iInter fun α ↦ isClosed_iInter fun _ ↦ IsClosed.union ?_ ?_
    · exact (isClopen_biUnion_finset fun n _ ↦
        (InfiniteSubset.isClopen_setOf_notMem n).preimage continuous_snd).isClosed
    · exact (InfiniteSubset.isClosed_setOf_mem _).preimage continuous_fst
  exact himg ▸ hS_closed.analyticSet.image_of_continuous continuous_fst

/-- The finite sums function `finiteSumsFun` satisfies property `P⁻`. -/
theorem isPMinus_finiteSumsFun : finiteSumsFun.IsPMinus := by
  classical
  rw [PartitionRegularFun.isPMinus_iff]
  intro A _ hpos hdiff
  rw [← hindmanIdeal_def] at hpos hdiff
  obtain ⟨D₀, hD₀_inf, hD₀_sub⟩ := isIPSet_iff.mp (notMem_hindmanIdeal_iff.mp (hpos 0))
  let D₀' : Set ℕ := D₀ \ {0}
  have hD₀'_inf : D₀'.Infinite := hD₀_inf.sdiff (Set.finite_singleton 0)
  have hstep : ∀ n (p : {p : ℕ × Set ℕ // p.2.Infinite ∧ p.1 ∈ p.2 ∧ p.2.finiteSums ⊆ A n}),
      ∃ q : ℕ × Set ℕ, q.2.Infinite ∧ q.1 ∈ q.2 ∧ q.2.finiteSums ⊆ A (n + 1) ∧
        q.2.finiteSums ⊆ {y ∈ p.1.2 | p.1.1 < y}.finiteSums := fun n p ↦ by
    let D' : Set ℕ := p.1.2 \ (Finset.range (p.1.1 + 1) : Set ℕ)
    have hD'_sub : D' = {y ∈ p.1.2 | p.1.1 < y} := by ext y; simp [D']
    obtain ⟨E, hE_inf, -, hEF, hEA | hEdiff⟩ := exists_infinite_finiteSums_subset_and_or
      (p.2.1.sdiff (Finset.finite_toSet _)) (A (n + 1)) (A n \ A (n + 1))
      ((Set.finiteSums_mono Set.sdiff_subset).trans
        (p.2.2.2.trans fun z hz ↦ by by_cases hz' : z ∈ A (n + 1) <;> simp [hz, hz']))
    · exact ⟨(hE_inf.nonempty.some, E), hE_inf, hE_inf.nonempty.some_mem, hEA, hD'_sub ▸ hEF⟩
    · exfalso; exact mem_hindmanIdeal_iff.mp (hdiff n) (isIPSet_iff.mpr ⟨E, hE_inf, hEdiff⟩)
  let seq : ∀ n : ℕ, {p : ℕ × Set ℕ // p.2.Infinite ∧ p.1 ∈ p.2 ∧ p.2.finiteSums ⊆ A n} :=
    Nat.rec ⟨(hD₀'_inf.nonempty.some, D₀'), hD₀'_inf, hD₀'_inf.nonempty.some_mem,
      (Set.finiteSums_mono Set.sdiff_subset).trans hD₀_sub⟩ fun n p ↦
      ⟨(hstep n p).choose, (hstep n p).choose_spec.1, (hstep n p).choose_spec.2.1,
        (hstep n p).choose_spec.2.2.1⟩
  let x : ℕ → ℕ := fun n ↦ (seq n).1.1
  let D : ℕ → Set ℕ := fun n ↦ (seq n).1.2
  have hx_mem : ∀ n, x n ∈ D n := fun n ↦ (seq n).2.2.1
  have hFS_step : ∀ n, (D (n + 1)).finiteSums ⊆ {y ∈ D n | x n < y}.finiteSums :=
    fun n ↦ (hstep n (seq n)).choose_spec.2.2.2
  have hFS_anti : Antitone (fun n ↦ (D n).finiteSums) :=
    antitone_nat_of_succ_le fun n ↦ (hFS_step n).trans (Set.finiteSums_mono (Set.sep_subset _ _))
  have hx_strict : StrictMono x := strictMono_nat_of_lt_succ fun n ↦ by
    obtain ⟨γ, hγ, ⟨y₀, hy₀⟩, hsum⟩ :=
      Set.mem_finiteSums_iff.mp (hFS_step n (Set.mem_finiteSums_of_mem (hx_mem (n + 1))))
    have hy₀_gt : x n < y₀ := (hγ hy₀).2
    have hy₀_le : y₀ ≤ x (n + 1) :=
      hsum ▸ Finset.single_le_sum (f := fun z : ℕ ↦ z) (fun _ _ ↦ Nat.zero_le _) hy₀
    omega
  have hsum_in_D : ∀ β : Finset ℕ, (hβ : β.Nonempty) →
      ∑ k ∈ β, x k ∈ (D (β.min' hβ)).finiteSums := by
    intro β; induction β using Finset.eraseInduction with | H β ih =>
    intro hβ; let j := β.min' hβ; have hj_mem : j ∈ β := β.min'_mem hβ
    rw [← Finset.add_sum_erase β x hj_mem]
    rcases (β.erase j).eq_empty_or_nonempty with hemp | hne
    · rw [hemp, Finset.sum_empty, add_zero]; exact Set.mem_finiteSums_of_mem (hx_mem j)
    · have hj_lt : j < (β.erase j).min' hne :=
        Finset.min'_lt_of_mem_erase_min' β hβ (Finset.min'_mem _ hne)
      obtain ⟨γ, hγ_sub, _, hγ_sum⟩ :=
        Set.mem_finiteSums_iff.mp (hFS_step j (hFS_anti hj_lt (ih j hj_mem hne)))
      have hxj_notMem : x j ∉ γ := fun hmem ↦ by have := (hγ_sub hmem).2; omega
      refine Set.mem_finiteSums_iff.mpr ⟨insert (x j) γ, fun y hy ↦ ?_,
        Finset.insert_nonempty (x j) γ, by rw [Finset.sum_insert hxj_notMem, hγ_sum]⟩
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hy'
      · exact hx_mem j
      · exact (hγ_sub hy').1
  refine ⟨⟨⟨Set.range x, Set.infinite_range_of_injective hx_strict.injective⟩,
    show _ ∈ finiteSumsFun.domain from Set.mem_univ _⟩, fun n ↦ ?_⟩
  rw [PartitionRegularFun.subsetsMod_iff]
  refine ⟨(Finset.range n).image x, fun m hm ↦ ?_⟩
  rw [toFun_finiteSumsFun, coe_finiteSumsSetInf, PartitionRegularFun.coe_sdiffSub,
    InfiniteSubset.coe_sdiffFinset, InfiniteSubset.coe_mk, Set.mem_finiteSums_iff] at hm
  obtain ⟨α, hα_sub, ⟨u₀, hu₀⟩, rfl⟩ := hm
  let β : Finset ℕ := α.preimage x hx_strict.injective.injOn
  have hβ_img : β.image x = α := by
    rw [Finset.image_preimage]; exact Finset.filter_true_of_mem fun u hu ↦ (hα_sub hu).1
  obtain ⟨k₀, hk₀⟩ := (hα_sub hu₀).1
  have hβ_ne : β.Nonempty := ⟨k₀, Finset.mem_preimage.mpr (hk₀ ▸ hu₀)⟩
  have hsum_eq : ∑ u ∈ α, u = ∑ k ∈ β, x k := by
    rw [← hβ_img, Finset.sum_image (fun _ _ _ _ h ↦ hx_strict.injective h)]
  have hn_le : n ≤ β.min' hβ_ne := by
    by_contra hlt
    exact (hα_sub (Finset.mem_preimage.mp (β.min'_mem hβ_ne))).2 (Finset.mem_coe.mpr
      (Finset.mem_image_of_mem x (Finset.mem_range.mpr (by omega))))
  rw [hsum_eq]; exact (seq n).2.2.2 (hFS_anti hn_le (hsum_in_D β hβ_ne))

private lemma two_pow_pair_inj (k : ℕ) :
    Function.Injective (fun m : ℕ ↦ 2 ^ Nat.pair k m) := fun _ _ h ↦
  (Nat.pair_eq_pair.mp (Nat.pow_right_injective (by norm_num) h)).2

private lemma mem_finiteSums_block_eq {k a : ℕ}
    (ha : a ∈ (Set.range (fun m : ℕ ↦ 2 ^ Nat.pair k m)).finiteSums) :
    ∃ α : Finset ℕ, α.Nonempty ∧ (∀ t ∈ α, t.unpair.1 = k) ∧ ∑ t ∈ α, 2 ^ t = a := by
  classical
  obtain ⟨β, hβ, ⟨x₀, hx₀⟩, rfl⟩ := Set.mem_finiteSums_iff.mp ha
  have hinj : Function.Injective (fun t : ℕ ↦ 2 ^ t) := Nat.pow_right_injective (by norm_num)
  let α : Finset ℕ := β.preimage (fun t : ℕ ↦ 2 ^ t) hinj.injOn
  have hα_img : α.image (fun t : ℕ ↦ 2 ^ t) = β := by
    rw [Finset.image_preimage]
    exact Finset.filter_true_of_mem fun x hx ↦ let ⟨m, hm⟩ := hβ hx; ⟨Nat.pair k m, hm⟩
  obtain ⟨m₀, rfl⟩ := hβ hx₀
  refine ⟨α, ⟨Nat.pair k m₀, Finset.mem_preimage.mpr hx₀⟩, fun t ht ↦ ?_,
    by rw [← hα_img, Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]⟩
  obtain ⟨m, hm⟩ := hβ (Finset.mem_preimage.mp ht); rw [hinj hm.symm, Nat.unpair_pair]

private lemma block_eq_of_mem_both {k j a : ℕ}
    (hk : a ∈ (Set.range (fun m : ℕ ↦ 2 ^ Nat.pair k m)).finiteSums)
    (hj : a ∈ (Set.range (fun m : ℕ ↦ 2 ^ Nat.pair j m)).finiteSums) : k = j := by
  obtain ⟨α, ⟨t, ht⟩, hα_unp, hα_sum⟩ := mem_finiteSums_block_eq hk
  obtain ⟨β, _, hβ_unp, hβ_sum⟩ := mem_finiteSums_block_eq hj
  have hαβ : α = β := Finset.geomSum_injective (n := 2) (by norm_num) (hα_sum.trans hβ_sum.symm)
  exact (hα_unp t ht).symm.trans (hβ_unp t (hαβ ▸ ht))

private lemma block_eq_of_add_mem {k l j a b : ℕ}
    (hk : a ∈ (Set.range (fun m : ℕ ↦ 2 ^ Nat.pair k m)).finiteSums)
    (hl : b ∈ (Set.range (fun m : ℕ ↦ 2 ^ Nat.pair l m)).finiteSums)
    (hj : a + b ∈ (Set.range (fun m : ℕ ↦ 2 ^ Nat.pair j m)).finiteSums) : k = l := by
  by_contra hkl
  obtain ⟨α, ⟨t₁, ht₁⟩, hα_unp, hα_sum⟩ := mem_finiteSums_block_eq hk
  obtain ⟨β, ⟨t₂, ht₂⟩, hβ_unp, hβ_sum⟩ := mem_finiteSums_block_eq hl
  obtain ⟨γ, _, hγ_unp, hγ_sum⟩ := mem_finiteSums_block_eq hj
  have hdisj : Disjoint α β := Finset.disjoint_left.mpr fun t htα htβ ↦
    hkl ((hα_unp t htα).symm.trans (hβ_unp t htβ))
  have hαγ : α ∪ β = γ := Finset.geomSum_injective (n := 2) (by norm_num)
    (by dsimp only; rw [Finset.sum_union hdisj, hα_sum, hβ_sum, hγ_sum])
  have hkj : k = j := (hα_unp t₁ ht₁).symm.trans (hγ_unp t₁ (hαγ ▸ Finset.mem_union_left _ ht₁))
  have hlj : l = j := (hβ_unp t₂ ht₂).symm.trans (hγ_unp t₂ (hαγ ▸ Finset.mem_union_right _ ht₂))
  exact hkl (hkj.trans hlj.symm)

/-- The finite sums function `finiteSumsFun` does not satisfy property `P⁺`. -/
theorem not_isPPlus_finiteSumsFun : ¬ finiteSumsFun.IsPPlus := by
  rw [PartitionRegularFun.isPPlus_iff]
  push Not
  let P : ℕ → Set ℕ := fun k ↦ Set.range (fun m : ℕ ↦ 2 ^ Nat.pair k m)
  let A : ℕ → Set ℕ := fun n ↦ ⋃ k ≥ n, (P k).finiteSums
  refine ⟨A, fun m n hmn s hs ↦ ?_, fun n ↦ ?_, fun F ↦ ?_⟩
  · simp only [A, Set.mem_iUnion] at hs ⊢
    obtain ⟨k, hnk, hsk⟩ := hs; exact ⟨k, hmn.trans hnk, hsk⟩
  · rw [← hindmanIdeal_def, notMem_hindmanIdeal_iff, isIPSet_iff]
    exact ⟨P n, Set.infinite_range_of_injective (two_pow_pair_inj n),
      fun s hs ↦ Set.mem_iUnion₂.mpr ⟨n, le_rfl, hs⟩⟩
  · by_contra! hsub
    obtain ⟨K₀, hK₀⟩ := PartitionRegularFun.subsetsMod_iff.mp (hsub 0)
    obtain ⟨a, ha⟩ := (F.1.sdiffFinset K₀).nonempty
    rw [SetLike.mem_coe, InfiniteSubset.mem_sdiffFinset] at ha
    have hmem_A0 : ∀ {x}, x ∈ ((F.1 : Set ℕ) \ K₀).finiteSums → x ∈ A 0 := fun hx ↦ hK₀ (by
      rwa [toFun_finiteSumsFun, coe_finiteSumsSetInf, PartitionRegularFun.coe_sdiffSub,
        InfiniteSubset.coe_sdiffFinset])
    obtain ⟨k, -, hak⟩ := Set.mem_iUnion₂.mp (hmem_A0 (Set.mem_finiteSums_of_mem ha))
    have hsub_Pk : ∀ b ∈ F.1.sdiffFinset (K₀ ∪ {a}), b ∈ (P k).finiteSums := fun b hb ↦ by
      rw [InfiniteSubset.mem_sdiffFinset, Finset.mem_union, Finset.mem_singleton, not_or] at hb
      have hbK₀ : b ∈ (F.1 : Set ℕ) \ K₀ := ⟨SetLike.mem_coe.mpr hb.1, hb.2.1⟩
      obtain ⟨l, -, hbl⟩ := Set.mem_iUnion₂.mp (hmem_A0 (Set.mem_finiteSums_of_mem hbK₀))
      obtain ⟨j, -, habj⟩ := Set.mem_iUnion₂.mp
        (hmem_A0 (Set.add_mem_finiteSums ha hbK₀ (Ne.symm hb.2.2)))
      exact (block_eq_of_add_mem hak hbl habj) ▸ hbl
    obtain ⟨K₁, hK₁⟩ := PartitionRegularFun.subsetsMod_iff.mp (hsub (k + 1))
    obtain ⟨b, hb⟩ := (F.1.sdiffFinset (K₀ ∪ {a} ∪ K₁)).nonempty
    rw [SetLike.mem_coe, InfiniteSubset.mem_sdiffFinset] at hb
    have hbPk := hsub_Pk b (InfiniteSubset.mem_sdiffFinset.mpr
      ⟨hb.1, fun hmem ↦ hb.2 (Finset.mem_union_left _ hmem)⟩)
    have hb_Ak1 : b ∈ A (k + 1) := hK₁ (by
      rw [toFun_finiteSumsFun, coe_finiteSumsSetInf, PartitionRegularFun.coe_sdiffSub,
        InfiniteSubset.coe_sdiffFinset]
      exact Set.mem_finiteSums_of_mem ⟨hb.1, fun hmem ↦ hb.2 (Finset.mem_union_right _ hmem)⟩)
    obtain ⟨j, hkj, hbj⟩ := Set.mem_iUnion₂.mp hb_Ak1
    have heq : k = j := block_eq_of_mem_both hbPk hbj; omega

end Papers.arxiv_2601_12187
