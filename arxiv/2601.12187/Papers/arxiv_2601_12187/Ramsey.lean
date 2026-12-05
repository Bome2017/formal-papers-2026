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

import Mathlib.Data.Nat.Factorization.Basic

/-!
# Ramsey Pairs Function, Ramsey Ideal, Descriptive Regularity, and `P`-Like Properties

This module instantiates `Papers.arxiv_2601_12187.PartitionRegularFun` on the infinite Ramsey
pairs operator `r : [ℕ]^ω → [[ℕ]^2]^ω` under standard Lean axioms:

1. **Infinite Ramsey theorem for pairs**
   (`Papers.arxiv_2601_12187.exists_infiniteSubset_pairSubsets_subset_or`): any `2`-coloring of
   `[F]^2` for an infinite subset `F ⊆ ℕ` admits an infinite monochromatic subset `E ⊆ F`.
2. **Ramsey pairs function and Ramsey ideal** (`Papers.arxiv_2601_12187.ramseyPairsFun`,
   `Papers.arxiv_2601_12187.ramseyIdeal`): constructs `r : [ℕ]^ω → [[ℕ]^2]^ω` and the Ramsey
   ideal `ℛ` on `[ℕ]^2`.
3. **Descriptive regularity** (`Papers.arxiv_2601_12187.continuous_toFun_ramseyPairsFun`,
   `Papers.arxiv_2601_12187.measurable_toFun_ramseyPairsFun`,
   `Papers.arxiv_2601_12187.analyticSet_domain_ramseyPairsFun`,
   `Papers.arxiv_2601_12187.analyticSet_coideal_ramseyIdeal`): proves continuity, Borel
   measurability, and analyticity of the domain and coideal `ℛ⁺`.
4. **`P`-like properties** (`Papers.arxiv_2601_12187.isPMinus_ramseyPairsFun`,
   `Papers.arxiv_2601_12187.not_isPPlus_ramseyPairsFun`): proves that `r` satisfies property `P⁻`
   and fails property `P⁺`.

## Main declarations

- `Papers.arxiv_2601_12187.exists_infiniteSubset_pairSubsets_subset_or`
- `Papers.arxiv_2601_12187.ramseyPairsFun`, `Papers.arxiv_2601_12187.ramseyIdeal`
- `Papers.arxiv_2601_12187.continuous_toFun_ramseyPairsFun`,
  `Papers.arxiv_2601_12187.measurable_toFun_ramseyPairsFun`,
  `Papers.arxiv_2601_12187.analyticSet_domain_ramseyPairsFun`,
  `Papers.arxiv_2601_12187.analyticSet_coideal_ramseyIdeal`
- `Papers.arxiv_2601_12187.isPMinus_ramseyPairsFun`,
  `Papers.arxiv_2601_12187.not_isPPlus_ramseyPairsFun`

## Source correspondence

- , , :
  `Papers.arxiv_2601_12187.ramseyPairsFun`, `Papers.arxiv_2601_12187.ramseyIdeal`
- , :
  `Papers.arxiv_2601_12187.isPMinus_ramseyPairsFun`,
  `Papers.arxiv_2601_12187.not_isPPlus_ramseyPairsFun`
- , :
  `Papers.arxiv_2601_12187.continuous_toFun_ramseyPairsFun`,
  `Papers.arxiv_2601_12187.measurable_toFun_ramseyPairsFun`,
  `Papers.arxiv_2601_12187.analyticSet_domain_ramseyPairsFun`,
  `Papers.arxiv_2601_12187.analyticSet_coideal_ramseyIdeal`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_12187

open Topology

/-! ### Ramsey pairs function and Ramsey ideal -/

private noncomputable def ramseyStep (F : Set ℕ) (A : Set NatPair)
    (s : {S : Set ℕ // S.Infinite ∧ S ⊆ F}) :
    {S : Set ℕ // S.Infinite ∧ S ⊆ F} × ℕ × Bool := by
  classical
  let v : ℕ := s.2.1.nonempty.some
  let T : Set ℕ := s.1 \ (Finset.range (v + 1) : Set ℕ)
  have hT_inf : T.Infinite := s.2.1.sdiff (Finset.finite_toSet _)
  let TA : Set ℕ := {w ∈ T | ∃ h : v < w, NatPair.ofLt h ∈ A}
  exact if hTA : TA.Infinite then (⟨TA, hTA, fun _ hx ↦ s.2.2 hx.1.1⟩, v, true)
  else (⟨T \ TA, hT_inf.sdiff (Set.not_infinite.mp hTA), fun _ hx ↦ s.2.2 hx.1.1⟩, v, false)

private lemma ramseyStep_spec (F : Set ℕ) (A : Set NatPair)
    (s : {S : Set ℕ // S.Infinite ∧ S ⊆ F}) :
    let res := ramseyStep F A s
    (res.1.1 ⊆ s.1 ∧ res.2.1 ∈ s.1) ∧ (∀ w ∈ res.1.1, res.2.1 < w) ∧
      (res.2.2 = true → ∀ w ∈ res.1.1, ∀ h : res.2.1 < w, NatPair.ofLt h ∈ A) ∧
      (res.2.2 = false → ∀ w ∈ res.1.1, ∀ h : res.2.1 < w, NatPair.ofLt h ∉ A) := by
  classical
  dsimp [ramseyStep]; split_ifs with hTA
  · refine ⟨⟨fun _ hx ↦ hx.1.1, s.2.1.nonempty.some_mem⟩, fun w hw ↦ Nat.lt_of_not_ge fun hle ↦
      hw.1.2 (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))),
      fun _ w hw _ ↦ hw.2.2, fun h _ _ _ ↦ by simp at h⟩
  · refine ⟨⟨fun _ hx ↦ hx.1.1, s.2.1.nonempty.some_mem⟩, fun w hw ↦ Nat.lt_of_not_ge fun hle ↦
      hw.1.2 (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))),
      fun h _ _ _ ↦ by simp at h, fun _ w hw hvw hpA ↦ hw.2 ⟨hw.1, ⟨hvw, hpA⟩⟩⟩

/-- Two-color infinite Ramsey theorem for pairs on `ℕ`: any `2`-coloring of `[F]^2` admits an
infinite subset `E ⊆ F` whose pairs `[E]^2` are monochromatic. -/
theorem exists_infiniteSubset_pairSubsets_subset_or (F : InfiniteSubset ℕ) (A B : Set NatPair)
    (hAB : pairSubsets (F : Set ℕ) ⊆ A ∪ B) :
    ∃ E : InfiniteSubset ℕ, (E : Set ℕ) ⊆ F ∧ (pairSubsets E ⊆ A ∨ pairSubsets E ⊆ B) := by
  let seq : ℕ → {S : Set ℕ // S.Infinite ∧ S ⊆ F} :=
    Nat.rec ⟨F, F.infinite, Set.Subset.rfl⟩ fun _ s ↦ (ramseyStep F A s).1
  let v : ℕ → ℕ := fun n ↦ (ramseyStep F A (seq n)).2.1
  let c : ℕ → Bool := fun n ↦ (ramseyStep F A (seq n)).2.2
  have hv_mem_seq : ∀ n, v n ∈ (seq n).1 := fun n ↦ (ramseyStep_spec F A (seq n)).1.2
  have hv_mem_F : ∀ n, v n ∈ (F : Set ℕ) := fun n ↦ (seq n).2.2 (hv_mem_seq n)
  have hseq_anti : Antitone (fun n ↦ (seq n).1) :=
    antitone_nat_of_succ_le fun n ↦ (ramseyStep_spec F A (seq n)).1.1
  have hv_strict : StrictMono v :=
    strictMono_nat_of_lt_succ fun n ↦ (ramseyStep_spec F A (seq n)).2.1 _ (hv_mem_seq (n + 1))
  have himg_sub : ∀ b : Bool, (v '' {n : ℕ | c n = b}) ⊆ F := fun _ _ ⟨n, _, hn⟩ ↦ hn ▸ hv_mem_F n
  have himg_pair : ∀ (b : Bool) (E_inf : (v '' {n : ℕ | c n = b}).Infinite) {p : NatPair},
      p ∈ pairSubsets ((⟨v '' {n : ℕ | c n = b}, E_inf⟩ : InfiniteSubset ℕ) : Set ℕ) →
      ∃ m n : ℕ, ∃ hij : v m < v n,
        c m = b ∧ p = NatPair.ofLt hij ∧ v n ∈ (ramseyStep F A (seq m)).1.1 := by
    intro b _ p hp; obtain ⟨i, j, hij, rfl⟩ := p.exists_lt_eq
    rw [InfiniteSubset.coe_mk, mem_pairSubsets_ofLt_iff] at hp
    obtain ⟨⟨m, hm, rfl⟩, ⟨n, _, rfl⟩⟩ := hp
    exact ⟨m, n, hij, hm, rfl, hseq_anti (hv_strict.lt_iff_lt.mp hij) (hv_mem_seq n)⟩
  by_cases htrue : {n : ℕ | c n = true}.Infinite
  · have E_inf := htrue.image hv_strict.injective.injOn
    refine ⟨⟨v '' {n : ℕ | c n = true}, E_inf⟩, himg_sub true, Or.inl fun p hp ↦ ?_⟩
    obtain ⟨m, _, hij, hm, rfl, hvn⟩ := himg_pair true E_inf hp
    exact (ramseyStep_spec F A (seq m)).2.2.1 hm _ hvn hij
  · have hcompl : {n : ℕ | c n = false} = (Set.univ : Set ℕ) \ {n : ℕ | c n = true} := by
      ext n; cases hcn : c n <;> simp [hcn]
    have E_inf := (hcompl ▸ Set.infinite_univ.sdiff (Set.not_infinite.mp htrue)).image
      hv_strict.injective.injOn
    refine ⟨⟨v '' {n : ℕ | c n = false}, E_inf⟩, himg_sub false, Or.inr fun p hp ↦ ?_⟩
    obtain ⟨m, n, hij, hm, rfl, hvn⟩ := himg_pair false E_inf hp
    exact (hAB ((mem_pairSubsets_ofLt_iff hij).mpr ⟨hv_mem_F m, hv_mem_F n⟩)).resolve_left
      ((ramseyStep_spec F A (seq m)).2.2.2 hm _ hvn hij)

/-- Partition regular function `r : [ℕ]^ω → [[ℕ]^2]^ω` sending an infinite subset `D ⊆ ℕ` to
`[D]^2`. -/
def ramseyPairsFun : PartitionRegularFun ℕ NatPair where
  domain := Set.univ
  domain_nonempty := Set.univ_nonempty
  sdiff_mem _ _ _ := Set.mem_univ _
  toFun F := pairSubsetsInf F.1
  monotone' _ _ h := pairSubsets_mono h
  ramsey' F A B hAB := by
    obtain ⟨E, _, hE⟩ := exists_infiniteSubset_pairSubsets_subset_or F.1 A B hAB.subset
    exact ⟨⟨E, Set.mem_univ _⟩, hE⟩
  separating' F := by
    refine ⟨F, Set.Subset.rfl, fun p _ ↦ ?_⟩
    obtain ⟨i, j, hij, rfl⟩ := p.exists_lt_eq
    refine ⟨{i}, fun hp' ↦ ?_⟩
    have hi : i ∈ F.1.sdiffFinset {i} :=
      (mem_pairSubsetsInf_iff.mp hp') (by simp : i ∈ (NatPair.ofLt hij).1)
    exact (InfiniteSubset.mem_sdiffFinset.mp hi).2 (Finset.mem_singleton_self i)

@[simp, grind =] lemma domain_ramseyPairsFun : ramseyPairsFun.domain = Set.univ := by rfl
@[simp, grind =] lemma toFun_ramseyPairsFun (F : ramseyPairsFun.domain) :
    ramseyPairsFun.toFun F = pairSubsetsInf F.1 := by rfl

/-- The Ramsey ideal `ℛ` on `[ℕ]^2` generated by `ramseyPairsFun`. -/
def ramseyIdeal : SetIdeal NatPair := ramseyPairsFun.generatedIdeal

lemma ramseyIdeal_def : ramseyIdeal = ramseyPairsFun.generatedIdeal := by rfl

@[simp, grind =] lemma mem_ramseyIdeal_iff {S : Set NatPair} :
    S ∈ ramseyIdeal ↔ ∀ D : Set ℕ, D.Infinite → ¬ (pairSubsets D ⊆ S) := by
  rw [ramseyIdeal_def, PartitionRegularFun.mem_generatedIdeal_iff]
  refine ⟨fun h D hD hsub ↦ h ⟨⟨D, hD⟩, by simp⟩ ?_, fun h F hsub ↦ ?_⟩
  · rwa [toFun_ramseyPairsFun, coe_pairSubsetsInf, InfiniteSubset.coe_mk]
  · rw [toFun_ramseyPairsFun, coe_pairSubsetsInf] at hsub
    exact h F.1 F.1.infinite hsub

/-- A subset `S ⊆ [ℕ]^2` is `ℛ`-positive iff it contains `[D]^2` for some infinite `D ⊆ ℕ`. -/
lemma notMem_ramseyIdeal_iff {S : Set NatPair} :
    S ∉ ramseyIdeal ↔ ∃ D : Set ℕ, D.Infinite ∧ pairSubsets D ⊆ S := by
  rw [mem_ramseyIdeal_iff]; push Not; rfl

/-- The Ramsey pairs function `r : [ℕ]^ω → [[ℕ]^2]^ω` is continuous. -/
@[continuity, fun_prop]
theorem continuous_toFun_ramseyPairsFun : Continuous ramseyPairsFun.toFun := by
  rw [InfiniteSubset.continuous_iff_forall_continuous_toCantor]; intro p
  obtain ⟨i, j, hij, rfl⟩ := p.exists_lt_eq
  have heq : (fun F : ramseyPairsFun.domain ↦
      (ramseyPairsFun.toFun F).toCantor (NatPair.ofLt hij)) =
      fun F ↦ F.1.toCantor i && F.1.toCantor j := by
    ext F; rw [Bool.eq_iff_iff, InfiniteSubset.toCantor_eq_true_iff, toFun_ramseyPairsFun,
      mem_pairSubsetsInf_iff, NatPair.val_ofLt]
    simp only [Finset.coe_pair, Set.insert_subset_iff, Set.singleton_subset_iff,
      SetLike.mem_coe, Bool.and_eq_true, InfiniteSubset.toCantor_eq_true_iff]
  rw [heq]
  exact (continuous_of_discreteTopology (f := fun b : Bool × Bool ↦ b.1 && b.2)).comp
    (((InfiniteSubset.continuous_toCantor_apply i).comp continuous_subtype_val).prodMk
      ((InfiniteSubset.continuous_toCantor_apply j).comp continuous_subtype_val))

/-- The Ramsey pairs function `r : [ℕ]^ω → [[ℕ]^2]^ω` is Borel measurable. -/
@[fun_prop]
theorem measurable_toFun_ramseyPairsFun : Measurable ramseyPairsFun.toFun :=
  continuous_toFun_ramseyPairsFun.measurable

/-- The domain `[ℕ]^ω` of `ramseyPairsFun` is an analytic subset of `[ℕ]^ω`. -/
theorem analyticSet_domain_ramseyPairsFun : MeasureTheory.AnalyticSet ramseyPairsFun.domain := by
  rw [domain_ramseyPairsFun]; exact isClosed_univ.analyticSet

/-- The Ramsey coideal `ℛ⁺` is an analytic subset of `[[ℕ]^2]^ω`. -/
theorem analyticSet_coideal_ramseyIdeal : MeasureTheory.AnalyticSet ramseyIdeal.coideal := by
  let S : Set (InfiniteSubset NatPair × InfiniteSubset ℕ) :=
    {q | ∀ p : NatPair, (p.1 : Set ℕ) ⊆ q.2 → p ∈ q.1}
  have himg : ramseyIdeal.coideal = Prod.fst '' S := by
    ext G; rw [SetIdeal.mem_coideal_iff, notMem_ramseyIdeal_iff]
    exact ⟨fun ⟨D, hD, hsub⟩ ↦ ⟨(G, ⟨D, hD⟩), fun p hp ↦ hsub hp, rfl⟩,
      fun ⟨q, hq, hfst⟩ ↦ ⟨q.2, q.2.infinite, fun p hp ↦ hfst ▸ hq p hp⟩⟩
  have hS_closed : IsClosed S := by
    have hEq : S = ⋂ p : NatPair, {q : InfiniteSubset NatPair × InfiniteSubset ℕ |
        (p.1 : Set ℕ) ⊆ q.2 → p ∈ q.1} := by ext q; simp [S]
    rw [hEq]; refine isClosed_iInter fun p ↦ ?_
    obtain ⟨i, j, hij, rfl⟩ := p.exists_lt_eq
    have hslice : {q : InfiniteSubset NatPair × InfiniteSubset ℕ |
        ((NatPair.ofLt hij).1 : Set ℕ) ⊆ q.2 → NatPair.ofLt hij ∈ q.1} =
        (Prod.snd ⁻¹' {D : InfiniteSubset ℕ | i ∉ D}) ∪
        (Prod.snd ⁻¹' {D : InfiniteSubset ℕ | j ∉ D}) ∪
        (Prod.fst ⁻¹' {G : InfiniteSubset NatPair | NatPair.ofLt hij ∈ G}) := by
      ext q; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_preimage, NatPair.val_ofLt,
        Finset.coe_pair, Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]; tauto
    rw [hslice]
    exact (((InfiniteSubset.isClosed_setOf_notMem i).preimage continuous_snd).union
      ((InfiniteSubset.isClosed_setOf_notMem j).preimage continuous_snd)).union
      ((InfiniteSubset.isClosed_setOf_mem (NatPair.ofLt hij)).preimage continuous_fst)
  exact himg ▸ hS_closed.analyticSet.image_of_continuous continuous_fst

/-- The Ramsey pairs function `ramseyPairsFun` satisfies property `P⁻`. -/
theorem isPMinus_ramseyPairsFun : ramseyPairsFun.IsPMinus := by
  classical
  rw [PartitionRegularFun.isPMinus_iff]
  intro A _ hpos hdiff
  rw [← ramseyIdeal_def] at hpos hdiff
  obtain ⟨D₀, hD₀_inf, hD₀_sub⟩ := notMem_ramseyIdeal_iff.mp (hpos 0)
  have hstep : ∀ n (D : InfiniteSubset ℕ), pairSubsets (D : Set ℕ) ⊆ A n →
      ∃ E : InfiniteSubset ℕ, (E : Set ℕ) ⊆ D ∧ pairSubsets (E : Set ℕ) ⊆ A (n + 1) := by
    intro n D hD
    obtain ⟨E, hED, hEA | hEdiff⟩ := exists_infiniteSubset_pairSubsets_subset_or D
      (A (n + 1)) (A n \ A (n + 1))
      (hD.trans fun x hx ↦ by by_cases hx' : x ∈ A (n + 1) <;> simp [hx, hx'])
    · exact ⟨E, hED, hEA⟩
    · exfalso; exact mem_ramseyIdeal_iff.mp (hdiff n) E.1 E.infinite hEdiff
  let seq : ∀ n : ℕ, {D : InfiniteSubset ℕ // pairSubsets (D : Set ℕ) ⊆ A n} :=
    Nat.rec ⟨⟨D₀, hD₀_inf⟩, hD₀_sub⟩ fun n s ↦
      ⟨(hstep n s.1 s.2).choose, (hstep n s.1 s.2).choose_spec.2⟩
  let D : ℕ → InfiniteSubset ℕ := fun n ↦ (seq n).1
  have hD_anti : Antitone (fun n ↦ (D n : Set ℕ)) :=
    antitone_nat_of_succ_le fun n ↦ (hstep n (seq n).1 (seq n).2).choose_spec.1
  let d : ℕ → ℕ := Nat.rec (D 0).nonempty.some fun n dn ↦
    ((D (n + 1)).sdiffFinset (Finset.range (dn + 1))).nonempty.some
  have hd_mem : ∀ n, d n ∈ D n := fun n ↦ match n with
    | 0 => (D 0).nonempty.some_mem
    | n + 1 => (InfiniteSubset.mem_sdiffFinset.mp
        (((D (n + 1)).sdiffFinset (Finset.range (d n + 1))).nonempty.some_mem)).1
  have hd_strict : StrictMono d := strictMono_nat_of_lt_succ fun n ↦ Nat.lt_of_not_ge fun hle ↦
    (InfiniteSubset.mem_sdiffFinset.mp (((D (n + 1)).sdiffFinset
      (Finset.range (d n + 1))).nonempty.some_mem)).2 (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
  refine ⟨⟨⟨Set.range d, Set.infinite_range_of_injective hd_strict.injective⟩,
    show _ ∈ ramseyPairsFun.domain from Set.mem_univ _⟩, fun n ↦ ?_⟩
  rw [PartitionRegularFun.subsetsMod_iff]
  refine ⟨(Finset.range n).image d, fun p hp ↦ ?_⟩
  obtain ⟨i, j, hij, rfl⟩ := p.exists_lt_eq
  rw [toFun_ramseyPairsFun, coe_pairSubsetsInf, PartitionRegularFun.coe_sdiffSub,
    InfiniteSubset.coe_sdiffFinset, InfiniteSubset.coe_mk, mem_pairSubsets_ofLt_iff] at hp
  obtain ⟨⟨⟨m₁, rfl⟩, hm₁K⟩, ⟨⟨m₂, rfl⟩, hm₂K⟩⟩ := hp
  have hle : ∀ {m}, d m ∉ ((Finset.range n).image d : Set ℕ) → n ≤ m := fun {m} hm ↦ by
    by_contra hlt
    exact hm (Finset.mem_coe.mpr (Finset.mem_image_of_mem d (Finset.mem_range.mpr (by omega))))
  exact (seq n).2 ((mem_pairSubsets_ofLt_iff hij).mpr
    ⟨hD_anti (hle hm₁K) (hd_mem m₁), hD_anti (hle hm₂K) (hd_mem m₂)⟩)

private lemma factorization_two_two_pow_mul_odd (k t : ℕ) :
    (2 ^ k * (2 * t + 1)).factorization 2 = k := by
  have hpow : (2 ^ k : ℕ) ≠ 0 := by positivity
  rw [Nat.factorization_mul hpow (Nat.succ_ne_zero _), Finsupp.coe_add, Pi.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ 2 * t + 1), add_zero]

private lemma infinite_setOf_succ_factorization_two_eq (k : ℕ) :
    {m : ℕ | (m + 1).factorization 2 = k}.Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun t : ℕ ↦ 2 ^ k * (2 * t + 1) - 1) (fun t₁ t₂ h ↦ ?_) fun t ↦ ?_
  · dsimp only at h
    have hpos₁ : 1 ≤ 2 ^ k * (2 * t₁ + 1) := Nat.mul_pos (by positivity) (by omega)
    have hpos₂ : 1 ≤ 2 ^ k * (2 * t₂ + 1) := Nat.mul_pos (by positivity) (by omega)
    have hodd : 2 * t₁ + 1 = 2 * t₂ + 1 :=
      mul_left_cancel₀ (by positivity : (2 ^ k : ℕ) ≠ 0) (by omega)
    omega
  · have hpos : 1 ≤ 2 ^ k * (2 * t + 1) := Nat.mul_pos (by positivity) (by omega)
    change (2 ^ k * (2 * t + 1) - 1 + 1).factorization 2 = k
    rw [Nat.sub_add_cancel hpos]; exact factorization_two_two_pow_mul_odd k t

/-- The Ramsey pairs function `ramseyPairsFun` does not satisfy property `P⁺`. -/
theorem not_isPPlus_ramseyPairsFun : ¬ ramseyPairsFun.IsPPlus := by
  rw [PartitionRegularFun.isPPlus_iff]
  push Not
  let P : ℕ → Set ℕ := fun k ↦ {m : ℕ | (m + 1).factorization 2 = k}
  let A : ℕ → Set NatPair := fun n ↦ ⋃ k ≥ n, pairSubsets (P k)
  refine ⟨A, fun m n hmn p hp ↦ ?_, fun n ↦ ?_, fun F ↦ ?_⟩
  · simp only [A, Set.mem_iUnion] at hp ⊢
    obtain ⟨k, hnk, hpk⟩ := hp; exact ⟨k, hmn.trans hnk, hpk⟩
  · rw [← ramseyIdeal_def, notMem_ramseyIdeal_iff]
    exact ⟨P n, infinite_setOf_succ_factorization_two_eq n,
      fun p hp ↦ Set.mem_iUnion₂.mpr ⟨n, le_rfl, hp⟩⟩
  · by_contra! hsub
    obtain ⟨K₀, hK₀⟩ := PartitionRegularFun.subsetsMod_iff.mp (hsub 0)
    obtain ⟨a, ha⟩ := (F.1.sdiffFinset K₀).nonempty
    rw [SetLike.mem_coe, InfiniteSubset.mem_sdiffFinset] at ha
    let k : ℕ := (a + 1).factorization 2
    have hpair_eq : ∀ {u v : ℕ} (huv : u < v),
        u ∈ (F.1 : Set ℕ) \ K₀ → v ∈ (F.1 : Set ℕ) \ K₀ → ∃ j, u ∈ P j ∧ v ∈ P j := by
      intro u v huv hu hv
      have hp : NatPair.ofLt huv ∈ A 0 := hK₀ (by
        rw [toFun_ramseyPairsFun, coe_pairSubsetsInf, PartitionRegularFun.coe_sdiffSub,
          InfiniteSubset.coe_sdiffFinset, mem_pairSubsets_ofLt_iff]; exact ⟨hu, hv⟩)
      obtain ⟨j, -, hj⟩ := Set.mem_iUnion₂.mp hp; rw [mem_pairSubsets_ofLt_iff] at hj; exact ⟨j, hj⟩
    have hsub_Pk : ∀ b ∈ F.1.sdiffFinset (K₀ ∪ {a}), b ∈ P k := fun b hb ↦ by
      rw [InfiniteSubset.mem_sdiffFinset, Finset.mem_union, Finset.mem_singleton, not_or] at hb
      have hbK₀ : b ∈ (F.1 : Set ℕ) \ K₀ := ⟨SetLike.mem_coe.mpr hb.1, hb.2.1⟩
      rcases lt_or_gt_of_ne (Ne.symm hb.2.2) with hab | hba
      · obtain ⟨j, hja, hjb⟩ := hpair_eq hab ha hbK₀; have hkj : k = j := hja; exact hkj ▸ hjb
      · obtain ⟨j, hjb, hja⟩ := hpair_eq hba hbK₀ ha; have hkj : k = j := hja; exact hkj ▸ hjb
    obtain ⟨K₁, hK₁⟩ := PartitionRegularFun.subsetsMod_iff.mp (hsub (k + 1))
    let Ftail := F.1.sdiffFinset (K₀ ∪ {a} ∪ K₁)
    obtain ⟨x, hx⟩ := Ftail.nonempty
    obtain ⟨y, hy⟩ := (Ftail.sdiffFinset (Finset.range (x + 1))).nonempty
    have hxy : x < y := by
      have hyr := (InfiniteSubset.mem_sdiffFinset.mp hy).2; rw [Finset.mem_range] at hyr; omega
    have hx' := InfiniteSubset.mem_sdiffFinset.mp hx
    have hy' := InfiniteSubset.mem_sdiffFinset.mp (InfiniteSubset.mem_sdiffFinset.mp hy).1
    have hxPk : x ∈ P k := hsub_Pk x
      (InfiniteSubset.mem_sdiffFinset.mpr ⟨hx'.1, fun h ↦ hx'.2 (Finset.mem_union_left _ h)⟩)
    have hp₁ : NatPair.ofLt hxy ∈ A (k + 1) := hK₁ (by
      rw [toFun_ramseyPairsFun, coe_pairSubsetsInf, PartitionRegularFun.coe_sdiffSub,
        InfiniteSubset.coe_sdiffFinset, mem_pairSubsets_ofLt_iff]
      exact ⟨⟨hx'.1, fun h ↦ hx'.2 (Finset.mem_union_right _ h)⟩,
        ⟨hy'.1, fun h ↦ hy'.2 (Finset.mem_union_right _ h)⟩⟩)
    obtain ⟨j, hkj, hj⟩ := Set.mem_iUnion₂.mp hp₁
    rw [mem_pairSubsets_ofLt_iff] at hj; have heq : k = j := hxPk.symm.trans hj.1; omega

end Papers.arxiv_2601_12187
