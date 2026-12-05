module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Takayuki Kuriyama, "Additive Bases from Primitive Dyck Words: Regular Underapproximations,
Motzkin Coding, and Digit Lifting", arXiv:2607.23521 (v1), https://arxiv.org/abs/2607.23521.
Original paper copyright (c) 2026 Takayuki Kuriyama, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2607_23521/README.md. -/

public import Papers.arxiv_2607_23521.Classification
public import Papers.arxiv_2607_23521.RecurringObstruction

/-!
# Asymptotic Optimality and Exact Additive Orders

This module combines the recurring generation-gap obstruction with the five-summand covering for
`Pset` and the exact six-summand classification to determine the exact asymptotic additive orders
of `Pset` and `NpD`, prove that infinitely many multiples of `4` require five primitive Dyck
summands, and establish exact asymptotic optimality (`h_asym = 6` with `r(10 * 4^(k + 1) - 6) = 6`
for all `k ≥ 2`) from `arXiv:2607.23521v1`. All declarations live in
`namespace Papers.arxiv_2607_23521`.

## Main declarations

- `Pset_isAsymptoticAddBasisOfOrder_five`, `insert_zero_Pset_isAsymptoticAddBasisOfOrder_five`,
  `boundedSumset_four_Pset_compl_infinite`, `boundedSumset_three_Pset_compl_infinite`,
  `not_insert_zero_Pset_isAsymptoticAddBasisOfOrder_of_le_four`,
  `not_Pset_isAsymptoticAddBasisOfOrder_of_le_four`, `Pset_exact_asymptotic_order_five`,
  `insert_zero_Pset_exact_asymptotic_order_five`, `cor_orderfive`: exact asymptotic additive order
  `5` of `Pset` (stated both via `Set.IsAsymptoticAddBasisOfOrder` and bounded sumsets `F_k(Pset)`).
- `multiplesOfFourSeq`, `multiplesOfFourSeq_def`, `multiplesOfFourSeq_eq_four_mul`,
  `multiplesOfFourSeq_strictMono`, `repCount_multiplesOfFourSeq`,
  `infinite_multiples_of_four_repCount_eq_five`: the sequence `M_k = 10 * 4^(k + 1) - 8` satisfies
  `r(M_k) = 5` for all `k ≥ 3`.
- `asymptoticSeq`, `asymptoticSeq_def`, `asymptoticSeq_eq_four_mul_add_two`,
  `asymptoticSeq_strictMono`, `repCount_asymptoticSeq`, `asymptoticOrderSet`,
  `asymptoticOrderSet_def`, `hAsym`, `hAsym_def`, `isLeast_asymptoticOrderSet_six`,
  `hAsym_eq_six`, `asymptotic_order`, `NpD_exact_relative_asymptotic_order_six`: exact relative
  asymptotic order `h_asym = 6` and `r(10 * 4^(k + 1) - 6) = 6` for all `k ≥ 2`.
- `repCount_four_mul_le_five_of_ge_212`: eventual five-summand upper bound `r(4 * n) ≤ 5` for
  all `n ≥ 212` (contrasting the two even residue classes modulo `4`).

## Source correspondence

- `primitive_dyck_tkuriyama_arxiv.tex` (`arXiv:2607.23521v1`):
  - Section 1 (, lines 180–192) and Section 6 (lines 1379–1396):
    `asymptoticSeq`, `repCount_asymptoticSeq`, `asymptoticOrderSet`, `hAsym`,
    `isLeast_asymptoticOrderSet_six`, `hAsym_eq_six`, `asymptotic_order`,
    `NpD_exact_relative_asymptotic_order_six`.
  - Section 6 (, lines 1336–1349): `Pset_isAsymptoticAddBasisOfOrder_five`,
    `insert_zero_Pset_isAsymptoticAddBasisOfOrder_five`, `boundedSumset_four_Pset_compl_infinite`,
    `boundedSumset_three_Pset_compl_infinite`, `Pset_exact_asymptotic_order_five`,
    `insert_zero_Pset_exact_asymptotic_order_five`, `cor_orderfive`.
  - Section 6 (, lines 1351–1377): `multiplesOfFourSeq`,
    `repCount_multiplesOfFourSeq`, `infinite_multiples_of_four_repCount_eq_five`.
  - Section 6 (Remark on the two residue classes, lines 1398–1406):
    `repCount_four_mul_le_five_of_ge_212`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_23521

open scoped Pointwise

/-! ### 1. Exact Asymptotic Additive Order Five of `Pset` -/

/-- `Pset` is an asymptotic additive basis of order `5` (exact `5`-fold sumset `5 • Pset` contains
`Set.Ici 215`). -/
theorem Pset_isAsymptoticAddBasisOfOrder_five : Pset.IsAsymptoticAddBasisOfOrder 5 := by
  rw [Set.isAsymptoticAddBasisOfOrder_iff_eventually, Filter.eventually_atTop]
  exact ⟨215, fun _ hn ↦ Ici_215_subset_five_Pset hn⟩

/-- `insert 0 Pset` is an asymptotic additive basis of order `5` (equivalently,
`Set.Ici 212 ⊆ boundedSumset 5 Pset`). -/
theorem insert_zero_Pset_isAsymptoticAddBasisOfOrder_five :
    (insert 0 Pset).IsAsymptoticAddBasisOfOrder 5 := by
  rw [Set.isAsymptoticAddBasisOfOrder_iff_eventually, Filter.eventually_atTop]
  refine ⟨212, fun n hn ↦ ?_⟩
  rw [nsmul_insert_zero_eq_boundedSumset]
  exact Ici_212_subset_boundedSumset_five_Pset hn

/-- `boundedSumset 4 Pset` omits infinitely many nonnegative integers (witnessed by
`obstructionSeq k = 10 * 4^k - 2` for `k ≥ 2`). -/
theorem boundedSumset_four_Pset_compl_infinite : (Set.univ \ boundedSumset 4 Pset).Infinite := by
  refine Set.Infinite.mono (s := Set.range (fun n : ℕ ↦ obstructionSeq (n + 2))) ?_ ?_
  · rintro _ ⟨n, rfl⟩
    exact ⟨Set.mem_univ _, obstructionSeq_notMem_boundedSumset_four (by omega)⟩
  · refine Set.infinite_range_of_injective ?_
    intro a b hab
    have h := obstructionSeq_strictMono.injective hab
    omega

/-- `boundedSumset 3 Pset` omits infinitely many nonnegative integers. -/
theorem boundedSumset_three_Pset_compl_infinite : (Set.univ \ boundedSumset 3 Pset).Infinite :=
  boundedSumset_four_Pset_compl_infinite.mono
    (Set.sdiff_subset_sdiff_right (boundedSumset_mono (by decide : 3 ≤ 4) Pset))

/-- For `h ≤ 4`, `insert 0 Pset` is not an asymptotic additive basis of order `h`. -/
theorem not_insert_zero_Pset_isAsymptoticAddBasisOfOrder_of_le_four {h : ℕ} (hh : h ≤ 4) :
    ¬ (insert 0 Pset).IsAsymptoticAddBasisOfOrder h := by
  rw [Set.isAsymptoticAddBasisOfOrder_def, nsmul_insert_zero_eq_boundedSumset]
  intro hfin
  exact boundedSumset_four_Pset_compl_infinite
    (hfin.subset (Set.sdiff_subset_sdiff_right (boundedSumset_mono hh Pset)))

/-- For `h ≤ 4`, `Pset` is not an asymptotic additive basis of order `h`. -/
theorem not_Pset_isAsymptoticAddBasisOfOrder_of_le_four {h : ℕ} (hh : h ≤ 4) :
    ¬ Pset.IsAsymptoticAddBasisOfOrder h := by
  intro hbasis
  exact not_insert_zero_Pset_isAsymptoticAddBasisOfOrder_of_le_four hh
    (hbasis.mono (Set.subset_insert 0 Pset))

/-- `5` is the least asymptotic additive basis order of `Pset`. -/
theorem Pset_exact_asymptotic_order_five :
    IsLeast {h : ℕ | Pset.IsAsymptoticAddBasisOfOrder h} 5 := by
  refine ⟨Pset_isAsymptoticAddBasisOfOrder_five, fun h hh ↦ ?_⟩
  by_contra hlt
  exact not_Pset_isAsymptoticAddBasisOfOrder_of_le_four (by omega) hh

/-- `5` is the least asymptotic additive basis order of `insert 0 Pset` (sums of at most `h`
elements of `Pset`). -/
theorem insert_zero_Pset_exact_asymptotic_order_five :
    IsLeast {h : ℕ | (insert 0 Pset).IsAsymptoticAddBasisOfOrder h} 5 := by
  refine ⟨insert_zero_Pset_isAsymptoticAddBasisOfOrder_five, fun h hh ↦ ?_⟩
  by_contra hlt
  exact not_insert_zero_Pset_isAsymptoticAddBasisOfOrder_of_le_four (by omega) hh

/-- `Pset` has exact asymptotic additive order `5` (both for exact and bounded sumsets), with
`Set.Ici 212 ⊆ boundedSumset 5 Pset`, while `boundedSumset 4 Pset` and `boundedSumset 3 Pset` each
omit infinitely many integers. -/
theorem cor_orderfive :
    IsLeast {h : ℕ | Pset.IsAsymptoticAddBasisOfOrder h} 5 ∧
    IsLeast {h : ℕ | (insert 0 Pset).IsAsymptoticAddBasisOfOrder h} 5 ∧
    Set.Ici 212 ⊆ boundedSumset 5 Pset ∧
    (Set.univ \ boundedSumset 4 Pset).Infinite ∧
    (Set.univ \ boundedSumset 3 Pset).Infinite :=
  ⟨Pset_exact_asymptotic_order_five, insert_zero_Pset_exact_asymptotic_order_five,
   Ici_212_subset_boundedSumset_five_Pset, boundedSumset_four_Pset_compl_infinite,
   boundedSumset_three_Pset_compl_infinite⟩

/-! ### 2. Multiples of Four Requiring Five Summands -/

/-- Eventual five-summand upper bound for multiples of `4`: every `n ≥ 212` satisfies
`repCount (4 * n) ≤ 5`. -/
theorem repCount_four_mul_le_five_of_ge_212 {n : ℕ} (hn : 212 ≤ n) :
    repCount (4 * n) ≤ 5 := by
  have heven : Even (4 * n) := ⟨2 * n, by ring⟩
  rw [repCount_le_iff_mem_boundedSumset heven 5]
  have hmem : n ∈ boundedSumset 5 Pset := Ici_212_subset_boundedSumset_five_Pset hn
  rw [mem_boundedSumset_iff_exists_fin_sum] at hmem ⊢
  obtain ⟨j, hj5, x, hx, hsum⟩ := hmem
  refine ⟨j, hj5, fun i ↦ 4 * x i, fun i ↦ four_mul_mem_NpDPos_of_mem_Pset (hx i), ?_⟩
  rw [← Finset.mul_sum, hsum]

/-- The infinite sequence `M_k = 10 * 4^(k + 1) - 8` of multiples of `4` requiring five positive
primitive Dyck summands. -/
def multiplesOfFourSeq (k : ℕ) : ℕ :=
  10 * 4 ^ (k + 1) - 8

/-- Definitional equality for `multiplesOfFourSeq`. -/
theorem multiplesOfFourSeq_def (k : ℕ) : multiplesOfFourSeq k = 10 * 4 ^ (k + 1) - 8 :=
  rfl

/-- Exact scaling relation `M_k = 4 * x_k`. -/
theorem multiplesOfFourSeq_eq_four_mul (k : ℕ) :
    multiplesOfFourSeq k = 4 * obstructionSeq k := by
  rw [multiplesOfFourSeq_def, obstructionSeq_def]
  have hpow : 4 ^ (k + 1) = 4 * 4 ^ k := by ring
  have hge : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
  rw [hpow]
  omega

/-- `multiplesOfFourSeq` is strictly increasing. -/
theorem multiplesOfFourSeq_strictMono : StrictMono multiplesOfFourSeq := by
  intro a b hab
  rw [multiplesOfFourSeq_eq_four_mul, multiplesOfFourSeq_eq_four_mul]
  exact Nat.mul_lt_mul_of_pos_left (obstructionSeq_strictMono hab) (by decide)

/-- For every `k ≥ 3`, `M_k = 10 * 4^(k + 1) - 8` satisfies `repCount (M_k) = 5`. -/
theorem repCount_multiplesOfFourSeq {k : ℕ} (hk : 3 ≤ k) :
    repCount (multiplesOfFourSeq k) = 5 := by
  rw [multiplesOfFourSeq_eq_four_mul]
  have hle5 : repCount (4 * obstructionSeq k) ≤ 5 :=
    repCount_four_mul_le_five_of_ge_212 (ge_212_obstructionSeq hk)
  have hnot4 : ¬ repCount (4 * obstructionSeq k) ≤ 4 := by
    rw [repCount_four_mul_le_four_iff]
    rintro ((h4 | ⟨q, hq, hqeq⟩) | h2)
    · exact obstructionSeq_notMem_boundedSumset_four (by omega) h4
    · dsimp only at hqeq
      have hq' : q = obstructionSeq k - 1 := by omega
      subst hq'
      exact obstructionSeq_sub_one_notMem_boundedSumset_two (by omega) hq
    · have h3 := three_le_obstructionSeq (by omega : 1 ≤ k)
      have h2' : obstructionSeq k = 2 := h2
      omega
  omega

/-- Infinitely many positive multiples of `4` satisfy `repCount N = 5`. -/
theorem infinite_multiples_of_four_repCount_eq_five :
    {N : ℕ | 4 ∣ N ∧ 0 < N ∧ repCount N = 5}.Infinite := by
  refine Set.Infinite.mono (s := Set.range (fun n : ℕ ↦ multiplesOfFourSeq (n + 3))) ?_ ?_
  · rintro _ ⟨n, rfl⟩
    dsimp only
    refine ⟨?_, ?_, repCount_multiplesOfFourSeq (by omega)⟩
    · rw [multiplesOfFourSeq_eq_four_mul]
      exact ⟨obstructionSeq (n + 3), rfl⟩
    · rw [multiplesOfFourSeq_eq_four_mul]
      have h3 := three_le_obstructionSeq (by omega : 1 ≤ n + 3)
      omega
  · refine Set.infinite_range_of_injective ?_
    intro a b hab
    have h := multiplesOfFourSeq_strictMono.injective hab
    omega

/-! ### 3. Asymptotic Optimality -/

/-- The infinite sequence `N_k = 10 * 4^(k + 1) - 6` requiring six positive primitive Dyck
summands. -/
def asymptoticSeq (k : ℕ) : ℕ :=
  10 * 4 ^ (k + 1) - 6

/-- Definitional equality for `asymptoticSeq`. -/
theorem asymptoticSeq_def (k : ℕ) : asymptoticSeq k = 10 * 4 ^ (k + 1) - 6 :=
  rfl

/-- Exact relation `N_k = 4 * x_k + 2`. -/
theorem asymptoticSeq_eq_four_mul_add_two (k : ℕ) :
    asymptoticSeq k = 4 * obstructionSeq k + 2 := by
  rw [asymptoticSeq_def, obstructionSeq_def]
  have hpow : 4 ^ (k + 1) = 4 * 4 ^ k := by ring
  have hge : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
  rw [hpow]
  omega

/-- `asymptoticSeq` is strictly increasing. -/
theorem asymptoticSeq_strictMono : StrictMono asymptoticSeq := by
  intro a b hab
  rw [asymptoticSeq_eq_four_mul_add_two, asymptoticSeq_eq_four_mul_add_two]
  have hlt := obstructionSeq_strictMono hab
  omega

/-- For every `k ≥ 2`, `N_k = 10 * 4^(k + 1) - 6` is not one of the eleven exceptional integers
exceeding six summands. -/
theorem asymptoticSeq_not_exceptional {k : ℕ} (hk : 2 ≤ k) :
    asymptoticSeq k ≠ 46 ∧ asymptoticSeq k ∉ exceptionalSetSeven := by
  rw [asymptoticSeq_def, mem_exceptionalSetSeven_iff]
  rcases eq_or_lt_of_le hk with rfl | hgt
  · decide
  · have hpow : 4 ^ 4 ≤ 4 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hge : 2554 ≤ 10 * 4 ^ (k + 1) - 6 := by
      have h4 : 4 ^ 4 = 256 := by decide
      omega
    omega

/-- For every `k ≥ 2`, `N_k = 10 * 4^(k + 1) - 6` satisfies `repCount (N_k) = 6`. -/
theorem repCount_asymptoticSeq {k : ℕ} (hk : 2 ≤ k) :
    repCount (asymptoticSeq k) = 6 := by
  have heven : Even (asymptoticSeq k) := by
    rw [asymptoticSeq_eq_four_mul_add_two]
    exact ⟨2 * obstructionSeq k + 1, by ring⟩
  have hpos : 0 < asymptoticSeq k := by
    rw [asymptoticSeq_eq_four_mul_add_two]
    omega
  have hnotexc := asymptoticSeq_not_exceptional hk
  have hle6 : repCount (asymptoticSeq k) ≤ 6 :=
    repCount_le_six_of_not_exceptional heven hpos hnotexc.1 hnotexc.2
  have hnot5 : ¬ repCount (asymptoticSeq k) ≤ 5 := by
    rw [asymptoticSeq_eq_four_mul_add_two,
      repCount_le_five_of_mod4_eq_two_iff (three_le_obstructionSeq (by omega : 1 ≤ k))]
    rintro (h4 | ⟨q, hq, hqeq⟩)
    · exact obstructionSeq_notMem_boundedSumset_four hk h4
    · dsimp only at hqeq
      have hq' : q = obstructionSeq k - 1 := by omega
      subst hq'
      exact obstructionSeq_sub_one_notMem_boundedSumset_two hk hq
  omega

/-- The set of integers `h` bounding `repCount N` for all sufficiently large positive even `N`. -/
def asymptoticOrderSet : Set ℕ :=
  {h : ℕ | ∃ T : ℕ, ∀ N : ℕ, Even N → 0 < N → T ≤ N → repCount N ≤ h}

/-- Definitional equality for `asymptoticOrderSet`. -/
theorem asymptoticOrderSet_def :
    asymptoticOrderSet = {h : ℕ | ∃ T : ℕ, ∀ N : ℕ, Even N → 0 < N → T ≤ N → repCount N ≤ h} :=
  rfl

/-- The eventual additive order `h_asym = min {h : ∀ᶠ even N, r(N) ≤ h}`. -/
noncomputable def hAsym : ℕ :=
  sInf asymptoticOrderSet

/-- Definitional equality for `hAsym`. -/
theorem hAsym_def : hAsym = sInf asymptoticOrderSet :=
  rfl

/-- `6` is the least element of `asymptoticOrderSet`. -/
theorem isLeast_asymptoticOrderSet_six : IsLeast asymptoticOrderSet 6 := by
  refine ⟨⟨848, fun N heven _ hge ↦ repCount_le_six_of_even_ge_848 heven hge⟩, ?_⟩
  rintro h ⟨T, hT⟩
  let k : ℕ := max 2 T
  have hk2 : 2 ≤ k := le_max_left 2 T
  have hTk : T ≤ asymptoticSeq k := by
    have h4k : k < 4 ^ (k + 1) :=
      lt_of_lt_of_le (Nat.lt_pow_self (by decide : 1 < 4))
        (Nat.pow_le_pow_right (by decide) (Nat.le_succ k))
    have hkT : T ≤ k := le_max_right 2 T
    rw [asymptoticSeq_def]
    omega
  have heven : Even (asymptoticSeq k) := by
    rw [asymptoticSeq_eq_four_mul_add_two]
    exact ⟨2 * obstructionSeq k + 1, by ring⟩
  have hpos : 0 < asymptoticSeq k := by
    rw [asymptoticSeq_eq_four_mul_add_two]
    omega
  have hle := hT (asymptoticSeq k) heven hpos hTk
  rw [repCount_asymptoticSeq hk2] at hle
  exact hle

/-- Exact asymptotic order `h_asym = 6`. -/
theorem hAsym_eq_six : hAsym = 6 :=
  isLeast_asymptoticOrderSet_six.csInf_eq

/-- Exact asymptotic optimality: `h_asym = 6`, `6` is the least element of `asymptoticOrderSet`,
and `repCount (10 * 4^(k + 1) - 6) = 6` for every `k ≥ 2`. -/
theorem asymptotic_order :
    hAsym = 6 ∧
    IsLeast asymptoticOrderSet 6 ∧
    ∀ k : ℕ, 2 ≤ k → repCount (asymptoticSeq k) = 6 :=
  ⟨hAsym_eq_six, isLeast_asymptoticOrderSet_six, fun _ hk ↦ repCount_asymptoticSeq hk⟩

/-- `NpD` is a relative asymptotic additive basis of exact order `6` for `evenNatSet = 2ℕ₀`. -/
theorem NpD_exact_relative_asymptotic_order_six :
    IsExactRelativeAsymptoticAddBasisOfOrder NpD evenNatSet 6 := by
  rw [isExactRelativeAsymptoticAddBasisOfOrder_succ_iff]
  constructor
  · rw [isRelativeAsymptoticAddBasisOfOrder_iff_exists_threshold]
    refine ⟨NpD_subset_evenNatSet, 848, fun N hge hN ↦ ?_⟩
    have heven : Even N := mem_evenNatSet_iff.mp hN
    have hmem : N ∈ 6 • NpD :=
      (repCount_le_iff_mem_nsmul_NpD heven 6).mp (repCount_le_six_of_even_ge_848 heven hge)
    exact nsmul_subset_boundedSumset le_rfl NpD hmem
  · rw [isRelativeAsymptoticAddBasisOfOrder_iff_exists_threshold]
    rintro ⟨_, T, hT⟩
    let k : ℕ := max 2 T
    have hk2 : 2 ≤ k := le_max_left 2 T
    have hTk : T ≤ asymptoticSeq k := by
      have h4k : k < 4 ^ (k + 1) :=
        lt_of_lt_of_le (Nat.lt_pow_self (by decide : 1 < 4))
          (Nat.pow_le_pow_right (by decide) (Nat.le_succ k))
      have hkT : T ≤ k := le_max_right 2 T
      rw [asymptoticSeq_def]
      omega
    have heven : Even (asymptoticSeq k) := by
      rw [asymptoticSeq_eq_four_mul_add_two]
      exact ⟨2 * obstructionSeq k + 1, by ring⟩
    have hmem : asymptoticSeq k ∈ boundedSumset 5 NpD :=
      hT (asymptoticSeq k) hTk (mem_evenNatSet_iff.mpr heven)
    have h5 : asymptoticSeq k ∈ 5 • NpD := by
      rw [← nsmul_insert_zero_eq_boundedSumset, Set.insert_eq_of_mem zero_mem_NpD] at hmem
      exact hmem
    have hle5 : repCount (asymptoticSeq k) ≤ 5 :=
      (repCount_le_iff_mem_nsmul_NpD heven 5).mpr h5
    have heq6 := repCount_asymptoticSeq hk2
    omega

end Papers.arxiv_2607_23521
