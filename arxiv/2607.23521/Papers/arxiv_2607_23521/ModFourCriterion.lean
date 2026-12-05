module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Takayuki Kuriyama, "Additive Bases from Primitive Dyck Words: Regular Underapproximations,
Motzkin Coding, and Digit Lifting", arXiv:2607.23521 (v1), https://arxiv.org/abs/2607.23521.
Original paper copyright (c) 2026 Takayuki Kuriyama, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2607_23521/README.md. -/

public import Papers.arxiv_2607_23521.Preliminaries
public import Papers.arxiv_2607_23521.FiniteCertificates

/-!
# Modulo-4 Summand Criteria, Exceptional Value 46, and Relative Additive Bases

This module formalizes the exact eight-summand characterization of `46`, the uniform modulo-`4`
summand criterion converting bounded sumsets of `NpDPos` into shifted bounded sumsets of `Pset`,
its specializations to six, five, and four summands, the bounded-sumset form of the finite
exceptional-set certificate on `[0, 211]`, and the relative additive basis definitions on `ℕ`
(`arXiv:2607.23521v1`). All declarations live in `namespace Papers.arxiv_2607_23521`.

## Main declarations

- `NpDPos_lt_48_iff`, `mem_NpDPos_and_lt_48_iff`, `fortySix_mem_eight_NpDPos`,
  `fortySix_notMem_boundedSumset_seven_NpDPos`, `repCount_46`: classification of positive
  primitive Dyck numbers below `48` and exact summand count `repCount 46 = 8`.
- `mem_boundedSumset_NpDPos_mod4_iff`, `mem_boundedSumset_NpDPos_mod4_iUnion_iff`,
  `repCount_le_mod4_iff`, `repCount_le_mod4_iUnion_iff`: modulo-`4` summand criterion for
  `4 * m + 2 * ε` with `ε ∈ {0, 1}`.
- `mem_boundedSumset_six_NpDPos_iff`, `repCount_le_six_of_mod4_eq_two_iff`: six-summand criterion
  for integers `4 * m + 2`.
- `mem_boundedSumset_five_NpDPos_iff`, `repCount_le_five_of_mod4_eq_two_iff`,
  `mem_boundedSumset_four_NpDPos_of_four_mul_iff`, `repCount_four_mul_le_four_iff`: five-summand
  criterion for `4 * m + 2` (`m ≥ 3`) and four-summand criterion for multiples of `4`.
- `finite_exception_certificate`, `notMem_six_cover_LSet_iff`: bounded-sumset formulation of the
  exceptional set on `[0, 211]`.
- `evenNatSet`, `evenNatSet_def`, `mem_evenNatSet_iff`, `zero_mem_evenNatSet`,
  `NpD_subset_evenNatSet`, `NpDPos_subset_evenNatSet`, `IsRelativeAddBasisOfOrder`,
  `isRelativeAddBasisOfOrder_def`, `isRelativeAddBasisOfOrder_iff_nsmul_of_zero_mem`,
  `IsRelativeAddBasisOfOrder.mono_order`,
  `IsRelativeAddBasisOfOrder.isRelativeAsymptoticAddBasisOfOrder`,
  `IsExactRelativeAddBasisOfOrder`, `isExactRelativeAddBasisOfOrder_def`,
  `isExactRelativeAddBasisOfOrder_iff`, `isExactRelativeAddBasisOfOrder_succ_iff`,
  `IsRelativeAsymptoticAddBasisOfOrder`, `isRelativeAsymptoticAddBasisOfOrder_def`,
  `isRelativeAsymptoticAddBasisOfOrder_iff_eventually`,
  `isRelativeAsymptoticAddBasisOfOrder_iff_exists_threshold`,
  `IsRelativeAsymptoticAddBasisOfOrder.mono_order`,
  `isRelativeAsymptoticAddBasisOfOrder_univ_iff`,
  `IsExactRelativeAsymptoticAddBasisOfOrder`, `isExactRelativeAsymptoticAddBasisOfOrder_def`,
  `isExactRelativeAsymptoticAddBasisOfOrder_iff`,
  `isExactRelativeAsymptoticAddBasisOfOrder_succ_iff`: relative additive bases and exact relative
  (asymptotic) orders.

## Source correspondence

- `primitive_dyck_tkuriyama_arxiv.tex` (`arXiv:2607.23521v1`):
  - Section 5:
    -  (lines 1048–1071): `NpDPos_lt_48_iff`, `fortySix_mem_eight_NpDPos`,
      `fortySix_notMem_boundedSumset_seven_NpDPos`, `repCount_46`.
    - , `\eqref{eq:mod4-sumcriterion}` (lines 1081–1111):
      `mem_boundedSumset_NpDPos_mod4_iff`, `mem_boundedSumset_NpDPos_mod4_iUnion_iff`,
      `repCount_le_mod4_iff`, `repCount_le_mod4_iUnion_iff`.
    - , `\eqref{eq:sixcriterion}` (lines 1113–1126):
      `mem_boundedSumset_six_NpDPos_iff`, `repCount_le_six_of_mod4_eq_two_iff`.
    - , `\eqref{eq:finiteexception}` (lines 1149–1166):
      `finite_exception_certificate`, `notMem_six_cover_LSet_iff`.
    - Relative additive basis terminology (lines 1233–1240): `evenNatSet`,
      `IsRelativeAddBasisOfOrder`, `IsExactRelativeAddBasisOfOrder`,
      `IsRelativeAsymptoticAddBasisOfOrder`, `IsExactRelativeAsymptoticAddBasisOfOrder`.
  - Section 6:
    - , `\eqref{eq:fivecrit}` (lines 1256–1270):
      `mem_boundedSumset_five_NpDPos_iff`, `repCount_le_five_of_mod4_eq_two_iff`.
    - Four-summand specialization in  (lines 1366–1374):
      `mem_boundedSumset_four_NpDPos_of_four_mul_iff`, `repCount_four_mul_le_four_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_23521

open scoped Pointwise

/-! ### 1. Exact Eight-Summand Representation of 46 -/

private lemma mul_mem_nsmul_of_mem {X : Set ℕ} {a : ℕ} (ha : a ∈ X) (k : ℕ) :
    k * a ∈ k • X := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, succ_nsmul]
    exact Set.add_mem_add ih ha

private lemma finset_sum_mem_card_nsmul {ι : Type*} (T : Finset ι) (f : ι → ℕ) {X : Set ℕ}
    (hf : ∀ i ∈ T, f i ∈ X) :
    (∑ i ∈ T, f i) ∈ T.card • X := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, succ_nsmul, add_comm (f a)]
    refine Set.add_mem_add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) ?_
    exact hf a (Finset.mem_insert_self a s)

/-- Below `48`, the only positive primitive Dyck numbers are `2` and `12`. -/
theorem NpDPos_lt_48_iff {n : ℕ} (hn : n ∈ NpDPos) (hlt : n < 48) : n = 2 ∨ n = 12 := by
  obtain ⟨w, hw, rfl⟩ := hn
  obtain ⟨u, rfl, -⟩ := mem_primitiveDyckLanguage_iff_existsUnique_nest.mp hw
  rcases eq_or_ne u 0 with rfl | hu
  · exact Or.inl (by decide)
  · have hdecomp := u.cons_tail_dropLast_concat hu
    set m := u.toList.dropLast.tail
    have hlist :
        u.nest.toList = DyckStep.U :: DyckStep.U :: (m ++ [DyckStep.D, DyckStep.D]) := by
      change [DyckStep.U] ++ u.toList ++ [DyckStep.D] = _
      rw [← hdecomp]
      simp [m]
    have hlen_u : u.toList.length = m.length + 2 := by
      rw [← hdecomp]
      simp [m]
    have heven_u : Even u.toList.length := even_length_of_mem_dyckLanguage ⟨u, rfl⟩
    by_cases hm : m.length = 0
    · have hmnil : m = [] := List.length_eq_zero_iff.mp hm
      rw [hmnil] at hlist
      exact Or.inr (by rw [hlist]; decide)
    · have hm2 : 2 ≤ m.length := by
        obtain ⟨k, hk⟩ := heven_u
        omega
      have hge48 : 48 ≤ binVal u.nest.toList := by
        have hlen_tail : (m ++ [DyckStep.D, DyckStep.D]).length = m.length + 2 := by simp
        rw [hlist, binVal_cons, binVal_cons, List.length_cons, hlen_tail, DyckStep.toNat_U,
          one_mul, one_mul, pow_succ]
        have hpow : 16 ≤ 2 ^ (m.length + 2) :=
          calc
            16 = 2 ^ 4 := by norm_num
            _ ≤ 2 ^ (m.length + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      omega

/-- Exact characterization of positive primitive Dyck numbers strictly below `48`. -/
theorem mem_NpDPos_and_lt_48_iff {n : ℕ} : (n ∈ NpDPos ∧ n < 48) ↔ n = 2 ∨ n = 12 := by
  constructor
  · rintro ⟨hn, hlt⟩
    exact NpDPos_lt_48_iff hn hlt
  · rintro (rfl | rfl)
    · exact ⟨two_mem_NpDPos, by decide⟩
    · exact ⟨twelve_mem_NpDPos, by decide⟩

/-- The integer `46` is a sum of eight positive primitive Dyck numbers
(`46 = 12 + 12 + 12 + 2 + 2 + 2 + 2 + 2`). -/
theorem fortySix_mem_eight_NpDPos : 46 ∈ 8 • NpDPos := by
  have h12 : 3 * 12 ∈ 3 • NpDPos := mul_mem_nsmul_of_mem twelve_mem_NpDPos 3
  have h2 : 5 * 2 ∈ 5 • NpDPos := mul_mem_nsmul_of_mem two_mem_NpDPos 5
  rw [show (46 : ℕ) = 3 * 12 + 5 * 2 by rfl, show (8 : ℕ) = 3 + 5 by rfl, add_nsmul]
  exact Set.add_mem_add h12 h2

/-- The integer `46` is not a sum of at most seven positive primitive Dyck numbers. -/
theorem fortySix_notMem_boundedSumset_seven_NpDPos : 46 ∉ boundedSumset 7 NpDPos := by
  intro hmem
  obtain ⟨j, hj, x, hx, hsum⟩ := mem_boundedSumset_iff_exists_fin_sum.mp hmem
  let A : Finset (Fin j) := Finset.univ.filter (fun i ↦ x i = 12)
  let B : Finset (Fin j) := Finset.univ.filter (fun i ↦ ¬ x i = 12)
  have hcard : A.card + B.card = j := by
    simpa [A, B] using Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin j ↦ x i = 12) (fun _ ↦ (1 : ℕ))
  have hx_two_or_twelve : ∀ i : Fin j, x i = 2 ∨ x i = 12 := by
    intro i
    have hle : x i ≤ 46 := by
      rw [← hsum]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    exact NpDPos_lt_48_iff (hx i) (by omega)
  have hsumA : ∑ i ∈ A, x i = 12 * A.card := by
    calc
      ∑ i ∈ A, x i = ∑ _i ∈ A, 12 :=
        Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2
      _ = 12 * A.card := by simp [mul_comm]
  have hsumB : ∑ i ∈ B, x i = 2 * B.card := by
    calc
      ∑ i ∈ B, x i = ∑ _i ∈ B, 2 := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hne : x i ≠ 12 := (Finset.mem_filter.mp hi).2
        exact (hx_two_or_twelve i).resolve_right hne
      _ = 2 * B.card := by simp [mul_comm]
  have hsplit : ∑ i ∈ A, x i + ∑ i ∈ B, x i = 46 := by
    rw [← hsum]
    exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin j ↦ x i = 12) x
  rw [hsumA, hsumB] at hsplit
  omega

/-- The integer `46` requires exactly eight positive primitive Dyck summands. -/
theorem repCount_46 : repCount 46 = 8 := by
  have heven : Even 46 := ⟨23, by decide⟩
  rw [repCount_eq_succ_iff_mem_nsmul_NpD heven 7, ← boundedSumset_NpDPos_eq_nsmul_NpD 8,
    ← boundedSumset_NpDPos_eq_nsmul_NpD 7]
  exact ⟨nsmul_subset_boundedSumset le_rfl NpDPos fortySix_mem_eight_NpDPos,
    fortySix_notMem_boundedSumset_seven_NpDPos⟩

/-! ### 2. Modulo-4 Summand Criterion -/

private lemma four_mul_mem_nsmul_NpDPos_of_mem_nsmul_Pset {t q : ℕ} (hq : q ∈ t • Pset) :
    4 * q ∈ t • NpDPos := by
  induction t generalizing q with
  | zero =>
    simp only [zero_nsmul, Set.mem_zero] at hq ⊢
    omega
  | succ t ih =>
    rw [succ_nsmul, Set.mem_add] at hq ⊢
    obtain ⟨a, ha, p, hp, rfl⟩ := hq
    have hp_pos : 4 * p ∈ NpDPos := by
      have hp' := mem_Pset_iff.mp hp
      exact mem_NpDPos_of_mem_NpD_of_pos hp'.1 (by omega)
    exact ⟨4 * a, ih ha, 4 * p, hp_pos, by ring⟩

/-- Modulo-`4` summand criterion: for `ε ∈ {0, 1}`, `4 * m + 2 * ε` is a sum of at most `h`
positive primitive Dyck numbers if and only if there exists `s ≤ h` with `s % 2 = ε` such that
`m` lies in the shifted bounded sumset `((s - ε) / 2 + ·) '' boundedSumset (h - s) Pset`. -/
theorem mem_boundedSumset_NpDPos_mod4_iff {ε h m : ℕ} (hε : ε = 0 ∨ ε = 1) :
    4 * m + 2 * ε ∈ boundedSumset h NpDPos ↔
      ∃ s ≤ h, s % 2 = ε ∧ m ∈ ((s - ε) / 2 + ·) '' boundedSumset (h - s) Pset := by
  constructor
  · intro hmem
    obtain ⟨j, hj, x, hx, hsum⟩ := mem_boundedSumset_iff_exists_fin_sum.mp hmem
    let S : Finset (Fin j) := Finset.univ.filter (fun i ↦ x i = 2)
    let T : Finset (Fin j) := Finset.univ.filter (fun i ↦ ¬ x i = 2)
    have hcard : S.card + T.card = j := by
      simpa [S, T] using Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : Fin j ↦ x i = 2) (fun _ ↦ (1 : ℕ))
    have hsumS : ∑ i ∈ S, x i = 2 * S.card := by
      calc
        ∑ i ∈ S, x i = ∑ _i ∈ S, 2 :=
          Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2
        _ = 2 * S.card := by simp [mul_comm]
    have hT_Pset : ∀ i ∈ T, x i / 4 ∈ Pset := by
      intro i hi
      have hne : x i ≠ 2 := (Finset.mem_filter.mp hi).2
      have hdvd : 4 ∣ x i := dvd_four_of_mem_NpDPos_of_ne_two (hx i) hne
      have hge12 : 12 ≤ x i := twelve_le_of_mem_NpDPos_of_ne_two (hx i) hne
      have hmul : 4 * (x i / 4) = x i := Nat.mul_div_cancel' hdvd
      rw [mem_Pset_iff, hmul]
      exact ⟨NpDPos_subset_NpD (hx i), hge12⟩
    have hsumT : ∑ i ∈ T, x i = 4 * ∑ i ∈ T, x i / 4 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : x i ≠ 2 := (Finset.mem_filter.mp hi).2
      exact (Nat.mul_div_cancel' (dvd_four_of_mem_NpDPos_of_ne_two (hx i) hne)).symm
    have hsplit : ∑ i ∈ S, x i + ∑ i ∈ T, x i = 4 * m + 2 * ε := by
      rw [← hsum]
      exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin j ↦ x i = 2) x
    rw [hsumS, hsumT] at hsplit
    refine ⟨S.card, by omega, by omega, ∑ i ∈ T, x i / 4, ?_, ?_⟩
    · exact nsmul_subset_boundedSumset (by omega) Pset
        (finset_sum_mem_card_nsmul T (fun i ↦ x i / 4) hT_Pset)
    · dsimp only
      rcases hε with rfl | rfl <;> omega
  · rintro ⟨s, hsh, hsmod, q, hq, hmq⟩
    dsimp only at hmq
    obtain ⟨t, ht, hqt⟩ := mem_boundedSumset_iff.mp hq
    have h2s : 2 * s ∈ s • NpDPos := by
      rw [mul_comm]
      exact mul_mem_nsmul_of_mem two_mem_NpDPos s
    have h4q : 4 * q ∈ t • NpDPos := four_mul_mem_nsmul_NpDPos_of_mem_nsmul_Pset hqt
    have hadd : 2 * s + 4 * q ∈ (s + t) • NpDPos := by
      rw [add_nsmul]
      exact Set.add_mem_add h2s h4q
    have heq : 4 * m + 2 * ε = 2 * s + 4 * q := by
      rcases hε with rfl | rfl <;> omega
    rw [heq]
    exact mem_boundedSumset_iff.mpr ⟨s + t, by omega, hadd⟩

/-- Indexed-union form of the modulo-`4` summand criterion for `4 * m + 2 * ε`. -/
theorem mem_boundedSumset_NpDPos_mod4_iUnion_iff {ε h m : ℕ} (hε : ε = 0 ∨ ε = 1) :
    4 * m + 2 * ε ∈ boundedSumset h NpDPos ↔
      m ∈ ⋃ s ≤ h, ⋃ (_ : s % 2 = ε), ((s - ε) / 2 + ·) '' boundedSumset (h - s) Pset := by
  rw [mem_boundedSumset_NpDPos_mod4_iff hε]
  simp only [Set.mem_iUnion, exists_prop]

/-- Representation-count form of the modulo-`4` summand criterion. -/
theorem repCount_le_mod4_iff {ε h m : ℕ} (hε : ε = 0 ∨ ε = 1) :
    repCount (4 * m + 2 * ε) ≤ h ↔
      ∃ s ≤ h, s % 2 = ε ∧ m ∈ ((s - ε) / 2 + ·) '' boundedSumset (h - s) Pset := by
  have heven : Even (4 * m + 2 * ε) := ⟨2 * m + ε, by omega⟩
  rw [repCount_le_iff_mem_boundedSumset heven h, mem_boundedSumset_NpDPos_mod4_iff hε]

/-- Indexed-union representation-count form of the modulo-`4` summand criterion. -/
theorem repCount_le_mod4_iUnion_iff {ε h m : ℕ} (hε : ε = 0 ∨ ε = 1) :
    repCount (4 * m + 2 * ε) ≤ h ↔
      m ∈ ⋃ s ≤ h, ⋃ (_ : s % 2 = ε), ((s - ε) / 2 + ·) '' boundedSumset (h - s) Pset := by
  have heven : Even (4 * m + 2 * ε) := ⟨2 * m + ε, by omega⟩
  rw [repCount_le_iff_mem_boundedSumset heven h, mem_boundedSumset_NpDPos_mod4_iUnion_iff hε]

/-! ### 3. Six-Summand, Five-Summand, and Four-Summand Specializations -/

/-- Six-summand criterion for integers `4 * m + 2`: membership in `boundedSumset 6 NpDPos`. -/
theorem mem_boundedSumset_six_NpDPos_iff (m : ℕ) :
    4 * m + 2 ∈ boundedSumset 6 NpDPos ↔
      m ∈ boundedSumset 5 Pset ∪ ((1 + ·) '' boundedSumset 3 Pset) ∪
        ((2 + ·) '' boundedSumset 1 Pset) := by
  have hmod := mem_boundedSumset_NpDPos_mod4_iff (ε := 1) (h := 6) (m := m) (Or.inr rfl)
  simp only [mul_one] at hmod
  rw [hmod]
  constructor
  · rintro ⟨s, hs6, hsmod, hsm⟩
    have hs : s = 1 ∨ s = 3 ∨ s = 5 := by omega
    rcases hs with rfl | rfl | rfl
    · exact Or.inl (Or.inl (by simpa using hsm))
    · exact Or.inl (Or.inr hsm)
    · exact Or.inr hsm
  · rintro ((hm5 | hm3) | hm1)
    · exact ⟨1, by decide, by decide, by simpa using hm5⟩
    · exact ⟨3, by decide, by decide, hm3⟩
    · exact ⟨5, by decide, by decide, hm1⟩

/-- Six-summand representation-count criterion for integers `4 * m + 2`. -/
theorem repCount_le_six_of_mod4_eq_two_iff (m : ℕ) :
    repCount (4 * m + 2) ≤ 6 ↔
      m ∈ boundedSumset 5 Pset ∪ ((1 + ·) '' boundedSumset 3 Pset) ∪
        ((2 + ·) '' boundedSumset 1 Pset) := by
  have heven : Even (4 * m + 2) := ⟨2 * m + 1, by omega⟩
  rw [repCount_le_iff_mem_boundedSumset heven 6, mem_boundedSumset_six_NpDPos_iff]

/-- Unrestricted five-summand criterion for integers `4 * m + 2`. -/
theorem mem_boundedSumset_five_NpDPos_iff (m : ℕ) :
    4 * m + 2 ∈ boundedSumset 5 NpDPos ↔
      m ∈ boundedSumset 4 Pset ∪ ((1 + ·) '' boundedSumset 2 Pset) ∪ {2} := by
  have hmod := mem_boundedSumset_NpDPos_mod4_iff (ε := 1) (h := 5) (m := m) (Or.inr rfl)
  simp only [mul_one] at hmod
  rw [hmod]
  constructor
  · rintro ⟨s, hs5, hsmod, hsm⟩
    have hs : s = 1 ∨ s = 3 ∨ s = 5 := by omega
    rcases hs with rfl | rfl | rfl
    · exact Or.inl (Or.inl (by simpa using hsm))
    · exact Or.inl (Or.inr hsm)
    · exact Or.inr (by simpa using hsm)
  · rintro ((hm4 | hm2) | hm_two)
    · exact ⟨1, by decide, by decide, by simpa using hm4⟩
    · exact ⟨3, by decide, by decide, hm2⟩
    · exact ⟨5, by decide, by decide, by simpa using hm_two⟩

/-- Five-summand criterion for integers `4 * m + 2` with `3 ≤ m`. -/
theorem repCount_le_five_of_mod4_eq_two_iff {m : ℕ} (hm : 3 ≤ m) :
    repCount (4 * m + 2) ≤ 5 ↔
      m ∈ boundedSumset 4 Pset ∪ ((1 + ·) '' boundedSumset 2 Pset) := by
  have heven : Even (4 * m + 2) := ⟨2 * m + 1, by omega⟩
  rw [repCount_le_iff_mem_boundedSumset heven 5, mem_boundedSumset_five_NpDPos_iff]
  simp only [Set.mem_union, Set.mem_singleton_iff]
  have hne : m ≠ 2 := by omega
  simp [hne]

/-- Four-summand criterion for multiples `4 * m` in `boundedSumset 4 NpDPos`. -/
theorem mem_boundedSumset_four_NpDPos_of_four_mul_iff (m : ℕ) :
    4 * m ∈ boundedSumset 4 NpDPos ↔
      m ∈ boundedSumset 4 Pset ∪ ((1 + ·) '' boundedSumset 2 Pset) ∪ {2} := by
  have hmod := mem_boundedSumset_NpDPos_mod4_iff (ε := 0) (h := 4) (m := m) (Or.inl rfl)
  simp only [mul_zero, add_zero] at hmod
  rw [hmod]
  constructor
  · rintro ⟨s, hs4, hsmod, hsm⟩
    have hs : s = 0 ∨ s = 2 ∨ s = 4 := by omega
    rcases hs with rfl | rfl | rfl
    · exact Or.inl (Or.inl (by simpa using hsm))
    · exact Or.inl (Or.inr hsm)
    · exact Or.inr (by simpa using hsm)
  · rintro ((hm4 | hm2) | hm_two)
    · exact ⟨0, by decide, by decide, by simpa using hm4⟩
    · exact ⟨2, by decide, by decide, hm2⟩
    · exact ⟨4, by decide, by decide, by simpa using hm_two⟩

/-- Four-summand representation-count criterion for multiples `4 * m`. -/
theorem repCount_four_mul_le_four_iff (m : ℕ) :
    repCount (4 * m) ≤ 4 ↔
      m ∈ boundedSumset 4 Pset ∪ ((1 + ·) '' boundedSumset 2 Pset) ∪ {2} := by
  have heven : Even (4 * m) := ⟨2 * m, by omega⟩
  rw [repCount_le_iff_mem_boundedSumset heven 4, mem_boundedSumset_four_NpDPos_of_four_mul_iff]

/-! ### 4. Finite Exceptional-Set Certificate -/

/-- Exact exceptional set on `[0, 211]` for the six-summand covering by `LSet`. -/
theorem finite_exception_certificate :
    Set.Icc 0 211 \
      (boundedSumset 5 LSet ∪ ((1 + ·) '' boundedSumset 3 LSet) ∪
        ((2 + ·) '' boundedSumset 1 LSet)) =
    {8, 11, 24, 38, 49, 50, 51, 209, 210, 211} := by
  rw [← finite_exception_eq]
  ext m
  simp only [Set.mem_sdiff, Set.mem_Icc, Nat.zero_le, true_and, Set.mem_ofPred_eq,
    boundedSumset_def]

/-- Pointwise membership form of the finite exceptional-set certificate for `m ≤ 211`. -/
theorem notMem_six_cover_LSet_iff {m : ℕ} (hm : m ≤ 211) :
    m ∉ (boundedSumset 5 LSet ∪ ((1 + ·) '' boundedSumset 3 LSet) ∪
        ((2 + ·) '' boundedSumset 1 LSet)) ↔
      m ∈ ({8, 11, 24, 38, 49, 50, 51, 209, 210, 211} : Set ℕ) := by
  simpa only [boundedSumset_def] using finite_exception_fin_check m hm

/-! ### 5. Relative Additive Bases and Asymptotic Order -/

/-- The set `2 ℕ₀` of nonnegative even natural numbers. -/
def evenNatSet : Set ℕ :=
  {n : ℕ | Even n}

/-- Definitional equality for `evenNatSet`. -/
theorem evenNatSet_def : evenNatSet = {n : ℕ | Even n} :=
  rfl

/-- Membership characterization for `evenNatSet`. -/
@[simp, grind =]
theorem mem_evenNatSet_iff {n : ℕ} : n ∈ evenNatSet ↔ Even n :=
  Iff.rfl

/-- `0` belongs to `evenNatSet`. -/
theorem zero_mem_evenNatSet : 0 ∈ evenNatSet :=
  Even.zero

/-- Every primitive Dyck number is even. -/
theorem NpD_subset_evenNatSet : NpD ⊆ evenNatSet :=
  fun _ hn ↦ even_of_mem_NpD hn

/-- Every positive primitive Dyck number is even. -/
theorem NpDPos_subset_evenNatSet : NpDPos ⊆ evenNatSet :=
  NpDPos_subset_NpD.trans NpD_subset_evenNatSet

/-- A subset `A ⊆ B` of `ℕ` is a relative additive basis of order at most `h` for `B` if every
element of `B` is a sum of at most `h` elements of `A`. -/
def IsRelativeAddBasisOfOrder (A B : Set ℕ) (h : ℕ) : Prop :=
  A ⊆ B ∧ B ⊆ boundedSumset h A

/-- Definitional characterization of `IsRelativeAddBasisOfOrder`. -/
theorem isRelativeAddBasisOfOrder_def (A B : Set ℕ) (h : ℕ) :
    IsRelativeAddBasisOfOrder A B h ↔ A ⊆ B ∧ B ⊆ boundedSumset h A :=
  Iff.rfl

/-- When `0 ∈ A`, `IsRelativeAddBasisOfOrder A B h` coincides with `A ⊆ B ∧ B ⊆ h • A`. -/
theorem isRelativeAddBasisOfOrder_iff_nsmul_of_zero_mem {A B : Set ℕ} {h : ℕ} (h0 : 0 ∈ A) :
    IsRelativeAddBasisOfOrder A B h ↔ A ⊆ B ∧ B ⊆ h • A := by
  rw [isRelativeAddBasisOfOrder_def, ← nsmul_insert_zero_eq_boundedSumset h A,
    Set.insert_eq_of_mem h0]

/-- Being a relative additive basis of order at most `j` implies the same for every `k ≥ j`. -/
theorem IsRelativeAddBasisOfOrder.mono_order {A B : Set ℕ} {j k : ℕ}
    (hAB : IsRelativeAddBasisOfOrder A B j) (hjk : j ≤ k) :
    IsRelativeAddBasisOfOrder A B k :=
  ⟨hAB.1, hAB.2.trans (boundedSumset_mono hjk A)⟩

private lemma isLeast_nat_iff {P : ℕ → Prop} {h : ℕ} :
    IsLeast {k : ℕ | P k} h ↔ P h ∧ ∀ k < h, ¬ P k := by
  constructor
  · rintro ⟨hh, hmin⟩
    exact ⟨hh, fun k hk hpk ↦ absurd (hmin hpk) (Nat.not_le_of_gt hk)⟩
  · rintro ⟨hh, hnot⟩
    exact ⟨hh, fun k hpk ↦ by by_contra hlt; exact hnot k (Nat.lt_of_not_ge hlt) hpk⟩

private lemma isLeast_nat_succ_iff {P : ℕ → Prop}
    (hmono : ∀ {j k : ℕ}, P j → j ≤ k → P k) {h : ℕ} :
    IsLeast {k : ℕ | P k} (h + 1) ↔ P (h + 1) ∧ ¬ P h := by
  rw [isLeast_nat_iff]
  exact ⟨fun ⟨h1, hn⟩ ↦ ⟨h1, hn h (Nat.lt_succ_self h)⟩,
    fun ⟨h1, hn⟩ ↦ ⟨h1, fun k hk hpk ↦ hn (hmono hpk (Nat.le_of_lt_succ hk))⟩⟩

/-- `A` is a relative additive basis of exact order `h` for `B` if `h` is the least order
for which `IsRelativeAddBasisOfOrder A B h` holds. -/
def IsExactRelativeAddBasisOfOrder (A B : Set ℕ) (h : ℕ) : Prop :=
  IsLeast {k : ℕ | IsRelativeAddBasisOfOrder A B k} h

/-- Definitional characterization of `IsExactRelativeAddBasisOfOrder`. -/
theorem isExactRelativeAddBasisOfOrder_def (A B : Set ℕ) (h : ℕ) :
    IsExactRelativeAddBasisOfOrder A B h ↔ IsLeast {k : ℕ | IsRelativeAddBasisOfOrder A B k} h :=
  Iff.rfl

/-- Characterization of `IsExactRelativeAddBasisOfOrder A B h` via minimality over `k < h`. -/
theorem isExactRelativeAddBasisOfOrder_iff (A B : Set ℕ) (h : ℕ) :
    IsExactRelativeAddBasisOfOrder A B h ↔
      IsRelativeAddBasisOfOrder A B h ∧ ∀ k < h, ¬ IsRelativeAddBasisOfOrder A B k :=
  isLeast_nat_iff

/-- Successor characterization of exact relative additive basis order: `A` has exact order `h + 1`
for `B` if and only if it has order at most `h + 1` and not order at most `h`. -/
theorem isExactRelativeAddBasisOfOrder_succ_iff {A B : Set ℕ} {h : ℕ} :
    IsExactRelativeAddBasisOfOrder A B (h + 1) ↔
      IsRelativeAddBasisOfOrder A B (h + 1) ∧ ¬ IsRelativeAddBasisOfOrder A B h :=
  isLeast_nat_succ_iff (fun hAB hjk ↦ hAB.mono_order hjk)

/-- A subset `A ⊆ B` of `ℕ` is a relative asymptotic additive basis of order at most `h` for `B`
if all but finitely many elements of `B` are sums of at most `h` elements of `A`. -/
def IsRelativeAsymptoticAddBasisOfOrder (A B : Set ℕ) (h : ℕ) : Prop :=
  A ⊆ B ∧ (B \ boundedSumset h A).Finite

/-- Definitional characterization of `IsRelativeAsymptoticAddBasisOfOrder`. -/
theorem isRelativeAsymptoticAddBasisOfOrder_def (A B : Set ℕ) (h : ℕ) :
    IsRelativeAsymptoticAddBasisOfOrder A B h ↔ A ⊆ B ∧ (B \ boundedSumset h A).Finite :=
  Iff.rfl

/-- Every relative additive basis of order at most `h` is a relative asymptotic additive basis of
order at most `h`. -/
theorem IsRelativeAddBasisOfOrder.isRelativeAsymptoticAddBasisOfOrder {A B : Set ℕ} {h : ℕ}
    (hAB : IsRelativeAddBasisOfOrder A B h) : IsRelativeAsymptoticAddBasisOfOrder A B h := by
  refine ⟨hAB.1, ?_⟩
  rw [Set.sdiff_eq_empty.mpr hAB.2]
  exact Set.finite_empty

/-- Filter characterization of `IsRelativeAsymptoticAddBasisOfOrder`: every sufficiently large
element of `B` belongs to `boundedSumset h A`. -/
theorem isRelativeAsymptoticAddBasisOfOrder_iff_eventually {A B : Set ℕ} {h : ℕ} :
    IsRelativeAsymptoticAddBasisOfOrder A B h ↔
      A ⊆ B ∧ ∀ᶠ n in Filter.atTop, n ∈ B → n ∈ boundedSumset h A := by
  rw [isRelativeAsymptoticAddBasisOfOrder_def, ← Nat.cofinite_eq_atTop,
    Filter.eventually_cofinite]
  have heq : {n : ℕ | ¬ (n ∈ B → n ∈ boundedSumset h A)} = B \ boundedSumset h A := by
    ext n
    simp
  rw [heq]

/-- Threshold characterization of `IsRelativeAsymptoticAddBasisOfOrder`. -/
theorem isRelativeAsymptoticAddBasisOfOrder_iff_exists_threshold {A B : Set ℕ} {h : ℕ} :
    IsRelativeAsymptoticAddBasisOfOrder A B h ↔
      A ⊆ B ∧ ∃ T : ℕ, ∀ n ≥ T, n ∈ B → n ∈ boundedSumset h A := by
  rw [isRelativeAsymptoticAddBasisOfOrder_iff_eventually, Filter.eventually_atTop]

/-- Being a relative asymptotic additive basis of order at most `j` implies the same for every
`k ≥ j`. -/
theorem IsRelativeAsymptoticAddBasisOfOrder.mono_order {A B : Set ℕ} {j k : ℕ}
    (hAB : IsRelativeAsymptoticAddBasisOfOrder A B j) (hjk : j ≤ k) :
    IsRelativeAsymptoticAddBasisOfOrder A B k :=
  ⟨hAB.1, hAB.2.subset (Set.sdiff_subset_sdiff_right (boundedSumset_mono hjk A))⟩

/-- Relative asymptotic additive basis for `Set.univ` coincides with
`Set.IsAsymptoticAddBasisOfOrder` for `insert 0 A`. -/
theorem isRelativeAsymptoticAddBasisOfOrder_univ_iff {A : Set ℕ} {h : ℕ} :
    IsRelativeAsymptoticAddBasisOfOrder A Set.univ h ↔
      (insert 0 A).IsAsymptoticAddBasisOfOrder h := by
  rw [isRelativeAsymptoticAddBasisOfOrder_def, Set.isAsymptoticAddBasisOfOrder_def,
    nsmul_insert_zero_eq_boundedSumset]
  simp

/-- `A` is a relative asymptotic additive basis of exact order `h` for `B` if `h` is the least
order for which `IsRelativeAsymptoticAddBasisOfOrder A B h` holds. -/
def IsExactRelativeAsymptoticAddBasisOfOrder (A B : Set ℕ) (h : ℕ) : Prop :=
  IsLeast {k : ℕ | IsRelativeAsymptoticAddBasisOfOrder A B k} h

/-- Definitional characterization of `IsExactRelativeAsymptoticAddBasisOfOrder`. -/
theorem isExactRelativeAsymptoticAddBasisOfOrder_def (A B : Set ℕ) (h : ℕ) :
    IsExactRelativeAsymptoticAddBasisOfOrder A B h ↔
      IsLeast {k : ℕ | IsRelativeAsymptoticAddBasisOfOrder A B k} h :=
  Iff.rfl

/-- Characterization of `IsExactRelativeAsymptoticAddBasisOfOrder A B h` via minimality over
`k < h`. -/
theorem isExactRelativeAsymptoticAddBasisOfOrder_iff (A B : Set ℕ) (h : ℕ) :
    IsExactRelativeAsymptoticAddBasisOfOrder A B h ↔
      IsRelativeAsymptoticAddBasisOfOrder A B h ∧
        ∀ k < h, ¬ IsRelativeAsymptoticAddBasisOfOrder A B k :=
  isLeast_nat_iff

/-- Successor characterization of exact relative asymptotic additive basis order: `A` has exact
asymptotic order `h + 1` for `B` if and only if it has asymptotic order at most `h + 1` and not
asymptotic order at most `h`. -/
theorem isExactRelativeAsymptoticAddBasisOfOrder_succ_iff {A B : Set ℕ} {h : ℕ} :
    IsExactRelativeAsymptoticAddBasisOfOrder A B (h + 1) ↔
      IsRelativeAsymptoticAddBasisOfOrder A B (h + 1) ∧
        ¬ IsRelativeAsymptoticAddBasisOfOrder A B h :=
  isLeast_nat_succ_iff (fun hAB hjk ↦ hAB.mono_order hjk)

end Papers.arxiv_2607_23521
