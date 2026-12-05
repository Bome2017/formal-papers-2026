module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongjiang Wu, Lihua Feng, "Rigidity and
   stability for biased cross-intersecting families", arXiv:2607.26871,
   https://arxiv.org/abs/2607.26871. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_26871.BellmanInequality
public import Papers.arxiv_2607_26871.LogOddsComparison

/-!
# Sharp Product Bound and Complete Rigidity for Biased Cross-Intersecting Families

Formalization of the separation inequality for increasing set families, the sharp biased product
bound resolving the Suda–Tanaka–Tokushige conjecture, the complete open-range and boundary
equality characterizations, and the $|I| \le 2$ versus $|I| \ge 3$ rigidity dichotomy in
`arXiv:2607.26871` (`arXiv:2607.26871v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_26871.maxProdCoords`, `Papers.arxiv_2607_26871.halfCoords`:
  product-maximizing coordinate set $I = \{i : p_i q_i = d_1\}$ and boundary half-weight
  coordinate set $J = \{i : p_i = q_i = 1 / 2\}$.
- `Papers.arxiv_2607_26871.biasedMeasure_mul_one_sub_complVec_le`,
  `Papers.arxiv_2607_26871.biasedMeasure_mul_one_sub_complVec_eq_iff`,
  `Papers.arxiv_2607_26871.biasedMeasure_mul_one_sub_complVec_le_of_not_both_half`,
  `Papers.arxiv_2607_26871.biasedMeasure_mul_one_sub_complVec_eq_iff_of_not_both_half`:
  separation inequality $\mu_{\mathbf{p}}(\mathcal{A})(1 - \mu_{\mathbf{1}-\mathbf{q}}(\mathcal{A}))
  \le p_{i_1} q_{i_1}$ and star equality characterizations on $(0, 1/2)^\iota$ and across the
  $J = \emptyset$ boundary regime.
- `Papers.arxiv_2607_26871.biasedMeasure_mul_le_of_crossIntersecting`,
  `Papers.arxiv_2607_26871.biasedMeasure_mul_eq_iff_of_lt_quarter`,
  `Papers.arxiv_2607_26871.maxProdCoords_eq_halfCoords_of_eq_quarter`,
  `Papers.arxiv_2607_26871.biasedMeasure_mul_eq_iff_of_eq_quarter`,
  `Papers.arxiv_2607_26871.main_product_theorem`:
  sharp product bound $\mu_{\mathbf{p}}(\mathcal{A}) \mu_{\mathbf{q}}(\mathcal{B}) \le p_{i_1}
  q_{i_1}$ on $(0, 1/2]^\iota$ and complete equality characterizations for $p_{i_1} q_{i_1} < 1/4$
  and $p_{i_1} q_{i_1} = 1/4$.
- `Papers.arxiv_2607_26871.isProductMaximizerPair_of_le_half`: sufficient condition
  $\mathbf{p}, \mathbf{q} \in (0, 1/2]^\iota$ for `IsProductMaximizerPair`.
- `Papers.arxiv_2607_26871.eq_starFamily_of_isUpperSet_ncard_le_two`,
  `Papers.arxiv_2607_26871.exists_nonStar_extremizer_of_three_le_card`:
  absence of non-star extremizers when $|I| \le 2$ and explicit majority non-star extremizer when
  $|I| \ge 3$.

## Source correspondence

- `Rigidity_and_stability.tex` (`arXiv:2607.26871v1`):
  - Section 1 ,  (lines 154–239).
  - Section 2.4  and open-range equality analysis (lines 1979–2379).
  - Section 2.5 boundary extension, $J = \emptyset$ and $J \neq \emptyset$ equality
    characterizations, and $|J| \le 2$ vs. $|J| \ge 3$ remark (lines 2401–2974).
  - Section 4 concluding Problem sufficient condition (lines 6208–6237).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_26871

open Filter Topology
open scoped symmDiff

/-! ### Product-Maximizing and Boundary Half-Weight Coordinate Sets -/

/-- Set of coordinates $I = \{i \in \iota : p_i q_i = d_1\}$ attaining a target coordinate product
$d_1$. -/
def maxProdCoords {ι : Type*} [Fintype ι] (p q : ι → ℝ) (d₁ : ℝ) : Finset ι :=
  by classical exact Finset.univ.filter fun i ↦ p i * q i = d₁

/-- Unfolded definition of `maxProdCoords`. -/
theorem maxProdCoords_def {ι : Type*} [Fintype ι] (p q : ι → ℝ) (d₁ : ℝ) :
    maxProdCoords p q d₁ =
      (by classical exact Finset.univ.filter fun i ↦ p i * q i = d₁) := by rfl

/-- Membership characterization for `maxProdCoords`. -/
@[simp, grind =] theorem mem_maxProdCoords {ι : Type*} [Fintype ι] {p q : ι → ℝ} {d₁ : ℝ}
    {i : ι} :
    i ∈ maxProdCoords p q d₁ ↔ p i * q i = d₁ := by
  classical simp [maxProdCoords_def]

/-- Set of boundary coordinates $J = \{i \in \iota : p_i = 1 / 2 \wedge q_i = 1 / 2\}$. -/
def halfCoords {ι : Type*} [Fintype ι] (p q : ι → ℝ) : Finset ι :=
  by classical exact Finset.univ.filter fun i ↦ p i = 1 / 2 ∧ q i = 1 / 2

/-- Unfolded definition of `halfCoords`. -/
theorem halfCoords_def {ι : Type*} [Fintype ι] (p q : ι → ℝ) :
    halfCoords p q =
      (by classical exact Finset.univ.filter fun i ↦ p i = 1 / 2 ∧ q i = 1 / 2) := by rfl

/-- Membership characterization for `halfCoords`. -/
@[simp, grind =] theorem mem_halfCoords {ι : Type*} [Fintype ι] {p q : ι → ℝ} {i : ι} :
    i ∈ halfCoords p q ↔ p i = 1 / 2 ∧ q i = 1 / 2 := by
  classical simp [halfCoords_def]

/-! ### Separation Inequality and $J = \emptyset$ Inductive Rigidity -/

private lemma isUpperSet_cases_of_unique {ι : Type*} {i₁ : ι} (huniq : ∀ j : ι, j = i₁)
    {𝒜 : Set (Finset ι)} (h𝒜 : IsUpperSet 𝒜) :
    𝒜 = ∅ ∨ 𝒜 = starFamily i₁ ∨ 𝒜 = Set.univ := by
  have hset : ∀ A : Finset ι, A = ∅ ∨ A = {i₁} := fun A ↦ by
    by_cases hne : A.Nonempty
    · refine Or.inr (Finset.ext fun x ↦ ?_)
      obtain ⟨y, hy⟩ := hne
      rw [huniq x, Finset.mem_singleton, eq_comm, ← huniq y]
      exact ⟨fun _ ↦ rfl, fun _ ↦ hy⟩
    · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hne)
  by_cases hemp : (∅ : Finset ι) ∈ 𝒜
  · exact Or.inr (Or.inr (Set.eq_univ_of_forall fun A ↦ h𝒜 (Finset.empty_subset A) hemp))
  · by_cases hsing : ({i₁} : Finset ι) ∈ 𝒜
    · refine Or.inr (Or.inl (Set.ext fun A ↦ ?_))
      rcases hset A with rfl | rfl
      · simp [hemp]
      · simp [hsing]
    · refine Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun A hA ↦ ?_)
      rcases hset A with rfl | rfl
      · exact hemp hA
      · exact hsing hA

private lemma eq_starFamily_of_sections {ι : Type*} [DecidableEq ι] {𝒜 : Set (Finset ι)} {i : ι}
    (h0 : sectionAbsent 𝒜 i = ∅) (h1 : sectionPresent 𝒜 i = Set.univ) :
    𝒜 = starFamily i := by
  ext A
  by_cases hi : i ∈ A
  · have hmem : eraseCoord i A ∈ sectionPresent 𝒜 i := by simp [h1]
    rw [mem_sectionPresent, insert_embedWithout_eraseCoord_of_mem hi] at hmem
    simp [hi, hmem]
  · have hnot : eraseCoord i A ∉ sectionAbsent 𝒜 i := by simp [h0]
    rw [mem_sectionAbsent, embedWithout_eraseCoord_of_notMem hi] at hnot
    simp [hi, hnot]

private lemma eq_starFamily_of_section_eq {ι : Type*} [DecidableEq ι] {𝒜 : Set (Finset ι)}
    {i : ι} {j' : {j : ι // j ≠ i}}
    (heq : sectionAbsent 𝒜 i = sectionPresent 𝒜 i) (hstar : sectionAbsent 𝒜 i = starFamily j') :
    𝒜 = starFamily j'.1 := by
  ext A
  by_cases hi : i ∈ A
  · have hiff : A ∈ 𝒜 ↔ eraseCoord i A ∈ sectionPresent 𝒜 i := by
      rw [mem_sectionPresent, insert_embedWithout_eraseCoord_of_mem hi]
    rw [hiff, ← heq, hstar, mem_starFamily, mem_eraseCoord, mem_starFamily]
  · have hiff : A ∈ 𝒜 ↔ eraseCoord i A ∈ sectionAbsent 𝒜 i := by
      rw [mem_sectionAbsent, embedWithout_eraseCoord_of_notMem hi]
    rw [hiff, hstar, mem_starFamily, mem_eraseCoord, mem_starFamily]

private lemma separation_inductive_aux :
    ∀ (n : ℕ) {ι : Type*} [Fintype ι] (_hcard : Fintype.card ι = n) (i₁ : ι)
      {p q : ι → ℝ} (_hp : ∀ i, p i ∈ Set.Ioc 0 (1 / 2)) (_hq : ∀ i, q i ∈ Set.Ioc 0 (1 / 2))
      (_hnot : ∀ i, ¬ (p i = 1 / 2 ∧ q i = 1 / 2)) (_hd₁ : ∀ i, p i * q i ≤ p i₁ * q i₁)
      {𝒜 : Set (Finset ι)} (_h𝒜 : IsUpperSet 𝒜),
      biasedMeasure p 𝒜 * (1 - biasedMeasure (complVec q) 𝒜) ≤ p i₁ * q i₁ ∧
        (biasedMeasure p 𝒜 * (1 - biasedMeasure (complVec q) 𝒜) = p i₁ * q i₁ ↔
          ∃ j ∈ maxProdCoords p q (p i₁ * q i₁), 𝒜 = starFamily j) := by
  intro n
  induction n with
  | zero =>
    intro ι _ hcard i₁
    exact (Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨i₁⟩) hcard).elim
  | succ m ih =>
    intro ι _ hcard i₁ p q hp hq hnot hd₁ 𝒜 h𝒜
    classical
    have hd₁_pos : 0 < p i₁ * q i₁ := mul_pos (hp i₁).1 (hq i₁).1
    rcases eq_or_lt_of_le (Nat.succ_le_succ (Nat.zero_le m)) with hm1 | hm2
    · have hcard1 : Fintype.card ι = 1 := hcard.trans hm1.symm
      have huniq : ∀ j : ι, j = i₁ := fun j ↦ Fintype.card_le_one_iff.mp hcard1.le j i₁
      rcases isUpperSet_cases_of_unique huniq h𝒜 with rfl | rfl | rfl
      · simp only [biasedMeasure_empty, zero_mul, hd₁_pos.le, true_and]
        refine ⟨fun h ↦ (hd₁_pos.ne h).elim, ?_⟩
        rintro ⟨j, _, hemp⟩
        have hmem : ({j} : Finset ι) ∈ (∅ : Set (Finset ι)) := by
          rw [hemp, mem_starFamily]; exact Finset.mem_singleton_self j
        exact (Set.notMem_empty _ hmem).elim
      · simp only [biasedMeasure_starFamily, complVec_apply, sub_sub_cancel, le_rfl, true_iff,
          true_and]
        exact ⟨i₁, mem_maxProdCoords.mpr rfl, rfl⟩
      · simp only [biasedMeasure_univ, sub_self, mul_zero, hd₁_pos.le, true_and]
        refine ⟨fun h ↦ (hd₁_pos.ne h).elim, ?_⟩
        rintro ⟨j, _, huniv⟩
        have hmem : (∅ : Finset ι) ∈ starFamily j := by rw [← huniv]; trivial
        simp at hmem
    · have h1lt : 1 < Fintype.card ι := hcard ▸ hm2
      obtain ⟨iₙ, hiₙ⟩ := Fintype.exists_ne_of_one_lt_card h1lt i₁
      let i₁' : {j : ι // j ≠ iₙ} := ⟨i₁, hiₙ.symm⟩
      have _ : Nonempty {j : ι // j ≠ iₙ} := ⟨i₁'⟩
      have hcard' : Fintype.card {j : ι // j ≠ iₙ} = m := by
        have hc := Fintype.card_subtype_compl (fun j : ι ↦ j = iₙ)
        have hcu : Fintype.card {j : ι // j = iₙ} = 1 := Fintype.card_unique
        rw [hc, hcard, hcu]; rfl
      set p' := deleteCoord p iₙ
      set q' := deleteCoord q iₙ
      have hp' : ∀ j, p' j ∈ Set.Ioc 0 (1 / 2) := fun j ↦ by
        rw [show p' j = p j.1 by simp [p']]; exact hp j.1
      have hq' : ∀ j, q' j ∈ Set.Ioc 0 (1 / 2) := fun j ↦ by
        rw [show q' j = q j.1 by simp [q']]; exact hq j.1
      have hnot' : ∀ j, ¬ (p' j = 1 / 2 ∧ q' j = 1 / 2) := fun j ↦ by
        rw [show p' j = p j.1 by simp [p'], show q' j = q j.1 by simp [q']]; exact hnot j.1
      have hp'q'_eq : p' i₁' * q' i₁' = p i₁ * q i₁ := by simp [p', q', i₁']
      have hd₁' : ∀ j, p' j * q' j ≤ p' i₁' * q' i₁' := fun j ↦ by
        rw [hp'q'_eq]; simpa [p', q'] using hd₁ j.1
      have hp'_ioo : ∀ j, p' j ∈ Set.Ioo 0 1 := fun j ↦ ⟨(hp' j).1, by linarith [(hp' j).2]⟩
      have hq'_ioo : ∀ j, q' j ∈ Set.Ioo 0 1 := fun j ↦ ⟨(hq' j).1, by linarith [(hq' j).2]⟩
      have hp'_icc : ∀ j, p' j ∈ Set.Icc 0 1 := fun j ↦ ⟨(hp' j).1.le, by linarith [(hp' j).2]⟩
      have hcq'_ioo : ∀ j, complVec q' j ∈ Set.Ioo 0 1 := fun j ↦
        ⟨by simp; linarith [(hq' j).2], by simp; linarith [(hq' j).1]⟩
      have hcq'_icc : ∀ j, complVec q' j ∈ Set.Icc 0 1 :=
        fun j ↦ ⟨(hcq'_ioo j).1.le, (hcq'_ioo j).2.le⟩
      have hpq'_lt : ∀ j, p' j + q' j < 1 := fun j ↦ by
        refine lt_of_le_of_ne (by linarith [(hp' j).2, (hq' j).2]) fun heq ↦ hnot' j ?_
        exact ⟨by linarith [(hp' j).2, (hq' j).2], by linarith [(hp' j).2, (hq' j).2]⟩
      set 𝒜₀ := sectionAbsent 𝒜 iₙ
      set 𝒜₁ := sectionPresent 𝒜 iₙ
      have h𝒜₀ : IsUpperSet 𝒜₀ := isUpperSet_sectionAbsent h𝒜 iₙ
      have h𝒜₁ : IsUpperSet 𝒜₁ := isUpperSet_sectionPresent h𝒜 iₙ
      have hsub : 𝒜₀ ⊆ 𝒜₁ := sectionAbsent_subset_sectionPresent h𝒜 iₙ
      set x := biasedMeasure p' 𝒜₀
      set y := biasedMeasure p' 𝒜₁
      set u := 1 - biasedMeasure (complVec q') 𝒜₀
      set v := 1 - biasedMeasure (complVec q') 𝒜₁
      have hx0 : 0 ≤ x := biasedMeasure_nonneg hp'_icc 𝒜₀
      have hxy : x ≤ y := biasedMeasure_mono hp'_icc hsub
      have hy1 : y ≤ 1 := biasedMeasure_le_one hp'_icc 𝒜₁
      have hv0 : 0 ≤ v := sub_nonneg.mpr (biasedMeasure_le_one hcq'_icc 𝒜₁)
      have hvu : v ≤ u := sub_le_sub_left (biasedMeasure_mono hcq'_icc hsub) 1
      have hu1 : u ≤ 1 := sub_le_self 1 (biasedMeasure_nonneg hcq'_icc 𝒜₀)
      obtain ⟨hxu, hxu_eq⟩ := ih hcard' i₁' hp' hq' hnot' hd₁' h𝒜₀
      obtain ⟨hyv, _⟩ := ih hcard' i₁' hp' hq' hnot' hd₁' h𝒜₁
      set K := minOddsRatio p' q'
      have hK : 1 < K := one_lt_minOddsRatio_of_mem_Ioc hp' hq' hnot'
      obtain ⟨hd_lo, hd_hi⟩ := max_coordProd_mem_closedRange hp' hq' hnot' hd₁'
      have hu_le : u ≤ bellmanUpper K x :=
        one_sub_complVec_le_bellmanUpper_of_add_lt_one hp'_ioo hq'_ioo hpq'_lt h𝒜₀
      have hv_le : v ≤ bellmanUpper K y :=
        one_sub_complVec_le_bellmanUpper_of_add_lt_one hp'_ioo hq'_ioo hpq'_lt h𝒜₁
      have hdecomp_p : biasedMeasure p 𝒜 = (1 - p iₙ) * x + p iₙ * y :=
        biasedMeasure_eq_add_sections p 𝒜 iₙ
      have hdecomp_q : 1 - biasedMeasure (complVec q) 𝒜 =
          q iₙ * u + (1 - q iₙ) * v := by
        rw [biasedMeasure_eq_add_sections (complVec q) 𝒜 iₙ, deleteCoord_complVec, complVec_apply]
        simp only [u, v]; ring
      have hbell := bellman_two_section_le hK hd_lo hd_hi hx0 hxy hy1 hv0 hvu hu1
        hxu hyv hu_le hv_le (hp iₙ).1 (hp iₙ).2 (hq iₙ).1 (hq iₙ).2
      have hmax_eq : max (p' i₁' * q' i₁') (p iₙ * q iₙ) = p i₁ * q i₁ := by
        rw [hp'q'_eq]; exact max_eq_left (hd₁ iₙ)
      have hineq : biasedMeasure p 𝒜 * (1 - biasedMeasure (complVec q) 𝒜) ≤ p i₁ * q i₁ := by
        rw [hdecomp_p, hdecomp_q]
        exact hbell.trans_eq hmax_eq
      refine ⟨hineq, ⟨fun heq ↦ ?_, ?_⟩⟩
      · rw [hdecomp_p, hdecomp_q, ← hp'q'_eq] at heq
        have hd₁_in' : p iₙ * q iₙ ≤ p' i₁' * q' i₁' := by rw [hp'q'_eq]; exact hd₁ iₙ
        rcases bellman_two_section_eq_d1 hK hd_lo hd_hi hx0 hxy hy1 hv0 hvu hu1
            hxu hyv hu_le hv_le (hp iₙ).1 (hp iₙ).2 (hq iₙ).1 (hq iₙ).2 hd₁_in' heq with
          ⟨hx_z, _, hy_o, _, hpq_in⟩ | ⟨hxy_eq, _, hxu_d1⟩
        · have h0_emp : 𝒜₀ = ∅ := (biasedMeasure_eq_zero_iff hp'_ioo).mp hx_z
          have h1_univ : 𝒜₁ = Set.univ := (biasedMeasure_eq_one_iff hp'_ioo).mp hy_o
          rw [hp'q'_eq] at hpq_in
          exact ⟨iₙ, mem_maxProdCoords.mpr hpq_in, eq_starFamily_of_sections h0_emp h1_univ⟩
        · have hsec_eq : 𝒜₀ = 𝒜₁ := (biasedMeasure_eq_of_subset_iff hp'_ioo hsub).mp hxy_eq
          obtain ⟨j', hj'_mem, hj'_star⟩ := hxu_eq.mp hxu_d1
          have hj'_prod : p j'.1 * q j'.1 = p i₁ * q i₁ := by
            have := mem_maxProdCoords.mp hj'_mem
            rw [hp'q'_eq] at this
            simpa [p', q'] using this
          exact ⟨j'.1, mem_maxProdCoords.mpr hj'_prod, eq_starFamily_of_section_eq hsec_eq hj'_star⟩
      · rintro ⟨j, hj_mem, rfl⟩
        simp only [biasedMeasure_starFamily, complVec_apply, sub_sub_cancel]
        exact mem_maxProdCoords.mp hj_mem

/-- Separation inequality in the $J = \emptyset$ boundary regime: if $p_i, q_i \in (0, 1/2]$,
no coordinate satisfies $p_i = q_i = 1 / 2$, and $i_1$ maximizes $p_i q_i$, then every
increasing family $\mathcal{A} \subseteq 2^\iota$ satisfies
$\mu_{\mathbf{p}}(\mathcal{A}) (1 - \mu_{\mathbf{1}-\mathbf{q}}(\mathcal{A})) \le
p_{i_1} q_{i_1}$. -/
theorem biasedMeasure_mul_one_sub_complVec_le_of_not_both_half {ι : Type*} [Fintype ι]
    {i₁ : ι} {p q : ι → ℝ}
    (hp : ∀ i, p i ∈ Set.Ioc 0 (1 / 2)) (hq : ∀ i, q i ∈ Set.Ioc 0 (1 / 2))
    (hnot : ∀ i, ¬ (p i = 1 / 2 ∧ q i = 1 / 2)) (hd₁ : ∀ i, p i * q i ≤ p i₁ * q i₁)
    {𝒜 : Set (Finset ι)} (h𝒜 : IsUpperSet 𝒜) :
    biasedMeasure p 𝒜 * (1 - biasedMeasure (complVec q) 𝒜) ≤ p i₁ * q i₁ :=
  (separation_inductive_aux (Fintype.card ι) rfl i₁ hp hq hnot hd₁ h𝒜).1

/-- Equality characterization for the separation inequality in the $J = \emptyset$ boundary
regime: equality holds if and only if $\mathcal{A} = \mathcal{S}_j$ for some coordinate $j$
attaining $p_j q_j = p_{i_1} q_{i_1}$. -/
theorem biasedMeasure_mul_one_sub_complVec_eq_iff_of_not_both_half {ι : Type*} [Fintype ι]
    {i₁ : ι} {p q : ι → ℝ}
    (hp : ∀ i, p i ∈ Set.Ioc 0 (1 / 2)) (hq : ∀ i, q i ∈ Set.Ioc 0 (1 / 2))
    (hnot : ∀ i, ¬ (p i = 1 / 2 ∧ q i = 1 / 2)) (hd₁ : ∀ i, p i * q i ≤ p i₁ * q i₁)
    {𝒜 : Set (Finset ι)} (h𝒜 : IsUpperSet 𝒜) :
    biasedMeasure p 𝒜 * (1 - biasedMeasure (complVec q) 𝒜) = p i₁ * q i₁ ↔
      ∃ j ∈ maxProdCoords p q (p i₁ * q i₁), 𝒜 = starFamily j :=
  (separation_inductive_aux (Fintype.card ι) rfl i₁ hp hq hnot hd₁ h𝒜).2

/-- Open-range separation inequality: for $\mathbf{p}, \mathbf{q} \in (0, 1/2)^\iota$ with $i_1$
maximizing $p_i q_i$ and any increasing family $\mathcal{A} \subseteq 2^\iota$,
$\mu_{\mathbf{p}}(\mathcal{A}) (1 - \mu_{\mathbf{1}-\mathbf{q}}(\mathcal{A})) \le
p_{i_1} q_{i_1}$. -/
theorem biasedMeasure_mul_one_sub_complVec_le {ι : Type*} [Fintype ι]
    {i₁ : ι} {p q : ι → ℝ}
    (hp : ∀ i, p i ∈ Set.Ioo 0 (1 / 2)) (hq : ∀ i, q i ∈ Set.Ioo 0 (1 / 2))
    (hd₁ : ∀ i, p i * q i ≤ p i₁ * q i₁) {𝒜 : Set (Finset ι)} (h𝒜 : IsUpperSet 𝒜) :
    biasedMeasure p 𝒜 * (1 - biasedMeasure (complVec q) 𝒜) ≤ p i₁ * q i₁ :=
  biasedMeasure_mul_one_sub_complVec_le_of_not_both_half
    (fun i ↦ ⟨(hp i).1, (hp i).2.le⟩) (fun i ↦ ⟨(hq i).1, (hq i).2.le⟩)
    (fun i h ↦ (hp i).2.ne h.1) hd₁ h𝒜

/-- Open-range separation equality characterization: for $\mathbf{p}, \mathbf{q} \in
(0, 1/2)^\iota$ and an increasing family $\mathcal{A} \subseteq 2^\iota$,
$\mu_{\mathbf{p}}(\mathcal{A}) (1 - \mu_{\mathbf{1}-\mathbf{q}}(\mathcal{A})) = p_{i_1} q_{i_1}$
holds if and only if $\mathcal{A} = \mathcal{S}_j$ for some $j \in I$. -/
theorem biasedMeasure_mul_one_sub_complVec_eq_iff {ι : Type*} [Fintype ι]
    {i₁ : ι} {p q : ι → ℝ}
    (hp : ∀ i, p i ∈ Set.Ioo 0 (1 / 2)) (hq : ∀ i, q i ∈ Set.Ioo 0 (1 / 2))
    (hd₁ : ∀ i, p i * q i ≤ p i₁ * q i₁) {𝒜 : Set (Finset ι)} (h𝒜 : IsUpperSet 𝒜) :
    biasedMeasure p 𝒜 * (1 - biasedMeasure (complVec q) 𝒜) = p i₁ * q i₁ ↔
      ∃ j ∈ maxProdCoords p q (p i₁ * q i₁), 𝒜 = starFamily j :=
  biasedMeasure_mul_one_sub_complVec_eq_iff_of_not_both_half
    (fun i ↦ ⟨(hp i).1, (hp i).2.le⟩) (fun i ↦ ⟨(hq i).1, (hq i).2.le⟩)
    (fun i h ↦ (hp i).2.ne h.1) hd₁ h𝒜

/-! ### Sharp Product Inequality and Boundary Equality Characterizations -/

/-- Sharp product inequality resolving the Suda–Tanaka–Tokushige conjecture: for
$\mathbf{p}, \mathbf{q} \in (0, 1/2]^\iota$ with $p_i q_i \le p_{i_1} q_{i_1}$ for all $i$ and
any cross-intersecting families $\mathcal{A}, \mathcal{B} \subseteq 2^\iota$,
$\mu_{\mathbf{p}}(\mathcal{A}) \mu_{\mathbf{q}}(\mathcal{B}) \le p_{i_1} q_{i_1}$. -/
theorem biasedMeasure_mul_le_of_crossIntersecting {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i₁ : ι} {p q : ι → ℝ}
    (hp : ∀ i, p i ∈ Set.Ioc 0 (1 / 2)) (hq : ∀ i, q i ∈ Set.Ioc 0 (1 / 2))
    (hd₁ : ∀ i, p i * q i ≤ p i₁ * q i₁)
    {𝒜 ℬ : Set (Finset ι)} (hcross : Set.CrossIntersecting 𝒜 ℬ) :
    biasedMeasure p 𝒜 * biasedMeasure q ℬ ≤ p i₁ * q i₁ := by
  let r : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hr_pos : ∀ k, 0 < r k := fun k ↦ by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hlt : (1 : ℝ) < (k : ℝ) + 2 := by linarith
    dsimp [r]; linarith [one_div_lt_one_div_of_lt zero_lt_one hlt]
  have hr_lt : ∀ k, r k < 1 := fun k ↦ by
    dsimp [r]; linarith [show 0 < 1 / ((k : ℝ) + 2) by positivity]
  have hr_tendsto : Tendsto r atTop (𝓝 1) := by
    have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [r] using tendsto_const_nhds.sub h0
  have hstep : ∀ k : ℕ, biasedMeasure (fun i ↦ r k * p i) 𝒜 *
      biasedMeasure (fun i ↦ r k * q i) ℬ ≤ r k ^ 2 * (p i₁ * q i₁) := by
    intro k
    have hrp_ioo : ∀ i, r k * p i ∈ Set.Ioo 0 (1 / 2) := fun i ↦
      ⟨mul_pos (hr_pos k) (hp i).1,
        calc r k * p i < 1 * p i := mul_lt_mul_of_pos_right (hr_lt k) (hp i).1
          _ ≤ 1 / 2 := by linarith [(hp i).2]⟩
    have hrq_ioo : ∀ i, r k * q i ∈ Set.Ioo 0 (1 / 2) := fun i ↦
      ⟨mul_pos (hr_pos k) (hq i).1,
        calc r k * q i < 1 * q i := mul_lt_mul_of_pos_right (hr_lt k) (hq i).1
          _ ≤ 1 / 2 := by linarith [(hq i).2]⟩
    have hrp_icc : ∀ i, r k * p i ∈ Set.Icc 0 1 :=
      fun i ↦ ⟨(hrp_ioo i).1.le, by linarith [(hrp_ioo i).2]⟩
    have hrq_icc : ∀ i, r k * q i ∈ Set.Icc 0 1 :=
      fun i ↦ ⟨(hrq_ioo i).1.le, by linarith [(hrq_ioo i).2]⟩
    have hrd₁ : ∀ i, (r k * p i) * (r k * q i) ≤ (r k * p i₁) * (r k * q i₁) := fun i ↦ by
      calc (r k * p i) * (r k * q i) = r k ^ 2 * (p i * q i) := by ring
        _ ≤ r k ^ 2 * (p i₁ * q i₁) := mul_le_mul_of_nonneg_left (hd₁ i) (sq_nonneg _)
        _ = (r k * p i₁) * (r k * q i₁) := by ring
    calc biasedMeasure (fun i ↦ r k * p i) 𝒜 * biasedMeasure (fun i ↦ r k * q i) ℬ
        ≤ biasedMeasure (fun i ↦ r k * p i) (upset 𝒜) *
            biasedMeasure (fun i ↦ r k * q i) (upset ℬ) :=
          mul_le_mul (biasedMeasure_le_upset hrp_icc 𝒜) (biasedMeasure_le_upset hrq_icc ℬ)
            (biasedMeasure_nonneg hrq_icc ℬ) (biasedMeasure_nonneg hrp_icc (upset 𝒜))
      _ ≤ biasedMeasure (fun i ↦ r k * p i) (upset 𝒜) *
            (1 - biasedMeasure (complVec fun i ↦ r k * q i) (upset 𝒜)) :=
          biasedMeasure_mul_le_separation hrp_icc hrq_icc (isUpperSet_upset 𝒜)
            (crossIntersecting_upset hcross)
      _ ≤ (r k * p i₁) * (r k * q i₁) :=
          biasedMeasure_mul_one_sub_complVec_le hrp_ioo hrq_ioo hrd₁ (isUpperSet_upset 𝒜)
      _ = r k ^ 2 * (p i₁ * q i₁) := by ring
  have hcont_p : Continuous (fun s : ℝ ↦ biasedMeasure (fun i ↦ s * p i) 𝒜) :=
    (continuous_biasedMeasure 𝒜).comp (continuous_pi fun i ↦ continuous_id.mul continuous_const)
  have hcont_q : Continuous (fun s : ℝ ↦ biasedMeasure (fun i ↦ s * q i) ℬ) :=
    (continuous_biasedMeasure ℬ).comp (continuous_pi fun i ↦ continuous_id.mul continuous_const)
  have hlhs : Tendsto (fun k ↦ biasedMeasure (fun i ↦ r k * p i) 𝒜 *
      biasedMeasure (fun i ↦ r k * q i) ℬ) atTop
      (𝓝 (biasedMeasure p 𝒜 * biasedMeasure q ℬ)) := by
    have h1 : (fun i ↦ (1 : ℝ) * p i) = p := funext fun i ↦ one_mul (p i)
    have h2 : (fun i ↦ (1 : ℝ) * q i) = q := funext fun i ↦ one_mul (q i)
    simpa [h1, h2] using
      (hcont_p.continuousAt.tendsto.comp hr_tendsto).mul
        (hcont_q.continuousAt.tendsto.comp hr_tendsto)
  have hrhs : Tendsto (fun k ↦ r k ^ 2 * (p i₁ * q i₁)) atTop (𝓝 (p i₁ * q i₁)) := by
    simpa using (hr_tendsto.pow 2).mul tendsto_const_nhds
  exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hstep)

/-- Sufficient condition for the concluding problem: every pair of probability vectors in
$(0, 1/2]^\iota$ is a product-maximizing pair. -/
theorem isProductMaximizerPair_of_le_half {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {p q : ι → ℝ} (hp : ∀ i, p i ∈ Set.Ioc 0 (1 / 2)) (hq : ∀ i, q i ∈ Set.Ioc 0 (1 / 2)) :
    IsProductMaximizerPair p q := by
  rw [isProductMaximizerPair_def]
  refine ⟨fun i ↦ ⟨(hp i).1, by linarith [(hp i).2]⟩,
    fun i ↦ ⟨(hq i).1, by linarith [(hq i).2]⟩, fun 𝒜 ℬ hcross ↦ ?_⟩
  obtain ⟨i₁, _, hi₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ p i * q i)
  rw [hi₁]
  exact biasedMeasure_mul_le_of_crossIntersecting hp hq
    (fun i ↦ hi₁ ▸ Finset.le_sup' (fun j ↦ p j * q j) (Finset.mem_univ i)) hcross

private lemma isUpperSet_and_transversal_of_mul_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i₁ : ι} {p q : ι → ℝ}
    (hp : ∀ i, p i ∈ Set.Ioc 0 (1 / 2)) (hq : ∀ i, q i ∈ Set.Ioc 0 (1 / 2))
    (hd₁ : ∀ i, p i * q i ≤ p i₁ * q i₁)
    {𝒜 ℬ : Set (Finset ι)} (hcross : Set.CrossIntersecting 𝒜 ℬ)
    (heq : biasedMeasure p 𝒜 * biasedMeasure q ℬ = p i₁ * q i₁) :
    IsUpperSet 𝒜 ∧ IsUpperSet ℬ ∧ ℬ = transversal 𝒜 ∧
      biasedMeasure p 𝒜 * (1 - biasedMeasure (complVec q) 𝒜) = p i₁ * q i₁ := by
  have hp_ioo : ∀ i, p i ∈ Set.Ioo 0 1 := fun i ↦ ⟨(hp i).1, by linarith [(hp i).2]⟩
  have hq_ioo : ∀ i, q i ∈ Set.Ioo 0 1 := fun i ↦ ⟨(hq i).1, by linarith [(hq i).2]⟩
  have hp_icc : ∀ i, p i ∈ Set.Icc 0 1 := fun i ↦ ⟨(hp i).1.le, by linarith [(hp i).2]⟩
  have hq_icc : ∀ i, q i ∈ Set.Icc 0 1 := fun i ↦ ⟨(hq i).1.le, by linarith [(hq i).2]⟩
  have hd₁_pos : 0 < p i₁ * q i₁ := mul_pos (hp i₁).1 (hq i₁).1
  have hA_pos : 0 < biasedMeasure p 𝒜 := lt_of_le_of_ne (biasedMeasure_nonneg hp_icc 𝒜) fun h0 ↦
    by rw [← h0, zero_mul] at heq; linarith
  have hB_pos : 0 < biasedMeasure q ℬ := lt_of_le_of_ne (biasedMeasure_nonneg hq_icc ℬ) fun h0 ↦
    by rw [← h0, mul_zero] at heq; linarith
  have hup_bound :=
    biasedMeasure_mul_le_of_crossIntersecting hp hq hd₁ (crossIntersecting_upset hcross)
  have hmul_A := mul_le_mul_of_nonneg_left (biasedMeasure_le_upset hq_icc ℬ)
    (biasedMeasure_nonneg hp_icc (upset 𝒜))
  have hmul_B := mul_le_mul_of_nonneg_right (biasedMeasure_le_upset hp_icc 𝒜) hB_pos.le
  have hupA_eq : biasedMeasure p (upset 𝒜) = biasedMeasure p 𝒜 :=
    (mul_left_inj' hB_pos.ne').mp (by linarith only [heq, hup_bound, hmul_A, hmul_B])
  have hupB_eq : biasedMeasure q (upset ℬ) = biasedMeasure q ℬ :=
    (mul_right_inj' hA_pos.ne').mp (by
      rw [← hupA_eq] at heq ⊢; linarith only [heq, hup_bound, hmul_A])
  have h𝒜 : IsUpperSet 𝒜 := (biasedMeasure_upset_eq_iff_isUpperSet hp_ioo).mp hupA_eq
  have hℬ : IsUpperSet ℬ := (biasedMeasure_upset_eq_iff_isUpperSet hq_ioo).mp hupB_eq
  have hB_sub : ℬ ⊆ transversal 𝒜 := crossIntersecting_iff_subset_transversal.mp hcross
  have htr_bound := biasedMeasure_mul_le_of_crossIntersecting hp hq hd₁
    (𝒜 := 𝒜) (crossIntersecting_iff_subset_transversal.mpr Set.Subset.rfl)
  have hmul_tr : biasedMeasure p 𝒜 * biasedMeasure q (transversal 𝒜) = p i₁ * q i₁ := by
    have h1 := mul_le_mul_of_nonneg_left (biasedMeasure_mono hq_icc hB_sub) hA_pos.le
    linarith only [heq, htr_bound, h1]
  have hB_eq_tr : ℬ = transversal 𝒜 := (biasedMeasure_eq_of_subset_iff hq_ioo hB_sub).mp
    ((mul_right_inj' hA_pos.ne').mp (heq.trans hmul_tr.symm))
  rw [biasedMeasure_transversal h𝒜 q] at hmul_tr
  exact ⟨h𝒜, hℬ, hB_eq_tr, hmul_tr⟩

/-- Strict-range equality characterization (part (i) of the main product theorem): when
$p_{i_1} q_{i_1} < 1 / 4$, a cross-intersecting pair $\mathcal{A}, \mathcal{B}$ attains
$\mu_{\mathbf{p}}(\mathcal{A}) \mu_{\mathbf{q}}(\mathcal{B}) = p_{i_1} q_{i_1}$ if and only if
$\mathcal{A} = \mathcal{B} = \mathcal{S}_j$ for some $j \in I$. -/
theorem biasedMeasure_mul_eq_iff_of_lt_quarter {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i₁ : ι} {p q : ι → ℝ}
    (hp : ∀ i, p i ∈ Set.Ioc 0 (1 / 2)) (hq : ∀ i, q i ∈ Set.Ioc 0 (1 / 2))
    (hd₁ : ∀ i, p i * q i ≤ p i₁ * q i₁) (hlt : p i₁ * q i₁ < 1 / 4)
    {𝒜 ℬ : Set (Finset ι)} (hcross : Set.CrossIntersecting 𝒜 ℬ) :
    biasedMeasure p 𝒜 * biasedMeasure q ℬ = p i₁ * q i₁ ↔
      ∃ j ∈ maxProdCoords p q (p i₁ * q i₁), 𝒜 = starFamily j ∧ ℬ = starFamily j := by
  have hnot : ∀ i, ¬ (p i = 1 / 2 ∧ q i = 1 / 2) := by
    rintro i ⟨hpi, hqi⟩
    have h4 : p i * q i = 1 / 4 := by rw [hpi, hqi]; norm_num
    linarith [hd₁ i]
  refine ⟨fun heq ↦ ?_, ?_⟩
  · obtain ⟨h𝒜, _, hB_tr, hsep_eq⟩ := isUpperSet_and_transversal_of_mul_eq hp hq hd₁ hcross heq
    obtain ⟨j, hj, rfl⟩ :=
      (biasedMeasure_mul_one_sub_complVec_eq_iff_of_not_both_half hp hq hnot hd₁ h𝒜).mp hsep_eq
    rw [transversal_starFamily] at hB_tr
    exact ⟨j, hj, rfl, hB_tr⟩
  · rintro ⟨j, hj, rfl, rfl⟩
    simp only [biasedMeasure_starFamily]
    exact mem_maxProdCoords.mp hj

/-- Identification $I = J \neq \emptyset$ in the boundary case $p_{i_1} q_{i_1} = 1 / 4$. -/
theorem maxProdCoords_eq_halfCoords_of_eq_quarter {ι : Type*} [Fintype ι]
    {i₁ : ι} {p q : ι → ℝ}
    (hp : ∀ i, p i ∈ Set.Ioc 0 (1 / 2)) (hq : ∀ i, q i ∈ Set.Ioc 0 (1 / 2))
    (heq4 : p i₁ * q i₁ = 1 / 4) :
    maxProdCoords p q (p i₁ * q i₁) = halfCoords p q ∧
      (maxProdCoords p q (p i₁ * q i₁)).Nonempty := by
  refine ⟨Finset.ext fun i ↦ ?_, ⟨i₁, mem_maxProdCoords.mpr rfl⟩⟩
  rw [mem_maxProdCoords, mem_halfCoords, heq4]
  refine ⟨fun hprod ↦ ?_, fun ⟨hpi, hqi⟩ ↦ by rw [hpi, hqi]; norm_num⟩
  have hpi := (hp i).2; have hqi := (hq i).2
  have hp0 := (hp i).1; have hq0 := (hq i).1
  constructor <;> nlinarith

private lemma mem_iff_of_forall_sections_eq {ι : Type*} [DecidableEq ι]
    {I : Finset ι} {𝒜 : Set (Finset ι)}
    (hind : ∀ i ∉ I, sectionAbsent 𝒜 i = sectionPresent 𝒜 i) :
    ∀ A B : Finset ι, restrictTo I A = restrictTo I B → (A ∈ 𝒜 ↔ B ∈ 𝒜) := by
  suffices ∀ (k : ℕ) (A B : Finset ι), (A ∆ B).card = k →
      restrictTo I A = restrictTo I B → (A ∈ 𝒜 ↔ B ∈ 𝒜) from
    fun A B hAB ↦ this (A ∆ B).card A B rfl hAB
  intro k
  induction k with
  | zero =>
    intro A B hcard _
    have hAB : A = B := symmDiff_eq_bot.mp (Finset.card_eq_zero.mp hcard)
    rw [hAB]
  | succ m ih =>
    intro A B hcard hrest
    obtain ⟨i, hi_sd⟩ := Finset.card_pos.mp (by rw [hcard]; exact Nat.succ_pos m)
    have hi_not_I : i ∉ I := fun hiI ↦ by
      have hiff := Finset.ext_iff.mp hrest ⟨i, hiI⟩
      simp only [mem_restrictTo] at hiff
      rcases Finset.mem_symmDiff.mp hi_sd with ⟨hiA, hiB⟩ | ⟨hiB, hiA⟩
      · exact hiB (hiff.mp hiA)
      · exact hiA (hiff.mpr hiB)
    let A' : Finset ι := if i ∈ A then A.erase i else insert i A
    have hA_iff_A' : A ∈ 𝒜 ↔ A' ∈ 𝒜 := by
      by_cases hiA : i ∈ A
      · have hA'_eq : A' = embedWithout i (eraseCoord i A) := by
          simp only [A', hiA, ↓reduceIte]
          ext x
          by_cases hxi : x = i
          · subst hxi; simp
          · simp [hxi]
        rw [hA'_eq]
        have hsec := Set.ext_iff.mp (hind i hi_not_I) (eraseCoord i A)
        rw [mem_sectionAbsent, mem_sectionPresent,
          insert_embedWithout_eraseCoord_of_mem hiA] at hsec
        exact hsec.symm
      · have hA'_eq : A' = insert i A := by simp [A', hiA]
        rw [hA'_eq]
        have hsec := Set.ext_iff.mp (hind i hi_not_I) (eraseCoord i A)
        rw [mem_sectionAbsent, mem_sectionPresent, embedWithout_eraseCoord_of_notMem hiA] at hsec
        exact hsec
    have hrest' : restrictTo I A' = restrictTo I B := by
      rw [← hrest]
      ext ⟨x, hxI⟩
      have hxi : x ≠ i := fun h ↦ hi_not_I (h ▸ hxI)
      by_cases hiA : i ∈ A <;> simp [A', hiA, hxi]
    have hsd_eq : A' ∆ B = (A ∆ B).erase i := by
      ext x
      rcases eq_or_ne x i with rfl | hxi
      · simp only [Finset.mem_erase, ne_eq, not_true_eq_false, false_and, iff_false]
        rcases Finset.mem_symmDiff.mp hi_sd with ⟨hiA, hiB⟩ | ⟨hiB, hiA⟩ <;>
          simp [Finset.mem_symmDiff, A', hiA, hiB]
      · by_cases hiA : i ∈ A <;> simp [Finset.mem_symmDiff, A', hiA, hxi]
    have hcard' : (A' ∆ B).card = m := by
      rw [hsd_eq, Finset.card_erase_of_mem hi_sd, hcard]; rfl
    exact hA_iff_A'.trans (ih A' B hcard' hrest')

private lemma ncard_add_ncard_transversal_of_isUpperSet {α : Type*} [Fintype α]
    {ℋ : Set (Finset α)} (hℋ : IsUpperSet ℋ) :
    ℋ.ncard + (transversal ℋ).ncard = 2 ^ Fintype.card α := by
  classical
  rw [transversal_eq_compl_notMem hℋ]
  let e : Finset α ≃ Finset α :=
    { toFun := fun B ↦ Finset.univ \ B
      invFun := fun B ↦ Finset.univ \ B
      left_inv := fun B ↦ by simp
      right_inv := fun B ↦ by simp }
  have himg : e '' ℋᶜ = {B : Finset α | Finset.univ \ B ∉ ℋ} := by
    ext B
    simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_ofPred_eq]
    refine ⟨by rintro ⟨A, hA, rfl⟩; simpa [e] using hA,
      fun h ↦ ⟨Finset.univ \ B, h, by simp [e]⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ e.injective, Set.ncard_add_ncard_compl,
    Nat.card_eq_fintype_card, Fintype.card_finset]

/-- Cross-intersecting property of cylinder lifts of $\mathcal{H}$ and $\mathcal{H}^*$ from a
coordinate subset $I \subseteq \iota$. -/
theorem crossIntersecting_preimage_restrictTo_transversal {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (ℋ : Set (Finset ↥I)) :
    Set.CrossIntersecting {A : Finset ι | restrictTo I A ∈ ℋ}
      {B : Finset ι | restrictTo I B ∈ transversal ℋ} := by
  intro A hA B hB hdisj
  refine mem_transversal.mp hB (restrictTo I A) hA ?_
  rw [Finset.disjoint_left]
  intro x hxB hxA
  exact Finset.disjoint_left.mp hdisj (mem_restrictTo.mp hxA) (mem_restrictTo.mp hxB)

private lemma half_pow_sub_one_div {k : ℕ} (hk : 1 ≤ k) :
    ((2 ^ (k - 1) : ℕ) : ℝ) / 2 ^ k = 1 / 2 := by
  have hpow : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk]
    rw [pow_succ, mul_comm]
  have hpos : (0 : ℝ) < 2 ^ (k - 1) := by positivity
  push_cast; rw [hpow]; field_simp [hpos.ne']

/-- Boundary equality characterization (part (ii) of the main product theorem): when
$p_{i_1} q_{i_1} = 1 / 4$ and $I = \{i : p_i q_i = p_{i_1} q_{i_1}\}$, a cross-intersecting pair
$\mathcal{A}, \mathcal{B}$ satisfies
$\mu_{\mathbf{p}}(\mathcal{A}) \mu_{\mathbf{q}}(\mathcal{B}) = p_{i_1} q_{i_1}$ if and only if
there exists an increasing family $\mathcal{H} \subseteq 2^I$ of size $2^{|I| - 1}$ such that
$\mathcal{A} = \{A : A \cap I \in \mathcal{H}\}$ and
$\mathcal{B} = \{B : B \cap I \in \mathcal{H}^*\}$. -/
theorem biasedMeasure_mul_eq_iff_of_eq_quarter {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i₁ : ι} {p q : ι → ℝ}
    (hp : ∀ i, p i ∈ Set.Ioc 0 (1 / 2)) (hq : ∀ i, q i ∈ Set.Ioc 0 (1 / 2))
    (hd₁ : ∀ i, p i * q i ≤ p i₁ * q i₁) (heq4 : p i₁ * q i₁ = 1 / 4)
    {𝒜 ℬ : Set (Finset ι)} (hcross : Set.CrossIntersecting 𝒜 ℬ) :
    biasedMeasure p 𝒜 * biasedMeasure q ℬ = p i₁ * q i₁ ↔
      ∃ ℋ : Set (Finset ↥(maxProdCoords p q (p i₁ * q i₁))),
        IsUpperSet ℋ ∧
        ℋ.ncard = 2 ^ ((maxProdCoords p q (p i₁ * q i₁)).card - 1) ∧
        𝒜 = {A : Finset ι | restrictTo (maxProdCoords p q (p i₁ * q i₁)) A ∈ ℋ} ∧
        ℬ = {B : Finset ι |
          restrictTo (maxProdCoords p q (p i₁ * q i₁)) B ∈ transversal ℋ} := by
  set I := maxProdCoords p q (p i₁ * q i₁)
  obtain ⟨hIJ, hI_ne⟩ := maxProdCoords_eq_halfCoords_of_eq_quarter hp hq heq4
  have hI_card_pos : 1 ≤ I.card := Finset.card_pos.mpr hI_ne
  have hpI : (fun x : ↥I ↦ p x.1) = fun _ ↦ (1 / 2 : ℝ) :=
    funext fun ⟨_, hx⟩ ↦ (mem_halfCoords.mp (hIJ ▸ hx : _ ∈ halfCoords p q)).1
  have hqI : (fun x : ↥I ↦ q x.1) = fun _ ↦ (1 / 2 : ℝ) :=
    funext fun ⟨_, hx⟩ ↦ (mem_halfCoords.mp (hIJ ▸ hx : _ ∈ halfCoords p q)).2
  refine ⟨fun heq ↦ ?_, ?_⟩
  · obtain ⟨h𝒜, _, hB_tr, hsep_eq⟩ := isUpperSet_and_transversal_of_mul_eq hp hq hd₁ hcross heq
    rw [heq4] at hsep_eq
    set α := biasedMeasure p 𝒜; set β := biasedMeasure (complVec q) 𝒜
    have hp_icc : ∀ i, p i ∈ Set.Icc 0 1 := fun i ↦ ⟨(hp i).1.le, by linarith [(hp i).2]⟩
    have hα0 : 0 ≤ α := biasedMeasure_nonneg hp_icc 𝒜
    have hp_le_cq : ∀ i, p i ≤ complVec q i := fun i ↦ by simp; linarith [(hp i).2, (hq i).2]
    have hα_le_β : α ≤ β := biasedMeasure_mono_coord
      (fun i ↦ (hp i).1.le) (fun i ↦ by simp; linarith [(hq i).1]) hp_le_cq h𝒜
    have hα_mul_le : α * (1 - β) ≤ α * (1 - α) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left hα_le_β 1) hα0
    have hα_half : α = 1 / 2 := by nlinarith [sq_nonneg (α - 1 / 2)]
    have hβ_half : β = 1 / 2 := by nlinarith
    have hind : ∀ i ∉ I, sectionAbsent 𝒜 i = sectionPresent 𝒜 i := by
      intro i hiI
      have hiJ : i ∉ halfCoords p q := hIJ ▸ hiI
      have hpq_lt : p i + q i < 1 :=
        lt_of_le_of_ne (by linarith [(hp i).2, (hq i).2]) fun _ ↦ hiJ (mem_halfCoords.mpr
          ⟨by linarith [(hp i).2, (hq i).2], by linarith [(hp i).2, (hq i).2]⟩)
      let p_i : ι → ℝ := Function.update p i (1 - q i)
      have hp_le_pi : ∀ k, p k ≤ p_i k := fun k ↦ by
        rcases eq_or_ne k i with rfl | hk <;> simp [p_i, *]; linarith [(hp k).2, (hq k).2]
      have hpi_le_cq : ∀ k, p_i k ≤ complVec q k := fun k ↦ by
        rcases eq_or_ne k i with rfl | hk <;> simp [p_i, *]; linarith [(hp k).2, (hq k).2]
      have hpi_ge : α ≤ biasedMeasure p_i 𝒜 := biasedMeasure_mono_coord
        (fun k ↦ (hp k).1.le)
        (fun k ↦ (hpi_le_cq k).trans (by simp; linarith [(hq k).1])) hp_le_pi h𝒜
      have hpi_le : biasedMeasure p_i 𝒜 ≤ β := biasedMeasure_mono_coord
        (fun k ↦ (hp k).1.le.trans (hp_le_pi k))
        (fun k ↦ by simp; linarith [(hq k).1]) hpi_le_cq h𝒜
      have hupd := biasedMeasure_update_sub p i (1 - q i) 𝒜
      change biasedMeasure p_i 𝒜 - α = _ at hupd
      rw [show biasedMeasure p_i 𝒜 = α by linarith, sub_self] at hupd
      have hdiff_zero := (mul_eq_zero.mp hupd.symm).resolve_left (by linarith)
      have hp'_ioo : ∀ j : {j : ι // j ≠ i}, deleteCoord p i j ∈ Set.Ioo 0 1 := fun j ↦ by
        simp only [Set.mem_Ioo, deleteCoord_apply]; exact ⟨(hp j.1).1, by linarith [(hp j.1).2]⟩
      exact (biasedMeasure_eq_of_subset_iff hp'_ioo
        (sectionAbsent_subset_sectionPresent h𝒜 i)).mp (by linarith)
    let liftI : Finset ↥I → Finset ι := fun H ↦ H.map (Function.Embedding.subtype _)
    have hrest_liftI : ∀ H : Finset ↥I, restrictTo I (liftI H) = H := fun H ↦ by
      ext ⟨x, hx⟩; simp [liftI, hx]
    let ℋ : Set (Finset ↥I) := {H | liftI H ∈ 𝒜}
    have hℋ_up : IsUpperSet ℋ := fun _ _ h12 hH₁ ↦ h𝒜 (Finset.map_subset_map.mpr h12) hH₁
    have h𝒜_eq : 𝒜 = {A : Finset ι | restrictTo I A ∈ ℋ} := Set.ext fun A ↦
      mem_iff_of_forall_sections_eq hind A (liftI (restrictTo I A))
        (hrest_liftI (restrictTo I A)).symm
    have hℬ_eq : ℬ = {B : Finset ι | restrictTo I B ∈ transversal ℋ} := by
      rw [hB_tr, h𝒜_eq]; ext B
      simp only [mem_transversal, Set.mem_ofPred_eq]
      refine ⟨fun h H hH hdisj ↦ h (liftI H) (by simpa [hrest_liftI] using hH) ?_,
        fun h A hA hdisj ↦ h (restrictTo I A) hA ?_⟩ <;> rw [Finset.disjoint_left]
      · intro x hxB hxH; obtain ⟨y, hyH, rfl⟩ := Finset.mem_map.mp hxH
        exact Finset.disjoint_left.mp hdisj (mem_restrictTo.mpr hxB) hyH
      · intro y hyB hyA
        exact Finset.disjoint_left.mp hdisj (mem_restrictTo.mp hyB) (mem_restrictTo.mp hyA)
    have hℋ_card : ℋ.ncard = 2 ^ (I.card - 1) := by
      have hm := biasedMeasure_preimage_restrictTo p I ℋ
      rw [← h𝒜_eq, hpI, biasedMeasure_half, Fintype.card_coe] at hm
      change α = (ℋ.ncard : ℝ) / 2 ^ I.card at hm
      rw [hα_half, eq_div_iff (by positivity : (2 : ℝ) ^ I.card ≠ 0)] at hm
      have hpow : (2 : ℝ) ^ I.card = 2 * (2 : ℝ) ^ (I.card - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hI_card_pos]
        rw [pow_succ, mul_comm]
      exact Nat.cast_injective (R := ℝ) (by push_cast; linarith)
    exact ⟨ℋ, hℋ_up, hℋ_card, h𝒜_eq, hℬ_eq⟩
  · rintro ⟨ℋ, hℋ_up, hℋ_card, rfl, rfl⟩
    have htr_card : (transversal ℋ).ncard = 2 ^ (I.card - 1) := by
      have hadd := ncard_add_ncard_transversal_of_isUpperSet hℋ_up
      rw [Fintype.card_coe, hℋ_card] at hadd
      have hpow : 2 ^ I.card = 2 ^ (I.card - 1) + 2 ^ (I.card - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hI_card_pos]
        rw [pow_succ, Nat.mul_two]
      omega
    have hA_meas : biasedMeasure p {A : Finset ι | restrictTo I A ∈ ℋ} = 1 / 2 := by
      rw [biasedMeasure_preimage_restrictTo, hpI, biasedMeasure_half, Fintype.card_coe,
        hℋ_card, half_pow_sub_one_div hI_card_pos]
    have hB_meas : biasedMeasure q {B : Finset ι | restrictTo I B ∈ transversal ℋ} = 1 / 2 := by
      rw [biasedMeasure_preimage_restrictTo, hqI, biasedMeasure_half, Fintype.card_coe,
        htr_card, half_pow_sub_one_div hI_card_pos]
    rw [hA_meas, hB_meas, heq4]; norm_num

/-- Main product bound and complete rigidity theorem: for $\mathbf{p}, \mathbf{q} \in
(0, 1/2]^\iota$ with $i_1$ maximizing $p_i q_i$ and cross-intersecting families
$\mathcal{A}, \mathcal{B} \subseteq 2^\iota$, one has
$\mu_{\mathbf{p}}(\mathcal{A}) \mu_{\mathbf{q}}(\mathcal{B}) \le p_{i_1} q_{i_1}$, together with
complete equality characterizations in both regimes $p_{i_1} q_{i_1} < 1 / 4$ and
$p_{i_1} q_{i_1} = 1 / 4$. -/
theorem main_product_theorem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i₁ : ι} {p q : ι → ℝ}
    (hp : ∀ i, p i ∈ Set.Ioc 0 (1 / 2)) (hq : ∀ i, q i ∈ Set.Ioc 0 (1 / 2))
    (hd₁ : ∀ i, p i * q i ≤ p i₁ * q i₁)
    {𝒜 ℬ : Set (Finset ι)} (hcross : Set.CrossIntersecting 𝒜 ℬ) :
    biasedMeasure p 𝒜 * biasedMeasure q ℬ ≤ p i₁ * q i₁ ∧
      (p i₁ * q i₁ < 1 / 4 →
        (biasedMeasure p 𝒜 * biasedMeasure q ℬ = p i₁ * q i₁ ↔
          ∃ j ∈ maxProdCoords p q (p i₁ * q i₁), 𝒜 = starFamily j ∧ ℬ = starFamily j)) ∧
      (p i₁ * q i₁ = 1 / 4 →
        maxProdCoords p q (p i₁ * q i₁) = halfCoords p q ∧
        (maxProdCoords p q (p i₁ * q i₁)).Nonempty ∧
        (biasedMeasure p 𝒜 * biasedMeasure q ℬ = p i₁ * q i₁ ↔
          ∃ ℋ : Set (Finset ↥(maxProdCoords p q (p i₁ * q i₁))),
            IsUpperSet ℋ ∧
            ℋ.ncard = 2 ^ ((maxProdCoords p q (p i₁ * q i₁)).card - 1) ∧
            𝒜 = {A : Finset ι | restrictTo (maxProdCoords p q (p i₁ * q i₁)) A ∈ ℋ} ∧
            ℬ = {B : Finset ι |
              restrictTo (maxProdCoords p q (p i₁ * q i₁)) B ∈ transversal ℋ})) :=
  ⟨biasedMeasure_mul_le_of_crossIntersecting hp hq hd₁ hcross,
    fun hlt ↦ biasedMeasure_mul_eq_iff_of_lt_quarter hp hq hd₁ hlt hcross,
    fun heq4 ↦
      let ⟨hIJ, hne⟩ := maxProdCoords_eq_halfCoords_of_eq_quarter hp hq heq4
      ⟨hIJ, hne, biasedMeasure_mul_eq_iff_of_eq_quarter hp hq hd₁ heq4 hcross⟩⟩

/-! ### Dichotomy Between $|I| \le 2$ and $|I| \ge 3$ for Boundary Extremizers -/

/-- When $1 \le |I| \le 2$, every increasing family $\mathcal{H} \subseteq 2^I$ of size
$2^{|I| - 1}$ is a coordinate star $\mathcal{S}_j$ with $\mathcal{H}^* = \mathcal{S}_j$ (and
its cylinder lift to $\iota$ is $\mathcal{S}_j$), so no non-star equality case occurs when
$|I| \le 2$. -/
theorem eq_starFamily_of_isUpperSet_ncard_le_two {ι : Type*} {I : Finset ι}
    (hI_ne : I.Nonempty) (hI_le : I.card ≤ 2) {ℋ : Set (Finset ↥I)}
    (hℋ_up : IsUpperSet ℋ) (hℋ_card : ℋ.ncard = 2 ^ (I.card - 1)) :
    ∃ j : ↥I, ℋ = starFamily j ∧ transversal ℋ = starFamily j ∧
      {A : Finset ι | restrictTo I A ∈ ℋ} = starFamily j.1 := by
  classical
  have h1 : 1 ≤ I.card := Finset.card_pos.mpr hI_ne
  have hlift : ∀ j : ↥I, {A : Finset ι | restrictTo I A ∈ starFamily j} = starFamily j.1 :=
    fun j ↦ by ext A; simp
  interval_cases hcard : I.card
  · obtain ⟨x₀, hx₀⟩ := hI_ne
    let j₀ : ↥I := ⟨x₀, hx₀⟩
    have huniq : ∀ y : ↥I, y = j₀ := fun y ↦ by
      have hc1 : Fintype.card ↥I = 1 := by simpa using hcard
      exact Fintype.card_le_one_iff.mp hc1.le y j₀
    have hc : ℋ.ncard = 1 := by simpa [hcard] using hℋ_card
    rcases isUpperSet_cases_of_unique huniq hℋ_up with rfl | rfl | rfl
    · simp at hc
    · exact ⟨j₀, rfl, transversal_starFamily j₀, hlift j₀⟩
    · have huniv : (Set.univ : Set (Finset ↥I)).ncard = 2 := by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_finset, Fintype.card_coe, hcard]
        norm_num
      omega
  · obtain ⟨a, b, hab, hI_ab⟩ := Finset.card_eq_two.mp hcard
    let ja : ↥I := ⟨a, hI_ab ▸ Finset.mem_insert_self a {b}⟩
    let jb : ↥I := ⟨b, hI_ab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩
    have hjab : ja ≠ jb := fun h ↦ hab (congrArg Subtype.val h)
    have huniv_I : (Finset.univ : Finset ↥I) = {ja, jb} := by
      ext ⟨x, hx⟩; rcases (by simpa [hI_ab] using hx : x = a ∨ x = b) with rfl | rfl <;>
        simp [ja, jb]
    have hy_or : ∀ y : ↥I, y = ja ∨ y = jb := fun y ↦ by
      have := Finset.mem_univ y; rw [huniv_I] at this; simpa using this
    have hsubsets : ∀ H : Finset ↥I, H = ∅ ∨ H = {ja} ∨ H = {jb} ∨ H = Finset.univ := fun H ↦ by
      by_cases haH : ja ∈ H <;> by_cases hbH : jb ∈ H
      · exact Or.inr (Or.inr (Or.inr (Finset.ext fun y ↦ by
          rcases hy_or y with rfl | rfl <;> simp [haH, hbH])))
      · exact Or.inr (Or.inl (Finset.ext fun y ↦ by
          rcases hy_or y with rfl | rfl <;> simp [haH, hbH, hjab.symm]))
      · exact Or.inr (Or.inr (Or.inl (Finset.ext fun y ↦ by
          rcases hy_or y with rfl | rfl <;> simp [haH, hbH, hjab])))
      · exact Or.inl (Finset.eq_empty_iff_forall_notMem.mpr fun y hyH ↦ by
          rcases hy_or y with rfl | rfl; exacts [haH hyH, hbH hyH])
    have hc : ℋ.ncard = 2 := by simpa [hcard] using hℋ_card
    have hemp_not : (∅ : Finset ↥I) ∉ ℋ := fun hemp ↦ by
      have hu : ℋ = Set.univ := Set.eq_univ_of_forall fun H ↦ hℋ_up (Finset.empty_subset H) hemp
      have h4 : ℋ.ncard = 4 := by
        rw [hu, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_finset,
          Fintype.card_coe, hcard]; norm_num
      omega
    obtain ⟨H₀, hH₀⟩ : ℋ.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    have huniv_mem : (Finset.univ : Finset ↥I) ∈ ℋ := hℋ_up (Finset.subset_univ H₀) hH₀
    have hemp_ne_univ : (∅ : Finset ↥I) ≠ Finset.univ :=
      (Finset.nonempty_iff_ne_empty.mp ⟨ja, Finset.mem_univ ja⟩).symm
    have hne1 : ({ja} : Finset ↥I) ≠ {jb} := fun h ↦ hjab (Finset.singleton_injective h)
    have hne2 : ({ja} : Finset ↥I) ≠ Finset.univ := fun h ↦
      hjab.symm (Finset.mem_singleton.mp (h.symm ▸ Finset.mem_univ jb))
    have hne3 : ({jb} : Finset ↥I) ≠ Finset.univ := fun h ↦
      hjab (Finset.mem_singleton.mp (h.symm ▸ Finset.mem_univ ja))
    have hnot_both : ¬ (({ja} : Finset ↥I) ∈ ℋ ∧ ({jb} : Finset ↥I) ∈ ℋ) := by
      rintro ⟨hja, hjb⟩
      have hsub : ({({ja} : Finset ↥I), {jb}, Finset.univ} : Set (Finset ↥I)) ⊆ ℋ := by
        rintro H (rfl | rfl | rfl) <;> assumption
      have hnot_in : ({ja} : Finset ↥I) ∉ ({({jb} : Finset ↥I), Finset.univ} : Set (Finset ↥I)) :=
        fun h ↦ by rcases h with h | h; exacts [hne1 h, hne2 h]
      have h3 : ({({ja} : Finset ↥I), {jb}, Finset.univ} : Set (Finset ↥I)).ncard = 3 := by
        rw [Set.ncard_insert_of_notMem hnot_in, Set.ncard_pair hne3]
      have := Set.ncard_le_ncard hsub; omega
    have hsome_sing : ({ja} : Finset ↥I) ∈ ℋ ∨ ({jb} : Finset ↥I) ∈ ℋ := by
      by_contra hnone; push Not at hnone
      have hℋ_univ : ℋ = {Finset.univ} := Set.ext fun H ↦ by
        rw [Set.mem_singleton_iff]
        rcases hsubsets H with rfl | rfl | rfl | rfl
        · exact ⟨fun h ↦ (hemp_not h).elim, fun h ↦ (hemp_ne_univ h).elim⟩
        · exact ⟨fun h ↦ (hnone.1 h).elim, fun h ↦ (hne2 h).elim⟩
        · exact ⟨fun h ↦ (hnone.2 h).elim, fun h ↦ (hne3 h).elim⟩
        · exact ⟨fun _ ↦ rfl, fun _ ↦ huniv_mem⟩
      rw [hℋ_univ, Set.ncard_singleton] at hc; omega
    have hstar_of : ∀ (j k : ↥I), j ≠ k → ({j} : Finset ↥I) ∈ ℋ → ({k} : Finset ↥I) ∉ ℋ →
        (∀ H : Finset ↥I, H = ∅ ∨ H = {j} ∨ H = {k} ∨ H = Finset.univ) → ℋ = starFamily j :=
      fun j k hjk hj hk hsub4 ↦ Set.ext fun H ↦ by
        rw [mem_starFamily]
        rcases hsub4 H with rfl | rfl | rfl | rfl
        · exact ⟨fun h ↦ (hemp_not h).elim, fun h ↦ (Finset.notMem_empty j h).elim⟩
        · exact ⟨fun _ ↦ Finset.mem_singleton_self j, fun _ ↦ hj⟩
        · exact ⟨fun h ↦ (hk h).elim, fun h ↦ (hjk (Finset.mem_singleton.mp h)).elim⟩
        · exact ⟨fun _ ↦ Finset.mem_univ j, fun _ ↦ huniv_mem⟩
    rcases hsome_sing with hja | hjb
    · have hℋ_eq := hstar_of ja jb hjab hja (fun h ↦ hnot_both ⟨hja, h⟩) hsubsets
      exact ⟨ja, hℋ_eq, hℋ_eq ▸ transversal_starFamily ja, hℋ_eq ▸ hlift ja⟩
    · have hℋ_eq := hstar_of jb ja hjab.symm hjb (fun h ↦ hnot_both ⟨h, hjb⟩) fun H ↦ by
        rcases hsubsets H with h | h | h | h
        exacts [Or.inl h, Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inl h), Or.inr (Or.inr (Or.inr h))]
      exact ⟨jb, hℋ_eq, hℋ_eq ▸ transversal_starFamily jb, hℋ_eq ▸ hlift jb⟩

/-- When $|I| \ge 3$ and $p_i = q_i = 1 / 2$ for every $i \in I$, the three-coordinate majority
construction yields an increasing self-transversal family $\mathcal{H} \subseteq 2^I$ of size
$2^{|I| - 1}$ whose cylinder lift $\mathcal{A} = \{A \subseteq \iota : A \cap I \in \mathcal{H}\}$
satisfies $\mathcal{A}$ cross-intersecting with itself, $\mu_{\mathbf{p}}(\mathcal{A}) =
\mu_{\mathbf{q}}(\mathcal{A}) = 1 / 2$, $\mu_{\mathbf{p}}(\mathcal{A})
\mu_{\mathbf{q}}(\mathcal{A}) = 1 / 4$, and $\mathcal{A} \neq \mathcal{S}_j$ for all $j \in \iota$.
-/
theorem exists_nonStar_extremizer_of_three_le_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p q : ι → ℝ} {I : Finset ι}
    (hpI : ∀ i ∈ I, p i = 1 / 2) (hqI : ∀ i ∈ I, q i = 1 / 2) (h3 : 3 ≤ I.card) :
    ∃ ℋ : Set (Finset ↥I),
      IsUpperSet ℋ ∧ transversal ℋ = ℋ ∧ ℋ.ncard = 2 ^ (I.card - 1) ∧
      let 𝒜 : Set (Finset ι) := {A : Finset ι | restrictTo I A ∈ ℋ}
      Set.CrossIntersecting 𝒜 𝒜 ∧ biasedMeasure p 𝒜 = 1 / 2 ∧ biasedMeasure q 𝒜 = 1 / 2 ∧
      biasedMeasure p 𝒜 * biasedMeasure q 𝒜 = 1 / 4 ∧ ∀ j : ι, 𝒜 ≠ starFamily j := by
  obtain ⟨T, _, hT_card⟩ := Finset.exists_subset_card_eq (show 3 ≤ I.attach.card by simpa using h3)
  let ℋ : Set (Finset ↥I) := {H | 2 ≤ (H ∩ T).card}
  have hℋ_up : IsUpperSet ℋ := fun H₁ H₂ h12 hH₁ ↦
    le_trans hH₁ (Finset.card_le_card (Finset.inter_subset_inter_right h12))
  have hcomp : ∀ H : Finset ↥I, Finset.univ \ H ∈ ℋ ↔ H ∉ ℋ := fun H ↦ by
    have hpart : (Finset.univ \ H) ∩ T = T \ (H ∩ T) := by ext x; simp [and_comm]
    have hsubT : H ∩ T ⊆ T := Finset.inter_subset_right
    have hle3 : (H ∩ T).card ≤ 3 := hT_card ▸ Finset.card_le_card hsubT
    simp only [ℋ, Set.mem_ofPred_eq, hpart, Finset.card_sdiff_of_subset hsubT, hT_card]; omega
  have htr_eq : transversal ℋ = ℋ := by
    rw [transversal_eq_compl_notMem hℋ_up]
    ext H; rw [Set.mem_ofPred_eq, hcomp, not_not]
  have hℋ_card : ℋ.ncard = 2 ^ (I.card - 1) := by
    have hadd := ncard_add_ncard_transversal_of_isUpperSet hℋ_up
    rw [htr_eq, Fintype.card_coe] at hadd
    have hpow : 2 ^ I.card = 2 ^ (I.card - 1) + 2 ^ (I.card - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ I.card)]
      rw [pow_succ, Nat.mul_two]
    omega
  refine ⟨ℋ, hℋ_up, htr_eq, hℋ_card, ?_⟩
  intro 𝒜
  have hcross : Set.CrossIntersecting 𝒜 𝒜 := by
    simpa only [htr_eq] using crossIntersecting_preimage_restrictTo_transversal I ℋ
  have hp_sub : (fun x : ↥I ↦ p x.1) = fun _ ↦ (1 / 2 : ℝ) := funext fun ⟨x, hx⟩ ↦ hpI x hx
  have hq_sub : (fun x : ↥I ↦ q x.1) = fun _ ↦ (1 / 2 : ℝ) := funext fun ⟨x, hx⟩ ↦ hqI x hx
  have hp_meas : biasedMeasure p 𝒜 = 1 / 2 := by
    rw [biasedMeasure_preimage_restrictTo, hp_sub, biasedMeasure_half, Fintype.card_coe,
      hℋ_card, half_pow_sub_one_div (by omega)]
  have hq_meas : biasedMeasure q 𝒜 = 1 / 2 := by
    rw [biasedMeasure_preimage_restrictTo, hq_sub, biasedMeasure_half, Fintype.card_coe,
      hℋ_card, half_pow_sub_one_div (by omega)]
  refine ⟨hcross, hp_meas, hq_meas, by rw [hp_meas, hq_meas]; norm_num, fun j hj_star ↦ ?_⟩
  by_cases hjI : j ∈ I
  · have hsing_not : ({j} : Finset ι) ∉ 𝒜 := by
      have hsub_j : restrictTo I ({j} : Finset ι) ∩ T ⊆ {⟨j, hjI⟩} := fun x hx ↦
        Finset.mem_singleton.mpr (Subtype.ext
          (Finset.mem_singleton.mp (mem_restrictTo.mp (Finset.mem_inter.mp hx).1)))
      have hle1 : (restrictTo I ({j} : Finset ι) ∩ T).card ≤ 1 :=
        (Finset.card_le_card hsub_j).trans (by simp)
      change ¬ (2 ≤ (restrictTo I ({j} : Finset ι) ∩ T).card); omega
    exact hsing_not (hj_star ▸ by simp)
  · have hT_map_mem : T.map (Function.Embedding.subtype _) ∈ 𝒜 := by
      have hrest_T : restrictTo I (T.map (Function.Embedding.subtype _)) = T := by
        ext ⟨x, hx⟩; simp [hx]
      change 2 ≤ (restrictTo I (T.map (Function.Embedding.subtype _)) ∩ T).card
      rw [hrest_T, Finset.inter_self, hT_card]; omega
    have hj_not_T : j ∉ T.map (Function.Embedding.subtype _) := by
      simp only [Finset.mem_map, Function.Embedding.coe_subtype, not_exists, not_and]
      rintro ⟨x, hxI⟩ _ rfl; exact hjI hxI
    exact hj_not_T (mem_starFamily.mp (hj_star ▸ hT_map_mem))

end Papers.arxiv_2607_26871
end
