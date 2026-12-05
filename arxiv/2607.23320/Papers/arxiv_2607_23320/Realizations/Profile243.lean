module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samir Adly, "Support profiles of
   full-capacity Pareto spectra of order three", arXiv:2607.23320 (arXiv:2607.23320v1),
   https://arxiv.org/abs/2607.23320. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23320.Realizations.Profile153

/-!
# Regular Realization of `(2, 4, 3)` (`arXiv:2607.23320v1`, §6.2)

Formalizes Proposition 6.3 and Table 2
of Samir Adly (`arXiv:2607.23320v1`) under standard Lean axioms:

- `matrixA243`: explicit integer `3 × 3` matrix with `9` distinct regular Pareto eigenvalues, full
  agreement `matrixA243.regularParetoSpectrum = matrixA243.paretoSpectrum`, detailed assigned
  profile `(1, 1, 0; 1, 2, 1; 3)`, pairwise disjoint complex principal spectra across all `7`
  nonempty supports, spectral separability, and intrinsic profile `(1, 1, 0; 1, 2, 1; 3)`.

## Main declarations

- `Papers.arxiv_2607_23320.matrixA243`, `Papers.arxiv_2607_23320.matrixA243_def`
- `Papers.arxiv_2607_23320.exists_regularlyProducesPareto_family_matrixA243`
- `Papers.arxiv_2607_23320.regularParetoSpectrum_eq_paretoSpectrum_matrixA243`
- `Papers.arxiv_2607_23320.ncard_regularParetoSpectrum_matrixA243`
- `Papers.arxiv_2607_23320.ncard_paretoSpectrum_matrixA243`
- `Papers.arxiv_2607_23320.exists_assignedSupportMap_matrixA243`
- `Papers.arxiv_2607_23320.no_common_complex_root_charpoly_matrixA243`
- `Papers.arxiv_2607_23320.disjoint_complex_spectrum_submatrix_matrixA243`
- `Papers.arxiv_2607_23320.isSpectrallySeparable_matrixA243`
- `Papers.arxiv_2607_23320.intrinsicDetailedProfile_matrixA243`

## Source correspondence

-  (`support_profiles_ArXiv.tex:1269-1509`): `matrixA243`,
  `exists_regularlyProducesPareto_family_matrixA243`,
  `regularParetoSpectrum_eq_paretoSpectrum_matrixA243`,
  `ncard_regularParetoSpectrum_matrixA243`, `ncard_paretoSpectrum_matrixA243`,
  `exists_assignedSupportMap_matrixA243`.
-  (`support_profiles_ArXiv.tex:1301-1509`):
  `no_common_complex_root_charpoly_matrixA243`, `disjoint_complex_spectrum_submatrix_matrixA243`,
  `isSpectrallySeparable_matrixA243`, `intrinsicDetailedProfile_matrixA243`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_23320

open Matrix Polynomial

/-! ### 1. The realization matrix `A_243` and Proposition 6.3 -/

/-- The integer `3 × 3` realization matrix `A_243` realizing full-capacity
profile `(2, 4, 3)` with detailed support profile `(1, 1, 0; 1, 2, 1; 3)`. -/
def matrixA243 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 10, -4], ![10, 9, -6], ![4, 2, -9]]

theorem matrixA243_def :
    matrixA243 = Matrix.of ![![0, 10, -4], ![10, 9, -6], ![4, 2, -9]] := by rfl

private lemma regularlyProducesPareto_zero_matrixA243 :
    matrixA243.RegularlyProducesPareto {0} 0 := by
  rw [regularlyProducesPareto_singleton_iff]
  refine ⟨by simp [matrixA243], fun j hj ↦ ?_⟩
  fin_cases j
  · exact (hj rfl).elim
  · norm_num [matrixA243]
  · norm_num [matrixA243]

private lemma paretoSupportSpectrum_zero_matrixA243 :
    matrixA243.paretoSupportSpectrum {0} = {0} := by
  ext μ
  simp only [mem_paretoSupportSpectrum_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ regularlyProducesPareto_zero_matrixA243.producesPareto⟩
  rw [producesPareto_singleton_iff] at h
  simpa [matrixA243] using h.1

private lemma regularlyProducesPareto_one_matrixA243 :
    matrixA243.RegularlyProducesPareto {1} 9 := by
  rw [regularlyProducesPareto_singleton_iff]
  refine ⟨by simp [matrixA243], fun j hj ↦ ?_⟩
  fin_cases j
  · norm_num [matrixA243]
  · exact (hj rfl).elim
  · norm_num [matrixA243]

private lemma paretoSupportSpectrum_one_matrixA243 :
    matrixA243.paretoSupportSpectrum {1} = {9} := by
  ext μ
  simp only [mem_paretoSupportSpectrum_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ regularlyProducesPareto_one_matrixA243.producesPareto⟩
  rw [producesPareto_singleton_iff] at h
  simpa [matrixA243] using h.1

private lemma not_producesPareto_two_matrixA243 (μ : ℝ) :
    ¬ matrixA243.ProducesPareto {2} μ := by
  rw [producesPareto_singleton_iff]
  rintro ⟨-, hcol⟩
  have h02 := hcol 0 (by decide)
  norm_num [matrixA243] at h02

/-- Existence of an injective `Fin 9`-indexed family exhausting `matrixA243.paretoSpectrum` such
that each value is regularly produced by its prescribed support with support counts
`(1, 1, 0; 1, 2, 1; 3)`. -/
theorem exists_regularlyProducesPareto_family_matrixA243 :
    ∃ (val : Fin 9 → ℝ) (supp : Fin 9 → Finset (Fin 3)),
      Function.Injective val ∧
      matrixA243.paretoSpectrum = Set.range val ∧
      (∀ i : Fin 9, matrixA243.RegularlyProducesPareto (supp i) (val i)) ∧
      (∀ J : Finset (Fin 3),
        (Finset.univ.filter fun i : Fin 9 ↦ supp i = J).card =
          if J = {0} then 1
          else if J = {1} then 1
          else if J = {0, 1} then 1
          else if J = {0, 2} then 2
          else if J = {1, 2} then 1
          else if J = Finset.univ then 3
          else 0) := by
  obtain ⟨r01_0, r01_1, hr01_0, hr01_1, -, -, hm01_1, hreal01, -⟩ :=
    roots_submatrix_pair_of_sign_changes matrixA243 (a := 0) (b := 1) (by decide)
      (-13 / 2) (-32 / 5) 15 16 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [matrixA243]) (by norm_num [matrixA243])
  obtain ⟨r02_0, r02_1, hr02_0, hr02_1, -, hm02_0, hm02_1, hreal02, -⟩ :=
    roots_submatrix_pair_of_sign_changes matrixA243 (a := 0) (b := 2) (by decide)
      (-33 / 5) (-13 / 2) (-5 / 2) (-12 / 5) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [matrixA243]) (by norm_num [matrixA243])
  obtain ⟨r12_0, r12_1, hr12_0, hr12_1, hquad12_0, -, hm12_1, hreal12, -⟩ :=
    roots_submatrix_pair_of_sign_changes matrixA243 (a := 1) (b := 2) (by decide)
      (-17 / 2) (-8) 8 9 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [matrixA243]) (by norm_num [matrixA243])
  obtain ⟨r123_0, r123_1, r123_2, hr123_0, hr123_1, hr123_2, hm123_0, hm123_1, hm123_2,
      hreal123, -⟩ :=
    roots_charpoly_fin_three_of_sign_changes matrixA243
      (-8) (-15 / 2) (-67 / 10) (-33 / 5) 14 (143 / 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [cubicCharEval_def, matrixA243])
      (by norm_num [cubicCharEval_def, matrixA243])
      (by norm_num [cubicCharEval_def, matrixA243])
  let val : Fin 9 → ℝ :=
    ![r123_0, r123_1, r02_0, r02_1, 0, r12_1, 9, r123_2, r01_1]
  let supp : Fin 9 → Finset (Fin 3) :=
    ![Finset.univ, Finset.univ, {0, 2}, {0, 2}, {0}, {1, 2}, {1}, Finset.univ, {0, 1}]
  have hreg01_1 : matrixA243.RegularlyProducesPareto {0, 1} r01_1 := by
    refine regularlyProducesPareto_pair_of_adjugate_col1 matrixA243 (c := 2) (by decide)
      (by decide) r01_1 hm01_1 (σ := 1) (by simp) ?_ ?_ ?_ <;>
      simp only [matrixA243, of_apply, cons_val_zero, cons_val_one, cons_val_two, head_cons,
        tail_cons, one_mul] <;> linarith [hr01_1.1]
  have hnprod01_0 : ¬ matrixA243.ProducesPareto {0, 1} r01_0 := by
    intro h
    obtain ⟨u₀, u₁, hu₀, hu₁, he0, -, -⟩ :=
      producesPareto_pair_elim (c := 2) (by decide) (by decide) h
    simp only [matrixA243, of_apply, cons_val_zero, cons_val_one] at he0
    nlinarith [hr01_0.2]
  have hreg_pair02 : ∀ (μ : ℝ), (-33 / 5 : ℝ) < μ →
      Polynomial.rootMultiplicity μ
        (matrixA243.submatrix
          (Subtype.val : ↥({0, 2} : Finset (Fin 3)) → Fin 3) Subtype.val).charpoly = 1 →
      matrixA243.RegularlyProducesPareto {0, 2} μ := fun μ hgt hm ↦ by
    refine regularlyProducesPareto_pair_of_adjugate_col0 matrixA243 (c := 1) (by decide)
      (by decide) μ hm (σ := 1) (by simp) ?_ ?_ ?_ <;>
      simp only [matrixA243, of_apply, cons_val_zero, cons_val_one, cons_val_two, head_cons,
        tail_cons, one_mul] <;> linarith
  have hreg12_1 : matrixA243.RegularlyProducesPareto {1, 2} r12_1 := by
    refine regularlyProducesPareto_pair_of_adjugate_col0 matrixA243 (c := 0) (by decide)
      (by decide) r12_1 hm12_1 (σ := 1) (by simp) ?_ ?_ ?_ <;>
      simp only [matrixA243, of_apply, cons_val_zero, cons_val_one, cons_val_two, head_cons,
        tail_cons, one_mul] <;> linarith [hr12_1.1]
  have hnprod12_0 : ¬ matrixA243.ProducesPareto {1, 2} r12_0 := by
    intro h
    obtain ⟨u₀, u₁, -, hu₁, -, he1, hsl⟩ :=
      producesPareto_pair_elim (c := 0) (by decide) (by decide) h
    simp only [matrixA243, of_apply, cons_val_zero, cons_val_one, cons_val_two, head_cons,
      tail_cons] at he1 hsl hquad12_0
    have hr12_0_sq : r12_0 ^ 2 = 69 := by linarith
    have hsl_eq : 2 * (10 * u₀ + -4 * u₁) = (10 * r12_0 + 82) * u₁ := by linarith
    have hneg_factor : 5 * r12_0 - 41 < 0 := by linarith [hr12_0.2]
    have hprod_pos : (5 * r12_0 + 41) * (5 * r12_0 - 41) = 44 := by nlinarith [hr12_0_sq]
    have hneg : 5 * r12_0 + 41 < 0 := by nlinarith
    nlinarith
  have hreg_univ_neg : ∀ (μ : ℝ), (-8 : ℝ) < μ → μ < (-33 / 5 : ℝ) →
      Polynomial.rootMultiplicity μ matrixA243.charpoly = 1 →
      matrixA243.RegularlyProducesPareto Finset.univ μ := fun μ hgt hlt hm ↦ by
    refine regularlyProducesPareto_univ_of_adjugate_col0 matrixA243 μ hm (σ := -1) (by simp)
      ?_ ?_ ?_ <;>
      simp only [matrixA243, of_apply, cons_val_zero, cons_val_one, cons_val_two, head_cons,
        tail_cons]
    · have hp : 0 < μ + 8 := by linarith
      have hn : μ - 8 < 0 := by linarith
      nlinarith [mul_neg_of_pos_of_neg hp hn]
    · linarith
    · linarith
  have hreg123_2 : matrixA243.RegularlyProducesPareto Finset.univ r123_2 := by
    refine regularlyProducesPareto_univ_of_adjugate_col0 matrixA243 r123_2 hm123_2 (σ := 1)
      (by simp) ?_ ?_ ?_ <;>
      simp only [matrixA243, of_apply, cons_val_zero, cons_val_one, cons_val_two, head_cons,
        tail_cons, one_mul]
    · have hp1 : 0 < r123_2 - 14 := by linarith [hr123_2.1]
      have hp2 : 0 < r123_2 + 14 := by linarith [hr123_2.1]
      nlinarith [mul_pos hp1 hp2]
    · linarith [hr123_2.1]
    · linarith [hr123_2.1]
  have hreg_all : ∀ i : Fin 9, matrixA243.RegularlyProducesPareto (supp i) (val i) := by
    intro i
    fin_cases i
    · exact hreg_univ_neg r123_0 hr123_0.1 (by linarith [hr123_0.2]) hm123_0
    · exact hreg_univ_neg r123_1 (by linarith [hr123_1.1]) hr123_1.2 hm123_1
    · exact hreg_pair02 r02_0 hr02_0.1 hm02_0
    · exact hreg_pair02 r02_1 (by linarith [hr02_1.1]) hm02_1
    · exact regularlyProducesPareto_zero_matrixA243
    · exact hreg12_1
    · exact regularlyProducesPareto_one_matrixA243
    · exact hreg123_2
    · exact hreg01_1
  have hmono : StrictMono val := by
    refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
    fin_cases i
    · change r123_0 < r123_1; linarith [hr123_0.2, hr123_1.1]
    · change r123_1 < r02_0; linarith [hr123_1.2, hr02_0.1]
    · change r02_0 < r02_1; linarith [hr02_0.2, hr02_1.1]
    · change r02_1 < 0; linarith [hr02_1.2]
    · change (0 : ℝ) < r12_1; linarith [hr12_1.1]
    · change r12_1 < 9; linarith [hr12_1.2]
    · change (9 : ℝ) < r123_2; linarith [hr123_2.1]
    · change r123_2 < r01_1; linarith [hr123_2.2, hr01_1.1]
  have hinj : Function.Injective val := hmono.injective
  have hexh : matrixA243.paretoSpectrum ⊆ Set.range val := by
    intro μ hμ
    obtain ⟨J, hJ⟩ := matrixA243.isParetoEigenvalue_iff_exists_producesPareto.mp
      (matrixA243.mem_paretoSpectrum_iff.mp hμ)
    rcases finset_fin_three_cases J with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (not_producesPareto_empty _ _ hJ).elim
    · have h0 : μ = 0 := Set.mem_singleton_iff.mp
        (paretoSupportSpectrum_zero_matrixA243 ▸ mem_paretoSupportSpectrum_iff.mpr hJ)
      exact ⟨4, h0.symm⟩
    · have h9 : μ = 9 := Set.mem_singleton_iff.mp
        (paretoSupportSpectrum_one_matrixA243 ▸ mem_paretoSupportSpectrum_iff.mpr hJ)
      exact ⟨6, h9.symm⟩
    · exact (not_producesPareto_two_matrixA243 μ hJ).elim
    · rcases hreal01 μ (isRoot_charpoly_of_producesPareto hJ) with rfl | rfl
      · exact (hnprod01_0 hJ).elim
      · exact ⟨8, rfl⟩
    · rcases hreal02 μ (isRoot_charpoly_of_producesPareto hJ) with rfl | rfl
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    · rcases hreal12 μ (isRoot_charpoly_of_producesPareto hJ) with rfl | rfl
      · exact (hnprod12_0 hJ).elim
      · exact ⟨5, rfl⟩
    · rcases hreal123 μ (isRoot_charpoly_of_producesPareto hJ) with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨7, rfl⟩
  have hspec_eq : matrixA243.paretoSpectrum = Set.range val :=
    (exists_assignedSupportMap_of_injective_family val supp hinj
      (fun i ↦ (hreg_all i).producesPareto) hexh).1
  refine ⟨val, supp, hinj, hspec_eq, hreg_all, fun J ↦ ?_⟩
  rcases finset_fin_three_cases J with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [supp] <;> decide

/-- Every Pareto eigenvalue of `matrixA243` is regular. -/
theorem regularParetoSpectrum_eq_paretoSpectrum_matrixA243 :
    matrixA243.regularParetoSpectrum = matrixA243.paretoSpectrum := by
  refine Set.Subset.antisymm matrixA243.regularParetoSpectrum_subset_paretoSpectrum ?_
  obtain ⟨val, supp, -, hspec, hreg, -⟩ := exists_regularlyProducesPareto_family_matrixA243
  rw [hspec]
  rintro _ ⟨i, rfl⟩
  exact matrixA243.mem_regularParetoSpectrum_iff.mpr
    (matrixA243.isRegularParetoEigenvalue_iff.mpr ⟨supp i, hreg i⟩)

/-- `matrixA243` has `9` distinct Pareto eigenvalues. -/
theorem ncard_paretoSpectrum_matrixA243 : matrixA243.paretoSpectrum.ncard = 9 := by
  obtain ⟨val, _, hinj, hspec, -, -⟩ := exists_regularlyProducesPareto_family_matrixA243
  rw [hspec, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- `matrixA243` has `9` distinct regular Pareto eigenvalues. -/
theorem ncard_regularParetoSpectrum_matrixA243 :
    matrixA243.regularParetoSpectrum.ncard = 9 := by
  rw [regularParetoSpectrum_eq_paretoSpectrum_matrixA243, ncard_paretoSpectrum_matrixA243]

/-- `matrixA243` admits an assigned support map with detailed profile `(1, 1, 0; 1, 2, 1; 3)`. -/
theorem exists_assignedSupportMap_matrixA243 :
    ∃ τ : AssignedSupportMap matrixA243,
      detailedAssignedProfile matrixA243 τ = (1, 1, 0, 1, 2, 1, 3) := by
  obtain ⟨val, supp, hinj, hspec, hreg, hcard⟩ :=
    exists_regularlyProducesPareto_family_matrixA243
  obtain ⟨-, -, τ, hτ⟩ := exists_assignedSupportMap_of_injective_family val supp hinj
    (fun i ↦ (hreg i).producesPareto) hspec.subset
  refine ⟨τ, ?_⟩
  rw [detailedAssignedProfile_def]
  simp only [hτ, hcard]
  decide

/-! ### 2. Table 2: disjoint complex principal spectra -/

private lemma ite_lt_eq_left {α : Type*} {x c : ℝ} [Decidable (x < c)] (h : x < c) (t e : α) :
    (if x < c then t else e) = t := by simp [h]

private lemma ite_lt_eq_right {α : Type*} {x c : ℝ} [Decidable (x < c)] (h : c ≤ x) (t e : α) :
    (if x < c then t else e) = e := by simp [not_lt.mpr h]

private def specTag243 (x : ℝ) : Finset (Fin 3) :=
  if x < -87 / 10 then {2}
  else if x < -8 then {1, 2}
  else if x < -33 / 5 then Finset.univ
  else if x < -13 / 2 then {0, 2}
  else if x < -6 then {0, 1}
  else if x < -1 then {0, 2}
  else if x < 1 then {0}
  else if x < 9 then {1, 2}
  else if x < 10 then {1}
  else if x < 145 / 10 then Finset.univ
  else {0, 1}

private lemma specTag243_of_aeval_eq_zero {J : Finset (Fin 3)} (hJ : J.Nonempty) {z : ℂ}
    (hz : Polynomial.aeval z
      (matrixA243.submatrix (Subtype.val : J → Fin 3) Subtype.val).charpoly = 0) :
    specTag243 z.re = J := by
  rcases finset_fin_three_cases J with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Finset.not_nonempty_empty hJ).elim
  · rw [charpoly_submatrix_singleton, map_sub, aeval_X, aeval_C, sub_eq_zero] at hz
    have hre : z.re = 0 := by rw [hz]; simp [matrixA243]
    rw [hre]; norm_num [specTag243]
  · rw [charpoly_submatrix_singleton, map_sub, aeval_X, aeval_C, sub_eq_zero] at hz
    have hre : z.re = 9 := by rw [hz]; simp [matrixA243]
    rw [hre]; norm_num [specTag243]
  · rw [charpoly_submatrix_singleton, map_sub, aeval_X, aeval_C, sub_eq_zero] at hz
    have hre : z.re = -9 := by rw [hz]; simp [matrixA243]
    rw [hre]; norm_num [specTag243]
  · obtain ⟨r0, r1, hr0, hr1, -, -, -, -, hcomp⟩ :=
      roots_submatrix_pair_of_sign_changes matrixA243 (a := 0) (b := 1) (by decide)
        (-13 / 2) (-32 / 5) 15 16 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [matrixA243]) (by norm_num [matrixA243])
    rcases hcomp z hz with rfl | rfl <;> rw [Complex.ofReal_re] <;> dsimp only [specTag243] <;>
      repeat (first | rw [ite_lt_eq_left (by linarith [hr0.1, hr0.2, hr1.1, hr1.2])]
                    | rw [ite_lt_eq_right (by linarith [hr0.1, hr0.2, hr1.1, hr1.2])])
  · obtain ⟨r0, r1, hr0, hr1, -, -, -, -, hcomp⟩ :=
      roots_submatrix_pair_of_sign_changes matrixA243 (a := 0) (b := 2) (by decide)
        (-33 / 5) (-13 / 2) (-5 / 2) (-12 / 5) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [matrixA243]) (by norm_num [matrixA243])
    rcases hcomp z hz with rfl | rfl <;> rw [Complex.ofReal_re] <;> dsimp only [specTag243] <;>
      repeat (first | rw [ite_lt_eq_left (by linarith [hr0.1, hr0.2, hr1.1, hr1.2])]
                    | rw [ite_lt_eq_right (by linarith [hr0.1, hr0.2, hr1.1, hr1.2])])
  · obtain ⟨r0, r1, hr0, hr1, -, -, -, -, hcomp⟩ :=
      roots_submatrix_pair_of_sign_changes matrixA243 (a := 1) (b := 2) (by decide)
        (-17 / 2) (-8) 8 9 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [matrixA243]) (by norm_num [matrixA243])
    rcases hcomp z hz with rfl | rfl <;> rw [Complex.ofReal_re] <;> dsimp only [specTag243] <;>
      repeat (first | rw [ite_lt_eq_left (by linarith [hr0.1, hr0.2, hr1.1, hr1.2])]
                    | rw [ite_lt_eq_right (by linarith [hr0.1, hr0.2, hr1.1, hr1.2])])
  · obtain ⟨r0, r1, r2, hr0, hr1, hr2, -, -, -, -, hcomp⟩ :=
      roots_charpoly_fin_three_of_sign_changes matrixA243
        (-8) (-15 / 2) (-67 / 10) (-33 / 5) 14 (143 / 10)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [cubicCharEval_def, matrixA243])
        (by norm_num [cubicCharEval_def, matrixA243])
        (by norm_num [cubicCharEval_def, matrixA243])
    rcases hcomp z hz with rfl | rfl | rfl <;> rw [Complex.ofReal_re] <;>
      dsimp only [specTag243] <;>
      repeat (first | rw [ite_lt_eq_left (by linarith [hr0.1, hr0.2, hr1.1, hr1.2, hr2.1, hr2.2])]
                    | rw [ite_lt_eq_right (by linarith [hr0.1, hr0.2, hr1.1, hr1.2, hr2.1, hr2.2])])

/-- Table 2: distinct nonempty principal submatrices of
`matrixA243` have no common complex characteristic root. -/
theorem no_common_complex_root_charpoly_matrixA243 {J K : Finset (Fin 3)} (hJ : J.Nonempty)
    (hK : K.Nonempty) (hJK : J ≠ K) (z : ℂ) :
    ¬ (Polynomial.aeval z
        (matrixA243.submatrix (Subtype.val : J → Fin 3) Subtype.val).charpoly = 0 ∧
      Polynomial.aeval z
        (matrixA243.submatrix (Subtype.val : K → Fin 3) Subtype.val).charpoly = 0) := by
  rintro ⟨hzJ, hzK⟩
  exact hJK ((specTag243_of_aeval_eq_zero hJ hzJ).symm.trans
    (specTag243_of_aeval_eq_zero hK hzK))

/-- Table 2: the complex spectra of distinct nonempty
principal submatrices of `matrixA243` are disjoint. -/
theorem disjoint_complex_spectrum_submatrix_matrixA243 {J K : Finset (Fin 3)} (hJ : J.Nonempty)
    (hK : K.Nonempty) (hJK : J ≠ K) :
    Disjoint
      (spectrum ℂ
        ((matrixA243.submatrix (Subtype.val : J → Fin 3) (Subtype.val : J → Fin 3)).map
          (algebraMap ℝ ℂ)))
      (spectrum ℂ
        ((matrixA243.submatrix (Subtype.val : K → Fin 3) (Subtype.val : K → Fin 3)).map
          (algebraMap ℝ ℂ))) := by
  refine Set.disjoint_left.mpr fun z hzJ hzK ↦ ?_
  rw [mem_complex_spectrum_submatrix_iff] at hzJ hzK
  exact no_common_complex_root_charpoly_matrixA243 hJ hK hJK z ⟨hzJ, hzK⟩

/-- Every Pareto eigenvalue of `matrixA243` has a unique producing support. -/
theorem isSpectrallySeparable_matrixA243 : IsSpectrallySeparable matrixA243 :=
  isSpectrallySeparable_of_no_common_complex_root
    fun hJ hK hJK z ↦ no_common_complex_root_charpoly_matrixA243 hJ hK hJK z

/-- The intrinsic detailed support profile of `matrixA243` is `(1, 1, 0; 1, 2, 1; 3)`. -/
theorem intrinsicDetailedProfile_matrixA243 :
    intrinsicDetailedProfile matrixA243 = (1, 1, 0, 1, 2, 1, 3) := by
  obtain ⟨τ, hτ⟩ := exists_assignedSupportMap_matrixA243
  rw [← detailedAssignedProfile_eq_intrinsicDetailedProfile isSpectrallySeparable_matrixA243 τ, hτ]

end Papers.arxiv_2607_23320
