module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Inês Aniceto, Thomas Cass, Samuel Crew,
   "Topological Recursion and Quantum Path Signatures", arXiv:2608.02861 (v1),
   https://arxiv.org/abs/2608.02861. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.Isserlis
public import PaperLib.Probability.RandomMatrixUniversality.UnitaryInvariance
public import PaperLib.Probability.RandomMatrixUniversality.WignerEnsemble
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Basic

import PaperLib.Order.Partition.Pairing
import PaperLib.Probability.Distributions.WickComplex

/-!
# GUE Tuple Trace Expectations and Finite-$N$ Schwinger--Dyson Equations

This module formalizes the independent $d$-tuple Gaussian Unitary Ensemble (`gueTuple`,
`gueTupleMeasure`), ordered matrix words (`matWord`, `skewMatWord`), the entry-level complex Wick
and Gaussian integration-by-parts identities, and the exact finite-$N$ one-trace and two-trace
Schwinger--Dyson loop equations under standard Lean axioms.
-/

public section

open Complex Equiv Equiv.Perm Filter Finset Function MeasureTheory Matrix ProbabilityTheory
open TauCeti TauCeti.Probability
open scoped BigOperators Matrix Nat

namespace Papers.arxiv_2608_02861

noncomputable section

/-! ### 1. GUE Tuple Ensemble and Ordered Matrix Words -/

/-- Joint probability measure of $d$ independent $N \times N$ GUE coordinate arrays. -/
def gueTupleMeasure (d N : ℕ) : Measure (Fin d → Fin N × Fin N → ℝ) :=
  Measure.pi (fun _ : Fin d ↦ ProbabilityTheory.gaussianMatrixMeasure N)

theorem gueTupleMeasure_def (d N : ℕ) :
    gueTupleMeasure d N =
      Measure.pi (fun _ : Fin d ↦ ProbabilityTheory.gaussianMatrixMeasure N) := by
  unfold gueTupleMeasure; rfl

instance instIsProbabilityMeasureGueTupleMeasure (d N : ℕ) :
    IsProbabilityMeasure (gueTupleMeasure d N) := by
  rw [gueTupleMeasure_def]; infer_instance

/-- Tuple of $d$ independent $N \times N$ GUE matrices $A_1, \dots, A_d$ with variance $1/N$. -/
def gueTuple (d N : ℕ) (ω : Fin d → Fin N × Fin N → ℝ) (μ : Fin d) :
    Matrix (Fin N) (Fin N) ℂ :=
  TauCeti.Probability.gaussianEnsemble 2 N (ω μ)

theorem gueTuple_def (d N : ℕ) (ω : Fin d → Fin N × Fin N → ℝ) (μ : Fin d) :
    gueTuple d N ω μ = TauCeti.Probability.gaussianEnsemble 2 N (ω μ) := by
  unfold gueTuple; rfl

/-- Each matrix in `gueTuple d N ω` is Hermitian. -/
theorem isHermitian_gueTuple (d N : ℕ) (ω : Fin d → Fin N × Fin N → ℝ) (μ : Fin d) :
    (gueTuple d N ω μ).IsHermitian := by
  rw [gueTuple_def]
  exact TauCeti.Probability.isHermitian_gaussianEnsemble 2 N (ω μ)

/-- Ordered matrix word $A_I = A_{i_1} \cdots A_{i_n}$ along a word $I$. -/
def matWord {d N : ℕ} (A : Fin d → Matrix (Fin N) (Fin N) ℂ) (I : List (Fin d)) :
    Matrix (Fin N) (Fin N) ℂ :=
  (I.map A).prod

theorem matWord_def {d N : ℕ} (A : Fin d → Matrix (Fin N) (Fin N) ℂ) (I : List (Fin d)) :
    matWord A I = (I.map A).prod := by
  unfold matWord; rfl

@[simp]
theorem matWord_nil {d N : ℕ} (A : Fin d → Matrix (Fin N) (Fin N) ℂ) : matWord A [] = 1 := by
  simp [matWord_def]

@[simp]
theorem matWord_cons {d N : ℕ} (A : Fin d → Matrix (Fin N) (Fin N) ℂ) (μ : Fin d)
    (I : List (Fin d)) : matWord A (μ :: I) = A μ * matWord A I := by
  simp [matWord_def]

theorem matWord_singleton {d N : ℕ} (A : Fin d → Matrix (Fin N) (Fin N) ℂ) (μ : Fin d) :
    matWord A [μ] = A μ := by simp

@[simp]
theorem matWord_append {d N : ℕ} (A : Fin d → Matrix (Fin N) (Fin N) ℂ)
    (I J : List (Fin d)) : matWord A (I ++ J) = matWord A I * matWord A J := by
  simp [matWord_def]

/-- Skew-Hermitian ordered matrix word $(iA)_I = (iA_{i_1}) \cdots (iA_{i_n})$. -/
def skewMatWord {d N : ℕ} (A : Fin d → Matrix (Fin N) (Fin N) ℂ) (I : List (Fin d)) :
    Matrix (Fin N) (Fin N) ℂ :=
  (I.map (fun μ ↦ Complex.I • A μ)).prod

theorem skewMatWord_def {d N : ℕ} (A : Fin d → Matrix (Fin N) (Fin N) ℂ) (I : List (Fin d)) :
    skewMatWord A I = (I.map (fun μ ↦ Complex.I • A μ)).prod := by
  unfold skewMatWord; rfl

@[simp]
theorem skewMatWord_nil {d N : ℕ} (A : Fin d → Matrix (Fin N) (Fin N) ℂ) :
    skewMatWord A [] = 1 := by simp [skewMatWord_def]

@[simp]
theorem skewMatWord_cons {d N : ℕ} (A : Fin d → Matrix (Fin N) (Fin N) ℂ) (μ : Fin d)
    (I : List (Fin d)) : skewMatWord A (μ :: I) = (Complex.I • A μ) * skewMatWord A I := by
  simp [skewMatWord_def]

@[simp]
theorem skewMatWord_append {d N : ℕ} (A : Fin d → Matrix (Fin N) (Fin N) ℂ)
    (I J : List (Fin d)) : skewMatWord A (I ++ J) = skewMatWord A I * skewMatWord A J := by
  simp [skewMatWord_def]

/-- Factoring the scalar $i^{|I|}$ out of `skewMatWord`. -/
theorem skewMatWord_eq_smul {d N : ℕ} (A : Fin d → Matrix (Fin N) (Fin N) ℂ)
    (I : List (Fin d)) : skewMatWord A I = (Complex.I ^ I.length) • matWord A I := by
  induction I with
  | nil => simp
  | cons μ I ih =>
    rw [skewMatWord_cons, matWord_cons, ih, List.length_cons, pow_succ',
      Algebra.smul_mul_assoc, mul_smul_comm, smul_smul]

/-! ### 2. Gaussian Linear-Form Identification, Wick Formula, and Combinatorial Stein Lemma -/

/-- Coordinate equivalence flattening `Fin d × (Fin N × Fin N)` into `Fin (d * (N * N))`. -/
def gueCoordEquiv (d N : ℕ) : (Fin d × (Fin N × Fin N)) ≃ Fin (d * (N * N)) :=
  (Equiv.prodCongr (Equiv.refl (Fin d)) finProdFinEquiv).trans finProdFinEquiv

theorem gueCoordEquiv_def (d N : ℕ) :
    gueCoordEquiv d N =
      (Equiv.prodCongr (Equiv.refl (Fin d)) finProdFinEquiv).trans finProdFinEquiv := by
  unfold gueCoordEquiv; rfl

/-- Measurable equivalence identifying `Fin (d * (N * N)) → ℝ` with GUE tuple sample space. -/
def gueFlatEquiv (d N : ℕ) : (Fin (d * (N * N)) → ℝ) ≃ᵐ (Fin d → Fin N × Fin N → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin d × (Fin N × Fin N) ↦ ℝ)
    (gueCoordEquiv d N).symm).trans (MeasurableEquiv.curry (Fin d) (Fin N × Fin N) ℝ)

theorem gueFlatEquiv_def (d N : ℕ) :
    gueFlatEquiv d N =
      (MeasurableEquiv.piCongrLeft (fun _ : Fin d × (Fin N × Fin N) ↦ ℝ)
        (gueCoordEquiv d N).symm).trans (MeasurableEquiv.curry (Fin d) (Fin N × Fin N) ℝ) := by
  unfold gueFlatEquiv; rfl

private lemma gueFlatEquiv_apply_coord (d N : ℕ) (g : Fin (d * (N * N)) → ℝ)
    (μ : Fin d) (p : Fin N × Fin N) :
    gueFlatEquiv d N g μ p = g (gueCoordEquiv d N (μ, p)) := by
  simp [gueFlatEquiv_def, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]

/-- `gueFlatEquiv d N` pushes `stdRealGaussianPi (d * (N * N))` to `gueTupleMeasure d N`. -/
theorem measurePreserving_gueFlatEquiv (d N : ℕ) :
    MeasurePreserving (gueFlatEquiv d N)
      (ProbabilityTheory.stdRealGaussianPi (d * (N * N))) (gueTupleMeasure d N) := by
  rw [gueFlatEquiv_def, ProbabilityTheory.stdRealGaussianPi_def, gueTupleMeasure_def]
  have h1 := measurePreserving_piCongrLeft
    (fun _ : Fin d × (Fin N × Fin N) ↦ gaussianReal 0 1) (gueCoordEquiv d N).symm
  have h2 : MeasurePreserving (MeasurableEquiv.curry (Fin d) (Fin N × Fin N) ℝ)
      (Measure.pi fun _ : Fin d × (Fin N × Fin N) ↦ gaussianReal 0 1)
      (Measure.pi fun _ : Fin d ↦ ProbabilityTheory.gaussianMatrixMeasure N) := by
    refine ⟨(MeasurableEquiv.curry (Fin d) (Fin N × Fin N) ℝ).measurable, ?_⟩
    simp_rw [ProbabilityTheory.gaussianMatrixMeasure_def, ← Measure.infinitePi_eq_pi]
    exact Measure.infinitePi_map_curry (fun (_ : Fin d) (_ : Fin N × Fin N) ↦ gaussianReal 0 1)
  exact h2.comp h1

private def gueUnitCoeff {N : ℕ} (i j : Fin N) (p : Fin N × Fin N) : ℂ :=
  if i = j then if p = (i, i) then 1 else 0
  else if i < j then
    (if p = (i, j) then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0) +
      (if p = (j, i) then Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0)
  else
    (if p = (j, i) then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0) -
      (if p = (i, j) then Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0)

private def gueEntryCoeff (d N : ℕ) (μ : Fin d) (i j : Fin N) (b : Fin (d * (N * N))) : ℂ :=
  let q := (gueCoordEquiv d N).symm b
  (((Real.sqrt N)⁻¹ : ℝ) : ℂ) * if q.1 = μ then gueUnitCoeff i j q.2 else 0

private lemma gueTuple_gueFlatEquiv_eq_sum_coeff (d N : ℕ) (g : Fin (d * (N * N)) → ℝ)
    (μ : Fin d) (i j : Fin N) :
    gueTuple d N (gueFlatEquiv d N g) μ i j =
      ∑ b : Fin (d * (N * N)), gueEntryCoeff d N μ i j b * (g b : ℂ) := by
  rw [gueTuple_def, ProbabilityTheory.gaussianEnsemble_two_eq_smul_gueMat, Matrix.smul_apply,
    smul_eq_mul, ProbabilityTheory.gueMat_apply, ← (gueCoordEquiv d N).sum_comp]
  simp_rw [gueEntryCoeff, Equiv.symm_apply_apply, mul_assoc, ← Finset.mul_sum]
  congr 1
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, gueUnitCoeff]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp only [hij.ne, hij, ↓reduceIte, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, gueFlatEquiv_apply_coord, div_eq_mul_inv]
    push_cast; ring
  · simp [gueFlatEquiv_apply_coord]
  · simp only [hji.ne', hji.not_gt, ↓reduceIte, sub_mul, Finset.sum_sub_distrib, ite_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, gueFlatEquiv_apply_coord, div_eq_mul_inv]
    push_cast; ring

/-- Any finite product of `gueTuple` matrix entries is integrable under `gueTupleMeasure d N`. -/
theorem gue_integrable_prod_entries {α : Type*} {d N : ℕ} (s : Finset α)
    (col : α → Fin d) (row colIdx : α → Fin N) :
    Integrable (fun ω ↦ ∏ u ∈ s, gueTuple d N ω (col u) (row u) (colIdx u))
      (gueTupleMeasure d N) := by
  have hmp := measurePreserving_gueFlatEquiv d N
  rw [← hmp.integrable_comp_emb (gueFlatEquiv d N).measurableEmbedding]
  refine (ProbabilityTheory.integrable_prod_finset_linForm_stdRealGaussianPi s
    (fun u ↦ gueEntryCoeff d N (col u) (row u) (colIdx u))).congr
    (Filter.Eventually.of_forall fun g ↦ ?_)
  dsimp only [Function.comp_def]
  exact Finset.prod_congr rfl fun u _ ↦ (gueTuple_gueFlatEquiv_eq_sum_coeff d N g _ _ _).symm

/-- Entrywise complex Wick / Isserlis identity for products of `gueTuple` entries. -/
theorem gue_integral_prod_entries {α : Type*} [DecidableEq α] {d N : ℕ} (s : Finset α)
    (col : α → Fin d) (row colIdx : α → Fin N) :
    ∫ ω, (∏ u ∈ s, gueTuple d N ω (col u) (row u) (colIdx u)) ∂gueTupleMeasure d N =
      ∑ P ∈ Finset.univ.filter (fun P : Finpartition s ↦ P.IsPairing),
        ∏ B ∈ P.parts, ProbabilityTheory.pairBlockWeight
          (fun u v ↦ ∫ ω, gueTuple d N ω (col u) (row u) (colIdx u) *
            gueTuple d N ω (col v) (row v) (colIdx v) ∂gueTupleMeasure d N) B := by
  have hmp := measurePreserving_gueFlatEquiv d N
  let c : α → Fin (d * (N * N)) → ℂ := fun u ↦ gueEntryCoeff d N (col u) (row u) (colIdx u)
  rw [← hmp.integral_comp' (fun ω ↦ ∏ u ∈ s, gueTuple d N ω (col u) (row u) (colIdx u))]
  have hlhs : (∫ g, (∏ u ∈ s, gueTuple d N (gueFlatEquiv d N g) (col u) (row u) (colIdx u))
        ∂ProbabilityTheory.stdRealGaussianPi (d * (N * N))) =
      ∫ g, (∏ u ∈ s, ∑ b, c u b * (g b : ℂ))
        ∂ProbabilityTheory.stdRealGaussianPi (d * (N * N)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun g ↦
      Finset.prod_congr rfl fun u _ ↦ gueTuple_gueFlatEquiv_eq_sum_coeff d N g _ _ _)
  rw [hlhs, ProbabilityTheory.integral_prod_finset_linForm_stdRealGaussianPi]
  refine Finset.sum_congr rfl fun P _ ↦ ProbabilityTheory.prod_pairBlockWeight_congr
    fun u _ v _ _ ↦ ?_
  rw [← hmp.integral_comp' (fun ω ↦ gueTuple d N ω (col u) (row u) (colIdx u) *
    gueTuple d N ω (col v) (row v) (colIdx v))]
  let cTwo : Fin 2 → Fin (d * (N * N)) → ℂ := ![c u, c v]
  have hbin := ProbabilityTheory.integral_mul_linForm_stdRealGaussianPi cTwo 0 1
  simp only [ProbabilityTheory.linForm_apply, ProbabilityTheory.pairCov_apply, cTwo,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hbin
  refine hbin.symm.trans (integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_))
  dsimp only
  rw [gueTuple_gueFlatEquiv_eq_sum_coeff, gueTuple_gueFlatEquiv_eq_sum_coeff]

/-- Combinatorial Stein / Gaussian integration-by-parts identity for products of GUE entries. -/
theorem gue_integral_entry_mul_prod_entries {α : Type*} [DecidableEq α] {d N : ℕ}
    {a₀ : α} {s : Finset α} (ha₀ : a₀ ∉ s) (col : α → Fin d) (row colIdx : α → Fin N) :
    ∫ ω, gueTuple d N ω (col a₀) (row a₀) (colIdx a₀) *
        (∏ u ∈ s, gueTuple d N ω (col u) (row u) (colIdx u)) ∂gueTupleMeasure d N =
      ∑ u ∈ s,
        (∫ ω, gueTuple d N ω (col a₀) (row a₀) (colIdx a₀) *
          gueTuple d N ω (col u) (row u) (colIdx u) ∂gueTupleMeasure d N) *
        (∫ ω, (∏ v ∈ s.erase u, gueTuple d N ω (col v) (row v) (colIdx v))
          ∂gueTupleMeasure d N) := by
  let Z : α → (Fin d → Fin N × Fin N → ℝ) → ℂ :=
    fun u ω ↦ gueTuple d N ω (col u) (row u) (colIdx u)
  let K : α → α → ℂ := fun u v ↦ ∫ ω, Z u ω * Z v ω ∂gueTupleMeasure d N
  have hsym : ∀ u v : α, K u v = K v u := fun u v ↦
    integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ mul_comm (Z u ω) (Z v ω))
  have hlhs : (∫ ω, Z a₀ ω * (∏ u ∈ s, Z u ω) ∂gueTupleMeasure d N) =
      ∫ ω, (∏ u ∈ insert a₀ s, Z u ω) ∂gueTupleMeasure d N :=
    integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
      (Finset.prod_insert (f := fun u ↦ Z u ω) ha₀).symm)
  rw [hlhs, gue_integral_prod_entries (insert a₀ s) col row colIdx,
    Finpartition.sum_filter_isPairing_eq_sum_erase (Finset.mem_insert_self a₀ s)
      (ProbabilityTheory.pairBlockWeight K),
    Finset.erase_insert ha₀]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hne : a₀ ≠ u := fun h ↦ ha₀ (h ▸ hu)
  rw [ProbabilityTheory.pairBlockWeight_pair hne (hsym a₀ u)]
  exact congrArg (K a₀ u * ·) (gue_integral_prod_entries (s.erase u) col row colIdx).symm

private lemma sum_gueUnitCoeff_mul {N : ℕ} (i j k l : Fin N) :
    ∑ p : Fin N × Fin N, gueUnitCoeff i j p * gueUnitCoeff k l p =
      if i = l ∧ j = k then 1 else 0 := by
  simp only [gueUnitCoeff]
  set r2 : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  have h2sq : r2 * r2 = (2 : ℂ)⁻¹ := by
    have hr : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    calc r2 * r2 = (((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ : ℝ) : ℂ) :=
          (Complex.ofReal_mul _ _).symm
      _ = (2 : ℂ)⁻¹ := by rw [hr]; push_cast; rfl
  rcases lt_trichotomy i j with hij | rfl | hji <;>
    rcases lt_trichotomy k l with hkl | rfl | hlk
  · simp only [hij.ne, hij, hkl.ne, hkl, ↓reduceIte, add_mul, mul_add, Finset.sum_add_distrib,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, Prod.mk.injEq,
      show ¬ (i = l ∧ j = k) by omega, show ¬ (j = k ∧ i = l) by omega, mul_zero, add_zero,
      zero_add]
    by_cases h : i = k ∧ j = l
    · rcases h with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      rw [show r2 * r2 + (Complex.I * r2) * (Complex.I * r2) = (1 + Complex.I ^ 2) * (r2 * r2)
        by ring, Complex.I_sq]; ring
    · simp [h, show ¬ (j = l ∧ i = k) from fun ⟨hjl, hik⟩ ↦ h ⟨hik, hjl⟩]
  · simp [hij.ne, hij, show ¬ (i = k ∧ j = k) by omega, show ¬ (k = i ∧ k = j) by omega,
      show ¬ (k = j ∧ k = i) by omega]
  · simp only [hij.ne, hij, hlk.ne', hlk.not_gt, ↓reduceIte, add_mul, mul_sub,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, Prod.mk.injEq, show ¬ (i = k ∧ j = l) by omega,
      show ¬ (j = l ∧ i = k) by omega, mul_zero]
    by_cases h : i = l ∧ j = k
    · rcases h with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      rw [show r2 * r2 + 0 - (0 + Complex.I * r2 * (Complex.I * r2)) =
        (1 - Complex.I ^ 2) * (r2 * r2) by ring, Complex.I_sq, h2sq]; norm_num
    · simp [h, show ¬ (j = k ∧ i = l) from fun ⟨hjk, hil⟩ ↦ h ⟨hil, hjk⟩]
  · simp [hkl.ne, hkl, show ¬ (i = k ∧ i = l) by omega, show ¬ (i = l ∧ i = k) by omega]
  · by_cases h : i = k
    · subst h; simp
    · simp [h, Ne.symm h]
  · simp [hlk.ne', hlk.not_gt, show ¬ (i = l ∧ i = k) by omega, show ¬ (i = k ∧ i = l) by omega]
  · simp only [hji.ne', hji.not_gt, hkl.ne, hkl, ↓reduceIte, sub_mul, mul_add,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, Prod.mk.injEq, show ¬ (j = l ∧ i = k) by omega,
      show ¬ (i = k ∧ j = l) by omega, mul_zero]
    by_cases h : i = l ∧ j = k
    · rcases h with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      rw [show r2 * r2 - 0 + (0 - Complex.I * r2 * (Complex.I * r2)) =
        (1 - Complex.I ^ 2) * (r2 * r2) by ring, Complex.I_sq, h2sq]; norm_num
    · simp [h, show ¬ (j = k ∧ i = l) from fun ⟨hjk, hil⟩ ↦ h ⟨hil, hjk⟩]
  · simp [hji.ne', hji.not_gt, show ¬ (i = k ∧ j = k) by omega, show ¬ (k = j ∧ k = i) by omega,
      show ¬ (k = i ∧ k = j) by omega]
  · simp only [hji.ne', hji.not_gt, hlk.ne', hlk.not_gt, ↓reduceIte, sub_mul, mul_sub,
      Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      Prod.mk.injEq, show ¬ (j = k ∧ i = l) by omega, show ¬ (i = l ∧ j = k) by omega,
      mul_zero, sub_zero, zero_sub]
    by_cases h : j = l ∧ i = k
    · rcases h with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      rw [show r2 * r2 - -(Complex.I * r2 * (Complex.I * r2)) =
        (1 + Complex.I ^ 2) * (r2 * r2) by ring, Complex.I_sq]; ring
    · simp [h, show ¬ (i = k ∧ j = l) from fun ⟨hik, hjl⟩ ↦ h ⟨hjl, hik⟩]

/-- Entry covariance of `gueTuple`: $\mathbb{E}[(A_\mu)_{ij} (A_\nu)_{kl}] =
\frac{1}{N} \delta_{\mu\nu} \delta_{il} \delta_{jk}$. -/
theorem integral_gueTuple_entry_mul {d N : ℕ} [NeZero N] (μ ν : Fin d) (i j k l : Fin N) :
    ∫ ω, gueTuple d N ω μ i j * gueTuple d N ω ν k l ∂gueTupleMeasure d N =
      if μ = ν ∧ i = l ∧ j = k then (1 / (N : ℂ)) else 0 := by
  have hmp := measurePreserving_gueFlatEquiv d N
  rw [← hmp.integral_comp' (fun ω ↦ gueTuple d N ω μ i j * gueTuple d N ω ν k l)]
  let cTwo : Fin 2 → Fin (d * (N * N)) → ℂ :=
    ![gueEntryCoeff d N μ i j, gueEntryCoeff d N ν k l]
  have hbin := ProbabilityTheory.integral_mul_linForm_stdRealGaussianPi cTwo 0 1
  simp only [ProbabilityTheory.linForm_apply, ProbabilityTheory.pairCov_apply, cTwo,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hbin
  have hlhs : (∫ g, gueTuple d N (gueFlatEquiv d N g) μ i j *
        gueTuple d N (gueFlatEquiv d N g) ν k l
        ∂ProbabilityTheory.stdRealGaussianPi (d * (N * N))) =
      ∑ b : Fin (d * (N * N)), gueEntryCoeff d N μ i j b * gueEntryCoeff d N ν k l b := by
    rw [← hbin]
    exact integral_congr_ae (Filter.Eventually.of_forall fun g ↦ by
      dsimp only; rw [gueTuple_gueFlatEquiv_eq_sum_coeff, gueTuple_gueFlatEquiv_eq_sum_coeff])
  rw [hlhs, ← (gueCoordEquiv d N).sum_comp]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hNsq : (((Real.sqrt N)⁻¹ : ℝ) : ℂ) * (((Real.sqrt N)⁻¹ : ℝ) : ℂ) = 1 / (N : ℂ) := by
    have hr : (Real.sqrt N)⁻¹ * (Real.sqrt N)⁻¹ = (N : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hNpos.le]
    calc (((Real.sqrt N)⁻¹ : ℝ) : ℂ) * (((Real.sqrt N)⁻¹ : ℝ) : ℂ)
        = ((((Real.sqrt N)⁻¹ * (Real.sqrt N)⁻¹ : ℝ)) : ℂ) := by push_cast; rfl
      _ = 1 / (N : ℂ) := by rw [hr]; push_cast; rw [one_div]
  have hmul : ∀ A B : ℂ,
      ((((Real.sqrt N)⁻¹ : ℝ) : ℂ) * A) * ((((Real.sqrt N)⁻¹ : ℝ) : ℂ) * B) =
        (1 / (N : ℂ)) * (A * B) := fun A B ↦ by rw [mul_mul_mul_comm, hNsq]
  simp_rw [gueEntryCoeff, Equiv.symm_apply_apply, hmul, ← Finset.mul_sum]
  rw [Fintype.sum_prod_type]
  by_cases hμν : μ = ν
  · subst hμν
    simp only [true_and]
    have h_collapse : (∑ α : Fin d, ∑ p : Fin N × Fin N,
        (if α = μ then gueUnitCoeff i j p else 0) *
          (if α = μ then gueUnitCoeff k l p else 0)) =
        ∑ p : Fin N × Fin N, gueUnitCoeff i j p * gueUnitCoeff k l p := by
      rw [Finset.sum_comm]; simp [ite_mul, zero_mul, Finset.sum_ite_eq']
    rw [h_collapse, sum_gueUnitCoeff_mul]
    split_ifs <;> ring
  · simp only [hμν, false_and, ↓reduceIte]
    have h0 : ∀ α : Fin d, (∑ p : Fin N × Fin N,
        (if α = μ then gueUnitCoeff i j p else 0) *
          (if α = ν then gueUnitCoeff k l p else 0)) = 0 := fun α ↦ by
      by_cases hα : α = μ
      · subst hα; simp [hμν]
      · simp [hα]
    rw [Finset.sum_congr rfl fun α _ ↦ h0 α, Finset.sum_const_zero, mul_zero]

/-! ### 3. GUE Trace Expectations and Finite-$N$ Schwinger--Dyson Equations -/

/-- One-trace GUE expectation $\langle \mathrm{tr}\, A_I \rangle$. -/
def gueTraceExp (d N : ℕ) (I : List (Fin d)) : ℂ :=
  ∫ ω, (matWord (gueTuple d N ω) I).trace ∂gueTupleMeasure d N

theorem gueTraceExp_def (d N : ℕ) (I : List (Fin d)) :
    gueTraceExp d N I = ∫ ω, (matWord (gueTuple d N ω) I).trace ∂gueTupleMeasure d N := by
  unfold gueTraceExp; rfl

@[simp]
theorem gueTraceExp_nil (d N : ℕ) : gueTraceExp d N [] = N := by simp [gueTraceExp_def]

/-- Two-trace GUE expectation $\langle \mathrm{tr}\, A_I \, \mathrm{tr}\, A_J \rangle$. -/
def gueTwoTraceExp (d N : ℕ) (I J : List (Fin d)) : ℂ :=
  ∫ ω, (matWord (gueTuple d N ω) I).trace * (matWord (gueTuple d N ω) J).trace
    ∂gueTupleMeasure d N

theorem gueTwoTraceExp_def (d N : ℕ) (I J : List (Fin d)) :
    gueTwoTraceExp d N I J =
      ∫ ω, (matWord (gueTuple d N ω) I).trace * (matWord (gueTuple d N ω) J).trace
        ∂gueTupleMeasure d N := by
  unfold gueTwoTraceExp; rfl

/-- Three-trace GUE expectation
$\langle \mathrm{tr}\, A_K \, \mathrm{tr}\, A_L \, \mathrm{tr}\, A_J \rangle$. -/
def gueThreeTraceExp (d N : ℕ) (K L J : List (Fin d)) : ℂ :=
  ∫ ω, (matWord (gueTuple d N ω) K).trace * (matWord (gueTuple d N ω) L).trace *
    (matWord (gueTuple d N ω) J).trace ∂gueTupleMeasure d N

theorem gueThreeTraceExp_def (d N : ℕ) (K L J : List (Fin d)) :
    gueThreeTraceExp d N K L J =
      ∫ ω, (matWord (gueTuple d N ω) K).trace * (matWord (gueTuple d N ω) L).trace *
        (matWord (gueTuple d N ω) J).trace ∂gueTupleMeasure d N := by
  unfold gueThreeTraceExp; rfl

/-- Connected two-trace GUE expectation
$\langle \mathrm{tr}\, A_I ; \mathrm{tr}\, A_J \rangle_{\mathrm{c}} =
\langle \mathrm{tr}\, A_I \, \mathrm{tr}\, A_J \rangle -
\langle \mathrm{tr}\, A_I \rangle \langle \mathrm{tr}\, A_J \rangle$. -/
def gueTwoTraceConnExp (d N : ℕ) (I J : List (Fin d)) : ℂ :=
  gueTwoTraceExp d N I J - gueTraceExp d N I * gueTraceExp d N J

theorem gueTwoTraceConnExp_def (d N : ℕ) (I J : List (Fin d)) :
    gueTwoTraceConnExp d N I J =
      gueTwoTraceExp d N I J - gueTraceExp d N I * gueTraceExp d N J := by
  unfold gueTwoTraceConnExp; rfl

/-- Normalized finite-$N$ skew-Hermitian GUE moment
$M^N_I = \frac{1}{N} \langle \mathrm{tr}\, (iA)_I \rangle$. -/
def gueMomentFinN (d N : ℕ) (I : List (Fin d)) : ℂ :=
  (1 / (N : ℂ)) * ∫ ω, (skewMatWord (gueTuple d N ω) I).trace ∂gueTupleMeasure d N

theorem gueMomentFinN_def (d N : ℕ) (I : List (Fin d)) :
    gueMomentFinN d N I =
      (1 / (N : ℂ)) * ∫ ω, (skewMatWord (gueTuple d N ω) I).trace ∂gueTupleMeasure d N := by
  unfold gueMomentFinN; rfl

/-- Factoring $M^N_I = \frac{1}{N} i^{|I|} \langle \mathrm{tr}\, A_I \rangle$. -/
theorem gueMomentFinN_eq (d N : ℕ) (I : List (Fin d)) :
    gueMomentFinN d N I = (1 / (N : ℂ)) * Complex.I ^ I.length * gueTraceExp d N I := by
  rw [gueMomentFinN_def, gueTraceExp_def]
  have htr : (∫ ω, (skewMatWord (gueTuple d N ω) I).trace ∂gueTupleMeasure d N) =
      Complex.I ^ I.length * ∫ ω, (matWord (gueTuple d N ω) I).trace ∂gueTupleMeasure d N := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only; rw [skewMatWord_eq_smul, Matrix.trace_smul, smul_eq_mul])
  rw [htr, mul_assoc]

@[simp]
theorem gueMomentFinN_nil {d N : ℕ} [NeZero N] : gueMomentFinN d N [] = 1 := by
  rw [gueMomentFinN_eq, List.length_nil, pow_zero, mul_one, gueTraceExp_nil,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne N))]

/-- Connected finite-$N$ skew-Hermitian two-trace correlator
$M^{\mathrm{conn}}_{K; L} = i^{|K| + |L|} \langle \mathrm{tr}\, A_K ;
\mathrm{tr}\, A_L \rangle_{\mathrm{c}}$. -/
def gueConnMomentFinN (d N : ℕ) (K L : List (Fin d)) : ℂ :=
  Complex.I ^ (K.length + L.length) * gueTwoTraceConnExp d N K L

theorem gueConnMomentFinN_def (d N : ℕ) (K L : List (Fin d)) :
    gueConnMomentFinN d N K L =
      Complex.I ^ (K.length + L.length) * gueTwoTraceConnExp d N K L := by
  unfold gueConnMomentFinN; rfl

private def entryListProd {d N : ℕ} (A : Fin d → Matrix (Fin N) (Fin N) ℂ)
    (L : List (Fin d × Fin N × Fin N)) : ℂ :=
  (L.map fun q ↦ A q.1 q.2.1 q.2.2).prod

private lemma list_map_prod_eq_fin_prod {α : Type*} (f : α → ℂ) :
    ∀ L : List α, (L.map f).prod = ∏ k : Fin L.length, f (L.get k)
  | [] => by simp
  | hd :: tl => by
    rw [List.map_cons, List.prod_cons, list_map_prod_eq_fin_prod f tl]
    exact (Fin.prod_univ_succ fun k : Fin (tl.length + 1) ↦ f ((hd :: tl).get k)).symm

private lemma fin_prod_erase_eq_take_append_drop {α : Type*} (f : α → ℂ) :
    ∀ (L : List α) (k : Fin L.length),
      (∏ i ∈ Finset.univ.erase k, f (L.get i)) =
        ((L.take k.1 ++ L.drop (k.1 + 1)).map f).prod
  | [], k => Fin.elim0 k
  | hd :: tl, k => by
    dsimp only [List.length_cons] at k ⊢
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · have herase : (Finset.univ : Finset (Fin (tl.length + 1))).erase 0 =
          Finset.univ.map ⟨Fin.succ, Fin.succ_injective _⟩ := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map,
          Function.Embedding.coeFn_mk, true_and]
        exact Fin.exists_succ_eq.symm
      rw [herase, Finset.prod_map]
      simp only [Function.Embedding.coeFn_mk, List.get_eq_getElem, Fin.val_zero, List.take_zero,
        List.drop_succ_cons, List.drop_zero, List.nil_append]
      exact (list_map_prod_eq_fin_prod f tl).symm
    · have herase : (Finset.univ : Finset (Fin (tl.length + 1))).erase j.succ =
          insert 0 ((Finset.univ.erase j).map ⟨Fin.succ, Fin.succ_injective _⟩) := by
        ext x; refine Fin.cases ?_ (fun i ↦ ?_) x <;> simp [(Fin.succ_ne_zero j).symm]
      have h0 : (0 : Fin (tl.length + 1)) ∉
          (Finset.univ.erase j).map ⟨Fin.succ, Fin.succ_injective _⟩ := by simp
      rw [herase, Finset.prod_insert h0, Finset.prod_map]
      simp only [Function.Embedding.coeFn_mk, List.get_eq_getElem, List.getElem_cons_succ,
        Fin.val_succ, List.take_succ_cons, List.drop_succ_cons, List.cons_append, List.map_cons,
        List.prod_cons]
      exact congrArg (f hd * ·) (fin_prod_erase_eq_take_append_drop f tl j)

private lemma integrable_entryListProd {d N : ℕ} (L : List (Fin d × Fin N × Fin N)) :
    Integrable (fun ω ↦ entryListProd (gueTuple d N ω) L) (gueTupleMeasure d N) :=
  (gue_integrable_prod_entries (Finset.univ : Finset (Fin L.length))
    (fun k ↦ (L.get k).1) (fun k ↦ (L.get k).2.1) (fun k ↦ (L.get k).2.2)).congr
    (Filter.Eventually.of_forall fun ω ↦
      (list_map_prod_eq_fin_prod (fun q ↦ gueTuple d N ω q.1 q.2.1 q.2.2) L).symm)

private lemma integrable_mul_matWord_of_entryListProd {d N : ℕ}
    {F : (Fin d → Fin N × Fin N → ℝ) → ℂ}
    (hF : ∀ L, Integrable (fun ω ↦ entryListProd (gueTuple d N ω) L * F ω) (gueTupleMeasure d N))
    (I : List (Fin d)) :
    ∀ L x y, Integrable (fun ω ↦ entryListProd (gueTuple d N ω) L *
      (matWord (gueTuple d N ω) I x y * F ω)) (gueTupleMeasure d N) := by
  induction I with
  | nil =>
    intro L x y
    by_cases hxy : x = y
    · subst hxy; simpa using hF L
    · simp [Matrix.one_apply_ne hxy]
  | cons ν I' ih =>
    intro L x y
    refine (integrable_finsetSum Finset.univ fun z _ ↦ ih ((ν, x, z) :: L) z y).congr
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [matWord_cons, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ ↦ by simp [entryListProd]; ring

private lemma gue_stein_entryListProd {d N : ℕ} [NeZero N]
    (μ : Fin d) (i₀ j₀ : Fin N) (L : List (Fin d × Fin N × Fin N)) :
    ∫ ω, gueTuple d N ω μ j₀ i₀ * entryListProd (gueTuple d N ω) L ∂gueTupleMeasure d N =
      (1 / (N : ℂ)) * ∑ k : Fin L.length,
        if L.get k = (μ, i₀, j₀) then
          ∫ ω, entryListProd (gueTuple d N ω) (L.take k.1 ++ L.drop (k.1 + 1))
            ∂gueTupleMeasure d N
        else 0 := by
  let s : Finset (Option (Fin L.length)) := Finset.univ.map ⟨Option.some, Option.some_injective _⟩
  have ha₀ : (none : Option (Fin L.length)) ∉ s := by simp [s]
  let col : Option (Fin L.length) → Fin d | none => μ | some k => (L.get k).1
  let row : Option (Fin L.length) → Fin N | none => j₀ | some k => (L.get k).2.1
  let colIdx : Option (Fin L.length) → Fin N | none => i₀ | some k => (L.get k).2.2
  have hlhs : (∫ ω, gueTuple d N ω μ j₀ i₀ * entryListProd (gueTuple d N ω) L
        ∂gueTupleMeasure d N) =
      ∫ ω, gueTuple d N ω (col none) (row none) (colIdx none) *
        (∏ u ∈ s, gueTuple d N ω (col u) (row u) (colIdx u)) ∂gueTupleMeasure d N :=
    integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [col, row, colIdx, s]
      rw [Finset.prod_map]
      dsimp only [Function.Embedding.coeFn_mk, entryListProd]
      exact congrArg (gueTuple d N ω μ j₀ i₀ * ·)
        (list_map_prod_eq_fin_prod (fun q ↦ gueTuple d N ω q.1 q.2.1 q.2.2) L))
  rw [hlhs, gue_integral_entry_mul_prod_entries ha₀ col row colIdx,
    Finset.sum_map, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [Function.Embedding.coeFn_mk, col, row, colIdx]
  rw [integral_gueTuple_entry_mul]
  have herase : s.erase (some k) =
      (Finset.univ.erase k).map ⟨Option.some, Option.some_injective _⟩ := by
    ext u; cases u <;> simp [s]
  have hrem : (∫ ω, (∏ v ∈ s.erase (some k), gueTuple d N ω (col v) (row v) (colIdx v))
        ∂gueTupleMeasure d N) =
      ∫ ω, entryListProd (gueTuple d N ω) (L.take k.1 ++ L.drop (k.1 + 1))
        ∂gueTupleMeasure d N :=
    integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only; rw [herase, Finset.prod_map]
      exact fin_prod_erase_eq_take_append_drop (fun q ↦ gueTuple d N ω q.1 q.2.1 q.2.2) L k)
  rw [hrem]
  rcases hq : L.get k with ⟨ν, r, c⟩
  by_cases hc : μ = ν ∧ j₀ = c ∧ i₀ = r
  · rcases hc with ⟨rfl, rfl, rfl⟩; simp
  · have hc' : ¬ ((ν, r, c) = (μ, i₀, j₀)) := by
      simp only [Prod.mk.injEq]; rintro ⟨rfl, rfl, rfl⟩; exact hc ⟨rfl, rfl, rfl⟩
    simp [hc, hc']

private def matWordDeriv {d N : ℕ} (A : Fin d → Matrix (Fin N) (Fin N) ℂ)
    (μ : Fin d) (i₀ j₀ : Fin N) (I : List (Fin d)) (x y : Fin N) : ℂ :=
  ∑ k : Fin I.length,
    if I.get k = μ then matWord A (I.take k.1) x i₀ * matWord A (I.drop (k.1 + 1)) j₀ y else 0

private lemma matWordDeriv_cons {d N : ℕ} (A : Fin d → Matrix (Fin N) (Fin N) ℂ)
    (μ ν : Fin d) (i₀ j₀ : Fin N) (I' : List (Fin d)) (x y : Fin N) :
    matWordDeriv A μ i₀ j₀ (ν :: I') x y =
      (if ν = μ then (if x = i₀ then 1 else 0) * matWord A I' j₀ y else 0) +
        ∑ z : Fin N, A ν x z * matWordDeriv A μ i₀ j₀ I' z y := by
  dsimp only [matWordDeriv, List.length_cons]
  rw [Fin.sum_univ_succ]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp only [List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero, List.take_zero,
      List.drop_succ_cons, List.drop_zero, matWord_nil, Matrix.one_apply]
  · simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [List.get_eq_getElem, List.getElem_cons_succ, Fin.val_succ, List.take_succ_cons,
      List.drop_succ_cons, matWord_cons, Matrix.mul_apply]
    by_cases hk : I'[k.1] = μ
    · simp only [hk, ↓reduceIte, Finset.sum_mul]
      exact Finset.sum_congr rfl fun z _ ↦ mul_assoc _ _ _
    · simp [hk]

private lemma integrable_mul_matWordDeriv_of_entryListProd {d N : ℕ}
    {F : (Fin d → Fin N × Fin N → ℝ) → ℂ}
    (hF : ∀ L, Integrable (fun ω ↦ entryListProd (gueTuple d N ω) L * F ω) (gueTupleMeasure d N))
    (μ : Fin d) (i₀ j₀ : Fin N) (I : List (Fin d)) (x y : Fin N) :
    ∀ L, Integrable (fun ω ↦ entryListProd (gueTuple d N ω) L *
      (matWordDeriv (gueTuple d N ω) μ i₀ j₀ I x y * F ω)) (gueTupleMeasure d N) := fun L ↦ by
  refine (integrable_finsetSum Finset.univ (f := fun (k : Fin I.length) ω ↦
      if I.get k = μ then entryListProd (gueTuple d N ω) L *
        (matWord (gueTuple d N ω) (I.take k.1) x i₀ *
          (matWord (gueTuple d N ω) (I.drop (k.1 + 1)) j₀ y * F ω))
      else 0) fun k _ ↦ ?_).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  · by_cases hk : I.get k = μ
    · simp only [hk, ↓reduceIte]
      exact integrable_mul_matWord_of_entryListProd
        (fun L' ↦ integrable_mul_matWord_of_entryListProd hF (I.drop (k.1 + 1)) L' j₀ y)
        (I.take k.1) L x i₀
    · simp only [hk, ↓reduceIte]; exact integrable_zero _ _ _
  · dsimp only; simp [matWordDeriv, Finset.sum_mul, Finset.mul_sum, ite_mul, mul_ite, mul_assoc]

private structure HasGUEStein {d N : ℕ} (μ : Fin d) (i₀ j₀ : Fin N)
    (F dF : (Fin d → Fin N × Fin N → ℝ) → ℂ) : Prop where
  int_F : ∀ L, Integrable (fun ω ↦ entryListProd (gueTuple d N ω) L * F ω) (gueTupleMeasure d N)
  int_dF : ∀ L, Integrable (fun ω ↦ entryListProd (gueTuple d N ω) L * dF ω) (gueTupleMeasure d N)
  stein : ∀ L,
    ∫ ω, gueTuple d N ω μ j₀ i₀ * (entryListProd (gueTuple d N ω) L * F ω) ∂gueTupleMeasure d N =
      (1 / (N : ℂ)) *
        ((∑ q : Fin L.length,
            if L.get q = (μ, i₀, j₀) then
              ∫ ω, entryListProd (gueTuple d N ω) (L.take q.1 ++ L.drop (q.1 + 1)) * F ω
                ∂gueTupleMeasure d N
            else 0) +
         ∫ ω, entryListProd (gueTuple d N ω) L * dF ω ∂gueTupleMeasure d N)

private lemma hasGUEStein_one {d N : ℕ} [NeZero N] (μ : Fin d) (i₀ j₀ : Fin N) :
    HasGUEStein μ i₀ j₀ (fun _ ↦ 1) (fun _ ↦ 0) where
  int_F L := by simpa using integrable_entryListProd L
  int_dF _ := by simp
  stein L := by simpa using gue_stein_entryListProd μ i₀ j₀ L

private lemma HasGUEStein.finset_sum {α : Type*} {d N : ℕ} {μ : Fin d} {i₀ j₀ : Fin N}
    {s : Finset α} {F dF : α → (Fin d → Fin N × Fin N → ℝ) → ℂ}
    (h : ∀ a ∈ s, HasGUEStein μ i₀ j₀ (F a) (dF a)) :
    HasGUEStein μ i₀ j₀ (fun ω ↦ ∑ a ∈ s, F a ω) (fun ω ↦ ∑ a ∈ s, dF a ω) where
  int_F L := by simpa [Finset.mul_sum] using integrable_finsetSum s fun a ha ↦ (h a ha).int_F L
  int_dF L := by simpa [Finset.mul_sum] using integrable_finsetSum s fun a ha ↦ (h a ha).int_dF L
  stein L := by
    have hlhs : (∫ ω, gueTuple d N ω μ j₀ i₀ *
          (entryListProd (gueTuple d N ω) L * ∑ a ∈ s, F a ω) ∂gueTupleMeasure d N) =
        ∑ a ∈ s, ∫ ω, gueTuple d N ω μ j₀ i₀ *
          (entryListProd (gueTuple d N ω) L * F a ω) ∂gueTupleMeasure d N := by
      rw [← integral_finsetSum s fun a ha ↦
        ((h a ha).int_F ((μ, j₀, i₀) :: L)).congr
          (Filter.Eventually.of_forall fun ω ↦ by dsimp only; simp [entryListProd]; ring)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by simp [Finset.mul_sum])
    rw [hlhs, Finset.sum_congr rfl fun a ha ↦ (h a ha).stein L, ← Finset.mul_sum,
      Finset.sum_add_distrib]
    congr 1; congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      by_cases hq : L.get q = (μ, i₀, j₀)
      · simp only [hq, ↓reduceIte]
        rw [← integral_finsetSum s fun a ha ↦ (h a ha).int_F (L.take q.1 ++ L.drop (q.1 + 1))]
        exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by simp [Finset.mul_sum])
      · simp only [hq, ↓reduceIte, Finset.sum_const_zero]
    · rw [← integral_finsetSum s fun a ha ↦ (h a ha).int_dF L]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by simp [Finset.mul_sum])

private lemma HasGUEStein.mul_matWord {d N : ℕ} {μ : Fin d} {i₀ j₀ : Fin N}
    {F dF : (Fin d → Fin N × Fin N → ℝ) → ℂ} (hF : HasGUEStein μ i₀ j₀ F dF)
    (I : List (Fin d)) (x y : Fin N) :
    HasGUEStein μ i₀ j₀
      (fun ω ↦ matWord (gueTuple d N ω) I x y * F ω)
      (fun ω ↦ matWordDeriv (gueTuple d N ω) μ i₀ j₀ I x y * F ω +
        matWord (gueTuple d N ω) I x y * dF ω) := by
  induction I generalizing x with
  | nil =>
    refine ⟨fun L ↦ integrable_mul_matWord_of_entryListProd hF.int_F [] L x y,
      fun L ↦ by
        simpa [matWordDeriv] using integrable_mul_matWord_of_entryListProd hF.int_dF [] L x y,
      fun L ↦ ?_⟩
    by_cases hxy : x = y
    · subst hxy; simpa [matWordDeriv] using hF.stein L
    · simp [matWordDeriv, Matrix.one_apply_ne hxy]
  | cons ν I' ih =>
    refine ⟨fun L ↦ integrable_mul_matWord_of_entryListProd hF.int_F (ν :: I') L x y,
      fun L ↦
        ((integrable_mul_matWordDeriv_of_entryListProd hF.int_F μ i₀ j₀ (ν :: I') x y L).add
          (integrable_mul_matWord_of_entryListProd hF.int_dF (ν :: I') L x y)).congr
          (Filter.Eventually.of_forall fun ω ↦ by simp only [Pi.add_apply]; ring),
      fun L ↦ ?_⟩
    have hlhs : (∫ ω, gueTuple d N ω μ j₀ i₀ * (entryListProd (gueTuple d N ω) L *
          (matWord (gueTuple d N ω) (ν :: I') x y * F ω)) ∂gueTupleMeasure d N) =
        ∑ z : Fin N, ∫ ω, gueTuple d N ω μ j₀ i₀ *
          (entryListProd (gueTuple d N ω) ((ν, x, z) :: L) *
            (matWord (gueTuple d N ω) I' z y * F ω)) ∂gueTupleMeasure d N := by
      rw [← integral_finsetSum Finset.univ fun z _ ↦
        ((ih z).int_F ((μ, j₀, i₀) :: (ν, x, z) :: L)).congr
          (Filter.Eventually.of_forall fun ω ↦ by
            simp only [entryListProd, List.map_cons, List.prod_cons]; ring)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [matWord_cons, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ ↦ by
        simp only [entryListProd, List.map_cons, List.prod_cons]; ring
    rw [hlhs]
    simp_rw [fun z ↦ (ih z).stein ((ν, x, z) :: L), ← Finset.mul_sum, Finset.sum_add_distrib]
    congr 1
    dsimp only [List.length_cons]
    simp_rw [Fin.sum_univ_succ]
    rw [Finset.sum_add_distrib]
    have hL : (∑ z : Fin N, ∑ q : Fin L.length,
          if (((ν, x, z) :: L).get q.succ) = (μ, i₀, j₀) then
            ∫ ω, entryListProd (gueTuple d N ω)
                (((ν, x, z) :: L).take q.succ.1 ++ ((ν, x, z) :: L).drop (q.succ.1 + 1)) *
              (matWord (gueTuple d N ω) I' z y * F ω) ∂gueTupleMeasure d N
          else 0) =
        ∑ q : Fin L.length,
          if L.get q = (μ, i₀, j₀) then
            ∫ ω, entryListProd (gueTuple d N ω) (L.take q.1 ++ L.drop (q.1 + 1)) *
              (matWord (gueTuple d N ω) (ν :: I') x y * F ω) ∂gueTupleMeasure d N
          else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp only [List.get_eq_getElem, List.getElem_cons_succ, Fin.val_succ, List.take_succ_cons,
        List.drop_succ_cons, List.cons_append]
      by_cases hq : L[q.1] = (μ, i₀, j₀)
      · simp only [hq, ↓reduceIte]
        rw [← integral_finsetSum Finset.univ fun z _ ↦
          (ih z).int_F ((ν, x, z) :: (L.take q.1 ++ L.drop (q.1 + 1)))]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        dsimp only; rw [matWord_cons, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ ↦ by
          simp only [entryListProd, List.map_cons, List.prod_cons]; ring
      · simp only [hq, ↓reduceIte, Finset.sum_const_zero]
    have h0 : (∑ z : Fin N,
          if (((ν, x, z) :: L).get 0) = (μ, i₀, j₀) then
            ∫ ω, entryListProd (gueTuple d N ω)
                (((ν, x, z) :: L).take 0 ++ ((ν, x, z) :: L).drop 1) *
              (matWord (gueTuple d N ω) I' z y * F ω) ∂gueTupleMeasure d N
          else 0) =
        ∫ ω, entryListProd (gueTuple d N ω) L *
          ((if ν = μ then (if x = i₀ then 1 else 0) * matWord (gueTuple d N ω) I' j₀ y
            else 0) * F ω) ∂gueTupleMeasure d N := by
      simp only [List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero, List.take_zero,
        List.drop_succ_cons, List.drop_zero, List.nil_append, Prod.mk.injEq]
      by_cases hν : ν = μ
      · subst hν; simp only [true_and, ↓reduceIte]
        by_cases hx : x = i₀
        · subst hx; simp [Finset.sum_ite_eq']
        · simp [hx]
      · simp [hν]
    have hint0 : Integrable (fun ω ↦ entryListProd (gueTuple d N ω) L *
        ((if ν = μ then (if x = i₀ then 1 else 0) * matWord (gueTuple d N ω) I' j₀ y
          else 0) * F ω)) (gueTupleMeasure d N) := by
      by_cases hν : ν = μ
      · subst hν
        by_cases hx : x = i₀
        · subst hx; simpa using (ih j₀).int_F L
        · simp only [↓reduceIte, hx, zero_mul, mul_zero]; exact integrable_zero _ _ _
      · simp only [hν, ↓reduceIte, zero_mul, mul_zero]; exact integrable_zero _ _ _
    have hints := integrable_finsetSum Finset.univ fun z _ ↦ (ih z).int_dF ((ν, x, z) :: L)
    rw [hL, add_comm (∑ z : Fin N, _) _, add_assoc]
    congr 1
    dsimp only [Fin.val_zero, Nat.zero_add]
    rw [h0, ← integral_finsetSum Finset.univ fun z _ ↦ (ih z).int_dF ((ν, x, z) :: L),
      ← integral_add hint0 hints]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [matWordDeriv_cons, matWord_cons, Matrix.mul_apply]
    simp only [entryListProd, List.map_cons, List.prod_cons, add_mul, mul_add, Finset.sum_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib, add_assoc]
    congr 1
    exact Finset.sum_congr rfl fun z _ ↦ by ring

private lemma integrable_mul_trace {d N : ℕ}
    {F : (Fin d → Fin N × Fin N → ℝ) → ℂ}
    (hF : ∀ L, Integrable (fun ω ↦ entryListProd (gueTuple d N ω) L * F ω) (gueTupleMeasure d N))
    (M : List (Fin d)) :
    ∀ L, Integrable (fun ω ↦ entryListProd (gueTuple d N ω) L *
      ((matWord (gueTuple d N ω) M).trace * F ω)) (gueTupleMeasure d N) := fun L ↦
  (integrable_finsetSum Finset.univ fun x _ ↦
    integrable_mul_matWord_of_entryListProd hF M L x x).congr
    (Filter.Eventually.of_forall fun ω ↦ by
      simp only [Matrix.trace, Matrix.diag_apply, Finset.sum_mul, Finset.mul_sum])

private lemma integral_sum_ite_eq {α : Type*} [Fintype α] {d N : ℕ} (P : α → Prop)
    [DecidablePred P] (f : α → (Fin d → Fin N × Fin N → ℝ) → ℂ)
    (hf : ∀ a, P a → Integrable (f a) (gueTupleMeasure d N)) :
    (∑ a : α, if P a then ∫ ω, f a ω ∂gueTupleMeasure d N else 0) =
      ∫ ω, (∑ a : α, if P a then f a ω else 0) ∂gueTupleMeasure d N := by
  have hint : ∀ a : α, Integrable (fun ω ↦ if P a then f a ω else 0) (gueTupleMeasure d N) :=
    fun a ↦ by
      by_cases ha : P a
      · simpa only [ha, ↓reduceIte] using hf a ha
      · simp only [ha, ↓reduceIte]; exact integrable_zero _ _ _
  rw [integral_finsetSum Finset.univ fun a _ ↦ hint a]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : P a
  · simp only [ha, ↓reduceIte]
  · simp only [ha, ↓reduceIte, integral_zero]

/-- Exact finite-$N$ two-trace Schwinger--Dyson equation:
$\langle \mathrm{tr}(A_I A_\mu) \, \mathrm{tr}\, A_J \rangle =
\frac{1}{N} \sum_{I = K \mu L}
\langle \mathrm{tr}\, A_K \, \mathrm{tr}\, A_L \, \mathrm{tr}\, A_J \rangle +
\frac{1}{N} \sum_{J = P \mu Q} \langle \mathrm{tr}(A_I A_Q A_P) \rangle$. -/
theorem gueTwoTraceExp_sd {d N : ℕ} [NeZero N] (I J : List (Fin d)) (μ : Fin d) :
    gueTwoTraceExp d N (I ++ [μ]) J =
      (1 / (N : ℂ)) * (∑ k : Fin I.length,
        if I.get k = μ then
          gueThreeTraceExp d N (I.take k.1) (I.drop (k.1 + 1)) J
        else 0) +
      (1 / (N : ℂ)) * (∑ p : Fin J.length,
        if J.get p = μ then
          gueTraceExp d N (I ++ J.drop (p.1 + 1) ++ J.take p.1)
        else 0) := by
  have hstein : ∀ q : Fin N × Fin N, HasGUEStein μ q.1 q.2
      (fun ω ↦ matWord (gueTuple d N ω) I q.1 q.2 * (matWord (gueTuple d N ω) J).trace)
      (fun ω ↦ matWordDeriv (gueTuple d N ω) μ q.1 q.2 I q.1 q.2 *
          (matWord (gueTuple d N ω) J).trace +
        matWord (gueTuple d N ω) I q.1 q.2 *
          ∑ x₂ : Fin N, matWordDeriv (gueTuple d N ω) μ q.1 q.2 J x₂ x₂) := fun q ↦ by
    have hJ := HasGUEStein.finset_sum (s := (Finset.univ : Finset (Fin N))) fun x₂ _ ↦ by
      simpa using (hasGUEStein_one (d := d) (N := N) μ q.1 q.2).mul_matWord J x₂ x₂
    simpa [Matrix.trace, Matrix.diag_apply] using hJ.mul_matWord I q.1 q.2
  have hint : ∀ q : Fin N × Fin N, Integrable (fun ω ↦
      gueTuple d N ω μ q.2 q.1 *
        (matWord (gueTuple d N ω) I q.1 q.2 * (matWord (gueTuple d N ω) J).trace))
      (gueTupleMeasure d N) := fun q ↦
    ((hstein q).int_F [(μ, q.2, q.1)]).congr (Filter.Eventually.of_forall fun ω ↦ by
      simp [entryListProd])
  have hlhs : gueTwoTraceExp d N (I ++ [μ]) J =
      ∑ q : Fin N × Fin N, ∫ ω, gueTuple d N ω μ q.2 q.1 *
        (matWord (gueTuple d N ω) I q.1 q.2 * (matWord (gueTuple d N ω) J).trace)
        ∂gueTupleMeasure d N := by
    rw [gueTwoTraceExp_def, ← integral_finsetSum Finset.univ fun q _ ↦ hint q]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [Fintype.sum_prod_type, matWord_append, matWord_singleton, Matrix.trace, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun y₁ _ ↦ by ring
  have hstep : ∀ q : Fin N × Fin N,
      (∫ ω, gueTuple d N ω μ q.2 q.1 *
          (matWord (gueTuple d N ω) I q.1 q.2 * (matWord (gueTuple d N ω) J).trace)
          ∂gueTupleMeasure d N) =
        (1 / (N : ℂ)) * ∫ ω, (matWordDeriv (gueTuple d N ω) μ q.1 q.2 I q.1 q.2 *
            (matWord (gueTuple d N ω) J).trace +
          matWord (gueTuple d N ω) I q.1 q.2 *
            ∑ x₂ : Fin N, matWordDeriv (gueTuple d N ω) μ q.1 q.2 J x₂ x₂)
          ∂gueTupleMeasure d N := fun q ↦ by
    simpa [entryListProd] using (hstein q).stein []
  have hint_d : ∀ q : Fin N × Fin N, Integrable (fun ω ↦
      matWordDeriv (gueTuple d N ω) μ q.1 q.2 I q.1 q.2 * (matWord (gueTuple d N ω) J).trace +
      matWord (gueTuple d N ω) I q.1 q.2 *
        ∑ x₂ : Fin N, matWordDeriv (gueTuple d N ω) μ q.1 q.2 J x₂ x₂)
      (gueTupleMeasure d N) := fun q ↦ by simpa [entryListProd] using (hstein q).int_dF []
  rw [hlhs]
  simp_rw [hstep, ← Finset.mul_sum]
  rw [← integral_finsetSum Finset.univ fun q _ ↦ hint_d q, ← mul_add]
  congr 1
  have h1 : ∀ L0, Integrable (fun ω ↦ entryListProd (gueTuple d N ω) L0 * 1)
      (gueTupleMeasure d N) := fun L0 ↦ by simpa using integrable_entryListProd L0
  have hint3 : ∀ K L' : List (Fin d), Integrable (fun ω ↦
      (matWord (gueTuple d N ω) K).trace * (matWord (gueTuple d N ω) L').trace *
        (matWord (gueTuple d N ω) J).trace) (gueTupleMeasure d N) := fun K L' ↦
    (integrable_mul_trace (integrable_mul_trace (integrable_mul_trace h1 J) L') K []).congr
      (Filter.Eventually.of_forall fun ω ↦ by simp [entryListProd, mul_assoc])
  have hint1 : ∀ M : List (Fin d), Integrable (fun ω ↦ (matWord (gueTuple d N ω) M).trace)
      (gueTupleMeasure d N) := fun M ↦
    (integrable_mul_trace h1 M []).congr
      (Filter.Eventually.of_forall fun ω ↦ by simp [entryListProd])
  simp_rw [gueThreeTraceExp_def, gueTraceExp_def]
  rw [integral_sum_ite_eq (fun k : Fin I.length ↦ I.get k = μ) _ (fun k _ ↦ hint3 _ _),
    integral_sum_ite_eq (fun p : Fin J.length ↦ J.get p = μ) _ (fun p _ ↦ hint1 _),
    ← integral_add
      (integrable_finsetSum Finset.univ fun k _ ↦ by
        by_cases hk : I.get k = μ
        · simpa only [hk, ↓reduceIte] using hint3 _ _
        · simp only [hk, ↓reduceIte]; exact integrable_zero _ _ _)
      (integrable_finsetSum Finset.univ fun p _ ↦ by
        by_cases hp : J.get p = μ
        · simpa only [hp, ↓reduceIte] using hint1 _
        · simp only [hp, ↓reduceIte]; exact integrable_zero _ _ _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Fintype.sum_prod_type]
    simp_rw [matWordDeriv, Finset.sum_mul]
    rw [Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : I.get k = μ
    · simp only [hk, ↓reduceIte, ← Finset.sum_mul]
      congr 1
      simp only [Matrix.trace, Matrix.diag_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x₁ _ ↦ (Finset.mul_sum _ _ _).symm
    · simp only [hk, ↓reduceIte, zero_mul, Finset.sum_const_zero]
  · rw [Fintype.sum_prod_type]
    simp_rw [matWordDeriv, Finset.mul_sum]
    have hswap : ∀ x₁ y₁ : Fin N,
        (∑ x₂ : Fin N, ∑ p : Fin J.length,
          matWord (gueTuple d N ω) I x₁ y₁ *
            if J.get p = μ then
              matWord (gueTuple d N ω) (J.take p.1) x₂ x₁ *
                matWord (gueTuple d N ω) (J.drop (p.1 + 1)) y₁ x₂
            else 0) =
        ∑ p : Fin J.length,
          if J.get p = μ then
            ∑ x₂ : Fin N, matWord (gueTuple d N ω) I x₁ y₁ *
              (matWord (gueTuple d N ω) (J.drop (p.1 + 1)) y₁ x₂ *
                matWord (gueTuple d N ω) (J.take p.1) x₂ x₁)
          else 0 := fun x₁ y₁ ↦ by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hp : J.get p = μ
      · simp only [hp, ↓reduceIte]; exact Finset.sum_congr rfl fun x₂ _ ↦ by ring
      · simp only [hp, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    simp_rw [hswap]
    rw [Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : J.get p = μ
    · simp only [hp, ↓reduceIte, matWord_append, Matrix.trace, Matrix.diag_apply,
        Matrix.mul_apply, Finset.mul_sum, mul_assoc]
    · simp only [hp, ↓reduceIte, Finset.sum_const_zero]

/-- Exact finite-$N$ one-trace Schwinger--Dyson identity:
$\langle \mathrm{tr}(A_I A_\mu) \rangle =
\frac{1}{N} \sum_{I = K \mu L} \langle \mathrm{tr}\, A_K \, \mathrm{tr}\, A_L \rangle$. -/
theorem gueTraceExp_append_singleton {d N : ℕ} [NeZero N] (I : List (Fin d)) (μ : Fin d) :
    gueTraceExp d N (I ++ [μ]) =
      (1 / (N : ℂ)) * ∑ k : Fin I.length,
        if I.get k = μ then
          gueTwoTraceExp d N (I.take k.1) (I.drop (k.1 + 1))
        else 0 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h2 := gueTwoTraceExp_sd (d := d) (N := N) I [] μ
  have hl : gueTwoTraceExp d N (I ++ [μ]) [] = gueTraceExp d N (I ++ [μ]) * (N : ℂ) := by
    rw [gueTwoTraceExp_def, gueTraceExp_def, ← integral_mul_const]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by simp)
  have hr : ∀ K L : List (Fin d),
      gueThreeTraceExp d N K L [] = gueTwoTraceExp d N K L * (N : ℂ) := fun K L ↦ by
    rw [gueThreeTraceExp_def, gueTwoTraceExp_def, ← integral_mul_const]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by simp)
  simp only [hl, hr, List.length_nil, Finset.univ_eq_empty, Finset.sum_empty, mul_zero,
    add_zero] at h2
  refine mul_right_cancel₀ hN ?_
  rw [h2, mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> ring

/-- Exact finite-$N$ Schwinger--Dyson equation for normalized skew-Hermitian moments:
$M^N_{I\mu} = -\sum_{I = K \mu L} \bigl(M^N_K M^N_L + \frac{1}{N^2}
M^{\mathrm{conn}}_{K; L}\bigr)$. -/
theorem gueMomentFinN_sd {d N : ℕ} [NeZero N] (I : List (Fin d)) (μ : Fin d) :
    gueMomentFinN d N (I ++ [μ]) =
      -∑ k : Fin I.length,
        if I.get k = μ then
          gueMomentFinN d N (I.take k.1) * gueMomentFinN d N (I.drop (k.1 + 1)) +
            (1 / (N : ℂ) ^ 2) * gueConnMomentFinN d N (I.take k.1) (I.drop (k.1 + 1))
        else 0 := by
  rw [gueMomentFinN_eq, gueTraceExp_append_singleton, List.length_append, List.length_singleton]
  have hpull : (1 / (N : ℂ)) * Complex.I ^ (I.length + 1) *
        ((1 / (N : ℂ)) * ∑ k : Fin I.length,
          if I.get k = μ then gueTwoTraceExp d N (I.take k.1) (I.drop (k.1 + 1)) else 0) =
      -∑ k : Fin I.length,
        (-((1 / (N : ℂ)) ^ 2 * Complex.I ^ (I.length + 1) *
          if I.get k = μ then gueTwoTraceExp d N (I.take k.1) (I.drop (k.1 + 1)) else 0)) := by
    rw [← Finset.sum_neg_distrib]; simp_rw [neg_neg]; rw [← Finset.mul_sum]; ring
  rw [hpull]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : I.get k = μ
  · simp only [hk, ↓reduceIte]
    have hlen : I.length + 1 = (I.take k.1).length + (I.drop (k.1 + 1)).length + 2 := by
      have hklt : k.1 < I.length := k.2
      simp [List.length_take, List.length_drop]; omega
    have hpow : Complex.I ^ (I.length + 1) =
        -(Complex.I ^ (I.take k.1).length * Complex.I ^ (I.drop (k.1 + 1)).length) := by
      rw [hlen, pow_add, pow_add, Complex.I_sq]; ring
    rw [hpow, gueMomentFinN_eq, gueMomentFinN_eq, gueConnMomentFinN_def, pow_add,
      gueTwoTraceConnExp_def]
    ring
  · simp only [hk, ↓reduceIte, mul_zero, neg_zero]

/-- Connected exact finite-$N$ two-trace Schwinger--Dyson equation:
$\langle \mathrm{tr}(A_I A_\mu) ; \mathrm{tr}\, A_J \rangle_{\mathrm{c}} =
\frac{1}{N} \sum_{I = K \mu L}
\bigl(\langle \mathrm{tr}\, A_K \, \mathrm{tr}\, A_L \, \mathrm{tr}\, A_J \rangle -
\langle \mathrm{tr}\, A_K \, \mathrm{tr}\, A_L \rangle \langle \mathrm{tr}\, A_J \rangle\bigr) +
\frac{1}{N} \sum_{J = P \mu Q} \langle \mathrm{tr}(A_I A_Q A_P) \rangle$. -/
theorem gueTwoTraceConnExp_sd {d N : ℕ} [NeZero N] (I J : List (Fin d)) (μ : Fin d) :
    gueTwoTraceConnExp d N (I ++ [μ]) J =
      (1 / (N : ℂ)) * (∑ k : Fin I.length,
        if I.get k = μ then
          gueThreeTraceExp d N (I.take k.1) (I.drop (k.1 + 1)) J -
            gueTwoTraceExp d N (I.take k.1) (I.drop (k.1 + 1)) * gueTraceExp d N J
        else 0) +
      (1 / (N : ℂ)) * (∑ p : Fin J.length,
        if J.get p = μ then
          gueTraceExp d N (I ++ J.drop (p.1 + 1) ++ J.take p.1)
        else 0) := by
  rw [gueTwoTraceConnExp_def, gueTwoTraceExp_sd, gueTraceExp_append_singleton]
  have hsub : ((1 / (N : ℂ)) * ∑ k : Fin I.length,
        if I.get k = μ then gueTwoTraceExp d N (I.take k.1) (I.drop (k.1 + 1)) else 0) *
        gueTraceExp d N J =
      (1 / (N : ℂ)) * ∑ k : Fin I.length,
        if I.get k = μ then
          gueTwoTraceExp d N (I.take k.1) (I.drop (k.1 + 1)) * gueTraceExp d N J
        else 0 := by
    rw [mul_assoc, Finset.sum_mul]; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_; split_ifs <;> ring
  rw [hsub, show ∀ a b c : ℂ, a + b - c = (a - c) + b by intros; ring, ← mul_sub,
    ← Finset.sum_sub_distrib]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> ring

end

end Papers.arxiv_2608_02861
