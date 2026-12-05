module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tenghao Li, Neha Sangwan, Xiaxin Li, Arya
   Mazumdar, "The Noisy Quantitative Group Testing Problem", arXiv:2601.11797 (v2),
   https://arxiv.org/abs/2601.11797. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Extension.TopK
public import PaperLib.Probability.Concentration.KearnsSaul
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic

import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Moments.SubGaussian

/-!
# Shared Definitions for Quantitative Group Testing (`arXiv:2601.11797v2`)

This module formalizes the problem setup, observation models, decoding algorithms, and threshold
expressions from Section 2 (`sec:preliminaries`) and Section 3 (`sec:maintheorems`) of
Li–Sangwan–Li–Mazumdar (*The Noisy Quantitative Group Testing Problem*, `arXiv:2601.11797v2`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_11797.sparseSubsets`, `Papers.arxiv_2601_11797.supportVec`,
  `Papers.arxiv_2601_11797.IsBinaryMatrix`: $k$-sparse defective supports, indicator vectors,
  and binary test matrices.
* `Papers.arxiv_2601_11797.rowBernoulliMeasure`,
  `Papers.arxiv_2601_11797.matrixBernoulliMeasure`,
  `Papers.arxiv_2601_11797.bernoulliMatrixMeasure`,
  `Papers.arxiv_2601_11797.zChannelNoiseMeasure`,
  `Papers.arxiv_2601_11797.gaussianNoiseMeasure`: canonical i.i.d. test matrix and noise laws,
  with entry/row independence and column-swap invariance.
* `Papers.arxiv_2601_11797.noiselessObs`, `Papers.arxiv_2601_11797.gaussianObs`,
  `Papers.arxiv_2601_11797.zChannelObs`: noiseless, additive Gaussian, and Z-channel QGT models.
* `Papers.arxiv_2601_11797.linearScore`, `Papers.arxiv_2601_11797.IsTopKSelector`,
  `Papers.arxiv_2601_11797.isTopKSelector_topKFinset`: correlation-based linear estimator and
  canonical Top-$k$ selector `Order.topKFinset` from `PaperLib.Order.Extension.TopK`.
* `Papers.arxiv_2601_11797.lseObjective`, `Papers.arxiv_2601_11797.IsLSEMinimizer`,
  `Papers.arxiv_2601_11797.lseMinimizer`: least-squares objective and measurable minimizer.
* `Papers.arxiv_2601_11797.zChannelCp`,
  `Papers.arxiv_2601_11797.claimedNoiselessLinearTests`,
  `Papers.arxiv_2601_11797.claimedGaussianLinearTests`,
  `Papers.arxiv_2601_11797.claimedZChannelLinearTests`: continuous extension of $C_p$ and the
  linear-estimator threshold expressions from the main theorems.

## Source correspondence

* Section 2 (`sec:preliminaries`, `main.tex:204-332`): `sparseSubsets`, `supportVec`,
  `bernoulliMatrixMeasure`, `noiselessObs`, `gaussianObs`, `zChannelObs`, `linearScore`,
  `IsTopKSelector`, `lseObjective`, `IsLSEMinimizer`.
* Section 3 (`sec:maintheorems`, `main.tex:343-411`): `zChannelCp`,
  `claimedNoiselessLinearTests`, `claimedGaussianLinearTests`, `claimedZChannelLinearTests`.

## Source notes

* In `main.tex:174, 395, 911`, $C_p$ is written as $\frac{(1-p)^2 \ln(p/(1-p))}{2p - 1}$, which
  has a removable singularity at $p = 1/2$. `zChannelCp` defines
  $C_p = (1 - p)^2 / (4\,\mathrm{kearnsSaulConst}(p))$, matching the formula on $p \ne 1/2$ and
  taking its continuous limit $1/2$ at $p = 1/2$.
-/

public section

namespace Papers.arxiv_2601_11797

open MeasureTheory ProbabilityTheory Real
open scoped Matrix

section SupportsAndMatrices

/-- The finite family of all $k$-element defective supports in `Fin n`. -/
def sparseSubsets (n k : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powersetCard k

/-- Definitional unfolding of `sparseSubsets`. -/
theorem sparseSubsets_def (n k : ℕ) :
    sparseSubsets n k = (Finset.univ : Finset (Fin n)).powersetCard k := by rfl

/-- Membership in `sparseSubsets n k` holds iff `D.card = k`. -/
@[simp, grind =]
theorem mem_sparseSubsets_iff {n k : ℕ} {D : Finset (Fin n)} :
    D ∈ sparseSubsets n k ↔ D.card = k := by
  simp [sparseSubsets_def, Finset.mem_powersetCard]

/-- Cardinality of `sparseSubsets n k`. -/
@[simp, grind =]
theorem card_sparseSubsets (n k : ℕ) : (sparseSubsets n k).card = Nat.choose n k := by
  simp [sparseSubsets_def]

/-- `sparseSubsets n k` is nonempty iff `k ≤ n`. -/
theorem sparseSubsets_nonempty_iff {n k : ℕ} : (sparseSubsets n k).Nonempty ↔ k ≤ n := by
  simp [sparseSubsets_def, Finset.powersetCard_nonempty]

/-- For `1 ≤ k` and `k < n`, `sparseSubsets n k` has at least two elements. -/
theorem two_le_card_sparseSubsets {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    2 ≤ (sparseSubsets n k).card := by
  rw [card_sparseSubsets]
  have hmono : ∀ a b, a ≤ b → b ≤ n / 2 → n.choose a ≤ n.choose b := by
    intro a b hab hb
    induction b with
    | zero =>
      have ha0 : a = 0 := by omega
      subst ha0; exact le_rfl
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt'
      · exact le_rfl
      · exact (ih (by omega) (by omega)).trans
          (Nat.choose_le_succ_of_lt_half_left (by omega))
  calc 2 ≤ n := by omega
    _ = Nat.choose n 1 := (Nat.choose_one_right n).symm
    _ ≤ Nat.choose n k := by
      by_cases hmid : k ≤ n / 2
      · exact hmono 1 k hk hmid
      · have hsym : n - k ≤ n / 2 := by omega
        have hge1 : 1 ≤ n - k := by omega
        rw [← Nat.choose_symm hkn.le]
        exact hmono 1 (n - k) hge1 hsym

/-- Binary support indicator vector in `Fin n → ℝ` for a subset `D : Finset (Fin n)`. -/
noncomputable def supportVec {n : ℕ} (D : Finset (Fin n)) : Fin n → ℝ :=
  fun j ↦ if j ∈ D then 1 else 0

/-- Definitional unfolding of `supportVec`. -/
theorem supportVec_def {n : ℕ} (D : Finset (Fin n)) :
    supportVec D = fun j ↦ if j ∈ D then (1 : ℝ) else 0 := by rfl

/-- Pointwise evaluation of `supportVec`. -/
@[simp, grind =]
theorem supportVec_apply {n : ℕ} (D : Finset (Fin n)) (j : Fin n) :
    supportVec D j = if j ∈ D then (1 : ℝ) else 0 := by rfl

/-- Sum of entries of `supportVec D` equals `D.card`. -/
@[grind =]
theorem sum_supportVec {n : ℕ} (D : Finset (Fin n)) :
    ∑ j : Fin n, supportVec D j = (D.card : ℝ) := by
  simp [Finset.sum_ite_mem]

/-- Entry `i` of `A *ᵥ supportVec D` equals the row sum over `D`. -/
@[simp, grind =]
theorem mulVec_supportVec_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (D : Finset (Fin n))
    (i : Fin m) : (A *ᵥ supportVec D) i = ∑ j ∈ D, A i j := by
  simp [Matrix.mulVec, dotProduct, Finset.sum_ite_mem]

/-- Difference of linear measurements decomposes over symmetric difference parts `D' \ D` and
`D \ D'`. -/
theorem mulVec_supportVec_sub_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (D D' : Finset (Fin n)) (i : Fin m) :
    (A *ᵥ supportVec D') i - (A *ᵥ supportVec D) i =
      (∑ j ∈ D' \ D, A i j) - ∑ j ∈ D \ D', A i j := by
  rw [mulVec_supportVec_apply, mulVec_supportVec_apply,
    ← Finset.sum_inter_add_sum_sdiff D' D (fun j ↦ A i j),
    ← Finset.sum_inter_add_sum_sdiff D D' (fun j ↦ A i j), Finset.inter_comm D D']
  ring

/-- Two `k`-subsets have equal difference cardinalities `|(D' \ D)| = |(D \ D')|`. -/
theorem card_sdiff_eq_of_mem_sparseSubsets {n k : ℕ} {D D' : Finset (Fin n)}
    (hD : D ∈ sparseSubsets n k) (hD' : D' ∈ sparseSubsets n k) :
    (D' \ D).card = (D \ D').card := by
  have hc1 := Finset.card_sdiff_add_card_inter D' D
  have hc2 := Finset.card_sdiff_add_card_inter D D'
  rw [mem_sparseSubsets_iff.mp hD'] at hc1
  rw [mem_sparseSubsets_iff.mp hD, Finset.inter_comm D D'] at hc2
  omega

/-- Predicate characterizing binary matrices with `{0, 1}` entries. -/
def IsBinaryMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ i j, A i j = 0 ∨ A i j = 1

/-- Definitional unfolding of `IsBinaryMatrix`. -/
theorem isBinaryMatrix_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    IsBinaryMatrix A = ∀ i j, A i j = 0 ∨ A i j = 1 := by rfl

/-- Equivalence characterization of `IsBinaryMatrix`. -/
@[simp, grind =]
theorem isBinaryMatrix_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    IsBinaryMatrix A ↔ ∀ i j, A i j = 0 ∨ A i j = 1 := by rfl

/-- Column permutations preserve `IsBinaryMatrix`. -/
theorem IsBinaryMatrix.submatrix_right {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsBinaryMatrix A) (σ : Fin n → Fin n) :
    IsBinaryMatrix (A.submatrix id σ) := by
  rw [isBinaryMatrix_def] at hA ⊢
  exact fun i j ↦ hA i (σ j)

end SupportsAndMatrices

section CanonicalMeasures

/-- Symmetric Bernoulli parameter `1 / 2 : unitInterval`. -/
noncomputable def halfUnitInterval : unitInterval :=
  ⟨1 / 2, by norm_num, by norm_num⟩

/-- Definitional unfolding of `halfUnitInterval`. -/
theorem halfUnitInterval_def :
    halfUnitInterval = ⟨1 / 2, by norm_num, by norm_num⟩ := by rfl

/-- Real coercion of `halfUnitInterval`. -/
@[simp, grind =]
theorem coe_halfUnitInterval : (halfUnitInterval : ℝ) = 1 / 2 := by rfl

/-- Product measure of i.i.d. `Ber(p)` entries on a test row `Fin n → ℝ`. -/
noncomputable def rowBernoulliMeasure (n : ℕ) (p : unitInterval) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ bernoulliMeasure (1 : ℝ) 0 p

/-- Definitional unfolding of `rowBernoulliMeasure`. -/
theorem rowBernoulliMeasure_def (n : ℕ) (p : unitInterval) :
    rowBernoulliMeasure n p = Measure.pi fun _ : Fin n ↦ bernoulliMeasure (1 : ℝ) 0 p := by rfl

/-- `rowBernoulliMeasure n p` is a probability measure. -/
instance isProbabilityMeasure_rowBernoulliMeasure (n : ℕ) (p : unitInterval) :
    IsProbabilityMeasure (rowBernoulliMeasure n p) := by
  rw [rowBernoulliMeasure_def]
  infer_instance

/-- Law of i.i.d. `Ber(p)` entries on `Matrix (Fin m) (Fin n) ℝ`, constructed via row product
pushed forward along `Matrix.ofMeasurableEquiv`. -/
noncomputable def matrixBernoulliMeasure (m n : ℕ) (p : unitInterval) :
    Measure (Matrix (Fin m) (Fin n) ℝ) :=
  (Measure.pi fun _ : Fin m ↦ rowBernoulliMeasure n p).map
    (Matrix.ofMeasurableEquiv (Fin m) (Fin n) ℝ)

/-- Definitional unfolding of `matrixBernoulliMeasure`. -/
theorem matrixBernoulliMeasure_def (m n : ℕ) (p : unitInterval) :
    matrixBernoulliMeasure m n p =
      (Measure.pi fun _ : Fin m ↦ rowBernoulliMeasure n p).map
        (Matrix.ofMeasurableEquiv (Fin m) (Fin n) ℝ) := by rfl

/-- `matrixBernoulliMeasure m n p` is a probability measure. -/
instance isProbabilityMeasure_matrixBernoulliMeasure (m n : ℕ) (p : unitInterval) :
    IsProbabilityMeasure (matrixBernoulliMeasure m n p) := by
  rw [matrixBernoulliMeasure_def]
  infer_instance

/-- Random Bernoulli `Ber(1 / 2)` test matrix law on `Matrix (Fin m) (Fin n) ℝ`. -/
noncomputable def bernoulliMatrixMeasure (m n : ℕ) : Measure (Matrix (Fin m) (Fin n) ℝ) :=
  matrixBernoulliMeasure m n halfUnitInterval

/-- Definitional unfolding of `bernoulliMatrixMeasure`. -/
theorem bernoulliMatrixMeasure_def (m n : ℕ) :
    bernoulliMatrixMeasure m n = matrixBernoulliMeasure m n halfUnitInterval := by rfl

/-- `bernoulliMatrixMeasure m n` is a probability measure. -/
instance isProbabilityMeasure_bernoulliMatrixMeasure (m n : ℕ) :
    IsProbabilityMeasure (bernoulliMatrixMeasure m n) := by
  rw [bernoulliMatrixMeasure_def]
  infer_instance

/-- Random Z-channel false-negative indicator matrix law (`Ber(1 - p)` entries). -/
noncomputable def zChannelNoiseMeasure (m n : ℕ) (p : unitInterval) :
    Measure (Matrix (Fin m) (Fin n) ℝ) :=
  matrixBernoulliMeasure m n (unitInterval.symm p)

/-- Definitional unfolding of `zChannelNoiseMeasure`. -/
theorem zChannelNoiseMeasure_def (m n : ℕ) (p : unitInterval) :
    zChannelNoiseMeasure m n p = matrixBernoulliMeasure m n (unitInterval.symm p) := by rfl

/-- `zChannelNoiseMeasure m n p` is a probability measure. -/
instance isProbabilityMeasure_zChannelNoiseMeasure (m n : ℕ) (p : unitInterval) :
    IsProbabilityMeasure (zChannelNoiseMeasure m n p) := by
  rw [zChannelNoiseMeasure_def]
  infer_instance

/-- Additive i.i.d. `N(0, σ²)` noise vector law on `Fin m → ℝ`. -/
noncomputable def gaussianNoiseMeasure (m : ℕ) (σ : ℝ) : Measure (Fin m → ℝ) :=
  Measure.pi fun _ : Fin m ↦ gaussianReal 0 (Real.toNNReal (σ ^ 2))

/-- Definitional unfolding of `gaussianNoiseMeasure`. -/
theorem gaussianNoiseMeasure_def (m : ℕ) (σ : ℝ) :
    gaussianNoiseMeasure m σ =
      Measure.pi fun _ : Fin m ↦ gaussianReal 0 (Real.toNNReal (σ ^ 2)) := by rfl

/-- `gaussianNoiseMeasure m σ` is a probability measure. -/
instance isProbabilityMeasure_gaussianNoiseMeasure (m : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (gaussianNoiseMeasure m σ) := by
  rw [gaussianNoiseMeasure_def]
  infer_instance

private lemma measurable_row_matrix {m n : ℕ} (i : Fin m) :
    Measurable (fun M : Matrix (Fin m) (Fin n) ℝ ↦ M i) :=
  Measurable.of_eval fun _ ↦ Matrix.measurable_apply

/-- Each row `M i` under `matrixBernoulliMeasure m n p` has law `rowBernoulliMeasure n p`. -/
theorem hasLaw_row_matrixBernoulliMeasure {m n : ℕ} (p : unitInterval) (i : Fin m) :
    HasLaw (fun M : Matrix (Fin m) (Fin n) ℝ ↦ M i) (rowBernoulliMeasure n p)
      (matrixBernoulliMeasure m n p) := by
  refine ⟨(measurable_row_matrix i).aemeasurable, ?_⟩
  rw [matrixBernoulliMeasure_def,
    Measure.map_map (measurable_row_matrix i)
      (Matrix.ofMeasurableEquiv (Fin m) (Fin n) ℝ).measurable]
  have hcomp : (fun M : Matrix (Fin m) (Fin n) ℝ ↦ M i) ∘
      ⇑(Matrix.ofMeasurableEquiv (Fin m) (Fin n) ℝ) = Function.eval i := by rfl
  rw [hcomp]
  exact (measurePreserving_eval (fun _ : Fin m ↦ rowBernoulliMeasure n p) i).map_eq

/-- Distinct rows `M i` are mutually independent under `matrixBernoulliMeasure m n p`. -/
theorem iIndepFun_rows_matrixBernoulliMeasure {m n : ℕ} (p : unitInterval) :
    iIndepFun (fun i (M : Matrix (Fin m) (Fin n) ℝ) ↦ M i) (matrixBernoulliMeasure m n p) := by
  rw [matrixBernoulliMeasure_def]
  refine (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (measurable_row_matrix i).aemeasurable)).mpr ?_
  have heq : (fun M : Matrix (Fin m) (Fin n) ℝ ↦ fun i ↦ M i) =
      ⇑(Matrix.ofMeasurableEquiv (Fin m) (Fin n) ℝ).symm := by rfl
  rw [heq, Measure.map_map (Matrix.ofMeasurableEquiv (Fin m) (Fin n) ℝ).symm.measurable
    (Matrix.ofMeasurableEquiv (Fin m) (Fin n) ℝ).measurable]
  simp only [MeasurableEquiv.symm_comp_self, Measure.map_id]
  congr 1
  funext i
  rw [← matrixBernoulliMeasure_def]
  exact (hasLaw_row_matrixBernoulliMeasure p i).map_eq.symm

/-- Each entry `M i j` under `matrixBernoulliMeasure m n p` has law `Ber((1 : ℝ), 0, p)`. -/
theorem hasLaw_entry_matrixBernoulliMeasure {m n : ℕ} (p : unitInterval) (i : Fin m)
    (j : Fin n) :
    HasLaw (fun M : Matrix (Fin m) (Fin n) ℝ ↦ M i j) (bernoulliMeasure (1 : ℝ) 0 p)
      (matrixBernoulliMeasure m n p) := by
  have hrow := hasLaw_row_matrixBernoulliMeasure (m := m) (n := n) p i
  have heval : HasLaw (Function.eval j) (bernoulliMeasure (1 : ℝ) 0 p)
      (rowBernoulliMeasure n p) := by
    rw [rowBernoulliMeasure_def]
    exact ⟨(measurable_pi_apply j).aemeasurable,
      (measurePreserving_eval (fun _ : Fin n ↦ bernoulliMeasure (1 : ℝ) 0 p) j).map_eq⟩
  exact heval.comp hrow

/-- Entries `(M i j)` within row `i` are mutually independent under `matrixBernoulliMeasure`. -/
theorem iIndepFun_row_entries_matrixBernoulliMeasure {m n : ℕ} (p : unitInterval) (i : Fin m) :
    iIndepFun (fun j (M : Matrix (Fin m) (Fin n) ℝ) ↦ M i j)
      (matrixBernoulliMeasure m n p) := by
  have hrow := hasLaw_row_matrixBernoulliMeasure (m := m) (n := n) p i
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun j ↦ Matrix.measurable_apply.aemeasurable)]
  have hmap : (matrixBernoulliMeasure m n p).map (fun M j ↦ M i j) =
      rowBernoulliMeasure n p := hrow.map_eq
  rw [hmap, rowBernoulliMeasure_def]
  congr 1
  funext j
  exact (hasLaw_entry_matrixBernoulliMeasure p i j).map_eq.symm

/-- All matrix entries `(i, j)` are mutually independent under `matrixBernoulliMeasure`. -/
theorem iIndepFun_entries_matrixBernoulliMeasure {m n : ℕ} (p : unitInterval) :
    iIndepFun (fun (e : Fin m × Fin n) (M : Matrix (Fin m) (Fin n) ℝ) ↦ M e.1 e.2)
      (matrixBernoulliMeasure m n p) := by
  rw [iIndepFun_iff_map_fun_eq_pi_map
    (fun (e : Fin m × Fin n) ↦
      (Matrix.measurable_apply (i := e.1) (j := e.2)).aemeasurable)]
  have hlaw : (fun e : Fin m × Fin n ↦
        (matrixBernoulliMeasure m n p).map fun M ↦ M e.1 e.2) =
      fun _ : Fin m × Fin n ↦ bernoulliMeasure (1 : ℝ) 0 p :=
    funext fun e ↦ (hasLaw_entry_matrixBernoulliMeasure p e.1 e.2).map_eq
  rw [hlaw]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hmeas : Measurable
      (fun (M : Matrix (Fin m) (Fin n) ℝ) (e : Fin m × Fin n) ↦ M e.1 e.2) :=
    Measurable.of_eval fun _ ↦ Matrix.measurable_apply
  rw [matrixBernoulliMeasure_def,
    Measure.map_map hmeas (Matrix.ofMeasurableEquiv (Fin m) (Fin n) ℝ).measurable,
    Measure.map_apply (hmeas.comp (Matrix.ofMeasurableEquiv (Fin m) (Fin n) ℝ).measurable)
      (MeasurableSet.univ_pi hs)]
  have hpre : ((fun (M : Matrix (Fin m) (Fin n) ℝ) (e : Fin m × Fin n) ↦ M e.1 e.2) ∘
        ⇑(Matrix.ofMeasurableEquiv (Fin m) (Fin n) ℝ)) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun i : Fin m ↦ Set.univ.pi fun j : Fin n ↦ s (i, j) := by
    ext rows
    simp only [Set.mem_preimage, Function.comp_apply, Set.mem_pi, Set.mem_univ, forall_true_left,
      Prod.forall]
    rfl
  rw [hpre, Measure.pi_pi]
  simp_rw [rowBernoulliMeasure_def, Measure.pi_pi]
  exact (Fintype.prod_prod_type
    (fun e : Fin m × Fin n ↦ bernoulliMeasure (1 : ℝ) 0 p (s e))).symm

/-- Under `matrixBernoulliMeasure m n p`, almost every matrix is binary (`IsBinaryMatrix`). -/
theorem ae_isBinaryMatrix_matrixBernoulliMeasure {m n : ℕ} (p : unitInterval) :
    ∀ᵐ M ∂(matrixBernoulliMeasure m n p), IsBinaryMatrix M := by
  have hentry : ∀ i j, ∀ᵐ M ∂(matrixBernoulliMeasure m n p), M i j = 0 ∨ M i j = 1 := by
    intro i j
    have hlaw := hasLaw_entry_matrixBernoulliMeasure (m := m) (n := n) p i j
    have hae : ∀ᵐ x ∂(bernoulliMeasure (1 : ℝ) 0 p), x = 0 ∨ x = 1 := by
      rw [ae_iff]
      have hset : {x : ℝ | ¬ (x = 0 ∨ x = 1)} = ({0, 1} : Set ℝ)ᶜ := by
        ext x; simp [not_or]
      rw [hset, measure_compl (by simp) (measure_ne_top _ _), measure_univ,
        bernoulliMeasure_apply_of_mem_of_mem p (by simp) (by simp) (by simp), tsub_self]
    have hmeas : MeasurableSet {x : ℝ | x = 0 ∨ x = 1} :=
      (measurableSet_singleton 0).union (measurableSet_singleton 1)
    exact (ae_map_iff (Matrix.measurable_apply.aemeasurable) hmeas).mp
      (hlaw.map_eq.symm ▸ hae)
  have hentry' : ∀ i : Fin m, ∀ᵐ M ∂(matrixBernoulliMeasure m n p),
      ∀ j : Fin n, M i j = 0 ∨ M i j = 1 :=
    fun i ↦ ae_all_iff.mpr (hentry i)
  filter_upwards [ae_all_iff.mpr hentry'] with M hM
  exact (isBinaryMatrix_iff M).mpr hM

/-- Swapping two columns `r, s : Fin n` preserves `matrixBernoulliMeasure m n p`. -/
theorem measurePreserving_swap_cols_matrixBernoulliMeasure {m n : ℕ} (p : unitInterval)
    (r s : Fin n) :
    MeasurePreserving (fun M : Matrix (Fin m) (Fin n) ℝ ↦ M.submatrix id (Equiv.swap r s))
      (matrixBernoulliMeasure m n p) (matrixBernoulliMeasure m n p) := by
  have hmeas : Measurable (fun M : Matrix (Fin m) (Fin n) ℝ ↦ M.submatrix id (Equiv.swap r s)) :=
    Matrix.measurable_iff.mpr fun _ _ ↦ Matrix.measurable_apply
  refine ⟨hmeas, ?_⟩
  let τ := Equiv.swap r s
  have hrow_meas : Measurable (fun row : Fin n → ℝ ↦ row ∘ τ) :=
    Measurable.of_eval fun j ↦ measurable_pi_apply (τ j)
  have hrow : MeasurePreserving (fun row : Fin n → ℝ ↦ row ∘ τ)
      (rowBernoulliMeasure n p) (rowBernoulliMeasure n p) := by
    refine ⟨hrow_meas, ?_⟩
    rw [rowBernoulliMeasure_def]
    refine (Measure.pi_eq fun t ht ↦ ?_).symm
    rw [Measure.map_apply hrow_meas (MeasurableSet.univ_pi ht)]
    have hpre : (fun row : Fin n → ℝ ↦ row ∘ τ) ⁻¹' Set.univ.pi t =
        Set.univ.pi fun j : Fin n ↦ t (τ.symm j) := by
      ext row
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Function.comp_apply]
      constructor
      · intro h j; simpa using h (τ.symm j)
      · intro h j; simpa using h (τ j)
    rw [hpre, Measure.pi_pi]
    exact τ.symm.prod_comp (fun j ↦ bernoulliMeasure (1 : ℝ) 0 p (t j))
  have hrows : MeasurePreserving (fun rows : Fin m → Fin n → ℝ ↦ fun i ↦ (rows i) ∘ τ)
      (Measure.pi fun _ : Fin m ↦ rowBernoulliMeasure n p)
      (Measure.pi fun _ : Fin m ↦ rowBernoulliMeasure n p) :=
    measurePreserving_pi _ _ (fun _ ↦ hrow)
  have heq : (fun M : Matrix (Fin m) (Fin n) ℝ ↦ M.submatrix id τ) ∘
      ⇑(Matrix.ofMeasurableEquiv (Fin m) (Fin n) ℝ) =
      ⇑(Matrix.ofMeasurableEquiv (Fin m) (Fin n) ℝ) ∘
        fun (rows : Fin m → Fin n → ℝ) i ↦ (rows i) ∘ τ := by
    ext rows i j; rfl
  rw [matrixBernoulliMeasure_def, Measure.map_map hmeas
    (Matrix.ofMeasurableEquiv (Fin m) (Fin n) ℝ).measurable, heq,
    ← Measure.map_map (Matrix.ofMeasurableEquiv (Fin m) (Fin n) ℝ).measurable hrows.measurable,
    hrows.map_eq]

/-- Each coordinate `N i` under `gaussianNoiseMeasure m σ` has law `gaussianReal 0 σ²`. -/
theorem hasLaw_eval_gaussianNoiseMeasure {m : ℕ} (σ : ℝ) (i : Fin m) :
    HasLaw (fun N : Fin m → ℝ ↦ N i) (gaussianReal 0 (Real.toNNReal (σ ^ 2)))
      (gaussianNoiseMeasure m σ) := by
  rw [gaussianNoiseMeasure_def]
  exact ⟨(measurable_pi_apply i).aemeasurable,
    (measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 (Real.toNNReal (σ ^ 2))) i).map_eq⟩

/-- Noise coordinates `N i` are mutually independent under `gaussianNoiseMeasure m σ`. -/
theorem iIndepFun_gaussianNoiseMeasure {m : ℕ} (σ : ℝ) :
    iIndepFun (fun i (N : Fin m → ℝ) ↦ N i) (gaussianNoiseMeasure m σ) := by
  rw [gaussianNoiseMeasure_def]
  exact iIndepFun_pi fun _ ↦ aemeasurable_id

/-- Each noise coordinate `N i` is sub-Gaussian with parameter `σ²` under
`gaussianNoiseMeasure m σ`. -/
theorem hasSubgaussianMGF_eval_gaussianNoiseMeasure {m : ℕ} (σ : ℝ) (i : Fin m) :
    HasSubgaussianMGF (fun N : Fin m → ℝ ↦ N i) (Real.toNNReal (σ ^ 2))
      (gaussianNoiseMeasure m σ) :=
  (hasLaw_eval_gaussianNoiseMeasure σ i).hasSubgaussianMGF

/-- Negation `N ↦ -N` preserves `gaussianNoiseMeasure m σ`. -/
theorem measurePreserving_neg_gaussianNoiseMeasure {m : ℕ} (σ : ℝ) :
    MeasurePreserving (fun N : Fin m → ℝ ↦ -N) (gaussianNoiseMeasure m σ)
      (gaussianNoiseMeasure m σ) := by
  have h1 : MeasurePreserving (fun x : ℝ ↦ -x)
      (gaussianReal 0 (Real.toNNReal (σ ^ 2))) (gaussianReal 0 (Real.toNNReal (σ ^ 2))) :=
    ⟨measurable_neg, by simp [gaussianReal_map_neg]⟩
  rw [gaussianNoiseMeasure_def]
  exact measurePreserving_pi _ _ (fun _ ↦ h1)

end CanonicalMeasures

section ObservationModels

/-- Noiseless QGT observation vector `y = A *ᵥ supportVec D`. -/
noncomputable def noiselessObs {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (D : Finset (Fin n)) : Fin m → ℝ :=
  A *ᵥ supportVec D

/-- Definitional unfolding of `noiselessObs`. -/
theorem noiselessObs_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (D : Finset (Fin n)) :
    noiselessObs A D = A *ᵥ supportVec D := by rfl

/-- Pointwise evaluation of `noiselessObs`. -/
@[simp, grind =]
theorem noiselessObs_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (D : Finset (Fin n))
    (i : Fin m) : noiselessObs A D i = ∑ j ∈ D, A i j := by
  rw [noiselessObs_def]
  exact mulVec_supportVec_apply A D i

/-- Additive Gaussian QGT observation vector `y = A *ᵥ supportVec D + N`. -/
noncomputable def gaussianObs {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (N : Fin m → ℝ)
    (D : Finset (Fin n)) : Fin m → ℝ :=
  A *ᵥ supportVec D + N

/-- Definitional unfolding of `gaussianObs`. -/
theorem gaussianObs_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (N : Fin m → ℝ)
    (D : Finset (Fin n)) : gaussianObs A N D = A *ᵥ supportVec D + N := by rfl

/-- Pointwise evaluation of `gaussianObs`. -/
@[simp, grind =]
theorem gaussianObs_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (N : Fin m → ℝ)
    (D : Finset (Fin n)) (i : Fin m) : gaussianObs A N D i = (∑ j ∈ D, A i j) + N i := by
  simp [gaussianObs_def]

/-- Noisy Z-channel QGT observation vector `y_i = ∑ j ∈ D, A i j * Z i j`. -/
noncomputable def zChannelObs {m n : ℕ} (A Z : Matrix (Fin m) (Fin n) ℝ)
    (D : Finset (Fin n)) : Fin m → ℝ :=
  fun i ↦ ∑ j ∈ D, A i j * Z i j

/-- Definitional unfolding of `zChannelObs`. -/
theorem zChannelObs_def {m n : ℕ} (A Z : Matrix (Fin m) (Fin n) ℝ) (D : Finset (Fin n)) :
    zChannelObs A Z D = fun i ↦ ∑ j ∈ D, A i j * Z i j := by rfl

/-- Pointwise evaluation of `zChannelObs`. -/
@[simp, grind =]
theorem zChannelObs_apply {m n : ℕ} (A Z : Matrix (Fin m) (Fin n) ℝ) (D : Finset (Fin n))
    (i : Fin m) : zChannelObs A Z D i = ∑ j ∈ D, A i j * Z i j := by rfl

/-- Measurability of `noiselessObs · D`. -/
@[fun_prop]
theorem measurable_noiselessObs {m n : ℕ} (D : Finset (Fin n)) :
    Measurable (fun A : Matrix (Fin m) (Fin n) ℝ ↦ noiselessObs A D) := by
  refine Measurable.of_eval fun i ↦ ?_
  simp only [noiselessObs_apply]
  exact Finset.measurable_sum D fun _ _ ↦ Matrix.measurable_apply

/-- Measurability of `(A, N) ↦ gaussianObs A N D`. -/
@[fun_prop]
theorem measurable_gaussianObs {m n : ℕ} (D : Finset (Fin n)) :
    Measurable (fun p : Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ) ↦ gaussianObs p.1 p.2 D) := by
  refine Measurable.of_eval fun i ↦ ?_
  simp only [gaussianObs_apply]
  exact (Finset.measurable_sum D fun _ _ ↦
    Matrix.measurable_apply.comp measurable_fst).add ((measurable_pi_apply i).comp measurable_snd)

/-- Measurability of `(A, Z) ↦ zChannelObs A Z D`. -/
@[fun_prop]
theorem measurable_zChannelObs {m n : ℕ} (D : Finset (Fin n)) :
    Measurable
      (fun p : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ ↦ zChannelObs p.1 p.2 D) := by
  refine Measurable.of_eval fun i ↦ ?_
  simp only [zChannelObs_apply]
  exact Finset.measurable_sum D fun _ _ ↦
    (Matrix.measurable_apply.comp measurable_fst).mul
      (Matrix.measurable_apply.comp measurable_snd)

end ObservationModels

section Decoders

/-- Correlation score vector `S = Aᵀ *ᵥ y` of the linear estimator. -/
noncomputable def linearScore {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) :
    Fin n → ℝ :=
  Aᵀ *ᵥ y

/-- Definitional unfolding of `linearScore`. -/
theorem linearScore_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) :
    linearScore A y = Aᵀ *ᵥ y := by rfl

/-- Pointwise evaluation of `linearScore`. -/
@[simp, grind =]
theorem linearScore_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) (j : Fin n) :
    linearScore A y j = ∑ t : Fin m, A t j * y t := by
  simp [linearScore_def, Matrix.mulVec, dotProduct]

/-- Measurability of `linearScore` in `(A, y)`. -/
@[fun_prop]
theorem measurable_linearScore {m n : ℕ} :
    Measurable (fun p : Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ) ↦ linearScore p.1 p.2) := by
  refine Measurable.of_eval fun j ↦ ?_
  simp only [linearScore_apply]
  exact Finset.measurable_sum Finset.univ fun t _ ↦
    (Matrix.measurable_apply.comp measurable_fst).mul ((measurable_pi_apply t).comp measurable_snd)

/-- A measurable `k`-top score selector outputs a `k`-element subset of `Fin n` dominating all
excluded coordinates under any tie-breaking convention. -/
def IsTopKSelector (n k : ℕ) (dec : (Fin n → ℝ) → Finset (Fin n)) : Prop :=
  Measurable dec ∧
    ∀ S : Fin n → ℝ, (dec S).card = k ∧ ∀ i ∈ dec S, ∀ j ∉ dec S, S j ≤ S i

/-- Equivalence characterization of `IsTopKSelector`. -/
@[simp, grind =]
theorem isTopKSelector_iff (n k : ℕ) (dec : (Fin n → ℝ) → Finset (Fin n)) :
    IsTopKSelector n k dec ↔
      Measurable dec ∧
        ∀ S : Fin n → ℝ, (dec S).card = k ∧ ∀ i ∈ dec S, ∀ j ∉ dec S, S j ≤ S i := by rfl

/-- Any `k`-top score selector fails to recover `D` (`D.card = k`) whenever some `i ∈ D` scores
strictly below some `j ∉ D`. -/
theorem IsTopKSelector.ne_of_lt {n k : ℕ} {dec : (Fin n → ℝ) → Finset (Fin n)}
    (hdec : IsTopKSelector n k dec) {S : Fin n → ℝ} {D : Finset (Fin n)} {i j : Fin n}
    (hi : i ∈ D) (hj : j ∉ D) (hlt : S i < S j) : dec S ≠ D := by
  rw [isTopKSelector_iff] at hdec
  intro heq
  have hle := (hdec.2 S).2 i (heq ▸ hi) j (heq ▸ hj)
  linarith

/-- Whenever a `k`-top score selector fails on `D` (`D.card = k`), some `i ∈ D` has score at most
that of some `j ∉ D`. -/
theorem IsTopKSelector.exists_le_of_ne {n k : ℕ} {dec : (Fin n → ℝ) → Finset (Fin n)}
    (hdec : IsTopKSelector n k dec) {S : Fin n → ℝ} {D : Finset (Fin n)} (hDc : D.card = k)
    (hne : dec S ≠ D) : ∃ i ∈ D, ∃ j ∉ D, S i ≤ S j := by
  rw [isTopKSelector_iff] at hdec
  by_contra! hgt
  have hcard : (dec S).card = D.card := by rw [(hdec.2 S).1, hDc]
  have hsub : D ⊆ dec S := by
    intro i hi
    by_contra hi'
    have hdiff : (dec S \ D).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      have heq := Finset.eq_of_subset_of_card_le hempty hcard.ge
      exact hi' (heq ▸ hi)
    obtain ⟨j, hj⟩ := hdiff
    rcases Finset.mem_sdiff.mp hj with ⟨hjdec, hjD⟩
    have hle := (hdec.2 S).2 j hjdec i hi'
    linarith [hgt i hi j hjD]
  exact hne (Finset.eq_of_subset_of_card_le hsub hcard.le).symm

/-- Measurability of `Order.topKFinset k`, proved via `Order.topKFinset_eq_iff`. -/
theorem measurable_topKFinset (n k : ℕ) : Measurable (Order.topKFinset (n := n) k) := by
  classical
  by_cases hkn : k ≤ n
  · refine measurable_to_countable' fun S ↦ ?_
    by_cases hS : S.card = k
    · have hpre : Order.topKFinset (n := n) k ⁻¹' ({S} : Set (Finset (Fin n))) =
          ⋂ i ∈ S, ⋂ j ∈ Finset.univ \ S, {x : Fin n → ℝ | Order.topKRel x i j} := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Finset.mem_sdiff,
          Finset.mem_univ, true_and, Set.mem_ofPred_eq]
        exact Order.topKFinset_eq_iff x S hS
      rw [hpre]
      refine Finset.measurableSet_biInter S fun i _ ↦
        Finset.measurableSet_biInter (Finset.univ \ S) fun j _ ↦ ?_
      by_cases hij : i ≤ j
      · have hset : {x : Fin n → ℝ | Order.topKRel x i j} = {x : Fin n → ℝ | x j ≤ x i} := by
          ext x
          simp only [Set.mem_ofPred_eq, Order.topKRel_iff, hij, and_true]
          exact le_iff_lt_or_eq.symm
        rw [hset]
        exact measurableSet_le (measurable_pi_apply j) (measurable_pi_apply i)
      · have hset : {x : Fin n → ℝ | Order.topKRel x i j} = {x : Fin n → ℝ | x j < x i} := by
          ext x
          simp [Order.topKRel_iff, hij]
        rw [hset]
        exact measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)
    · have hpre : Order.topKFinset (n := n) k ⁻¹' ({S} : Set (Finset (Fin n))) = ∅ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        intro heq
        exact hS (heq ▸ Order.card_topKFinset hkn x)
      rw [hpre]
      exact MeasurableSet.empty
  · have hconst : Order.topKFinset (n := n) k = fun _ ↦ (Finset.univ : Finset (Fin n)) := by
      ext x i
      simp only [Order.topKFinset_def, List.mem_toFinset]
      have hlen : ((Finset.univ : Finset (Fin n)).sort (Order.topKRel x)).length ≤ k := by
        rw [Finset.length_sort, Finset.card_fin]
        omega
      rw [List.take_of_length_le hlen]
      simp [Finset.mem_sort]
    rw [hconst]
    exact measurable_const

/-- `Order.topKFinset k` satisfies `IsTopKSelector n k` whenever `k ≤ n`. -/
theorem isTopKSelector_topKFinset {n k : ℕ} (hk : k ≤ n) :
    IsTopKSelector n k (Order.topKFinset k) :=
  ⟨measurable_topKFinset n k, fun S ↦
    ⟨Order.card_topKFinset hk S, fun _ hi _ hj ↦ Order.le_of_mem_topKFinset_of_notMem hi hj⟩⟩

/-- Least-squares objective `‖y - c * A x_D‖_2^2`. -/
noncomputable def lseObjective {m n : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : Fin m → ℝ) (D : Finset (Fin n)) : ℝ :=
  ∑ i : Fin m, (y i - c * (A *ᵥ supportVec D) i) ^ 2

/-- Definitional unfolding of `lseObjective`. -/
theorem lseObjective_def {m n : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : Fin m → ℝ) (D : Finset (Fin n)) :
    lseObjective c A y D = ∑ i : Fin m, (y i - c * (A *ᵥ supportVec D) i) ^ 2 := by rfl

/-- Exact algebraic equivalence characterizing when `D'` achieves at most the LSE objective
of `D`. -/
theorem lseObjective_le_iff {m n : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : Fin m → ℝ) (D D' : Finset (Fin n)) :
    lseObjective c A y D' ≤ lseObjective c A y D ↔
      c ^ 2 * ∑ i : Fin m, ((A *ᵥ supportVec D') i - (A *ᵥ supportVec D) i) ^ 2 ≤
        2 * c * ∑ i : Fin m, ((A *ᵥ supportVec D') i - (A *ᵥ supportVec D) i) *
          (y i - c * (A *ᵥ supportVec D) i) := by
  have hdiff : lseObjective c A y D' - lseObjective c A y D =
      c ^ 2 * (∑ i : Fin m, ((A *ᵥ supportVec D') i - (A *ᵥ supportVec D) i) ^ 2) -
        2 * c * ∑ i : Fin m, ((A *ᵥ supportVec D') i - (A *ᵥ supportVec D) i) *
          (y i - c * (A *ᵥ supportVec D) i) := by
    simp only [lseObjective_def, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  constructor <;> intro h <;> linarith

/-- Measurable LSE decoder selector: returns a `k`-subset minimizing `lseObjective c A y`. -/
def IsLSEMinimizer (m n k : ℕ) (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (dec : (Fin m → ℝ) → Finset (Fin n)) : Prop :=
  Measurable dec ∧
    ∀ y : Fin m → ℝ, dec y ∈ sparseSubsets n k ∧
      ∀ D' ∈ sparseSubsets n k, lseObjective c A y (dec y) ≤ lseObjective c A y D'

/-- Equivalence characterization of `IsLSEMinimizer`. -/
@[simp, grind =]
theorem isLSEMinimizer_iff (m n k : ℕ) (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (dec : (Fin m → ℝ) → Finset (Fin n)) :
    IsLSEMinimizer m n k c A dec ↔
      Measurable dec ∧
        ∀ y : Fin m → ℝ, dec y ∈ sparseSubsets n k ∧
          ∀ D' ∈ sparseSubsets n k, lseObjective c A y (dec y) ≤ lseObjective c A y D' := by rfl

/-- Any LSE minimizer fails on `D ∈ sparseSubsets n k` only if some `D' ≠ D` in `sparseSubsets n k`
achieves at most its LSE objective. -/
theorem IsLSEMinimizer.exists_le_of_ne {m n k : ℕ} {c : ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {dec : (Fin m → ℝ) → Finset (Fin n)} (hdec : IsLSEMinimizer m n k c A dec)
    {y : Fin m → ℝ} {D : Finset (Fin n)} (hD : D ∈ sparseSubsets n k) (hne : dec y ≠ D) :
    ∃ D' ∈ sparseSubsets n k, D' ≠ D ∧ lseObjective c A y D' ≤ lseObjective c A y D := by
  rw [isLSEMinimizer_iff] at hdec
  exact ⟨dec y, (hdec.2 y).1, hne, (hdec.2 y).2 D hD⟩

/-- Canonical measurable LSE minimizer breaking ties via `Fintype.equivFin (Finset (Fin n))`. -/
noncomputable def lseMinimizer (m n k : ℕ) (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    (Fin m → ℝ) → Finset (Fin n) :=
  fun y ↦
    let ord : List (Finset (Fin n)) :=
      (List.finRange (Fintype.card (Finset (Fin n)))).map
        (Fintype.equivFin (Finset (Fin n))).symm
    (ord.find? fun D ↦
      decide (D ∈ sparseSubsets n k ∧
        ∀ D' ∈ sparseSubsets n k, lseObjective c A y D ≤ lseObjective c A y D')).getD ∅

/-- Definitional unfolding of `lseMinimizer`. -/
theorem lseMinimizer_def (m n k : ℕ) (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : Fin m → ℝ) :
    lseMinimizer m n k c A y =
      (((List.finRange (Fintype.card (Finset (Fin n)))).map
        (Fintype.equivFin (Finset (Fin n))).symm).find? fun D ↦
          decide (D ∈ sparseSubsets n k ∧
            ∀ D' ∈ sparseSubsets n k, lseObjective c A y D ≤ lseObjective c A y D')).getD ∅ :=
  by rfl

private lemma measurable_lseObjective {m n : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (D : Finset (Fin n)) : Measurable (fun y : Fin m → ℝ ↦ lseObjective c A y D) := by
  simp only [lseObjective_def]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    ((measurable_pi_apply i).sub measurable_const).pow_const 2

private lemma measurable_lseMinimizer (m n k : ℕ) (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    Measurable (lseMinimizer m n k c A) := by
  classical
  let ord : List (Finset (Fin n)) :=
    (List.finRange (Fintype.card (Finset (Fin n)))).map
      (Fintype.equivFin (Finset (Fin n))).symm
  let pred : Finset (Fin n) → (Fin m → ℝ) → Bool := fun D y ↦
    decide (D ∈ sparseSubsets n k ∧
      ∀ D' ∈ sparseSubsets n k, lseObjective c A y D ≤ lseObjective c A y D')
  have hpred : ∀ D, Measurable (pred D) := fun D ↦ by
    have htrue_set : {y : Fin m → ℝ | pred D y = true} =
        if D ∈ sparseSubsets n k then
          ⋂ D' ∈ sparseSubsets n k, {y | lseObjective c A y D ≤ lseObjective c A y D'}
        else ∅ := by
      by_cases hD : D ∈ sparseSubsets n k
      · simp only [hD, ↓reduceIte]
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, pred, decide_eq_true_eq]
        exact ⟨fun h _ h' ↦ h.2 _ h', fun h ↦ ⟨hD, h⟩⟩
      · simp only [hD, ↓reduceIte]
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, pred,
          decide_eq_true_eq, not_and]
        intro hD'
        exact False.elim (hD hD')
    have hmeas_true : MeasurableSet {y : Fin m → ℝ | pred D y = true} := by
      rw [htrue_set]
      split_ifs
      · exact Finset.measurableSet_biInter _ fun D' _ ↦
          measurableSet_le (measurable_lseObjective c A D) (measurable_lseObjective c A D')
      · exact MeasurableSet.empty
    refine measurable_to_countable' fun b ↦ ?_
    cases b
    · have hset : pred D ⁻¹' ({false} : Set Bool) = ({y : Fin m → ℝ | pred D y = true})ᶜ := by
        ext y; simp
      rw [hset]
      exact hmeas_true.compl
    · simpa [Set.preimage] using hmeas_true
  have hcomp : lseMinimizer m n k c A =
      (fun (P : Finset (Fin n) → Bool) ↦ (ord.find? fun D ↦ P D).getD ∅) ∘
        fun y D ↦ pred D y := by rfl
  rw [hcomp]
  exact Measurable.of_discrete.comp (Measurable.of_eval hpred)

/-- `lseMinimizer m n k c A` satisfies `IsLSEMinimizer m n k c A` whenever `k ≤ n`. -/
theorem isLSEMinimizer_lseMinimizer {m n k : ℕ} (hk : k ≤ n) (c : ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    IsLSEMinimizer m n k c A (lseMinimizer m n k c A) := by
  classical
  refine ⟨measurable_lseMinimizer m n k c A, fun y ↦ ?_⟩
  let ord : List (Finset (Fin n)) :=
    (List.finRange (Fintype.card (Finset (Fin n)))).map
      (Fintype.equivFin (Finset (Fin n))).symm
  let p : Finset (Fin n) → Bool := fun D ↦
    decide (D ∈ sparseSubsets n k ∧
      ∀ D' ∈ sparseSubsets n k, lseObjective c A y D ≤ lseObjective c A y D')
  obtain ⟨D₀, hD₀_mem, hD₀_min⟩ :=
    (sparseSubsets n k).exists_min_image (lseObjective c A y) (sparseSubsets_nonempty_iff.mpr hk)
  have hD₀_ord : D₀ ∈ ord := by
    refine List.mem_map.mpr ⟨(Fintype.equivFin (Finset (Fin n))) D₀, ?_, ?_⟩
    · exact List.mem_finRange _
    · simp
  have hpD₀ : p D₀ = true := by
    simp only [p, decide_eq_true_eq]
    exact ⟨hD₀_mem, hD₀_min⟩
  have hsome : ∃ D_opt, ord.find? p = some D_opt := by
    obtain ⟨D_opt, hopt⟩ := Option.isSome_iff_exists.mp
      (List.find?_isSome.mpr ⟨D₀, hD₀_ord, hpD₀⟩)
    exact ⟨D_opt, hopt⟩
  obtain ⟨D_opt, hopt⟩ := hsome
  have hopt_spec := List.find?_some hopt
  simp only [p, decide_eq_true_eq] at hopt_spec
  change (ord.find? p).getD ∅ ∈ sparseSubsets n k ∧
    ∀ D' ∈ sparseSubsets n k,
      lseObjective c A y ((ord.find? p).getD ∅) ≤ lseObjective c A y D'
  rw [hopt]
  exact hopt_spec

end Decoders

section Thresholds

/-- Continuous Z-channel LSE threshold constant
`C_p = (1 - p)^2 / (4 * kearnsSaulConst p)`, extending `((1 - p)^2 * log (p / (1 - p))) / (2p - 1)`
smoothly to `C_{1/2} = 1 / 2`. -/
noncomputable def zChannelCp (p : ℝ) : ℝ :=
  (1 - p) ^ 2 / (4 * kearnsSaulConst p)

/-- Definitional unfolding of `zChannelCp`. -/
theorem zChannelCp_def (p : ℝ) :
    zChannelCp p = (1 - p) ^ 2 / (4 * kearnsSaulConst p) := by rfl

/-- At `p = 1 / 2`, `zChannelCp (1 / 2) = 1 / 2`. -/
@[grind =]
theorem zChannelCp_half : zChannelCp (1 / 2) = 1 / 2 := by
  rw [zChannelCp_def, kearnsSaulConst_half]
  norm_num

/-- Positivity of `zChannelCp p` for `p ∈ (0, 1)`. -/
theorem zChannelCp_pos {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) : 0 < zChannelCp p := by
  rw [zChannelCp_def]
  have h1p : 0 < (1 - p) ^ 2 := sq_pos_of_pos (sub_pos.mpr hp.2)
  have hks : 0 < kearnsSaulConst p := kearnsSaulConst_pos hp
  positivity

/-- Agreement of `zChannelCp p` with `((1 - p)^2 * log (p / (1 - p))) / (2 * p - 1)` for
`p ∈ (0, 1) \ {1 / 2}`. -/
theorem zChannelCp_eq_of_ne {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hp : p ≠ 1 / 2) :
    zChannelCp p = (1 - p) ^ 2 * Real.log (p / (1 - p)) / (2 * p - 1) := by
  rw [zChannelCp_def, kearnsSaulConst_of_ne hp, bernoulliLogOdds_apply]
  have hlog : Real.log ((1 - p) / p) = -Real.log (p / (1 - p)) := by
    rw [← inv_div p (1 - p), Real.log_inv]
  have h1p : (1 - p) ≠ 0 := (sub_pos.mpr hp1).ne'
  have hlog_ne : Real.log (p / (1 - p)) ≠ 0 := by
    intro h0
    have hdiv : p / (1 - p) = 1 :=
      (Real.log_eq_zero.mp h0).resolve_left (div_pos hp0 (sub_pos.mpr hp1)).ne' |>.resolve_right
        (by linarith [div_pos hp0 (sub_pos.mpr hp1)])
    have heq : p = 1 - p := (div_eq_one_iff_eq h1p).mp hdiv
    exact hp (by linarith)
  rw [hlog]
  have hfac : 4 * ((1 - 2 * p) / (4 * -Real.log (p / (1 - p)))) =
      (2 * p - 1) / Real.log (p / (1 - p)) := by
    field_simp [hlog_ne]
    ring
  rw [hfac, div_div_eq_mul_div]

/-- Claimed variance proxy bound for a single noiseless score difference `z_t` in the proof
of the noiseless linear estimator. -/
noncomputable def claimedNoiselessLinearVp (k : ℕ) : ℝ :=
  1 / 4 + (2 * (k : ℝ) - 1) / (4 * Real.log 3)

/-- Definitional unfolding of `claimedNoiselessLinearVp`. -/
theorem claimedNoiselessLinearVp_def (k : ℕ) :
    claimedNoiselessLinearVp k = 1 / 4 + (2 * (k : ℝ) - 1) / (4 * Real.log 3) := by rfl

/-- Claimed test-count threshold for the noiseless linear estimator. -/
noncomputable def claimedNoiselessLinearTests (n k : ℕ) : ℝ :=
  (16 / Real.log 3 * k + 8 - 8 / Real.log 3) * Real.log ((k : ℝ) * (n - k))

/-- Definitional unfolding of `claimedNoiselessLinearTests`. -/
theorem claimedNoiselessLinearTests_def (n k : ℕ) :
    claimedNoiselessLinearTests n k =
      (16 / Real.log 3 * k + 8 - 8 / Real.log 3) * Real.log ((k : ℝ) * (n - k)) := by rfl

/-- Algebraic identity relating `claimedNoiselessLinearTests` and `claimedNoiselessLinearVp`. -/
theorem claimedNoiselessLinearTests_eq (n k : ℕ) :
    claimedNoiselessLinearTests n k =
      32 * claimedNoiselessLinearVp k * Real.log ((k : ℝ) * (n - k)) := by
  rw [claimedNoiselessLinearTests_def, claimedNoiselessLinearVp_def]
  ring

/-- Claimed variance proxy bound for a single Gaussian linear-score difference `z_t`. -/
noncomputable def claimedGaussianLinearVp (k : ℕ) (σ : ℝ) : ℝ :=
  1 / 4 + (2 * (k : ℝ) - 1) / (4 * Real.log 3) + σ ^ 2

/-- Definitional unfolding of `claimedGaussianLinearVp`. -/
theorem claimedGaussianLinearVp_def (k : ℕ) (σ : ℝ) :
    claimedGaussianLinearVp k σ = 1 / 4 + (2 * (k : ℝ) - 1) / (4 * Real.log 3) + σ ^ 2 := by rfl

/-- Claimed test-count threshold for the additive Gaussian linear estimator. -/
noncomputable def claimedGaussianLinearTests (n k : ℕ) (σ : ℝ) : ℝ :=
  (16 / Real.log 3 * k + 32 * σ ^ 2 + 8 - 8 / Real.log 3) * Real.log ((k : ℝ) * (n - k))

/-- Definitional unfolding of `claimedGaussianLinearTests`. -/
theorem claimedGaussianLinearTests_def (n k : ℕ) (σ : ℝ) :
    claimedGaussianLinearTests n k σ =
      (16 / Real.log 3 * k + 32 * σ ^ 2 + 8 - 8 / Real.log 3) *
        Real.log ((k : ℝ) * (n - k)) := by rfl

/-- Algebraic identity relating `claimedGaussianLinearTests` and `claimedGaussianLinearVp`. -/
theorem claimedGaussianLinearTests_eq (n k : ℕ) (σ : ℝ) :
    claimedGaussianLinearTests n k σ =
      32 * claimedGaussianLinearVp k σ * Real.log ((k : ℝ) * (n - k)) := by
  rw [claimedGaussianLinearTests_def, claimedGaussianLinearVp_def]
  ring

/-- Claimed variance proxy bound for a single Z-channel linear-score difference `δ_t`. -/
noncomputable def claimedZChannelLinearVp (k : ℕ) (p : ℝ) : ℝ :=
  p / (2 * Real.log ((1 + p) / (1 - p))) +
    (2 * (k : ℝ) - 1) * (1 + p) / (4 * Real.log ((3 + p) / (1 - p)))

/-- Definitional unfolding of `claimedZChannelLinearVp`. -/
theorem claimedZChannelLinearVp_def (k : ℕ) (p : ℝ) :
    claimedZChannelLinearVp k p =
      p / (2 * Real.log ((1 + p) / (1 - p))) +
        (2 * (k : ℝ) - 1) * (1 + p) / (4 * Real.log ((3 + p) / (1 - p))) := by rfl

/-- Claimed test-count threshold for the noisy Z-channel linear estimator. -/
noncomputable def claimedZChannelLinearTests (n k : ℕ) (p : ℝ) : ℝ :=
  (16 * p / ((1 - p) ^ 2 * Real.log ((1 + p) / (1 - p))) +
    8 * (2 * (k : ℝ) - 1) * (1 + p) / ((1 - p) ^ 2 * Real.log ((3 + p) / (1 - p)))) *
    Real.log ((k : ℝ) * (n - k))

/-- Definitional unfolding of `claimedZChannelLinearTests`. -/
theorem claimedZChannelLinearTests_def (n k : ℕ) (p : ℝ) :
    claimedZChannelLinearTests n k p =
      (16 * p / ((1 - p) ^ 2 * Real.log ((1 + p) / (1 - p))) +
        8 * (2 * (k : ℝ) - 1) * (1 + p) / ((1 - p) ^ 2 * Real.log ((3 + p) / (1 - p)))) *
        Real.log ((k : ℝ) * (n - k)) := by rfl

/-- Non-vacuity witness showing all decoders (`Order.topKFinset`, `lseMinimizer`), supports,
binary matrices, and positive channel parameters are simultaneously inhabited on
`(n = 4, k = 2)`. -/
theorem exists_nontrivial_qgt_decoders_and_channel_witness :
    ∃ (n k m : ℕ) (p : unitInterval) (σ : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (D : Finset (Fin n)),
      1 ≤ k ∧ k < n ∧ 0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧ 0 < σ ∧
        IsBinaryMatrix A ∧ D ∈ sparseSubsets n k ∧
        IsTopKSelector n k (Order.topKFinset k) ∧
        IsLSEMinimizer m n k 1 A (lseMinimizer m n k 1 A) ∧
        0 < zChannelCp p := by
  let p : unitInterval := halfUnitInterval
  let A : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of fun i j ↦ if i.val = j.val then 1 else 0
  let D : Finset (Fin 4) := {0, 1}
  refine ⟨4, 2, 2, p, 1, A, D, by norm_num, by norm_num,
    by rw [show (p : ℝ) = 1 / 2 from coe_halfUnitInterval]; norm_num,
    by rw [show (p : ℝ) = 1 / 2 from coe_halfUnitInterval]; norm_num,
    by norm_num, ?_, by rw [mem_sparseSubsets_iff]; decide,
    isTopKSelector_topKFinset (by norm_num),
    isLSEMinimizer_lseMinimizer (by norm_num) 1 A,
    zChannelCp_pos (by
      rw [show (p : ℝ) = 1 / 2 from coe_halfUnitInterval]
      exact ⟨by norm_num, by norm_num⟩)⟩
  rw [isBinaryMatrix_iff]
  intro i j
  dsimp [A]
  split_ifs <;> simp

end Thresholds

end Papers.arxiv_2601_11797
