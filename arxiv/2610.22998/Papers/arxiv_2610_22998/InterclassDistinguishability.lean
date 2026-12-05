module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pintu Kumar, Nandyala Hemachandra, "A Label
   Noise Robust Algorithm for Graph Data using Neighborhood Label Distribution",
   arXiv:2610.22998 (v1), https://arxiv.org/abs/2610.22998. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_22998.SpectralDecomposition
public import PaperLib.Analysis.Convex.Majorization

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Probability.Independence.Integration

/-!
# Interclass Distinguishability under Symmetric Label Noise

Formalization of the Class NLD matrix, balanced-graph population identity, normalized singular-value
majorization, and interclass distinguishability decay under Symmetric Label Noise (SLN) in Kumar and
Hemachandra, "A Label Noise Robust Algorithm for Graph Data using Neighborhood Label Distribution"
(`arXiv:2610.22998v1`).

## Main declarations

- **Class NLD matrix and balanced graph population identity**: `classSize`, `classPattern`,
  `classNLDMatrix`, `classNLDMatrix_mem_colStochastic`,
  `balanced_expectedClassNLD_eq_sln_sandwich`, `balanced_condExp_nldVec_eq_sln_sandwich`.
- **Normalized singular values and `InterClass` distinguishability**: `singularValueSum`,
  `normalizedSingularValues`, `interClassDistinguishability`.
- **Majorization and distinguishability drop**: `normalizedSingularValues_majorizedBy_sln`,
  `interClassDistinguishability_sln_le`, `interClassDistinguishability_sln_lt`,
  `interclass_nonvacuity_witness`.

## Source correspondence

Read against `log_2026.tex` (`arXiv:2610.22998v1`):
- Section 6 (`thm:nodedist`, Steps 1–4) and Appendix B (`app:interclassdist`, `eq:interclass`,
  Steps 1–4).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_22998

open scoped BigOperators
open Finset Matrix MeasureTheory

section ClassNLDMatrix

variable {V : Type*} [Fintype V]

/-- Number of nodes in `V` assigned to class `k` under labeling `y`. -/
def classSize {K : ℕ} (y : V → Fin K) (k : Fin K) : ℕ :=
  #{v : V | y v = k}

lemma classSize_def {K : ℕ} (y : V → Fin K) (k : Fin K) :
    classSize y k = #{v : V | y v = k} := by
  rw [classSize]

lemma classSize_pos_of_exists {K : ℕ} {y : V → Fin K} {k : Fin K} (hk : ∃ v : V, y v = k) :
    0 < classSize y k := by
  rw [classSize_def]
  obtain ⟨v, hv⟩ := hk
  exact Finset.card_pos.mpr ⟨v, by simp [hv]⟩

/-- Average Neighborhood Label Distribution vector `c_k` across all nodes of class `k`. -/
noncomputable def classPattern (G : SimpleGraph V) [DecidableRel G.Adj] {K : ℕ}
    (y : V → Fin K) (k r : Fin K) : ℝ :=
  (∑ v ∈ Finset.univ.filter (fun v ↦ y v = k), nldVec G y v r) / (classSize y k : ℝ)

lemma classPattern_def (G : SimpleGraph V) [DecidableRel G.Adj] {K : ℕ}
    (y : V → Fin K) (k r : Fin K) :
    classPattern G y k r =
      (∑ v ∈ Finset.univ.filter (fun v ↦ y v = k), nldVec G y v r) / (classSize y k : ℝ) := by
  rw [classPattern]

lemma classPattern_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] {K : ℕ}
    (y : V → Fin K) (k r : Fin K) :
    0 ≤ classPattern G y k r := by
  rw [classPattern_def]
  exact div_nonneg (Finset.sum_nonneg fun v _ ↦ nldVec_nonneg G y v r) (Nat.cast_nonneg _)

lemma sum_classPattern_eq_one (G : SimpleGraph V) [DecidableRel G.Adj] {K : ℕ}
    (y : V → Fin K) {k : Fin K} (hk : 0 < classSize y k)
    (hdeg : ∀ v : V, y v = k → 0 < G.degree v) :
    ∑ r : Fin K, classPattern G y k r = 1 := by
  simp only [classPattern_def, ← Finset.sum_div]
  rw [Finset.sum_comm]
  have hsum :
      ∑ v ∈ Finset.univ.filter (fun v ↦ y v = k), ∑ r : Fin K, nldVec G y v r =
        (classSize y k : ℝ) := by
    calc ∑ v ∈ Finset.univ.filter (fun v ↦ y v = k), ∑ r : Fin K, nldVec G y v r
        = ∑ _v ∈ Finset.univ.filter (fun v ↦ y v = k), (1 : ℝ) := by
            refine Finset.sum_congr rfl fun v hv ↦ ?_
            exact sum_nldVec_eq_one G y (hdeg v (Finset.mem_filter.mp hv).2)
      _ = (classSize y k : ℝ) := by
            simp [classSize_def]
  rw [hsum, div_self (Nat.cast_pos.mpr hk).ne']

/-- The `K × K` Class NLD matrix `C` whose `k`-th column is the class pattern `c_k`. -/
noncomputable def classNLDMatrix (G : SimpleGraph V) [DecidableRel G.Adj] {K : ℕ}
    (y : V → Fin K) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun r k ↦ classPattern G y k r

lemma classNLDMatrix_def (G : SimpleGraph V) [DecidableRel G.Adj] {K : ℕ} (y : V → Fin K) :
    classNLDMatrix G y = Matrix.of fun r k ↦ classPattern G y k r := by
  rw [classNLDMatrix]

@[simp]
lemma classNLDMatrix_apply (G : SimpleGraph V) [DecidableRel G.Adj] {K : ℕ}
    (y : V → Fin K) (r k : Fin K) :
    classNLDMatrix G y r k = classPattern G y k r := by
  rw [classNLDMatrix_def, Matrix.of_apply]

/-- When every class is nonempty and every node has positive degree, `classNLDMatrix G y` is
column-stochastic. -/
theorem classNLDMatrix_mem_colStochastic (G : SimpleGraph V) [DecidableRel G.Adj] {K : ℕ}
    (y : V → Fin K) (hne : ∀ k : Fin K, ∃ v : V, y v = k) (hdeg : ∀ v : V, 0 < G.degree v) :
    classNLDMatrix G y ∈ Matrix.colStochastic ℝ (Fin K) := by
  rw [Matrix.mem_colStochastic_iff_sum]
  refine ⟨fun r k ↦ ?_, fun k ↦ ?_⟩
  · simpa only [classNLDMatrix_apply] using classPattern_nonneg G y k r
  · simpa only [classNLDMatrix_apply] using
      sum_classPattern_eq_one G y (classSize_pos_of_exists (hne k)) (fun v _ ↦ hdeg v)

/-- Population-level expected Class NLD matrix identity on a balanced graph (`classSize y k = m`)
under Symmetric Label Noise `Q_sln`: weighting each true class's expected noisy NLD by
`Q_sln i j` produces `((slnMatrix K p)ᵀ * classNLDMatrix G y * slnMatrix K p) r j`. -/
theorem balanced_expectedClassNLD_eq_sln_sandwich (G : SimpleGraph V) [DecidableRel G.Adj]
    {K : ℕ} (hK : 2 ≤ K) (y : V → Fin K) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {m : ℕ}
    (hbal : ∀ k : Fin K, classSize y k = m) (r j : Fin K) :
    let hQ : slnMatrix K p ∈ Matrix.rowStochastic ℝ (Fin K) :=
      (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp
        (slnMatrix_mem_doublyStochastic hK hp)).1
    let μ_sln : Measure (V → Fin K) := noisyLabelMeasure y (fun _ ↦ slnMatrix K p) (fun _ ↦ hQ)
    (∑ i : Fin K,
      slnMatrix K p i j *
        (∑ v ∈ Finset.univ.filter (fun v ↦ y v = i), ∫ ŷ, nldVec G ŷ v r ∂μ_sln) / (m : ℝ)) =
      ((slnMatrix K p)ᵀ * classNLDMatrix G y * slnMatrix K p) r j := by
  intro hQ μ_sln
  have hterm : ∀ i : Fin K,
      slnMatrix K p i j *
          (∑ v ∈ Finset.univ.filter (fun v ↦ y v = i), ∫ ŷ, nldVec G ŷ v r ∂μ_sln) / (m : ℝ) =
        slnMatrix K p i j *
          ∑ s : Fin K, classNLDMatrix G y s i * slnMatrix K p s r := fun i ↦ by
    have hint : ∀ v : V,
        ∫ ŷ, nldVec G ŷ v r ∂μ_sln = ∑ s : Fin K, nldVec G y v s * slnMatrix K p s r := fun v ↦ by
      rw [integral_nldVec_eq_vecMul, expectedNoisyNLDVec_def]
      rfl
    simp_rw [hint]
    rw [Finset.sum_comm, mul_div_assoc, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.sum_mul, ← div_mul_eq_mul_div, ← hbal i, ← classPattern_def,
      ← classNLDMatrix_apply]
  simp_rw [hterm]
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Conditional expectation identity on a balanced graph (`classSize y k = m > 0`) under SLN:
conditioning `nldVec G ŷ v r` on `ŷ v = j` under uniform `v` and `μ_sln` has positive normalizing
denominator `m` and equals `((slnMatrix K p)ᵀ * classNLDMatrix G y * slnMatrix K p) r j`. -/
theorem balanced_condExp_nldVec_eq_sln_sandwich (G : SimpleGraph V) [DecidableRel G.Adj]
    {K : ℕ} (hK : 2 ≤ K) (y : V → Fin K) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {m : ℕ}
    (hm : 0 < m) (hbal : ∀ k : Fin K, classSize y k = m) (r j : Fin K) :
    let hQ : slnMatrix K p ∈ Matrix.rowStochastic ℝ (Fin K) :=
      (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp
        (slnMatrix_mem_doublyStochastic hK hp)).1
    let μ_sln : Measure (V → Fin K) := noisyLabelMeasure y (fun _ ↦ slnMatrix K p) (fun _ ↦ hQ)
    0 < (∑ v : V, ∫ ŷ, (if ŷ v = j then (1 : ℝ) else 0) ∂μ_sln) ∧
      (∑ v : V, ∫ ŷ, (if ŷ v = j then nldVec G ŷ v r else 0) ∂μ_sln) /
        (∑ v : V, ∫ ŷ, (if ŷ v = j then (1 : ℝ) else 0) ∂μ_sln) =
        ((slnMatrix K p)ᵀ * classNLDMatrix G y * slnMatrix K p) r j := by
  classical
  intro hQ μ_sln
  have hQ_ds : slnMatrix K p ∈ doublyStochastic ℝ (Fin K) := slnMatrix_mem_doublyStochastic hK hp
  have hindep : ProbabilityTheory.iIndepFun (fun u (ŷ : V → Fin K) ↦ ŷ u) μ_sln := by
    simp only [μ_sln]
    rw [noisyLabelMeasure_def]
    exact ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hnum_v : ∀ v : V,
      ∫ ŷ, (if ŷ v = j then nldVec G ŷ v r else 0) ∂μ_sln =
        slnMatrix K p (y v) j * ∫ ŷ, nldVec G ŷ v r ∂μ_sln := fun v ↦ by
    have hpoint : ∀ ŷ : V → Fin K, (if ŷ v = j then nldVec G ŷ v r else 0) =
        (G.degree v : ℝ)⁻¹ * ∑ u ∈ G.neighborFinset v,
          (if ŷ v = j then (1 : ℝ) else 0) * (if ŷ u = r then (1 : ℝ) else 0) := fun ŷ ↦ by
      rw [nldVec_def, classCount_def, Finset.card_filter, Nat.cast_sum, div_eq_inv_mul]
      by_cases hvj : ŷ v = j <;> simp [hvj, Nat.cast_ite]
    simp_rw [hpoint, integral_const_mul]
    rw [MeasureTheory.integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
    have huv_int : ∀ u ∈ G.neighborFinset v,
        ∫ ŷ, (if ŷ v = j then (1 : ℝ) else 0) * (if ŷ u = r then (1 : ℝ) else 0) ∂μ_sln =
          slnMatrix K p (y v) j * slnMatrix K p (y u) r := fun u hu ↦ by
      have hne : v ≠ u := G.ne_of_adj ((G.mem_neighborFinset v u).mp hu)
      let fv : Fin K → ℝ := fun x ↦ if x = j then 1 else 0
      let fu : Fin K → ℝ := fun x ↦ if x = r then 1 else 0
      have hInd : ProbabilityTheory.IndepFun (fun ŷ : V → Fin K ↦ fv (ŷ v))
          (fun ŷ : V → Fin K ↦ fu (ŷ u)) μ_sln :=
        (hindep.indepFun hne).comp (measurable_of_finite fv) (measurable_of_finite fu)
      have hint_mul := hInd.integral_mul_eq_mul_integral
        ((measurable_of_finite fv).comp (measurable_pi_apply v) |>.aestronglyMeasurable)
        ((measurable_of_finite fu).comp (measurable_pi_apply u) |>.aestronglyMeasurable)
      change ∫ ŷ, (fv (ŷ v)) * (fu (ŷ u)) ∂μ_sln = _ at hint_mul
      simpa only [fv, fu, μ_sln, integral_eval_indicator_noisyLabelMeasure] using hint_mul
    rw [Finset.sum_congr rfl huv_int, ← Finset.mul_sum, mul_left_comm,
      integral_nldVec_nodeDependent_eq, div_eq_inv_mul]
  have hden : (∑ v : V, ∫ ŷ, (if ŷ v = j then (1 : ℝ) else 0) ∂μ_sln) = (m : ℝ) := by
    simp only [μ_sln, integral_eval_indicator_noisyLabelMeasure]
    have hpart : ∑ v : V, slnMatrix K p (y v) j =
        ∑ i : Fin K, ∑ _v ∈ Finset.univ.filter (fun v ↦ y v = i), slnMatrix K p i j := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := y) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ hv ↦ by
        rw [(Finset.mem_filter.mp hv).2]
    rw [hpart]
    simp_rw [Finset.sum_const, nsmul_eq_mul, ← classSize_def, hbal, ← Finset.mul_sum,
      sum_col_of_mem_doublyStochastic hQ_ds j, mul_one]
  have hnum : ∑ v : V, ∫ ŷ, (if ŷ v = j then nldVec G ŷ v r else 0) ∂μ_sln =
      ∑ i : Fin K, slnMatrix K p i j *
        ∑ v ∈ Finset.univ.filter (fun v ↦ y v = i), ∫ ŷ, nldVec G ŷ v r ∂μ_sln := by
    simp_rw [hnum_v]
    rw [← Finset.sum_fiberwise_of_maps_to (g := y) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ hv ↦ by rw [(Finset.mem_filter.mp hv).2]
  refine ⟨by rw [hden]; exact Nat.cast_pos.mpr hm, ?_⟩
  rw [hnum, hden, Finset.sum_div]
  exact balanced_expectedClassNLD_eq_sln_sandwich G hK y hp hbal r j

end ClassNLDMatrix

section NormalizedSingularValuesAndInterclass

/-- Sum of all `K` singular values `∑ i : Fin K, A.singularValue i` of a `K × K` real matrix `A`.
-/
noncomputable def singularValueSum {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) : ℝ :=
  ∑ i : Fin K, A.singularValue i

lemma singularValueSum_def {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) :
    singularValueSum A = ∑ i : Fin K, A.singularValue i := by
  rw [singularValueSum]

lemma singularValueSum_nonneg {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) :
    0 ≤ singularValueSum A := by
  rw [singularValueSum_def]
  exact Finset.sum_nonneg fun i _ ↦ Matrix.singularValue_nonneg A i

lemma one_le_singularValueSum_of_mem_doublyStochastic {K : ℕ} (hK : 1 ≤ K)
    {C : Matrix (Fin K) (Fin K) ℝ} (hC : C ∈ doublyStochastic ℝ (Fin K)) :
    1 ≤ singularValueSum C := by
  rw [singularValueSum_def, ← singularValue_zero_of_mem_doublyStochastic hK hC]
  exact Finset.single_le_sum (f := fun i : Fin K ↦ C.singularValue i)
    (fun i _ ↦ Matrix.singularValue_nonneg C i) (Finset.mem_univ ⟨0, hK⟩)

lemma singularValueSum_pos_of_mem_doublyStochastic {K : ℕ} (hK : 1 ≤ K)
    {C : Matrix (Fin K) (Fin K) ℝ} (hC : C ∈ doublyStochastic ℝ (Fin K)) :
    0 < singularValueSum C :=
  lt_of_lt_of_le zero_lt_one (one_le_singularValueSum_of_mem_doublyStochastic hK hC)

/-- Normalized singular value distribution `σ_i(A) / ∑ j, σ_j(A)` of a `K × K` real matrix `A`.
-/
noncomputable def normalizedSingularValues {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) (i : Fin K) : ℝ :=
  A.singularValue i / singularValueSum A

lemma normalizedSingularValues_def {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) (i : Fin K) :
    normalizedSingularValues A i = A.singularValue i / singularValueSum A := by
  rw [normalizedSingularValues]

lemma normalizedSingularValues_nonneg {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) (i : Fin K) :
    0 ≤ normalizedSingularValues A i := by
  rw [normalizedSingularValues_def]
  exact div_nonneg (Matrix.singularValue_nonneg A i) (singularValueSum_nonneg A)

lemma normalizedSingularValues_le_one {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) (i : Fin K) :
    normalizedSingularValues A i ≤ 1 := by
  rw [normalizedSingularValues_def]
  rcases (singularValueSum_nonneg A).eq_or_lt with h0 | hpos
  · simp [← h0]
  · rw [div_le_one hpos, singularValueSum_def]
    exact Finset.single_le_sum (f := fun j : Fin K ↦ A.singularValue j)
      (fun j _ ↦ Matrix.singularValue_nonneg A j) (Finset.mem_univ i)

lemma normalizedSingularValues_antitone {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) :
    Antitone (normalizedSingularValues A) := fun _ _ hij ↦ by
  simp only [normalizedSingularValues_def]
  exact div_le_div_of_nonneg_right (Matrix.singularValue_antitone A hij)
    (singularValueSum_nonneg A)

lemma sum_normalizedSingularValues_eq_one {K : ℕ} {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : 0 < singularValueSum A) :
    ∑ i : Fin K, normalizedSingularValues A i = 1 := by
  simp only [normalizedSingularValues_def, ← Finset.sum_div, ← singularValueSum_def]
  exact div_self hA.ne'

lemma decSort_normalizedSingularValues {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) :
    TauCeti.decSort (normalizedSingularValues A) = normalizedSingularValues A :=
  TauCeti.decSort_eq_self_of_antitone (normalizedSingularValues_antitone A)

/-- Interclass distinguishability (`eq:interclass`) of a `K × K` matrix `A`: normalized Shannon
entropy `(∑ i, -s_i log s_i) / log K` of its normalized singular values `s`. -/
noncomputable def interClassDistinguishability {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) : ℝ :=
  (∑ i : Fin K, Real.negMulLog (normalizedSingularValues A i)) / Real.log K

lemma interClassDistinguishability_def {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) :
    interClassDistinguishability A =
      (∑ i : Fin K, Real.negMulLog (normalizedSingularValues A i)) / Real.log K := by
  rw [interClassDistinguishability]

lemma interClassDistinguishability_nonneg {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) :
    0 ≤ interClassDistinguishability A := by
  rw [interClassDistinguishability_def]
  refine div_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) ?_
  · exact Real.negMulLog_nonneg (normalizedSingularValues_nonneg A i)
      (normalizedSingularValues_le_one A i)
  · rcases eq_or_ne K 0 with rfl | hK
    · simp
    · exact Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hK))

end NormalizedSingularValuesAndInterclass

section MajorizationAndTheorem

private lemma prefixSum_normalizedSingularValues {K : ℕ}
    (A : Matrix (Fin K) (Fin K) ℝ) (k : ℕ) :
    TauCeti.prefixSum k (normalizedSingularValues A) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ (i : ℕ) < k), A.singularValue i) /
        singularValueSum A := by
  rw [TauCeti.prefixSum_def]
  simp only [normalizedSingularValues_def, ← Finset.sum_div]

private lemma sln_sandwich_mem_doublyStochastic {K : ℕ} (hK : 2 ≤ K)
    {C : Matrix (Fin K) (Fin K) ℝ} (hC : C ∈ doublyStochastic ℝ (Fin K))
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (slnMatrix K p)ᵀ * C * slnMatrix K p ∈ doublyStochastic ℝ (Fin K) := by
  have hQ := slnMatrix_mem_doublyStochastic hK hp
  have hQt : (slnMatrix K p)ᵀ ∈ doublyStochastic ℝ (Fin K) := by rwa [slnMatrix_transpose]
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hQt hC) hQ

/-- Under SLN with `2 ≤ K`, `C ∈ doublyStochastic ℝ (Fin K)`, and `p ∈ Set.Icc (0 : ℝ) 1`, the
normalized singular values of `C̃ := (slnMatrix K p)ᵀ * C * slnMatrix K p` majorize those of `C`
(`normalizedSingularValues C ≺ normalizedSingularValues C̃`). -/
theorem normalizedSingularValues_majorizedBy_sln {K : ℕ} (hK : 2 ≤ K)
    {C : Matrix (Fin K) (Fin K) ℝ} (hC : C ∈ doublyStochastic ℝ (Fin K))
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    TauCeti.MajorizedBy (normalizedSingularValues C)
      (normalizedSingularValues ((slnMatrix K p)ᵀ * C * slnMatrix K p)) := by
  set Ctilde : Matrix (Fin K) (Fin K) ℝ := (slnMatrix K p)ᵀ * C * slnMatrix K p
  have hCtilde_ds : Ctilde ∈ doublyStochastic ℝ (Fin K) :=
    sln_sandwich_mem_doublyStochastic hK hC hp
  have hSC_pos : 0 < singularValueSum C :=
    singularValueSum_pos_of_mem_doublyStochastic (by omega) hC
  have hSCt_pos : 0 < singularValueSum Ctilde :=
    singularValueSum_pos_of_mem_doublyStochastic (by omega) hCtilde_ds
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq]
  refine ⟨TauCeti.weaklySubmajorizedBy_def.mpr fun k ↦ ?_,
    (sum_normalizedSingularValues_eq_one hSC_pos).trans
      (sum_normalizedSingularValues_eq_one hSCt_pos).symm⟩
  rw [decSort_normalizedSingularValues, decSort_normalizedSingularValues]
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp
  · rcases le_or_gt K k with hKk | hkK
    · rw [TauCeti.prefixSum_of_le hKk, TauCeti.prefixSum_of_le hKk,
        sum_normalizedSingularValues_eq_one hSC_pos,
        sum_normalizedSingularValues_eq_one hSCt_pos]
    · rw [prefixSum_normalizedSingularValues C k, prefixSum_normalizedSingularValues Ctilde k]
      let α : ℝ := 1 - p * (K : ℝ) / ((K : ℝ) - 1)
      let c : ℝ := α ^ 2
      have hc_nn : 0 ≤ c := sq_nonneg α
      have hc_le : c ≤ 1 := by
        have hK2 : (2 : ℝ) ≤ K := Nat.cast_le.mpr hK
        have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by linarith
        have h1 : 0 ≤ p * (K : ℝ) / ((K : ℝ) - 1) :=
          div_nonneg (mul_nonneg hp.1 (by positivity)) hK1.le
        have h2 : p * (K : ℝ) / ((K : ℝ) - 1) ≤ 2 := by
          rw [div_le_iff₀ hK1]
          have hpK : p * (K : ℝ) ≤ 1 * (K : ℝ) := mul_le_mul_of_nonneg_right hp.2 (by positivity)
          linarith
        have habs : |α| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        simpa only [c, sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg α) habs 2
      let i0 : Fin K := ⟨0, by omega⟩
      let S_mid : Finset (Fin K) :=
        Finset.univ.filter fun i : Fin K ↦ 1 ≤ (i : ℕ) ∧ (i : ℕ) < k
      let S_tail : Finset (Fin K) := Finset.univ.filter fun i : Fin K ↦ k ≤ (i : ℕ)
      let A : ℝ := C.singularValue 0
      let B : ℝ := ∑ i ∈ S_mid, C.singularValue i
      let D : ℝ := ∑ i ∈ S_tail, C.singularValue i
      have hA_eq : A = 1 := singularValue_zero_of_mem_doublyStochastic (by omega) hC
      have hB_nn : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ Matrix.singularValue_nonneg C i
      have hD_nn : 0 ≤ D := Finset.sum_nonneg fun i _ ↦ Matrix.singularValue_nonneg C i
      have hC_pref_split :
          (Finset.univ.filter fun i : Fin K ↦ (i : ℕ) < k) = insert i0 S_mid := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, i0,
          S_mid, Fin.ext_iff]; omega
      have hi0_not_mid : i0 ∉ S_mid := by simp [S_mid, i0]
      have hdisj : Disjoint (Finset.univ.filter fun i : Fin K ↦ (i : ℕ) < k) S_tail := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_tail] at hi1 hi2; omega
      have hunion : (Finset.univ.filter fun i : Fin K ↦ (i : ℕ) < k) ∪ S_tail = Finset.univ := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S_tail,
          iff_true]; omega
      have h_scale : ∀ i ∈ S_mid ∪ S_tail, Ctilde.singularValue i = c * C.singularValue i :=
        fun i hi ↦ singularValue_sln_sandwich hK hC hp (by
          rcases Finset.mem_union.mp hi with hm | ht
          · exact (Finset.mem_filter.mp hm).2.1
          · exact hkpos.trans_le (Finset.mem_filter.mp ht).2)
      have hC_pref :
          ∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ (i : ℕ) < k), C.singularValue i = A + B := by
        rw [hC_pref_split, Finset.sum_insert hi0_not_mid]
      have hC_tot : singularValueSum C = A + B + D := by
        rw [singularValueSum_def, ← hunion, Finset.sum_union hdisj, hC_pref]
      have hCt_pref :
          ∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ (i : ℕ) < k), Ctilde.singularValue i =
            A + c * B := by
        rw [hC_pref_split, Finset.sum_insert hi0_not_mid]
        have h0 : Ctilde.singularValue i0 = A := by
          rw [hA_eq]; exact singularValue_zero_sln_sandwich hK hC hp
        have hmid_sum : ∑ i ∈ S_mid, Ctilde.singularValue i = c * B := by
          rw [Finset.sum_congr rfl fun i hi ↦ h_scale i (Finset.mem_union_left _ hi),
            ← Finset.mul_sum]
        rw [h0, hmid_sum]
      have hCt_tot : singularValueSum Ctilde = A + c * B + c * D := by
        rw [singularValueSum_def, ← hunion, Finset.sum_union hdisj, hCt_pref,
          Finset.sum_congr rfl fun i hi ↦ h_scale i (Finset.mem_union_right _ hi), ← Finset.mul_sum]
      rw [hC_pref, hC_tot, hCt_pref, hCt_tot]
      rw [div_le_div_iff₀ (by linarith) (by nlinarith)]
      have hdiff :
          (A + c * B) * (A + B + D) - (A + B) * (A + c * B + c * D) = (1 - c) * A * D := by ring
      have hkey : 0 ≤ (1 - c) * A * D :=
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hc_le) (by linarith)) hD_nn
      linarith

/-- Interclass distinguishability does not increase under SLN (`thm:nodedist`): for `K ≥ 2`,
`C ∈ doublyStochastic ℝ (Fin K)`, and `0 < p < (K - 1) / K`,
`interClassDistinguishability ((slnMatrix K p)ᵀ * C * slnMatrix K p)` is at most
`interClassDistinguishability C`. -/
theorem interClassDistinguishability_sln_le {K : ℕ} (hK : 2 ≤ K)
    {C : Matrix (Fin K) (Fin K) ℝ} (hC : C ∈ doublyStochastic ℝ (Fin K))
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < ((K : ℝ) - 1) / (K : ℝ)) :
    interClassDistinguishability ((slnMatrix K p)ᵀ * C * slnMatrix K p) ≤
      interClassDistinguishability C := by
  have hK2 : (2 : ℝ) ≤ K := Nat.cast_le.mpr hK
  have hp_le : p ≤ 1 := hp1.le.trans ((div_le_one (by linarith : (0 : ℝ) < K)).mpr (by linarith))
  have hmaj := normalizedSingularValues_majorizedBy_sln hK hC ⟨hp0.le, hp_le⟩
  have hsum_le :
      ∑ i : Fin K,
          Real.negMulLog (normalizedSingularValues ((slnMatrix K p)ᵀ * C * slnMatrix K p) i) ≤
        ∑ i : Fin K, Real.negMulLog (normalizedSingularValues C i) :=
    hmaj.sum_comp_ge_of_concaveOn Real.concaveOn_negMulLog fun i ↦
      normalizedSingularValues_nonneg _ i
  have hlog : 0 < Real.log K := Real.log_pos (by exact_mod_cast (by omega : 1 < K))
  rw [interClassDistinguishability_def, interClassDistinguishability_def]
  exact div_le_div_of_nonneg_right hsum_le hlog.le

private lemma sum_negMulLog_lt_of_antitoneRobinHoodStep {n : ℕ} {v w : Fin n → ℝ}
    (hstep : TauCeti.IsAntitoneRobinHoodStep v w) (hv0 : ∀ k, 0 ≤ v k) (hne : v ≠ w) :
    ∑ k : Fin n, Real.negMulLog (v k) < ∑ k : Fin n, Real.negMulLog (w k) := by
  classical
  rcases TauCeti.isAntitoneRobinHoodStep_iff.mp hstep with ⟨_, hw, i, j, δ, hij, hδ0, _, rfl⟩
  have hij_ne : i ≠ j := hij.ne
  have hδpos : 0 < δ := by
    rcases hδ0.eq_or_lt with rfl | hpos
    · exfalso; apply hne; ext k
      by_cases hki : k = i
      · subst hki; simp [TauCeti.robinHood_apply_left v hij_ne]
      · by_cases hkj : k = j
        · subst hkj; simp [TauCeti.robinHood_apply_right v hij_ne]
        · simp [TauCeti.robinHood_apply_of_ne v hki hkj]
    · exact hpos
  have hw_ji : v j + δ ≤ v i - δ := by
    simpa [TauCeti.robinHood_apply_left v hij_ne, TauCeti.robinHood_apply_right v hij_ne] using
      hw hij.le
  have hdiff_pos : 0 < v i - v j := by linarith
  let t : ℝ := δ / (v i - v j)
  have ht_pos : 0 < t := div_pos hδpos hdiff_pos
  have ht_lt : t < 1 := (div_lt_one hdiff_pos).mpr (by linarith)
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_lt
  have hmul : t * (v i - v j) = δ := div_mul_cancel₀ δ hdiff_pos.ne'
  have hvi_sub : (1 - t) * v i + t * v j = v i - δ := by linarith
  have hvj_add : t * v i + (1 - t) * v j = v j + δ := by linarith
  have hsc1 : (1 - t) * Real.negMulLog (v i) + t * Real.negMulLog (v j) <
      Real.negMulLog (v i - δ) := by
    rw [← hvi_sub]
    exact Real.strictConcaveOn_negMulLog.2 (hv0 i) (hv0 j) (by linarith) h1t_pos ht_pos (by ring)
  have hsc2 : t * Real.negMulLog (v i) + (1 - t) * Real.negMulLog (v j) <
      Real.negMulLog (v j + δ) := by
    rw [← hvj_add]
    exact Real.strictConcaveOn_negMulLog.2 (hv0 i) (hv0 j) (by linarith) ht_pos h1t_pos (by ring)
  have hpair : Real.negMulLog (v i) + Real.negMulLog (v j) <
      Real.negMulLog (TauCeti.robinHood v i j δ i) +
        Real.negMulLog (TauCeti.robinHood v i j δ j) := by
    rw [TauCeti.robinHood_apply_left v hij_ne, TauCeti.robinHood_apply_right v hij_ne]
    linarith
  have hsplit (f : Fin n → ℝ) :
      ∑ k : Fin n, f k = f i + f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k := by
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij_ne.symm, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) f hj_mem, add_assoc]
  rw [hsplit (fun k ↦ Real.negMulLog (v k)),
    hsplit (fun k ↦ Real.negMulLog (TauCeti.robinHood v i j δ k))]
  have hrest :
      ∑ k ∈ (Finset.univ.erase i).erase j, Real.negMulLog (v k) =
        ∑ k ∈ (Finset.univ.erase i).erase j, Real.negMulLog (TauCeti.robinHood v i j δ k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [TauCeti.robinHood_apply_of_ne v (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      (Finset.mem_erase.mp hk).1]
  linarith

/-- Strict drop of interclass distinguishability under non-trivial SLN (`0 < p < (K - 1) / K`)
whenever `C` has at least one positive secondary singular value (`0 < C.singularValue 1`). -/
theorem interClassDistinguishability_sln_lt {K : ℕ} (hK : 2 ≤ K)
    {C : Matrix (Fin K) (Fin K) ℝ} (hC : C ∈ doublyStochastic ℝ (Fin K))
    (hC1 : 0 < C.singularValue 1) {p : ℝ} (hp0 : 0 < p) (hp1 : p < ((K : ℝ) - 1) / (K : ℝ)) :
    interClassDistinguishability ((slnMatrix K p)ᵀ * C * slnMatrix K p) <
      interClassDistinguishability C := by
  have : NeZero K := ⟨by omega⟩
  set Ctilde : Matrix (Fin K) (Fin K) ℝ := (slnMatrix K p)ᵀ * C * slnMatrix K p
  have hK2 : (2 : ℝ) ≤ K := Nat.cast_le.mpr hK
  have hKpos : (0 : ℝ) < K := by linarith
  have hK1pos : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hp0.le, hp1.le.trans ((div_le_one hKpos).mpr (by linarith))⟩
  let α : ℝ := 1 - p * (K : ℝ) / ((K : ℝ) - 1)
  have hα_lt : α < 1 := by
    have : 0 < p * (K : ℝ) / ((K : ℝ) - 1) := div_pos (mul_pos hp0 hKpos) hK1pos
    linarith
  have hα_pos : 0 < α := by
    have : p * (K : ℝ) / ((K : ℝ) - 1) < 1 := (div_lt_one hK1pos).mpr ((lt_div_iff₀ hKpos).mp hp1)
    linarith
  have hα_sq_lt : α ^ 2 < 1 := by nlinarith
  have hSC_pos : 0 < singularValueSum C :=
    singularValueSum_pos_of_mem_doublyStochastic (by omega) hC
  have hCtilde_ds : Ctilde ∈ doublyStochastic ℝ (Fin K) :=
    sln_sandwich_mem_doublyStochastic hK hC hpIcc
  have hSCt_pos : 0 < singularValueSum Ctilde :=
    singularValueSum_pos_of_mem_doublyStochastic (by omega) hCtilde_ds
  have hS_lt : singularValueSum Ctilde < singularValueSum C := by
    rw [singularValueSum_def, singularValueSum_def]
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨⟨1, by omega⟩, Finset.mem_univ _, ?_⟩
    · rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hipos
      · dsimp only [Ctilde]
        rw [hi0, singularValue_zero_sln_sandwich hK hC hpIcc,
          singularValue_zero_of_mem_doublyStochastic (by omega) hC]
      · dsimp only [Ctilde]
        rw [singularValue_sln_sandwich hK hC hpIcc hipos]
        exact mul_le_of_le_one_left (Matrix.singularValue_nonneg C i) hα_sq_lt.le
    · dsimp only [Ctilde]
      rw [singularValue_sln_sandwich hK hC hpIcc (by simp : 1 ≤ (⟨1, by omega⟩ : Fin K).1)]
      exact mul_lt_of_lt_one_left hC1 hα_sq_lt
  have hne : normalizedSingularValues C ≠ normalizedSingularValues Ctilde := by
    intro heq
    have h0 := congrFun heq ⟨0, by omega⟩
    simp only [normalizedSingularValues_def] at h0
    change C.singularValue 0 / singularValueSum C =
      ((slnMatrix K p)ᵀ * C * slnMatrix K p).singularValue 0 / singularValueSum Ctilde at h0
    rw [singularValue_zero_of_mem_doublyStochastic (by omega) hC,
      singularValue_zero_sln_sandwich hK hC hpIcc, one_div, one_div, _root_.inv_inj] at h0
    linarith
  have hmaj := normalizedSingularValues_majorizedBy_sln hK hC hpIcc
  obtain ⟨m, u, _, _, hu0, hulast, _, hustep⟩ :=
    TauCeti.exists_antitone_robinHood_chain_of_majorizedBy
      (normalizedSingularValues_antitone C) (normalizedSingularValues_antitone Ctilde) hmaj
  have hnn_u : ∀ (r : Fin (m + 1)) (i : Fin K), 0 ≤ u r i := fun r ↦ by
    induction r using Fin.induction with
    | zero => exact fun i ↦ hu0 ▸ normalizedSingularValues_nonneg Ctilde i
    | succ r ih => exact fun i ↦ (hustep r).majorizedBy.mem_of_convex (convex_Ici 0) ih i
  have hmono_chain : ∀ r : Fin m,
      ∑ i : Fin K, Real.negMulLog (u r.castSucc i) ≤ ∑ i : Fin K, Real.negMulLog (u r.succ i) :=
    fun r ↦ (hustep r).majorizedBy.sum_comp_ge_of_concaveOn Real.concaveOn_negMulLog
      (hnn_u r.castSucc)
  have hex_strict : ∃ r : Fin m, u r.castSucc ≠ u r.succ := by
    by_contra h_all
    push Not at h_all
    have hconst : ∀ r : Fin (m + 1), u r = u 0 := fun r ↦ by
      induction r using Fin.induction with
      | zero => rfl
      | succ r ih => rw [← h_all r, ih]
    exact hne (hulast.symm.trans ((hconst (Fin.last m)).trans hu0))
  obtain ⟨r₀, hr₀⟩ := hex_strict
  have hchain_le : ∀ {a b : ℕ} (ha : a ≤ b) (hb : b ≤ m),
      ∑ i : Fin K, Real.negMulLog (u ⟨a, by omega⟩ i) ≤
        ∑ i : Fin K, Real.negMulLog (u ⟨b, by omega⟩ i) := by
    intro a b ha hb
    induction b with
    | zero =>
      obtain rfl : a = 0 := by omega
      exact le_rfl
    | succ b ih =>
      rcases eq_or_lt_of_le ha with rfl | hlt
      · exact le_rfl
      · exact (ih (Nat.lt_succ_iff.mp hlt) (by omega)).trans (hmono_chain ⟨b, by omega⟩)
  have hstrict_step :
      ∑ i : Fin K, Real.negMulLog (u r₀.castSucc i) <
        ∑ i : Fin K, Real.negMulLog (u r₀.succ i) :=
    sum_negMulLog_lt_of_antitoneRobinHoodStep (hustep r₀) (hnn_u r₀.castSucc) hr₀
  have h1 : ∑ i : Fin K, Real.negMulLog (u 0 i) ≤
      ∑ i : Fin K, Real.negMulLog (u r₀.castSucc i) := hchain_le (Nat.zero_le r₀.1) r₀.isLt.le
  have h3 : ∑ i : Fin K, Real.negMulLog (u r₀.succ i) ≤
      ∑ i : Fin K, Real.negMulLog (u (Fin.last m) i) :=
    hchain_le (Nat.succ_le_of_lt r₀.isLt) le_rfl
  have hsum_lt :
      ∑ i : Fin K, Real.negMulLog (normalizedSingularValues Ctilde i) <
        ∑ i : Fin K, Real.negMulLog (normalizedSingularValues C i) := by
    have hlt := lt_of_le_of_lt h1 (lt_of_lt_of_le hstrict_step h3)
    rwa [hu0, hulast] at hlt
  have hlog : 0 < Real.log K := Real.log_pos (by exact_mod_cast (by omega : 1 < K))
  rw [interClassDistinguishability_def, interClassDistinguishability_def]
  exact div_lt_div_of_pos_right hsum_lt hlog

end MajorizationAndTheorem

section NonVacuityWitness

private def witnessGraph : SimpleGraph (Fin 3 × Fin 2) where
  Adj u v := u.1 = v.1 ∧ u.2 ≠ v.2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2 rfl⟩

private instance : DecidableRel witnessGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (u.1 = v.1 ∧ u.2 ≠ v.2))

private def witnessLabels : Fin 3 × Fin 2 → Fin 3 := Prod.fst

private lemma witnessGraph_neighborFinset (c : Fin 3) (b : Fin 2) :
    witnessGraph.neighborFinset (c, b) = {(c, 1 - b)} := by
  ext ⟨c', b'⟩
  rw [SimpleGraph.mem_neighborFinset]
  simp only [witnessGraph, Finset.mem_singleton, Prod.mk.injEq]
  fin_cases b <;> fin_cases b' <;> simp [eq_comm]

private lemma witnessGraph_degree (v : Fin 3 × Fin 2) : witnessGraph.degree v = 1 := by
  rcases v with ⟨c, b⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, witnessGraph_neighborFinset,
    Finset.card_singleton]

private lemma witnessLabels_filter (k : Fin 3) :
    Finset.univ.filter (fun v : Fin 3 × Fin 2 ↦ witnessLabels v = k) = {(k, 0), (k, 1)} := by
  ext ⟨c, b⟩
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, witnessLabels, Finset.mem_insert, Finset.mem_singleton,
    Prod.mk.injEq]
  fin_cases b <;> simp

private lemma witnessLabels_classSize (k : Fin 3) : classSize witnessLabels k = 2 := by
  rw [classSize_def, witnessLabels_filter, Finset.card_pair (by simp)]

private lemma witness_classNLDMatrix_eq_one :
    classNLDMatrix witnessGraph witnessLabels = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext r k
  rw [classNLDMatrix_apply, classPattern_def, witnessLabels_classSize]
  have hnld : ∀ b : Fin 2,
      nldVec witnessGraph witnessLabels (k, b) r = if r = k then 1 else 0 := fun b ↦ by
    rw [nldVec_def, witnessGraph_degree, classCount_def, witnessGraph_neighborFinset]
    by_cases hrk : r = k <;> simp [witnessLabels, hrk, eq_comm, Finset.filter_singleton]
  rw [witnessLabels_filter, Finset.sum_pair (by simp), hnld 0, hnld 1]
  by_cases hrk : r = k <;> simp [hrk, Matrix.one_apply]

private lemma singularValue_one_fin3 {k : ℕ} (hk : k < 3) :
    (1 : Matrix (Fin 3) (Fin 3) ℝ).singularValue k = 1 := by
  let e : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    EuclideanSpace.basisFun (Fin 3) ℝ
  have h1 : (1 : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin = LinearMap.id :=
    LinearMap.ext fun x ↦ by ext i; exact congrFun (Matrix.one_mulVec x.ofLp) i
  have he : ∀ i : Fin 3,
      ((1 : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin.adjoint ∘ₗ
        (1 : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin) (e i) = (1 : ℝ) • e i := fun i ↦ by
    simp [h1]
  have hsq := LinearMap.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
    (1 : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin e (fun _ _ _ ↦ le_rfl) he ⟨k, hk⟩
  rw [← Matrix.singularValue_def] at hsq
  exact (sq_eq_one_iff.mp hsq).resolve_right (by
    linarith [Matrix.singularValue_nonneg (1 : Matrix (Fin 3) (Fin 3) ℝ) k])

/-- Non-degenerate joint non-vacuity witness on a balanced `6`-node, `3`-class graph (`m = 2`,
every degree `1`, `classNLDMatrix = 1 ∈ doublyStochastic ℝ (Fin 3)`, and `p = 1 / 3 < 2 / 3`),
showing all hypotheses hold simultaneously with an explicit strict drop
`interClassDistinguishability C̃ = 1 - log 2 / (3 log 3) < 1 = interClassDistinguishability C`.
-/
theorem interclass_nonvacuity_witness :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (y : V → Fin 3) (p : ℝ),
      (∀ v : V, 0 < G.degree v) ∧
      (∀ k : Fin 3, classSize y k = 2) ∧
      (0 < p ∧ p < ((3 : ℝ) - 1) / 3) ∧
      classNLDMatrix G y ∈ doublyStochastic ℝ (Fin 3) ∧
      interClassDistinguishability (classNLDMatrix G y) = 1 ∧
      interClassDistinguishability
        ((slnMatrix 3 p)ᵀ * classNLDMatrix G y * slnMatrix 3 p) =
          1 - Real.log 2 / (3 * Real.log 3) ∧
      interClassDistinguishability
        ((slnMatrix 3 p)ᵀ * classNLDMatrix G y * slnMatrix 3 p) <
          interClassDistinguishability (classNLDMatrix G y) := by
  let p : ℝ := 1 / 3
  let C : Matrix (Fin 3) (Fin 3) ℝ := classNLDMatrix witnessGraph witnessLabels
  let Ctilde : Matrix (Fin 3) (Fin 3) ℝ := (slnMatrix 3 p)ᵀ * C * slnMatrix 3 p
  have hC_one : C = 1 := witness_classNLDMatrix_eq_one
  have hC_ds : C ∈ doublyStochastic ℝ (Fin 3) := by
    rw [hC_one]; exact one_mem (doublyStochastic ℝ (Fin 3))
  have hp_lt : 0 < p ∧ p < ((3 : ℝ) - 1) / 3 := by norm_num [p]
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num [p], by norm_num [p]⟩
  have hsv_C : ∀ {k : ℕ}, k < 3 → C.singularValue k = 1 := fun hk ↦ by
    rw [hC_one]; exact singularValue_one_fin3 hk
  have hα : 1 - p * ((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) - 1) = 1 / 2 := by norm_num [p]
  have hsv_Ct0 : Ctilde.singularValue 0 = 1 :=
    singularValue_zero_sln_sandwich (by decide) hC_ds hpIcc
  have hsv_Ct1 : Ctilde.singularValue 1 = 1 / 4 := by
    change ((slnMatrix 3 p)ᵀ * C * slnMatrix 3 p).singularValue 1 = 1 / 4
    rw [singularValue_sln_sandwich (by decide : 2 ≤ 3) hC_ds hpIcc (k := 1) le_rfl]
    rw [hα, hsv_C (by decide)]; norm_num
  have hsv_Ct2 : Ctilde.singularValue 2 = 1 / 4 := by
    change ((slnMatrix 3 p)ᵀ * C * slnMatrix 3 p).singularValue 2 = 1 / 4
    rw [singularValue_sln_sandwich (by decide : 2 ≤ 3) hC_ds hpIcc (k := 2) (by decide)]
    rw [hα, hsv_C (by decide)]; norm_num
  have hsum_C : singularValueSum C = 3 := by
    rw [singularValueSum_def, Fin.sum_univ_three]
    change C.singularValue 0 + C.singularValue 1 + C.singularValue 2 = 3
    rw [hsv_C (by decide), hsv_C (by decide), hsv_C (by decide)]; norm_num
  have hsum_Ct : singularValueSum Ctilde = 3 / 2 := by
    rw [singularValueSum_def, Fin.sum_univ_three]
    change Ctilde.singularValue 0 + Ctilde.singularValue 1 + Ctilde.singularValue 2 = 3 / 2
    rw [hsv_Ct0, hsv_Ct1, hsv_Ct2]; norm_num
  have hlog3 : Real.log (3 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hIC_C : interClassDistinguishability C = 1 := by
    rw [interClassDistinguishability_def, Fin.sum_univ_three]
    simp only [normalizedSingularValues_def, hsum_C]
    change (Real.negMulLog (C.singularValue 0 / 3) + Real.negMulLog (C.singularValue 1 / 3) +
      Real.negMulLog (C.singularValue 2 / 3)) / Real.log 3 = 1
    rw [hsv_C (by decide), hsv_C (by decide), hsv_C (by decide), Real.negMulLog_def]
    dsimp only; rw [show (1 : ℝ) / 3 = (3 : ℝ)⁻¹ from one_div 3, Real.log_inv]
    field_simp; ring
  have hIC_Ct : interClassDistinguishability Ctilde = 1 - Real.log 2 / (3 * Real.log 3) := by
    rw [interClassDistinguishability_def, Fin.sum_univ_three]
    simp only [normalizedSingularValues_def, hsum_Ct]
    change (Real.negMulLog (Ctilde.singularValue 0 / (3 / 2)) +
      Real.negMulLog (Ctilde.singularValue 1 / (3 / 2)) +
      Real.negMulLog (Ctilde.singularValue 2 / (3 / 2))) / Real.log 3 =
        1 - Real.log 2 / (3 * Real.log 3)
    rw [hsv_Ct0, hsv_Ct1, hsv_Ct2, Real.negMulLog_def]
    dsimp only
    rw [show (1 : ℝ) / (3 / 2) = 2 / 3 by norm_num,
      show (1 / 4 : ℝ) / (3 / 2) = (2 * 3 : ℝ)⁻¹ by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_inv,
      Real.log_mul (by norm_num) (by norm_num)]
    field_simp; ring
  have hdrop : interClassDistinguishability Ctilde < interClassDistinguishability C := by
    rw [hIC_C, hIC_Ct]
    have : 0 < Real.log 2 / (3 * Real.log 3) :=
      div_pos (Real.log_pos (by norm_num)) (mul_pos (by norm_num) (Real.log_pos (by norm_num)))
    linarith
  exact ⟨Fin 3 × Fin 2, inferInstance, witnessGraph, inferInstance, witnessLabels, p,
    fun v ↦ by rw [witnessGraph_degree]; omega, witnessLabels_classSize, hp_lt, hC_ds, hIC_C,
    hIC_Ct, hdrop⟩

end NonVacuityWitness

end Papers.arxiv_2610_22998
