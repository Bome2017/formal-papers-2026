module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Larsson, "Feature Normalization under
   Finite Training Budgets", arXiv:2610.16845 (v1), https://arxiv.org/abs/2610.16845. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_16845.StochasticMoments

/-!
# Controlled Study Bridge: Rank-1 Nonexpansiveness, Adaptation, and Four-Cell Risk

Formalization of the first three bridge components in Section 4 (`sec:theory-bridge`) and
Appendix F (`sec:empirical-methods`) of `arXiv:2610.16845v1` under standard Lean axioms:

1. Homogeneous rank-1 SGD update nonexpansiveness (`rankOneStepMatrix_nonexpansive`) and the
   4-cell Lipschitz rate bound (`fourCellLipschitzBound`).
2. Adaptation vs. calibration Jensen inequality (`expected_min_risk_le_min_expected_risk`).
3. Exact 4-cell centered-coordinate rare excess risk formula (`rareExcessRisk_eq_formula`) and
   4-term decomposition (`rareExcessRiskFormula_four_term_decomp`).

## Source correspondence

* `sec:theory-bridge` (`main.tex` lines 624–734) and `sec:empirical-methods` (`main.tex` lines
  2054–2213) of `arXiv:2610.16845v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_16845

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal Matrix

/-! ### 1. Homogeneous Rank-1 Update Nonexpansiveness (`main.tex:2056-2066`) -/

section RankOneNonexpansive

/-- Homogeneous rank-1 SGD update matrix `I - η z zᵀ` on `Fin n → ℝ`. -/
noncomputable def rankOneStepMatrix {n : ℕ} (η : ℝ) (z : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  1 - η • Matrix.of (fun i j ↦ z i * z j)

lemma rankOneStepMatrix_def {n : ℕ} (η : ℝ) (z : Fin n → ℝ) :
    rankOneStepMatrix η z = 1 - η • Matrix.of (fun i j ↦ z i * z j) := by rfl

@[simp]
lemma rankOneStepMatrix_apply {n : ℕ} (η : ℝ) (z : Fin n → ℝ) (i j : Fin n) :
    rankOneStepMatrix η z i j = (if i = j then 1 else 0) - η * (z i * z j) := by
  simp [rankOneStepMatrix, Matrix.one_apply]

lemma rankOneStepMatrix_transpose {n : ℕ} (η : ℝ) (z : Fin n → ℝ) :
    (rankOneStepMatrix η z)ᵀ = rankOneStepMatrix η z := by
  ext i j
  simp [rankOneStepMatrix_apply, eq_comm, mul_comm]

lemma rankOneStepMatrix_mulVec {n : ℕ} (η : ℝ) (z v : Fin n → ℝ) (i : Fin n) :
    (rankOneStepMatrix η z *ᵥ v) i = v i - η * (z ⬝ᵥ v) * z i := by
  simp only [Matrix.mulVec, dotProduct, rankOneStepMatrix_apply]
  have hsum :
      ∑ j : Fin n, ((if i = j then (1 : ℝ) else 0) - η * (z i * z j)) * v j =
        (∑ j : Fin n, (if i = j then v j else 0)) -
          η * (∑ j : Fin n, z j * v j) * z i := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.mul_sum, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum, Finset.sum_ite_eq]
  simp

/-- Exact squared-norm identity for the homogeneous rank-1 update `(I - η z zᵀ) v`. -/
theorem rankOneStepMatrix_normSq {n : ℕ} (η : ℝ) (z v : Fin n → ℝ) :
    ∑ i : Fin n, ((rankOneStepMatrix η z *ᵥ v) i) ^ 2 =
      (∑ i : Fin n, v i ^ 2) - η * (2 - η * (z ⬝ᵥ z)) * (z ⬝ᵥ v) ^ 2 := by
  have h1 :
      ∑ i : Fin n, ((rankOneStepMatrix η z *ᵥ v) i) ^ 2 =
        ∑ i : Fin n, (v i ^ 2 - 2 * η * (z ⬝ᵥ v) * (z i * v i) +
          η ^ 2 * (z ⬝ᵥ v) ^ 2 * (z i * z i)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [rankOneStepMatrix_mulVec]
    ring
  rw [h1]
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  change (∑ i : Fin n, v i ^ 2) - 2 * η * (z ⬝ᵥ v) * (z ⬝ᵥ v) +
      η ^ 2 * (z ⬝ᵥ v) ^ 2 * (z ⬝ᵥ z) =
    (∑ i : Fin n, v i ^ 2) - η * (2 - η * (z ⬝ᵥ z)) * (z ⬝ᵥ v) ^ 2
  ring

/-- Nonexpansiveness of `I - η z zᵀ` whenever `0 ≤ η` and `η ‖z‖² ≤ 2`. -/
theorem rankOneStepMatrix_nonexpansive {n : ℕ} {η : ℝ} {z : Fin n → ℝ}
    (hη : 0 ≤ η) (hstep : η * (z ⬝ᵥ z) ≤ 2) (v : Fin n → ℝ) :
    ∑ i : Fin n, ((rankOneStepMatrix η z *ᵥ v) i) ^ 2 ≤ ∑ i : Fin n, v i ^ 2 := by
  rw [rankOneStepMatrix_normSq]
  have hsub : 0 ≤ η * (2 - η * (z ⬝ᵥ z)) * (z ⬝ᵥ v) ^ 2 :=
    mul_nonneg (mul_nonneg hη (sub_nonneg.mpr hstep)) (sq_nonneg _)
  linarith

/-- Euclidean `L²` norm nonexpansiveness of `I - η z zᵀ`. -/
theorem rankOneStepMatrix_sqrt_norm_le {n : ℕ} {η : ℝ} {z : Fin n → ℝ}
    (hη : 0 ≤ η) (hstep : η * (z ⬝ᵥ z) ≤ 2) (v : Fin n → ℝ) :
    Real.sqrt (∑ i : Fin n, ((rankOneStepMatrix η z *ᵥ v) i) ^ 2) ≤
      Real.sqrt (∑ i : Fin n, v i ^ 2) :=
  Real.sqrt_le_sqrt (rankOneStepMatrix_nonexpansive hη hstep v)

private lemma dotProduct_self_nonneg {n : ℕ} (z : Fin n → ℝ) : 0 ≤ z ⬝ᵥ z := by
  change 0 ≤ ∑ i : Fin n, z i * z i
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (z i)

/-- Four-cell Lipschitz rate bound (`main.tex:2058-2066`): setting `L = max_c ‖z(c)‖²` and
`η = t / L` for `0 ≤ t < 2` ensures `0 ≤ η ‖z(c)‖² ≤ t < 2` and nonexpansiveness on all four
binary cells (including the degenerate `L = 0` case where `η = 0`). -/
theorem fourCellLipschitzBound {n : ℕ} (zCell : Bool × Bool → Fin n → ℝ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t < 2) :
    let L := Finset.univ.sup' Finset.univ_nonempty (fun c ↦ zCell c ⬝ᵥ zCell c)
    let η := t / L
    0 ≤ η ∧ ∀ c : Bool × Bool,
      0 ≤ η * (zCell c ⬝ᵥ zCell c) ∧
      η * (zCell c ⬝ᵥ zCell c) ≤ t ∧
      η * (zCell c ⬝ᵥ zCell c) < 2 ∧
      ∀ v : Fin n → ℝ,
        ∑ i : Fin n, ((rankOneStepMatrix η (zCell c) *ᵥ v) i) ^ 2 ≤ ∑ i : Fin n, v i ^ 2 := by
  intro L η
  have hL_nonneg : 0 ≤ L := by
    have hmem : (true, true) ∈ (Finset.univ : Finset (Bool × Bool)) := Finset.mem_univ _
    exact (dotProduct_self_nonneg (zCell (true, true))).trans
      (Finset.le_sup' (fun c ↦ zCell c ⬝ᵥ zCell c) hmem)
  have hη_nonneg : 0 ≤ η := div_nonneg ht0 hL_nonneg
  refine ⟨hη_nonneg, fun c ↦ ?_⟩
  have hzc_nonneg : 0 ≤ zCell c ⬝ᵥ zCell c := dotProduct_self_nonneg (zCell c)
  have hzc_le : zCell c ⬝ᵥ zCell c ≤ L :=
    Finset.le_sup' (fun c ↦ zCell c ⬝ᵥ zCell c) (Finset.mem_univ c)
  have hmul_le_t : η * (zCell c ⬝ᵥ zCell c) ≤ t := by
    rcases eq_or_lt_of_le hL_nonneg with hL0 | hLpos
    · have hzc0 : zCell c ⬝ᵥ zCell c = 0 := le_antisymm (hL0 ▸ hzc_le) hzc_nonneg
      simp [η, hzc0, ht0]
    · calc
        η * (zCell c ⬝ᵥ zCell c) ≤ (t / L) * L :=
          mul_le_mul_of_nonneg_left hzc_le hη_nonneg
        _ = t := div_mul_cancel₀ t hLpos.ne'
  have hmul_nonneg : 0 ≤ η * (zCell c ⬝ᵥ zCell c) := mul_nonneg hη_nonneg hzc_nonneg
  have hmul_lt_two : η * (zCell c ⬝ᵥ zCell c) < 2 := hmul_le_t.trans_lt ht2
  exact ⟨hmul_nonneg, hmul_le_t, hmul_lt_two,
    rankOneStepMatrix_nonexpansive hη_nonneg hmul_lt_two.le⟩

/-- Specialization of `fourCellLipschitzBound` to the paper's search cap `0 ≤ t ≤ 1.9`. -/
theorem fourCellLipschitzBound_rate_le {n : ℕ} (zCell : Bool × Bool → Fin n → ℝ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht19 : t ≤ 19 / 10) :
    let L := Finset.univ.sup' Finset.univ_nonempty (fun c ↦ zCell c ⬝ᵥ zCell c)
    let η := t / L
    0 ≤ η ∧ ∀ c : Bool × Bool,
      0 ≤ η * (zCell c ⬝ᵥ zCell c) ∧
      η * (zCell c ⬝ᵥ zCell c) ≤ 19 / 10 ∧
      η * (zCell c ⬝ᵥ zCell c) < 2 ∧
      ∀ v : Fin n → ℝ,
        ∑ i : Fin n, ((rankOneStepMatrix η (zCell c) *ᵥ v) i) ^ 2 ≤ ∑ i : Fin n, v i ^ 2 := by
  have ht2 : t < 2 := by linarith
  obtain ⟨hη, hc⟩ := fourCellLipschitzBound zCell ht0 ht2
  exact ⟨hη, fun c ↦
    let ⟨h0, hle, hlt, hne⟩ := hc c
    ⟨h0, hle.trans ht19, hlt, hne⟩⟩

end RankOneNonexpansive

/-! ### 2. Adaptation vs. Calibration Jensen Inequality (`main.tex:2180-2188`) -/

section AdaptationJensen

private lemma integrable_finset_inf' {α Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A : Finset α) (hA : A.Nonempty) (r : α → Ω → ℝ)
    (hr : ∀ a ∈ A, Integrable (r a) P) :
    Integrable (fun ω ↦ A.inf' hA fun a ↦ r a ω) P := by
  induction hA using Finset.Nonempty.cons_induction with
  | singleton a =>
      have ha : a ∈ ({a} : Finset α) := Finset.mem_singleton_self a
      simpa using hr a ha
  | cons a s has hs ih =>
      have ha : a ∈ Finset.cons a s has := Finset.mem_cons_self a s
      have hrs : ∀ b ∈ s, Integrable (r b) P := fun b hb ↦ hr b (Finset.mem_cons_of_mem hb)
      have hmin : (fun ω ↦ (Finset.cons a s has).inf' ⟨a, ha⟩ fun x ↦ r x ω) =
          fun ω ↦ (r a ω) ⊓ (s.inf' hs fun x ↦ r x ω) := by
        ext ω
        exact Finset.inf'_cons hs (fun x ↦ r x ω)
      rw [hmin]
      exact (hr a ha).inf (ih hrs)

/-- Adaptation vs. calibration inequality (`main.tex:2184-2187`):
`E[min_{a ∈ A} r_a] ≤ min_{a ∈ A} E[r_a]` for any finite nonempty candidate family `A`. -/
theorem expected_min_risk_le_min_expected_risk {α Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : Finset α) (hA : A.Nonempty) (r : α → Ω → ℝ)
    (hr : ∀ a ∈ A, Integrable (r a) P) :
    ∫ ω, (A.inf' hA fun a ↦ r a ω) ∂P ≤ A.inf' hA fun a ↦ ∫ ω, r a ω ∂P := by
  have hint : Integrable (fun ω ↦ A.inf' hA fun a ↦ r a ω) P :=
    integrable_finset_inf' P A hA r hr
  refine Finset.le_inf' hA _ fun a ha ↦ ?_
  exact integral_mono hint (hr a ha) fun ω ↦ Finset.inf'_le (fun x ↦ r x ω) ha

end AdaptationJensen

/-! ### 3. Four-Cell Exact Rare Excess Risk & 4-Term Decomposition (`main.tex:2206-2213`) -/

section FourCellRareRisk

/-- Centered-coordinate affine predictor `a + b_C (I - 1/2) + b_R (J - q)`. -/
noncomputable def centeredAffinePredictor (a bC bR I J q : ℝ) : ℝ :=
  a + bC * (I - 1 / 2) + bR * (J - q)

lemma centeredAffinePredictor_def (a bC bR I J q : ℝ) :
    centeredAffinePredictor a bC bR I J q = a + bC * (I - 1 / 2) + bR * (J - q) := by rfl

/-- Exact four-cell rare excess risk formula `(b_C - β_C*)² / 8 + (a + (1 - q)(b_R - β_R*))² / 2`
(`main.tex:2209-2212`). -/
noncomputable def rareExcessRiskFormula (a bC bR βStarC βStarR q : ℝ) : ℝ :=
  (bC - βStarC) ^ 2 / 8 + (a + (1 - q) * (bR - βStarR)) ^ 2 / 2

lemma rareExcessRiskFormula_def (a bC bR βStarC βStarR q : ℝ) :
    rareExcessRiskFormula a bC bR βStarC βStarR q =
      (bC - βStarC) ^ 2 / 8 + (a + (1 - q) * (bR - βStarR)) ^ 2 / 2 := by rfl

/-- Conditional distribution of `ITest` given `JTest = 1` remains `Ber(1, 0, 1/2)` when
`ITest ~ Ber(1, 0, 1/2)`, `JTest ~ Ber(1, 0, q)` with `0 < q < 1`, and `ITest ⟂ JTest`. -/
lemma hasLaw_cond_JTest_eq_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {ITest JTest : Ω → ℝ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hIm : Measurable ITest) (hJm : Measurable JTest)
    (hI : HasLaw ITest (bernoulliMeasure (1 : ℝ) 0 ⟨1 / 2, by norm_num, by norm_num⟩) P)
    (hJ : HasLaw JTest (bernoulliMeasure (1 : ℝ) 0 ⟨q, hq0.le, hq1.le⟩) P)
    (hind : IndepFun ITest JTest P) :
    HasLaw ITest (bernoulliMeasure (1 : ℝ) 0 ⟨1 / 2, by norm_num, by norm_num⟩)
        (P[|{ω | JTest ω = 1}]) ∧
      ∀ᵐ ω ∂(P[|{ω | JTest ω = 1}]), JTest ω = 1 := by
  have hsJ : MeasurableSet {ω | JTest ω = 1} := hJm (measurableSet_singleton 1)
  have hmJ1 : P {ω | JTest ω = 1} = ENNReal.ofReal q := by
    have hm := hJ.measure_eq (measurableSet_singleton 1)
    change P {ω | JTest ω = 1} =
      bernoulliMeasure (1 : ℝ) 0 ⟨q, hq0.le, hq1.le⟩ {x | x = 1} at hm
    rw [hm, show ({x : ℝ | x = 1} : Set ℝ) = {1} from by ext x; simp,
      bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton 1) (by simp) (by simp),
      ENNReal.ofReal_eq_coe_nnreal hq0.le]
    rfl
  have hne0 : P {ω | JTest ω = 1} ≠ 0 := by
    rw [hmJ1]; exact (ENNReal.ofReal_pos.mpr hq0).ne'
  refine ⟨⟨hIm.aemeasurable, ?_⟩, ae_cond_mem hsJ⟩
  ext s hs
  rw [Measure.map_apply hIm hs, cond_apply hsJ]
  have hind' := (indepFun_iff_measure_inter_preimage_eq_mul.mp hind.symm)
    {1} s (measurableSet_singleton 1) hs
  have hset : {ω | JTest ω = 1} = JTest ⁻¹' {1} := rfl
  have hne0' : P (JTest ⁻¹' {1}) ≠ 0 := hne0
  have hnetop : P (JTest ⁻¹' {1}) ≠ ∞ := measure_ne_top P _
  have hmapI := congrArg (fun μ : Measure ℝ ↦ μ s) hI.map_eq
  rw [Measure.map_apply hIm hs] at hmapI
  calc
    (P {ω | JTest ω = 1})⁻¹ * P ({ω | JTest ω = 1} ∩ ITest ⁻¹' s)
        = (P (JTest ⁻¹' {1}))⁻¹ * P (JTest ⁻¹' {1} ∩ ITest ⁻¹' s) := by rw [hset]
    _ = (P (JTest ⁻¹' {1}))⁻¹ * (P (JTest ⁻¹' {1}) * P (ITest ⁻¹' s)) := by rw [hind']
    _ = (P (JTest ⁻¹' {1}))⁻¹ * P (JTest ⁻¹' {1}) * P (ITest ⁻¹' s) := by rw [mul_assoc]
    _ = 1 * P (ITest ⁻¹' s) := by rw [ENNReal.inv_mul_cancel hne0' hnetop]
    _ = P (ITest ⁻¹' s) := one_mul _
    _ = _ := hmapI

/-- Exact equivalence between the conditional rare-subgroup half squared error under
`P[|{ω | JTest ω = 1}]` and `rareExcessRiskFormula` (`main.tex:2206-2213`). -/
theorem rareExcessRisk_eq_formula {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {ITest JTest : Ω → ℝ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hIm : Measurable ITest) (hJm : Measurable JTest)
    (hI : HasLaw ITest (bernoulliMeasure (1 : ℝ) 0 ⟨1 / 2, by norm_num, by norm_num⟩) P)
    (hJ : HasLaw JTest (bernoulliMeasure (1 : ℝ) 0 ⟨q, hq0.le, hq1.le⟩) P)
    (hind : IndepFun ITest JTest P) (a bC bR βStarC βStarR : ℝ) :
    (1 / 2 : ℝ) * ∫ ω,
        (centeredAffinePredictor a bC bR (ITest ω) (JTest ω) q -
          centeredAffinePredictor 0 βStarC βStarR (ITest ω) (JTest ω) q) ^ 2
        ∂(P[|{ω | JTest ω = 1}]) =
      rareExcessRiskFormula a bC bR βStarC βStarR q := by
  obtain ⟨hILaw, hJae⟩ := hasLaw_cond_JTest_eq_one P hq0 hq1 hIm hJm hI hJ hind
  let φ : ℝ → ℝ := fun x ↦
    ((bC - βStarC) * (x - 1 / 2) + (a + (1 - q) * (bR - βStarR))) ^ 2
  have hae : (fun ω ↦
      (centeredAffinePredictor a bC bR (ITest ω) (JTest ω) q -
        centeredAffinePredictor 0 βStarC βStarR (ITest ω) (JTest ω) q) ^ 2) =ᵐ[
      P[|{ω | JTest ω = 1}]] fun ω ↦ φ (ITest ω) := by
    filter_upwards [hJae] with ω hω
    simp only [centeredAffinePredictor_def, φ, hω]
    ring
  have hcomp := hILaw.integral_comp (by fun_prop : Measurable φ).aestronglyMeasurable
  dsimp [Function.comp_def] at hcomp
  rw [integral_congr_ae hae, hcomp, integral_bernoulliMeasure]
  simp only [smul_eq_mul, φ, rareExcessRiskFormula_def]
  norm_num
  ring

/-- Specialization of `rareExcessRisk_eq_formula` to `IsFreshBinarySGD`. -/
theorem rareExcessRisk_eq_formula_of_isFreshBinarySGD {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {I J ε : ℕ → Ω → ℝ} {ITest JTest : Ω → ℝ}
    {q σSq : ℝ} (h : IsFreshBinarySGD P I J ε ITest JTest q σSq)
    (a bC bR βStarC βStarR : ℝ) :
    (1 / 2 : ℝ) * ∫ ω,
        (centeredAffinePredictor a bC bR (ITest ω) (JTest ω) q -
          centeredAffinePredictor 0 βStarC βStarR (ITest ω) (JTest ω) q) ^ 2
        ∂(P[|{ω | JTest ω = 1}]) =
      rareExcessRiskFormula a bC bR βStarC βStarR q :=
  rareExcessRisk_eq_formula P h.hq_pos (by linarith [h.hq_lt]) h.measurable_ITest
    h.measurable_JTest h.hasLaw_ITest h.hasLaw_JTest h.indep_test a bC bR βStarC βStarR

/-- Error-coordinate decomposition `r_R = e_C² / 8 + e_R² / 2` (`main.tex:2349`). -/
theorem rareExcessRiskFormula_eq_err_sq (a bC bR βStarC βStarR q : ℝ) :
    let eC := bC - βStarC
    let eR := a + (1 - q) * (bR - βStarR)
    rareExcessRiskFormula a bC bR βStarC βStarR q = eC ^ 2 / 8 + eR ^ 2 / 2 := by
  rfl

/-- Four-term decomposition separating common, intercept, rare, and cross contributions
(`main.tex:2378-2381`): `r_R = e_C² / 8 + a² / 2 + d² / 2 + a d` with
`d = (1 - q)(b_R - β_R*)`. -/
theorem rareExcessRiskFormula_four_term_decomp (a bC bR βStarC βStarR q : ℝ) :
    let eC := bC - βStarC
    let d := (1 - q) * (bR - βStarR)
    rareExcessRiskFormula a bC bR βStarC βStarR q =
      eC ^ 2 / 8 + a ^ 2 / 2 + d ^ 2 / 2 + a * d := by
  intro eC d
  rw [rareExcessRiskFormula_def]
  change eC ^ 2 / 8 + (a + d) ^ 2 / 2 = eC ^ 2 / 8 + a ^ 2 / 2 + d ^ 2 / 2 + a * d
  ring

end FourCellRareRisk

end Papers.arxiv_2610_16845
