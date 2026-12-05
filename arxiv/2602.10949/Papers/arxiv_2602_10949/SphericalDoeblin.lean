module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin Kogler, Tassilo Schwarz, Samuel
   Kittle, "Optimal Initialization in Depth: Lyapunov Initialization and Limit Theorems for Deep
   Leaky ReLU Networks", arXiv:2602.10949 (v2), https://arxiv.org/abs/2602.10949v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomWalk.AdditiveCocycle
public import Papers.arxiv_2602_10949.Defs
public import Papers.arxiv_2602_10949.Moments
public import Papers.arxiv_2602_10949.SphericalStationary

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Papers.arxiv_2602_10949.SphericalDoeblinHelpers
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Multi-Step Spherical Doeblin Minorization and CLT Variance Positivity

Multi-step Doeblin minorization, unique spherical stationarity, and uniform exponential
total-variation convergence for generalized Leaky ReLU random walks on `RaySpace d` (`d ≥ 1`)
under entrywise (`EntryDensityAssumptions`) and scaled-orthogonal
(`OrthogonalDensityAssumptions`) density assumptions
for Constantin Kogler, Tassilo Schwarz, and Samuel Kittle, *Optimal Initialization in Depth:
Lyapunov Initialization and Limit Theorems for Deep Leaky ReLU Networks* (`arXiv:2602.10949v2`),
formalized under standard Lean axioms.

- **Main declarations**: `exists_doeblinMinorized_leakyActionMeasure_of_entryDensity`,
  `exists_doeblinMinorized_leakyActionMeasure_of_orthogonalDensity`,
  `existsUnique_stationary_and_exp_tvDist_of_entryDensity`,
  `existsUnique_stationary_and_exp_tvDist_of_orthogonalDensity`,
  `hasUniqueActionStationaryProb_leakyActionMeasure_of_entryDensity`,
  `hasUniqueActionStationaryProb_of_entryDensity`,
  `hasUniqueActionStationaryProb_leakyActionMeasure_of_orthogonalDensity`,
  `hasUniqueActionStationaryProb_of_orthogonalDensity`,
  `exists_pos_sphere_mem_support_of_orthogonalDensity`.
- **Source correspondence (`arXiv:2602.10949v2`)**: `\label{UniquenessofStationaryMeasure}`
  (`LLNandCLTProof.tex:298-304`).
-/

public section
noncomputable section
namespace Papers.arxiv_2602_10949
open MeasureTheory ProbabilityTheory Topology Set Filter TauCeti TauCeti.Probability
open scoped ENNReal NNReal Matrix MatrixGroups RealInnerProductSpace
  Papers.arxiv_2602_10949

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "Mat[" d "]" => Matrix (Fin d) (Fin d) ℝ
local notation "GLMat[" d "]" => Matrix.GeneralLinearGroup (Fin d) ℝ
local notation "Orth[" d "]" => Matrix.orthogonalGroup (Fin d) ℝ
local notation "USphere[" d "]" => Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

/-! ### 1. Sphere Geometry, `phiSphere` Dynamics, and Uniform Chains -/

private def eZero (d : ℕ) [NeZero d] : USphere[d] :=
  ⟨EuclideanSpace.single (0 : Fin d) 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩

private def vPlusRaw (d : ℕ) : Euc[d] :=
  WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))

private lemma vPlusRaw_ne_zero (d : ℕ) [NeZero d] : vPlusRaw d ≠ 0 := fun h ↦
  one_ne_zero (congrArg (fun v : Euc[d] ↦ v.ofLp ⟨0, NeZero.pos d⟩) h)

private def vPlus (d : ℕ) [NeZero d] : USphere[d] :=
  normalizeSphere (vPlusRaw d) (vPlusRaw_ne_zero d)

private lemma vPlus_ofLp_pos {d : ℕ} [NeZero d] (i : Fin d) : 0 < (vPlus d).1.ofLp i := by
  have hpos : 0 < ‖vPlusRaw d‖ := norm_pos_iff.mpr (vPlusRaw_ne_zero d)
  change 0 < (‖vPlusRaw d‖⁻¹ • vPlusRaw d).ofLp i
  simp only [PiLp.smul_apply, smul_eq_mul, vPlusRaw, mul_one, inv_pos]
  exact hpos

private lemma inner_vPlus_eq_sum {d : ℕ} [NeZero d] (u : Euc[d]) :
    ⟪u, (vPlus d).1⟫ = ‖vPlusRaw d‖⁻¹ * ∑ i : Fin d, u.ofLp i := by
  change ⟪u, ‖vPlusRaw d‖⁻¹ • vPlusRaw d⟫ = _
  rw [inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct]
  simp [vPlusRaw, dotProduct, mul_comm]

private def vOrthRaw (d : ℕ) (hd : 2 ≤ d) : Euc[d] :=
  EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) - EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ)

private lemma vOrthRaw_ne_zero (d : ℕ) (hd : 2 ≤ d) : vOrthRaw d hd ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : Euc[d] ↦ v.ofLp ⟨0, by omega⟩) h
  have hne : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  simp [vOrthRaw, hne] at h0

private def vOrth (d : ℕ) (hd : 2 ≤ d) : USphere[d] :=
  normalizeSphere (vOrthRaw d hd) (vOrthRaw_ne_zero d hd)

private lemma inner_vOrth_vPlus {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    ⟪(vOrth d hd).1, (vPlus d).1⟫ = 0 := by
  rw [inner_vPlus_eq_sum]
  suffices h : ∑ i : Fin d, (vOrth d hd).1.ofLp i = 0 by rw [h, mul_zero]
  change ∑ i : Fin d, (‖vOrthRaw d hd‖⁻¹ • vOrthRaw d hd).ofLp i = 0
  simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  suffices h0 : ∑ i : Fin d, (vOrthRaw d hd).ofLp i = 0 by rw [h0, mul_zero]
  simp [vOrthRaw, Finset.sum_sub_distrib]

private lemma uniformSphereMeasure_ball_eq {d : ℕ} [NeZero d] (x : USphere[d]) (ρ : ℝ) :
    uniformSphereMeasure Euc[d] (Metric.ball x ρ) =
      uniformSphereMeasure Euc[d] (Metric.ball (eZero d) ρ) := by
  obtain ⟨P, hPx⟩ := exists_orth_smul_eq (eZero d) x
  let U := orthToLinearIsometryEquiv P
  let g : USphere[d] → USphere[d] := Subtype.map U fun v hv ↦ by
    simpa only [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map] using hv
  have hg_eq (y : USphere[d]) : U • y = g y :=
    Subtype.ext (LinearIsometryEquiv.coe_smul_unitSphere U y)
  have hg_meas : Measurable g := U.continuous.measurable.subtype_map _
  have hpre : g ⁻¹' Metric.ball x ρ = Metric.ball (eZero d) ρ := by
    ext y
    rw [mem_preimage, Metric.mem_ball, Metric.mem_ball, ← hPx, hg_eq, Subtype.dist_eq,
      Subtype.dist_eq, show (g y).1 = U y.1 from rfl,
      show (g (eZero d)).1 = U (eZero d).1 from rfl, U.dist_map]
  conv_lhs => rw [← LinearIsometryEquiv.map_uniformSphereMeasure U]
  have hmap : Measure.map (Subtype.map ⇑U (fun v hv ↦ by
      simpa only [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map] using hv))
      (uniformSphereMeasure Euc[d]) =
      Measure.map g (uniformSphereMeasure Euc[d]) := rfl
  rw [hmap, Measure.map_apply hg_meas measurableSet_ball, hpre]

private lemma uniformSphereMeasure_ball_pos {d : ℕ} [NeZero d] (x : USphere[d]) {ρ : ℝ}
    (hρ : 0 < ρ) : 0 < uniformSphereMeasure Euc[d] (Metric.ball x ρ) := by
  have _ : Nontrivial Euc[d] := ⟨0, vPlusRaw d, (vPlusRaw_ne_zero d).symm⟩
  rw [uniformSphereMeasure_ball_eq x ρ]
  by_contra h0
  have hzero : uniformSphereMeasure Euc[d] (Metric.ball (eZero d) ρ) = 0 :=
    nonpos_iff_eq_zero.mp (not_lt.mp h0)
  have hcover : (univ : Set USphere[d]) ⊆ ⋃ y : USphere[d], Metric.ball y ρ :=
    fun y _ ↦ mem_iUnion.mpr ⟨y, Metric.mem_ball_self hρ⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun y : USphere[d] ↦ Metric.ball y ρ) (fun _ ↦ Metric.isOpen_ball) hcover
  have hle : (1 : ℝ≥0∞) ≤ 0 := calc
    (1 : ℝ≥0∞) = uniformSphereMeasure Euc[d] univ := measure_univ.symm
    _ ≤ uniformSphereMeasure Euc[d] (⋃ y ∈ t, Metric.ball y ρ) := measure_mono ht
    _ ≤ ∑ y ∈ t, uniformSphereMeasure Euc[d] (Metric.ball y ρ) := measure_biUnion_finset_le _ _
    _ = ∑ _ ∈ t, uniformSphereMeasure Euc[d] (Metric.ball (eZero d) ρ) :=
        Finset.sum_congr rfl fun y _ ↦ uniformSphereMeasure_ball_eq y ρ
    _ = 0 := by simp [hzero]
  exact one_ne_zero (le_antisymm hle (zero_le : (0 : ℝ≥0∞) ≤ 1))

private lemma genLeakyReLU_of_nonneg (α₁ α₂ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    genLeakyReLU α₁ α₂ t = max α₁ α₂ * t := by
  rw [genLeakyReLU_apply, max_mul_of_nonneg _ _ ht]

private lemma genLeakyReLU_of_nonpos (α₁ α₂ : ℝ) {t : ℝ} (ht : t ≤ 0) :
    genLeakyReLU α₁ α₂ t = min α₁ α₂ * t := by
  rw [genLeakyReLU_apply]
  rcases le_total α₁ α₂ with h | h
  · rw [min_eq_left h, max_eq_left (mul_le_mul_of_nonpos_right h ht)]
  · rw [min_eq_right h, max_eq_right (mul_le_mul_of_nonpos_right h ht)]

private lemma phiSphere_eq_self_of_nonneg {d : ℕ} {α₁ α₂ : ℝ} (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0)
    (hM : 0 < max α₁ α₂) {u : USphere[d]} (hu : ∀ i : Fin d, 0 ≤ u.1.ofLp i) :
    phiSphere α₁ α₂ h₁ h₂ u = u := by
  have hact : applyActivation (genLeakyReLU α₁ α₂) u.1 = max α₁ α₂ • u.1 := by
    ext i
    rw [applyActivation_ofLp, genLeakyReLU_of_nonneg α₁ α₂ (hu i), PiLp.smul_apply, smul_eq_mul]
  have hu0 : (u : Euc[d]) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_eq_of_mem_sphere u]; exact one_ne_zero)
  rw [phiSphere_def]
  simp_rw [hact]
  rw [normalizeSphere_smul_of_pos hM u.1 hu0, normalizeSphere_coe_sphere u]

private lemma phiSphere_nonneg_of_opp_sign {d : ℕ} {α₁ α₂ : ℝ} (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0)
    (hm : min α₁ α₂ < 0) (hM : 0 < max α₁ α₂) (u : USphere[d]) (i : Fin d) :
    0 ≤ (phiSphere α₁ α₂ h₁ h₂ u).1.ofLp i := by
  rw [phiSphere_def, coe_normalizeSphere, PiLp.smul_apply, smul_eq_mul, applyActivation_ofLp]
  refine mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) ?_
  rcases le_total 0 (u.1.ofLp i) with h | h
  · rw [genLeakyReLU_of_nonneg α₁ α₂ h]; exact mul_nonneg hM.le h
  · rw [genLeakyReLU_of_nonpos α₁ α₂ h]; exact mul_nonneg_of_nonpos_of_nonpos hm.le h

private lemma phiSphere_involutive_of_neg {d : ℕ} {α₁ α₂ : ℝ} (h₁ : α₁ < 0) (h₂ : α₂ < 0)
    (u : USphere[d]) :
    phiSphere α₁ α₂ h₁.ne h₂.ne (phiSphere α₁ α₂ h₁.ne h₂.ne u) = u := by
  have hu0 : (u : Euc[d]) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_eq_of_mem_sphere u]; exact one_ne_zero)
  have hv0 : applyActivation (genLeakyReLU α₁ α₂) u.1 ≠ 0 :=
    (applyActivation_ne_zero_iff h₁.ne h₂.ne u.1).mpr hu0
  have hnorm_pos : 0 < ‖applyActivation (genLeakyReLU α₁ α₂) u.1‖ := norm_pos_iff.mpr hv0
  have hM : max α₁ α₂ < 0 := max_lt h₁ h₂
  have hm : min α₁ α₂ < 0 := (min_le_left α₁ α₂).trans_lt h₁
  have hcomp : applyActivation (genLeakyReLU α₁ α₂)
      (applyActivation (genLeakyReLU α₁ α₂) u.1) = (min α₁ α₂ * max α₁ α₂) • u.1 := by
    ext i
    simp only [applyActivation_ofLp, PiLp.smul_apply, smul_eq_mul]
    rcases le_total 0 (u.1.ofLp i) with h | h
    · rw [genLeakyReLU_of_nonneg α₁ α₂ h,
        genLeakyReLU_of_nonpos α₁ α₂ (mul_nonpos_of_nonpos_of_nonneg hM.le h), mul_assoc]
    · rw [genLeakyReLU_of_nonpos α₁ α₂ h,
        genLeakyReLU_of_nonneg α₁ α₂ (mul_nonneg_of_nonpos_of_nonpos hm.le h), ← mul_assoc,
        mul_comm (max α₁ α₂)]
  have hact2 : applyActivation (genLeakyReLU α₁ α₂) (phiSphere α₁ α₂ h₁.ne h₂.ne u).1 =
      (‖applyActivation (genLeakyReLU α₁ α₂) u.1‖⁻¹ * (min α₁ α₂ * max α₁ α₂)) • u.1 := by
    rw [phiSphere_def, coe_normalizeSphere,
      applyActivation_genLeakyReLU_smul_of_pos α₁ α₂ (inv_pos.mpr hnorm_pos), hcomp, smul_smul]
  have hsc : 0 < ‖applyActivation (genLeakyReLU α₁ α₂) u.1‖⁻¹ * (min α₁ α₂ * max α₁ α₂) :=
    mul_pos (inv_pos.mpr hnorm_pos) (mul_pos_of_neg_of_neg hm hM)
  rw [phiSphere_def]
  simp_rw [hact2]
  rw [normalizeSphere_smul_of_pos hsc u.1 hu0, normalizeSphere_coe_sphere u]

private lemma inner_vPlus_le_phiSphere_of_pos {d : ℕ} [NeZero d] {α₁ α₂ : ℝ} (h₁ : 0 < α₁)
    (h₂ : 0 < α₂) (u : USphere[d]) :
    ⟪u.1, (vPlus d).1⟫ ≤ ⟪(phiSphere α₁ α₂ h₁.ne' h₂.ne' u).1, (vPlus d).1⟫ := by
  let M : ℝ := max α₁ α₂
  let m : ℝ := min α₁ α₂
  have hM : 0 < M := lt_max_of_lt_left h₁
  have hm : 0 < m := lt_min h₁ h₂
  have hmM : m ≤ M := min_le_max
  let t : ℝ := m / M
  have ht0 : 0 < t := div_pos hm hM
  have ht1 : t ≤ 1 := (div_le_one hM).mpr hmM
  let w : Euc[d] := WithLp.toLp 2 fun i ↦ max (u.1.ofLp i) 0 - t * max (-u.1.ofLp i) 0
  have hact : applyActivation (genLeakyReLU α₁ α₂) u.1 = M • w := by
    ext i
    simp only [applyActivation_ofLp, PiLp.smul_apply, smul_eq_mul, w]
    rcases le_total 0 (u.1.ofLp i) with h | h
    · rw [genLeakyReLU_of_nonneg α₁ α₂ h, max_eq_left h,
        show max (-(u.1.ofLp i)) 0 = 0 from max_eq_right (by linarith), mul_zero, sub_zero]
    · rw [genLeakyReLU_of_nonpos α₁ α₂ h,
        show max (u.1.ofLp i) 0 = 0 from max_eq_right h,
        show max (-(u.1.ofLp i)) 0 = -(u.1.ofLp i) from max_eq_left (by linarith), zero_sub]
      dsimp [m, t]; field_simp [hM.ne']
  have hw0 : w ≠ 0 := fun hw ↦ by
    have hact0 : applyActivation (genLeakyReLU α₁ α₂) u.1 = 0 := by rw [hact, hw, smul_zero]
    have hu0 : u.1 = 0 :=
      not_ne_iff.mp (mt (applyActivation_ne_zero_iff h₁.ne' h₂.ne' u.1).mpr (not_not.mpr hact0))
    have hn := norm_eq_of_mem_sphere u; rw [hu0, norm_zero] at hn; exact zero_ne_one hn
  have hphi_eq : (phiSphere α₁ α₂ h₁.ne' h₂.ne' u).1 = ‖w‖⁻¹ • w := by
    have h1 : phiSphere α₁ α₂ h₁.ne' h₂.ne' u = normalizeSphere w hw0 := by
      rw [phiSphere_def]; simp_rw [hact]; exact normalizeSphere_smul_of_pos hM w hw0
    rw [h1, coe_normalizeSphere]
  let a : ℝ := ∑ i : Fin d, max (u.1.ofLp i) 0
  let b : ℝ := ∑ i : Fin d, max (-u.1.ofLp i) 0
  let P : ℝ := ∑ i : Fin d, (max (u.1.ofLp i) 0) ^ 2
  let Q : ℝ := ∑ i : Fin d, (max (-u.1.ofLp i) 0) ^ 2
  have ha0 : 0 ≤ a := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum_u : ∑ i : Fin d, u.1.ofLp i = a - b := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases le_total 0 (u.1.ofLp i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]
  have hsum_w : ∑ i : Fin d, w.ofLp i = a - t * b := by
    simp only [w, Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl
  have hPQ : P + Q = 1 := by
    have h1 : P + Q = ∑ i : Fin d, (u.1.ofLp i) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases le_total 0 (u.1.ofLp i) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    have hsq : ‖u.1‖ ^ 2 = ∑ i : Fin d, (u.1.ofLp i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    rw [h1, ← hsq, norm_eq_of_mem_sphere u, one_pow]
  have hw_sq : ‖w‖ ^ 2 = P + t ^ 2 * Q := by
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs, w]
    rcases le_total 0 (u.1.ofLp i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  rw [inner_vPlus_eq_sum, hphi_eq, inner_smul_left, inner_vPlus_eq_sum, hsum_u, hsum_w]
  simp only [conj_trivial]
  have hC : 0 < ‖vPlusRaw d‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (vPlusRaw_ne_zero d))
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  rw [inv_mul_eq_div, le_div_iff₀ hw_pos]
  rcases le_total 0 (a - t * b) with hat | hat
  · rcases le_total (a - b) 0 with hab | hab
    · exact (mul_nonpos_of_nonpos_of_nonneg hab hw_pos.le).trans hat
    · refine le_of_sq_le_sq ?_ hat
      rw [mul_pow, hw_sq]
      have hid : (a - t * b) ^ 2 * (P + Q) - (a - b) ^ 2 * (P + t ^ 2 * Q) =
          (1 - t) * (P * b * (2 * a - (1 + t) * b) + Q * a * ((1 + t) * a - 2 * t * b)) := by ring
      have h1 : 0 ≤ P * b * (2 * a - (1 + t) * b) :=
        mul_nonneg (mul_nonneg hP0 hb0) (by nlinarith)
      have h2 : 0 ≤ Q * a * ((1 + t) * a - 2 * t * b) :=
        mul_nonneg (mul_nonneg hQ0 ha0) (by nlinarith)
      have hdiff : 0 ≤ (a - t * b) ^ 2 * (P + Q) - (a - b) ^ 2 * (P + t ^ 2 * Q) := by
        rw [hid]; exact mul_nonneg (by linarith) (add_nonneg h1 h2)
      rw [hPQ, mul_one] at hdiff; linarith
  · have hba : 0 ≤ b - a := by nlinarith
    have hsq : (t * b - a) ^ 2 ≤ ((b - a) * ‖w‖) ^ 2 := by
      rw [mul_pow, hw_sq]
      have hid : (b - a) ^ 2 * (P + t ^ 2 * Q) - (t * b - a) ^ 2 * (P + Q) =
          (1 - t) * (P * b * ((1 + t) * b - 2 * a) + Q * a * (2 * t * b - (1 + t) * a)) := by ring
      have h1 : 0 ≤ P * b * ((1 + t) * b - 2 * a) :=
        mul_nonneg (mul_nonneg hP0 hb0) (by nlinarith)
      have h2 : 0 ≤ Q * a * (2 * t * b - (1 + t) * a) :=
        mul_nonneg (mul_nonneg hQ0 ha0) (by nlinarith)
      have hdiff : 0 ≤ (b - a) ^ 2 * (P + t ^ 2 * Q) - (t * b - a) ^ 2 * (P + Q) := by
        rw [hid]; exact mul_nonneg (by linarith) (add_nonneg h1 h2)
      rw [hPQ, mul_one] at hdiff; linarith
    have hle := le_of_sq_le_sq hsq (mul_nonneg hba hw_pos.le)
    linarith

private lemma one_sub_cos_le_sq_div_two (θ : ℝ) : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
  have h1 : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have h2 := Real.cos_two_mul (θ / 2)
    have h3 := Real.sin_sq_add_cos_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h2
    linarith
  have hsin : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs) 2
  linarith

private lemma one_sub_cos_pos_of_pos_of_le_half {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1 / 2) :
    0 < 1 - Real.cos θ := by
  have hcos : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have h2 := Real.cos_two_mul (θ / 2)
    have h3 := Real.sin_sq_add_cos_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h2
    linarith
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hsin : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [hcos]; positivity

private def stepToward {d : ℕ} [NeZero d] (hd : 2 ≤ d) (θ₀ : ℝ) (w : USphere[d]) :
    USphere[d] :=
  if dist w (vPlus d) ≤ θ₀ then vPlus d
  else
    let c : ℝ := ⟪w.1, (vPlus d).1⟫
    let rem : Euc[d] := w.1 - c • (vPlus d).1
    let s : ℝ := ‖rem‖
    let q : USphere[d] := if h : rem ≠ 0 then normalizeSphere rem h else vOrth d hd
    ⟨(c * Real.cos θ₀ + s * Real.sin θ₀) • (vPlus d).1 +
        (s * Real.cos θ₀ - c * Real.sin θ₀) • q.1, by
      rw [mem_sphere_zero_iff_norm]
      have hq_orth : ⟪q.1, (vPlus d).1⟫ = 0 := by
        dsimp only [q]
        split_ifs with h
        · rw [coe_normalizeSphere, inner_smul_left]
          have hrem : ⟪rem, (vPlus d).1⟫ = 0 := by
            dsimp only [rem, c]
            rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq,
              norm_eq_of_mem_sphere (vPlus d)]
            simp
          rw [hrem, mul_zero]
        · exact inner_vOrth_vPlus hd
      have hcs : c ^ 2 + s ^ 2 = 1 := by
        have hrem_sq : ‖rem‖ ^ 2 = ‖w.1‖ ^ 2 - c ^ 2 := by
          dsimp only [rem, c]
          rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere (vPlus d),
            mul_one, inner_smul_right]
          simp [sq_abs]; ring
        have : s ^ 2 = 1 - c ^ 2 := by
          rw [show s = ‖rem‖ from rfl, hrem_sq, norm_eq_of_mem_sphere w, one_pow]
        linarith
      have hq_orth' : ⟪(vPlus d).1, q.1⟫ = 0 := by rw [real_inner_comm]; exact hq_orth
      have hnorm_sq : ‖(c * Real.cos θ₀ + s * Real.sin θ₀) • (vPlus d).1 +
          (s * Real.cos θ₀ - c * Real.sin θ₀) • q.1‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          norm_eq_of_mem_sphere (vPlus d), norm_eq_of_mem_sphere q, mul_one, mul_one,
          inner_smul_left, inner_smul_right, hq_orth']
        simp only [conj_trivial, mul_zero, add_zero, sq_abs]
        have hsc := Real.sin_sq_add_cos_sq θ₀
        calc (c * Real.cos θ₀ + s * Real.sin θ₀) ^ 2 + (s * Real.cos θ₀ - c * Real.sin θ₀) ^ 2
            = (c ^ 2 + s ^ 2) * (Real.sin θ₀ ^ 2 + Real.cos θ₀ ^ 2) := by ring
          _ = 1 := by rw [hcs, hsc, mul_one]
      nlinarith [norm_nonneg ((c * Real.cos θ₀ + s * Real.sin θ₀) • (vPlus d).1 +
          (s * Real.cos θ₀ - c * Real.sin θ₀) • q.1)]⟩

private lemma dist_stepToward_le {d : ℕ} [NeZero d] (hd : 2 ≤ d) {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    (w : USphere[d]) :
    dist (stepToward hd θ₀ w) w ≤ θ₀ := by
  unfold stepToward
  split_ifs with hclose
  · rwa [dist_comm]
  · set c : ℝ := ⟪w.1, (vPlus d).1⟫
    set rem : Euc[d] := w.1 - c • (vPlus d).1
    set s : ℝ := ‖rem‖
    set q : USphere[d] := if h : rem ≠ 0 then normalizeSphere rem h else vOrth d hd
    have hw_eq : w.1 = c • (vPlus d).1 + s • q.1 := by
      dsimp only [q]
      split_ifs with h
      · rw [coe_normalizeSphere, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h), one_smul]
        simp [rem]
      · push Not at h
        have hs0 : s = 0 := by simp [s, h]
        rw [hs0, zero_smul, add_zero]
        exact (sub_eq_zero.mp h)
    have hq_orth : ⟪q.1, (vPlus d).1⟫ = 0 := by
      dsimp only [q]
      split_ifs with h
      · rw [coe_normalizeSphere, inner_smul_left]
        have hrem : ⟪rem, (vPlus d).1⟫ = 0 := by
          dsimp only [rem, c]
          rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq,
            norm_eq_of_mem_sphere (vPlus d)]
          simp
        rw [hrem, mul_zero]
      · exact inner_vOrth_vPlus hd
    have hq_orth' : ⟪(vPlus d).1, q.1⟫ = 0 := by rw [real_inner_comm]; exact hq_orth
    have hcs : c ^ 2 + s ^ 2 = 1 := by
      have h1 : ‖w.1‖ ^ 2 = c ^ 2 + s ^ 2 := by
        conv_lhs => rw [hw_eq]
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          norm_eq_of_mem_sphere (vPlus d), norm_eq_of_mem_sphere q, mul_one, mul_one,
          inner_smul_left, inner_smul_right, hq_orth']
        simp [sq_abs]
      rw [← h1, norm_eq_of_mem_sphere w, one_pow]
    change ‖((c * Real.cos θ₀ + s * Real.sin θ₀) • (vPlus d).1 +
        (s * Real.cos θ₀ - c * Real.sin θ₀) • q.1) - w.1‖ ≤ θ₀
    have hdiff : ((c * Real.cos θ₀ + s * Real.sin θ₀) • (vPlus d).1 +
        (s * Real.cos θ₀ - c * Real.sin θ₀) • q.1) - w.1 =
        (c * (Real.cos θ₀ - 1) + s * Real.sin θ₀) • (vPlus d).1 +
          (s * (Real.cos θ₀ - 1) - c * Real.sin θ₀) • q.1 := by
      conv_lhs => rw [hw_eq]
      module
    rw [hdiff]
    have hsq : ‖(c * (Real.cos θ₀ - 1) + s * Real.sin θ₀) • (vPlus d).1 +
        (s * (Real.cos θ₀ - 1) - c * Real.sin θ₀) • q.1‖ ^ 2 ≤ θ₀ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        norm_eq_of_mem_sphere (vPlus d), norm_eq_of_mem_sphere q, mul_one, mul_one,
        inner_smul_left, inner_smul_right, hq_orth']
      simp only [conj_trivial, mul_zero, add_zero, sq_abs]
      have hsc := Real.sin_sq_add_cos_sq θ₀
      have hcalc : (c * (Real.cos θ₀ - 1) + s * Real.sin θ₀) ^ 2 +
          (s * (Real.cos θ₀ - 1) - c * Real.sin θ₀) ^ 2 = 2 * (1 - Real.cos θ₀) := by
        calc (c * (Real.cos θ₀ - 1) + s * Real.sin θ₀) ^ 2 +
              (s * (Real.cos θ₀ - 1) - c * Real.sin θ₀) ^ 2
            = (c ^ 2 + s ^ 2) * (Real.sin θ₀ ^ 2 + Real.cos θ₀ ^ 2 + 1 - 2 * Real.cos θ₀) := by
                ring
          _ = 2 * (1 - Real.cos θ₀) := by rw [hcs, hsc]; ring
      rw [hcalc]
      linarith [one_sub_cos_le_sq_div_two θ₀]
    nlinarith [norm_nonneg ((c * (Real.cos θ₀ - 1) + s * Real.sin θ₀) • (vPlus d).1 +
        (s * (Real.cos θ₀ - 1) - c * Real.sin θ₀) • q.1)]

private lemma stepToward_vPlus {d : ℕ} [NeZero d] (hd : 2 ≤ d) {θ₀ : ℝ} (hθ₀ : 0 < θ₀) :
    stepToward hd θ₀ (vPlus d) = vPlus d := by
  unfold stepToward
  simp [hθ₀.le]

private lemma stepToward_progress {d : ℕ} [NeZero d] (hd : 2 ≤ d) {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    (hθ₁ : θ₀ ≤ 1 / 2) (w : USphere[d]) :
    stepToward hd θ₀ w = vPlus d ∨
      ⟪w.1, (vPlus d).1⟫ + (1 - Real.cos θ₀) ≤ ⟪(stepToward hd θ₀ w).1, (vPlus d).1⟫ := by
  unfold stepToward
  split_ifs with hclose
  · exact Or.inl rfl
  · right
    push Not at hclose
    set c : ℝ := ⟪w.1, (vPlus d).1⟫
    set rem : Euc[d] := w.1 - c • (vPlus d).1
    set s : ℝ := ‖rem‖
    set q : USphere[d] := if h : rem ≠ 0 then normalizeSphere rem h else vOrth d hd
    have hq_orth : ⟪q.1, (vPlus d).1⟫ = 0 := by
      dsimp only [q]
      split_ifs with h
      · rw [coe_normalizeSphere, inner_smul_left]
        have hrem : ⟪rem, (vPlus d).1⟫ = 0 := by
          dsimp only [rem, c]
          rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq,
            norm_eq_of_mem_sphere (vPlus d)]
          simp
        rw [hrem, mul_zero]
      · exact inner_vOrth_vPlus hd
    have hcs : c ^ 2 + s ^ 2 = 1 := by
      have hrem_sq : ‖rem‖ ^ 2 = ‖w.1‖ ^ 2 - c ^ 2 := by
        dsimp only [rem, c]
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere (vPlus d),
          mul_one, inner_smul_right]
        simp [sq_abs]; ring
      have : s ^ 2 = 1 - c ^ 2 := by
        rw [show s = ‖rem‖ from rfl, hrem_sq, norm_eq_of_mem_sphere w, one_pow]
      linarith
    have hinner : ⟪(c * Real.cos θ₀ + s * Real.sin θ₀) • (vPlus d).1 +
        (s * Real.cos θ₀ - c * Real.sin θ₀) • q.1, (vPlus d).1⟫ =
        c * Real.cos θ₀ + s * Real.sin θ₀ := by
      rw [inner_add_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq,
        norm_eq_of_mem_sphere (vPlus d), hq_orth]
      simp
    change c + (1 - Real.cos θ₀) ≤ _
    rw [hinner]
    have hdist_sq : 2 * (1 - c) = dist w (vPlus d) ^ 2 := by
      change 2 * (1 - c) = ‖w.1 - (vPlus d).1‖ ^ 2
      rw [norm_sub_sq_real, norm_eq_of_mem_sphere w, norm_eq_of_mem_sphere (vPlus d)]
      ring
    have hc_le : c ≤ Real.cos θ₀ := by
      have h1 : θ₀ ^ 2 < dist w (vPlus d) ^ 2 := by nlinarith
      linarith [one_sub_cos_le_sq_div_two θ₀]
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have hsin_pos : 0 < Real.sin θ₀ := Real.sin_pos_of_pos_of_lt_pi hθ₀ (by linarith)
    have h1mc : 0 ≤ 1 - Real.cos θ₀ := (one_sub_cos_pos_of_pos_of_le_half hθ₀ hθ₁).le
    have hc1 : -1 ≤ c := by nlinarith [sq_nonneg s]
    have hs0 : 0 ≤ s := norm_nonneg rem
    have hsq : ((1 + c) * (1 - Real.cos θ₀)) ^ 2 ≤ (s * Real.sin θ₀) ^ 2 := by
      have hsc : Real.sin θ₀ ^ 2 = (1 - Real.cos θ₀) * (1 + Real.cos θ₀) := by
        linarith [Real.sin_sq_add_cos_sq θ₀]
      have hs_sq : s ^ 2 = (1 - c) * (1 + c) := by linarith
      rw [mul_pow, mul_pow, hs_sq, hsc]
      have hid : (1 - c) * (1 + c) * ((1 - Real.cos θ₀) * (1 + Real.cos θ₀)) -
          (1 + c) ^ 2 * (1 - Real.cos θ₀) ^ 2 =
          2 * (1 + c) * (1 - Real.cos θ₀) * (Real.cos θ₀ - c) := by ring
      have hpos_prod : 0 ≤ 2 * (1 + c) * (1 - Real.cos θ₀) * (Real.cos θ₀ - c) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) h1mc) (by linarith)
      linarith
    have hle := le_of_sq_le_sq hsq (mul_nonneg hs0 hsin_pos.le)
    linarith

private lemma exists_uniform_chain {d : ℕ} (hd : 2 ≤ d) {α₁ α₂ : ℝ} (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0)
    {r : ℝ} (hr : 0 < r) :
    have _ : NeZero d := ⟨by omega⟩
    ∃ k₀ : ℕ, ∀ x : USphere[d], ∃ p : ℕ → USphere[d],
      p 0 = x ∧ (∀ i < k₀, dist (p (i + 1)) (phiSphere α₁ α₂ h₁ h₂ (p i)) ≤ r / 4) ∧
      p k₀ = vPlus d := by
  have _ : NeZero d := ⟨by omega⟩
  let θ₀ : ℝ := min (r / 4) (1 / 2)
  have hθ₀ : 0 < θ₀ := lt_min (by linarith) (by norm_num)
  have hθ₁ : θ₀ ≤ 1 / 2 := min_le_right _ _
  have hθr : θ₀ ≤ r / 4 := min_le_left _ _
  have hgap : 0 < 1 - Real.cos θ₀ := one_sub_cos_pos_of_pos_of_le_half hθ₀ hθ₁
  by_cases hpos : 0 < α₁ ∧ 0 < α₂
  · let N : ℕ := Nat.ceil (2 / (1 - Real.cos θ₀)) + 1
    refine ⟨N, fun x ↦ ?_⟩
    let step : USphere[d] → USphere[d] := fun u ↦ stepToward hd θ₀ (phiSphere α₁ α₂ h₁ h₂ u)
    refine ⟨fun i ↦ step^[i] x, rfl, fun i _ ↦ ?_, ?_⟩
    · dsimp only; rw [Function.iterate_succ_apply']
      exact (dist_stepToward_le hd hθ₀ _).trans hθr
    · have hfix : step (vPlus d) = vPlus d := by
        dsimp only [step]
        rw [phiSphere_eq_self_of_nonneg h₁ h₂ (lt_max_of_lt_left hpos.1)
          (fun i ↦ (vPlus_ofLp_pos i).le), stepToward_vPlus hd hθ₀]
      have hprog : ∀ k : ℕ, step^[k] x = vPlus d ∨
          ⟪x.1, (vPlus d).1⟫ + (k : ℝ) * (1 - Real.cos θ₀) ≤
            ⟪(step^[k] x).1, (vPlus d).1⟫ := by
        intro k
        induction k with
        | zero => right; simp
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          rcases ih with h | h
          · left; rw [h, hfix]
          · rcases stepToward_progress hd hθ₀ hθ₁ (phiSphere α₁ α₂ h₁ h₂ (step^[k] x)) with
              h2 | h2
            · exact Or.inl h2
            · right
              have hphi := inner_vPlus_le_phiSphere_of_pos hpos.1 hpos.2 (step^[k] x)
              push_cast
              linarith
      rcases hprog N with h | h
      · exact h
      · exfalso
        have hlo : -1 ≤ ⟪x.1, (vPlus d).1⟫ := by
          have hcs := abs_real_inner_le_norm x.1 (vPlus d).1
          rw [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere (vPlus d), mul_one] at hcs
          linarith [(abs_le.mp hcs).1]
        have hhi : ⟪(step^[N] x).1, (vPlus d).1⟫ ≤ 1 := by
          have hcs := abs_real_inner_le_norm (step^[N] x).1 (vPlus d).1
          rw [norm_eq_of_mem_sphere _, norm_eq_of_mem_sphere (vPlus d), mul_one] at hcs
          exact (abs_le.mp hcs).2
        have hN : 2 / (1 - Real.cos θ₀) < (N : ℝ) := by
          have hceil : 2 / (1 - Real.cos θ₀) ≤ (Nat.ceil (2 / (1 - Real.cos θ₀)) : ℝ) :=
            Nat.le_ceil _
          dsimp only [N]; push_cast; linarith
        have hmul : 2 < (N : ℝ) * (1 - Real.cos θ₀) := (div_lt_iff₀ hgap).mp hN
        linarith
  · by_cases hneg : α₁ < 0 ∧ α₂ < 0
    · let N : ℕ := Nat.ceil (2 / (1 - Real.cos θ₀)) + 1
      refine ⟨2 * N, fun x ↦ ?_⟩
      let q : ℕ → USphere[d] := fun j ↦ (stepToward hd θ₀)^[j] x
      let p : ℕ → USphere[d] := fun i ↦ if i % 2 = 0 then q (i / 2) else
        phiSphere α₁ α₂ h₁ h₂ (q (i / 2))
      have hqN : q N = vPlus d := by
        have hprog : ∀ k : ℕ, q k = vPlus d ∨
            ⟪x.1, (vPlus d).1⟫ + (k : ℝ) * (1 - Real.cos θ₀) ≤ ⟪(q k).1, (vPlus d).1⟫ := by
          intro k
          induction k with
          | zero => right; simp [q]
          | succ k ih =>
            dsimp only [q] at ih ⊢
            rw [Function.iterate_succ_apply']
            rcases ih with h | h
            · left; rw [h, stepToward_vPlus hd hθ₀]
            · rcases stepToward_progress hd hθ₀ hθ₁ ((stepToward hd θ₀)^[k] x) with h2 | h2
              · exact Or.inl h2
              · right; push_cast; linarith
        rcases hprog N with h | h
        · exact h
        · exfalso
          have hlo : -1 ≤ ⟪x.1, (vPlus d).1⟫ := by
            have hcs := abs_real_inner_le_norm x.1 (vPlus d).1
            rw [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere (vPlus d), mul_one] at hcs
            linarith [(abs_le.mp hcs).1]
          have hhi : ⟪(q N).1, (vPlus d).1⟫ ≤ 1 := by
            have hcs := abs_real_inner_le_norm (q N).1 (vPlus d).1
            rw [norm_eq_of_mem_sphere _, norm_eq_of_mem_sphere (vPlus d), mul_one] at hcs
            exact (abs_le.mp hcs).2
          have hN : 2 / (1 - Real.cos θ₀) < (N : ℝ) := by
            have hceil := Nat.le_ceil (2 / (1 - Real.cos θ₀))
            dsimp only [N]; push_cast; linarith
          have hmul : 2 < (N : ℝ) * (1 - Real.cos θ₀) := (div_lt_iff₀ hgap).mp hN
          linarith
      refine ⟨p, by simp [p, q], fun i _ ↦ ?_, by simp [p, hqN]⟩
      by_cases heven : i % 2 = 0
      · have hodd : (i + 1) % 2 ≠ 0 := by omega
        have hdiv : (i + 1) / 2 = i / 2 := by omega
        simp only [p, heven, hodd, ↓reduceIte, hdiv, dist_self]
        linarith
      · have heven1 : (i + 1) % 2 = 0 := by omega
        have hdiv : (i + 1) / 2 = i / 2 + 1 := by omega
        simp only [p, heven, heven1, ↓reduceIte, hdiv]
        rw [phiSphere_involutive_of_neg hneg.1 hneg.2]
        dsimp only [q]
        rw [Function.iterate_succ_apply']
        exact (dist_stepToward_le hd hθ₀ _).trans hθr
    · have hm : min α₁ α₂ < 0 := by
        rcases lt_or_gt_of_ne h₁ with h1 | h1
        · exact (min_le_left _ _).trans_lt h1
        · rcases lt_or_gt_of_ne h₂ with h2 | h2
          · exact (min_le_right _ _).trans_lt h2
          · exact absurd ⟨h1, h2⟩ hpos
      have hM : 0 < max α₁ α₂ := by
        rcases lt_or_gt_of_ne h₁ with h1 | h1
        · rcases lt_or_gt_of_ne h₂ with h2 | h2
          · exact absurd ⟨h1, h2⟩ hneg
          · exact h2.trans_le (le_max_right _ _)
        · exact h1.trans_le (le_max_left _ _)
      let N : ℕ := Nat.ceil (32 / r) + 1
      have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
      refine ⟨N, fun x ↦ ?_⟩
      let w₁ : USphere[d] := phiSphere α₁ α₂ h₁ h₂ x
      have hw₁_nn : ∀ j : Fin d, 0 ≤ w₁.1.ofLp j := phiSphere_nonneg_of_opp_sign h₁ h₂ hm hM x
      have hseg_norm : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
          (1 / 2 : ℝ) ≤ ‖(1 - t) • w₁.1 + t • (vPlus d).1‖ := by
        intro t ht0 ht1
        have hinner : 0 ≤ ⟪w₁.1, (vPlus d).1⟫ := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (vPlus_ofLp_pos j).le (hw₁_nn j)
        have hsq : (1 / 2 : ℝ) ≤ ‖(1 - t) • w₁.1 + t • (vPlus d).1‖ ^ 2 := by
          rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
            Real.norm_of_nonneg ht0, norm_eq_of_mem_sphere w₁, norm_eq_of_mem_sphere (vPlus d),
            mul_one, mul_one, inner_smul_left, inner_smul_right]
          simp only [conj_trivial]
          have hcross : 0 ≤ (1 - t) * (t * ⟪w₁.1, (vPlus d).1⟫) :=
            mul_nonneg (by linarith) (mul_nonneg ht0 hinner)
          nlinarith [sq_nonneg (2 * t - 1)]
        nlinarith [norm_nonneg ((1 - t) • w₁.1 + t • (vPlus d).1)]
      let γ : ℝ → USphere[d] := fun t ↦
        if h : 0 ≤ t ∧ t ≤ 1 then
          normalizeSphere ((1 - t) • w₁.1 + t • (vPlus d).1)
            (norm_ne_zero_iff.mp (by linarith [hseg_norm t h.1 h.2]))
        else vPlus d
      have hγ_nn : ∀ t, 0 ≤ t → t ≤ 1 → ∀ j : Fin d, 0 ≤ (γ t).1.ofLp j := by
        intro t ht0 ht1 j
        dsimp only [γ]
        split_ifs with h_γ
        · rw [coe_normalizeSphere, PiLp.smul_apply, smul_eq_mul, PiLp.add_apply]
          exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
            (add_nonneg (mul_nonneg (by linarith) (hw₁_nn j))
              (mul_nonneg ht0 (vPlus_ofLp_pos j).le))
        · exact absurd ⟨ht0, ht1⟩ h_γ
      have hγ_dist : ∀ t₁ t₂, 0 ≤ t₁ → t₁ ≤ 1 → 0 ≤ t₂ → t₂ ≤ 1 →
          dist (γ t₁) (γ t₂) ≤ 8 * |t₁ - t₂| := by
        intro t₁ t₂ h10 h11 h20 h21
        dsimp only [γ]
        split_ifs with h_1 h_2
        · have h1 := dist_normalizeSphere_le
            (norm_ne_zero_iff.mp (by linarith [hseg_norm t₁ h10 h11]))
            (norm_ne_zero_iff.mp (by linarith [hseg_norm t₂ h20 h21]))
            (by norm_num : (0 : ℝ) < 1 / 2) (hseg_norm t₁ h10 h11)
          have hsub : ((1 - t₁) • w₁.1 + t₁ • (vPlus d).1) -
              ((1 - t₂) • w₁.1 + t₂ • (vPlus d).1) =
              (t₁ - t₂) • ((vPlus d).1 - w₁.1) := by module
          have hnorm_sub : ‖(vPlus d).1 - w₁.1‖ ≤ 2 := by
            calc ‖(vPlus d).1 - w₁.1‖ ≤ ‖(vPlus d).1‖ + ‖w₁.1‖ := norm_sub_le _ _
              _ = 2 := by rw [norm_eq_of_mem_sphere (vPlus d), norm_eq_of_mem_sphere w₁]; norm_num
          rw [hsub, norm_smul, Real.norm_eq_abs] at h1
          have h2 : 2 / (1 / 2 : ℝ) = 4 := by norm_num
          rw [h2] at h1
          nlinarith [abs_nonneg (t₁ - t₂)]
        · exact absurd ⟨h20, h21⟩ h_2
        · exact absurd ⟨h10, h11⟩ h_1
        · exact absurd ⟨h10, h11⟩ h_1
      let p : ℕ → USphere[d] := fun i ↦ if i = 0 then x else γ ((i : ℝ) / (N : ℝ))
      have h8N : 8 / (N : ℝ) ≤ r / 4 := by
        have hceil : 32 / r ≤ (N : ℝ) := by
          have hc := Nat.le_ceil (32 / r); dsimp only [N]; push_cast; linarith
        rw [div_le_div_iff₀ hN_pos (by norm_num : (0 : ℝ) < 4)]
        have := (div_le_iff₀ hr).mp hceil
        linarith
      refine ⟨p, rfl, fun i hi ↦ ?_, ?_⟩
      · have hi1_le : ((i + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 1 :=
          (div_le_one hN_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt hi)
        have hi1_nn : 0 ≤ ((i + 1 : ℕ) : ℝ) / (N : ℝ) := by positivity
        by_cases hi0 : i = 0
        · subst hi0
          simp only [p, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          have hγ0 : γ 0 = w₁ := by
            dsimp only [γ]
            split_ifs with h_γ
            · simp only [sub_zero, one_smul, zero_smul, add_zero]
              exact normalizeSphere_coe_sphere w₁
            · exact absurd ⟨le_rfl, zero_le_one⟩ h_γ
          rw [show phiSphere α₁ α₂ h₁ h₂ x = γ 0 from hγ0.symm]
          calc dist (γ (((0 + 1 : ℕ) : ℝ) / (N : ℝ))) (γ 0)
              ≤ 8 * |((0 + 1 : ℕ) : ℝ) / (N : ℝ) - 0| :=
                hγ_dist _ _ hi1_nn hi1_le le_rfl zero_le_one
            _ = 8 / (N : ℝ) := by
                simp only [zero_add, Nat.cast_one, sub_zero,
                  abs_of_pos (div_pos zero_lt_one hN_pos)]; ring
            _ ≤ r / 4 := h8N
        · have hi_le : (i : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hi.le)
          have hi_nn : 0 ≤ (i : ℝ) / (N : ℝ) := by positivity
          simp only [p, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hi0]
          rw [phiSphere_eq_self_of_nonneg h₁ h₂ hM (hγ_nn _ hi_nn hi_le)]
          calc dist (γ (((i + 1 : ℕ) : ℝ) / (N : ℝ))) (γ ((i : ℝ) / (N : ℝ)))
              ≤ 8 * |((i + 1 : ℕ) : ℝ) / (N : ℝ) - (i : ℝ) / (N : ℝ)| :=
                hγ_dist _ _ hi1_nn hi1_le hi_nn hi_le
            _ = 8 / (N : ℝ) := by
                have hdiff : ((i + 1 : ℕ) : ℝ) / (N : ℝ) - (i : ℝ) / (N : ℝ) =
                    1 / (N : ℝ) := by
                  push_cast; ring
                rw [hdiff, abs_of_pos (div_pos zero_lt_one hN_pos)]; ring
            _ ≤ r / 4 := h8N
      · have hN0 : N ≠ 0 := Nat.succ_ne_zero _
        simp only [p, hN0, ↓reduceIte, div_self hN_pos.ne']
        dsimp only [γ]
        split_ifs with h_γ
        · simp only [sub_self, zero_smul, one_smul, zero_add]
          exact normalizeSphere_coe_sphere (vPlus d)
        · exact absurd ⟨zero_le_one, le_rfl⟩ h_γ

/-! ### 2. Multi-Step Doeblin Minorization and Unique Stationarity -/

private lemma measure_le_actionKernel_of_oneStep {d : ℕ} {μGL : Measure GLMat[d]}
    [IsProbabilityMeasure μGL] {α₁ α₂ : ℝ} (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0) {r c : ℝ}
    (hmin : ∀ x : USphere[d], ∀ ⦃A : Set USphere[d]⦄, MeasurableSet A → A ⊆ Metric.ball x r →
      ENNReal.ofReal c * uniformSphereMeasure Euc[d] A ≤ μGL {W : GLMat[d] | glActSphere W x ∈ A})
    (x : USphere[d]) :
    ENNReal.ofReal c • ((uniformSphereMeasure Euc[d]).restrict (Metric.ball x r)).map
        (sphereHomeomorphRaySpace d ∘ phiSphere α₁ α₂ h₁ h₂) ≤
      actionKernel (μGL.map (genLeakyReLUPosHom α₁ α₂ h₁ h₂)) (sphereHomeomorphRaySpace d x) := by
  have _ : IsProbabilityMeasure (μGL.map (genLeakyReLUPosHom α₁ α₂ h₁ h₂)) :=
    (Measure.isProbabilityMeasure_map_iff
      (continuous_genLeakyReLUPosHom α₁ α₂ h₁ h₂).measurable.aemeasurable).2 inferInstance
  let g : USphere[d] → RaySpace d := sphereHomeomorphRaySpace d ∘ phiSphere α₁ α₂ h₁ h₂
  have hg_meas : Measurable g :=
    (sphereHomeomorphRaySpace d).continuous.measurable.comp
      (continuous_phiSphere α₁ α₂ h₁ h₂).measurable
  refine Measure.le_iff.mpr fun B hB ↦ ?_
  rw [_root_.smul_apply, smul_eq_mul, Measure.map_apply hg_meas hB,
    Measure.restrict_apply (hg_meas hB), actionKernel_apply' _ _ hB,
    show {f : PosHomMap d | f • sphereHomeomorphRaySpace d x ∈ B} =
      (fun f : PosHomMap d ↦ f • sphereHomeomorphRaySpace d x) ⁻¹' B from rfl,
    Measure.map_apply (continuous_genLeakyReLUPosHom α₁ α₂ h₁ h₂).measurable
      (hB.preimage (MeasurableSMul.measurable_smul_const (sphereHomeomorphRaySpace d x)))]
  have hpre_sub : {W : GLMat[d] | glActSphere W x ∈ g ⁻¹' B ∩ Metric.ball x r} ⊆
      genLeakyReLUPosHom α₁ α₂ h₁ h₂ ⁻¹'
        ((fun f : PosHomMap d ↦ f • sphereHomeomorphRaySpace d x) ⁻¹' B) := by
    intro W hW
    change genLeakyReLUPosHom α₁ α₂ h₁ h₂ W • sphereHomeomorphRaySpace d x ∈ B
    have hsmul := smul_sphereHomeomorphRaySpace α₁ α₂ h₁ h₂ W x
    change genLeakyReLUPosHom α₁ α₂ h₁ h₂ W • sphereHomeomorphRaySpace d x =
      g (glActSphere W x) at hsmul
    rw [hsmul]
    exact hW.1
  calc ENNReal.ofReal c * uniformSphereMeasure Euc[d] (g ⁻¹' B ∩ Metric.ball x r)
      ≤ μGL {W : GLMat[d] | glActSphere W x ∈ g ⁻¹' B ∩ Metric.ball x r} :=
        hmin x ((hg_meas hB).inter measurableSet_ball) inter_subset_right
    _ ≤ μGL (genLeakyReLUPosHom α₁ α₂ h₁ h₂ ⁻¹'
          ((fun f : PosHomMap d ↦ f • sphereHomeomorphRaySpace d x) ⁻¹' B)) :=
        measure_mono hpre_sub

private lemma chain_minorization_pow {d : ℕ} [NeZero d] {μGL : Measure GLMat[d]}
    [IsProbabilityMeasure μGL] {α₁ α₂ : ℝ} (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0) {r c rδ : ℝ}
    (_hr : 0 < r) (hrδ_pos : 0 < rδ) (hrδ_le : rδ ≤ r / 4)
    (huc : ∀ u v : USphere[d], dist u v < rδ →
      dist (phiSphere α₁ α₂ h₁ h₂ u) (phiSphere α₁ α₂ h₁ h₂ v) < r / 4)
    (hmin : ∀ x : USphere[d], ∀ ⦃A : Set USphere[d]⦄, MeasurableSet A → A ⊆ Metric.ball x r →
      ENNReal.ofReal c * uniformSphereMeasure Euc[d] A ≤ μGL {W : GLMat[d] | glActSphere W x ∈ A})
    {B : Set (RaySpace d)} (hB : MeasurableSet B) (k : ℕ) :
    ∀ (x : USphere[d]) (p : ℕ → USphere[d]),
      dist (p 0) x ≤ r / 2 →
      (∀ i < k, dist (p (i + 1)) (phiSphere α₁ α₂ h₁ h₂ (p i)) ≤ r / 4) →
      (ENNReal.ofReal c * uniformSphereMeasure Euc[d] (Metric.ball (eZero d) rδ)) ^ k *
          (ENNReal.ofReal c * ((uniformSphereMeasure Euc[d] |>.restrict
            (Metric.ball (p k) (r / 4))).map
            (sphereHomeomorphRaySpace d ∘ phiSphere α₁ α₂ h₁ h₂)) B) ≤
        ((actionKernel (X := RaySpace d) (μGL.map (genLeakyReLUPosHom α₁ α₂ h₁ h₂))) ^ (k + 1))
          (sphereHomeomorphRaySpace d x) B := by
  have _ : IsProbabilityMeasure (μGL.map (genLeakyReLUPosHom α₁ α₂ h₁ h₂)) :=
    (Measure.isProbabilityMeasure_map_iff
      (continuous_genLeakyReLUPosHom α₁ α₂ h₁ h₂).measurable.aemeasurable).2 inferInstance
  let κ := actionKernel (X := RaySpace d) (μGL.map (genLeakyReLUPosHom α₁ α₂ h₁ h₂))
  let mS := uniformSphereMeasure Euc[d]
  let m₀ := mS (Metric.ball (eZero d) rδ)
  let g := sphereHomeomorphRaySpace d ∘ phiSphere α₁ α₂ h₁ h₂
  have hg_meas : Measurable g :=
    (sphereHomeomorphRaySpace d).continuous.measurable.comp
      (continuous_phiSphere α₁ α₂ h₁ h₂).measurable
  induction k with
  | zero =>
    intro x p hp0 _
    rw [zero_add, pow_zero, one_mul, pow_one]
    have hball : Metric.ball (p 0) (r / 4) ⊆ Metric.ball x r := fun y hy ↦ by
      have hy' : dist y (p 0) < r / 4 := Metric.mem_ball.mp hy
      exact Metric.mem_ball.mpr ((dist_triangle y (p 0) x).trans_lt (by linarith))
    have hstep := Measure.le_iff.mp (measure_le_actionKernel_of_oneStep h₁ h₂ hmin x) B hB
    rw [_root_.smul_apply, smul_eq_mul] at hstep
    refine le_trans ?_ hstep
    gcongr
  | succ k ih =>
    intro x p hp0 hchain
    have hpow : κ ^ (k + 2) = (κ ^ (k + 1)) ∘ₖ κ := by
      rw [show k + 2 = (k + 1) + 1 by ring, Kernel.pow_add, pow_one]
    change _ ≤ (κ ^ (k + 2)) (sphereHomeomorphRaySpace d x) B
    rw [hpow, Kernel.comp_apply' _ _ _ hB]
    have hstep_le := measure_le_actionKernel_of_oneStep h₁ h₂ hmin x
    have hball_sub : Metric.ball (p 0) rδ ⊆ Metric.ball x r := fun y hy ↦ by
      have hy' : dist y (p 0) < rδ := Metric.mem_ball.mp hy
      exact Metric.mem_ball.mpr ((dist_triangle y (p 0) x).trans_lt (by linarith))
    have hf_meas : Measurable (fun z : RaySpace d ↦ (κ ^ (k + 1)) z B) :=
      (κ ^ (k + 1)).measurable_coe hB
    have hlint1 : ENNReal.ofReal c *
        ∫⁻ y in Metric.ball (p 0) rδ, (κ ^ (k + 1)) (g y) B ∂mS ≤
        ∫⁻ z, (κ ^ (k + 1)) z B ∂(κ (sphereHomeomorphRaySpace d x)) := by
      calc ENNReal.ofReal c * ∫⁻ y in Metric.ball (p 0) rδ, (κ ^ (k + 1)) (g y) B ∂mS
          ≤ ENNReal.ofReal c * ∫⁻ y in Metric.ball x r, (κ ^ (k + 1)) (g y) B ∂mS := by
            gcongr
        _ = ∫⁻ z, (κ ^ (k + 1)) z B
              ∂(ENNReal.ofReal c • (mS.restrict (Metric.ball x r)).map g) := by
            rw [lintegral_smul_measure, lintegral_map hf_meas hg_meas, smul_eq_mul]
        _ ≤ ∫⁻ z, (κ ^ (k + 1)) z B ∂(κ (sphereHomeomorphRaySpace d x)) :=
            lintegral_mono' hstep_le le_rfl
    refine le_trans ?_ hlint1
    let L : ℝ≥0∞ := (ENNReal.ofReal c * m₀) ^ k *
      (ENNReal.ofReal c * ((mS.restrict (Metric.ball (p (k + 1)) (r / 4))).map g) B)
    have hpt : ∀ y ∈ Metric.ball (p 0) rδ, L ≤ (κ ^ (k + 1)) (g y) B := by
      intro y hy
      have hdist_phi : dist (phiSphere α₁ α₂ h₁ h₂ y) (phiSphere α₁ α₂ h₁ h₂ (p 0)) < r / 4 :=
        huc y (p 0) (Metric.mem_ball.mp hy)
      have hp1 : dist (p 1) (phiSphere α₁ α₂ h₁ h₂ y) ≤ r / 2 := by
        have h0 := hchain 0 (Nat.zero_lt_succ k)
        calc dist (p 1) (phiSphere α₁ α₂ h₁ h₂ y)
            ≤ dist (p 1) (phiSphere α₁ α₂ h₁ h₂ (p 0)) +
                dist (phiSphere α₁ α₂ h₁ h₂ (p 0)) (phiSphere α₁ α₂ h₁ h₂ y) :=
              dist_triangle _ _ _
          _ ≤ r / 4 + r / 4 := add_le_add h0 (by rw [dist_comm]; exact hdist_phi.le)
          _ = r / 2 := by ring
      exact ih (phiSphere α₁ α₂ h₁ h₂ y) (fun i ↦ p (i + 1)) hp1
        (fun i hi ↦ hchain (i + 1) (Nat.succ_lt_succ hi))
    have hconst : L * m₀ ≤ ∫⁻ y in Metric.ball (p 0) rδ, (κ ^ (k + 1)) (g y) B ∂mS := by
      calc L * m₀ = L * mS (Metric.ball (p 0) rδ) := by
            rw [uniformSphereMeasure_ball_eq (p 0) rδ]
        _ = ∫⁻ _ in Metric.ball (p 0) rδ, L ∂mS := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ y in Metric.ball (p 0) rδ, (κ ^ (k + 1)) (g y) B ∂mS :=
            setLIntegral_mono' measurableSet_ball hpt
    calc (ENNReal.ofReal c * m₀) ^ (k + 1) *
            (ENNReal.ofReal c * ((mS.restrict (Metric.ball (p (k + 1)) (r / 4))).map g) B)
        = ENNReal.ofReal c * (L * m₀) := by dsimp only [L]; rw [pow_succ]; ring
      _ ≤ ENNReal.ofReal c * ∫⁻ y in Metric.ball (p 0) rδ, (κ ^ (k + 1)) (g y) B ∂mS := by
            gcongr

private lemma exists_doeblinMinorized_ball_of_oneStep {d : ℕ} (hd : 2 ≤ d)
    {μGL : Measure GLMat[d]} [IsProbabilityMeasure μGL] {α₁ α₂ : ℝ} (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0)
    {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hmin : ∀ x : USphere[d], ∀ ⦃A : Set USphere[d]⦄, MeasurableSet A → A ⊆ Metric.ball x r →
      ENNReal.ofReal c * uniformSphereMeasure Euc[d] A ≤ μGL {W : GLMat[d] | glActSphere W x ∈ A}) :
    have _ : NeZero d := ⟨by omega⟩
    have _ : IsProbabilityMeasure (μGL.map (genLeakyReLUPosHom α₁ α₂ h₁ h₂)) :=
      (Measure.isProbabilityMeasure_map_iff
        (continuous_genLeakyReLUPosHom α₁ α₂ h₁ h₂).measurable.aemeasurable).2 inferInstance
    let mS := uniformSphereMeasure Euc[d]
    let m₁ := mS (Metric.ball (vPlus d) (r / 4))
    let ϕ : Measure (RaySpace d) :=
      (m₁⁻¹ • mS.restrict (Metric.ball (vPlus d) (r / 4))).map
        (sphereHomeomorphRaySpace d ∘ phiSphere α₁ α₂ h₁ h₂)
    ∃ n₀ ≥ 1, ∃ δ > 0,
      IsDoeblinMinorized (actionKernel (μGL.map (genLeakyReLUPosHom α₁ α₂ h₁ h₂)) ^ n₀) δ ϕ := by
  have _ : NeZero d := ⟨by omega⟩
  have _ : Nontrivial Euc[d] := ⟨0, vPlusRaw d, (vPlusRaw_ne_zero d).symm⟩
  have _ : IsProbabilityMeasure (μGL.map (genLeakyReLUPosHom α₁ α₂ h₁ h₂)) :=
    (Measure.isProbabilityMeasure_map_iff
      (continuous_genLeakyReLUPosHom α₁ α₂ h₁ h₂).measurable.aemeasurable).2 inferInstance
  let mS := uniformSphereMeasure Euc[d]
  let g : USphere[d] → RaySpace d := sphereHomeomorphRaySpace d ∘ phiSphere α₁ α₂ h₁ h₂
  have hg_meas : Measurable g :=
    (sphereHomeomorphRaySpace d).continuous.measurable.comp
      (continuous_phiSphere α₁ α₂ h₁ h₂).measurable
  have huc_all := isCompact_univ.uniformContinuousOn_of_continuous
    (continuous_phiSphere (d := d) α₁ α₂ h₁ h₂).continuousOn
  obtain ⟨rδ₁, hrδ₁_pos, hrδ₁⟩ := Metric.uniformContinuousOn_iff.mp huc_all (r / 4) (by linarith)
  let rδ : ℝ := min rδ₁ (r / 4)
  have hrδ_pos : 0 < rδ := lt_min hrδ₁_pos (by linarith)
  have huc : ∀ u v : USphere[d], dist u v < rδ →
      dist (phiSphere α₁ α₂ h₁ h₂ u) (phiSphere α₁ α₂ h₁ h₂ v) < r / 4 :=
    fun u v h ↦ hrδ₁ u (mem_univ u) v (mem_univ v) (h.trans_le (min_le_left _ _))
  obtain ⟨k₀, hchain⟩ := exists_uniform_chain hd h₁ h₂ hr
  let m₀ := mS (Metric.ball (eZero d) rδ)
  let m₁ := mS (Metric.ball (vPlus d) (r / 4))
  have hm₀_pos : 0 < m₀ := uniformSphereMeasure_ball_pos (eZero d) hrδ_pos
  have hm₀_top : m₀ ≠ ∞ := measure_ne_top _ _
  have hm₁_pos : 0 < m₁ := uniformSphereMeasure_ball_pos (vPlus d) (by linarith)
  have hm₁_top : m₁ ≠ ∞ := measure_ne_top _ _
  let ϕ : Measure (RaySpace d) := (m₁⁻¹ • mS.restrict (Metric.ball (vPlus d) (r / 4))).map g
  have hϕ_prob : IsProbabilityMeasure ϕ := by
    refine ⟨?_⟩
    rw [Measure.map_apply hg_meas .univ, preimage_univ, _root_.smul_apply, smul_eq_mul,
      Measure.restrict_apply .univ, univ_inter, ENNReal.inv_mul_cancel hm₁_pos.ne' hm₁_top]
  let δ : ℝ := (c * m₀.toReal) ^ k₀ * (c * m₁.toReal)
  have hδ_pos : 0 < δ :=
    mul_pos (pow_pos (mul_pos hc (ENNReal.toReal_pos hm₀_pos.ne' hm₀_top)) k₀)
      (mul_pos hc (ENNReal.toReal_pos hm₁_pos.ne' hm₁_top))
  refine ⟨k₀ + 1, Nat.succ_le_succ (Nat.zero_le k₀), δ, hδ_pos,
    isDoeblinMinorized_iff.mpr ⟨hδ_pos.le, hϕ_prob, fun r_ray B hB ↦ ?_⟩⟩
  let x : USphere[d] := (sphereHomeomorphRaySpace d).symm r_ray
  have hx : sphereHomeomorphRaySpace d x = r_ray := (sphereHomeomorphRaySpace d).apply_symm_apply _
  obtain ⟨p, hp0, hp_chain, hpk⟩ := hchain x
  have hpow := chain_minorization_pow h₁ h₂ hr hrδ_pos (min_le_right _ _) huc hmin hB
    k₀ x p (by rw [hp0, dist_self]; linarith) hp_chain
  rw [hx, hpk] at hpow
  refine le_trans (le_of_eq ?_) hpow
  have hδ_enn : ENNReal.ofReal δ = (ENNReal.ofReal c * m₀) ^ k₀ * (ENNReal.ofReal c * m₁) := by
    dsimp only [δ]
    rw [ENNReal.ofReal_mul (pow_nonneg (mul_nonneg hc.le ENNReal.toReal_nonneg) _),
      ENNReal.ofReal_pow (mul_nonneg hc.le ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul hc.le, ENNReal.ofReal_mul hc.le,
      ENNReal.ofReal_toReal hm₀_top, ENNReal.ofReal_toReal hm₁_top]
  have hϕ_eq : ϕ B = m₁⁻¹ * ((mS.restrict (Metric.ball (vPlus d) (r / 4))).map g) B := by
    rw [Measure.map_apply hg_meas hB, Measure.map_apply hg_meas hB, _root_.smul_apply, smul_eq_mul]
  rw [hδ_enn, hϕ_eq]
  calc (ENNReal.ofReal c * m₀) ^ k₀ * (ENNReal.ofReal c * m₁) *
        (m₁⁻¹ * ((mS.restrict (Metric.ball (vPlus d) (r / 4))).map g) B)
      = (ENNReal.ofReal c * m₀) ^ k₀ *
          (ENNReal.ofReal c * (m₁ * m₁⁻¹) *
            ((mS.restrict (Metric.ball (vPlus d) (r / 4))).map g) B) := by ring
    _ = (ENNReal.ofReal c * m₀) ^ k₀ *
          (ENNReal.ofReal c * ((mS.restrict (Metric.ball (vPlus d) (r / 4))).map g) B) := by
        rw [ENNReal.mul_inv_cancel hm₁_pos.ne' hm₁_top, mul_one]

private lemma isDoeblinMinorized_of_oneStep_global {d : ℕ} [NeZero d]
    {μGL : Measure GLMat[d]} {α₁ α₂ : ℝ} (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0)
    {c : ℝ} (hc : 0 < c)
    (hmin : ∀ x : USphere[d], ∀ ⦃A : Set USphere[d]⦄, MeasurableSet A →
      ENNReal.ofReal c * uniformSphereMeasure Euc[d] A ≤ μGL {W : GLMat[d] | glActSphere W x ∈ A})
    [IsProbabilityMeasure (μGL.map (genLeakyReLUPosHom α₁ α₂ h₁ h₂))] :
    IsDoeblinMinorized (actionKernel (μGL.map (genLeakyReLUPosHom α₁ α₂ h₁ h₂)) ^ 1) c
      ((uniformSphereMeasure Euc[d]).map
        (sphereHomeomorphRaySpace d ∘ phiSphere α₁ α₂ h₁ h₂)) := by
  have _ : Nontrivial Euc[d] := ⟨0, vPlusRaw d, (vPlusRaw_ne_zero d).symm⟩
  let g : USphere[d] → RaySpace d := sphereHomeomorphRaySpace d ∘ phiSphere α₁ α₂ h₁ h₂
  have hg_meas : Measurable g :=
    (sphereHomeomorphRaySpace d).continuous.measurable.comp
      (continuous_phiSphere α₁ α₂ h₁ h₂).measurable
  have hϕ_prob : IsProbabilityMeasure ((uniformSphereMeasure Euc[d]).map g) :=
    (Measure.isProbabilityMeasure_map_iff hg_meas.aemeasurable).2 inferInstance
  refine isDoeblinMinorized_iff.mpr ⟨hc.le, hϕ_prob, fun r_ray B hB ↦ ?_⟩
  let x : USphere[d] := (sphereHomeomorphRaySpace d).symm r_ray
  have hx : sphereHomeomorphRaySpace d x = r_ray := (sphereHomeomorphRaySpace d).apply_symm_apply _
  have hpre_sub : {W : GLMat[d] | glActSphere W x ∈ g ⁻¹' B} ⊆
      genLeakyReLUPosHom α₁ α₂ h₁ h₂ ⁻¹'
        ((fun f : PosHomMap d ↦ f • sphereHomeomorphRaySpace d x) ⁻¹' B) := by
    intro W hW
    change genLeakyReLUPosHom α₁ α₂ h₁ h₂ W • sphereHomeomorphRaySpace d x ∈ B
    have hsmul := smul_sphereHomeomorphRaySpace α₁ α₂ h₁ h₂ W x
    change genLeakyReLUPosHom α₁ α₂ h₁ h₂ W • sphereHomeomorphRaySpace d x =
      g (glActSphere W x) at hsmul
    rw [hsmul]
    exact hW
  calc ENNReal.ofReal c * ((uniformSphereMeasure Euc[d]).map g) B
      = ENNReal.ofReal c * uniformSphereMeasure Euc[d] (g ⁻¹' B) := by
        rw [Measure.map_apply hg_meas hB]
    _ ≤ μGL {W : GLMat[d] | glActSphere W x ∈ g ⁻¹' B} := hmin x (hg_meas hB)
    _ ≤ μGL (genLeakyReLUPosHom α₁ α₂ h₁ h₂ ⁻¹'
          ((fun f : PosHomMap d ↦ f • sphereHomeomorphRaySpace d x) ⁻¹' B)) :=
        measure_mono hpre_sub
    _ = (actionKernel (X := RaySpace d) (μGL.map (genLeakyReLUPosHom α₁ α₂ h₁ h₂)) ^ 1)
          r_ray B := by
        rw [pow_one, ← hx, actionKernel_apply' _ _ hB,
          show {f : PosHomMap d | f • sphereHomeomorphRaySpace d x ∈ B} =
            (fun f : PosHomMap d ↦ f • sphereHomeomorphRaySpace d x) ⁻¹' B from rfl,
          Measure.map_apply (continuous_genLeakyReLUPosHom α₁ α₂ h₁ h₂).measurable
            (hB.preimage (MeasurableSMul.measurable_smul_const (sphereHomeomorphRaySpace d x)))]

private lemma exists_doeblinMinorized_of_oneStep_global {d : ℕ} [NeZero d]
    {μGL : Measure GLMat[d]} [IsProbabilityMeasure μGL] {α₁ α₂ : ℝ} (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0)
    {c : ℝ} (hc : 0 < c)
    (hmin : ∀ x : USphere[d], ∀ ⦃A : Set USphere[d]⦄, MeasurableSet A →
      ENNReal.ofReal c * uniformSphereMeasure Euc[d] A ≤ μGL {W : GLMat[d] | glActSphere W x ∈ A}) :
    have _ : IsProbabilityMeasure (μGL.map (genLeakyReLUPosHom α₁ α₂ h₁ h₂)) :=
      (Measure.isProbabilityMeasure_map_iff
        (continuous_genLeakyReLUPosHom α₁ α₂ h₁ h₂).measurable.aemeasurable).2 inferInstance
    ∃ n₀ ≥ 1, ∃ δ > 0, ∃ ϕ : Measure (RaySpace d),
      IsDoeblinMinorized (actionKernel (μGL.map (genLeakyReLUPosHom α₁ α₂ h₁ h₂)) ^ n₀) δ ϕ := by
  have _ : IsProbabilityMeasure (μGL.map (genLeakyReLUPosHom α₁ α₂ h₁ h₂)) :=
    (Measure.isProbabilityMeasure_map_iff
      (continuous_genLeakyReLUPosHom α₁ α₂ h₁ h₂).measurable.aemeasurable).2 inferInstance
  refine ⟨1, le_rfl, c, hc, _, isDoeblinMinorized_of_oneStep_global h₁ h₂ hc hmin⟩

/-- Multi-step Doeblin minorization for `leakyActionMeasure α₁ α₂ h₁ h₂ μ` under
`EntryDensityAssumptions d μ` (`d ≥ 1`). -/
theorem exists_doeblinMinorized_leakyActionMeasure_of_entryDensity {d : ℕ} [NeZero d]
    {μ : Measure Mat[d]} (hμ : EntryDensityAssumptions d μ) {α₁ α₂ : ℝ} (h₁ : α₁ ≠ 0)
    (h₂ : α₂ ≠ 0) :
    let _ := hμ.isProbabilityMeasure_matrixToGLMeasure
    ∃ n₀ ≥ 1, ∃ δ > 0, ∃ ϕ : Measure (RaySpace d),
      IsDoeblinMinorized (actionKernel (leakyActionMeasure α₁ α₂ h₁ h₂ μ) ^ n₀) δ ϕ := by
  by_cases hd : 2 ≤ d
  · let _ := hμ.isProbabilityMeasure_matrixToGLMeasure
    obtain ⟨r, hr, c, hc, hmin⟩ := oneStep_linear_minorization_entryDensity hμ
    obtain ⟨n₀, hn₀, δ, hδ, hD⟩ := exists_doeblinMinorized_ball_of_oneStep hd h₁ h₂ hr hc hmin
    exact ⟨n₀, hn₀, δ, hδ, _, hD⟩
  · have hd1 : d = 1 := by have := NeZero.pos d; omega
    subst hd1
    let _ := hμ.isProbabilityMeasure_matrixToGLMeasure
    obtain ⟨c, hc, hmin⟩ := oneStep_global_minorization_entryDensity_one hμ
    obtain ⟨n₀, hn₀, δ, hδ, ϕ, hD⟩ := exists_doeblinMinorized_of_oneStep_global h₁ h₂ hc hmin
    exact ⟨n₀, hn₀, δ, hδ, ϕ, hD⟩

/-- Multi-step Doeblin minorization for `leakyActionMeasure α₁ α₂ h₁ h₂ μ` under
`OrthogonalDensityAssumptions d η μ` (`d ≥ 1`). -/
theorem exists_doeblinMinorized_leakyActionMeasure_of_orthogonalDensity {d : ℕ} [NeZero d]
    {η : ℝ} {μ : Measure Mat[d]} (hμ : OrthogonalDensityAssumptions d η μ) {α₁ α₂ : ℝ}
    (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0) :
    let _ := hμ.isProbabilityMeasure_matrixToGLMeasure
    ∃ n₀ ≥ 1, ∃ δ > 0, ∃ ϕ : Measure (RaySpace d),
      IsDoeblinMinorized (actionKernel (leakyActionMeasure α₁ α₂ h₁ h₂ μ) ^ n₀) δ ϕ := by
  let _ := hμ.isProbabilityMeasure_matrixToGLMeasure
  obtain ⟨c, hc, hmin⟩ := oneStep_global_minorization_orthogonalDensity hμ
  obtain ⟨n₀, hn₀, δ, hδ, ϕ, hD⟩ := exists_doeblinMinorized_of_oneStep_global h₁ h₂ hc hmin
  exact ⟨n₀, hn₀, δ, hδ, ϕ, hD⟩

/-- Unique spherical stationary probability measure and uniform exponential total-variation
convergence under `EntryDensityAssumptions d μ` (`d ≥ 1`). -/
theorem existsUnique_stationary_and_exp_tvDist_of_entryDensity {d : ℕ} [NeZero d]
    {μ : Measure Mat[d]} (hμ : EntryDensityAssumptions d μ) {α₁ α₂ : ℝ} (h₁ : α₁ ≠ 0)
    (h₂ : α₂ ≠ 0) :
    let _ := hμ.isProbabilityMeasure_matrixToGLMeasure
    ∃ ν : Measure (RaySpace d), IsProbabilityMeasure ν ∧
      IsActionStationary (leakyActionMeasure α₁ α₂ h₁ h₂ μ) ν ∧
      (∀ ν' : Measure (RaySpace d), IsProbabilityMeasure ν' →
        IsActionStationary (leakyActionMeasure α₁ α₂ h₁ h₂ μ) ν' → ν' = ν) ∧
      ∃ C > 0, ∃ γ > 0, ∀ (n : ℕ), 1 ≤ n → ∀ r : RaySpace d,
        tvDist (((actionKernel (leakyActionMeasure α₁ α₂ h₁ h₂ μ)) ^ n) r) ν ≤
          C * Real.exp (-γ * (n : ℝ)) := by
  let _ := hμ.isProbabilityMeasure_matrixToGLMeasure
  obtain ⟨n₀, hn₀, δ, hδ, ϕ, hD⟩ :=
    exists_doeblinMinorized_leakyActionMeasure_of_entryDensity hμ h₁ h₂
  obtain ⟨ν, hprob, hstat, hunique, C, hC, γ, hγ, htv⟩ :=
    existsUnique_stationary_and_exp_tvDist_of_isDoeblinMinorized hD hn₀ hδ
  exact ⟨ν, hprob, hstat, hunique, C, hC, γ, hγ, fun n _ r ↦ htv n r⟩

/-- Unique spherical stationary probability measure and uniform exponential total-variation
convergence under `OrthogonalDensityAssumptions d η μ` (`d ≥ 1`). -/
theorem existsUnique_stationary_and_exp_tvDist_of_orthogonalDensity {d : ℕ} [NeZero d]
    {η : ℝ} {μ : Measure Mat[d]} (hμ : OrthogonalDensityAssumptions d η μ) {α₁ α₂ : ℝ}
    (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0) :
    let _ := hμ.isProbabilityMeasure_matrixToGLMeasure
    ∃ ν : Measure (RaySpace d), IsProbabilityMeasure ν ∧
      IsActionStationary (leakyActionMeasure α₁ α₂ h₁ h₂ μ) ν ∧
      (∀ ν' : Measure (RaySpace d), IsProbabilityMeasure ν' →
        IsActionStationary (leakyActionMeasure α₁ α₂ h₁ h₂ μ) ν' → ν' = ν) ∧
      ∃ C > 0, ∃ γ > 0, ∀ (n : ℕ), 1 ≤ n → ∀ r : RaySpace d,
        tvDist (((actionKernel (leakyActionMeasure α₁ α₂ h₁ h₂ μ)) ^ n) r) ν ≤
          C * Real.exp (-γ * (n : ℝ)) := by
  let _ := hμ.isProbabilityMeasure_matrixToGLMeasure
  obtain ⟨n₀, hn₀, δ, hδ, ϕ, hD⟩ :=
    exists_doeblinMinorized_leakyActionMeasure_of_orthogonalDensity hμ h₁ h₂
  obtain ⟨ν, hprob, hstat, hunique, C, hC, γ, hγ, htv⟩ :=
    existsUnique_stationary_and_exp_tvDist_of_isDoeblinMinorized hD hn₀ hδ
  exact ⟨ν, hprob, hstat, hunique, C, hC, γ, hγ, fun n _ r ↦ htv n r⟩

/-- Uniqueness of the `leakyActionMeasure α₁ α₂ h₁ h₂ μ`-stationary probability measure on
`RaySpace d` under `EntryDensityAssumptions d μ` (`d ≥ 1`). -/
theorem hasUniqueActionStationaryProb_leakyActionMeasure_of_entryDensity {d : ℕ} [NeZero d]
    {μ : Measure Mat[d]} (hμ : EntryDensityAssumptions d μ) {α₁ α₂ : ℝ} (h₁ : α₁ ≠ 0)
    (h₂ : α₂ ≠ 0) :
    HasUniqueActionStationaryProb (leakyActionMeasure α₁ α₂ h₁ h₂ μ) (RaySpace d) := by
  let _ := hμ.isProbabilityMeasure_matrixToGLMeasure
  obtain ⟨n₀, hn₀, δ, hδ, _, hD⟩ :=
    exists_doeblinMinorized_leakyActionMeasure_of_entryDensity hμ h₁ h₂
  exact hasUniqueActionStationaryProb_of_isDoeblinMinorized hD hn₀ hδ

/-- Uniqueness of the `GL_d(ℝ)`-stationary probability measure on `RaySpace d` (under
`genLeakyReLUSMul`) under `EntryDensityAssumptions d μ` (`d ≥ 1`). -/
theorem hasUniqueActionStationaryProb_of_entryDensity {d : ℕ} [NeZero d] {μ : Measure Mat[d]}
    (hμ : EntryDensityAssumptions d μ) {α₁ α₂ : ℝ} (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0) :
    let _ : SMul GLMat[d] (RaySpace d) := genLeakyReLUSMul α₁ α₂ h₁ h₂
    HasUniqueActionStationaryProb (matrixToGLMeasure μ) (RaySpace d) := by
  have _ : IsProbabilityMeasure (μ.comap (Units.val : GLMat[d] → Mat[d])) :=
    hμ.isProbabilityMeasure_matrixToGLMeasure
  exact (hasUniqueActionStationaryProb_gl_iff_leakyActionMeasure α₁ α₂ h₁ h₂ μ).mpr
    (hasUniqueActionStationaryProb_leakyActionMeasure_of_entryDensity hμ h₁ h₂)

/-- Uniqueness of the `leakyActionMeasure α₁ α₂ h₁ h₂ μ`-stationary probability measure on
`RaySpace d` under `OrthogonalDensityAssumptions d η μ` (`d ≥ 1`). -/
theorem hasUniqueActionStationaryProb_leakyActionMeasure_of_orthogonalDensity {d : ℕ} [NeZero d]
    {η : ℝ} {μ : Measure Mat[d]} (hμ : OrthogonalDensityAssumptions d η μ) {α₁ α₂ : ℝ}
    (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0) :
    HasUniqueActionStationaryProb (leakyActionMeasure α₁ α₂ h₁ h₂ μ) (RaySpace d) := by
  let _ := hμ.isProbabilityMeasure_matrixToGLMeasure
  obtain ⟨n₀, hn₀, δ, hδ, _, hD⟩ :=
    exists_doeblinMinorized_leakyActionMeasure_of_orthogonalDensity hμ h₁ h₂
  exact hasUniqueActionStationaryProb_of_isDoeblinMinorized hD hn₀ hδ

/-- Uniqueness of the `GL_d(ℝ)`-stationary probability measure on `RaySpace d` (under
`genLeakyReLUSMul`) under `OrthogonalDensityAssumptions d η μ` (`d ≥ 1`). -/
theorem hasUniqueActionStationaryProb_of_orthogonalDensity {d : ℕ} [NeZero d] {η : ℝ}
    {μ : Measure Mat[d]} (hμ : OrthogonalDensityAssumptions d η μ) {α₁ α₂ : ℝ} (h₁ : α₁ ≠ 0)
    (h₂ : α₂ ≠ 0) :
    let _ : SMul GLMat[d] (RaySpace d) := genLeakyReLUSMul α₁ α₂ h₁ h₂
    HasUniqueActionStationaryProb (matrixToGLMeasure μ) (RaySpace d) := by
  have _ : IsProbabilityMeasure (μ.comap (Units.val : GLMat[d] → Mat[d])) :=
    hμ.isProbabilityMeasure_matrixToGLMeasure
  exact (hasUniqueActionStationaryProb_gl_iff_leakyActionMeasure α₁ α₂ h₁ h₂ μ).mpr
    (hasUniqueActionStationaryProb_leakyActionMeasure_of_orthogonalDensity hμ h₁ h₂)

/-- Under `OrthogonalDensityAssumptions d η μ` (`d ≥ 1`, `α ≠ 0`), any stationary probability
measure `ν` for `leakyActionMeasure 1 α _ _ μ` contains a strictly positive unit-sphere ray in
its support. -/
theorem exists_pos_sphere_mem_support_of_orthogonalDensity {d : ℕ} [NeZero d] {η : ℝ}
    {μ : Measure Mat[d]} (hμ : OrthogonalDensityAssumptions d η μ) {α : ℝ} (hα : α ≠ 0)
    {ν : Measure (RaySpace d)} [IsProbabilityMeasure ν]
    (hν : IsActionStationary (leakyActionMeasure 1 α one_ne_zero hα μ) ν) :
    ∃ u : USphere[d], (∀ i : Fin d, 0 < u.1.ofLp i) ∧
      sphereHomeomorphRaySpace d u ∈ ν.support := by
  have _ : IsProbabilityMeasure (matrixToGLMeasure μ) := hμ.isProbabilityMeasure_matrixToGLMeasure
  have _ : IsProbabilityMeasure
      ((matrixToGLMeasure μ).map (genLeakyReLUPosHom 1 α one_ne_zero hα)) :=
    (Measure.isProbabilityMeasure_map_iff
      (continuous_genLeakyReLUPosHom 1 α one_ne_zero hα).measurable.aemeasurable).2 inferInstance
  obtain ⟨c, hc, hmin⟩ := oneStep_global_minorization_orthogonalDensity hμ
  let mS := uniformSphereMeasure Euc[d]
  let g : USphere[d] → RaySpace d := sphereHomeomorphRaySpace d ∘ phiSphere 1 α one_ne_zero hα
  let κ := actionKernel (X := RaySpace d) (leakyActionMeasure 1 α one_ne_zero hα μ)
  have hD : IsDoeblinMinorized (κ ^ 1) c (mS.map g) :=
    isDoeblinMinorized_of_oneStep_global one_ne_zero hα hc hmin
  rw [pow_one] at hD
  have hinv : κ.Invariant ν := (invariant_actionKernel_iff _ ν).mpr hν
  have hg_cont : Continuous g :=
    (sphereHomeomorphRaySpace d).continuous.comp (continuous_phiSphere 1 α one_ne_zero hα)
  have hg_vPlus : g (vPlus d) = sphereHomeomorphRaySpace d (vPlus d) := by
    change sphereHomeomorphRaySpace d (phiSphere 1 α one_ne_zero hα (vPlus d)) = _
    rw [phiSphere_eq_self_of_nonneg one_ne_zero hα (lt_max_of_lt_left zero_lt_one)
      (fun i ↦ (vPlus_ofLp_pos i).le)]
  refine ⟨vPlus d, fun i ↦ vPlus_ofLp_pos i, ?_⟩
  rw [Measure.mem_support_iff_forall]
  intro U hU
  obtain ⟨U₀, hU₀_sub, hU₀_open, hmem⟩ := mem_nhds_iff.mp hU
  have hpre_open : IsOpen (g ⁻¹' U₀) := hU₀_open.preimage hg_cont
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ :=
    Metric.isOpen_iff.mp hpre_open (vPlus d) (by rwa [mem_preimage, hg_vPlus])
  have hball_pos : 0 < mS (Metric.ball (vPlus d) ρ) :=
    uniformSphereMeasure_ball_pos (vPlus d) hρ_pos
  have hle_U₀ : ENNReal.ofReal c * mS (Metric.ball (vPlus d) ρ) ≤ ν U₀ := by
    have hD_apply := (isDoeblinMinorized_iff.mp hD).2.2
    have hν_bind : ν U₀ = ∫⁻ z, κ z U₀ ∂ν := by
      conv_lhs => rw [← hinv]
      exact Measure.bind_apply hU₀_open.measurableSet κ.aemeasurable
    rw [hν_bind]
    have hphi_ge : mS (Metric.ball (vPlus d) ρ) ≤ (mS.map g) U₀ := by
      rw [Measure.map_apply hg_cont.measurable hU₀_open.measurableSet]
      exact measure_mono hρ_sub
    calc ENNReal.ofReal c * mS (Metric.ball (vPlus d) ρ)
        ≤ ENNReal.ofReal c * (mS.map g) U₀ := by gcongr
      _ = ∫⁻ _, ENNReal.ofReal c * (mS.map g) U₀ ∂ν := by
          rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ z, κ z U₀ ∂ν := lintegral_mono fun z ↦ hD_apply z hU₀_open.measurableSet
  have hpos : 0 < ENNReal.ofReal c * mS (Metric.ball (vPlus d) ρ) :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc).ne' hball_pos.ne'
  exact lt_of_lt_of_le hpos (hle_U₀.trans (measure_mono hU₀_sub))

end Papers.arxiv_2602_10949
end
