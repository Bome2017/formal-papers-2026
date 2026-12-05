module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youssef Mroueh, "Barycentric Weak
   Inner-Product Gromov-Wasserstein", arXiv:2608.25145v1, https://arxiv.org/abs/2608.25145v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25145.CompactDuality
public import Papers.arxiv_2608_25145.FiniteOracle
public import Papers.arxiv_2608_25145.Reconstruction

import Papers.arxiv_2608_25145.ProjectionExistence

/-!
# Table 2 Equivalent Formulations and Finite-to-Measure Oracle Bridge

This module formalizes Section 9 (`\label{tab:equivalent-forms}`) of `arXiv:2608.25145`
(*Barycentric Weak Inner-Product Gromov–Wasserstein* by Youssef Mroueh) and constructs the exact
finite-to-measure bridge connecting the finite weak OT oracle (`FiniteOracle.lean`) to the
continuous ridge weak OT envelope, unique optimal maps, and Danskin gradients
(`Reconstruction.lean`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2608.25145».equivalent_forms_p2`,
  `Papers.«arxiv-2608.25145».table_equivalent_forms`: complete Section 9
  (`\label{tab:equivalent-forms}`) equivalent formulations of $\mathrm{wIGW}_{\mathrm{bar}}^2$,
  its compact-support dual, and its ridge weak OT envelope and $u$-dual.
- `Papers.«arxiv-2608.25145».memLp_id_two_finiteProbMeasure`,
  `Papers.«arxiv-2608.25145».secondMomentMatrix_finiteProbMeasure`,
  `Papers.«arxiv-2608.25145».condMeanMap_discreteCouplingMeasure_eq`,
  `Papers.«arxiv-2608.25145».finiteOracleMin_eq_ridgeWOT`: exact identification of finite
  empirical second moments, conditional means, and `finiteOracleMin` with measure-level
  `ridgeWOT` (without requiring injectivity of support points).
- `Papers.«arxiv-2608.25145».finiteRidgeEnvelope`, `Papers.«arxiv-2608.25145».finiteOptPlan`,
  `Papers.«arxiv-2608.25145».finiteOptMean`, `Papers.«arxiv-2608.25145».finiteOptCrossMoment`,
  `Papers.«arxiv-2608.25145».finiteOptSecondMoment`: canonical finite oracle barycenter and
  moment operators, uniqueness of `finiteRowMean` across all minimizers, agreement with
  `ridgeOptMap`, and Danskin partial gradients of `finiteRidgeEnvelope`.
- `Papers.«arxiv-2608.25145».norm_finiteCrossMoment_sub_le`,
  `Papers.«arxiv-2608.25145».norm_finiteSecondMoment_sub_le`,
  `Papers.«arxiv-2608.25145».norm_finiteOptMean_sub_le`: weighted $L^2(\mu)$ moment-operator
  Cauchy–Schwarz / spectral estimates and finite barycentric map Lipschitz sensitivity.

## Source correspondence

- `main.tex`: Section 9 (`\label{tab:equivalent-forms}`, lines
  2333–2395), Section 11.1 (`\label{eq:finite-coupling-moments}`,
  `\label{eq:finite-weak-ot-oracle}`, lines 2514–2642), and Section 11.2 (lines 2795–2942).
- `proofs_appendix_v_4.tex`: Appendix D.1 (lines 1283–1330).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_25145

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### 1. Section 9: Equivalent Formulations (`\label{tab:equivalent-forms}`) -/

/-- General $\mathcal{P}_2$ equivalent formulations of barycentric wIGW and ridge wIGW:
conditional coupling, weak GW aggregated lift, admissible map primal, moment reduction, convex-order
projection of ordinary IGW, and (for $\varepsilon > 0$) ridge weak OT envelope, ridge $u$-dual, and
$O(\varepsilon M_2(\nu))$ regularization bounds. -/
theorem equivalent_forms_p2 {dx dy : ℕ} {μ : Measure (Eucl dx)} {ν : Measure (Eucl dy)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν) :
    ((weakGW (fun x x' : Eucl dx ↦ ⟪x, x'⟫)
        (gwAggregatedLift (fun a b : ℝ ↦ ENNReal.ofReal ((a - b) ^ 2)) barycentricCondRelation)
        μ ν).toReal = wigwSq μ ν) ∧
    (wigwSq μ ν = sInf (wigwLpObj '' admissibleMapSet μ ν)) ∧
    (wigwSq μ ν = sInf (wigwMapObj μ '' { m : Eucl dx → Eucl dy | IsAdmissibleMeanMap μ ν m })) ∧
    (wigwSq μ ν = ‖secondMomentMatrix μ‖ ^ 2 +
      sInf ((fun m : Lp (Eucl dy) 2 μ ↦
        ‖lpSecondMoment m‖ ^ 2 - 2 * ‖lpCrossMoment m‖ ^ 2) '' admissibleMapSet μ ν)) ∧
    (wigwSq μ ν = sInf ((fun η : Measure (Eucl dy) ↦ igwSq μ η) ''
      { η | IsProbabilityMeasure η ∧ MemLp (id : Eucl dy → Eucl dy) 2 η ∧
        ConvexOrder η ν })) ∧
    ∀ {ε : ℝ}, 0 < ε →
      (wigwRidgeSq ε μ ν = ‖secondMomentMatrix μ‖ ^ 2 +
        sInf ((fun A ↦ sSup ((fun B ↦ ridgeEnvelope ε μ ν A B) '' outerBallB ν)) ''
          outerBallA μ ν)) ∧
      (wigwRidgeSq ε μ ν = ‖secondMomentMatrix μ‖ ^ 2 +
        sInf ((fun A ↦ sSup ((fun p : Matrix (Fin dy) (Fin dy) ℝ × (Eucl dy → ℝ) ↦
            ridgeDualFunc ε μ ν A p.1 p.2) '' (outerBallB ν ×ˢ quadConvexPotentials dy))) ''
          outerBallA μ ν)) ∧
      (0 ≤ wigwRidgeSq ε μ ν - wigwSq μ ν ∧
        wigwRidgeSq ε μ ν - wigwSq μ ν ≤ ε * secondMoment ν) := by
  refine ⟨(weakGW_barycentric_eq_wigwSq hμ hν).2, wigwSq_eq_sInf_admissibleMapSet hν,
    wigwSq_eq_sInf_isAdmissibleMeanMap hν, wigwSq_eq_moment_inf hμ hν,
    wigwSq_eq_projection_convexOrder hμ hν, fun {ε} hε ↦ ?_⟩
  obtain ⟨_, _, h3, h4⟩ := ridge_wigw_envelope hμ hν hε
  exact ⟨by linarith, by linarith, wigwRidgeSq_sub_wigwSq_bounds hν hε.le⟩

/-- Complete equivalent formulations under compact supports
$\mathrm{supp}(\mu) \subseteq K_X$ and $\mathrm{supp}(\nu) \subseteq K_Y$: all six views of
$\mathrm{wIGW}_{\mathrm{bar}}^2$ and its ridge version (conditional coupling, map and moments,
convex-order projection, compact $u$-dual and compact weak OT envelope, ridge weak OT envelope, and
ridge $u$-dual). -/
theorem table_equivalent_forms {dx dy : ℕ} {μ : Measure (Eucl dx)} {ν : Measure (Eucl dy)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {KX : Set (Eucl dx)} {KY : Set (Eucl dy)}
    (hKX : IsCompact KX) (hKY : IsCompact KY)
    (hsuppX : μ.support ⊆ KX) (hsuppY : ν.support ⊆ KY) :
    ((weakGW (fun x x' : Eucl dx ↦ ⟪x, x'⟫)
        (gwAggregatedLift (fun a b : ℝ ↦ ENNReal.ofReal ((a - b) ^ 2)) barycentricCondRelation)
        μ ν).toReal = wigwSq μ ν) ∧
    (wigwSq μ ν = sInf (wigwLpObj '' admissibleMapSet μ ν)) ∧
    (wigwSq μ ν = ‖secondMomentMatrix μ‖ ^ 2 +
      sInf ((fun m : Lp (Eucl dy) 2 μ ↦
        ‖lpSecondMoment m‖ ^ 2 - 2 * ‖lpCrossMoment m‖ ^ 2) '' admissibleMapSet μ ν)) ∧
    (wigwSq μ ν = sInf ((fun η : Measure (Eucl dy) ↦ igwSq μ η) ''
      { η | IsProbabilityMeasure η ∧ MemLp (id : Eucl dy → Eucl dy) 2 η ∧
        ConvexOrder η ν })) ∧
    (wigwSq μ ν = ‖secondMomentMatrix μ‖ ^ 2 +
      sInf ((fun A ↦ sSup ((fun p : Matrix (Fin dy) (Fin dy) ℝ × C(convexHull ℝ KY, ℝ) ↦
          compactDualFunc KY μ ν A p.1 p.2) ''
        (compactBallB KY ×ˢ compactConvexPotentials KY))) '' compactBallA KX KY)) ∧
    (wigwSq μ ν = ‖secondMomentMatrix μ‖ ^ 2 +
      sInf ((fun A ↦ sSup ((fun B ↦
          2 * ‖A‖ ^ 2 - ‖B‖ ^ 2 + compactWOTBlock μ ν A B) '' compactBallB KY)) ''
        compactBallA KX KY)) ∧
    ∀ {ε : ℝ}, 0 < ε →
      (wigwRidgeSq ε μ ν = ‖secondMomentMatrix μ‖ ^ 2 +
        sInf ((fun A ↦ sSup ((fun B ↦ ridgeEnvelope ε μ ν A B) '' outerBallB ν)) ''
          outerBallA μ ν)) ∧
      (wigwRidgeSq ε μ ν = ‖secondMomentMatrix μ‖ ^ 2 +
        sInf ((fun A ↦ sSup ((fun p : Matrix (Fin dy) (Fin dy) ℝ × (Eucl dy → ℝ) ↦
            ridgeDualFunc ε μ ν A p.1 p.2) '' (outerBallB ν ×ˢ quadConvexPotentials dy))) ''
          outerBallA μ ν)) := by
  have hμ := (memLp_id_two_of_support_subset_isCompact hKX hsuppX).2.2.1
  have hν := (memLp_id_two_of_support_subset_isCompact hKY hsuppY).2.2.1
  obtain ⟨h1, h2, _, h4, h5, h6⟩ := equivalent_forms_p2 hμ hν
  refine ⟨h1, h2, h4, h5, wigwSq_compact_dual hKX hKY hsuppX hsuppY,
    wigwSq_compact_wot_envelope hKX hKY hsuppX hsuppY, fun {ε} hε ↦ ?_⟩
  exact ⟨(h6 hε).1, (h6 hε).2.1⟩

/-! ### 2. Finite Empirical Measures, Discrete Couplings, and Fiber Averaging -/

/-- Square-integrability of `id` under `finiteProbMeasure x a` when `IsWeightVec a`. -/
theorem memLp_id_two_finiteProbMeasure {n d : ℕ} (x : Fin n → Eucl d) {a : Fin n → ℝ}
    (ha : IsWeightVec a) :
    MemLp (id : Eucl d → Eucl d) 2 (finiteProbMeasure x a) :=
  let _ := isProbabilityMeasure_finiteProbMeasure x ha
  (memLp_id_two_iff_hasFiniteMoment (ρ := finiteProbMeasure x a)).mpr
    (ha.hasFiniteMoment_finiteProbMeasure x 2)

/-- Second-moment matrix of `finiteProbMeasure x a` equals $\sum_i a_i x_i x_i^\top$. -/
theorem secondMomentMatrix_finiteProbMeasure {n d : ℕ} (x : Fin n → Eucl d) {a : Fin n → ℝ}
    (ha : ∀ i, 0 ≤ a i) :
    secondMomentMatrix (finiteProbMeasure x a) = ∑ i : Fin n, a i • vecOuter (x i) (x i) := by
  ext r s
  simp [secondMomentMatrix_apply, integral_finiteProbMeasure x ha, Matrix.sum_apply, smul_eq_mul]

private lemma isDiscreteCoupling_iff_mem_transportPolytope {n p : ℕ} (a : Fin n → ℝ)
    (b : Fin p → ℝ) (P : Matrix (Fin n) (Fin p) ℝ) :
    IsDiscreteCoupling a b (fun i j ↦ P i j) ↔ P ∈ Matrix.transportPolytope a b := by
  rw [Matrix.mem_transportPolytope, Matrix.hasMarginals_def, isDiscreteCoupling_iff]

private lemma mem_transportPolytope_prod {n p : ℕ} {a : Fin n → ℝ} {b : Fin p → ℝ}
    (ha : IsWeightVec a) (hb : IsWeightVec b) :
    Matrix.of (fun i j ↦ a i * b j) ∈ Matrix.transportPolytope a b :=
  (isDiscreteCoupling_iff_mem_transportPolytope a b _).mp (isDiscreteCoupling_mul ha hb)

private def fiberAveragePlan {n p dx : ℕ} [DecidableEq (Eucl dx)] (x : Fin n → Eucl dx)
    (a : Fin n → ℝ) (P : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin n) (Fin p) ℝ :=
  Matrix.of fun i j ↦
    (a i / ∑ i' ∈ Finset.univ.filter (fun i' ↦ x i' = x i), a i') *
      ∑ i' ∈ Finset.univ.filter (fun i' ↦ x i' = x i), P i' j

private lemma fiberAveragePlan_mem_transportPolytope {n p dx : ℕ} [DecidableEq (Eucl dx)]
    (x : Fin n → Eucl dx) {a : Fin n → ℝ} {b : Fin p → ℝ} (ha_pos : ∀ i, 0 < a i)
    {P : Matrix (Fin n) (Fin p) ℝ} (hP : P ∈ Matrix.transportPolytope a b) :
    fiberAveragePlan x a P ∈ Matrix.transportPolytope a b := by
  obtain ⟨hP_nn, hP_marg⟩ := Matrix.mem_transportPolytope.mp hP
  obtain ⟨hP_row, hP_col⟩ := (Matrix.hasMarginals_def P a b).mp hP_marg
  let fib : Fin n → Finset (Fin n) := fun i ↦ Finset.univ.filter (fun i' ↦ x i' = x i)
  let SX : Fin n → ℝ := fun i ↦ ∑ i' ∈ fib i, a i'
  have hSX_pos : ∀ i, 0 < SX i := fun i ↦
    lt_of_lt_of_le (ha_pos i) (Finset.single_le_sum (fun i' _ ↦ (ha_pos i').le)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩))
  rw [Matrix.mem_transportPolytope, Matrix.hasMarginals_def]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · dsimp only [fiberAveragePlan, Matrix.of_apply]
    exact mul_nonneg (div_nonneg (ha_pos i).le (hSX_pos i).le)
      (Finset.sum_nonneg fun i' _ ↦ hP_nn i' j)
  · simp only [fiberAveragePlan, Matrix.of_apply, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hsum : (∑ i' ∈ fib i, ∑ j : Fin p, P i' j) = SX i :=
      Finset.sum_congr rfl fun i' _ ↦ hP_row i'
    change (a i / SX i) * (∑ i' ∈ fib i, ∑ j : Fin p, P i' j) = a i
    rw [hsum, div_mul_cancel₀ _ (hSX_pos i).ne']
  · simp only [fiberAveragePlan, Matrix.of_apply]
    let imgX : Finset (Eucl dx) := Finset.univ.image x
    let fibC : Eucl dx → Finset (Fin n) := fun c ↦ Finset.univ.filter (fun i' ↦ x i' = c)
    have hfib_eq : ∀ c ∈ imgX, ∀ i ∈ fibC c,
        (a i / ∑ i' ∈ fib i, a i') * (∑ i' ∈ fib i, P i' j) =
          (a i / ∑ i' ∈ fibC c, a i') * (∑ i' ∈ fibC c, P i' j) := fun c _ i hi ↦ by
      have hxc : x i = c := (Finset.mem_filter.mp hi).2
      have hfeq : fib i = fibC c := by ext i'; simp [fib, fibC, hxc]
      rw [hfeq]
    rw [← Finset.sum_fiberwise_of_maps_to (g := x) (t := imgX)
      (fun i _ ↦ Finset.mem_image_of_mem x (Finset.mem_univ i))]
    have hblock : ∀ c ∈ imgX,
        (∑ i ∈ fibC c, (a i / ∑ i' ∈ fib i, a i') * (∑ i' ∈ fib i, P i' j)) =
          ∑ i' ∈ fibC c, P i' j := fun c hc ↦ by
      rw [Finset.sum_congr rfl (hfib_eq c hc), ← Finset.sum_mul, ← Finset.sum_div]
      obtain ⟨i₀, hi₀⟩ := Finset.mem_image.mp hc
      have hpos : 0 < ∑ i' ∈ fibC c, a i' :=
        lt_of_lt_of_le (ha_pos i₀) (Finset.single_le_sum (fun i' _ ↦ (ha_pos i').le)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀.2⟩))
      rw [div_self hpos.ne', one_mul]
    rw [Finset.sum_congr rfl hblock, Finset.sum_fiberwise_of_maps_to (g := x) (t := imgX)
      (fun i _ ↦ Finset.mem_image_of_mem x (Finset.mem_univ i)), hP_col j]

private lemma finiteRowMean_fiberAveragePlan {n p dx dy : ℕ} [DecidableEq (Eucl dx)]
    (x : Fin n → Eucl dx) {a : Fin n → ℝ} (y : Fin p → Eucl dy) (ha_pos : ∀ i, 0 < a i)
    (P : Matrix (Fin n) (Fin p) ℝ) (i : Fin n) :
    let fib := Finset.univ.filter (fun i' ↦ x i' = x i)
    finiteRowMean a y (fiberAveragePlan x a P) i =
      (∑ i' ∈ fib, a i')⁻¹ • ∑ i' ∈ fib, a i' • finiteRowMean a y P i' := by
  dsimp only
  set fib := Finset.univ.filter (fun i' : Fin n ↦ x i' = x i)
  set SX := ∑ i' ∈ fib, a i'
  have hSX_pos : 0 < SX := lt_of_lt_of_le (ha_pos i)
    (Finset.single_le_sum (fun i' _ ↦ (ha_pos i').le)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩))
  ext s
  simp only [finiteRowMean_apply, fiberAveragePlan, Matrix.of_apply, PiLp.smul_apply,
    WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
  change (a i)⁻¹ * ∑ j : Fin p, ((a i / SX) * ∑ i' ∈ fib, P i' j) * y j s =
    SX⁻¹ * ∑ i' ∈ fib, a i' * ((a i')⁻¹ * ∑ j : Fin p, P i' j * y j s)
  have hlhs : (a i)⁻¹ * ∑ j : Fin p, ((a i / SX) * ∑ i' ∈ fib, P i' j) * y j s =
      SX⁻¹ * ∑ i' ∈ fib, ∑ j : Fin p, P i' j * y j s := by
    have hterm : (∑ j : Fin p, ((a i / SX) * ∑ i' ∈ fib, P i' j) * y j s) =
        (a i / SX) * ∑ i' ∈ fib, ∑ j : Fin p, P i' j * y j s := by
      calc (∑ j : Fin p, ((a i / SX) * ∑ i' ∈ fib, P i' j) * y j s)
          = ∑ j : Fin p, (a i / SX) * ∑ i' ∈ fib, P i' j * y j s := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
        _ = (a i / SX) * ∑ j : Fin p, ∑ i' ∈ fib, P i' j * y j s :=
            (Finset.mul_sum _ _ _).symm
        _ = (a i / SX) * ∑ i' ∈ fib, ∑ j : Fin p, P i' j * y j s := by rw [Finset.sum_comm]
    rw [hterm]
    have ha_ne : a i ≠ 0 := (ha_pos i).ne'
    have hSX_ne : SX ≠ 0 := hSX_pos.ne'
    field_simp [ha_ne, hSX_ne]
  have hrhs : SX⁻¹ * ∑ i' ∈ fib, a i' * ((a i')⁻¹ * ∑ j : Fin p, P i' j * y j s) =
      SX⁻¹ * ∑ i' ∈ fib, ∑ j : Fin p, P i' j * y j s := by
    congr 1; refine Finset.sum_congr rfl fun i' _ ↦ ?_
    rw [← mul_assoc, mul_inv_cancel₀ (ha_pos i').ne', one_mul]
  exact hlhs.trans hrhs.symm

/-- Exact formula for `condMeanMap (discreteCouplingMeasure x y P) (x i)` as the fiber average of
`finiteRowMean a y P`, specializing to `finiteRowMean a y P i` when `x` is injective. -/
theorem condMeanMap_discreteCouplingMeasure_eq {n p dx dy : ℕ} (x : Fin n → Eucl dx)
    {a : Fin n → ℝ} {b : Fin p → ℝ} (ha_pos : ∀ i, 0 < a i) (ha : IsWeightVec a)
    (hb : IsWeightVec b) (y : Fin p → Eucl dy) {P : Matrix (Fin n) (Fin p) ℝ}
    (hP : P ∈ Matrix.transportPolytope a b) :
    let _ := Classical.decEq (Eucl dx)
    let π := discreteCouplingMeasure x y (fun i j ↦ P i j)
    (∀ i, condMeanMap π (x i) =
      (∑ i' ∈ Finset.univ.filter (fun i' ↦ x i' = x i), a i')⁻¹ •
        ∑ i' ∈ Finset.univ.filter (fun i' ↦ x i' = x i), a i' • finiteRowMean a y P i') ∧
    (Function.Injective x → ∀ i, condMeanMap π (x i) = finiteRowMean a y P i) := by
  let _ := Classical.decEq (Eucl dx)
  dsimp only
  let W : Fin n → Fin p → ℝ := fun i j ↦ P i j
  change (∀ i, condMeanMap (discreteCouplingMeasure x y W) (x i) = _) ∧ _
  set π := discreteCouplingMeasure x y W
  have hP_cpl : IsDiscreteCoupling a b W :=
    (isDiscreteCoupling_iff_mem_transportPolytope a b P).mpr hP
  have hπ_cpl := isCoupling_discreteCouplingMeasure x y hP_cpl
  let _ : IsProbabilityMeasure (finiteProbMeasure x a) :=
    isProbabilityMeasure_finiteProbMeasure x ha
  let _ : IsProbabilityMeasure (finiteProbMeasure y b) :=
    isProbabilityMeasure_finiteProbMeasure y hb
  let _ : IsProbabilityMeasure π := hπ_cpl.isProbabilityMeasure
  have ha_nn : ∀ i, 0 ≤ a i := fun i ↦ (ha_pos i).le
  have hcond : ∀ i, condMeanMap π (x i) =
      (∑ i' ∈ Finset.univ.filter (fun i' ↦ x i' = x i), a i')⁻¹ •
        ∑ i' ∈ Finset.univ.filter (fun i' ↦ x i' = x i), a i' • finiteRowMean a y P i' := by
    intro i
    set fib := Finset.univ.filter (fun i' : Fin n ↦ x i' = x i)
    set SX := ∑ i' ∈ fib, a i'
    have hSX_pos : 0 < SX := lt_of_lt_of_le (ha_pos i)
      (Finset.single_le_sum (fun i' _ ↦ ha_nn i') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩))
    have hfst : π.fst {x i} = ENNReal.ofReal SX := by
      rw [hπ_cpl.fst_eq, finiteProbMeasure_apply_of_measurableSingletonClass,
        ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ha_nn _), Finset.sum_filter]
      refine Finset.sum_congr rfl fun i' _ ↦ ?_
      by_cases hi' : x i' = x i <;> simp [hi']
    have hfst_ne : π.fst {x i} ≠ 0 := by rw [hfst]; simp [hSX_pos]
    have hker : π.condKernel (x i) =
        finiteProbMeasure y (fun j ↦ SX⁻¹ * ∑ i' ∈ fib, W i' j) := by
      ext s hs
      rw [Measure.condKernel_apply_of_ne_zero hfst_ne, hfst]
      have hπ_rect : π ({x i} ×ˢ s) =
          ENNReal.ofReal (∑ j : Fin p, (∑ i' ∈ fib, W i' j) * s.indicator 1 (y j)) := by
        have h1 : discreteCouplingMeasure x y W ({x i} ×ˢ s) =
            ∑ i' : Fin n, ∑ j : Fin p, ENNReal.ofReal (W i' j) *
              (({x i} ×ˢ s) : Set (Eucl dx × Eucl dy)).indicator 1 (x i', y j) := by
          rw [discreteCouplingMeasure_eq_finiteProbMeasure,
            finiteProbMeasure_apply_of_measurableSingletonClass, Fintype.sum_prod_type]
        rw [h1]
        have h2 : (∑ i' : Fin n, ∑ j : Fin p, ENNReal.ofReal (W i' j) *
              (({x i} ×ˢ s) : Set (Eucl dx × Eucl dy)).indicator 1 (x i', y j)) =
            ∑ j : Fin p, (∑ i' ∈ fib, ENNReal.ofReal (W i' j)) * s.indicator 1 (y j) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul, Finset.sum_filter]; refine Finset.sum_congr rfl fun i' _ ↦ ?_
          by_cases hxi : x i' = x i <;> by_cases hyj : y j ∈ s <;> simp [hxi, hyj]
        rw [h2, ENNReal.ofReal_sum_of_nonneg
            (f := fun j ↦ (∑ i' ∈ fib, W i' j) * s.indicator 1 (y j))
            (fun j _ ↦ mul_nonneg (Finset.sum_nonneg fun i' _ ↦ hP_cpl.nonneg i' j)
              (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [ENNReal.ofReal_mul (Finset.sum_nonneg fun i' _ ↦ hP_cpl.nonneg i' j),
          ENNReal.ofReal_sum_of_nonneg (fun i' _ ↦ hP_cpl.nonneg i' j)]
        by_cases hyj : y j ∈ s <;> simp [hyj]
      rw [hπ_rect, finiteProbMeasure_apply y _ hs,
        ← ENNReal.ofReal_inv_of_pos hSX_pos,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hSX_pos.le), Finset.mul_sum,
        ENNReal.ofReal_sum_of_nonneg
          (f := fun j ↦ SX⁻¹ * ((∑ i' ∈ fib, W i' j) * s.indicator 1 (y j)))
          (fun j _ ↦ mul_nonneg (inv_nonneg.mpr hSX_pos.le)
            (mul_nonneg (Finset.sum_nonneg fun i' _ ↦ hP_cpl.nonneg i' j)
              (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_assoc, ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hSX_pos.le)
        (Finset.sum_nonneg fun i' _ ↦ hP_cpl.nonneg i' j))]
      by_cases hyj : y j ∈ s <;> simp [hyj]
    rw [condMeanMap_apply, hker, integral_finiteProbMeasure y fun j ↦
      mul_nonneg (inv_nonneg.mpr hSX_pos.le) (Finset.sum_nonneg fun i' _ ↦ hP_cpl.nonneg i' j)]
    ext r
    simp only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, finiteRowMean_apply]
    change (∑ j : Fin p, (SX⁻¹ * ∑ i' ∈ fib, W i' j) * y j r) =
      SX⁻¹ * ∑ i' ∈ fib, a i' * ((a i')⁻¹ * ∑ j : Fin p, W i' j * y j r)
    have hswap : (∑ j : Fin p, (SX⁻¹ * ∑ i' ∈ fib, W i' j) * y j r) =
        SX⁻¹ * ∑ i' ∈ fib, ∑ j : Fin p, W i' j * y j r := by
      calc (∑ j : Fin p, (SX⁻¹ * ∑ i' ∈ fib, W i' j) * y j r)
          = ∑ j : Fin p, SX⁻¹ * ∑ i' ∈ fib, W i' j * y j r := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
        _ = SX⁻¹ * ∑ j : Fin p, ∑ i' ∈ fib, W i' j * y j r := (Finset.mul_sum _ _ _).symm
        _ = SX⁻¹ * ∑ i' ∈ fib, ∑ j : Fin p, W i' j * y j r := by rw [Finset.sum_comm]
    have hcancel : (∑ i' ∈ fib, a i' * ((a i')⁻¹ * ∑ j : Fin p, W i' j * y j r)) =
        ∑ i' ∈ fib, ∑ j : Fin p, W i' j * y j r :=
      Finset.sum_congr rfl fun i' _ ↦ by rw [← mul_assoc, mul_inv_cancel₀ (ha_pos i').ne', one_mul]
    rw [hswap, hcancel]
  refine ⟨hcond, fun hinj i ↦ ?_⟩
  have hfib : Finset.univ.filter (fun i' ↦ x i' = x i) = {i} := by
    ext i'; simp [hinj.eq_iff]
  rw [hcond i, hfib, Finset.sum_singleton, Finset.sum_singleton, smul_smul,
    inv_mul_cancel₀ (ha_pos i).ne', one_smul]

private lemma inner_symmetrize_toEuclideanLin {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (v : Eucl d) :
    ⟪v, ((1 / 2 : ℝ) • (B + Bᵀ)).toEuclideanLin v⟫ = ⟪v, B.toEuclideanLin v⟫ := by
  have htr : ⟪v, Bᵀ.toEuclideanLin v⟫ = ⟪v, B.toEuclideanLin v⟫ := by
    simp only [eucl_inner_eq_sum, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, real_inner_smul_right,
    inner_add_right, htr]
  ring

private lemma ridgeCost_symmetrize {dx dy : ℕ} (ε : ℝ) (A : Matrix (Fin dx) (Fin dy) ℝ)
    (B : Matrix (Fin dy) (Fin dy) ℝ) (x : Eucl dx) (z : Eucl dy) :
    ridgeCost ε A ((1 / 2 : ℝ) • (B + Bᵀ)) x z = ridgeCost ε A B x z := by
  have hone : (1 : Matrix (Fin dy) (Fin dy) ℝ).toEuclideanLin z = z := by simp
  have hinner : ⟪z, (ridgeMatrix ((1 / 2 : ℝ) • (B + Bᵀ)) ε).toEuclideanLin z⟫ =
      ⟪z, (ridgeMatrix B ε).toEuclideanLin z⟫ := by
    simp only [ridgeMatrix_def, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      hone, inner_add_right, real_inner_smul_right]
    have hsym := inner_symmetrize_toEuclideanLin B z
    simp only [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, real_inner_smul_right,
      inner_add_right] at hsym
    rw [hsym]
  simp only [ridgeCost_def, hinner]

private lemma finiteOracleObj_fiber_excess {n p dx dy : ℕ} [DecidableEq (Eucl dx)]
    (ε : ℝ) (A : Matrix (Fin dx) (Fin dy) ℝ) {B : Matrix (Fin dy) (Fin dy) ℝ} (hB : B.IsHermitian)
    (x : Fin n → Eucl dx) {a : Fin n → ℝ} (ha_pos : ∀ i, 0 < a i) (y : Fin p → Eucl dy)
    (P : Matrix (Fin n) (Fin p) ℝ) :
    let P_avg := fiberAveragePlan x a P
    finiteOracleObj ε A B x a y P - finiteOracleObj ε A B x a y P_avg =
      ∑ i : Fin n, a i * ⟪finiteRowMean a y P i - finiteRowMean a y P_avg i,
        (ridgeMatrix B ε).toEuclideanLin
          (finiteRowMean a y P i - finiteRowMean a y P_avg i)⟫ := by
  intro P_avg
  set C := ridgeMatrix B ε
  have hC : C.IsHermitian := isHermitian_ridgeMatrix hB ε
  have hC_sym : ∀ u v : Eucl dy, ⟪u, C.toEuclideanLin v⟫ = ⟪C.toEuclideanLin u, v⟫ := fun u v ↦ by
    simp only [eucl_inner_eq_sum, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    have hCs : C s r = C r s := congrArg (fun M : Matrix (Fin dy) (Fin dy) ℝ ↦ M r s) hC
    rw [hCs]; ring
  set m := finiteRowMean a y P
  set mbar := finiteRowMean a y P_avg
  set d : Fin n → Eucl dy := fun i ↦ m i - mbar i
  have hterm : ∀ i : Fin n,
      a i * ridgeCost ε A B (x i) (m i) - a i * ridgeCost ε A B (x i) (mbar i) =
        a i * ⟪d i, C.toEuclideanLin (d i)⟫ +
          2 * ⟪a i • d i, C.toEuclideanLin (mbar i) - (2 : ℝ) • Aᵀ.toEuclideanLin (x i)⟫ :=
    fun i ↦ by
      have hm : m i = mbar i + d i := by simp [d]
      have h1 : ridgeCost ε A B (x i) (m i) =
          ⟪mbar i, C.toEuclideanLin (mbar i)⟫ + 2 * ⟪d i, C.toEuclideanLin (mbar i)⟫ +
            ⟪d i, C.toEuclideanLin (d i)⟫ -
            4 * (⟪mbar i, Aᵀ.toEuclideanLin (x i)⟫ + ⟪d i, Aᵀ.toEuclideanLin (x i)⟫) := by
        rw [ridgeCost_def, hm]
        change ⟪mbar i + d i, C.toEuclideanLin (mbar i + d i)⟫ -
          4 * ⟪mbar i + d i, Aᵀ.toEuclideanLin (x i)⟫ = _
        rw [map_add, inner_add_left, inner_add_right, inner_add_right, inner_add_left,
          hC_sym (mbar i) (d i), real_inner_comm (C.toEuclideanLin (mbar i)) (d i)]
        ring
      have h2 : ridgeCost ε A B (x i) (mbar i) =
          ⟪mbar i, C.toEuclideanLin (mbar i)⟫ - 4 * ⟪mbar i, Aᵀ.toEuclideanLin (x i)⟫ := by
        rw [ridgeCost_def]
      have h3 : ⟪a i • d i, C.toEuclideanLin (mbar i) - (2 : ℝ) • Aᵀ.toEuclideanLin (x i)⟫ =
          a i * (⟪d i, C.toEuclideanLin (mbar i)⟫ - 2 * ⟪d i, Aᵀ.toEuclideanLin (x i)⟫) := by
        rw [real_inner_smul_left, inner_sub_right, real_inner_smul_right]
      rw [h1, h2, h3]; ring
  rw [finiteOracleObj_def, finiteOracleObj_def, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib]
  have hcross_zero :
      (∑ i : Fin n,
        2 * ⟪a i • d i, C.toEuclideanLin (mbar i) - (2 : ℝ) • Aᵀ.toEuclideanLin (x i)⟫) = 0 := by
    rw [← Finset.mul_sum]
    set imgX : Finset (Eucl dx) := Finset.univ.image x
    rw [← Finset.sum_fiberwise_of_maps_to (g := x) (t := imgX)
      (fun i _ ↦ Finset.mem_image_of_mem x (Finset.mem_univ i))]
    have hfib_zero : ∀ c ∈ imgX,
        (∑ i ∈ Finset.univ.filter (fun i' ↦ x i' = c),
          ⟪a i • d i, C.toEuclideanLin (mbar i) - (2 : ℝ) • Aᵀ.toEuclideanLin (x i)⟫) = 0 := by
      intro c hc
      obtain ⟨i₀, hi₀⟩ := Finset.mem_image.mp hc
      set fib := Finset.univ.filter (fun i' : Fin n ↦ x i' = c)
      have hmbar_eq : ∀ i ∈ fib,
          Finset.univ.filter (fun i' ↦ x i' = x i) = fib := fun i hi ↦ by
        ext i'; simp [fib, (Finset.mem_filter.mp hi).2]
      have hmbar₀_eq : Finset.univ.filter (fun i' ↦ x i' = x i₀) = fib := by
        ext i'; simp [fib, hi₀.2]
      have hmbar_const : ∀ i ∈ fib, mbar i = mbar i₀ := fun i hi ↦ by
        change finiteRowMean a y (fiberAveragePlan x a P) i =
          finiteRowMean a y (fiberAveragePlan x a P) i₀
        rw [finiteRowMean_fiberAveragePlan x y ha_pos P i,
          finiteRowMean_fiberAveragePlan x y ha_pos P i₀, hmbar_eq i hi, hmbar₀_eq]
      have hconst : ∀ i ∈ fib,
          ⟪a i • d i, C.toEuclideanLin (mbar i) - (2 : ℝ) • Aᵀ.toEuclideanLin (x i)⟫ =
            ⟪a i • d i, C.toEuclideanLin (mbar i₀) - (2 : ℝ) • Aᵀ.toEuclideanLin c⟫ :=
        fun i hi ↦ by rw [hmbar_const i hi, (Finset.mem_filter.mp hi).2]
      rw [Finset.sum_congr rfl hconst, ← sum_inner]
      have hd_sum : (∑ i ∈ fib, a i • d i) = 0 := by
        simp only [d, smul_sub, Finset.sum_sub_distrib]
        have hm_sum : (∑ i ∈ fib, a i • mbar i) = (∑ i ∈ fib, a i) • mbar i₀ := by
          rw [Finset.sum_congr rfl fun i hi ↦ congrArg (a i • ·) (hmbar_const i hi),
            ← Finset.sum_smul]
        have hmbar₀ : mbar i₀ = (∑ i ∈ fib, a i)⁻¹ • ∑ i ∈ fib, a i • m i := by
          change finiteRowMean a y (fiberAveragePlan x a P) i₀ = _
          rw [finiteRowMean_fiberAveragePlan x y ha_pos P i₀, hmbar₀_eq]
        have hSX_pos : 0 < ∑ i ∈ fib, a i :=
          lt_of_lt_of_le (ha_pos i₀) (Finset.single_le_sum (fun i' _ ↦ (ha_pos i').le)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀.2⟩))
        rw [hm_sum, hmbar₀, smul_smul, mul_inv_cancel₀ hSX_pos.ne', one_smul, sub_self]
      rw [hd_sum, inner_zero_left]
    rw [Finset.sum_eq_zero hfib_zero, mul_zero]
  rw [hcross_zero, add_zero]

private lemma finiteOracleMin_eq_ridgeWOT_of_nonneg {n p dx dy : ℕ} {ε : ℝ}
    (A : Matrix (Fin dx) (Fin dy) ℝ) {B : Matrix (Fin dy) (Fin dy) ℝ}
    (hB_nn : ∀ z : Eucl dy, 0 ≤ ⟪z, (ridgeMatrix B ε).toEuclideanLin z⟫)
    (x : Fin n → Eucl dx) {a : Fin n → ℝ} {b : Fin p → ℝ}
    (ha_pos : ∀ i, 0 < a i) (ha : IsWeightVec a) (hb : IsWeightVec b) (y : Fin p → Eucl dy) :
    finiteOracleMin ε A B x a y b =
      ridgeWOT ε A B (finiteProbMeasure x a) (finiteProbMeasure y b) := by
  let _ := Classical.decEq (Eucl dx)
  set μ := finiteProbMeasure x a
  set ν := finiteProbMeasure y b
  set Bs : Matrix (Fin dy) (Fin dy) ℝ := (1 / 2 : ℝ) • (B + Bᵀ)
  have ha_nn : ∀ i, 0 ≤ a i := fun i ↦ (ha_pos i).le
  have hobj_sym : ∀ P, finiteOracleObj ε A B x a y P = finiteOracleObj ε A Bs x a y P :=
    fun P ↦ by
      rw [finiteOracleObj_def, finiteOracleObj_def]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [ridgeCost_symmetrize]
  have hle_avg : ∀ P ∈ Matrix.transportPolytope a b,
      finiteOracleObj ε A B x a y (fiberAveragePlan x a P) ≤ finiteOracleObj ε A B x a y P :=
    fun P _ ↦ by
      have hex := finiteOracleObj_fiber_excess ε A (isHermitian_symmetrize B) x ha_pos y P
      have hnn : 0 ≤ ∑ i : Fin n, a i * ⟪finiteRowMean a y P i -
            finiteRowMean a y (fiberAveragePlan x a P) i,
          (ridgeMatrix Bs ε).toEuclideanLin
            (finiteRowMean a y P i - finiteRowMean a y (fiberAveragePlan x a P) i)⟫ := by
        refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha_nn i) ?_
        have hone : ∀ z : Eucl dy, (1 : Matrix (Fin dy) (Fin dy) ℝ).toEuclideanLin z = z :=
          fun z ↦ by simp
        have heq : ⟪finiteRowMean a y P i - finiteRowMean a y (fiberAveragePlan x a P) i,
              (ridgeMatrix Bs ε).toEuclideanLin
                (finiteRowMean a y P i - finiteRowMean a y (fiberAveragePlan x a P) i)⟫ =
            ⟪finiteRowMean a y P i - finiteRowMean a y (fiberAveragePlan x a P) i,
              (ridgeMatrix B ε).toEuclideanLin
                (finiteRowMean a y P i - finiteRowMean a y (fiberAveragePlan x a P) i)⟫ := by
          simp only [ridgeMatrix_def, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
            hone, inner_add_right, real_inner_smul_right]
          congr 1; congr 1
          exact inner_symmetrize_toEuclideanLin B _
        rw [heq]; exact hB_nn _
      rw [hobj_sym P, hobj_sym (fiberAveragePlan x a P)]; linarith
  have hint_avg : ∀ P ∈ Matrix.transportPolytope a b,
      (∫ z, ridgeCost ε A B z (condMeanMap (discreteCouplingMeasure x y (fun i j ↦ P i j)) z) ∂μ) =
        finiteOracleObj ε A B x a y (fiberAveragePlan x a P) := fun P hP ↦ by
    rw [integral_finiteProbMeasure _ ha_nn, finiteOracleObj_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_eq_mul, (condMeanMap_discreteCouplingMeasure_eq x ha_pos ha hb y hP).1 i,
      finiteRowMean_fiberAveragePlan x y ha_pos P i]
  have hprod_cpl : TauCeti.IsCoupling
      (discreteCouplingMeasure x y (fun i j ↦ (Matrix.of (fun i j ↦ a i * b j)) i j)) μ ν :=
    isCoupling_discreteCouplingMeasure x y (isDiscreteCoupling_mul ha hb)
  have hbdd_fin : BddBelow (finiteOracleObj ε A B x a y '' Matrix.transportPolytope a b) := by
    have hcomp : IsCompact (Matrix.transportPolytope a b) :=
      (show Matrix.transportPolytope a b = { P | (∀ i j, 0 ≤ P i j) ∧ Matrix.HasMarginals P a b }
        from Set.ext fun _ ↦ Matrix.mem_transportPolytope) ▸
        Matrix.isCompact_setOf_nonneg_hasMarginals a b
    exact hcomp.bddBelow_image (continuous_finiteOracleObj ε A B x a y).continuousOn
  have hbdd_wot : BddBelow ((fun π : Measure (Eucl dx × Eucl dy) ↦
      ∫ z, ridgeCost ε A B z (condMeanMap π z) ∂μ) '' { π | TauCeti.IsCoupling π μ ν }) := by
    refine ⟨sInf (finiteOracleObj ε A B x a y '' Matrix.transportPolytope a b), ?_⟩
    rintro _ ⟨π, hπ, rfl⟩
    obtain ⟨W, hW_cpl, rfl⟩ := exists_isDiscreteCoupling_discreteCouplingMeasure_eq x y ha hb hπ
    let P : Matrix (Fin n) (Fin p) ℝ := Matrix.of W
    have hP : P ∈ Matrix.transportPolytope a b :=
      (isDiscreteCoupling_iff_mem_transportPolytope a b P).mp hW_cpl
    have hπ_eq : discreteCouplingMeasure x y W =
        discreteCouplingMeasure x y (fun i j ↦ P i j) := rfl
    dsimp only; rw [hπ_eq, hint_avg P hP]
    exact csInf_le hbdd_fin ⟨fiberAveragePlan x a P,
      fiberAveragePlan_mem_transportPolytope x ha_pos hP, rfl⟩
  rw [finiteOracleMin_def, ridgeWOT_def, barycentricWOTCost_def]
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨_, _, hprod_cpl, rfl⟩ ?_
    rintro _ ⟨π, hπ, rfl⟩
    obtain ⟨W, hW_cpl, rfl⟩ := exists_isDiscreteCoupling_discreteCouplingMeasure_eq x y ha hb hπ
    let P : Matrix (Fin n) (Fin p) ℝ := Matrix.of W
    have hP : P ∈ Matrix.transportPolytope a b :=
      (isDiscreteCoupling_iff_mem_transportPolytope a b P).mp hW_cpl
    have hπ_eq : discreteCouplingMeasure x y W =
        discreteCouplingMeasure x y (fun i j ↦ P i j) := rfl
    dsimp only; rw [hπ_eq, hint_avg P hP]
    exact csInf_le hbdd_fin ⟨fiberAveragePlan x a P,
      fiberAveragePlan_mem_transportPolytope x ha_pos hP, rfl⟩
  · refine le_csInf ⟨_, _, mem_transportPolytope_prod ha hb, rfl⟩ ?_
    rintro _ ⟨P, hP, rfl⟩
    have hP_cpl : IsDiscreteCoupling a b (fun i j ↦ P i j) :=
      (isDiscreteCoupling_iff_mem_transportPolytope a b P).mpr hP
    exact (csInf_le hbdd_wot ⟨_, isCoupling_discreteCouplingMeasure x y hP_cpl, rfl⟩).trans
      ((hint_avg P hP).trans_le (hle_avg P hP))

/-- Unconditional identification of the finite weak OT oracle value `finiteOracleMin` with
`ridgeWOT` on `finiteProbMeasure x a` and `finiteProbMeasure y b` (without assuming `x` is
injective). -/
theorem finiteOracleMin_eq_ridgeWOT {n p dx dy : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (A : Matrix (Fin dx) (Fin dy) ℝ) {B : Matrix (Fin dy) (Fin dy) ℝ} (hB : B.PosSemidef)
    (x : Fin n → Eucl dx) {a : Fin n → ℝ} {b : Fin p → ℝ}
    (ha_pos : ∀ i, 0 < a i) (ha : IsWeightVec a) (hb : IsWeightVec b) (y : Fin p → Eucl dy) :
    finiteOracleMin ε A B x a y b =
      ridgeWOT ε A B (finiteProbMeasure x a) (finiteProbMeasure y b) := by
  refine finiteOracleMin_eq_ridgeWOT_of_nonneg A (fun z ↦ ?_) x ha_pos ha hb y
  have hone : (1 : Matrix (Fin dy) (Fin dy) ℝ).toEuclideanLin z = z := by simp
  rw [ridgeMatrix_def, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, hone, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  exact add_nonneg (mul_nonneg zero_le_two (inner_toEuclideanLin_nonneg_of_posSemidef hB z))
    (mul_nonneg hε (sq_nonneg _))

/-! ### 3. Canonical Finite Oracle Minimizer, Uniqueness, Sensitivity, and Danskin Gradients -/

/-- Finite outer ridge envelope $F_\varepsilon(A, B) = 2 \lVert A \rVert_F^2 - \lVert B \rVert_F^2
+ \min_{P \in \Pi(a, b)} f_{A, B}(P)$. -/
def finiteRidgeEnvelope {n p dx dy : ℕ} (ε : ℝ) (x : Fin n → Eucl dx) (a : Fin n → ℝ)
    (y : Fin p → Eucl dy) (b : Fin p → ℝ)
    (A : Matrix (Fin dx) (Fin dy) ℝ) (B : Matrix (Fin dy) (Fin dy) ℝ) : ℝ :=
  2 * ‖A‖ ^ 2 - ‖B‖ ^ 2 + finiteOracleMin ε A B x a y b

/-- Definitional formula for `finiteRidgeEnvelope`. -/
lemma finiteRidgeEnvelope_def {n p dx dy : ℕ} (ε : ℝ) (x : Fin n → Eucl dx) (a : Fin n → ℝ)
    (y : Fin p → Eucl dy) (b : Fin p → ℝ)
    (A : Matrix (Fin dx) (Fin dy) ℝ) (B : Matrix (Fin dy) (Fin dy) ℝ) :
    finiteRidgeEnvelope ε x a y b A B =
      2 * ‖A‖ ^ 2 - ‖B‖ ^ 2 + finiteOracleMin ε A B x a y b := by rfl

/-- Exact identification of `finiteRidgeEnvelope` with `ridgeEnvelope` on
`finiteProbMeasure x a` and `finiteProbMeasure y b`. -/
theorem finiteRidgeEnvelope_eq_ridgeEnvelope {n p dx dy : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (x : Fin n → Eucl dx) {a : Fin n → ℝ} {b : Fin p → ℝ}
    (ha_pos : ∀ i, 0 < a i) (ha : IsWeightVec a) (hb : IsWeightVec b) (y : Fin p → Eucl dy)
    (A : Matrix (Fin dx) (Fin dy) ℝ) {B : Matrix (Fin dy) (Fin dy) ℝ} (hB : B.PosSemidef) :
    finiteRidgeEnvelope ε x a y b A B =
      ridgeEnvelope ε (finiteProbMeasure x a) (finiteProbMeasure y b) A B := by
  rw [finiteRidgeEnvelope_def, ridgeEnvelope_def,
    finiteOracleMin_eq_ridgeWOT hε A hB x ha_pos ha hb y]

private lemma finiteProbMeasure_singleton_ne_zero {n d : ℕ} (x : Fin n → Eucl d)
    {a : Fin n → ℝ} (ha_pos : ∀ i, 0 < a i) (i : Fin n) :
    finiteProbMeasure x a {x i} ≠ 0 := by
  classical
  have h1 : finiteProbMeasure x a {x i} =
      ∑ i' : Fin n, ENNReal.ofReal (a i') * ({x i} : Set (Eucl d)).indicator 1 (x i') :=
    finiteProbMeasure_apply_of_measurableSingletonClass x a {x i}
  have hge : ENNReal.ofReal (a i) ≤ finiteProbMeasure x a {x i} := by
    rw [h1]
    have hterm : ENNReal.ofReal (a i) =
        ENNReal.ofReal (a i) * ({x i} : Set (Eucl d)).indicator 1 (x i) := by simp
    rw [hterm]
    exact Finset.single_le_sum (f := fun i' ↦ ENNReal.ofReal (a i') *
      ({x i} : Set (Eucl d)).indicator 1 (x i')) (fun _ _ ↦ bot_le) (Finset.mem_univ i)
  exact ne_of_gt (lt_of_lt_of_le (by simp [ha_pos i]) hge)

private lemma ae_eq_eval_of_pos_weight {n d dy : ℕ} (x : Fin n → Eucl d) {a : Fin n → ℝ}
    (ha_pos : ∀ i, 0 < a i) {f g : Eucl d → Eucl dy} (hae : f =ᵐ[finiteProbMeasure x a] g)
    (i : Fin n) : f (x i) = g (x i) := by
  by_contra hne
  have hnull : finiteProbMeasure x a {x i} = 0 :=
    measure_mono_null (Set.singleton_subset_iff.mpr hne) (ae_iff.mp hae)
  exact finiteProbMeasure_singleton_ne_zero x ha_pos i hnull

/-- Canonical optimal finite coupling plan $P_{A, B} \in \Pi(a, b)$ attaining
`finiteOracleMin ε A B x a y b` when `IsWeightVec a` and `IsWeightVec b` (and $0$ otherwise). -/
def finiteOptPlan {n p dx dy : ℕ} (ε : ℝ) (x : Fin n → Eucl dx) (a : Fin n → ℝ)
    (y : Fin p → Eucl dy) (b : Fin p → ℝ)
    (A : Matrix (Fin dx) (Fin dy) ℝ) (B : Matrix (Fin dy) (Fin dy) ℝ) :
    Matrix (Fin n) (Fin p) ℝ :=
  have := Classical.propDecidable (IsWeightVec a ∧ IsWeightVec b)
  if h : IsWeightVec a ∧ IsWeightVec b then
    Classical.choose (exists_isMinOn_finiteOracleObj ε A B x h.1 h.2 y)
  else 0

/-- Unique optimal finite barycentric vector $m_{A, B} = (m_i(P_{A, B}))_{i=1}^n$. -/
def finiteOptMean {n p dx dy : ℕ} (ε : ℝ) (x : Fin n → Eucl dx) (a : Fin n → ℝ)
    (y : Fin p → Eucl dy) (b : Fin p → ℝ)
    (A : Matrix (Fin dx) (Fin dy) ℝ) (B : Matrix (Fin dy) (Fin dy) ℝ) : Fin n → Eucl dy :=
  finiteRowMean a y (finiteOptPlan ε x a y b A B)

/-- Optimal finite cross-moment matrix $M_{A, B} = \sum_i a_i x_i m_i(A, B)^\top$. -/
def finiteOptCrossMoment {n p dx dy : ℕ} (ε : ℝ) (x : Fin n → Eucl dx) (a : Fin n → ℝ)
    (y : Fin p → Eucl dy) (b : Fin p → ℝ)
    (A : Matrix (Fin dx) (Fin dy) ℝ) (B : Matrix (Fin dy) (Fin dy) ℝ) :
    Matrix (Fin dx) (Fin dy) ℝ :=
  finiteCrossMoment x a y (finiteOptPlan ε x a y b A B)

/-- Optimal finite second-moment matrix $S_{A, B} = \sum_i a_i m_i(A, B) m_i(A, B)^\top$. -/
def finiteOptSecondMoment {n p dx dy : ℕ} (ε : ℝ) (x : Fin n → Eucl dx) (a : Fin n → ℝ)
    (y : Fin p → Eucl dy) (b : Fin p → ℝ)
    (A : Matrix (Fin dx) (Fin dy) ℝ) (B : Matrix (Fin dy) (Fin dy) ℝ) :
    Matrix (Fin dy) (Fin dy) ℝ :=
  finiteSecondMoment a y (finiteOptPlan ε x a y b A B)

/-- Definitional formula for `finiteOptMean`. -/
lemma finiteOptMean_def {n p dx dy : ℕ} (ε : ℝ) (x : Fin n → Eucl dx) (a : Fin n → ℝ)
    (y : Fin p → Eucl dy) (b : Fin p → ℝ)
    (A : Matrix (Fin dx) (Fin dy) ℝ) (B : Matrix (Fin dy) (Fin dy) ℝ) :
    finiteOptMean ε x a y b A B = finiteRowMean a y (finiteOptPlan ε x a y b A B) := by rfl

/-- Definitional formula for `finiteOptCrossMoment`. -/
lemma finiteOptCrossMoment_def {n p dx dy : ℕ} (ε : ℝ) (x : Fin n → Eucl dx) (a : Fin n → ℝ)
    (y : Fin p → Eucl dy) (b : Fin p → ℝ)
    (A : Matrix (Fin dx) (Fin dy) ℝ) (B : Matrix (Fin dy) (Fin dy) ℝ) :
    finiteOptCrossMoment ε x a y b A B = finiteCrossMoment x a y (finiteOptPlan ε x a y b A B) :=
  by rfl

/-- Definitional formula for `finiteOptSecondMoment`. -/
lemma finiteOptSecondMoment_def {n p dx dy : ℕ} (ε : ℝ) (x : Fin n → Eucl dx) (a : Fin n → ℝ)
    (y : Fin p → Eucl dy) (b : Fin p → ℝ)
    (A : Matrix (Fin dx) (Fin dy) ℝ) (B : Matrix (Fin dy) (Fin dy) ℝ) :
    finiteOptSecondMoment ε x a y b A B = finiteSecondMoment a y (finiteOptPlan ε x a y b A B) :=
  by rfl

/-- Attainment specification of `finiteOptPlan`. -/
theorem finiteOptPlan_spec {n p dx dy : ℕ} (ε : ℝ) (x : Fin n → Eucl dx) {a : Fin n → ℝ}
    {b : Fin p → ℝ} (ha : IsWeightVec a) (hb : IsWeightVec b) (y : Fin p → Eucl dy)
    (A : Matrix (Fin dx) (Fin dy) ℝ) (B : Matrix (Fin dy) (Fin dy) ℝ) :
    let PStar := finiteOptPlan ε x a y b A B
    PStar ∈ Matrix.transportPolytope a b ∧
      IsMinOn (finiteOracleObj ε A B x a y) (Matrix.transportPolytope a b) PStar ∧
      finiteOracleObj ε A B x a y PStar = finiteOracleMin ε A B x a y b := by
  have hdef : finiteOptPlan ε x a y b A B =
      Classical.choose (exists_isMinOn_finiteOracleObj ε A B x ha hb y) := by
    dsimp only [finiteOptPlan]
    split_ifs with h
    · rfl
    · exact absurd ⟨ha, hb⟩ h
  change _ ∈ _ ∧ _
  rw [hdef]
  exact Classical.choose_spec (exists_isMinOn_finiteOracleObj ε A B x ha hb y)

/-- Every optimal coupling $P \in \Pi(a, b)$ of `finiteOracleObj` agrees in its row barycentric
vector $m(P)$ with `ridgeOptMap (x ·)` and with `finiteOptMean`, without requiring injectivity
of `x` or $d_y \ge 1$. -/
theorem finiteRowMean_eq_ridgeOptMap_of_isMinOn {n p dx dy : ℕ} {ε : ℝ} (hε : 0 < ε)
    (x : Fin n → Eucl dx) {a : Fin n → ℝ} {b : Fin p → ℝ}
    (ha_pos : ∀ i, 0 < a i) (ha : IsWeightVec a) (hb : IsWeightVec b) (y : Fin p → Eucl dy)
    (A : Matrix (Fin dx) (Fin dy) ℝ) {B : Matrix (Fin dy) (Fin dy) ℝ} (hB : B.PosSemidef)
    {P : Matrix (Fin n) (Fin p) ℝ} (hP_mem : P ∈ Matrix.transportPolytope a b)
    (hP_min : IsMinOn (finiteOracleObj ε A B x a y) (Matrix.transportPolytope a b) P) :
    let _ := isProbabilityMeasure_finiteProbMeasure x ha
    let _ := isProbabilityMeasure_finiteProbMeasure y hb
    let hμ := memLp_id_two_finiteProbMeasure x ha
    let hν := memLp_id_two_finiteProbMeasure y hb
    (∀ i, finiteRowMean a y P i = ridgeOptMap hμ hν hε A hB (x i)) ∧
    (finiteCrossMoment x a y P = lpCrossMoment (ridgeOptMap hμ hν hε A hB)) ∧
    (finiteSecondMoment a y P = lpSecondMoment (ridgeOptMap hμ hν hε A hB)) := by
  let _ := Classical.decEq (Eucl dx)
  intro _ _ hμ hν
  set μ := finiteProbMeasure x a
  set ν := finiteProbMeasure y b
  have ha_nn : ∀ i, 0 ≤ a i := fun i ↦ (ha_pos i).le
  have hP_avg_mem := fiberAveragePlan_mem_transportPolytope x ha_pos hP_mem
  have hP_le : finiteOracleObj ε A B x a y P ≤
      finiteOracleObj ε A B x a y (fiberAveragePlan x a P) :=
    isMinOn_iff.mp hP_min _ hP_avg_mem
  have hex := finiteOracleObj_fiber_excess ε A hB.isHermitian x ha_pos y P
  have hterm_ge : ∀ i : Fin n,
      ε * (a i * ‖finiteRowMean a y P i - finiteRowMean a y (fiberAveragePlan x a P) i‖ ^ 2) ≤
        a i * ⟪finiteRowMean a y P i - finiteRowMean a y (fiberAveragePlan x a P) i,
          (ridgeMatrix B ε).toEuclideanLin
            (finiteRowMean a y P i - finiteRowMean a y (fiberAveragePlan x a P) i)⟫ := fun i ↦ by
    set d := finiteRowMean a y P i - finiteRowMean a y (fiberAveragePlan x a P) i
    have hone : (1 : Matrix (Fin dy) (Fin dy) ℝ).toEuclideanLin d = d := by simp
    have h1 : ε * ‖d‖ ^ 2 ≤ ⟪d, (ridgeMatrix B ε).toEuclideanLin d⟫ := by
      rw [ridgeMatrix_def, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, hone, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      linarith [inner_toEuclideanLin_nonneg_of_posSemidef hB d]
    exact (by ring : ε * (a i * ‖d‖ ^ 2) = a i * (ε * ‖d‖ ^ 2)).trans_le
      (mul_le_mul_of_nonneg_left h1 (ha_nn i))
  have hsum_le0 : ∑ i : Fin n,
      a i * ‖finiteRowMean a y P i - finiteRowMean a y (fiberAveragePlan x a P) i‖ ^ 2 ≤ 0 := by
    have h1 : ε * ∑ i : Fin n,
        a i * ‖finiteRowMean a y P i - finiteRowMean a y (fiberAveragePlan x a P) i‖ ^ 2 ≤ 0 := by
      rw [Finset.mul_sum]
      exact (Finset.sum_le_sum fun i _ ↦ hterm_ge i).trans (by linarith)
    exact nonpos_of_mul_nonpos_right h1 hε
  have hm_eq_avg : ∀ i : Fin n,
      finiteRowMean a y P i = finiteRowMean a y (fiberAveragePlan x a P) i := fun i ↦ by
    have hle_i : a i *
        ‖finiteRowMean a y P i - finiteRowMean a y (fiberAveragePlan x a P) i‖ ^ 2 ≤ 0 :=
      (Finset.single_le_sum (f := fun k ↦
          a k * ‖finiteRowMean a y P k - finiteRowMean a y (fiberAveragePlan x a P) k‖ ^ 2)
        (fun k _ ↦ mul_nonneg (ha_nn k) (sq_nonneg _)) (Finset.mem_univ i)).trans hsum_le0
    have hsq0 : ‖finiteRowMean a y P i - finiteRowMean a y (fiberAveragePlan x a P) i‖ ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right hle_i (ha_pos i)
    have hnm0 : ‖finiteRowMean a y P i - finiteRowMean a y (fiberAveragePlan x a P) i‖ = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
    exact sub_eq_zero.mp (norm_eq_zero.mp hnm0)
  set π := discreteCouplingMeasure x y (fun i j ↦ P i j)
  have hP_cpl : IsDiscreteCoupling a b (fun i j ↦ P i j) :=
    (isDiscreteCoupling_iff_mem_transportPolytope a b P).mpr hP_mem
  have hπ_cpl := isCoupling_discreteCouplingMeasure x y hP_cpl
  have hcond_eq : ∀ i, condMeanMap π (x i) = finiteRowMean a y P i := fun i ↦ by
    rw [(condMeanMap_discreteCouplingMeasure_eq x ha_pos ha hb y hP_mem).1 i,
      ← finiteRowMean_fiberAveragePlan x y ha_pos P i, ← hm_eq_avg i]
  have hπ_val : (∫ z, ridgeCost ε A B z (condMeanMap π z) ∂μ) = ridgeWOT ε A B μ ν := by
    have h1 : (∫ z, ridgeCost ε A B z (condMeanMap π z) ∂μ) = finiteOracleObj ε A B x a y P := by
      rw [integral_finiteProbMeasure x ha_nn, finiteOracleObj_def]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_eq_mul, hcond_eq i]
    have h2 : finiteOracleObj ε A B x a y P = finiteOracleMin ε A B x a y b := by
      rw [finiteOracleMin_def]
      refine le_antisymm (le_csInf ⟨_, P, hP_mem, rfl⟩ ?_) (csInf_le ?_ ⟨P, hP_mem, rfl⟩)
      · rintro _ ⟨Q, hQ, rfl⟩; exact isMinOn_iff.mp hP_min Q hQ
      · exact ⟨finiteOracleObj ε A B x a y P,
          by rintro _ ⟨Q, hQ, rfl⟩; exact isMinOn_iff.mp hP_min Q hQ⟩
    rw [h1, h2, finiteOracleMin_eq_ridgeWOT hε.le A hB x ha_pos ha hb y]
  obtain ⟨hmOpt_mem, _, hmOpt_val, _⟩ := ridgeOptMap_spec hμ hν hε A hB
  have hae := (ridge_wot_duality hμ hν hε A hB).2.2.1 (ridgeOptMap hμ hν hε A hB)
    hmOpt_mem hmOpt_val π hπ_cpl hπ_val
  have hm_pt : ∀ i, finiteRowMean a y P i = ridgeOptMap hμ hν hε A hB (x i) := fun i ↦
    (hcond_eq i).symm.trans (ae_eq_eval_of_pos_weight x ha_pos hae i)
  refine ⟨hm_pt, ?_, ?_⟩
  · ext r s
    rw [finiteCrossMoment_apply, lpCrossMoment_def, mapCrossMoment_apply,
      integral_finiteProbMeasure x ha_nn]
    simp only [smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hm_pt i]
  · ext r s
    rw [finiteSecondMoment_apply, lpSecondMoment_def, mapSecondMoment_apply,
      integral_finiteProbMeasure x ha_nn]
    simp only [smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hm_pt i]

/-- Specialization of `finiteRowMean_eq_ridgeOptMap_of_isMinOn` to the canonical minimizer
`finiteOptPlan` / `finiteOptMean` / `finiteOptCrossMoment` / `finiteOptSecondMoment`, and
uniqueness of `finiteRowMean` across all minimizers of `finiteOracleObj`. -/
theorem finiteOptMean_eq_ridgeOptMap {n p dx dy : ℕ} {ε : ℝ} (hε : 0 < ε)
    (x : Fin n → Eucl dx) {a : Fin n → ℝ} {b : Fin p → ℝ}
    (ha_pos : ∀ i, 0 < a i) (ha : IsWeightVec a) (hb : IsWeightVec b) (y : Fin p → Eucl dy)
    (A : Matrix (Fin dx) (Fin dy) ℝ) {B : Matrix (Fin dy) (Fin dy) ℝ} (hB : B.PosSemidef) :
    let _ := isProbabilityMeasure_finiteProbMeasure x ha
    let _ := isProbabilityMeasure_finiteProbMeasure y hb
    let hμ := memLp_id_two_finiteProbMeasure x ha
    let hν := memLp_id_two_finiteProbMeasure y hb
    (∀ i, finiteOptMean ε x a y b A B i = ridgeOptMap hμ hν hε A hB (x i)) ∧
    (finiteOptCrossMoment ε x a y b A B = lpCrossMoment (ridgeOptMap hμ hν hε A hB)) ∧
    (finiteOptSecondMoment ε x a y b A B = lpSecondMoment (ridgeOptMap hμ hν hε A hB)) ∧
    (∀ {P : Matrix (Fin n) (Fin p) ℝ}, P ∈ Matrix.transportPolytope a b →
      IsMinOn (finiteOracleObj ε A B x a y) (Matrix.transportPolytope a b) P →
      finiteRowMean a y P = finiteOptMean ε x a y b A B) := by
  intro _ _ hμ hν
  obtain ⟨hP_mem, hP_min, _⟩ := finiteOptPlan_spec ε x ha hb y A B
  obtain ⟨h1, h2, h3⟩ := finiteRowMean_eq_ridgeOptMap_of_isMinOn hε x ha_pos ha hb y A hB
    hP_mem hP_min
  refine ⟨h1, h2, h3, fun {P} hP hmin ↦ funext fun i ↦ ?_⟩
  exact ((finiteRowMean_eq_ridgeOptMap_of_isMinOn hε x ha_pos ha hb y A hB hP hmin).1 i).trans
    (h1 i).symm

/-- Danskin partial gradient of $A \mapsto F_\varepsilon(A, B)$ on the finite outer envelope:
$\nabla_A F_\varepsilon(A, B) = 4(A - M_{A, B})$. -/
theorem hasGradientAt_finiteRidgeEnvelope_fst {n p dx dy : ℕ} {ε : ℝ} (hε : 0 < ε)
    (x : Fin n → Eucl dx) {a : Fin n → ℝ} {b : Fin p → ℝ}
    (ha_pos : ∀ i, 0 < a i) (ha : IsWeightVec a) (hb : IsWeightVec b) (y : Fin p → Eucl dy)
    (A₀ : Matrix (Fin dx) (Fin dy) ℝ) {B : Matrix (Fin dy) (Fin dy) ℝ} (hB : B.PosSemidef) :
    HasGradientAt (fun A ↦ finiteRidgeEnvelope ε x a y b A B)
      ((4 : ℝ) • (A₀ - finiteOptCrossMoment ε x a y b A₀ B)) A₀ := by
  let _ := isProbabilityMeasure_finiteProbMeasure x ha
  let _ := isProbabilityMeasure_finiteProbMeasure y hb
  let hμ := memLp_id_two_finiteProbMeasure x ha
  let hν := memLp_id_two_finiteProbMeasure y hb
  have heq : (fun A ↦ finiteRidgeEnvelope ε x a y b A B) =
      fun A ↦ ridgeEnvelope ε (finiteProbMeasure x a) (finiteProbMeasure y b) A B :=
    funext fun A ↦ finiteRidgeEnvelope_eq_ridgeEnvelope hε.le x ha_pos ha hb y A hB
  rw [heq, (finiteOptMean_eq_ridgeOptMap hε x ha_pos ha hb y A₀ hB).2.1]
  exact hasGradientAt_ridgeEnvelope_fst hμ hν hε A₀ hB

/-- Danskin partial gradient of $B \mapsto F_\varepsilon(A, B)$ on the finite outer envelope:
$\nabla_B F_\varepsilon(A, B) = 2(S_{A, B} - B)$. -/
theorem hasGradientAt_finiteRidgeEnvelope_snd {n p dx dy : ℕ} {ε : ℝ} (hε : 0 < ε)
    (x : Fin n → Eucl dx) {a : Fin n → ℝ} {b : Fin p → ℝ}
    (ha_pos : ∀ i, 0 < a i) (ha : IsWeightVec a) (hb : IsWeightVec b) (y : Fin p → Eucl dy)
    (A : Matrix (Fin dx) (Fin dy) ℝ) {B₀ : Matrix (Fin dy) (Fin dy) ℝ} (hB₀ : B₀.PosSemidef) :
    HasGradientAt (fun B ↦ finiteRidgeEnvelope ε x a y b A B)
      ((2 : ℝ) • (finiteOptSecondMoment ε x a y b A B₀ - B₀)) B₀ := by
  let _ := isProbabilityMeasure_finiteProbMeasure x ha
  let _ := isProbabilityMeasure_finiteProbMeasure y hb
  let hμ := memLp_id_two_finiteProbMeasure x ha
  let hν := memLp_id_two_finiteProbMeasure y hb
  have hconc := hasGradientAt_ridgeEnvelope_snd hμ hν hε A hB₀
  have hS := (finiteOptMean_eq_ridgeOptMap hε x ha_pos ha hb y A hB₀).2.2.1
  rw [← hS] at hconc
  have heq_nhds : (fun B ↦ finiteRidgeEnvelope ε x a y b A B) =ᶠ[𝓝 B₀]
      fun B ↦ ridgeEnvelope ε (finiteProbMeasure x a) (finiteProbMeasure y b) A B := by
    filter_upwards [Metric.ball_mem_nhds B₀ (by positivity : (0 : ℝ) < ε / 4)] with B hB
    have hball : ‖B - B₀‖ ≤ ε / 4 := (dist_eq_norm B B₀ ▸ (Metric.mem_ball.mp hB)).le
    have hnn : ∀ z : Eucl dy, 0 ≤ ⟪z, (ridgeMatrix B ε).toEuclideanLin z⟫ := fun z ↦ by
      have hone : (1 : Matrix (Fin dy) (Fin dy) ℝ).toEuclideanLin z = z := by simp
      have hB_exp : ⟪z, (ridgeMatrix B ε).toEuclideanLin z⟫ =
          2 * ⟪z, B₀.toEuclideanLin z⟫ + 2 * ⟪z, (B - B₀).toEuclideanLin z⟫ + ε * ‖z‖ ^ 2 := by
        have hsplit : B = B₀ + (B - B₀) := by abel
        rw [ridgeMatrix_def, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          LinearMap.smul_apply, hone, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq]
        conv_lhs => rw [hsplit, map_add, LinearMap.add_apply, inner_add_right]
        ring
      have h0 : 0 ≤ ⟪z, B₀.toEuclideanLin z⟫ := inner_toEuclideanLin_nonneg_of_posSemidef hB₀ z
      have hbd : |⟪z, (B - B₀).toEuclideanLin z⟫| ≤ (ε / 4) * ‖z‖ ^ 2 := by
        have h1 := abs_inner_toEuclideanLin_le_frob (B - B₀) z z
        have h2 : ‖B - B₀‖ * ‖z‖ * ‖z‖ ≤ (ε / 4) * ‖z‖ * ‖z‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hball (norm_nonneg z)) (norm_nonneg z)
        linarith [show (ε / 4) * ‖z‖ * ‖z‖ = (ε / 4) * ‖z‖ ^ 2 by ring]
      have hneg : -(ε / 4) * ‖z‖ ^ 2 ≤ ⟪z, (B - B₀).toEuclideanLin z⟫ := by
        linarith [(abs_le.mp hbd).1]
      have hge : (ε / 2) * ‖z‖ ^ 2 ≤ ⟪z, (ridgeMatrix B ε).toEuclideanLin z⟫ := by
        rw [hB_exp]; linarith
      exact le_trans (by positivity) hge
    rw [finiteRidgeEnvelope_def, ridgeEnvelope_def,
      finiteOracleMin_eq_ridgeWOT_of_nonneg A hnn x ha_pos ha hb y]
  exact hconc.congr_of_eventuallyEq heq_nhds

/-! ### 4. Weighted $L^2(\mu)$ Moment Bounds and Oracle Sensitivity -/

/-- Exact Frobenius norm of a rank-one matrix:
$\lVert u v^\top \rVert_F = \lVert u \rVert \lVert v \rVert$. -/
lemma frobenius_norm_vecOuter {dx dy : ℕ} (u : Eucl dx) (v : Eucl dy) :
    ‖vecOuter u v‖ = ‖u‖ * ‖v‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg (norm_nonneg u) (norm_nonneg v)),
    frobenius_norm_sq_eq_sum_sq, mul_pow, eucl_norm_sq_eq_sum, eucl_norm_sq_eq_sum, Finset.sum_mul]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp [vecOuter_apply]; ring

/-- Spectral cross-moment norm bound on discrete distributions:
$\lVert \sum_i a_i x_i d_i^\top \rVert_F^2 \le
\lambda_{\max}(S_\mu) \sum_i a_i \lVert d_i \rVert^2$ without requiring injectivity of `x`. -/
theorem norm_sum_smul_vecOuter_sq_le_maxEigenvalue {n dx dy : ℕ} (x : Fin n → Eucl dx)
    {a : Fin n → ℝ} (ha_nn : ∀ i, 0 ≤ a i) (d : Fin n → Eucl dy) :
    ‖∑ i : Fin n, a i • vecOuter (x i) (d i)‖ ^ 2 ≤
      maxEigenvalue (secondMomentMatrix (finiteProbMeasure x a)) *
        ∑ i : Fin n, a i * ‖d i‖ ^ 2 := by
  set μ := finiteProbMeasure x a
  set H : Matrix (Fin dx) (Fin dy) ℝ := ∑ i : Fin n, a i • vecOuter (x i) (d i)
  have hH_self : ‖H‖ ^ 2 = ∑ i : Fin n, a i * ⟪Hᵀ.toEuclideanLin (x i), d i⟫ := by
    have hnorm := (@real_inner_self_eq_norm_sq (Matrix (Fin dx) (Fin dy) ℝ) _ _ H).symm
    rw [hnorm, Matrix.frobenius_real_inner_eq_sum_mul]
    have hinner : (∑ r : Fin dx, ∑ s : Fin dy, H r s * H r s) =
        ∑ r : Fin dx, ∑ s : Fin dy, H r s * ∑ i : Fin n, a i * (x i r * d i s) := by
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ congrArg (H r s * ·) ?_
      simp [H, Matrix.sum_apply]
    have hswap : (∑ r : Fin dx, ∑ s : Fin dy, H r s * ∑ i : Fin n, a i * (x i r * d i s)) =
        ∑ i : Fin n, a i * ∑ s : Fin dy, (∑ r : Fin dx, H r s * x i r) * d i s := by
      calc (∑ r : Fin dx, ∑ s : Fin dy, H r s * ∑ i : Fin n, a i * (x i r * d i s))
          = ∑ s : Fin dy, ∑ r : Fin dx, ∑ i : Fin n, a i * (H r s * x i r) * d i s := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ∑ s : Fin dy, ∑ i : Fin n, a i * ((∑ r : Fin dx, H r s * x i r) * d i s) := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
        _ = ∑ i : Fin n, ∑ s : Fin dy, a i * ((∑ r : Fin dx, H r s * x i r) * d i s) :=
            Finset.sum_comm
        _ = ∑ i : Fin n, a i * ∑ s : Fin dy, (∑ r : Fin dx, H r s * x i r) * d i s :=
            Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hinner, hswap]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (a i * ·) ?_
    rw [eucl_inner_eq_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  have hcs : (∑ i : Fin n, a i * ⟪Hᵀ.toEuclideanLin (x i), d i⟫) ^ 2 ≤
      (∑ i : Fin n, a i * ‖Hᵀ.toEuclideanLin (x i)‖ ^ 2) * ∑ i : Fin n, a i * ‖d i‖ ^ 2 := by
    have h1 : (∑ i : Fin n, a i * ⟪Hᵀ.toEuclideanLin (x i), d i⟫) ≤
        ∑ i : Fin n, (Real.sqrt (a i) * ‖Hᵀ.toEuclideanLin (x i)‖) *
          (Real.sqrt (a i) * ‖d i‖) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hsq : Real.sqrt (a i) * Real.sqrt (a i) = a i := Real.mul_self_sqrt (ha_nn i)
      calc a i * ⟪Hᵀ.toEuclideanLin (x i), d i⟫
          ≤ a i * (‖Hᵀ.toEuclideanLin (x i)‖ * ‖d i‖) :=
            mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (ha_nn i)
        _ = (Real.sqrt (a i) * ‖Hᵀ.toEuclideanLin (x i)‖) * (Real.sqrt (a i) * ‖d i‖) := by
            linear_combination (‖Hᵀ.toEuclideanLin (x i)‖ * ‖d i‖) * hsq.symm
    have h1' : |∑ i : Fin n, a i * ⟪Hᵀ.toEuclideanLin (x i), d i⟫| ≤
        ∑ i : Fin n, (Real.sqrt (a i) * ‖Hᵀ.toEuclideanLin (x i)‖) *
          (Real.sqrt (a i) * ‖d i‖) := by
      rw [← hH_self, abs_of_nonneg (sq_nonneg _)]; rwa [← hH_self] at h1
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : Fin n ↦ Real.sqrt (a i) * ‖Hᵀ.toEuclideanLin (x i)‖)
      (fun i : Fin n ↦ Real.sqrt (a i) * ‖d i‖)
    have h3 : (∑ i : Fin n, (Real.sqrt (a i) * ‖Hᵀ.toEuclideanLin (x i)‖) ^ 2) =
        ∑ i : Fin n, a i * ‖Hᵀ.toEuclideanLin (x i)‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, Real.sq_sqrt (ha_nn i)]
    have h4 : (∑ i : Fin n, (Real.sqrt (a i) * ‖d i‖) ^ 2) = ∑ i : Fin n, a i * ‖d i‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, Real.sq_sqrt (ha_nn i)]
    rw [h3, h4] at h2
    calc (∑ i : Fin n, a i * ⟪Hᵀ.toEuclideanLin (x i), d i⟫) ^ 2
        = |∑ i : Fin n, a i * ⟪Hᵀ.toEuclideanLin (x i), d i⟫| ^ 2 := (sq_abs _).symm
      _ ≤ (∑ i : Fin n, (Real.sqrt (a i) * ‖Hᵀ.toEuclideanLin (x i)‖) *
            (Real.sqrt (a i) * ‖d i‖)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h1' 2
      _ ≤ (∑ i : Fin n, a i * ‖Hᵀ.toEuclideanLin (x i)‖ ^ 2) * ∑ i : Fin n, a i * ‖d i‖ ^ 2 := h2
  have hμ_id : MemLp (id : Eucl dx → Eucl dx) 2 μ := by
    refine (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr ?_
    exact integrable_finiteProbMeasure x a (fun z : Eucl dx ↦ ‖z‖ ^ 2)
  have hint_norm : (∑ i : Fin n, a i * ‖Hᵀ.toEuclideanLin (x i)‖ ^ 2) ≤
      maxEigenvalue (secondMomentMatrix μ) * ‖H‖ ^ 2 := by
    have heq : (∑ i : Fin n, a i * ‖Hᵀ.toEuclideanLin (x i)‖ ^ 2) =
        ∫ z, ‖Hᵀ.toEuclideanLin z‖ ^ 2 ∂μ := by
      rw [integral_finiteProbMeasure x ha_nn]; simp [smul_eq_mul]
    rw [heq]
    exact integral_norm_toEuclideanLin_sq_le_maxEigenvalue hμ_id H
  have hpow : (‖H‖ ^ 2) ^ 2 ≤
      maxEigenvalue (secondMomentMatrix μ) * ‖H‖ ^ 2 * ∑ i : Fin n, a i * ‖d i‖ ^ 2 := by
    have hnn_d : 0 ≤ ∑ i : Fin n, a i * ‖d i‖ ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha_nn i) (sq_nonneg _)
    calc (‖H‖ ^ 2) ^ 2 = (∑ i : Fin n, a i * ⟪Hᵀ.toEuclideanLin (x i), d i⟫) ^ 2 := by rw [hH_self]
      _ ≤ (∑ i : Fin n, a i * ‖Hᵀ.toEuclideanLin (x i)‖ ^ 2) * ∑ i : Fin n, a i * ‖d i‖ ^ 2 := hcs
      _ ≤ (maxEigenvalue (secondMomentMatrix μ) * ‖H‖ ^ 2) * ∑ i : Fin n, a i * ‖d i‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hint_norm hnn_d
  rcases eq_or_lt_of_le (sq_nonneg ‖H‖) with h0 | hpos
  · change ‖H‖ ^ 2 ≤ _; rw [← h0]
    exact mul_nonneg (maxEigenvalue_nonneg _)
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha_nn i) (sq_nonneg _))
  · exact le_of_mul_le_mul_left (by
      calc ‖H‖ ^ 2 * ‖H‖ ^ 2 = (‖H‖ ^ 2) ^ 2 := (sq _).symm
        _ ≤ maxEigenvalue (secondMomentMatrix μ) * ‖H‖ ^ 2 * ∑ i : Fin n, a i * ‖d i‖ ^ 2 := hpow
        _ = ‖H‖ ^ 2 * (maxEigenvalue (secondMomentMatrix μ) * ∑ i : Fin n, a i * ‖d i‖ ^ 2) := by
          ring) hpos

/-- Cross-moment difference bound for discrete couplings:
$\lVert M_P - M_Q \rVert_F \le \sqrt{\lambda_{\max}(S_\mu)} \lVert m(P) - m(Q) \rVert_{L^2(a)}$. -/
theorem norm_finiteCrossMoment_sub_le {n p dx dy : ℕ} (x : Fin n → Eucl dx)
    {a : Fin n → ℝ} (ha_nn : ∀ i, 0 ≤ a i) (y : Fin p → Eucl dy)
    (P Q : Matrix (Fin n) (Fin p) ℝ) :
    ‖finiteCrossMoment x a y P - finiteCrossMoment x a y Q‖ ≤
      Real.sqrt (maxEigenvalue (secondMomentMatrix (finiteProbMeasure x a)) *
        ∑ i : Fin n, a i * ‖finiteRowMean a y P i - finiteRowMean a y Q i‖ ^ 2) := by
  have hdiff : finiteCrossMoment x a y P - finiteCrossMoment x a y Q =
      ∑ i : Fin n, a i • vecOuter (x i) (finiteRowMean a y P i - finiteRowMean a y Q i) := by
    ext r s; simp only [Matrix.sub_apply, finiteCrossMoment_apply, Matrix.sum_apply,
      Matrix.smul_apply, vecOuter_apply, PiLp.sub_apply, smul_eq_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hdiff, ← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt (norm_sum_smul_vecOuter_sq_le_maxEigenvalue x ha_nn _)

private lemma sum_mul_cs_sqrt_le {n : ℕ} {a u v : Fin n → ℝ} (ha_nn : ∀ i, 0 ≤ a i)
    (hu_nn : ∀ i, 0 ≤ u i) (hv_nn : ∀ i, 0 ≤ v i) {M : ℝ}
    (hv_bd : ∑ i : Fin n, a i * (v i) ^ 2 ≤ M) :
    ∑ i : Fin n, a i * (u i * v i) ≤ Real.sqrt (∑ i : Fin n, a i * (u i) ^ 2) * Real.sqrt M := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin n ↦ Real.sqrt (a i) * u i) (fun i : Fin n ↦ Real.sqrt (a i) * v i)
  have hlhs : (∑ i : Fin n, (Real.sqrt (a i) * u i) * (Real.sqrt (a i) * v i)) =
      ∑ i : Fin n, a i * (u i * v i) := Finset.sum_congr rfl fun i _ ↦ by
    have hsq : Real.sqrt (a i) * Real.sqrt (a i) = a i := Real.mul_self_sqrt (ha_nn i)
    linear_combination (u i * v i) * hsq
  have hr1 : (∑ i : Fin n, (Real.sqrt (a i) * u i) ^ 2) = ∑ i : Fin n, a i * (u i) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, Real.sq_sqrt (ha_nn i)]
  have hr2 : (∑ i : Fin n, (Real.sqrt (a i) * v i) ^ 2) = ∑ i : Fin n, a i * (v i) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, Real.sq_sqrt (ha_nn i)]
  rw [hlhs, hr1, hr2] at h1
  have hsq := Real.sqrt_le_sqrt (h1.trans (mul_le_mul_of_nonneg_left hv_bd
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha_nn i) (sq_nonneg _))))
  have hsum_nn : 0 ≤ ∑ i : Fin n, a i * (u i * v i) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha_nn i) (mul_nonneg (hu_nn i) (hv_nn i))
  rwa [Real.sqrt_sq hsum_nn,
    Real.sqrt_mul (Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha_nn i) (sq_nonneg _))] at hsq

/-- Second-moment difference bound for discrete couplings $P, Q \in \Pi(a, b)$:
$\lVert S_P - S_Q \rVert_F \le 2 \sqrt{M_2(\nu)} \lVert m(P) - m(Q) \rVert_{L^2(a)}$. -/
theorem norm_finiteSecondMoment_sub_le {n p dy : ℕ} {a : Fin n → ℝ} {b : Fin p → ℝ}
    (ha_pos : ∀ i, 0 < a i) (hb_pos : ∀ j, 0 < b j) (y : Fin p → Eucl dy)
    {P Q : Matrix (Fin n) (Fin p) ℝ} (hP : P ∈ Matrix.transportPolytope a b)
    (hQ : Q ∈ Matrix.transportPolytope a b) :
    ‖finiteSecondMoment a y P - finiteSecondMoment a y Q‖ ≤
      2 * Real.sqrt (secondMoment (finiteProbMeasure y b)) *
        Real.sqrt (∑ i : Fin n, a i * ‖finiteRowMean a y P i - finiteRowMean a y Q i‖ ^ 2) := by
  have ha_nn : ∀ i, 0 ≤ a i := fun i ↦ (ha_pos i).le
  set mP := finiteRowMean a y P
  set mQ := finiteRowMean a y Q
  set d := fun i ↦ mP i - mQ i
  have hdiff : finiteSecondMoment a y P - finiteSecondMoment a y Q =
      (∑ i : Fin n, a i • vecOuter (d i) (mP i)) + ∑ i : Fin n, a i • vecOuter (mQ i) (d i) := by
    ext r s
    simp only [Matrix.sub_apply, Matrix.add_apply, finiteSecondMoment_apply, Matrix.sum_apply,
      Matrix.smul_apply, vecOuter_apply, PiLp.sub_apply, smul_eq_mul, d, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hcs_left : ∑ i : Fin n, a i * (‖d i‖ * ‖mP i‖) ≤
      Real.sqrt (∑ i : Fin n, a i * ‖d i‖ ^ 2) * Real.sqrt (secondMoment (finiteProbMeasure y b)) :=
    sum_mul_cs_sqrt_le (u := fun i ↦ ‖d i‖) (v := fun i ↦ ‖mP i‖)
      ha_nn (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
      (sum_norm_sq_finiteRowMean_le ha_pos hb_pos y hP)
  have hcs_right : ∑ i : Fin n, a i * (‖mQ i‖ * ‖d i‖) ≤
      Real.sqrt (∑ i : Fin n, a i * ‖d i‖ ^ 2) *
        Real.sqrt (secondMoment (finiteProbMeasure y b)) := by
    have h := sum_mul_cs_sqrt_le (u := fun i ↦ ‖d i‖) (v := fun i ↦ ‖mQ i‖)
      ha_nn (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
      (sum_norm_sq_finiteRowMean_le ha_pos hb_pos y hQ)
    simpa only [mul_comm ‖mQ _‖ ‖d _‖] using h
  have hle_sum : ∀ {u v : Fin n → Eucl dy},
      ‖∑ i : Fin n, a i • vecOuter (u i) (v i)‖ ≤ ∑ i : Fin n, a i * (‖u i‖ * ‖v i‖) :=
    fun {u v} ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
      rw [norm_smul, Real.norm_of_nonneg (ha_nn i), frobenius_norm_vecOuter])
  rw [hdiff]
  calc ‖(∑ i : Fin n, a i • vecOuter (d i) (mP i)) + ∑ i : Fin n, a i • vecOuter (mQ i) (d i)‖
      ≤ ‖∑ i : Fin n, a i • vecOuter (d i) (mP i)‖ +
          ‖∑ i : Fin n, a i • vecOuter (mQ i) (d i)‖ := norm_add_le _ _
    _ ≤ (∑ i : Fin n, a i * (‖d i‖ * ‖mP i‖)) + ∑ i : Fin n, a i * (‖mQ i‖ * ‖d i‖) :=
        add_le_add hle_sum hle_sum
    _ ≤ _ := by linarith

/-- Joint parameter Lipschitz sensitivity of `finiteOptMean`:
$\lVert m_{A_1, B_1} - m_{A_2, B_2} \rVert_{L^2(a)} \le
\frac{2}{\varepsilon} (\sqrt{\lambda_{\max}(S_\mu)} \lVert A_1 - A_2 \rVert_F +
\sqrt{M_2(\nu)} \lVert B_1 - B_2 \rVert_F)$. -/
theorem norm_finiteOptMean_sub_le {n p dx dy : ℕ} {ε : ℝ} (hε : 0 < ε)
    (x : Fin n → Eucl dx) {a : Fin n → ℝ} {b : Fin p → ℝ}
    (ha_pos : ∀ i, 0 < a i) (ha : IsWeightVec a) (hb : IsWeightVec b) (y : Fin p → Eucl dy)
    (A₁ A₂ : Matrix (Fin dx) (Fin dy) ℝ)
    {B₁ B₂ : Matrix (Fin dy) (Fin dy) ℝ} (hB₁ : B₁.PosSemidef) (hB₂ : B₂.PosSemidef) :
    Real.sqrt (∑ i : Fin n, a i *
        ‖finiteOptMean ε x a y b A₁ B₁ i - finiteOptMean ε x a y b A₂ B₂ i‖ ^ 2) ≤
      (2 / ε) * (Real.sqrt (maxEigenvalue (secondMomentMatrix (finiteProbMeasure x a))) *
          ‖A₁ - A₂‖ +
        Real.sqrt (secondMoment (finiteProbMeasure y b)) * ‖B₁ - B₂‖) := by
  let _ := isProbabilityMeasure_finiteProbMeasure x ha
  let _ := isProbabilityMeasure_finiteProbMeasure y hb
  let hμ := memLp_id_two_finiteProbMeasure x ha
  let hν := memLp_id_two_finiteProbMeasure y hb
  let m₁ := ridgeOptMap hμ hν hε A₁ hB₁
  let m₂ := ridgeOptMap hμ hν hε A₂ hB₂
  have hm₁ := (finiteOptMean_eq_ridgeOptMap hε x ha_pos ha hb y A₁ hB₁).1
  have hm₂ := (finiteOptMean_eq_ridgeOptMap hε x ha_pos ha hb y A₂ hB₂).1
  have hnorm_sq : (∑ i : Fin n, a i *
        ‖finiteOptMean ε x a y b A₁ B₁ i - finiteOptMean ε x a y b A₂ B₂ i‖ ^ 2) =
      ‖m₁ - m₂‖ ^ 2 := by
    rw [← @real_inner_self_eq_norm_sq (Lp (Eucl dy) 2 (finiteProbMeasure x a)) _ _ (m₁ - m₂),
      L2.inner_def]
    have hae : (fun z : Eucl dx ↦ ⟪(m₁ - m₂ : Lp (Eucl dy) 2 (finiteProbMeasure x a)) z,
          (m₁ - m₂ : Lp (Eucl dy) 2 (finiteProbMeasure x a)) z⟫) =ᵐ[finiteProbMeasure x a]
        fun z ↦ ‖m₁ z - m₂ z‖ ^ 2 := (Lp.coeFn_sub m₁ m₂).mono fun z hz ↦ by
      dsimp only; rw [hz, Pi.sub_apply, real_inner_self_eq_norm_sq]
    rw [integral_congr_ae hae, integral_finiteProbMeasure x (fun i ↦ (ha_pos i).le)]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [m₁, m₂]; rw [smul_eq_mul, hm₁ i, hm₂ i]
  rw [hnorm_sq, Real.sqrt_sq (norm_nonneg _)]
  exact norm_ridgeOptMap_sub_le hμ hν hε A₁ A₂ hB₁ hB₂

end Papers.arxiv_2608_25145

end
