module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavjeet Singh, Vinay Kumar, S. K. Katiyar,
   "Recurrent Histopolating Fractal Functions", arXiv:2609.32557,
   https://arxiv.org/abs/2609.32557v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_32557.ContinuousRFIF
public import Papers.arxiv_2609_32557.Moments

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Recurrent Fractal Histopolation

Formalizes Section 4 of `arXiv:2609.32557v1` (`RFH_Arxive.tex`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Area-Matching and Perturbation Conditions**: Defines `IsRecurrentHistopolant`,
`HistopolationIntegralCondition`, and
   `PerturbJoinUpCondition`.
2. **Characterization of Bounded Recurrent Fractal Histopolants**: Proves
`isRecurrentHistopolant_iff` (and Lipschitz
   specialization `isRecurrentHistopolant_iff_of_lipschitz` for `\label{maps}`) via the nonsingular
   zeroth-moment matrix system `(I_N - D_0 C) 𝐟_0 = 𝐐_0`, together with total-area identities
   `integral_baseInterval_eq_sum_stepSize_mul_hist` and
   `riemannIntegral_baseInterval_eq_sum_stepSize_mul_hist`.
3. **Continuous Recurrent Fractal Histopolants and Continuous-to-Bounded Bridge**: Proves
   `continuousToBounded_rfif_eq_boundedRFF` identifying the continuous RFIF with `boundedRFF`
   under `PerturbJoinUpCondition`, derives continuity, knot interpolation, and closed
   recurrent-domain self-referentiality of `boundedRFF`, and proves both
   `continuous_and_isRecurrentHistopolant_of_conditions` and the full equivalence
   `continuous_and_isRecurrentHistopolant_iff`.
4. **Non-Vacuity Verification (`N = 3`)**: Internally verifies joint satisfiability on an
   independent three-subinterval partition on `[0, 3]` with recurrent domains `[0, 2]` and `[1, 3]`
   for both continuous affine and discontinuous constant recurrent fractal histopolants.

## Main declarations

- `Papers.arxiv_2609_32557.IsRecurrentHistopolant`,
  `HistopolationIntegralCondition`, `PerturbJoinUpCondition`.
- `Papers.arxiv_2609_32557.histogramAreaVec`, `isRecurrentHistopolant_iff`,
  `isRecurrentHistopolant_iff_of_lipschitz`, `integral_baseInterval_eq_sum_stepSize_mul_hist`,
  `riemannIntegral_baseInterval_eq_sum_stepSize_mul_hist`.
- `Papers.arxiv_2609_32557.continuousToBounded_rfif_eq_boundedRFF`,
  `continuous_evalBounded_boundedRFF_iff`, `continuous_and_isRecurrentHistopolant_of_conditions`,
  `continuous_and_isRecurrentHistopolant_of_lipschitz`,
  `continuous_and_isRecurrentHistopolant_iff`.

## Source correspondence

Corresponds to `arXiv:2609.32557v1` (version tag `v1` inferred from `SOURCE_LICENSE.txt`
publication date `2026-09-26`; `arxiv_metadata.json` absent;
`RFH_Arxive.tex`), Section 4:
- `\label{areacond}` and `\label{maps}` (lines 1009–1018): `IsRecurrentHistopolant`.
- `\label{prop:recurrent-histopolation}` and `\label{condq_i}` (lines 1075–1081):
  `HistopolationIntegralCondition`, `isRecurrentHistopolant_iff`,
  `isRecurrentHistopolant_iff_of_lipschitz`, `integral_baseInterval_eq_sum_stepSize_mul_hist`.
- `\label{qi}` and `\label{prop:continuous-recurrent-histopolation}` (lines 1150–1158):
  `PerturbJoinUpCondition`, `continuousToBounded_rfif_eq_boundedRFF`,
  `continuous_and_isRecurrentHistopolant_of_conditions`,
  `continuous_and_isRecurrentHistopolant_of_lipschitz`,
  `continuous_and_isRecurrentHistopolant_iff`.

## Formalization Notes

None.
-/

public section

open scoped ENNReal NNReal Topology BoundedContinuousFunction Matrix
open MeasureTheory

namespace Papers.arxiv_2609_32557

/-! ### Area-Matching, Perturbation Integral, and Join-Up Conditions -/

/-- Area-matching histopolation condition requiring the bounded recurrent fractal function
associated with `(P, α, q)` to have integral `h_i f_i` over every subinterval `[x_{i-1}, x_i]`. -/
def IsRecurrentHistopolant {N : ℕ} (P : RecurrentPartition N) (hist : Fin N → ℝ)
    {α : Fin N → ℝ} {q : ∀ i : Fin N, P.recurrentDomain i → ℝ}
    (hα : ∀ i : Fin N, |α i| < 1) (hq_cont : ∀ i : Fin N, Continuous (q i)) : Prop :=
  ∀ i : Fin N, (∫ x in P.knot i.castSucc..P.knot i.succ,
    extBoundedRFF hα (exists_bound_of_continuous P q hq_cont) x) = P.stepSize i * hist i

/-- Unapplied propositional definition of `IsRecurrentHistopolant`. -/
lemma isRecurrentHistopolant_def {N : ℕ} (P : RecurrentPartition N) (hist : Fin N → ℝ)
    {α : Fin N → ℝ} {q : ∀ i : Fin N, P.recurrentDomain i → ℝ}
    (hα : ∀ i : Fin N, |α i| < 1) (hq_cont : ∀ i : Fin N, Continuous (q i)) :
    IsRecurrentHistopolant P hist hα hq_cont =
      ∀ i : Fin N, (∫ x in P.knot i.castSucc..P.knot i.succ,
        extBoundedRFF hα (exists_bound_of_continuous P q hq_cont) x) = P.stepSize i * hist i := by
  rfl

/-- Equivalence unfolding `IsRecurrentHistopolant` to subinterval integral identities. -/
@[simp]
lemma isRecurrentHistopolant_iff_def {N : ℕ} (P : RecurrentPartition N) (hist : Fin N → ℝ)
    {α : Fin N → ℝ} {q : ∀ i : Fin N, P.recurrentDomain i → ℝ}
    (hα : ∀ i : Fin N, |α i| < 1) (hq_cont : ∀ i : Fin N, Continuous (q i)) :
    IsRecurrentHistopolant P hist hα hq_cont ↔
      ∀ i : Fin N, (∫ x in P.knot i.castSucc..P.knot i.succ,
        extBoundedRFF hα (exists_bound_of_continuous P q hq_cont) x) = P.stepSize i * hist i := by
  rfl

/-- Perturbation integral condition
`∫_{J_i} q_i(t) dt = (h_i f_i - a_i α_i ∑_r C_{ir} h_r f_r) / a_i` for recurrent fractal
histopolation. -/
def HistopolationIntegralCondition {N : ℕ} (P : RecurrentPartition N) (hist : Fin N → ℝ)
    (α : Fin N → ℝ) (q : ∀ i : Fin N, P.recurrentDomain i → ℝ) : Prop :=
  ∀ i : Fin N, (∫ t in P.knot (P.domLeft i)..P.knot (P.domRight i), extPerturbQ P q i t) =
    (P.stepSize i * hist i -
      P.scaleA i * α i * ∑ r : Fin N, P.connectionMatrix i r * P.stepSize r * hist r) / P.scaleA i

/-- Unapplied propositional definition of `HistopolationIntegralCondition`. -/
lemma histopolationIntegralCondition_def {N : ℕ} (P : RecurrentPartition N) (hist : Fin N → ℝ)
    (α : Fin N → ℝ) (q : ∀ i : Fin N, P.recurrentDomain i → ℝ) :
    HistopolationIntegralCondition P hist α q =
      ∀ i : Fin N, (∫ t in P.knot (P.domLeft i)..P.knot (P.domRight i), extPerturbQ P q i t) =
        (P.stepSize i * hist i - P.scaleA i * α i *
          ∑ r : Fin N, P.connectionMatrix i r * P.stepSize r * hist r) / P.scaleA i := by
  rfl

/-- Equivalence unfolding `HistopolationIntegralCondition` to recurrent-domain integrals. -/
@[simp]
lemma histopolationIntegralCondition_iff {N : ℕ} (P : RecurrentPartition N) (hist : Fin N → ℝ)
    (α : Fin N → ℝ) (q : ∀ i : Fin N, P.recurrentDomain i → ℝ) :
    HistopolationIntegralCondition P hist α q ↔
      ∀ i : Fin N, (∫ t in P.knot (P.domLeft i)..P.knot (P.domRight i), extPerturbQ P q i t) =
        (P.stepSize i * hist i - P.scaleA i * α i *
          ∑ r : Fin N, P.connectionMatrix i r * P.stepSize r * hist r) / P.scaleA i := by
  rfl

/-- Endpoint join-up condition `q_i(x_{j(i)}) = y_{i-1} - α_i y_{j(i)}` and
`q_i(x_{l(i)}) = y_i - α_i y_{l(i)}` on the perturbation maps `q_i : J_i → ℝ`. -/
def PerturbJoinUpCondition {N : ℕ} (P : RecurrentPartition N) (y : Fin (N + 1) → ℝ)
    (α : Fin N → ℝ) (q : ∀ i : Fin N, P.recurrentDomain i → ℝ) : Prop :=
  ∀ i : Fin N,
    q i ⟨P.knot (P.domLeft i), P.knot_mem_recurrentDomain_left i⟩ =
      y i.castSucc - α i * y (P.domLeft i) ∧
    q i ⟨P.knot (P.domRight i), P.knot_mem_recurrentDomain_right i⟩ =
      y i.succ - α i * y (P.domRight i)

/-- Unapplied propositional definition of `PerturbJoinUpCondition`. -/
lemma perturbJoinUpCondition_def {N : ℕ} (P : RecurrentPartition N) (y : Fin (N + 1) → ℝ)
    (α : Fin N → ℝ) (q : ∀ i : Fin N, P.recurrentDomain i → ℝ) :
    PerturbJoinUpCondition P y α q = ∀ i : Fin N,
      q i ⟨P.knot (P.domLeft i), P.knot_mem_recurrentDomain_left i⟩ =
        y i.castSucc - α i * y (P.domLeft i) ∧
      q i ⟨P.knot (P.domRight i), P.knot_mem_recurrentDomain_right i⟩ =
        y i.succ - α i * y (P.domRight i) := by
  rfl

/-- Equivalence unfolding `PerturbJoinUpCondition` to left and right recurrent-domain endpoint
identities. -/
@[simp]
lemma perturbJoinUpCondition_iff {N : ℕ} (P : RecurrentPartition N) (y : Fin (N + 1) → ℝ)
    (α : Fin N → ℝ) (q : ∀ i : Fin N, P.recurrentDomain i → ℝ) :
    PerturbJoinUpCondition P y α q ↔ ∀ i : Fin N,
      q i ⟨P.knot (P.domLeft i), P.knot_mem_recurrentDomain_left i⟩ =
        y i.castSucc - α i * y (P.domLeft i) ∧
      q i ⟨P.knot (P.domRight i), P.knot_mem_recurrentDomain_right i⟩ =
        y i.succ - α i * y (P.domRight i) := by
  rfl

/-- Equivalence between `JoinUpCondition` for the affine vertical maps `F_i(t, z) = α_i z + q_i(t)`
and `PerturbJoinUpCondition`. -/
theorem joinUpCondition_affineVerticalMap_iff {N : ℕ} (P : RecurrentPartition N)
    (y : Fin (N + 1) → ℝ) (α : Fin N → ℝ) (q : ∀ i : Fin N, P.recurrentDomain i → ℝ) :
    JoinUpCondition P y (fun i t z ↦ α i * z + q i t) ↔ PerturbJoinUpCondition P y α q := by
  rw [affineVerticalMap_joinUp_iff, perturbJoinUpCondition_iff]

/-! ### Perturbation Integral Characterization of Recurrent Histopolants -/

/-- Prescribed subinterval area vector `𝐇_F = (h_1 f_1, …, h_N f_N)^T`. -/
def histogramAreaVec {N : ℕ} (P : RecurrentPartition N) (hist : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ P.stepSize i * hist i

/-- Unapplied function definition of `histogramAreaVec`. -/
lemma histogramAreaVec_def {N : ℕ} (P : RecurrentPartition N) (hist : Fin N → ℝ) :
    histogramAreaVec P hist = fun i ↦ P.stepSize i * hist i := by rfl

/-- Componentwise evaluation of `histogramAreaVec`. -/
@[simp]
lemma histogramAreaVec_apply {N : ℕ} (P : RecurrentPartition N) (hist : Fin N → ℝ) (i : Fin N) :
    histogramAreaVec P hist i = P.stepSize i * hist i := by rfl

/-- Zeroth component moment `f_{i,0}` equals the subinterval integral
`∫_{x_{i-1}}^{x_i} f(x) dx`. -/
theorem componentMoment_zero_eq_intervalIntegral {N : ℕ} {P : RecurrentPartition N}
    {α : Fin N → ℝ} {q : ∀ i : Fin N, P.recurrentDomain i → ℝ}
    (hα : ∀ i : Fin N, |α i| < 1)
    (hq : ∃ C : ℝ, ∀ (i : Fin N) (t : P.recurrentDomain i), |q i t| ≤ C) (i : Fin N) :
    componentMoment hα hq i 0 =
      ∫ x in P.knot i.castSucc..P.knot i.succ, extBoundedRFF hα hq x := by
  simp [componentMoment_def]

/-- `IsRecurrentHistopolant` holds if and only if the zeroth component moment vector `𝐟_0` equals
the prescribed area vector `𝐇_F`. -/
theorem isRecurrentHistopolant_iff_componentMomentVec_zero_eq {N : ℕ} (P : RecurrentPartition N)
    (hist : Fin N → ℝ) {α : Fin N → ℝ} {q : ∀ i : Fin N, P.recurrentDomain i → ℝ}
    (hα : ∀ i : Fin N, |α i| < 1) (hq_cont : ∀ i : Fin N, Continuous (q i)) :
    IsRecurrentHistopolant P hist hα hq_cont ↔
      componentMomentVec hα (exists_bound_of_continuous P q hq_cont) 0 =
        histogramAreaVec P hist := by
  rw [isRecurrentHistopolant_iff_def, funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [componentMomentVec_apply, componentMoment_zero_eq_intervalIntegral, histogramAreaVec_apply]

/-- Componentwise expansion of `((I_N - D_0 C) 𝐇_F)_i = h_i f_i - a_i α_i ∑_r C_{ir} h_r f_r`. -/
theorem one_sub_diagScaleMat_zero_mul_C_mulVec_histogramAreaVec {N : ℕ} (P : RecurrentPartition N)
    (hist : Fin N → ℝ) (α : Fin N → ℝ) (i : Fin N) :
    ((1 - diagScaleMat P α 0 * P.connectionMatrix).mulVec (histogramAreaVec P hist)) i =
      P.stepSize i * hist i -
        P.scaleA i * α i * ∑ r : Fin N, P.connectionMatrix i r * P.stepSize r * hist r := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, histogramAreaVec_apply]
  congr 1
  rw [← Matrix.mulVec_mulVec, diagScaleMat_def, Matrix.mulVec_diagonal, Matrix.mulVec,
    dotProduct, zero_add, pow_one, mul_comm (α i) (P.scaleA i)]
  congr 1
  exact Finset.sum_congr rfl fun r _ ↦ by rw [histogramAreaVec_apply]; ring

/-- `HistopolationIntegralCondition` holds if and only if the zeroth perturbation moment vector
`𝐐_0` equals `(I_N - D_0 C) 𝐇_F`. -/
theorem histopolationIntegralCondition_iff_perturbMomentVec_zero_eq {N : ℕ}
    (P : RecurrentPartition N) (hist : Fin N → ℝ) (α : Fin N → ℝ)
    (q : ∀ i : Fin N, P.recurrentDomain i → ℝ) :
    HistopolationIntegralCondition P hist α q ↔
      perturbMomentVec P q 0 =
        (1 - diagScaleMat P α 0 * P.connectionMatrix).mulVec (histogramAreaVec P hist) := by
  rw [histopolationIntegralCondition_iff, funext_iff]
  refine forall_congr' fun i ↦ ?_
  have ha_ne : P.scaleA i ≠ 0 := (P.scaleA_pos i).ne'
  rw [perturbMomentVec_apply, perturbMoment_zero_eq,
    one_sub_diagScaleMat_zero_mul_C_mulVec_histogramAreaVec, eq_div_iff ha_ne, mul_comm]

/-- Necessary and sufficient perturbation integral criterion for a bounded recurrent fractal
function with continuous `q_i` to solve the recurrent fractal histopolation problem. -/
theorem isRecurrentHistopolant_iff {N : ℕ} (P : RecurrentPartition N) (hist : Fin N → ℝ)
    {α : Fin N → ℝ} {q : ∀ i : Fin N, P.recurrentDomain i → ℝ}
    (hα : ∀ i : Fin N, |α i| < 1) (hq_cont : ∀ i : Fin N, Continuous (q i)) :
    IsRecurrentHistopolant P hist hα hq_cont ↔ HistopolationIntegralCondition P hist α q := by
  let M : Matrix (Fin N) (Fin N) ℝ := 1 - diagScaleMat P α 0 * P.connectionMatrix
  have hM_unit : IsUnit M := isUnit_one_sub_diagScaleMat_mul_C P α 0 hα
  have hinv_mul : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (hM_unit.map Matrix.detMonoidHom)
  have hmulVec_inj : ∀ u v : Fin N → ℝ, M.mulVec u = M.mulVec v ↔ u = v := fun u v ↦
    ⟨fun h ↦ by
      calc
        u = (M⁻¹ * M).mulVec u := by rw [hinv_mul, Matrix.one_mulVec]
        _ = M⁻¹.mulVec (M.mulVec u) := (Matrix.mulVec_mulVec u M⁻¹ M).symm
        _ = M⁻¹.mulVec (M.mulVec v) := by rw [h]
        _ = (M⁻¹ * M).mulVec v := Matrix.mulVec_mulVec v M⁻¹ M
        _ = v := by rw [hinv_mul, Matrix.one_mulVec],
      congrArg M.mulVec⟩
  rw [isRecurrentHistopolant_iff_componentMomentVec_zero_eq,
    histopolationIntegralCondition_iff_perturbMomentVec_zero_eq, ← hmulVec_inj,
    one_sub_diagScaleMat_zero_mul_C_mulVec_componentMomentVec_zero hα hq_cont]

/-- Specialization of `isRecurrentHistopolant_iff` to Lipschitz perturbation maps
`q_i : J_i → ℝ`. -/
theorem isRecurrentHistopolant_iff_of_lipschitz {N : ℕ} (P : RecurrentPartition N)
    (hist : Fin N → ℝ) {α : Fin N → ℝ} {q : ∀ i : Fin N, P.recurrentDomain i → ℝ}
    {Q : Fin N → ℝ≥0} (hα : ∀ i : Fin N, |α i| < 1)
    (hq_lip : ∀ i : Fin N, LipschitzWith (Q i) (q i)) :
    IsRecurrentHistopolant P hist hα (fun i ↦ (hq_lip i).continuous) ↔
      HistopolationIntegralCondition P hist α q :=
  isRecurrentHistopolant_iff P hist hα (fun i ↦ (hq_lip i).continuous)

/-- Total area over `[x_0, x_N]` of any recurrent fractal histopolant equals `∑_{i=1}^N h_i f_i`. -/
theorem integral_baseInterval_eq_sum_stepSize_mul_hist {N : ℕ} (P : RecurrentPartition N)
    (hist : Fin N → ℝ) {α : Fin N → ℝ} {q : ∀ i : Fin N, P.recurrentDomain i → ℝ}
    (hα : ∀ i : Fin N, |α i| < 1) (hq_cont : ∀ i : Fin N, Continuous (q i))
    (hhist : IsRecurrentHistopolant P hist hα hq_cont) :
    (∫ x in P.knot 0..P.knot (Fin.last N),
      extBoundedRFF hα (exists_bound_of_continuous P q hq_cont) x) =
    ∑ i : Fin N, P.stepSize i * hist i := by
  have htot := totalMoment_eq_sum hα hq_cont 0
  simp only [pow_zero, one_mul, componentMoment_zero_eq_intervalIntegral] at htot
  rw [htot]
  exact Finset.sum_congr rfl fun i _ ↦ hhist i

/-- Riemann box integral over `[x_0, x_N]` of any recurrent fractal histopolant equals
`∑_{i=1}^N h_i f_i`. -/
theorem riemannIntegral_baseInterval_eq_sum_stepSize_mul_hist {N : ℕ} (P : RecurrentPartition N)
    (hist : Fin N → ℝ) {α : Fin N → ℝ} {q : ∀ i : Fin N, P.recurrentDomain i → ℝ}
    (hα : ∀ i : Fin N, |α i| < 1) (hq_cont : ∀ i : Fin N, Continuous (q i))
    (hhist : IsRecurrentHistopolant P hist hα hq_cont) :
    BoxIntegral.integral
      (TauCeti.BoxIntegral.intervalBox (P.knot 0) (P.knot (Fin.last N))
        (P.strictMono_knot (Fin.lt_def.mpr P.pos)))
      BoxIntegral.IntegrationParams.Riemann
      (fun x : Fin 1 → ℝ ↦ extBoundedRFF hα (exists_bound_of_continuous P q hq_cont) (x 0))
      BoxIntegral.BoxAdditiveMap.volume =
    ∑ i : Fin N, P.stepSize i * hist i := by
  rw [boundedRFF_riemannIntegral_eq_intervalIntegral hα hq_cont,
    integral_baseInterval_eq_sum_stepSize_mul_hist P hist hα hq_cont hhist]

/-! ### Continuous-to-Bounded Bridge and Continuous Recurrent Histopolation -/

/-- Under `PerturbJoinUpCondition`, the continuous recurrent fractal interpolation function `rfif`
associated with `F_i(t, z) = α_i z + q_i(t)` coincides in `B(I)` with `boundedRFF`. -/
theorem continuousToBounded_rfif_eq_boundedRFF {N : ℕ} (P : RecurrentPartition N)
    (y : Fin (N + 1) → ℝ) {α : Fin N → ℝ} {q : ∀ i : Fin N, P.recurrentDomain i → ℝ}
    (hα : ∀ i : Fin N, |α i| < 1) (hq_cont : ∀ i : Fin N, Continuous (q i))
    (hjoin : PerturbJoinUpCondition P y α q) :
    continuousToBounded
      (rfif P y
        (fun i ↦ (continuous_const.mul continuous_snd).add ((hq_cont i).comp continuous_fst))
        ((joinUpCondition_affineVerticalMap_iff P y α q).mpr hjoin)
        (s := fun i ↦ ⟨|α i|, abs_nonneg _⟩)
        (fun i ↦ Subtype.mk_lt_mk.mpr (hα i))
        (affineVerticalMap_vertical_lip P α q)) =
    boundedRFF hα (exists_bound_of_continuous P q hq_cont) := by
  let hq := exists_bound_of_continuous P q hq_cont
  let hF_cont : ∀ i : Fin N,
      Continuous fun p : P.recurrentDomain i × ℝ ↦ α i * p.2 + q i p.1 :=
    fun i ↦ (continuous_const.mul continuous_snd).add ((hq_cont i).comp continuous_fst)
  let hJoin := (joinUpCondition_affineVerticalMap_iff P y α q).mpr hjoin
  let hs : ∀ i : Fin N, (⟨|α i|, abs_nonneg _⟩ : ℝ≥0) < 1 :=
    fun i ↦ Subtype.mk_lt_mk.mpr (hα i)
  let g := rfif P y hF_cont hJoin hs (affineVerticalMap_vertical_lip P α q)
  have hspec := rfif_spec P y hF_cont hJoin hs (affineVerticalMap_vertical_lip P α q)
  refine boundedRFF_unique hα hq (boundedOnInterval_ext fun x ↦ ?_)
  let i := P.branchIndex x.2
  have hx_half : x.1 ∈ P.halfOpenSubInterval i := P.mem_halfOpenSubInterval_branchIndex x.2
  have hx_sub : x.1 ∈ P.subInterval i := P.halfOpenSubInterval_subset_subInterval i hx_half
  let t : P.recurrentDomain i := ⟨P.domainMapInv i x.1, P.mapsTo_domainMapInv i hx_sub⟩
  rw [evalBounded_boundedRB_of_mem P α q hq (continuousToBounded g) hx_half,
    evalBounded_continuousToBounded, evalBounded_continuousToBounded]
  have hself := hspec.2 i t
  have hpt : (⟨P.domainMap i t.1,
      P.subInterval_subset_baseInterval i (P.mapsTo_domainMap i t.2)⟩ : P.baseInterval) = x :=
    Subtype.ext (P.domainMap_domainMapInv i x.1)
  exact hself.symm.trans (congrArg g hpt)

/-- Under `PerturbJoinUpCondition`, `evalBounded (boundedRFF ...)` is continuous on `I`. -/
theorem continuous_evalBounded_boundedRFF_of_joinUp {N : ℕ} (P : RecurrentPartition N)
    (y : Fin (N + 1) → ℝ) {α : Fin N → ℝ} {q : ∀ i : Fin N, P.recurrentDomain i → ℝ}
    (hα : ∀ i : Fin N, |α i| < 1) (hq_cont : ∀ i : Fin N, Continuous (q i))
    (hjoin : PerturbJoinUpCondition P y α q) :
    Continuous (evalBounded (boundedRFF hα (exists_bound_of_continuous P q hq_cont))) := by
  rw [← continuousToBounded_rfif_eq_boundedRFF P y hα hq_cont hjoin]
  exact (rfif P y _ _ _ _).continuous

/-- Under `PerturbJoinUpCondition`, `extBoundedRFF` is continuous on `P.baseInterval`. -/
theorem continuousOn_extBoundedRFF_of_joinUp {N : ℕ} (P : RecurrentPartition N)
    (y : Fin (N + 1) → ℝ) {α : Fin N → ℝ} {q : ∀ i : Fin N, P.recurrentDomain i → ℝ}
    (hα : ∀ i : Fin N, |α i| < 1) (hq_cont : ∀ i : Fin N, Continuous (q i))
    (hjoin : PerturbJoinUpCondition P y α q) :
    ContinuousOn (extBoundedRFF hα (exists_bound_of_continuous P q hq_cont)) P.baseInterval := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine (continuous_evalBounded_boundedRFF_of_joinUp P y hα hq_cont hjoin).congr fun x ↦ ?_
  exact (extBoundedRFF_of_mem hα (exists_bound_of_continuous P q hq_cont) x.2).symm

/-- Under `PerturbJoinUpCondition`, `boundedRFF` interpolates `y_k` at every knot `x_k`. -/
theorem evalBounded_boundedRFF_knot_of_joinUp {N : ℕ} (P : RecurrentPartition N)
    (y : Fin (N + 1) → ℝ) {α : Fin N → ℝ} {q : ∀ i : Fin N, P.recurrentDomain i → ℝ}
    (hα : ∀ i : Fin N, |α i| < 1) (hq_cont : ∀ i : Fin N, Continuous (q i))
    (hjoin : PerturbJoinUpCondition P y α q) (k : Fin (N + 1)) :
    evalBounded (boundedRFF hα (exists_bound_of_continuous P q hq_cont))
      ⟨P.knot k, P.knot_mem_baseInterval k⟩ = y k := by
  rw [← continuousToBounded_rfif_eq_boundedRFF P y hα hq_cont hjoin,
    evalBounded_continuousToBounded]
  exact (rfif_spec P y
    (fun i ↦ (continuous_const.mul continuous_snd).add ((hq_cont i).comp continuous_fst))
    ((joinUpCondition_affineVerticalMap_iff P y α q).mpr hjoin)
    (fun i ↦ Subtype.mk_lt_mk.mpr (hα i))
    (affineVerticalMap_vertical_lip P α q)).1 k

/-- Under `PerturbJoinUpCondition`, `boundedRFF` satisfies the self-referential functional equation
`f(L_i(t)) = α_i f(t) + q_i(t)` on all of the closed recurrent domain `J_i`. -/
theorem evalBounded_boundedRFF_domainMap_of_joinUp {N : ℕ} (P : RecurrentPartition N)
    (y : Fin (N + 1) → ℝ) {α : Fin N → ℝ} {q : ∀ i : Fin N, P.recurrentDomain i → ℝ}
    (hα : ∀ i : Fin N, |α i| < 1) (hq_cont : ∀ i : Fin N, Continuous (q i))
    (hjoin : PerturbJoinUpCondition P y α q) (i : Fin N) (t : P.recurrentDomain i) :
    evalBounded (boundedRFF hα (exists_bound_of_continuous P q hq_cont))
      ⟨P.domainMap i t.1, P.subInterval_subset_baseInterval i (P.mapsTo_domainMap i t.2)⟩ =
    α i * evalBounded (boundedRFF hα (exists_bound_of_continuous P q hq_cont))
      ⟨t.1, P.recurrentDomain_subset_baseInterval i t.2⟩ + q i t := by
  rw [← continuousToBounded_rfif_eq_boundedRFF P y hα hq_cont hjoin,
    evalBounded_continuousToBounded, evalBounded_continuousToBounded]
  exact (rfif_spec P y
    (fun j ↦ (continuous_const.mul continuous_snd).add ((hq_cont j).comp continuous_fst))
    ((joinUpCondition_affineVerticalMap_iff P y α q).mpr hjoin)
    (fun j ↦ Subtype.mk_lt_mk.mpr (hα j))
    (affineVerticalMap_vertical_lip P α q)).2 i t

/-- Necessity of `PerturbJoinUpCondition` for continuity of `boundedRFF`: if `evalBounded
(boundedRFF ...)` is continuous on `I`, then `q_i` satisfies `PerturbJoinUpCondition` with respect
to the knot values `y_k = f(x_k)`. -/
theorem perturbJoinUpCondition_of_continuous_evalBounded_boundedRFF {N : ℕ}
    (P : RecurrentPartition N) {α : Fin N → ℝ} {q : ∀ i : Fin N, P.recurrentDomain i → ℝ}
    (hα : ∀ i : Fin N, |α i| < 1) (hq_cont : ∀ i : Fin N, Continuous (q i))
    (hcont : Continuous (evalBounded (boundedRFF hα (exists_bound_of_continuous P q hq_cont)))) :
    PerturbJoinUpCondition P
      (fun k ↦ evalBounded (boundedRFF hα (exists_bound_of_continuous P q hq_cont))
        ⟨P.knot k, P.knot_mem_baseInterval k⟩) α q := by
  let hq := exists_bound_of_continuous P q hq_cont
  let f := boundedRFF hα hq
  intro i
  let tL : P.recurrentDomain i := ⟨P.knot (P.domLeft i), P.knot_mem_recurrentDomain_left i⟩
  let tR : P.recurrentDomain i := ⟨P.knot (P.domRight i), P.knot_mem_recurrentDomain_right i⟩
  have hL_half : P.domainMap i tL.1 ∈ P.halfOpenSubInterval i := by
    dsimp only [tL]; rw [P.domainMap_left i]; exact P.left_knot_mem_halfOpenSubInterval i
  have hL_eq := boundedRFF_eq_of_mem_halfOpen hα hq i tL hL_half
  have hL_pt : (⟨P.domainMap i tL.1,
      P.halfOpenSubInterval_subset_baseInterval i hL_half⟩ : P.baseInterval) =
      ⟨P.knot i.castSucc, P.knot_mem_baseInterval i.castSucc⟩ :=
    Subtype.ext (P.domainMap_left i)
  have hleft : q i tL = evalBounded f ⟨P.knot i.castSucc, P.knot_mem_baseInterval i.castSucc⟩ -
      α i * evalBounded f ⟨P.knot (P.domLeft i), P.knot_mem_baseInterval (P.domLeft i)⟩ := by
    rw [hL_pt] at hL_eq; linarith
  let g₁ : P.recurrentDomain i → ℝ := fun t ↦
    evalBounded f ⟨P.domainMap i t.1,
      P.subInterval_subset_baseInterval i (P.mapsTo_domainMap i t.2)⟩
  let g₂ : P.recurrentDomain i → ℝ := fun t ↦
    α i * evalBounded f ⟨t.1, P.recurrentDomain_subset_baseInterval i t.2⟩ + q i t
  have hg₁_cont : Continuous g₁ :=
    hcont.comp (((P.continuous_domainMap i).comp continuous_subtype_val).subtype_mk _)
  have hg₂_cont : Continuous g₂ :=
    (continuous_const.mul (hcont.comp (continuous_subtype_val.subtype_mk _))).add (hq_cont i)
  let U : Set (P.recurrentDomain i) := {t : P.recurrentDomain i | t.1 < P.knot (P.domRight i)}
  have hU_eq : ∀ t ∈ U, g₁ t = g₂ t := fun t ht ↦ by
    refine boundedRFF_eq_of_mem_halfOpen hα hq i t ?_
    rw [P.domainMap_mem_halfOpenSubInterval_iff]
    split_ifs
    · exact ⟨t.2.1, ht⟩
    · exact t.2
  have htR_clos : tR ∈ closure U := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hab : P.knot (P.domLeft i) < P.knot (P.domRight i) := P.strictMono_knot (P.dom_lt i)
    let sval : ℝ := max (P.knot (P.domLeft i)) (P.knot (P.domRight i) - ε / 2)
    have hs_lt : sval < P.knot (P.domRight i) := max_lt hab (by linarith)
    have hs_mem : sval ∈ P.recurrentDomain i := by
      rw [P.recurrentDomain_def]; exact ⟨le_max_left _ _, hs_lt.le⟩
    refine ⟨⟨sval, hs_mem⟩, hs_lt, ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq]
    dsimp only [tR]
    rw [abs_of_pos (sub_pos.mpr hs_lt)]
    linarith [le_max_right (P.knot (P.domLeft i)) (P.knot (P.domRight i) - ε / 2)]
  have hR_eq : g₁ tR = g₂ tR :=
    closure_minimal (fun t ht ↦ hU_eq t ht) (isClosed_eq hg₁_cont hg₂_cont) htR_clos
  have hR_pt : (⟨P.domainMap i tR.1,
      P.subInterval_subset_baseInterval i (P.mapsTo_domainMap i tR.2)⟩ : P.baseInterval) =
      ⟨P.knot i.succ, P.knot_mem_baseInterval i.succ⟩ :=
    Subtype.ext (P.domainMap_right i)
  have hright : q i tR = evalBounded f ⟨P.knot i.succ, P.knot_mem_baseInterval i.succ⟩ -
      α i * evalBounded f ⟨P.knot (P.domRight i), P.knot_mem_baseInterval (P.domRight i)⟩ := by
    dsimp only [g₁, g₂] at hR_eq; rw [hR_pt] at hR_eq; linarith
  exact ⟨hleft, hright⟩

/-- Exact equivalence between continuity of `boundedRFF` on `I` and `PerturbJoinUpCondition` at its
knot values `f(x_k)`. -/
theorem continuous_evalBounded_boundedRFF_iff {N : ℕ} (P : RecurrentPartition N)
    {α : Fin N → ℝ} {q : ∀ i : Fin N, P.recurrentDomain i → ℝ}
    (hα : ∀ i : Fin N, |α i| < 1) (hq_cont : ∀ i : Fin N, Continuous (q i)) :
    Continuous (evalBounded (boundedRFF hα (exists_bound_of_continuous P q hq_cont))) ↔
      PerturbJoinUpCondition P
        (fun k ↦ evalBounded (boundedRFF hα (exists_bound_of_continuous P q hq_cont))
          ⟨P.knot k, P.knot_mem_baseInterval k⟩) α q :=
  ⟨perturbJoinUpCondition_of_continuous_evalBounded_boundedRFF P hα hq_cont,
    continuous_evalBounded_boundedRFF_of_joinUp P _ hα hq_cont⟩

/-- If `q_i` satisfies both `HistopolationIntegralCondition` and `PerturbJoinUpCondition`, then
`boundedRFF` is continuous on `I`, interpolates `y_k` at every knot `x_k`, is Riemann integrable on
`[x_0, x_N]`, and solves the recurrent fractal histopolation problem. -/
theorem continuous_and_isRecurrentHistopolant_of_conditions {N : ℕ} (P : RecurrentPartition N)
    (hist : Fin N → ℝ) (y : Fin (N + 1) → ℝ) {α : Fin N → ℝ}
    {q : ∀ i : Fin N, P.recurrentDomain i → ℝ}
    (hα : ∀ i : Fin N, |α i| < 1) (hq_cont : ∀ i : Fin N, Continuous (q i))
    (hhist : HistopolationIntegralCondition P hist α q)
    (hjoin : PerturbJoinUpCondition P y α q) :
    Continuous (evalBounded (boundedRFF hα (exists_bound_of_continuous P q hq_cont))) ∧
    ContinuousOn (extBoundedRFF hα (exists_bound_of_continuous P q hq_cont)) P.baseInterval ∧
    (∀ k : Fin (N + 1),
      evalBounded (boundedRFF hα (exists_bound_of_continuous P q hq_cont))
        ⟨P.knot k, P.knot_mem_baseInterval k⟩ = y k) ∧
    MeasureTheory.IsRiemannIntegrableOn
      (extBoundedRFF hα (exists_bound_of_continuous P q hq_cont))
      (P.knot 0) (P.knot (Fin.last N)) ∧
    IsRecurrentHistopolant P hist hα hq_cont :=
  ⟨continuous_evalBounded_boundedRFF_of_joinUp P y hα hq_cont hjoin,
    continuousOn_extBoundedRFF_of_joinUp P y hα hq_cont hjoin,
    evalBounded_boundedRFF_knot_of_joinUp P y hα hq_cont hjoin,
    boundedRFF_isRiemannIntegrableOn hα hq_cont,
    (isRecurrentHistopolant_iff P hist hα hq_cont).mpr hhist⟩

/-- Specialization of `continuous_and_isRecurrentHistopolant_of_conditions` to Lipschitz
perturbation maps `q_i : J_i → ℝ`. -/
theorem continuous_and_isRecurrentHistopolant_of_lipschitz {N : ℕ} (P : RecurrentPartition N)
    (hist : Fin N → ℝ) (y : Fin (N + 1) → ℝ) {α : Fin N → ℝ}
    {q : ∀ i : Fin N, P.recurrentDomain i → ℝ} {Q : Fin N → ℝ≥0}
    (hα : ∀ i : Fin N, |α i| < 1) (hq_lip : ∀ i : Fin N, LipschitzWith (Q i) (q i))
    (hhist : HistopolationIntegralCondition P hist α q)
    (hjoin : PerturbJoinUpCondition P y α q) :
    Continuous (evalBounded
      (boundedRFF hα (exists_bound_of_continuous P q fun i ↦ (hq_lip i).continuous))) ∧
    ContinuousOn
      (extBoundedRFF hα (exists_bound_of_continuous P q fun i ↦ (hq_lip i).continuous))
      P.baseInterval ∧
    (∀ k : Fin (N + 1),
      evalBounded (boundedRFF hα (exists_bound_of_continuous P q fun i ↦ (hq_lip i).continuous))
        ⟨P.knot k, P.knot_mem_baseInterval k⟩ = y k) ∧
    MeasureTheory.IsRiemannIntegrableOn
      (extBoundedRFF hα (exists_bound_of_continuous P q fun i ↦ (hq_lip i).continuous))
      (P.knot 0) (P.knot (Fin.last N)) ∧
    IsRecurrentHistopolant P hist hα (fun i ↦ (hq_lip i).continuous) :=
  continuous_and_isRecurrentHistopolant_of_conditions P hist y hα
    (fun i ↦ (hq_lip i).continuous) hhist hjoin

/-- Full necessary and sufficient characterization of continuous recurrent fractal histopolants:
`boundedRFF` is continuous and solves the histopolation problem if and only if
`HistopolationIntegralCondition` and `PerturbJoinUpCondition` (at its knot values `f(x_k)`) hold. -/
theorem continuous_and_isRecurrentHistopolant_iff {N : ℕ} (P : RecurrentPartition N)
    (hist : Fin N → ℝ) {α : Fin N → ℝ} {q : ∀ i : Fin N, P.recurrentDomain i → ℝ}
    (hα : ∀ i : Fin N, |α i| < 1) (hq_cont : ∀ i : Fin N, Continuous (q i)) :
    Continuous (evalBounded (boundedRFF hα (exists_bound_of_continuous P q hq_cont))) ∧
      IsRecurrentHistopolant P hist hα hq_cont ↔
    HistopolationIntegralCondition P hist α q ∧
      PerturbJoinUpCondition P
        (fun k ↦ evalBounded (boundedRFF hα (exists_bound_of_continuous P q hq_cont))
          ⟨P.knot k, P.knot_mem_baseInterval k⟩) α q := by
  rw [(continuous_evalBounded_boundedRFF_iff P hα hq_cont).and
    (isRecurrentHistopolant_iff P hist hα hq_cont), and_comm]

/-! ### Independent Non-Vacuity Check (`N = 3` on `[0, 3]`) -/

private lemma integral_extPerturbQ_affine {N : ℕ} (P : RecurrentPartition N)
    (c₀ c₁ : Fin N → ℝ) (i : Fin N) :
    (∫ t in P.knot (P.domLeft i)..P.knot (P.domRight i),
      extPerturbQ P (fun j (s : P.recurrentDomain j) ↦ c₀ j * s.1 + c₁ j) i t) =
    ((c₀ i / 2) * (P.knot (P.domRight i) * P.knot (P.domRight i)) +
      c₁ i * P.knot (P.domRight i)) -
    ((c₀ i / 2) * (P.knot (P.domLeft i) * P.knot (P.domLeft i)) +
      c₁ i * P.knot (P.domLeft i)) := by
  let a := P.knot (P.domLeft i)
  let b := P.knot (P.domRight i)
  have hab : a ≤ b := P.strictMono_knot.monotone (P.dom_lt i).le
  have hcongr : (∫ t in a..b,
      extPerturbQ P (fun j (s : P.recurrentDomain j) ↦ c₀ j * s.1 + c₁ j) i t) =
      ∫ t in a..b, (c₀ i * t + c₁ i) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hab, ← P.recurrentDomain_def] at ht
    exact extPerturbQ_of_mem P _ i ht
  rw [hcongr]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ ↦ (c₀ i / 2) * (t * t) + c₁ i * t)
    (fun t _ ↦ ?_) (Continuous.intervalIntegrable (by fun_prop) a b)
  exact ((((hasDerivAt_id' t).mul (hasDerivAt_id' t)).const_mul (c₀ i / 2)).add
    ((hasDerivAt_id' t).const_mul (c₁ i))).congr_deriv (by ring)

/-- Independent joint non-vacuity check on a three-subinterval partition of `[0, 3]` with
recurrent domains `J_1 = J_3 = [0, 2]` and `J_2 = [1, 3]`, histogram `(3/2, 5/2, 3/2)`, and
scaling `α_i = 1 / 2`: exhibits both a continuous affine recurrent fractal histopolant
(satisfying weighted skew-product contractivity with `maxLipQ > 0` and `θ = 1 / 4 < (1 - a) / Q`,
knot interpolation, Riemann integrability, and total area `11 / 2`) and a genuinely
discontinuous constant recurrent fractal histopolant matching the same histogram. -/
private theorem nonvacuity_recurrent_histopolation :
    ∃ (P : RecurrentPartition 3) (hist α : Fin 3 → ℝ) (y : Fin 4 → ℝ)
      (qCont qDisc : ∀ i : Fin 3, P.recurrentDomain i → ℝ) (QCont : Fin 3 → ℝ≥0)
      (hα : ∀ i : Fin 3, |α i| < 1)
      (hqCont_lip : ∀ i : Fin 3, LipschitzWith (QCont i) (qCont i))
      (hqDisc_lip : ∀ i : Fin 3, LipschitzWith 0 (qDisc i)),
      0 < maxLipQ P QCont ∧
      (1 : ℝ) / 4 < (1 - maxScaleA P) / maxLipQ P QCont ∧
      HistopolationIntegralCondition P hist α qCont ∧
      PerturbJoinUpCondition P y α qCont ∧
      Continuous (evalBounded (boundedRFF hα (exists_bound_of_continuous P
        qCont fun i ↦ (hqCont_lip i).continuous))) ∧
      (∀ k : Fin 4, evalBounded (boundedRFF hα (exists_bound_of_continuous P
          qCont fun i ↦ (hqCont_lip i).continuous))
        ⟨P.knot k, P.knot_mem_baseInterval k⟩ = y k) ∧
      MeasureTheory.IsRiemannIntegrableOn
        (extBoundedRFF hα (exists_bound_of_continuous P
          qCont fun i ↦ (hqCont_lip i).continuous))
        (P.knot 0) (P.knot (Fin.last 3)) ∧
      IsRecurrentHistopolant P hist hα (fun i ↦ (hqCont_lip i).continuous) ∧
      (∫ x in P.knot 0..P.knot (Fin.last 3),
        extBoundedRFF hα (exists_bound_of_continuous P
          qCont fun i ↦ (hqCont_lip i).continuous) x) = 11 / 2 ∧
      HistopolationIntegralCondition P hist α qDisc ∧
      IsRecurrentHistopolant P hist hα (fun i ↦ (hqDisc_lip i).continuous) ∧
      MeasureTheory.IsRiemannIntegrableOn
        (extBoundedRFF hα (exists_bound_of_continuous P
          qDisc fun i ↦ (hqDisc_lip i).continuous))
        (P.knot 0) (P.knot (Fin.last 3)) ∧
      ¬ Continuous (evalBounded (boundedRFF hα (exists_bound_of_continuous P
        qDisc fun i ↦ (hqDisc_lip i).continuous))) := by
  let P : RecurrentPartition 3 := {
    pos := by norm_num
    knot k := (k.val : ℝ)
    strictMono_knot a b hab := Nat.cast_lt.mpr hab
    domLeft := ![0, 1, 0]
    domRight := ![2, 3, 2]
    dom_lt i := by fin_cases i <;> decide
    strict_contraction_length i := by fin_cases i <;> norm_num }
  let hist : Fin 3 → ℝ := ![3 / 2, 5 / 2, 3 / 2]
  let α : Fin 3 → ℝ := fun _ ↦ 1 / 2
  let y : Fin 4 → ℝ := ![0, 2, 2, 0]
  let qCont : ∀ i : Fin 3, P.recurrentDomain i → ℝ := fun i t ↦
    ![1 / 2, 1 / 2, -3 / 2] i * t.1 + ![0, 1 / 2, 2] i
  let qDisc : ∀ i : Fin 3, P.recurrentDomain i → ℝ := fun i _ ↦ ![1 / 2, 3 / 2, 1 / 2] i
  let QCont : Fin 3 → ℝ≥0 := ![1 / 2, 1 / 2, 3 / 2]
  have hα : ∀ i : Fin 3, |α i| < 1 := fun _ ↦ by norm_num [α]
  have hqCont_lip : ∀ i : Fin 3, LipschitzWith (QCont i) (qCont i) := fun i ↦ by
    refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
    rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq]
    have hsub : (![(1 / 2 : ℝ), 1 / 2, -3 / 2] i * s.1 + ![0, 1 / 2, 2] i) -
        (![(1 / 2 : ℝ), 1 / 2, -3 / 2] i * t.1 + ![0, 1 / 2, 2] i) =
        ![(1 / 2 : ℝ), 1 / 2, -3 / 2] i * (s.1 - t.1) := by ring
    have hcoef : |![(1 / 2 : ℝ), 1 / 2, -3 / 2] i| = (QCont i : ℝ) := by
      fin_cases i <;> norm_num [QCont]
    change |qCont i s - qCont i t| ≤ (QCont i : ℝ) * |s.1 - t.1|
    dsimp only [qCont]
    rw [hsub, abs_mul, hcoef]
  have hqDisc_lip : ∀ i : Fin 3, LipschitzWith 0 (qDisc i) := fun i ↦
    LipschitzWith.of_dist_le_mul fun s t ↦ by simp [qDisc]
  have hstep : ∀ i : Fin 3, P.stepSize i = 1 := fun i ↦ by
    rw [P.stepSize_def]; fin_cases i <;> norm_num [P]
  have hscaleA : ∀ i : Fin 3, P.scaleA i = 1 / 2 := fun i ↦ by
    rw [P.scaleA_def, hstep i, P.domainLength_def]; fin_cases i <;> norm_num [P]
  have hmaxQ : maxLipQ P QCont = 3 / 2 := by
    refine le_antisymm ?_ ?_
    · change Finset.univ.sup' _ _ ≤ (3 / 2 : ℝ)
      rw [Finset.sup'_le_iff]; intro i _; fin_cases i <;> norm_num [QCont]
    · exact (by norm_num [QCont] : (3 / 2 : ℝ) ≤ (QCont 2 : ℝ)).trans (lipQ_le_maxLipQ P QCont 2)
  have hmaxA : maxScaleA P = 1 / 2 := by
    refine le_antisymm ?_ ?_
    · change Finset.univ.sup' _ _ ≤ (1 / 2 : ℝ)
      rw [Finset.sup'_le_iff]; intro i _; rw [hscaleA i]
    · exact (hscaleA 0).symm.le.trans (scaleA_le_maxScaleA P 0)
  have hconn : ∀ i : Fin 3, ∑ r : Fin 3, P.connectionMatrix i r * P.stepSize r * hist r = 4 := by
    have hentry : ∀ j r : Fin 3, P.connectionMatrix j r =
        if (P.domLeft j ≤ r.castSucc ∧ r.succ ≤ P.domRight j) then 1 else 0 := fun j r ↦ by
      by_cases h : P.domLeft j ≤ r.castSucc ∧ r.succ ≤ P.domRight j
      · rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot h).elim]
        exact (P.connectionMatrix_apply_eq_one_iff j r).mpr
          ((P.mem_recurrentIndices_iff j r).mpr
            ((P.subInterval_subset_recurrentDomain_iff j r).mpr h))
      · rw [ite_eq_right_iff.mpr fun hyes ↦ (h hyes).elim]
        exact (P.connectionMatrix_apply_eq_zero_iff j r).mpr fun hm ↦
          h ((P.subInterval_subset_recurrentDomain_iff j r).mp
            ((P.mem_recurrentIndices_iff j r).mp hm))
    intro i
    simp_rw [hentry, hstep, Fin.sum_univ_three]
    fin_cases i <;> norm_num [P, hist]
  have hhistCont : HistopolationIntegralCondition P hist α qCont := by
    rw [histopolationIntegralCondition_iff]
    intro i
    have hq_eq : qCont = fun j (s : P.recurrentDomain j) ↦
        ![(1 / 2 : ℝ), 1 / 2, -3 / 2] j * s.1 + ![0, 1 / 2, 2] j := rfl
    rw [hq_eq, integral_extPerturbQ_affine, hconn i, hscaleA i, hstep i]
    fin_cases i <;> norm_num [P, α, hist]
  have hjoinCont : PerturbJoinUpCondition P y α qCont := by
    rw [perturbJoinUpCondition_iff]
    intro i
    fin_cases i <;> norm_num [P, α, y, qCont]
  have hmain := continuous_and_isRecurrentHistopolant_of_lipschitz P hist y hα hqCont_lip
    hhistCont hjoinCont
  have htot : (∫ x in P.knot 0..P.knot (Fin.last 3),
      extBoundedRFF hα (exists_bound_of_continuous P qCont
        fun i ↦ (hqCont_lip i).continuous) x) = 11 / 2 := by
    rw [integral_baseInterval_eq_sum_stepSize_mul_hist P hist hα
      (fun i ↦ (hqCont_lip i).continuous) hmain.2.2.2.2]
    simp_rw [hstep, Fin.sum_univ_three]
    norm_num [hist]
  have hhistDisc : HistopolationIntegralCondition P hist α qDisc := by
    rw [histopolationIntegralCondition_iff]
    intro i
    have hq_eq : qDisc = fun j (s : P.recurrentDomain j) ↦
        (0 : Fin 3 → ℝ) j * s.1 + ![1 / 2, 3 / 2, 1 / 2] j := by
      ext j s; simp [qDisc]
    rw [hq_eq, integral_extPerturbQ_affine, hconn i, hscaleA i, hstep i]
    fin_cases i <;> norm_num [P, α, hist]
  have hrecDisc : IsRecurrentHistopolant P hist hα (fun i ↦ (hqDisc_lip i).continuous) :=
    (isRecurrentHistopolant_iff_of_lipschitz P hist hα hqDisc_lip).mpr hhistDisc
  have hnot_cont : ¬ Continuous (evalBounded (boundedRFF hα (exists_bound_of_continuous P qDisc
      fun i ↦ (hqDisc_lip i).continuous))) := by
    intro hcont
    have hjoin := perturbJoinUpCondition_of_continuous_evalBounded_boundedRFF P hα
      (fun i ↦ (hqDisc_lip i).continuous) hcont
    have h0L := (hjoin 0).1
    have h0R := (hjoin 0).2
    have h1L := (hjoin 1).1
    have h2L := (hjoin 2).1
    have hdL0 : P.domLeft 0 = 0 := rfl
    have hdR0 : P.domRight 0 = 2 := rfl
    have hdL1 : P.domLeft 1 = 1 := rfl
    have hdL2 : P.domLeft 2 = 0 := rfl
    have hc0 : (0 : Fin 3).castSucc = 0 := rfl
    have hs0 : (0 : Fin 3).succ = 1 := rfl
    have hc1 : (1 : Fin 3).castSucc = 1 := rfl
    have hc2 : (2 : Fin 3).castSucc = 2 := rfl
    simp only [qDisc, α, hdL0, hdR0, hdL1, hdL2, hc0, hs0, hc1, hc2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at h0L h0R h1L h2L
    change (1 / 2 : ℝ) = _ at h2L
    linarith
  have hQ_pos : 0 < maxLipQ P QCont := by linarith [hmaxQ]
  have hθ_lt : (1 : ℝ) / 4 < (1 - maxScaleA P) / maxLipQ P QCont := by
    rw [hmaxA, hmaxQ]; norm_num
  have hriemDisc := boundedRFF_isRiemannIntegrableOn hα (fun i ↦ (hqDisc_lip i).continuous)
  exact ⟨P, hist, α, y, qCont, qDisc, QCont, hα, hqCont_lip, hqDisc_lip,
    hQ_pos, hθ_lt, hhistCont, hjoinCont, hmain.1, hmain.2.2.1, hmain.2.2.2.1, hmain.2.2.2.2,
    htot, hhistDisc, hrecDisc, hriemDisc, hnot_cont⟩

end Papers.arxiv_2609_32557
