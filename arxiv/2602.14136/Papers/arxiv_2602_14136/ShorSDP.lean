module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ata Keskin, "Comparative Evaluation of SDP,
   SOCP, and QC Convex Relaxations for Large-Scale Market-Based AC Optimal Power Flow",
   arXiv:2602.14136, https://arxiv.org/abs/2602.14136v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_14136.MarketACOPF
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Complex Shor Semidefinite Relaxation and Spectral Voltage Reconstruction

This module formalizes under standard Lean axioms Shor's complex Hermitian semidefinite
programming (SDP) relaxation of AC optimal power flow (ACOPF), its exact reference-bus
imaginary-part discrepancy on meshed networks, and dominant-eigenpair spectral voltage
reconstruction with exact rank-one ACOPF recovery, following Ata Keskin, *Comparative Evaluation
of SDP, SOCP, and QC Convex Relaxations for Large-Scale Market-Based AC Optimal Power Flow*
(`arXiv:2602.14136v1`).

## Main declarations

- `Papers.arxiv_2602_14136.complexRankOneLift`, `Papers.arxiv_2602_14136.shorLiftedComplexFlow`,
  `Papers.arxiv_2602_14136.IsComplexShorFeasible`,
  `Papers.arxiv_2602_14136.IsLiteralComplexShorFeasible`,
  `Papers.arxiv_2602_14136.convex_isComplexShorFeasible`,
  `Papers.arxiv_2602_14136.IsConservativeACOPFFeasible.isComplexShorFeasible`: complex rank-one
  voltage matrix lifting, linear lifted complex power flow, repaired and literal complex Shor SDP
  feasibility, convexity, and valid ACOPF relaxation.
- `Papers.arxiv_2602_14136.isLiteralComplexShorFeasible_zero_active_flow_of_lossless`,
  `Papers.arxiv_2602_14136.erratum_shor_complex_ref_im`: active-flow vanishing forced on lossless
  reference-bus lines by `\Im(W_{r^* v t}) = 0` and meshed 3-bus ACOPF counterexample.
- `Papers.arxiv_2602_14136.hermitianSymmetrize`, `Papers.arxiv_2602_14136.unitPhaseAlign`,
  `Papers.arxiv_2602_14136.shorDominantIndex`, `Papers.arxiv_2602_14136.shorUnrotatedVoltage`,
  `Papers.arxiv_2602_14136.shorReconstructVoltage`,
  `Papers.arxiv_2602_14136.shorReconstructVoltage_complexRankOneLift`,
  `Papers.arxiv_2602_14136.isConservativeACOPFFeasible_of_rankOne_complexShor`: Hermitian
  symmetrization, branch-cut-free phase alignment, dominant-eigenpair voltage reconstruction, and
  exact rank-one ACOPF recovery.

## Source correspondence

- Section 4.2 (`Shor's SDP Relaxation`, lines 198–292):
  - Rank-one lift and linear power flow (`\label{S_vwt_lifted_form}`, lines 203–243):
    `complexRankOneLift`, `shorLiftedComplexFlow`, `shorLiftedComplexFlow_complexRankOneLift`.
  - Relaxed power flow constraints (`\label{shor_complex_V_bounds}`–`\label{shor_complex_ref1}`,
    lines 244–262): `IsComplexShorFeasible`, `IsLiteralComplexShorFeasible`,
    `convex_isComplexShorFeasible`, `IsConservativeACOPFFeasible.isComplexShorFeasible`.
  - Spectral voltage reconstruction (lines 264–291): `hermitianSymmetrize`, `unitPhaseAlign`,
    `shorDominantIndex`, `shorUnrotatedVoltage`, `shorReconstructVoltage`,
    `shorReconstructVoltage_complexRankOneLift`,
    `isConservativeACOPFFeasible_of_rankOne_complexShor`.

## Formalization Notes

1. **Off-diagonal reference-bus imaginary-part constraints in complex Shor SDP
   (`\label{shor_complex_ref1}`, Section 4.2, lines 259–260)**: Because `V_{r^* t} = 1` gives
   `W_{r^* v t} = V_{r^* t}\overline{V_{v t}} = \overline{V_{v t}}`, imposing
   `\Im(W_{r^* v t}) = 0` and `\Im(W_{v r^* t}) = 0` for all `v ∈ V` restricts every bus voltage
   `V_{v t}` to have zero imaginary part (collinear phase angles in `{0, π}`) rather than fixing
   only the reference bus phase angle to zero (contrast the real Shor constraints
   `\label{shor_real_ref1}`, lines 378–379, which zero out products with `V^q_{r^* t}`).
   Consequently, on any lossless line `(r^*, w)` (`G_{r^* w} = 0`), any feasible point of the
   literal constraint set forces zero active power flow `p_{r^* w t} = 0`
   (`isLiteralComplexShorFeasible_zero_active_flow_of_lossless`), excluding genuine ACOPF-feasible
   operating points on meshed networks (`erratum_shor_complex_ref_im`). Retaining `W_{r^* r^* t} =
   1` (which is phase-invariant under `complexRankOneLift_mul_unit` and fixed at reconstruction by
   `unitPhaseAlign`) yields an exact relaxation equivalent to `IsRealShorFeasible`.
-/

@[expose] public section

open Matrix SimpleGraph Unitary
open scoped ComplexOrder

namespace Papers.arxiv_2602_14136

/-! ### 1. Complex Shor SDP Relaxation and Reference-Bus Discrepancy -/

section ComplexShor

/-- Complex rank-one lifted voltage matrix `W = V Vᴴ` with `(v, w)` entry `V_v * conj(V_w)`. -/
def complexRankOneLift {V : Type*} (Vphasor : V → ℂ) : Matrix V V ℂ :=
  Matrix.vecMulVec Vphasor (star Vphasor)

/-- Definitional expansion of `complexRankOneLift`. -/
lemma complexRankOneLift_def {V : Type*} (Vphasor : V → ℂ) :
    complexRankOneLift Vphasor = Matrix.vecMulVec Vphasor (star Vphasor) := rfl

/-- Entrywise evaluation of `complexRankOneLift`. -/
@[simp, grind =]
lemma complexRankOneLift_apply {V : Type*} (Vphasor : V → ℂ) (v w : V) :
    complexRankOneLift Vphasor v w = Vphasor v * star (Vphasor w) := rfl

/-- Diagonal entry of `complexRankOneLift` equals the squared voltage magnitude `‖V_v‖^2`. -/
@[grind =]
lemma complexRankOneLift_diag {V : Type*} (Vphasor : V → ℂ) (v : V) :
    complexRankOneLift Vphasor v v = ((‖Vphasor v‖ ^ 2 : ℝ) : ℂ) := by
  rw [complexRankOneLift_apply, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Real part of a diagonal entry of `complexRankOneLift` equals `‖V_v‖^2`. -/
@[grind =]
lemma complexRankOneLift_diag_re {V : Type*} (Vphasor : V → ℂ) (v : V) :
    (complexRankOneLift Vphasor v v).re = ‖Vphasor v‖ ^ 2 := by
  rw [complexRankOneLift_diag, Complex.ofReal_re]

/-- Every complex rank-one voltage lift `complexRankOneLift Vphasor` is Hermitian. -/
theorem isHermitian_complexRankOneLift {V : Type*} (Vphasor : V → ℂ) :
    (complexRankOneLift Vphasor).IsHermitian :=
  Matrix.IsHermitian.ext fun v w ↦ by simp [complexRankOneLift_apply, mul_comm]

/-- Every complex rank-one voltage lift `complexRankOneLift Vphasor` is positive semidefinite
over any bus index type `V`. -/
theorem posSemidef_complexRankOneLift {V : Type*} (Vphasor : V → ℂ) :
    (complexRankOneLift Vphasor).PosSemidef := by
  refine ⟨isHermitian_complexRankOneLift Vphasor, fun x ↦ ?_⟩
  let s : ℂ := x.sum fun i xi ↦ star xi * Vphasor i
  have hstar_s : star s = x.sum fun j xj ↦ star (Vphasor j) * xj := by
    change (starRingEnd ℂ) (∑ a ∈ x.support, star (x a) * Vphasor a) =
      ∑ j ∈ x.support, star (Vphasor j) * x j
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [mul_comm]
  have hsum :
      (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * complexRankOneLift Vphasor i j * xj) =
        s * star s := by
    have hinner (i : V) (xi : ℂ) :
        (x.sum fun j xj ↦ star xi * complexRankOneLift Vphasor i j * xj) =
          (star xi * Vphasor i) * star s := by
      rw [hstar_s, Finsupp.mul_sum]
      refine Finsupp.sum_congr fun j _ ↦ ?_
      simp only [complexRankOneLift_apply]; ring
    change ∑ i ∈ x.support, (x.sum fun j xj ↦ star (x i) * complexRankOneLift Vphasor i j * xj) =
      s * star s
    calc ∑ i ∈ x.support, (x.sum fun j xj ↦ star (x i) * complexRankOneLift Vphasor i j * xj)
        = ∑ i ∈ x.support, (star (x i) * Vphasor i) * star s :=
            Finset.sum_congr rfl fun i _ ↦ hinner i (x i)
      _ = (∑ i ∈ x.support, star (x i) * Vphasor i) * star s := (Finset.sum_mul _ _ _).symm
      _ = s * star s := rfl
  rw [hsum]
  exact mul_star_self_nonneg s

/-- Global unit-modulus phase invariance: rotating all bus voltages by a common unit complex scalar
`u` (`‖u‖ = 1`) leaves `complexRankOneLift` unchanged. -/
theorem complexRankOneLift_mul_unit {V : Type*} (Vphasor : V → ℂ) {u : ℂ} (hu : ‖u‖ = 1) :
    complexRankOneLift (fun v ↦ Vphasor v * u) = complexRankOneLift Vphasor := by
  ext v w
  simp only [complexRankOneLift_apply, star_mul']
  have huu : star u * u = 1 := by
    rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu, one_pow,
      Complex.ofReal_one]
  calc Vphasor v * u * (star (Vphasor w) * star u)
      = Vphasor v * (star u * u) * star (Vphasor w) := by ring
    _ = Vphasor v * 1 * star (Vphasor w) := by rw [huu]
    _ = Vphasor v * star (Vphasor w) := by ring

/-- Matrix-vector product of `complexRankOneLift v₀` with `u` scales `v₀` by `star v₀ ⬝ᵥ u`. -/
theorem complexRankOneLift_mulVec {V : Type*} [Fintype V] (v₀ u : V → ℂ) :
    complexRankOneLift v₀ *ᵥ u = (star v₀ ⬝ᵥ u) • v₀ := by
  ext v
  simp only [mulVec, dotProduct, complexRankOneLift_apply, Pi.star_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  ring

/-- Lifted linear complex power flow `S_{vwt} = conj(Y_{vw}) (W_{vvt} - W_{vwt})`. -/
def shorLiftedComplexFlow (Y Wvv Wvw : ℂ) : ℂ :=
  star Y * (Wvv - Wvw)

/-- Definitional expansion of `shorLiftedComplexFlow`. -/
lemma shorLiftedComplexFlow_def (Y Wvv Wvw : ℂ) :
    shorLiftedComplexFlow Y Wvv Wvw = star Y * (Wvv - Wvw) := rfl

/-- Evaluation of `shorLiftedComplexFlow`. -/
@[simp, grind =]
lemma shorLiftedComplexFlow_apply (Y Wvv Wvw : ℂ) :
    shorLiftedComplexFlow Y Wvv Wvw = star Y * (Wvv - Wvw) := rfl

/-- Additivity of `shorLiftedComplexFlow` in the matrix entry pair `(Wvv, Wvw)`. -/
lemma shorLiftedComplexFlow_add (Y Wvv₁ Wvw₁ Wvv₂ Wvw₂ : ℂ) :
    shorLiftedComplexFlow Y (Wvv₁ + Wvv₂) (Wvw₁ + Wvw₂) =
      shorLiftedComplexFlow Y Wvv₁ Wvw₁ + shorLiftedComplexFlow Y Wvv₂ Wvw₂ := by
  simp only [shorLiftedComplexFlow_apply]; ring

/-- Real-scalar homogeneity of `shorLiftedComplexFlow` in the matrix entry pair `(Wvv, Wvw)`. -/
lemma shorLiftedComplexFlow_smul (Y : ℂ) (c : ℝ) (Wvv Wvw : ℂ) :
    shorLiftedComplexFlow Y (c • Wvv) (c • Wvw) = c • shorLiftedComplexFlow Y Wvv Wvw := by
  simp only [shorLiftedComplexFlow_apply, Complex.real_smul]; ring

/-- Evaluating `shorLiftedComplexFlow` on `complexRankOneLift Vphasor` recovers the exact non-convex
AC complex power flow `acComplexPowerFlow`. -/
theorem shorLiftedComplexFlow_complexRankOneLift {V : Type*} (Y : ℂ) (Vphasor : V → ℂ) (v w : V) :
    shorLiftedComplexFlow Y (complexRankOneLift Vphasor v v) (complexRankOneLift Vphasor v w) =
      acComplexPowerFlow Y (Vphasor v) (Vphasor w) := by
  rw [acComplexPowerFlow_eq_conj_mul, shorLiftedComplexFlow_apply, complexRankOneLift_apply,
    complexRankOneLift_apply]

/-- Repaired complex Hermitian Shor SDP network feasibility over `(W, pFlow, qFlow)`, enforcing
positive semidefiniteness, Hermitian symmetry, linear complex power flow, conservative SOCP thermal
limits, squared voltage magnitude bounds, and unit diagonal normalization `W_{r^* r^* t} = 1` at
the reference bus. -/
def IsComplexShorFeasible {V T : Type*} (net : PowerNetwork V) (W : T → Matrix V V ℂ)
    (pFlow qFlow : V → V → T → ℝ) : Prop :=
  (∀ t : T, (W t).PosSemidef) ∧
  (∀ t : T, (W t).IsHermitian) ∧
  (∀ (v w : V) (t : T), net.graph.Adj v w →
    pFlow v w t = (shorLiftedComplexFlow (net.seriesAdmittance v w) (W t v v) (W t v w)).re) ∧
  (∀ (v w : V) (t : T), net.graph.Adj v w →
    qFlow v w t = (shorLiftedComplexFlow (net.seriesAdmittance v w) (W t v v) (W t v w)).im) ∧
  IsSOCPThermalBounded net pFlow qFlow ∧
  (∀ (v : V) (t : T), (net.vMin v) ^ 2 ≤ (W t v v).re ∧ (W t v v).re ≤ (net.vMax v) ^ 2) ∧
  (∀ t : T, W t net.refBus net.refBus = 1)

/-- Definitional expansion of `IsComplexShorFeasible`. -/
lemma isComplexShorFeasible_def {V T : Type*} (net : PowerNetwork V) (W : T → Matrix V V ℂ)
    (pFlow qFlow : V → V → T → ℝ) :
    IsComplexShorFeasible net W pFlow qFlow ↔
      (∀ t : T, (W t).PosSemidef) ∧
      (∀ t : T, (W t).IsHermitian) ∧
      (∀ (v w : V) (t : T), net.graph.Adj v w →
        pFlow v w t = (shorLiftedComplexFlow (net.seriesAdmittance v w) (W t v v) (W t v w)).re) ∧
      (∀ (v w : V) (t : T), net.graph.Adj v w →
        qFlow v w t = (shorLiftedComplexFlow (net.seriesAdmittance v w) (W t v v) (W t v w)).im) ∧
      IsSOCPThermalBounded net pFlow qFlow ∧
      (∀ (v : V) (t : T), (net.vMin v) ^ 2 ≤ (W t v v).re ∧ (W t v v).re ≤ (net.vMax v) ^ 2) ∧
      (∀ t : T, W t net.refBus net.refBus = 1) := Iff.rfl

/-- Equivalence characterization of `IsComplexShorFeasible`. -/
@[simp, grind =]
lemma isComplexShorFeasible_iff {V T : Type*} {net : PowerNetwork V} {W : T → Matrix V V ℂ}
    {pFlow qFlow : V → V → T → ℝ} :
    IsComplexShorFeasible net W pFlow qFlow ↔
      (∀ t : T, (W t).PosSemidef) ∧
      (∀ t : T, (W t).IsHermitian) ∧
      (∀ (v w : V) (t : T), net.graph.Adj v w →
        pFlow v w t = (shorLiftedComplexFlow (net.seriesAdmittance v w) (W t v v) (W t v w)).re) ∧
      (∀ (v w : V) (t : T), net.graph.Adj v w →
        qFlow v w t = (shorLiftedComplexFlow (net.seriesAdmittance v w) (W t v v) (W t v w)).im) ∧
      IsSOCPThermalBounded net pFlow qFlow ∧
      (∀ (v : V) (t : T), (net.vMin v) ^ 2 ≤ (W t v v).re ∧ (W t v v).re ≤ (net.vMax v) ^ 2) ∧
      (∀ t : T, W t net.refBus net.refBus = 1) := Iff.rfl

/-- Literal complex Shor SDP feasibility augmenting `IsComplexShorFeasible` with the off-diagonal
imaginary-part equations `Im(W_{r^* v t}) = 0` and `Im(W_{v r^* t}) = 0` for all `v ∈ V`. -/
def IsLiteralComplexShorFeasible {V T : Type*} (net : PowerNetwork V) (W : T → Matrix V V ℂ)
    (pFlow qFlow : V → V → T → ℝ) : Prop :=
  IsComplexShorFeasible net W pFlow qFlow ∧
  (∀ (v : V) (t : T), (W t net.refBus v).im = 0 ∧ (W t v net.refBus).im = 0)

/-- Definitional expansion of `IsLiteralComplexShorFeasible`. -/
lemma isLiteralComplexShorFeasible_def {V T : Type*} (net : PowerNetwork V) (W : T → Matrix V V ℂ)
    (pFlow qFlow : V → V → T → ℝ) :
    IsLiteralComplexShorFeasible net W pFlow qFlow ↔
      IsComplexShorFeasible net W pFlow qFlow ∧
      (∀ (v : V) (t : T), (W t net.refBus v).im = 0 ∧ (W t v net.refBus).im = 0) := Iff.rfl

/-- Equivalence characterization of `IsLiteralComplexShorFeasible`. -/
@[simp, grind =]
lemma isLiteralComplexShorFeasible_iff {V T : Type*} {net : PowerNetwork V} {W : T → Matrix V V ℂ}
    {pFlow qFlow : V → V → T → ℝ} :
    IsLiteralComplexShorFeasible net W pFlow qFlow ↔
      IsComplexShorFeasible net W pFlow qFlow ∧
      (∀ (v : V) (t : T), (W t net.refBus v).im = 0 ∧ (W t v net.refBus).im = 0) := Iff.rfl

/-- Every literal complex Shor feasible point satisfies `IsComplexShorFeasible`. -/
theorem IsLiteralComplexShorFeasible.isComplexShorFeasible {V T : Type*} {net : PowerNetwork V}
    {W : T → Matrix V V ℂ} {pFlow qFlow : V → V → T → ℝ}
    (h : IsLiteralComplexShorFeasible net W pFlow qFlow) :
    IsComplexShorFeasible net W pFlow qFlow := h.1

/-- Real scalar multiplication preserves Hermitian symmetry of complex matrices. -/
lemma isHermitian_real_smul_complex {I : Type*} {M : Matrix I I ℂ}
    (hM : M.IsHermitian) (a : ℝ) : (a • M).IsHermitian := by
  ext i j
  change (starRingEnd ℂ) (a • M j i) = a • M i j
  rw [Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal, ← hM.apply i j]; rfl

/-- Nonnegative real scalar multiplication preserves positive semidefiniteness of complex matrices.
-/
lemma posSemidef_real_smul_complex {I : Type*} {M : Matrix I I ℂ}
    (hM : M.PosSemidef) {a : ℝ} (ha : 0 ≤ a) : (a • M).PosSemidef := by
  refine ⟨isHermitian_real_smul_complex hM.isHermitian a, fun x ↦ ?_⟩
  have hsum :
      (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (a • M) i j * xj) =
        (a : ℂ) * (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * M i j * xj) := by
    rw [Finsupp.mul_sum]
    refine Finsupp.sum_congr fun i _ ↦ ?_
    rw [Finsupp.mul_sum]
    refine Finsupp.sum_congr fun j _ ↦ ?_
    change star (x i) * (a • M i j) * x j = _
    rw [Complex.real_smul]; ring
  rw [hsum]
  exact mul_nonneg (Complex.nonneg_iff.mpr ⟨ha, rfl⟩) (hM.2 x)

/-- Convex combination preserves SOCP thermal bounds `IsSOCPThermalBounded`. -/
lemma isSOCPThermalBounded_convex_combo {V T : Type*} {net : PowerNetwork V}
    {p₁ q₁ p₂ q₂ : V → V → T → ℝ}
    (h₁ : IsSOCPThermalBounded net p₁ q₁) (h₂ : IsSOCPThermalBounded net p₂ q₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsSOCPThermalBounded net (a • p₁ + b • p₂) (a • q₁ + b • q₂) := by
  intro v w t hadj
  let x₁ : EuclideanSpace ℝ (Fin 2) := !₂[p₁ v w t, q₁ v w t]
  let x₂ : EuclideanSpace ℝ (Fin 2) := !₂[p₂ v w t, q₂ v w t]
  have hvec :
      (!₂[(a • p₁ + b • p₂) v w t, (a • q₁ + b • q₂) v w t] : EuclideanSpace ℝ (Fin 2)) =
        a • x₁ + b • x₂ := by
    ext k; fin_cases k <;> rfl
  rw [hvec]
  calc ‖a • x₁ + b • x₂‖
      ≤ ‖a • x₁‖ + ‖b • x₂‖ := norm_add_le _ _
    _ = a * ‖x₁‖ + b * ‖x₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * (net.iMax v w * net.vMin v) + b * (net.iMax v w * net.vMin v) :=
        add_le_add (mul_le_mul_of_nonneg_left (h₁ v w t hadj) ha)
          (mul_le_mul_of_nonneg_left (h₂ v w t hadj) hb)
    _ = net.iMax v w * net.vMin v := by linear_combination (net.iMax v w * net.vMin v) * hab

/-- Convex combination preserves closed real intervals `[lo, hi]`. -/
lemma real_interval_convex_combo {lo hi x₁ x₂ a b : ℝ}
    (h₁ : lo ≤ x₁ ∧ x₁ ≤ hi) (h₂ : lo ≤ x₂ ∧ x₂ ≤ hi)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    lo ≤ a * x₁ + b * x₂ ∧ a * x₁ + b * x₂ ≤ hi :=
  ⟨by linarith [mul_le_mul_of_nonneg_left h₁.1 ha, mul_le_mul_of_nonneg_left h₂.1 hb,
        show a * lo + b * lo = lo by linear_combination lo * hab],
   by linarith [mul_le_mul_of_nonneg_left h₁.2 ha, mul_le_mul_of_nonneg_left h₂.2 hb,
        show a * hi + b * hi = hi by linear_combination hi * hab]⟩

/-- Convexity of the repaired complex Shor SDP feasible set over `(W, pFlow, qFlow)`. -/
theorem convex_isComplexShorFeasible {V T : Type*} (net : PowerNetwork V) :
    Convex ℝ {x : (T → Matrix V V ℂ) × (V → V → T → ℝ) × (V → V → T → ℝ) |
      IsComplexShorFeasible net x.1 x.2.1 x.2.2} := by
  rintro ⟨W₁, p₁, q₁⟩ ⟨hpsd₁, hherm₁, hp₁, hq₁, hsocp₁, hv₁, href₁⟩
    ⟨W₂, p₂, q₂⟩ ⟨hpsd₂, hherm₂, hp₂, hq₂, hsocp₂, hv₂, href₂⟩ a b ha hb hab
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun v w t hadj ↦ ?_, fun v w t hadj ↦ ?_,
    isSOCPThermalBounded_convex_combo hsocp₁ hsocp₂ ha hb hab, fun v t ↦ ?_, fun t ↦ ?_⟩
  · exact (posSemidef_real_smul_complex (hpsd₁ t) ha).add
      (posSemidef_real_smul_complex (hpsd₂ t) hb)
  · exact (isHermitian_real_smul_complex (hherm₁ t) a).add
      (isHermitian_real_smul_complex (hherm₂ t) b)
  · change a * p₁ v w t + b * p₂ v w t =
      (shorLiftedComplexFlow (net.seriesAdmittance v w)
        (a • W₁ t v v + b • W₂ t v v) (a • W₁ t v w + b • W₂ t v w)).re
    rw [shorLiftedComplexFlow_add, shorLiftedComplexFlow_smul, shorLiftedComplexFlow_smul,
      Complex.add_re, Complex.smul_re, Complex.smul_re]
    have h1 := hp₁ v w t hadj; have h2 := hp₂ v w t hadj
    change p₁ v w t = _ at h1; change p₂ v w t = _ at h2
    rw [h1, h2]; rfl
  · change a * q₁ v w t + b * q₂ v w t =
      (shorLiftedComplexFlow (net.seriesAdmittance v w)
        (a • W₁ t v v + b • W₂ t v v) (a • W₁ t v w + b • W₂ t v w)).im
    rw [shorLiftedComplexFlow_add, shorLiftedComplexFlow_smul, shorLiftedComplexFlow_smul,
      Complex.add_im, Complex.smul_im, Complex.smul_im]
    have h1 := hq₁ v w t hadj; have h2 := hq₂ v w t hadj
    change q₁ v w t = _ at h1; change q₂ v w t = _ at h2
    rw [h1, h2]; rfl
  · change (net.vMin v) ^ 2 ≤ ((a : ℂ) * W₁ t v v + (b : ℂ) * W₂ t v v).re ∧
      ((a : ℂ) * W₁ t v v + (b : ℂ) * W₂ t v v).re ≤ (net.vMax v) ^ 2
    rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    exact real_interval_convex_combo (hv₁ v t) (hv₂ v t) ha hb hab
  · change (a : ℂ) * W₁ t net.refBus net.refBus + (b : ℂ) * W₂ t net.refBus net.refBus = 1
    have h1 := href₁ t; have h2 := href₂ t
    change W₁ t net.refBus net.refBus = 1 at h1; change W₂ t net.refBus net.refBus = 1 at h2
    rw [h1, h2, mul_one, mul_one, ← Complex.ofReal_add, hab, Complex.ofReal_one]

/-- Convexity of the literal complex Shor SDP feasible set over `(W, pFlow, qFlow)`. -/
theorem convex_isLiteralComplexShorFeasible {V T : Type*} (net : PowerNetwork V) :
    Convex ℝ {x : (T → Matrix V V ℂ) × (V → V → T → ℝ) × (V → V → T → ℝ) |
      IsLiteralComplexShorFeasible net x.1 x.2.1 x.2.2} := by
  rintro ⟨W₁, p₁, q₁⟩ h₁ ⟨W₂, p₂, q₂⟩ h₂ a b ha hb hab
  refine ⟨convex_isComplexShorFeasible net h₁.1 h₂.1 ha hb hab, fun v t ↦ ?_⟩
  rcases h₁.2 v t with ⟨h₁a, h₁b⟩; rcases h₂.2 v t with ⟨h₂a, h₂b⟩
  change (W₁ t net.refBus v).im = 0 at h₁a; change (W₁ t v net.refBus).im = 0 at h₁b
  change (W₂ t net.refBus v).im = 0 at h₂a; change (W₂ t v net.refBus).im = 0 at h₂b
  constructor
  · change (a • W₁ t net.refBus v + b • W₂ t net.refBus v).im = 0
    simp only [Complex.add_im, Complex.smul_im, smul_eq_mul, h₁a, h₂a, mul_zero, add_zero]
  · change (a • W₁ t v net.refBus + b • W₂ t v net.refBus).im = 0
    simp only [Complex.add_im, Complex.smul_im, smul_eq_mul, h₁b, h₂b, mul_zero, add_zero]

/-- Convexity of the coupled continuous market-clearing Complex Shor SDP feasible region. -/
theorem convex_marketComplexShor {V B S LB LS T : Type*} [Fintype V] [Fintype LB] [Fintype LS]
    (net : PowerNetwork V) [DecidableRel net.graph.Adj]
    (mkt : MarketParticipants V B S LB LS T) :
    Convex ℝ {x : MarketDispatch V B S LB LS T × (T → Matrix V V ℂ) |
      IsMarketBidFeasible mkt x.1 ∧ IsContinuousCommitment x.1 ∧
        IsNodalBalanced net mkt x.1 ∧ IsComplexShorFeasible net x.2 x.1.pFlow x.1.qFlow} := by
  rintro ⟨d₁, W₁⟩ ⟨hb₁, hc₁, hn₁, hs₁⟩ ⟨d₂, W₂⟩ ⟨hb₂, hc₂, hn₂, hs₂⟩ a b ha hb hab
  obtain ⟨hb', hc', hn'⟩ := convex_marketContinuousBase net mkt ⟨hb₁, hc₁, hn₁⟩ ⟨hb₂, hc₂, hn₂⟩
    ha hb hab
  refine ⟨hb', hc', hn', ?_⟩
  have hconv := convex_isComplexShorFeasible net (T := T)
  exact hconv (x := (W₁, d₁.pFlow, d₁.qFlow)) (y := (W₂, d₂.pFlow, d₂.qFlow)) hs₁ hs₂ ha hb hab

/-- **Relaxation validity of Complex Shor SDP**: under nonnegative minimum voltage bounds, lifting
any conservatively feasible ACOPF solution `(Vphasor, pFlow, qFlow)` via `W t = V_t V_tᴴ` yields a
feasible point of `IsComplexShorFeasible`. -/
theorem IsConservativeACOPFFeasible.isComplexShorFeasible {V T : Type*} {net : PowerNetwork V}
    {Vphasor : V → T → ℂ} {pFlow qFlow : V → V → T → ℝ}
    (hvMin : ∀ v : V, 0 ≤ net.vMin v)
    (h : IsConservativeACOPFFeasible net Vphasor pFlow qFlow) :
    IsComplexShorFeasible net (fun t ↦ complexRankOneLift (Vphasor · t)) pFlow qFlow := by
  rcases h with ⟨hPF, hV, hSOCP, hRef⟩
  refine ⟨fun t ↦ posSemidef_complexRankOneLift _,
    fun t ↦ isHermitian_complexRankOneLift _,
    fun v w t hadj ↦ ?_, fun v w t hadj ↦ ?_, hSOCP, fun v t ↦ ?_, fun t ↦ ?_⟩
  · have hS := congrArg Complex.re (hPF v w t hadj)
    rw [complexFlow_re] at hS
    change pFlow v w t = (acComplexPowerFlow (net.seriesAdmittance v w)
      (Vphasor v t) (Vphasor w t)).re at hS
    exact hS.trans (congrArg Complex.re (shorLiftedComplexFlow_complexRankOneLift
      (net.seriesAdmittance v w) (Vphasor · t) v w)).symm
  · have hS := congrArg Complex.im (hPF v w t hadj)
    rw [complexFlow_im] at hS
    change qFlow v w t = (acComplexPowerFlow (net.seriesAdmittance v w)
      (Vphasor v t) (Vphasor w t)).im at hS
    exact hS.trans (congrArg Complex.im (shorLiftedComplexFlow_complexRankOneLift
      (net.seriesAdmittance v w) (Vphasor · t) v w)).symm
  · rw [complexRankOneLift_diag_re]
    exact ⟨pow_le_pow_left₀ (hvMin v) (hV v t).1 2,
      pow_le_pow_left₀ (norm_nonneg _) (hV v t).2 2⟩
  · simp [complexRankOneLift_apply, hRef t]

/-- Under the literal reference-bus imaginary constraint `IsLiteralComplexShorFeasible`, active
power flow `pFlow net.refBus w t` vanishes identically on every lossless line (`gLine = 0`)
incident to `net.refBus`. -/
theorem isLiteralComplexShorFeasible_zero_active_flow_of_lossless {V T : Type*}
    {net : PowerNetwork V} {W : T → Matrix V V ℂ} {pFlow qFlow : V → V → T → ℝ}
    (h : IsLiteralComplexShorFeasible net W pFlow qFlow) {w : V} (t : T)
    (hadj : net.graph.Adj net.refBus w) (hg : net.gLine net.refBus w = 0) :
    pFlow net.refBus w t = 0 := by
  rcases h with ⟨⟨-, -, hp, -, -, -, href0⟩, href1⟩
  rw [hp net.refBus w t hadj, shorLiftedComplexFlow_apply, PowerNetwork.seriesAdmittance_apply, hg,
    href0 t]
  have him : (W t net.refBus w).im = 0 := (href1 w t).1
  simp [RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, him]

/-- **Reference-bus imaginary-constraint discrepancy witness**: on the meshed 3-bus lossless
triangle network `net := meshedTriangleNet 0 (-1)`, the voltage profile
`![1, ⟨4/5, -3/5⟩, 1]` and its exact AC flows `(pFlow, qFlow)` satisfy both
`IsConservativeACOPFFeasible` and `IsClassicalACOPFFeasible` with strictly positive active power
transfer `pFlow 0 1 () = 3 / 5 > 0`, and its rank-one lift `W` satisfies `IsComplexShorFeasible`,
yet no matrix trajectory `W'` satisfies `IsLiteralComplexShorFeasible net W' pFlow qFlow`. -/
theorem erratum_shor_complex_ref_im :
    let net := meshedTriangleNet 0 (-1)
    let Vphasor : Fin 3 → Unit → ℂ := ![fun _ ↦ 1, fun _ ↦ ⟨4 / 5, -3 / 5⟩, fun _ ↦ 1]
    let pFlow : Fin 3 → Fin 3 → Unit → ℝ := fun v w t ↦
      (acComplexPowerFlow (net.seriesAdmittance v w) (Vphasor v t) (Vphasor w t)).re
    let qFlow : Fin 3 → Fin 3 → Unit → ℝ := fun v w t ↦
      (acComplexPowerFlow (net.seriesAdmittance v w) (Vphasor v t) (Vphasor w t)).im
    let W : Unit → Matrix (Fin 3) (Fin 3) ℂ := fun t ↦ complexRankOneLift (Vphasor · t)
    net.IsMeshed ∧
      IsConservativeACOPFFeasible net Vphasor pFlow qFlow ∧
      IsClassicalACOPFFeasible net Vphasor pFlow qFlow ∧
      pFlow 0 1 () = 3 / 5 ∧
      0 < pFlow 0 1 () ∧
      IsComplexShorFeasible net W pFlow qFlow ∧
      ¬ IsLiteralComplexShorFeasible net W pFlow qFlow ∧
      ¬ ∃ W' : Unit → Matrix (Fin 3) (Fin 3) ℂ,
          IsLiteralComplexShorFeasible net W' pFlow qFlow := by
  intro net Vphasor pFlow qFlow W
  have hnorm1 : ‖(⟨4 / 5, -3 / 5⟩ : ℂ)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply]; norm_num
  have hvMin_pos : ∀ v : Fin 3, 0 < net.vMin v := fun _ ↦ by
    change (0 : ℝ) < 9 / 10; norm_num
  have hCons : IsConservativeACOPFFeasible net Vphasor pFlow qFlow := by
    refine ⟨fun v w t _ ↦ Complex.ext rfl rfl, ?_, ?_, fun _ ↦ rfl⟩
    · intro v _; fin_cases v <;>
        (change (9 / 10 : ℝ) ≤ _ ∧ _ ≤ 11 / 10; simp [Vphasor, hnorm1]; norm_num)
    · intro v w _ _
      have hv : ‖Vphasor v ()‖ = 1 := by fin_cases v <;> simp [Vphasor, hnorm1]
      have hw : ‖Vphasor w ()‖ = 1 := by fin_cases w <;> simp [Vphasor, hnorm1]
      have hY : ‖net.seriesAdmittance v w‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
        change (0 : ℝ) * 0 + (-1 : ℝ) * (-1) = 1 ^ 2; norm_num
      have heucl :
          ‖(!₂[pFlow v w (), qFlow v w ()] : EuclideanSpace ℝ (Fin 2))‖ =
            ‖acComplexPowerFlow (net.seriesAdmittance v w) (Vphasor v ()) (Vphasor w ())‖ := by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply]
        simp [pFlow, qFlow, sq]
      rw [heucl, acComplexPowerFlow_def, norm_mul, norm_star, lineCurrent_def, norm_mul, hv, hY,
        one_mul, one_mul]
      calc ‖Vphasor v () - Vphasor w ()‖
          ≤ ‖Vphasor v ()‖ + ‖Vphasor w ()‖ := norm_sub_le _ _
        _ = 2 := by rw [hv, hw]; norm_num
        _ ≤ net.iMax v w * net.vMin v := by
            change (2 : ℝ) ≤ 10 * (9 / 10); norm_num
  have hp01 : pFlow 0 1 () = 3 / 5 := by
    change (acComplexPowerFlow ⟨0, -1⟩ 1 ⟨4 / 5, -3 / 5⟩).re = 3 / 5
    rw [acComplexPowerFlow_rect_re, mul_conj_re, mul_conj_im]; norm_num
  have hNoLit : ¬ ∃ W' : Unit → Matrix (Fin 3) (Fin 3) ℂ,
      IsLiteralComplexShorFeasible net W' pFlow qFlow := by
    rintro ⟨W', hW'⟩
    have h0 := isLiteralComplexShorFeasible_zero_active_flow_of_lossless hW' (w := 1) ()
      (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1) rfl
    change pFlow 0 1 () = 0 at h0
    linarith [hp01]
  exact ⟨meshedTriangleNet_isMeshed 0 (-1), hCons, hCons.isClassicalACOPFFeasible hvMin_pos,
    hp01, by linarith [hp01], hCons.isComplexShorFeasible (fun v ↦ (hvMin_pos v).le),
    fun hW ↦ hNoLit ⟨W, hW⟩, hNoLit⟩

end ComplexShor

/-! ### 2. Spectral Voltage Reconstruction and Exact Rank-One Recovery -/

section SpectralReconstruction

/-- Hermitian part `(1/2) (W + Wᴴ)` of a complex matrix `W`, used to eliminate numerical
asymmetries prior to eigendecomposition. -/
noncomputable def hermitianSymmetrize {V : Type*} (W : Matrix V V ℂ) : Matrix V V ℂ :=
  (2⁻¹ : ℂ) • (W + Wᴴ)

/-- Definitional expansion of `hermitianSymmetrize`. -/
lemma hermitianSymmetrize_def {V : Type*} (W : Matrix V V ℂ) :
    hermitianSymmetrize W = (2⁻¹ : ℂ) • (W + Wᴴ) := rfl

/-- Entrywise evaluation of `hermitianSymmetrize`. -/
@[simp, grind =]
lemma hermitianSymmetrize_apply {V : Type*} (W : Matrix V V ℂ) (v w : V) :
    hermitianSymmetrize W v w = (2⁻¹ : ℂ) * (W v w + star (W w v)) := rfl

/-- For any matrix `W`, `hermitianSymmetrize W` is Hermitian. -/
theorem isHermitian_hermitianSymmetrize {V : Type*} (W : Matrix V V ℂ) :
    (hermitianSymmetrize W).IsHermitian := by
  ext v w
  simp only [conjTranspose_apply, hermitianSymmetrize_apply, star_mul', star_add, RCLike.star_def,
    star_inv₀, map_ofNat]
  rw [starRingEnd_self_apply]
  ring

/-- `hermitianSymmetrize` fixes every matrix that is already Hermitian. -/
@[simp]
theorem hermitianSymmetrize_eq_self_of_isHermitian {V : Type*} {W : Matrix V V ℂ}
    (hW : W.IsHermitian) : hermitianSymmetrize W = W := by
  rw [hermitianSymmetrize_def, hW.eq, ← two_smul ℂ W, smul_smul]; norm_num

/-- Algebraic unit-phase alignment factor `conj(z) / ‖z‖` (with `1` at `z = 0`), realizing
`exp(-j arg(z))` on `ℂ` without branch-cut discontinuities. -/
noncomputable def unitPhaseAlign (z : ℂ) : ℂ :=
  if z = 0 then 1 else star z / (‖z‖ : ℂ)

/-- Definitional expansion of `unitPhaseAlign`. -/
lemma unitPhaseAlign_def (z : ℂ) :
    unitPhaseAlign z = if z = 0 then 1 else star z / (‖z‖ : ℂ) := rfl

/-- Value of `unitPhaseAlign` at `0`. -/
@[simp, grind =]
lemma unitPhaseAlign_zero : unitPhaseAlign 0 = 1 := by simp [unitPhaseAlign_def]

/-- Value of `unitPhaseAlign` away from `0`. -/
lemma unitPhaseAlign_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    unitPhaseAlign z = star z / (‖z‖ : ℂ) := by
  rw [unitPhaseAlign_def, ite_eq_right hz]

/-- `unitPhaseAlign z` always lies on the complex unit circle (`‖unitPhaseAlign z‖ = 1`). -/
@[simp, grind =]
theorem norm_unitPhaseAlign (z : ℂ) : ‖unitPhaseAlign z‖ = 1 := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [unitPhaseAlign_of_ne_zero hz, norm_div, norm_star, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg z), div_self (norm_ne_zero_iff.mpr hz)]

/-- Multiplying any complex number `z` by `unitPhaseAlign z` yields the real nonnegative modulus
`(‖z‖ : ℂ)`. -/
@[simp, grind =]
theorem mul_unitPhaseAlign (z : ℂ) : z * unitPhaseAlign z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [hz]
  · have hnorm_ne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    rw [unitPhaseAlign_of_ne_zero hz, mul_div_assoc', RCLike.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq, mul_div_cancel_right₀ _ hnorm_ne]

/-- Real part of `z * unitPhaseAlign z` equals `‖z‖`. -/
theorem mul_unitPhaseAlign_re (z : ℂ) : (z * unitPhaseAlign z).re = ‖z‖ := by
  rw [mul_unitPhaseAlign, Complex.ofReal_re]

/-- Imaginary part of `z * unitPhaseAlign z` vanishes identically. -/
theorem mul_unitPhaseAlign_im (z : ℂ) : (z * unitPhaseAlign z).im = 0 := by
  rw [mul_unitPhaseAlign, Complex.ofReal_im]

/-- For every nonzero `z : ℂ`, `unitPhaseAlign z` coincides with `exp(-j arg(z))`. -/
theorem unitPhaseAlign_eq_exp_neg_arg {z : ℂ} (hz : z ≠ 0) :
    unitPhaseAlign z = Complex.exp (-(Complex.arg z : ℂ) * Complex.I) := by
  apply mul_left_cancel₀ hz
  rw [mul_unitPhaseAlign]
  have hzero : (Complex.arg z : ℂ) * Complex.I + -(Complex.arg z : ℂ) * Complex.I = 0 := by ring
  calc (‖z‖ : ℂ) = (‖z‖ : ℂ) * Complex.exp 0 := by rw [Complex.exp_zero, mul_one]
    _ = (‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I +
          -(Complex.arg z : ℂ) * Complex.I) := by rw [hzero]
    _ = (‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I) *
          Complex.exp (-(Complex.arg z : ℂ) * Complex.I) := by rw [Complex.exp_add, mul_assoc]
    _ = z * Complex.exp (-(Complex.arg z : ℂ) * Complex.I) := by
          rw [Complex.norm_mul_exp_arg_mul_I]

/-- Chosen dominant eigenvalue index maximizing `(isHermitian_hermitianSymmetrize W).eigenvalues`
over a finite bus set containing `refBus`. -/
noncomputable def shorDominantIndex {V : Type*} [Fintype V] [DecidableEq V]
    (refBus : V) (W : Matrix V V ℂ) : V :=
  (Finset.exists_max_image Finset.univ (isHermitian_hermitianSymmetrize W).eigenvalues
    ⟨refBus, Finset.mem_univ refBus⟩).choose

/-- Maximality specification of `shorDominantIndex`. -/
theorem shorDominantIndex_spec {V : Type*} [Fintype V] [DecidableEq V]
    (refBus : V) (W : Matrix V V ℂ) (k : V) :
    (isHermitian_hermitianSymmetrize W).eigenvalues k ≤
      (isHermitian_hermitianSymmetrize W).eigenvalues (shorDominantIndex refBus W) :=
  (Finset.exists_max_image Finset.univ (isHermitian_hermitianSymmetrize W).eigenvalues
    ⟨refBus, Finset.mem_univ refBus⟩).choose_spec.2 k (Finset.mem_univ k)

/-- Unrotated dominant-eigenpair complex voltage estimate `V̂_t = √(max(0, λ₁)) u₁`. -/
noncomputable def shorUnrotatedVoltage {V : Type*} [Fintype V] [DecidableEq V]
    (refBus : V) (W : Matrix V V ℂ) (v : V) : ℂ :=
  let hH := isHermitian_hermitianSymmetrize W
  let kMax := shorDominantIndex refBus W
  (Real.sqrt (max 0 (hH.eigenvalues kMax)) : ℂ) * hH.eigenvectorBasis kMax v

/-- Definitional expansion of `shorUnrotatedVoltage`. -/
lemma shorUnrotatedVoltage_def {V : Type*} [Fintype V] [DecidableEq V]
    (refBus : V) (W : Matrix V V ℂ) (v : V) :
    shorUnrotatedVoltage refBus W v =
      (Real.sqrt (max 0 ((isHermitian_hermitianSymmetrize W).eigenvalues
        (shorDominantIndex refBus W))) : ℂ) *
        (isHermitian_hermitianSymmetrize W).eigenvectorBasis
          (shorDominantIndex refBus W) v := rfl

/-- Complex Shor spectral voltage reconstruction `V_t = V̂_t * unitPhaseAlign(V̂_{r^* t})`,
extracting the dominant rank-one component of `hermitianSymmetrize W` and rotating the global phase
so the reference bus has zero phase angle. -/
noncomputable def shorReconstructVoltage {V : Type*} [Fintype V] [DecidableEq V]
    (refBus : V) (W : Matrix V V ℂ) (v : V) : ℂ :=
  shorUnrotatedVoltage refBus W v * unitPhaseAlign (shorUnrotatedVoltage refBus W refBus)

/-- Definitional expansion of `shorReconstructVoltage`. -/
lemma shorReconstructVoltage_def {V : Type*} [Fintype V] [DecidableEq V]
    (refBus : V) (W : Matrix V V ℂ) :
    shorReconstructVoltage refBus W = fun v ↦
      shorUnrotatedVoltage refBus W v *
        unitPhaseAlign (shorUnrotatedVoltage refBus W refBus) := rfl

/-- Pointwise evaluation of `shorReconstructVoltage`. -/
@[simp, grind =]
lemma shorReconstructVoltage_apply {V : Type*} [Fintype V] [DecidableEq V]
    (refBus : V) (W : Matrix V V ℂ) (v : V) :
    shorReconstructVoltage refBus W v =
      shorUnrotatedVoltage refBus W v *
        unitPhaseAlign (shorUnrotatedVoltage refBus W refBus) := rfl

/-- At `refBus`, `shorReconstructVoltage refBus W` evaluates to `(‖shorUnrotatedVoltage ...‖ :
ℂ)`. -/
theorem shorReconstructVoltage_refBus {V : Type*} [Fintype V] [DecidableEq V]
    (refBus : V) (W : Matrix V V ℂ) :
    shorReconstructVoltage refBus W refBus = (‖shorUnrotatedVoltage refBus W refBus‖ : ℂ) := by
  rw [shorReconstructVoltage_apply, mul_unitPhaseAlign]

/-- For every matrix `W`, the reconstructed voltage at `refBus` has zero imaginary part. -/
@[grind =]
theorem shorReconstructVoltage_refBus_im {V : Type*} [Fintype V] [DecidableEq V]
    (refBus : V) (W : Matrix V V ℂ) :
    (shorReconstructVoltage refBus W refBus).im = 0 := by
  rw [shorReconstructVoltage_refBus, Complex.ofReal_im]

/-- For every matrix `W`, the reconstructed voltage at `refBus` has nonnegative real part. -/
theorem shorReconstructVoltage_refBus_re_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (refBus : V) (W : Matrix V V ℂ) :
    0 ≤ (shorReconstructVoltage refBus W refBus).re := by
  rw [shorReconstructVoltage_refBus, Complex.ofReal_re]
  exact norm_nonneg _

private lemma sum_norm_sq_eigenvectorBasis {𝕜 V : Type*} [RCLike 𝕜] [Fintype V] [DecidableEq V]
    {M : Matrix V V 𝕜} (hH : M.IsHermitian) (k : V) :
    (∑ v : V, ‖hH.eigenvectorBasis k v‖ ^ 2) = 1 := by
  let U := hH.eigenvectorUnitary
  have hU : (star (U : Matrix V V 𝕜) * (U : Matrix V V 𝕜)) k k = 1 := by
    rw [Unitary.coe_star_mul_self]; simp
  have hentry :
      RCLike.re ((star (U : Matrix V V 𝕜) * (U : Matrix V V 𝕜)) k k) =
        ∑ v : V, ‖hH.eigenvectorBasis k v‖ ^ 2 := by
    rw [Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    change RCLike.re (star (hH.eigenvectorBasis k v) * hH.eigenvectorBasis k v) = _
    rw [RCLike.star_def, RCLike.conj_mul]
    simp
  rw [← hentry, hU, RCLike.one_re]

private lemma exists_star_eigenvectorBasis_dotProduct_ne_zero {𝕜 V : Type*} [RCLike 𝕜]
    [Fintype V] [DecidableEq V] {M : Matrix V V 𝕜} (hH : M.IsHermitian)
    {v₀ : V → 𝕜} (hv₀ : v₀ ≠ 0) :
    ∃ k : V, star ⇑(hH.eigenvectorBasis k) ⬝ᵥ v₀ ≠ 0 := by
  by_contra! hall
  apply hv₀
  let U := (hH.eigenvectorUnitary : Matrix V V 𝕜)
  have hUh_v : star U *ᵥ v₀ = 0 := by
    ext k
    simpa [U, mulVec, dotProduct] using hall k
  have hUU : (U * star U : Matrix V V 𝕜) = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  calc v₀ = (1 : Matrix V V 𝕜) *ᵥ v₀ := (one_mulVec v₀).symm
    _ = (U * star U) *ᵥ v₀ := by rw [hUU]
    _ = U *ᵥ (star U *ᵥ v₀) := (mulVec_mulVec v₀ U (star U)).symm
    _ = 0 := by rw [hUh_v, mulVec_zero]

/-- **Exact rank-one spectral recovery**: for any rank-one matrix `W = complexRankOneLift v₀` with
unit reference-bus diagonal `W refBus refBus = 1`, `shorReconstructVoltage refBus W` recovers a
voltage vector `V_rec` satisfying `V_rec refBus = 1` and `complexRankOneLift V_rec = W`. -/
theorem shorReconstructVoltage_complexRankOneLift {V : Type*} [Fintype V] [DecidableEq V]
    (refBus : V) {v₀ : V → ℂ} (href : complexRankOneLift v₀ refBus refBus = 1) :
    shorReconstructVoltage refBus (complexRankOneLift v₀) refBus = 1 ∧
      complexRankOneLift (shorReconstructVoltage refBus (complexRankOneLift v₀)) =
        complexRankOneLift v₀ := by
  set W := complexRankOneLift v₀
  have hSym : hermitianSymmetrize W = W :=
    hermitianSymmetrize_eq_self_of_isHermitian (isHermitian_complexRankOneLift v₀)
  let hH := isHermitian_hermitianSymmetrize W
  have hPSD : (hermitianSymmetrize W).PosSemidef := hSym.symm ▸ posSemidef_complexRankOneLift v₀
  have href_norm_sq : ‖v₀ refBus‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re href
    rwa [complexRankOneLift_diag_re] at hre
  have href_norm : ‖v₀ refBus‖ = 1 := by
    nlinarith [norm_nonneg (v₀ refBus), href_norm_sq]
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by simp [h0] at href_norm
  let c : ℝ := ∑ v : V, ‖v₀ v‖ ^ 2
  have hc_pos : 0 < c := by
    have hle : ‖v₀ refBus‖ ^ 2 ≤ c :=
      Finset.single_le_sum (fun v _ ↦ sq_nonneg ‖v₀ v‖) (Finset.mem_univ refBus)
    linarith [href_norm_sq]
  have hMv₀ : hermitianSymmetrize W *ᵥ v₀ = (c : ℂ) • v₀ := by
    rw [hSym, complexRankOneLift_mulVec]
    congr 1
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, mul_comm ((starRingEnd ℂ) _),
      Complex.mul_conj, Complex.normSq_eq_norm_sq, c, Complex.ofReal_sum]
  obtain ⟨k₀, hk₀⟩ := exists_star_eigenvectorBasis_dotProduct_ne_zero hH hv₀_ne
  have hlam_k₀ : hH.eigenvalues k₀ = c := by
    let u₀ : V → ℂ := ⇑(hH.eigenvectorBasis k₀)
    have h1 : star u₀ ⬝ᵥ (hermitianSymmetrize W *ᵥ v₀) = (c : ℂ) * (star u₀ ⬝ᵥ v₀) := by
      rw [hMv₀, dotProduct_smul, smul_eq_mul]
    have h2 : star u₀ ⬝ᵥ (hermitianSymmetrize W *ᵥ v₀) =
        (hH.eigenvalues k₀ : ℂ) * (star u₀ ⬝ᵥ v₀) := by
      calc star u₀ ⬝ᵥ (hermitianSymmetrize W *ᵥ v₀)
          = star (hermitianSymmetrize W *ᵥ u₀) ⬝ᵥ v₀ := by
              rw [star_mulVec, hH.eq, dotProduct_mulVec]
        _ = star ((hH.eigenvalues k₀ : ℂ) • u₀) ⬝ᵥ v₀ := by
              have hmv : hermitianSymmetrize W *ᵥ u₀ =
                  (hH.eigenvalues k₀ : ℂ) • u₀ := by
                have hmv0 := hH.mulVec_eigenvectorBasis k₀
                change hermitianSymmetrize W *ᵥ u₀ = hH.eigenvalues k₀ • u₀ at hmv0
                simpa [Complex.real_smul] using hmv0
              rw [hmv]
        _ = (hH.eigenvalues k₀ : ℂ) * (star u₀ ⬝ᵥ v₀) := by
              rw [star_smul, smul_dotProduct, RCLike.star_def, Complex.conj_ofReal, smul_eq_mul]
    have hsub : ((hH.eigenvalues k₀ : ℂ) - (c : ℂ)) * (star u₀ ⬝ᵥ v₀) = 0 := by
      linear_combination h2.symm.trans h1
    exact Complex.ofReal_injective (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hk₀))
  let kMax := shorDominantIndex refBus W
  have hsum_eig : (∑ k : V, hH.eigenvalues k) = c := by
    have htr := congrArg Complex.re hH.trace_eq_sum_eigenvalues
    have htrW : (hermitianSymmetrize W).trace.re = W.trace.re := congrArg (fun M ↦ M.trace.re) hSym
    rw [htrW] at htr
    have htrW' : W.trace.re = c := by
      simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, W, complexRankOneLift_diag_re, c]
    rw [htrW'] at htr
    simpa using htr.symm
  have hlam_nonneg : ∀ k : V, 0 ≤ hH.eigenvalues k := hPSD.eigenvalues_nonneg
  have hlam_max : hH.eigenvalues kMax = c := by
    apply le_antisymm
    · rw [← hsum_eig]
      exact Finset.single_le_sum (fun k _ ↦ hlam_nonneg k) (Finset.mem_univ kMax)
    · rw [← hlam_k₀]
      exact shorDominantIndex_spec refBus W k₀
  let uMax : V → ℂ := ⇑(hH.eigenvectorBasis kMax)
  let α : ℂ := (star v₀ ⬝ᵥ uMax) / (c : ℂ)
  have huMax_eq : ∀ v : V, uMax v = α * v₀ v := by
    have heig : hermitianSymmetrize W *ᵥ uMax = (c : ℂ) • uMax := by
      have hmv := hH.mulVec_eigenvectorBasis kMax
      rw [hlam_max] at hmv
      change hermitianSymmetrize W *ᵥ uMax = c • uMax at hmv
      simpa [Complex.real_smul] using hmv
    have heigW : W *ᵥ uMax = (c : ℂ) • uMax := by
      simpa [hSym] using heig
    rw [complexRankOneLift_mulVec] at heigW
    intro v
    have hv := congrFun heigW v
    simp only [Pi.smul_apply, smul_eq_mul] at hv
    have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
    dsimp only [α]
    rw [div_mul_eq_mul_div, eq_div_iff hc_ne]
    linear_combination hv.symm
  have hα_norm_sq : ‖α‖ ^ 2 * c = 1 := by
    have hu1 := sum_norm_sq_eigenvectorBasis hH kMax
    have hsum_α : (∑ v : V, ‖uMax v‖ ^ 2) = ‖α‖ ^ 2 * c := by
      dsimp only [c]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [huMax_eq v, norm_mul, mul_pow]
    linarith
  let γ : ℂ := (Real.sqrt c : ℂ) * α
  have hγ_norm : ‖γ‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg c), mul_pow,
      Real.sq_sqrt hc_pos.le, mul_comm, hα_norm_sq, one_pow]
  have hvhat_eq : ∀ v : V, shorUnrotatedVoltage refBus W v = v₀ v * γ := by
    intro v
    rw [shorUnrotatedVoltage_def]
    change (Real.sqrt (max 0 (hH.eigenvalues kMax)) : ℂ) * uMax v = v₀ v * γ
    rw [hlam_max, max_eq_right hc_pos.le, huMax_eq v]
    dsimp only [γ]; ring
  let ζ : ℂ := γ * unitPhaseAlign (shorUnrotatedVoltage refBus W refBus)
  have hζ_norm : ‖ζ‖ = 1 := by rw [norm_mul, hγ_norm, norm_unitPhaseAlign, mul_one]
  have hrec_eq : shorReconstructVoltage refBus W = fun v ↦ v₀ v * ζ := by
    ext v; rw [shorReconstructVoltage_apply, hvhat_eq v]; dsimp only [ζ]; ring
  refine ⟨?_, ?_⟩
  · rw [shorReconstructVoltage_refBus, hvhat_eq refBus, norm_mul, href_norm, hγ_norm, mul_one,
      Complex.ofReal_one]
  · rw [hrec_eq, complexRankOneLift_mul_unit v₀ hζ_norm]

/-- **Exactness of Complex Shor SDP under rank-one solutions**: if a feasible point `W` of
`IsComplexShorFeasible net W pFlow qFlow` is rank-one at each period (`W t = complexRankOneLift
(V₀ t)`), then `shorReconstructVoltage` recovers an exact `IsConservativeACOPFFeasible` voltage
trajectory `V_rec` with `complexRankOneLift (V_rec · t) = W t`. -/
theorem isConservativeACOPFFeasible_of_rankOne_complexShor {V T : Type*} [Fintype V]
    [DecidableEq V] {net : PowerNetwork V} {W : T → Matrix V V ℂ}
    {pFlow qFlow : V → V → T → ℝ} (hvMin : ∀ v : V, 0 ≤ net.vMin v)
    (hvMax : ∀ v : V, 0 ≤ net.vMax v) (hShor : IsComplexShorFeasible net W pFlow qFlow)
    (hrank1 : ∀ t : T, ∃ v₀ : V → ℂ, W t = complexRankOneLift v₀) :
    let V_rec : V → T → ℂ := fun v t ↦ shorReconstructVoltage net.refBus (W t) v
    (∀ t : T, complexRankOneLift (V_rec · t) = W t) ∧
      IsConservativeACOPFFeasible net V_rec pFlow qFlow := by
  intro V_rec
  rcases hShor with ⟨-, -, hp, hq, hSOCP, hvBounds, href⟩
  have hrec_spec (t : T) :
      V_rec net.refBus t = 1 ∧ complexRankOneLift (V_rec · t) = W t := by
    obtain ⟨v₀, hv₀⟩ := hrank1 t
    have href' : complexRankOneLift v₀ net.refBus net.refBus = 1 := hv₀ ▸ href t
    obtain ⟨h1, h2⟩ := shorReconstructVoltage_complexRankOneLift net.refBus href'
    refine ⟨?_, ?_⟩
    · change shorReconstructVoltage net.refBus (W t) net.refBus = 1
      rw [hv₀]; exact h1
    · change complexRankOneLift (shorReconstructVoltage net.refBus (W t)) = W t
      rw [hv₀]; exact h2
  refine ⟨fun t ↦ (hrec_spec t).2, ?_, ?_, hSOCP, fun t ↦ (hrec_spec t).1⟩
  · intro v w t hadj
    have hW := (hrec_spec t).2
    apply Complex.ext
    · rw [complexFlow_re, hp v w t hadj, ← hW, shorLiftedComplexFlow_complexRankOneLift]
    · rw [complexFlow_im, hq v w t hadj, ← hW, shorLiftedComplexFlow_complexRankOneLift]
  · intro v t
    have hdiag : ‖V_rec v t‖ ^ 2 = (W t v v).re := by
      rw [← (hrec_spec t).2, complexRankOneLift_diag_re]
    rcases hvBounds v t with ⟨hlo, hhi⟩
    rw [← hdiag] at hlo hhi
    exact ⟨(sq_le_sq₀ (hvMin v) (norm_nonneg _)).mp hlo,
      (sq_le_sq₀ (norm_nonneg _) (hvMax v)).mp hhi⟩

end SpectralReconstruction

end Papers.arxiv_2602_14136
