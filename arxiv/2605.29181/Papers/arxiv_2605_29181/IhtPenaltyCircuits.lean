module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uditnarayan Kouskiya, Caglar Oskay, "A
   Variational Quantum Algorithm for Nonlinear Finite Element Analysis of Hyperelastic
   Materials", arXiv:2605.29181 (v2), https://arxiv.org/abs/2605.29181, DOI:
   https://doi.org/10.13140/RG.2.2.21331.75040. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29181.QuantumPrimitives

import PaperLib.NumericalAnalysis.FiniteElement.IntervalLagrange.GlobalSpace
import PaperLib.NumericalAnalysis.FiniteElement.IntervalLagrange.Shape
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Polynomial
import Papers.arxiv_2605_29181.ApproximationAndFEM

/-!
# IHT Penalty Finite Element Exactness and QNPU Circuit Decompositions

Piecewise-constant auxiliary field `pwConstField`, exactness of `p1IhtPenaltyEnergy` relative to
`ihtPenaltyEnergy1D` for polynomial body forces of degree at most `2`, Appendix C weight vectors
(`hVec`, `m9Vec`, `m10Vec`), term-by-term and full QNPU decompositions of `p1IhtPenaltyEnergy`,
Section 7 uniform-mesh auxiliary superposition reductions, Appendix C shift/diagonal bridge
lemmas, and concrete counterexamples documenting the two remaining Appendix C discrepancies under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_29181.pwConstField`, `ihtPenaltyEnergy1D_p1Field_pwConstField_poly_eq`,
  `p1IhtPenaltyEnergy_missing_mu_counterexample`: piecewise-constant auxiliary field and exactness.
- `Papers.arxiv_2605_29181.hVec`, `m9Vec`, `m10Vec`, `ihtBodyZeroCoeff`, `ihtBodyVec`,
  `penalty_integrand_expansion`: Appendix C weight vectors and six-term penalty expansion.
- `Papers.arxiv_2605_29181.p1ElemDeriv_linear_sum_eq_qnpu`, `p1ElemDeriv_sq_sum_eq_qnpu`,
  `p1BodyForceQuadrature_iht_eq_qnpu`, `iht_y_linear_sum_eq_qnpu`, `iht_y_cubic_sum_eq_qnpu`,
  `iht_y_sq_sum_eq_qnpu`, `iht_penalty_uPrimeSq_ySq_eq_qnpu`, `iht_penalty_uPrimeSq_y_eq_qnpu`,
  `iht_penalty_ySq_uPrime_eq_qnpu`, `iht_penalty_y_uPrime_eq_qnpu`, `p1IhtPenaltyEnergy_eq_qnpu`,
  `iht_bulk_prefactor_and_scale_counterexample`: QNPU decompositions and Appendix C counterexample.
- `Papers.arxiv_2605_29181.normalizeReg_hVec_uniform`, `normalizeReg_m9Vec_uniform`,
  `normalizeReg_m10Vec`, `iht_penalty_y_uPrime_eq_qnpu_shift`, `iht_penalty_ySq_uPrime_diag_eq`:
  Section 7 uniform-mesh reductions and Appendix C shift/diagonal bridge lemmas.

## Source correspondence

- `arXiv:2605.29181v2`, `main.tex`: Section `\ref{sec:challenges}` (`main.tex:1454`) and Appendix
  `\ref{app:penalty_formulation}` (`main.tex:1947–2113`).

## Formalization notes

- `eq:disc_penalty_energy` (`main.tex:1956–1979`, `arXiv:2605.29181v2`) still omits `μ` and
  `-\bar{P} u(L)` (`p1IhtPenaltyEnergy_missing_mu_counterexample`).
- In `main.tex:2015–2083` (`arXiv:2605.29181v2`), the `(u'_e)^2 y_e^2` and `(u'_e)^2 y_e` bulk
  terms still omit the `\mathcal{P}/2` and `-\mathcal{P}` prefactors, and `u_1`, `y_0` still omit
  `\lambda_0`, `\theta_0` (`iht_bulk_prefactor_and_scale_counterexample`).
-/

public section
namespace Papers.arxiv_2605_29181
open MeasureTheory Set
open scoped BigOperators InnerProductSpace Matrix

/-! ### 1. Piecewise-Constant Auxiliary Field and Discrete Penalty Exactness -/

/-- Piecewise-constant auxiliary field `∑ e, y e * χ_e(x)` over `[X e.castSucc, X e.succ)`. -/
noncomputable def pwConstField {M : ℕ} (X : Fin (M + 2) → ℝ) (y : Fin (M + 1) → ℝ) (x : ℝ) : ℝ :=
  ∑ e : Fin (M + 1), if x ∈ Ico (X e.castSucc) (X e.succ) then y e else 0
theorem pwConstField_def {M : ℕ} (X : Fin (M + 2) → ℝ) (y : Fin (M + 1) → ℝ) : pwConstField X y =
    fun x ↦ ∑ e : Fin (M + 1), if x ∈ Ico (X e.castSucc) (X e.succ) then y e else 0 := by rfl
@[simp, grind =] theorem pwConstField_apply {M : ℕ} (X : Fin (M + 2) → ℝ) (y : Fin (M + 1) → ℝ)
    (x : ℝ) : pwConstField X y x =
      ∑ e : Fin (M + 1), if x ∈ Ico (X e.castSucc) (X e.succ) then y e else 0 := by rfl

/-- On `[X e.castSucc, X e.succ)` of a strictly increasing mesh, `pwConstField X y` is `y e`. -/
theorem pwConstField_eq_of_mem_Ico {M : ℕ} {X : Fin (M + 2) → ℝ} (hX : StrictMono X)
    (y : Fin (M + 1) → ℝ) (e : Fin (M + 1)) {x : ℝ} (hx : x ∈ Ico (X e.castSucc) (X e.succ)) :
    pwConstField X y x = y e := by
  have hdisj := Order.pairwiseDisjoint_Ico_castSucc_succ hX.monotone
  rw [pwConstField_apply, Finset.sum_eq_single_of_mem e (Finset.mem_univ e) fun k _ hke ↦
    ite_eq_right_iff.mpr fun hxk ↦ False.elim (Set.disjoint_left.mp
      (hdisj (mem_univ k) (mem_univ e) hke) hxk hx)]; simp [hx]

/-- On `(X e.castSucc, X e.succ)` of a strictly increasing mesh, `pwConstField X y` is `y e`. -/
theorem pwConstField_eq_of_mem_Ioo {M : ℕ} {X : Fin (M + 2) → ℝ} (hX : StrictMono X)
    (y : Fin (M + 1) → ℝ) (e : Fin (M + 1)) {x : ℝ} (hx : x ∈ Ioo (X e.castSucc) (X e.succ)) :
    pwConstField X y x = y e := pwConstField_eq_of_mem_Ico hX y e ⟨hx.1.le, hx.2⟩

private lemma intervalIntegrable_and_integral_subdivision_congr_Ioo {M : ℕ} {L : ℝ}
    {X : Fin (M + 2) → ℝ} (hX : Order.IsStrictIntervalSubdivision X 0 L) {F : ℝ → ℝ}
    {G : Fin (M + 1) → ℝ → ℝ} (hG : ∀ e : Fin (M + 1), Continuous (G e))
    (heq : ∀ (e : Fin (M + 1)) (x : ℝ), x ∈ Ioo (X e.castSucc) (X e.succ) → F x = G e x) :
    IntervalIntegrable F volume 0 L ∧ (∫ x in (0 : ℝ)..L, F x) =
      ∑ e : Fin (M + 1), ∫ x in X e.castSucc..X e.succ, G e x := by
  have hcell : ∀ e : Fin (M + 1), IntervalIntegrable F volume (X e.castSucc) (X e.succ) ∧
      (∫ x in X e.castSucc..X e.succ, F x) = ∫ x in X e.castSucc..X e.succ, G e x := fun e ↦ by
    have hnull : ∀ᵐ x ∂volume, x ∈ uIoc (X e.castSucc) (X e.succ) →
        x ∈ Ioo (X e.castSucc) (X e.succ) := by
      rw [uIoc_of_le (hX.apply_castSucc_lt_succ e).le, ae_iff]
      refine measure_mono_null (fun x hx ↦ ?_) (measure_singleton (X e.succ))
      simp only [mem_ofPred_eq, not_imp, mem_Ioc, mem_Ioo, not_and_or, not_lt] at hx
      exact le_antisymm hx.1.2 (hx.2.resolve_left (not_le_of_gt hx.1.1))
    exact ⟨((hG e).intervalIntegrable _ _).congr_ae (ae_restrict_iff' measurableSet_uIoc |>.mpr
      (hnull.mono fun x hx hmem ↦ (heq e x (hx hmem)).symm)),
      intervalIntegral.integral_congr_ae (hnull.mono fun x hx hmem ↦ heq e x (hx hmem))⟩
  let a : ℕ → ℝ := fun k ↦ if h : k < M + 2 then X ⟨k, h⟩ else L
  have ha : ∀ k (hk : k < M + 2), a k = X ⟨k, hk⟩ := fun k hk ↦ by simp [a, hk]
  have hint : ∀ k ≤ M + 1, IntervalIntegrable F volume (a 0) (a k) := fun k hk ↦ by
    induction k with | zero => exact IntervalIntegrable.refl | succ k ih =>
      rw [ha (k + 1) (by omega), ha k (by omega)] at *
      exact (ih (by omega)).trans (hcell ⟨k, by omega⟩).1
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := a) (f := F) (n := M + 1)
    fun k hk ↦ by rw [ha k (by omega), ha (k + 1) (by omega)]; exact (hcell ⟨k, hk⟩).1
  have hintL := hint (M + 1) le_rfl
  rw [ha 0 (by omega), ha (M + 1) (by omega), show (⟨0, by omega⟩ : Fin (M + 2)) = 0 from rfl,
    show (⟨M + 1, by omega⟩ : Fin (M + 2)) = Fin.last (M + 1) from rfl,
    hX.isIntervalSubdivision.apply_zero, hX.isIntervalSubdivision.apply_last] at hsum hintL
  refine ⟨hintL, ?_⟩; rw [← hsum, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun e _ ↦ by
    rw [ha e.val (by omega), ha (e.val + 1) (by omega)]; exact (hcell e).2

/-- Exact equivalence between `ihtPenaltyEnergy1D` on `(p1Field X u, pwConstField X y)` and
`p1IhtPenaltyEnergy` for polynomial body forces of degree at most `2`. -/
theorem ihtPenaltyEnergy1D_p1Field_pwConstField_poly_eq {M : ℕ} {L μ pBar pen : ℝ}
    {X : Fin (M + 2) → ℝ} (hX : Order.IsStrictIntervalSubdivision X 0 L) {P : Polynomial ℝ}
    (hP : P.natDegree ≤ 2) (u : Fin (M + 2) → ℝ) (y : Fin (M + 1) → ℝ) :
    ihtPenaltyEnergy1D L μ pBar pen (fun x ↦ P.eval x) (p1Field X u) (pwConstField X y) =
      p1IhtPenaltyEnergy μ pBar pen X (fun x ↦ P.eval x) u y := by
  let S : ℝ → ℝ := fun x ↦ μ * (deriv (p1Field X u) x + 1 / 2 * deriv (p1Field X u) x ^ 2 -
    2 * (pwConstField X y x + 1 / 3 * pwConstField X y x ^ 3)) + pen / 2 * (deriv (p1Field X u) x
      * pwConstField X y x + 2 * pwConstField X y x - deriv (p1Field X u) x) ^ 2
  let c : Fin (M + 1) → ℝ := fun e ↦ μ * (p1ElemDeriv (meshStep X) u e +
    1 / 2 * p1ElemDeriv (meshStep X) u e ^ 2 - 2 * (y e + 1 / 3 * y e ^ 3)) + pen / 2 *
      (y e * (p1ElemDeriv (meshStep X) u e + 2) - p1ElemDeriv (meshStep X) u e) ^ 2
  have hS := intervalIntegrable_and_integral_subdivision_congr_Ioo hX (F := S)
    (G := fun e _ ↦ c e) (fun _ ↦ continuous_const) fun e x hx ↦ by
      simp only [S, c, deriv_p1Field_of_mem_Ioo hX.strictMono u e hx,
        pwConstField_eq_of_mem_Ioo hX.strictMono y e hx]; ring
  have hcont : ContinuousOn (p1Field X u) (Icc 0 L) := by
    simp_rw [p1Field_def]; exact continuousOn_finsetSum _ fun i _ ↦
      continuousOn_const.mul (FiniteElement.continuousOn_globalHatBasis hX i)
  have hB_int : IntervalIntegrable (fun x ↦ P.eval x * p1Field X u x) volume 0 L :=
    (P.continuous.continuousOn.mul hcont).intervalIntegrable_of_Icc hX.isIntervalSubdivision.le
  have hB_eq : (∫ x in (0 : ℝ)..L, P.eval x * p1Field X u x) =
      p1BodyForceQuadrature X (fun x ↦ P.eval x) u := by
    have hb := energyBodyTerm_p1Field_poly_eq hX hP u
    rw [energyBodyTerm_apply, p1BodyEnergy_apply] at hb; linarith
  rw [ihtPenaltyEnergy1D_apply, show (∫ x in (0 : ℝ)..L, _) = (∫ x in (0 : ℝ)..L, S x) -
      ∫ x in (0 : ℝ)..L, P.eval x * p1Field X u x from (intervalIntegral.integral_congr fun x _ ↦
      by simp only [S]; ring).trans (intervalIntegral.integral_sub hS.1 hB_int), hS.2,
    Finset.sum_congr rfl (fun e _ ↦ by rw [intervalIntegral.integral_const, smul_eq_mul,
      ← meshStep_apply]), hB_eq, ← hX.isIntervalSubdivision.apply_last,
    p1Field_knot hX.strictMono, p1IhtPenaltyEnergy_apply]
/-- Counterexample showing that `eq:disc_penalty_energy` (`main.tex:1956–1979`,
`arXiv:2605.29181v2`) still omits `μ` and `-pBar * u(L)` from `p1IhtPenaltyEnergy`, violating
`ihtPenaltyEnergy1D` on `[0, 1]` with `B = 0`, `pen = 0`, `μ = 2`, `pBar = 1`. -/
theorem p1IhtPenaltyEnergy_missing_mu_counterexample :
    let X : Fin 2 → ℝ := ![(0 : ℝ), 1]; let u : Fin 2 → ℝ := ![(0 : ℝ), 1]
    let y : Fin 1 → ℝ := ![(0 : ℝ)]
    Order.IsStrictIntervalSubdivision X 0 1 ∧
      ihtPenaltyEnergy1D 1 2 1 0 (fun _ ↦ 0) (p1Field X u) (pwConstField X y) =
        p1IhtPenaltyEnergy 2 1 0 X (fun _ ↦ 0) u y ∧
      ihtPenaltyEnergy1D 1 2 1 0 (fun _ ↦ 0) (p1Field X u) (pwConstField X y) ≠
        p1IhtPenaltyEnergy 1 0 0 X (fun _ ↦ 0) u y := by
  dsimp only; let X : Fin 2 → ℝ := ![0, 1]; let u : Fin 2 → ℝ := ![0, 1]
  let y : Fin 1 → ℝ := ![0]
  have hex := ihtPenaltyEnergy1D_p1Field_pwConstField_poly_eq (μ := 2) (pBar := 1) (pen := 0)
    FiniteElement.isStrictIntervalSubdivision_unitP1 (P := 0) (by simp) u y
  simp only [Polynomial.eval_zero] at hex
  refine ⟨FiniteElement.isStrictIntervalSubdivision_unitP1, hex, ?_⟩
  rw [hex]; simp [p1IhtPenaltyEnergy_apply, p1ElemDeriv_apply, meshStep_apply, u, y]; norm_num

/-! ### 2. Appendix C Weight Vectors and Six-Term Penalty Expansion -/

/-- Element-length register vector `hVec h = [h_0, ..., h_{N-1}]`. -/
noncomputable def hVec {N : ℕ} (h : Fin N → ℝ) : RealReg N := WithLp.toLp 2 h
theorem hVec_def {N : ℕ} (h : Fin N → ℝ) : hVec h = WithLp.toLp 2 h := by rfl
@[simp, grind =] theorem hVec_apply {N : ℕ} (h : Fin N → ℝ) (i : Fin N) :
    (hVec h).ofLp i = h i := by rfl
/-- Non-vanishing of `hVec h` when `NeZero N` and every element length is positive. -/
theorem hVec_ne_zero {N : ℕ} [NeZero N] {h : Fin N → ℝ} (hh : ∀ e : Fin N, 0 < h e) :
    hVec h ≠ 0 := fun h0 ↦
  (hh 0).ne' (by simpa [hVec_apply] using congrArg (fun x : RealReg N ↦ x.ofLp 0) h0)
/-- Inverse element-length weight vector `m^{(9)}` (`0` at `0`, `1 / h_i` for `1 ≤ i`). -/
noncomputable def m9Vec {N : ℕ} (h : Fin N → ℝ) : RealReg N :=
  WithLp.toLp 2 fun i : Fin N ↦ if i.val = 0 then 0 else 1 / h i
theorem m9Vec_def {N : ℕ} (h : Fin N → ℝ) :
    m9Vec h = WithLp.toLp 2 fun i : Fin N ↦ if i.val = 0 then 0 else 1 / h i := by rfl
@[simp, grind =] theorem m9Vec_apply {N : ℕ} (h : Fin N → ℝ) (i : Fin N) :
    (m9Vec h).ofLp i = if i.val = 0 then 0 else 1 / h i := by rfl
/-- Non-vanishing of `m9Vec h` for `2 ≤ N` and positive element lengths. -/
theorem m9Vec_ne_zero {N : ℕ} (hN : 2 ≤ N) {h : Fin N → ℝ} (hh : ∀ e : Fin N, 0 < h e) :
    m9Vec h ≠ 0 := fun h0 ↦ (one_div_pos.mpr (hh ⟨1, by omega⟩)).ne'
  (by simpa [m9Vec_apply] using congrArg (fun x : RealReg N ↦ x.ofLp ⟨1, by omega⟩) h0)
/-- Interior indicator vector `m^{(10)} = [0, 1, ..., 1]` in `RealReg N`. -/
noncomputable def m10Vec (N : ℕ) : RealReg N :=
  WithLp.toLp 2 fun i : Fin N ↦ if i.val = 0 then 0 else 1
theorem m10Vec_def (N : ℕ) :
    m10Vec N = WithLp.toLp 2 fun i : Fin N ↦ if i.val = 0 then 0 else 1 := by rfl
@[simp, grind =] theorem m10Vec_apply (N : ℕ) (i : Fin N) :
    (m10Vec N).ofLp i = if i.val = 0 then 0 else 1 := by rfl
/-- Non-vanishing of `m10Vec N` for `2 ≤ N`. -/
theorem m10Vec_ne_zero {N : ℕ} (hN : 2 ≤ N) : m10Vec N ≠ 0 := fun h0 ↦ by
  simpa [m10Vec_apply] using congrArg (fun x : RealReg N ↦ x.ofLp ⟨1, by omega⟩) h0
/-- Boundary body-force coefficient `b_0` multiplying the left Dirichlet value `uBar`. -/
noncomputable def ihtBodyZeroCoeff {N : ℕ} [NeZero N] (X : Fin (N + 1) → ℝ) (B : ℝ → ℝ) : ℝ :=
  ∑ g : Fin 2, (meshStep X 0 / 2) * B (elemGaussCoord X 0 g) * alphaI 0 g
theorem ihtBodyZeroCoeff_def {N : ℕ} [NeZero N] (X : Fin (N + 1) → ℝ) (B : ℝ → ℝ) :
    ihtBodyZeroCoeff X B =
      ∑ g : Fin 2, (meshStep X 0 / 2) * B (elemGaussCoord X 0 g) * alphaI 0 g := by rfl
@[simp, grind =] theorem ihtBodyZeroCoeff_apply {N : ℕ} [NeZero N] (X : Fin (N + 1) → ℝ)
    (B : ℝ → ℝ) : ihtBodyZeroCoeff X B =
      ∑ g : Fin 2, (meshStep X 0 / 2) * B (elemGaussCoord X 0 g) * alphaI 0 g := by rfl
/-- Interior body-force coefficient vector `[b_1, ..., b_N]` in `RealReg N`. -/
noncomputable def ihtBodyVec {N : ℕ} (X : Fin (N + 1) → ℝ) (B : ℝ → ℝ) : RealReg N :=
  WithLp.toLp 2 fun i : Fin N ↦ (∑ g : Fin 2, (meshStep X i / 2) * B (elemGaussCoord X i g) *
    alphaI 1 g) + if hlt : i.val + 1 < N then ∑ g : Fin 2, (meshStep X ⟨i.val + 1, hlt⟩ / 2) *
      B (elemGaussCoord X ⟨i.val + 1, hlt⟩ g) * alphaI 0 g else 0
theorem ihtBodyVec_def {N : ℕ} (X : Fin (N + 1) → ℝ) (B : ℝ → ℝ) : ihtBodyVec X B =
    WithLp.toLp 2 fun i : Fin N ↦ (∑ g : Fin 2, (meshStep X i / 2) * B (elemGaussCoord X i g) *
      alphaI 1 g) + if hlt : i.val + 1 < N then ∑ g : Fin 2, (meshStep X ⟨i.val + 1, hlt⟩ / 2) *
        B (elemGaussCoord X ⟨i.val + 1, hlt⟩ g) * alphaI 0 g else 0 := by rfl
@[simp, grind =] theorem ihtBodyVec_apply {N : ℕ} (X : Fin (N + 1) → ℝ) (B : ℝ → ℝ) (i : Fin N) :
    (ihtBodyVec X B).ofLp i = (∑ g : Fin 2, (meshStep X i / 2) * B (elemGaussCoord X i g) *
      alphaI 1 g) + if hlt : i.val + 1 < N then ∑ g : Fin 2, (meshStep X ⟨i.val + 1, hlt⟩ / 2) *
        B (elemGaussCoord X ⟨i.val + 1, hlt⟩ g) * alphaI 0 g else 0 := by rfl
/-- Six-term algebraic expansion of `(y * (ξ + 2) - ξ)^2`. -/
theorem penalty_integrand_expansion (y ξ : ℝ) : (y * (ξ + 2) - ξ) ^ 2 =
    y ^ 2 * ξ ^ 2 + 4 * y ^ 2 + ξ ^ 2 + 4 * y ^ 2 * ξ - 2 * y * ξ ^ 2 - 4 * y * ξ := by ring

/-! ### 3. Term-by-Term QNPU Decompositions and Full Discrete Penalty Identity -/

private lemma inner_real_eq_sum {N : ℕ} (x z : RealReg N) :
    ⟪x, z⟫_ℝ = ∑ i : Fin N, x.ofLp i * z.ofLp i := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
private lemma inner_ketBasis_eq_ofLp {N : ℕ} (x : RealReg N) (k : Fin N) :
    ⟪x, ketBasis N k⟫_ℝ = x.ofLp k := by
  rw [inner_real_eq_sum, Fintype.sum_eq_single k fun i hi ↦ by simp [hi]]; simp
private lemma inner_diagOp_real {N : ℕ} (d x z : RealReg N) :
    ⟪x, diagOp d z⟫_ℝ = ∑ i : Fin N, x.ofLp i * d.ofLp i * z.ofLp i := by
  rw [inner_real_eq_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [diagOp_apply]; ring
private lemma transpose_cyclicShift_ofLp_eq_pred {N : ℕ} (x : RealReg N) (e : Fin N)
    (he : 1 ≤ e.val) :
    ((cyclicShiftMat N)ᵀ.toEuclideanLin x).ofLp e = x.ofLp ⟨e.val - 1, by omega⟩ := by
  rw [transpose_cyclicShiftMat_toEuclideanLin_apply]; refine congrArg x.ofLp (Fin.ext ?_)
  dsimp only; rw [show e.val + N - 1 = (e.val - 1) + N by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]
private lemma p1ElemDeriv_zero {N : ℕ} (hN : 1 ≤ N) (h : Fin N → ℝ) (uBar : ℝ) (v : RealReg N) :
    p1ElemDeriv h (extendLeftDirichlet uBar v) ⟨0, hN⟩ = (v.ofLp ⟨0, hN⟩ - uBar) / h ⟨0, hN⟩ := by
  rw [p1ElemDeriv_apply, show (⟨0, hN⟩ : Fin N).castSucc = 0 from rfl, extendLeftDirichlet_zero,
    extendLeftDirichlet_succ]
private lemma p1ElemDeriv_pos {N : ℕ} (h : Fin N → ℝ) (uBar : ℝ) (v : RealReg N) (e : Fin N)
    (he : 1 ≤ e.val) : p1ElemDeriv h (extendLeftDirichlet uBar v) e =
      (v.ofLp e - v.ofLp ⟨e.val - 1, by omega⟩) / h e := by
  rw [p1ElemDeriv_apply, show e.castSucc = (⟨e.val - 1, by omega⟩ : Fin N).succ from
    Fin.ext (by simp; omega), extendLeftDirichlet_succ, extendLeftDirichlet_succ]
private lemma sum_uPrimeSq_weighted_eq_qnpu {N : ℕ} (hN : 2 ≤ N) {h : Fin N → ℝ}
    (hh : ∀ e : Fin N, 0 < h e) (uBar lam0 : ℝ) (vHat w : RealReg N) :
    (∑ e : Fin N, h e * (p1ElemDeriv h (extendLeftDirichlet uBar (lam0 • vHat)) e) ^ 2 *
        w.ofLp e) = ((uBar ^ 2 - 2 * uBar * (lam0 * ⟪vHat, ketBasis N ⟨0, by omega⟩⟫_ℝ) +
        (lam0 * ⟪vHat, ketBasis N ⟨0, by omega⟩⟫_ℝ) ^ 2) / h ⟨0, by omega⟩) *
        w.ofLp ⟨0, by omega⟩ + lam0 ^ 2 * ‖m9Vec h‖ *
        (⟪vHat, diagOp w (diagOp (normalizeReg (m9Vec h)) vHat)⟫_ℝ +
          ⟪(cyclicShiftMat N)ᵀ.toEuclideanLin vHat, diagOp w (diagOp (normalizeReg (m9Vec h))
            ((cyclicShiftMat N)ᵀ.toEuclideanLin vHat))⟫_ℝ - 2 * ⟪vHat, diagOp w
            (diagOp (normalizeReg (m9Vec h)) ((cyclicShiftMat N)ᵀ.toEuclideanLin vHat))⟫_ℝ) := by
  have hm9_n : ‖m9Vec h‖ ≠ 0 := norm_ne_zero_iff.mpr (m9Vec_ne_zero hN hh)
  have hsplit : ∀ f : Fin N → ℝ, (∑ e : Fin N, f e) =
      f ⟨0, by omega⟩ + ∑ e : Fin N, if 1 ≤ e.val then f e else 0 := fun f ↦ by
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ ⟨0, by omega⟩), ← Finset.sum_filter]
    congr 2; ext e; simp [Fin.ext_iff]; omega
  rw [hsplit, p1ElemDeriv_zero (by omega), inner_ketBasis_eq_ofLp, inner_diagOp_real,
    inner_diagOp_real, inner_diagOp_real, ← Finset.sum_add_distrib]; simp_rw [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]; refine congrArg₂ (· + ·) (by
    simp only [PiLp.smul_apply, smul_eq_mul]; field_simp [(hh ⟨0, by omega⟩).ne']; ring)
    (Finset.sum_congr rfl fun e _ ↦ ?_)
  by_cases he : 1 ≤ e.val
  · simp only [he, ↓reduceIte, p1ElemDeriv_pos h uBar (lam0 • vHat) e he, diagOp_apply,
      normalizeReg_apply, m9Vec_apply, show e.val ≠ 0 by omega,
      transpose_cyclicShift_ofLp_eq_pred vHat e he, PiLp.smul_apply, smul_eq_mul]
    field_simp [hm9_n, (hh e).ne']; ring
  · simp only [show e.val = 0 by omega, show ¬1 ≤ (0 : ℕ) by omega, ↓reduceIte, diagOp_apply,
      normalizeReg_apply, m9Vec_apply]; ring
private lemma sum_mul_p1ElemDeriv_y {N : ℕ} (hN : 2 ≤ N) {h : Fin N → ℝ}
    (hh : ∀ e : Fin N, h e ≠ 0) (uBar lam0 : ℝ) (vHat yHat : RealReg N) (k : ℕ) :
    (∑ e : Fin N, h e * yHat.ofLp e ^ k *
        p1ElemDeriv h (extendLeftDirichlet uBar (lam0 • vHat)) e) =
      -(uBar * yHat.ofLp ⟨0, by omega⟩ ^ k - lam0 * ∑ i : Fin N, yHat.ofLp i ^ k * vHat.ofLp i +
        lam0 * ‖m10Vec N‖ * ∑ i : Fin N, yHat.ofLp i ^ k * (normalizeReg (m10Vec N)).ofLp i *
          ((cyclicShiftMat N)ᵀ.toEuclideanLin vHat).ofLp i) := by
  have hm10_n : ‖m10Vec N‖ ≠ 0 := norm_ne_zero_iff.mpr (m10Vec_ne_zero hN)
  have hz : -(uBar * yHat.ofLp ⟨0, by omega⟩ ^ k) =
      ∑ e : Fin N, if e.val = 0 then -(uBar * yHat.ofLp e ^ k) else 0 := by
    rw [Finset.sum_eq_single_of_mem ⟨0, by omega⟩ (Finset.mem_univ _) fun e _ hne ↦
      ite_eq_right_iff.mpr fun h0 ↦ absurd (Fin.ext h0) hne]; simp
  rw [show ∀ a b c : ℝ, -(a - b + c) = -a + (b - c) by intros; ring, hz]
  simp_rw [Finset.mul_sum]; rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases he : e.val = 0
  · rw [show e = ⟨0, by omega⟩ from Fin.ext he, p1ElemDeriv_zero (by omega)]
    simp only [↓reduceIte, PiLp.smul_apply, smul_eq_mul, normalizeReg_apply, m10Vec_apply]
    field_simp [hh ⟨0, by omega⟩]; ring
  · have he1 : 1 ≤ e.val := by omega
    simp only [he, ↓reduceIte, p1ElemDeriv_pos h uBar (lam0 • vHat) e he1, PiLp.smul_apply,
      smul_eq_mul, normalizeReg_apply, m10Vec_apply,
      transpose_cyclicShift_ofLp_eq_pred vHat e he1]; field_simp [hh e, hm10_n]; ring
/-- QNPU telescoping decomposition of `∑ e, h_e u'_e = λ_0 ⟨vHat | m^{(-1)}⟩ - uBar`. -/
theorem p1ElemDeriv_linear_sum_eq_qnpu {N : ℕ} (hN : 2 ≤ N) {h : Fin N → ℝ}
    (hh : ∀ e : Fin N, h e ≠ 0) (uBar lam0 : ℝ) (vHat : RealReg N) :
    (∑ e : Fin N, h e * p1ElemDeriv h (extendLeftDirichlet uBar (lam0 • vHat)) e) =
      lam0 * ⟪vHat, ketBasis N ⟨N - 1, by omega⟩⟫_ℝ - uBar := by
  let u := extendLeftDirichlet uBar (lam0 • vHat)
  rw [Finset.sum_congr rfl fun e _ ↦ by rw [p1ElemDeriv_apply, mul_div_cancel₀ _ (hh e)],
    Order.sum_sub_apply_succ_castSucc u (fun i : Fin (N + 1) ↦ i),
    show (Fin.last N : Fin (N + 1)) = (⟨N - 1, by omega⟩ : Fin N).succ from Fin.ext (by
      simp; omega), show u (⟨N - 1, by omega⟩ : Fin N).succ = (extendLeftDirichlet uBar
      (lam0 • vHat)) (⟨N - 1, by omega⟩ : Fin N).succ from rfl, show u 0 =
      (extendLeftDirichlet uBar (lam0 • vHat)) 0 from rfl, extendLeftDirichlet_zero,
    extendLeftDirichlet_succ, PiLp.smul_apply, smul_eq_mul, inner_ketBasis_eq_ofLp]
/-- QNPU decomposition of the quadratic strain sum `∑ e, h_e (u'_e)^2`. -/
theorem p1ElemDeriv_sq_sum_eq_qnpu {N : ℕ} (hN : 2 ≤ N) {h : Fin N → ℝ}
    (hh : ∀ e : Fin N, 0 < h e) (uBar lam0 : ℝ) (vHat : RealReg N) :
    (∑ e : Fin N, h e * (p1ElemDeriv h (extendLeftDirichlet uBar (lam0 • vHat)) e) ^ 2) =
      (uBar ^ 2 - 2 * uBar * (lam0 * ⟪vHat, ketBasis N ⟨0, by omega⟩⟫_ℝ) +
          (lam0 * ⟪vHat, ketBasis N ⟨0, by omega⟩⟫_ℝ) ^ 2) / h ⟨0, by omega⟩ +
        lam0 ^ 2 * ‖m9Vec h‖ * (⟪vHat, diagOp (normalizeReg (m9Vec h)) vHat⟫_ℝ +
          ⟪(cyclicShiftMat N)ᵀ.toEuclideanLin vHat, diagOp (normalizeReg (m9Vec h))
            ((cyclicShiftMat N)ᵀ.toEuclideanLin vHat)⟫_ℝ - 2 * ⟪vHat,
            diagOp (normalizeReg (m9Vec h)) ((cyclicShiftMat N)ᵀ.toEuclideanLin vHat)⟫_ℝ) := by
  let ones : RealReg N := WithLp.toLp 2 (fun _ : Fin N ↦ (1 : ℝ))
  have hw := sum_uPrimeSq_weighted_eq_qnpu hN hh uBar lam0 vHat ones
  simp only [show ∀ x : RealReg N, diagOp ones x = x from fun x ↦ by
    ext i; simp [diagOp_apply, ones]] at hw; simpa [ones] using hw
private lemma norm_mul_normalizeReg_apply {N : ℕ} (b : RealReg N) (e : Fin N) :
    ‖b‖ * (normalizeReg b).ofLp e = b.ofLp e := by
  by_cases hb : b = 0
  · subst hb; simp
  · rw [normalizeReg_apply, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hb), one_mul]
/-- QNPU decomposition of `p1BodyForceQuadrature X B u` for left Dirichlet boundary partition
`u = extendLeftDirichlet uBar (lam0 • vHat)`. -/
theorem p1BodyForceQuadrature_iht_eq_qnpu {N : ℕ} [NeZero N] (X : Fin (N + 1) → ℝ) (B : ℝ → ℝ)
    (uBar lam0 : ℝ) (vHat : RealReg N) :
    p1BodyForceQuadrature X B (extendLeftDirichlet uBar (lam0 • vHat)) =
      ihtBodyZeroCoeff X B * uBar +
        lam0 * ‖ihtBodyVec X B‖ * ⟪normalizeReg (ihtBodyVec X B), vHat⟫_ℝ := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' (NeZero.pos N)
  let c0 : Fin (M + 1) → ℝ := fun e ↦
    ∑ g : Fin 2, (meshStep X e / 2) * B (elemGaussCoord X e g) * alphaI 0 g
  let c1 : Fin (M + 1) → ℝ := fun e ↦
    ∑ g : Fin 2, (meshStep X e / 2) * B (elemGaussCoord X e g) * alphaI 1 g
  have hquad : p1BodyForceQuadrature X B (extendLeftDirichlet uBar (lam0 • vHat)) =
      ihtBodyZeroCoeff X B * uBar + (∑ i : Fin M, (lam0 * vHat.ofLp i.castSucc) * c0 i.succ) +
        ∑ e : Fin (M + 1), (lam0 * vHat.ofLp e) * c1 e := by
    rw [p1BodyForceQuadrature_apply, show (∑ e : Fin (M + 1), ∑ g : Fin 2, _) =
        (∑ e : Fin (M + 1), extendLeftDirichlet uBar (lam0 • vHat) e.castSucc * c0 e) +
          ∑ e : Fin (M + 1), (lam0 * vHat.ofLp e) * c1 e from by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp only [c0, c1, extendLeftDirichlet_succ, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun g _ ↦ by ring,
      Fin.sum_univ_succ]; congr 2
    · rw [Fin.castSucc_zero, extendLeftDirichlet_zero, ihtBodyZeroCoeff_apply]
      simp [c0, mul_comm]
    · exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Fin.castSucc_succ, extendLeftDirichlet_succ]; rfl
  have hinner : lam0 * ‖ihtBodyVec X B‖ * ⟪normalizeReg (ihtBodyVec X B), vHat⟫_ℝ =
      (∑ e : Fin (M + 1), (lam0 * vHat.ofLp e) * c1 e) +
        ∑ i : Fin M, (lam0 * vHat.ofLp i.castSucc) * c0 i.succ := by
    rw [inner_real_eq_sum, Finset.mul_sum, show (∑ e : Fin (M + 1), lam0 * ‖ihtBodyVec X B‖ *
        ((normalizeReg (ihtBodyVec X B)).ofLp e * vHat.ofLp e)) = (∑ e : Fin (M + 1),
          (lam0 * vHat.ofLp e) * c1 e) + ∑ e : Fin (M + 1), if hlt : e.val + 1 < M + 1 then
            (lam0 * vHat.ofLp e) * c0 ⟨e.val + 1, hlt⟩ else 0 from by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [show lam0 * ‖ihtBodyVec X B‖ * ((normalizeReg (ihtBodyVec X B)).ofLp e * vHat.ofLp e) =
        lam0 * vHat.ofLp e * (‖ihtBodyVec X B‖ * (normalizeReg (ihtBodyVec X B)).ofLp e) by ring,
        norm_mul_normalizeReg_apply, ihtBodyVec_apply]
      dsimp only [c0, c1]; split_ifs <;> ring]
    congr 1; rw [Fin.sum_univ_castSucc (n := M)]
    simp only [show ¬((Fin.last M : Fin (M + 1)).val + 1 < M + 1) by simp, ↓reduceDIte, add_zero]
    exact Finset.sum_congr rfl fun i _ ↦ by
      split_ifs with h; · rfl
      · exfalso; exact h (Nat.succ_lt_succ i.isLt)
  rw [hquad, hinner]; ring
/-- QNPU linear `y` sum: `-2 ∑ h_e y_e = -2 θ_0 ‖h‖ ⟨hHat | yHat⟩`. -/
theorem iht_y_linear_sum_eq_qnpu {N : ℕ} [NeZero N] {h : Fin N → ℝ}
    (hh : ∀ e : Fin N, 0 < h e) (theta0 : ℝ) (yHat : RealReg N) :
    -2 * (∑ e : Fin N, h e * (theta0 • yHat).ofLp e) =
      -2 * theta0 * ‖hVec h‖ * ⟪normalizeReg (hVec h), yHat⟫_ℝ := by
  have hh_n : ‖hVec h‖ ≠ 0 := norm_ne_zero_iff.mpr (hVec_ne_zero hh)
  rw [inner_real_eq_sum]; simp only [PiLp.smul_apply, smul_eq_mul, normalizeReg_apply, hVec_apply,
    Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ ↦ by field_simp [hh_n]
/-- QNPU cubic `y` sum:
`-(2/3) ∑ h_e y_e^3 = -(2/3) θ_0^3 ‖h‖ ⟨yHat | D_{hHat} D_{yHat} | yHat⟩`. -/
theorem iht_y_cubic_sum_eq_qnpu {N : ℕ} [NeZero N] {h : Fin N → ℝ}
    (hh : ∀ e : Fin N, 0 < h e) (theta0 : ℝ) (yHat : RealReg N) :
    -(2 / 3 : ℝ) * (∑ e : Fin N, h e * ((theta0 • yHat).ofLp e) ^ 3) = -(2 / 3 : ℝ) *
      theta0 ^ 3 * ‖hVec h‖ * ⟪yHat, diagOp (normalizeReg (hVec h)) (diagOp yHat yHat)⟫_ℝ := by
  have hh_n : ‖hVec h‖ ≠ 0 := norm_ne_zero_iff.mpr (hVec_ne_zero hh)
  rw [inner_diagOp_real]; simp only [PiLp.smul_apply, smul_eq_mul, normalizeReg_apply, hVec_apply,
    diagOp_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ ↦ by field_simp [hh_n]
/-- QNPU quadratic `y` sum: `2 P ∑ h_e y_e^2 = 2 P θ_0^2 ‖h‖ ⟨yHat | D_{hHat} | yHat⟩`. -/
theorem iht_y_sq_sum_eq_qnpu {N : ℕ} [NeZero N] (pen : ℝ) {h : Fin N → ℝ}
    (hh : ∀ e : Fin N, 0 < h e) (theta0 : ℝ) (yHat : RealReg N) :
    2 * pen * (∑ e : Fin N, h e * ((theta0 • yHat).ofLp e) ^ 2) =
      2 * pen * theta0 ^ 2 * ‖hVec h‖ * ⟪yHat, diagOp (normalizeReg (hVec h)) yHat⟫_ℝ := by
  have hh_n : ‖hVec h‖ ≠ 0 := norm_ne_zero_iff.mpr (hVec_ne_zero hh)
  rw [inner_diagOp_real]; simp only [PiLp.smul_apply, smul_eq_mul, normalizeReg_apply, hVec_apply,
    Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ ↦ by field_simp [hh_n]
/-- Repaired QNPU decomposition of `(P / 2) ∑ h_e (u'_e)^2 y_e^2`, with overall `P / 2`,
inverse-shift `Aᵀ`, and `-2` on the cross term. -/
theorem iht_penalty_uPrimeSq_ySq_eq_qnpu {N : ℕ} (hN : 2 ≤ N) (pen : ℝ) {h : Fin N → ℝ}
    (hh : ∀ e : Fin N, 0 < h e) (uBar lam0 theta0 : ℝ) (vHat yHat : RealReg N) :
    (pen / 2) * (∑ e : Fin N, h e * (p1ElemDeriv h (extendLeftDirichlet uBar (lam0 • vHat)) e) ^ 2
        * ((theta0 • yHat).ofLp e) ^ 2) = (pen / 2) *
      (((uBar ^ 2 - 2 * uBar * (lam0 * ⟪vHat, ketBasis N ⟨0, by omega⟩⟫_ℝ) +
            (lam0 * ⟪vHat, ketBasis N ⟨0, by omega⟩⟫_ℝ) ^ 2) / h ⟨0, by omega⟩) *
          (theta0 * ⟪yHat, ketBasis N ⟨0, by omega⟩⟫_ℝ) ^ 2 +
        lam0 ^ 2 * theta0 ^ 2 * ‖m9Vec h‖ *
          (⟪vHat, diagOp yHat (diagOp yHat (diagOp (normalizeReg (m9Vec h)) vHat))⟫_ℝ +
            ⟪(cyclicShiftMat N)ᵀ.toEuclideanLin vHat, diagOp yHat (diagOp yHat
              (diagOp (normalizeReg (m9Vec h)) ((cyclicShiftMat N)ᵀ.toEuclideanLin vHat)))⟫_ℝ -
            2 * ⟪vHat, diagOp yHat (diagOp yHat (diagOp (normalizeReg (m9Vec h))
              ((cyclicShiftMat N)ᵀ.toEuclideanLin vHat)))⟫_ℝ)) := by
  congr 1; have hw := sum_uPrimeSq_weighted_eq_qnpu hN hh uBar lam0 vHat (diagOp yHat yHat)
  simp only [show ∀ x : RealReg N, diagOp (diagOp yHat yHat) x = diagOp yHat (diagOp yHat x) from
    fun x ↦ by ext i; simp [diagOp_apply, mul_assoc]] at hw
  have hs : (∑ e : Fin N, h e * (p1ElemDeriv h (extendLeftDirichlet uBar (lam0 • vHat)) e) ^ 2 *
      ((theta0 • yHat).ofLp e) ^ 2) = theta0 ^ 2 * ∑ e : Fin N, h e * (p1ElemDeriv h
        (extendLeftDirichlet uBar (lam0 • vHat)) e) ^ 2 * (diagOp yHat yHat).ofLp e := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ ↦ by simp [diagOp_apply]; ring
  rw [hs, hw, diagOp_apply, inner_ketBasis_eq_ofLp, inner_ketBasis_eq_ofLp]; ring
/-- Repaired QNPU decomposition of `-P ∑ h_e (u'_e)^2 y_e`, with overall `-P` prefactor on both
boundary and bulk terms, inverse-shift `Aᵀ`, and `-2` on the cross term. -/
theorem iht_penalty_uPrimeSq_y_eq_qnpu {N : ℕ} (hN : 2 ≤ N) (pen : ℝ) {h : Fin N → ℝ}
    (hh : ∀ e : Fin N, 0 < h e) (uBar lam0 theta0 : ℝ) (vHat yHat : RealReg N) :
    -pen * (∑ e : Fin N, h e * (p1ElemDeriv h (extendLeftDirichlet uBar (lam0 • vHat)) e) ^ 2 *
        (theta0 • yHat).ofLp e) = -pen *
      (((uBar ^ 2 - 2 * uBar * (lam0 * ⟪vHat, ketBasis N ⟨0, by omega⟩⟫_ℝ) +
            (lam0 * ⟪vHat, ketBasis N ⟨0, by omega⟩⟫_ℝ) ^ 2) / h ⟨0, by omega⟩) *
          (theta0 * ⟪yHat, ketBasis N ⟨0, by omega⟩⟫_ℝ) +
        lam0 ^ 2 * theta0 * ‖m9Vec h‖ *
          (⟪vHat, diagOp yHat (diagOp (normalizeReg (m9Vec h)) vHat)⟫_ℝ +
            ⟪(cyclicShiftMat N)ᵀ.toEuclideanLin vHat, diagOp yHat
              (diagOp (normalizeReg (m9Vec h)) ((cyclicShiftMat N)ᵀ.toEuclideanLin vHat))⟫_ℝ -
            2 * ⟪vHat, diagOp yHat (diagOp (normalizeReg (m9Vec h))
              ((cyclicShiftMat N)ᵀ.toEuclideanLin vHat))⟫_ℝ)) := by
  congr 1; have hs : (∑ e : Fin N, h e * (p1ElemDeriv h
      (extendLeftDirichlet uBar (lam0 • vHat)) e) ^ 2 * (theta0 • yHat).ofLp e) = theta0 *
      ∑ e : Fin N, h e * (p1ElemDeriv h (extendLeftDirichlet uBar (lam0 • vHat)) e) ^ 2 *
        yHat.ofLp e := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ ↦ by simp; ring
  rw [hs, sum_uPrimeSq_weighted_eq_qnpu hN hh uBar lam0 vHat yHat, inner_ketBasis_eq_ofLp,
    inner_ketBasis_eq_ofLp]; ring
/-- QNPU decomposition of `2 P ∑ h_e y_e^2 u'_e` via diagonal and adjoint cyclic-shift
operators. -/
theorem iht_penalty_ySq_uPrime_eq_qnpu {N : ℕ} (hN : 2 ≤ N) (pen : ℝ) {h : Fin N → ℝ}
    (hh : ∀ e : Fin N, h e ≠ 0) (uBar lam0 theta0 : ℝ) (vHat yHat : RealReg N) :
    2 * pen * (∑ e : Fin N, h e * ((theta0 • yHat).ofLp e) ^ 2 *
        p1ElemDeriv h (extendLeftDirichlet uBar (lam0 • vHat)) e) = -2 * pen *
      (uBar * (theta0 * ⟪yHat, ketBasis N ⟨0, by omega⟩⟫_ℝ) ^ 2 -
        lam0 * theta0 ^ 2 * ⟪yHat, diagOp vHat yHat⟫_ℝ + lam0 * theta0 ^ 2 * ‖m10Vec N‖ *
          ⟪yHat, diagOp yHat (diagOp (normalizeReg (m10Vec N))
            ((cyclicShiftMat N)ᵀ.toEuclideanLin vHat))⟫_ℝ) := by
  have hs : (∑ e : Fin N, h e * ((theta0 • yHat).ofLp e) ^ 2 *
      p1ElemDeriv h (extendLeftDirichlet uBar (lam0 • vHat)) e) = theta0 ^ 2 * ∑ e : Fin N,
        h e * yHat.ofLp e ^ 2 * p1ElemDeriv h (extendLeftDirichlet uBar (lam0 • vHat)) e := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ ↦ by simp; ring
  rw [hs, sum_mul_p1ElemDeriv_y hN hh uBar lam0 vHat yHat 2, inner_ketBasis_eq_ofLp,
    inner_diagOp_real, inner_diagOp_real]; simp only [diagOp_apply]
  rw [show (∑ i : Fin N, yHat.ofLp i * yHat.ofLp i * ((normalizeReg (m10Vec N)).ofLp i *
      ((cyclicShiftMat N)ᵀ.toEuclideanLin vHat).ofLp i)) = ∑ i : Fin N, yHat.ofLp i ^ 2 *
        (normalizeReg (m10Vec N)).ofLp i * ((cyclicShiftMat N)ᵀ.toEuclideanLin vHat).ofLp i from
      Finset.sum_congr rfl fun i _ ↦ by ring, show (∑ i : Fin N, yHat.ofLp i * vHat.ofLp i *
      yHat.ofLp i) = ∑ i : Fin N, yHat.ofLp i ^ 2 * vHat.ofLp i from
      Finset.sum_congr rfl fun i _ ↦ by ring]; ring
/-- QNPU decomposition of `-2 P ∑ h_e y_e u'_e` via diagonal and adjoint cyclic-shift
operators. -/
theorem iht_penalty_y_uPrime_eq_qnpu {N : ℕ} (hN : 2 ≤ N) (pen : ℝ) {h : Fin N → ℝ}
    (hh : ∀ e : Fin N, h e ≠ 0) (uBar lam0 theta0 : ℝ) (vHat yHat : RealReg N) :
    -2 * pen * (∑ e : Fin N, h e * (theta0 • yHat).ofLp e *
        p1ElemDeriv h (extendLeftDirichlet uBar (lam0 • vHat)) e) = 2 * pen *
      (uBar * (theta0 * ⟪yHat, ketBasis N ⟨0, by omega⟩⟫_ℝ) - lam0 * theta0 * ⟪yHat, vHat⟫_ℝ +
        lam0 * theta0 * ‖m10Vec N‖ * ⟪yHat, diagOp (normalizeReg (m10Vec N))
          ((cyclicShiftMat N)ᵀ.toEuclideanLin vHat)⟫_ℝ) := by
  have hs : (∑ e : Fin N, h e * (theta0 • yHat).ofLp e *
      p1ElemDeriv h (extendLeftDirichlet uBar (lam0 • vHat)) e) = theta0 * ∑ e : Fin N,
        h e * yHat.ofLp e ^ 1 * p1ElemDeriv h (extendLeftDirichlet uBar (lam0 • vHat)) e := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ ↦ by simp; ring
  rw [hs, sum_mul_p1ElemDeriv_y hN hh uBar lam0 vHat yHat 1, inner_ketBasis_eq_ofLp,
    inner_real_eq_sum, inner_diagOp_real]; simp only [pow_one]; ring
/-- Complete QNPU decomposition of `p1IhtPenaltyEnergy` for `2 ≤ N` and positive steps. -/
theorem p1IhtPenaltyEnergy_eq_qnpu {N : ℕ} (hN : 2 ≤ N) (μ pBar pen : ℝ)
    {X : Fin (N + 1) → ℝ} (hh : ∀ e : Fin N, 0 < meshStep X e) (B : ℝ → ℝ)
    (uBar lam0 theta0 : ℝ) (vHat yHat : RealReg N) :
    let _ : NeZero N := ⟨by omega⟩; let h := meshStep X; let m9Hat := normalizeReg (m9Vec h)
    let m10Hat := normalizeReg (m10Vec N); let hHat := normalizeReg (hVec h)
    let bHat := normalizeReg (ihtBodyVec X B); let m1 := ketBasis N ⟨0, by omega⟩
    let mMinus1 := ketBasis N ⟨N - 1, by omega⟩
    let AvHat := (cyclicShiftMat N)ᵀ.toEuclideanLin vHat
    let quadBulk := ⟪vHat, diagOp m9Hat vHat⟫_ℝ + ⟪AvHat, diagOp m9Hat AvHat⟫_ℝ -
      2 * ⟪vHat, diagOp m9Hat AvHat⟫_ℝ
    let ySqU2Bulk := ⟪vHat, diagOp yHat (diagOp yHat (diagOp m9Hat vHat))⟫_ℝ + ⟪AvHat,
      diagOp yHat (diagOp yHat (diagOp m9Hat AvHat))⟫_ℝ - 2 * ⟪vHat, diagOp yHat (diagOp yHat
        (diagOp m9Hat AvHat))⟫_ℝ
    let yU2Bulk := ⟪vHat, diagOp yHat (diagOp m9Hat vHat)⟫_ℝ + ⟪AvHat, diagOp yHat (diagOp m9Hat
      AvHat)⟫_ℝ - 2 * ⟪vHat, diagOp yHat (diagOp m9Hat AvHat)⟫_ℝ
    p1IhtPenaltyEnergy μ pBar pen X B (extendLeftDirichlet uBar (lam0 • vHat))
        (fun e ↦ (theta0 • yHat).ofLp e) = μ * (lam0 * ⟪vHat, mMinus1⟫_ℝ - uBar) +
      ((μ + pen) / 2) * ((uBar ^ 2 - 2 * uBar * (lam0 * ⟪vHat, m1⟫_ℝ) +
        (lam0 * ⟪vHat, m1⟫_ℝ) ^ 2) / h ⟨0, by omega⟩ + lam0 ^ 2 * ‖m9Vec h‖ * quadBulk) +
      μ * (-2 * theta0 * ‖hVec h‖ * ⟪hHat, yHat⟫_ℝ) + μ * (-(2 / 3 : ℝ) * theta0 ^ 3 *
        ‖hVec h‖ * ⟪yHat, diagOp hHat (diagOp yHat yHat)⟫_ℝ) + 2 * pen * theta0 ^ 2 * ‖hVec h‖ *
        ⟪yHat, diagOp hHat yHat⟫_ℝ + (pen / 2) * (((uBar ^ 2 - 2 * uBar * (lam0 * ⟪vHat, m1⟫_ℝ) +
          (lam0 * ⟪vHat, m1⟫_ℝ) ^ 2) / h ⟨0, by omega⟩) * (theta0 * ⟪yHat, m1⟫_ℝ) ^ 2 +
        lam0 ^ 2 * theta0 ^ 2 * ‖m9Vec h‖ * ySqU2Bulk) + (-pen) * (((uBar ^ 2 - 2 * uBar *
          (lam0 * ⟪vHat, m1⟫_ℝ) + (lam0 * ⟪vHat, m1⟫_ℝ) ^ 2) / h ⟨0, by omega⟩) *
        (theta0 * ⟪yHat, m1⟫_ℝ) + lam0 ^ 2 * theta0 * ‖m9Vec h‖ * yU2Bulk) + (-2 * pen) *
        (uBar * (theta0 * ⟪yHat, m1⟫_ℝ) ^ 2 - lam0 * theta0 ^ 2 * ⟪yHat, diagOp vHat yHat⟫_ℝ +
          lam0 * theta0 ^ 2 * ‖m10Vec N‖ * ⟪yHat, diagOp yHat (diagOp m10Hat AvHat)⟫_ℝ) +
      (2 * pen) * (uBar * (theta0 * ⟪yHat, m1⟫_ℝ) - lam0 * theta0 * ⟪yHat, vHat⟫_ℝ +
        lam0 * theta0 * ‖m10Vec N‖ * ⟪yHat, diagOp m10Hat AvHat⟫_ℝ) -
      (ihtBodyZeroCoeff X B * uBar + lam0 * ‖ihtBodyVec X B‖ * ⟪bHat, vHat⟫_ℝ) -
      pBar * (lam0 * ⟪vHat, mMinus1⟫_ℝ) := by
  let _ : NeZero N := ⟨by omega⟩; dsimp only
  let h := meshStep X; let u := extendLeftDirichlet uBar (lam0 • vHat); let y := theta0 • yHat
  have hne : ∀ e : Fin N, h e ≠ 0 := fun e ↦ (hh e).ne'
  rw [show p1IhtPenaltyEnergy μ pBar pen X B u (fun e ↦ y.ofLp e) =
      μ * (∑ e : Fin N, h e * p1ElemDeriv h u e) + ((μ + pen) / 2) * (∑ e : Fin N, h e *
        (p1ElemDeriv h u e) ^ 2) + μ * (-2 * ∑ e : Fin N, h e * y.ofLp e) + μ * (-(2 / 3 : ℝ) *
        ∑ e : Fin N, h e * (y.ofLp e) ^ 3) + 2 * pen * (∑ e : Fin N, h e * (y.ofLp e) ^ 2) +
        (pen / 2) * (∑ e : Fin N, h e * (p1ElemDeriv h u e) ^ 2 * (y.ofLp e) ^ 2) + (-pen) *
        (∑ e : Fin N, h e * (p1ElemDeriv h u e) ^ 2 * y.ofLp e) + 2 * pen * (∑ e : Fin N, h e *
        (y.ofLp e) ^ 2 * p1ElemDeriv h u e) + (-2 * pen) * (∑ e : Fin N, h e * y.ofLp e *
        p1ElemDeriv h u e) - p1BodyForceQuadrature X B u - pBar * u (Fin.last N) from by
      rw [p1IhtPenaltyEnergy_apply]; simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      congr 2; exact Finset.sum_congr rfl fun e _ ↦ by rw [penalty_integrand_expansion]; ring,
    show u (Fin.last N) = lam0 * ⟪vHat, ketBasis N ⟨N - 1, by omega⟩⟫_ℝ from by
      rw [show (Fin.last N : Fin (N + 1)) = (⟨N - 1, by omega⟩ : Fin N).succ from Fin.ext (by
        simp; omega), show u (⟨N - 1, by omega⟩ : Fin N).succ = (extendLeftDirichlet uBar
        (lam0 • vHat)) (⟨N - 1, by omega⟩ : Fin N).succ from rfl, extendLeftDirichlet_succ,
        PiLp.smul_apply, smul_eq_mul, inner_ketBasis_eq_ofLp],
    p1ElemDeriv_linear_sum_eq_qnpu hN hne uBar lam0 vHat,
    p1ElemDeriv_sq_sum_eq_qnpu hN hh uBar lam0 vHat, iht_y_linear_sum_eq_qnpu hh theta0 yHat,
    iht_y_cubic_sum_eq_qnpu hh theta0 yHat, iht_y_sq_sum_eq_qnpu pen hh theta0 yHat,
    iht_penalty_uPrimeSq_ySq_eq_qnpu hN pen hh uBar lam0 theta0 vHat yHat,
    iht_penalty_uPrimeSq_y_eq_qnpu hN pen hh uBar lam0 theta0 vHat yHat,
    iht_penalty_ySq_uPrime_eq_qnpu hN pen hne uBar lam0 theta0 vHat yHat,
    iht_penalty_y_uPrime_eq_qnpu hN pen hne uBar lam0 theta0 vHat yHat,
    p1BodyForceQuadrature_iht_eq_qnpu X B uBar lam0 vHat]

/-! ### 4. Appendix C Counterexample -/

private lemma norm_eq_one_of_sq {N : ℕ} (x : RealReg N) (h : ‖x‖ ^ 2 = 1) : ‖x‖ = 1 := by
  nlinarith [norm_nonneg x]

/-- Counterexample on `N = 3` (`h = ![1, 5/3, 5/4]`, `pen = 4`) disproving the remaining `v2`
Appendix C discrepancies (`main.tex:2015–2083`, `arXiv:2605.29181v2`): (a) omitting `P / 2` on
the `(u'_e)^2 y_e^2` bulk term, (b) omitting `-P` on the `(u'_e)^2 y_e` bulk term, and
(c) omitting `λ_0`, `θ_0` in `u_1 = ⟪vHat, m1Vec⟫`, `y_0 = ⟪yHat, m1Vec⟫` (`main.tex:2023`) for
both `(u'_e)^2 y_e^2` and `(u'_e)^2 y_e` (`λ_0 = θ_0 = 2`). -/
theorem iht_bulk_prefactor_and_scale_counterexample :
    let h : Fin 3 → ℝ := ![1, 5 / 3, 5 / 4]
    let vHat : RealReg 3 := WithLp.toLp 2 ![(3 / 5 : ℝ), 4 / 5, 0]
    let yHat : RealReg 3 := ketBasis 3 1; let m9Hat := normalizeReg (m9Vec h)
    let lhs2 := (4 / 2 : ℝ) * ∑ e : Fin 3, h e *
      (p1ElemDeriv h (extendLeftDirichlet 0 ((1 : ℝ) • vHat)) e) ^ 2 *
        (((1 : ℝ) • yHat).ofLp e) ^ 2
    let lhs1 := -(4 : ℝ) * ∑ e : Fin 3, h e *
      (p1ElemDeriv h (extendLeftDirichlet 0 ((1 : ℝ) • vHat)) e) ^ 2 * ((1 : ℝ) • yHat).ofLp e
    let k0 : RealReg 3 := ketBasis 3 0
    let lhs2Scale := (4 / 2 : ℝ) * ∑ e : Fin 3, h e *
      (p1ElemDeriv h (extendLeftDirichlet 0 ((2 : ℝ) • k0)) e) ^ 2 *
        (((2 : ℝ) • k0).ofLp e) ^ 2
    let lhs1Scale := -(4 : ℝ) * ∑ e : Fin 3, h e *
      (p1ElemDeriv h (extendLeftDirichlet 0 ((2 : ℝ) • k0)) e) ^ 2 * ((2 : ℝ) • k0).ofLp e
    (∀ e : Fin 3, 0 < h e) ∧ ‖vHat‖ = 1 ∧ ‖yHat‖ = 1 ∧ ‖k0‖ = 1 ∧
      lhs2 ≠ ‖m9Vec h‖ * (⟪vHat, diagOp yHat (diagOp yHat (diagOp m9Hat vHat))⟫_ℝ +
        ⟪(cyclicShiftMat 3)ᵀ.toEuclideanLin vHat, diagOp yHat (diagOp yHat (diagOp m9Hat
          ((cyclicShiftMat 3)ᵀ.toEuclideanLin vHat)))⟫_ℝ -
        2 * ⟪vHat, diagOp yHat (diagOp yHat (diagOp m9Hat
          ((cyclicShiftMat 3)ᵀ.toEuclideanLin vHat)))⟫_ℝ) ∧
      lhs1 ≠ ‖m9Vec h‖ * (⟪vHat, diagOp yHat (diagOp m9Hat vHat)⟫_ℝ +
        ⟪(cyclicShiftMat 3)ᵀ.toEuclideanLin vHat, diagOp yHat (diagOp m9Hat
          ((cyclicShiftMat 3)ᵀ.toEuclideanLin vHat))⟫_ℝ -
        2 * ⟪vHat, diagOp yHat (diagOp m9Hat
          ((cyclicShiftMat 3)ᵀ.toEuclideanLin vHat))⟫_ℝ) ∧
      lhs2Scale ≠ (4 / 2 : ℝ) *
        ((((0 ^ 2 - 2 * 0 * ⟪k0, k0⟫_ℝ + ⟪k0, k0⟫_ℝ ^ 2) / h 0) * ⟪k0, k0⟫_ℝ ^ 2) +
          2 ^ 2 * 2 ^ 2 * ‖m9Vec h‖ *
            (⟪k0, diagOp k0 (diagOp k0 (diagOp m9Hat k0))⟫_ℝ +
              ⟪(cyclicShiftMat 3)ᵀ.toEuclideanLin k0, diagOp k0 (diagOp k0 (diagOp m9Hat
                ((cyclicShiftMat 3)ᵀ.toEuclideanLin k0)))⟫_ℝ -
              2 * ⟪k0, diagOp k0 (diagOp k0 (diagOp m9Hat
                ((cyclicShiftMat 3)ᵀ.toEuclideanLin k0)))⟫_ℝ)) ∧
      lhs1Scale ≠ -(4 : ℝ) *
        ((((0 ^ 2 - 2 * 0 * ⟪k0, k0⟫_ℝ + ⟪k0, k0⟫_ℝ ^ 2) / h 0) * ⟪k0, k0⟫_ℝ) +
          2 ^ 2 * 2 * ‖m9Vec h‖ *
            (⟪k0, diagOp k0 (diagOp m9Hat k0)⟫_ℝ +
              ⟪(cyclicShiftMat 3)ᵀ.toEuclideanLin k0, diagOp k0 (diagOp m9Hat
                ((cyclicShiftMat 3)ᵀ.toEuclideanLin k0))⟫_ℝ -
              2 * ⟪k0, diagOp k0 (diagOp m9Hat
                ((cyclicShiftMat 3)ᵀ.toEuclideanLin k0))⟫_ℝ)) := by
  dsimp only; let h : Fin 3 → ℝ := ![1, 5 / 3, 5 / 4]
  let vHat : RealReg 3 := WithLp.toLp 2 ![(3 / 5 : ℝ), 4 / 5, 0]
  have hv : ‖vHat‖ = 1 :=
    norm_eq_one_of_sq _ (by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; norm_num [vHat])
  have hm9 : ‖m9Vec h‖ = 1 := norm_eq_one_of_sq _
    (by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [m9Vec_apply, h]; norm_num)
  refine ⟨fun e ↦ by fin_cases e <;> norm_num [h], hv, norm_ketBasis 3 1, norm_ketBasis 3 0, ?_⟩
  simp only [Fin.sum_univ_three, p1ElemDeriv_apply, show (Fin.castSucc (0 : Fin 3)) = 0 from rfl,
    show (Fin.castSucc (1 : Fin 3)) = Fin.succ 0 from rfl, show (Fin.castSucc (2 : Fin 3)) =
      Fin.succ 1 from rfl, extendLeftDirichlet_zero, extendLeftDirichlet_succ, PiLp.smul_apply,
    smul_eq_mul, one_mul, ketBasis_apply, inner_real_eq_sum, diagOp_apply,
    normalizeReg_apply, m9Vec_apply, transpose_cyclicShiftMat_toEuclideanLin_apply, hm9, h]
  exact ⟨by norm_num [vHat], by norm_num [vHat], by norm_num, by norm_num⟩

/-! ### 5. Uniform-Mesh Reductions and Appendix C Shift/Diagonal Bridges -/

private theorem normalizeReg_eq_uniform_superposition {N : ℕ} (S : Finset (Fin N))
    (hSne : S.Nonempty) {c : ℝ} (hc : 0 < c) (v : RealReg N)
    (hv : ∀ i : Fin N, v.ofLp i = if i ∈ S then c else 0) :
    normalizeReg v = (1 / Real.sqrt (S.card : ℝ)) • ∑ j ∈ S, ketBasis N j := by
  have hcard : (0 : ℝ) < S.card := Nat.cast_pos.mpr hSne.card_pos
  have hsqrt : 0 < Real.sqrt (S.card : ℝ) := Real.sqrt_pos.mpr hcard
  have hsq : ‖v‖ ^ 2 = (c * Real.sqrt (S.card : ℝ)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i : Fin N, ‖v.ofLp i‖ ^ 2 = if i ∈ S then c ^ 2 else 0 := fun i ↦ by
      rw [hv i, Real.norm_eq_abs, sq_abs]; split_ifs <;> ring
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    rw [mul_pow, Real.sq_sqrt hcard.le]; ring
  have hnorm : ‖v‖ = c * Real.sqrt (S.card : ℝ) := by
    nlinarith [norm_nonneg v, mul_nonneg hc.le hsqrt.le]
  ext i
  rw [normalizeReg_apply, hv i, hnorm, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum,
    Finset.sum_apply]
  by_cases hi : i ∈ S
  · have hsum : (∑ j ∈ S, (ketBasis N j).ofLp i) = 1 := by
      rw [Finset.sum_eq_single_of_mem i hi (fun j _ hj ↦ by simp [ketBasis_apply, hj.symm])]
      simp [ketBasis_apply]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h), hsum, mul_one, one_div, mul_inv, mul_comm c⁻¹,
      mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]
  · have hsum : (∑ j ∈ S, (ketBasis N j).ofLp i) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        simp [ketBasis_apply, show i ≠ j from fun heq ↦ hi (heq ▸ hj)]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi), hsum, mul_zero, mul_zero]

private theorem card_filter_ne {N : ℕ} (p : Fin N → Prop) [DecidablePred p] (k : Fin N)
    (hp : ∀ j : Fin N, p j ↔ j ≠ k) :
    ((Finset.univ.filter p).card : ℝ) = (N : ℝ) - 1 := by
  have hN : 1 ≤ N := Nat.pos_of_ne_zero (Fin.pos k).ne'
  have hSeq : Finset.univ.filter p = Finset.univ.erase k := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    exact hp j
  rw [hSeq, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin,
    Nat.cast_sub hN, Nat.cast_one]

/-- On a uniform mesh `h ≡ h₀ > 0` with `NeZero N`, `normalizeReg (hVec h)` reduces to the
uniform superposition over all `N` indices `Finset.univ`. -/
theorem normalizeReg_hVec_uniform {N : ℕ} [NeZero N] {h : Fin N → ℝ} {h₀ : ℝ}
    (hh₀ : 0 < h₀) (hh : ∀ e : Fin N, h e = h₀) :
    normalizeReg (hVec h) = (1 / Real.sqrt (N : ℝ)) • ∑ j : Fin N, ketBasis N j := by
  have hpos : 0 < N := NeZero.pos N
  have hSne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
  have hcard : ((Finset.univ : Finset (Fin N)).card : ℝ) = (N : ℝ) := by simp
  have hv : ∀ i : Fin N, (hVec h).ofLp i =
      if i ∈ (Finset.univ : Finset (Fin N)) then h₀ else 0 := fun i ↦ by
    simp [hVec_apply, hh i]
  have hres := normalizeReg_eq_uniform_superposition Finset.univ hSne hh₀ (hVec h) hv
  rw [hcard] at hres
  exact hres

/-- For `2 ≤ N`, `normalizeReg (m10Vec N)` reduces to the uniform superposition over
`{j : Fin N | 1 ≤ j}` (`N - 1` states). -/
theorem normalizeReg_m10Vec {N : ℕ} (hN : 2 ≤ N) :
    normalizeReg (m10Vec N) =
      (1 / Real.sqrt ((N : ℝ) - 1)) •
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ 1 ≤ j.val), ketBasis N j := by
  let S : Finset (Fin N) := Finset.univ.filter (fun j : Fin N ↦ 1 ≤ j.val)
  have hSne : S.Nonempty := ⟨⟨1, by omega⟩,
    (by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega)⟩
  have hcard : (S.card : ℝ) = (N : ℝ) - 1 :=
    card_filter_ne (fun j : Fin N ↦ 1 ≤ j.val) ⟨0, by omega⟩
      fun j ↦ by simp only [ne_eq, Fin.ext_iff]; omega
  have hv : ∀ i : Fin N, (m10Vec N).ofLp i = if i ∈ S then 1 else 0 := fun i ↦ by
    rw [m10Vec_apply]; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h1 h2
    · omega
    · rfl
    · rfl
    · omega
  have hres := normalizeReg_eq_uniform_superposition S hSne zero_lt_one (m10Vec N) hv
  rw [hcard] at hres
  exact hres

/-- On a uniform mesh `h ≡ h₀ > 0` with `2 ≤ N`, `normalizeReg (m9Vec h)` reduces to the
uniform superposition over `{j : Fin N | 1 ≤ j}` (`N - 1` states), coinciding with
`normalizeReg (m10Vec N)`. -/
theorem normalizeReg_m9Vec_uniform {N : ℕ} (hN : 2 ≤ N) {h : Fin N → ℝ} {h₀ : ℝ}
    (hh₀ : 0 < h₀) (hh : ∀ e : Fin N, h e = h₀) :
    normalizeReg (m9Vec h) =
      (1 / Real.sqrt ((N : ℝ) - 1)) •
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ 1 ≤ j.val), ketBasis N j := by
  let S : Finset (Fin N) := Finset.univ.filter (fun j : Fin N ↦ 1 ≤ j.val)
  have hSne : S.Nonempty := ⟨⟨1, by omega⟩,
    (by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega)⟩
  have hcard : (S.card : ℝ) = (N : ℝ) - 1 :=
    card_filter_ne (fun j : Fin N ↦ 1 ≤ j.val) ⟨0, by omega⟩
      fun j ↦ by simp only [ne_eq, Fin.ext_iff]; omega
  have hv : ∀ i : Fin N, (m9Vec h).ofLp i = if i ∈ S then 1 / h₀ else 0 := fun i ↦ by
    rw [m9Vec_apply]; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h1 h2
    · omega
    · rfl
    · rw [hh i]
    · omega
  have hres := normalizeReg_eq_uniform_superposition S hSne (one_div_pos.mpr hh₀) (m9Vec h) hv
  rw [hcard] at hres
  exact hres

/-- Diagonal-operator reordering bridge equating the Appendix C `D_{\widehat{A}^\dagger \hat{v}}
D_{\hat{m}^{(10)}}` form (`main.tex:2094`) with the diagonal ordering in
`iht_penalty_ySq_uPrime_eq_qnpu`. -/
theorem iht_penalty_ySq_uPrime_diag_eq {N : ℕ} (vHat yHat : RealReg N) :
    ⟪yHat, diagOp ((cyclicShiftMat N)ᵀ.toEuclideanLin vHat)
        (diagOp (normalizeReg (m10Vec N)) yHat)⟫_ℝ =
      ⟪yHat, diagOp yHat (diagOp (normalizeReg (m10Vec N))
        ((cyclicShiftMat N)ᵀ.toEuclideanLin vHat))⟫_ℝ := by
  rw [inner_diagOp_real, inner_diagOp_real]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [diagOp_apply]
  ring

/-- Appendix C (`main.tex:2103–2110`) ansatz shift form of `iht_penalty_y_uPrime_eq_qnpu`,
rewriting the cross term with `V lam` and `V theta` as
`⟪ketBasis N k0, (V lam).symm (cyclicShiftOp N (diagOp (normalizeReg (m10Vec N))
  (V theta (ketBasis N k0))))⟫_ℝ`. -/
theorem iht_penalty_y_uPrime_eq_qnpu_shift {N m : ℕ} (hN : 2 ≤ N) (pen : ℝ)
    {h : Fin N → ℝ} (hh : ∀ e : Fin N, h e ≠ 0)
    (V : (Fin m → ℝ) → (RealReg N ≃ₗᵢ[ℝ] RealReg N))
    (uBar lam0 theta0 : ℝ) (lam theta : Fin m → ℝ) :
    let k0 : Fin N := ⟨0, by omega⟩;
    let vHat := V lam (ketBasis N k0);
    let yHat := V theta (ketBasis N k0);
    -2 * pen * (∑ e : Fin N, h e * (theta0 • yHat).ofLp e *
        p1ElemDeriv h (extendLeftDirichlet uBar (lam0 • vHat)) e) = 2 * pen *
      (uBar * (theta0 * ⟪yHat, ketBasis N k0⟫_ℝ) - lam0 * theta0 * ⟪yHat, vHat⟫_ℝ +
        lam0 * theta0 * ‖m10Vec N‖ *
          ⟪ketBasis N k0, (V lam).symm (cyclicShiftOp N
            (diagOp (normalizeReg (m10Vec N)) (V theta (ketBasis N k0))))⟫_ℝ) := by
  dsimp only
  let k0 : Fin N := ⟨0, by omega⟩
  let vHat := V lam (ketBasis N k0)
  let yHat := V theta (ketBasis N k0)
  rw [iht_penalty_y_uPrime_eq_qnpu hN pen hh uBar lam0 theta0 vHat yHat]
  have hshift : ⟪yHat, diagOp (normalizeReg (m10Vec N))
        ((cyclicShiftMat N)ᵀ.toEuclideanLin vHat)⟫_ℝ =
      ⟪ketBasis N k0, (V lam).symm (cyclicShiftOp N
        (diagOp (normalizeReg (m10Vec N)) (V theta (ketBasis N k0))))⟫_ℝ := by
    rw [diagOp_selfAdjoint]
    have hadj : ⟪diagOp (normalizeReg (m10Vec N)) yHat,
          (cyclicShiftMat N)ᵀ.toEuclideanLin vHat⟫_ℝ =
        ⟪vHat, cyclicShiftOp N (diagOp (normalizeReg (m10Vec N)) yHat)⟫_ℝ := by
      rw [inner_real_eq_sum, inner_real_eq_sum]
      have hL : ∀ (M : Matrix (Fin N) (Fin N) ℝ) (z : RealReg N) (i : Fin N),
          (M.toEuclideanLin z).ofLp i = ∑ j : Fin N, M i j * z.ofLp j := fun _ _ _ ↦ rfl
      simp_rw [cyclicShiftOp_def, hL, Matrix.transpose_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hadj]
    have hmap := (V lam).inner_map_map (ketBasis N k0)
      ((V lam).symm (cyclicShiftOp N (diagOp (normalizeReg (m10Vec N)) yHat)))
    rw [LinearIsometryEquiv.apply_symm_apply] at hmap
    exact hmap
  rw [hshift]

end Papers.arxiv_2605_29181
