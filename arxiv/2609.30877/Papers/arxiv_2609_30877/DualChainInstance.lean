module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qihao Zhou, "Tight Stochastic Condition-Number Dependence in Nonconvex-Strongly-Concave Minimax
Optimization", arXiv:2609.30877 (v1), https://arxiv.org/abs/2609.30877. Original paper copyright
(c) 2026 Qihao Zhou, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, statements, and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2609_30877.ChainFunctions
public import Papers.arxiv_2609_30877.ProblemClass

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Dual Probability Zero-Chain Hard Instance and Class Membership

Formalizes Section 4.2 and Appendix B of Qihao Zhou, "Tight Stochastic Condition-Number Dependence
in Nonconvex-Strongly-Concave Minimax Optimization" (`arXiv:2609.30877v1`), constructing the
minimax hard instance `hardProblem L μ Δ ε` on `ℝ^T × [-R, R]^{2(T - 1)}`:

1. **Instance parameters**: `C_const = 370`, `L0_inst`, `lam_inst`,
   `c_inst`, `R_inst`, and `T_inst`.
2. **Dual box, link coordinates, and objective**:
   `dualBox`, `dualPlus`, `dualMinus`, `qVec`, `S_link`, `H_sep`, `hardObj`, and `hardProblem`.
3. **Primal reduction**: `H_sep_add_half_norm_sq_qVec`, `hardObj_eq_completed_square`,
   `dualMaximizer_hardProblem`, `dualMaximizer_hardProblem_mem_interior`, and
   `primalFun_hardProblem`.
4. **Gradients, cross derivatives, and class membership**: `gradX_hardObj`, `gradY_hardObj`,
   `norm_crossSecondDeriv_hardObj_le`, `hardProblem_inClassF`, `hardProblem_inClassM`, and
   `hardProblem_inClassC`.

## Source correspondence

* `\label{eq:parameters}` (`main.tex`, lines 321–325): `C_const`, `L0_inst`, `lam_inst`, `c_inst`,
  `R_inst`, `T_inst`, `mu_le_L0_inst`, `two_le_T_inst`.
* `\label{eq:q}` (`main.tex`, lines 328–332): `dualBox`, `dualPlus`, `dualMinus`, `qVec`.
* `\label{eq:H}` (`main.tex`, lines 334–338): `S_link`, `H_sep`.
* `\label{eq:f}` (`main.tex`, lines 340–343): `hardObj`, `hardProblem`.
* `\label{lem:primal}`,
  `\label{eq:completed-square}` (`main.tex`, lines 346–361; `\label{app:objective}`,
  lines 618–643): `H_sep_add_half_norm_sq_qVec`, `hardObj_eq_completed_square`,
  `dualMaximizer_hardProblem_mem_interior`, `dualMaximizer_hardProblem`, `primalFun_hardProblem`.
* `\label{lem:class}`, `\label{eq:instance-cross}` (`main.tex`, lines 363–369;
  `\label{app:objective}`, lines 645–714): `norm_crossSecondDeriv_hardObj_le`,
  `hardProblem_inClassF`, `hardProblem_inClassM`, `hardProblem_inClassC`.
* `\label{eq:gx}`, `\label{eq:gy}` (`main.tex`, lines 720–729): `gradX_hardObj`, `gradY_hardObj`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped ContDiff Real Topology InnerProductSpace

namespace Papers.arxiv_2609_30877

/-! ### 1. Instance Parameters -/

section Parameters

/-- Fixed numerical smoothness constant `C = 370`. -/
def C_const : ℝ := 370
/-- Reduced chain smoothness scale `L_0 = L / C`. -/
def L0_inst (L : ℝ) : ℝ := L / C_const
/-- Primal coordinate scaling `λ = 2 ε / L_0`. -/
def lam_inst (L ε : ℝ) : ℝ := 2 * ε / L0_inst L
/-- Dual coupling scale `c = λ √(μ L_0)`. -/
def c_inst (L μ ε : ℝ) : ℝ := lam_inst L ε * Real.sqrt (μ * L0_inst L)
/-- Dual box half-width `R = 5 c / μ`. -/
def R_inst (L μ ε : ℝ) : ℝ := 5 * c_inst L μ ε / μ
/-- Chain length `T = ⌊L_0 Δ / (48 ε^2)⌋`. -/
def T_inst (L Δ ε : ℝ) : ℕ := Nat.floor (L0_inst L * Δ / (48 * ε ^ 2))

theorem C_const_pos : 0 < C_const := by rw [C_const]; norm_num
theorem L0_inst_pos {L : ℝ} (hL : 0 < L) : 0 < L0_inst L := div_pos hL C_const_pos

/-- Reduced smoothness bound `μ ≤ L_0` when `0 < μ` and `C_const ≤ L / μ`. -/
theorem mu_le_L0_inst {L μ : ℝ} (hμ : 0 < μ) (hκ : C_const ≤ L / μ) : μ ≤ L0_inst L := by
  rw [L0_inst, le_div_iff₀ C_const_pos]; have := (le_div_iff₀ hμ).mp hκ; linarith

theorem lam_inst_pos {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε) : 0 < lam_inst L ε :=
  div_pos (by positivity) (L0_inst_pos hL)

theorem c_inst_pos {L μ ε : ℝ} (hL : 0 < L) (hμ : 0 < μ) (hε : 0 < ε) : 0 < c_inst L μ ε :=
  mul_pos (lam_inst_pos hL hε) (Real.sqrt_pos.mpr (mul_pos hμ (L0_inst_pos hL)))

theorem R_inst_pos {L μ ε : ℝ} (hL : 0 < L) (hμ : 0 < μ) (hε : 0 < ε) : 0 < R_inst L μ ε :=
  div_pos (mul_pos (by norm_num) (c_inst_pos hL hμ hε)) hμ

/-- Key algebraic identity `c^2 / μ = L_0 λ^2`. -/
theorem c_inst_sq_div_mu {L μ ε : ℝ} (hL : 0 < L) (hμ : 0 < μ) :
    c_inst L μ ε ^ 2 / μ = L0_inst L * lam_inst L ε ^ 2 := by
  have hL0 := L0_inst_pos hL; have hμ_ne : μ ≠ 0 := hμ.ne'
  rw [c_inst, mul_pow, Real.sq_sqrt (by positivity)]; field_simp

/-- Ratio identity `c / λ = √(μ L_0)`. -/
theorem c_inst_div_lam_inst {L μ ε : ℝ} (hL : 0 < L) (hε : 0 < ε) :
    c_inst L μ ε / lam_inst L ε = Real.sqrt (μ * L0_inst L) := by
  rw [c_inst]; exact mul_div_cancel_left₀ _ (lam_inst_pos hL hε).ne'

/-- Box-coupling identity `c R / λ^2 = 5 L_0`. -/
theorem c_inst_mul_R_inst_div_lam_inst_sq {L μ ε : ℝ} (hL : 0 < L) (hμ : 0 < μ) (hε : 0 < ε) :
    c_inst L μ ε * R_inst L μ ε / lam_inst L ε ^ 2 = 5 * L0_inst L := by
  have hlam_ne : lam_inst L ε ≠ 0 := (lam_inst_pos hL hε).ne'
  have hsq := c_inst_sq_div_mu (ε := ε) hL hμ; rw [R_inst]
  have h5 : c_inst L μ ε * (5 * c_inst L μ ε / μ) / lam_inst L ε ^ 2 =
      5 * (c_inst L μ ε ^ 2 / μ) / lam_inst L ε ^ 2 := by ring
  rw [h5, hsq]; field_simp

/-- Under `ε^2 ≤ L Δ / (96 C)`, the chain length satisfies `T ≥ 2`. -/
theorem two_le_T_inst {L Δ ε : ℝ} (hε : 0 < ε)
    (hε_dom : ε ^ 2 ≤ L * Δ / (96 * C_const)) : 2 ≤ T_inst L Δ ε := by
  rw [T_inst]; refine Nat.le_floor ?_
  have hmul := (le_div_iff₀ (mul_pos (by norm_num) C_const_pos)).mp hε_dom
  have hC : C_const ≠ 0 := C_const_pos.ne'
  have h96 : 96 * ε ^ 2 ≤ L0_inst L * Δ := by
    rw [L0_inst]
    calc 96 * ε ^ 2 = (ε ^ 2 * (96 * C_const)) / C_const := by field_simp
      _ ≤ L * Δ / C_const := div_le_div_of_nonneg_right hmul C_const_pos.le
      _ = L / C_const * Δ := by ring
  rw [Nat.cast_ofNat, le_div_iff₀ (by positivity)]; linarith

/-- Under `ε^2 ≤ L Δ / (96 C)`, the chain length satisfies `T ≥ 1`. -/
theorem one_le_T_inst {L Δ ε : ℝ} (hε : 0 < ε)
    (hε_dom : ε ^ 2 ≤ L * Δ / (96 * C_const)) : 1 ≤ T_inst L Δ ε :=
  le_trans (by decide) (two_le_T_inst hε hε_dom)

/-- Primal scale product bound `L_0 λ^2 T ≤ Δ / 12`. -/
theorem L0_inst_mul_lam_inst_sq_mul_T_inst_le {L Δ ε : ℝ}
    (hL : 0 < L) (hΔ : 0 < Δ) (hε : 0 < ε) :
    L0_inst L * lam_inst L ε ^ 2 * (T_inst L Δ ε : ℝ) ≤ Δ / 12 := by
  have hL0 := L0_inst_pos hL; have hL0_ne : L0_inst L ≠ 0 := hL0.ne'; have hε_ne : ε ≠ 0 := hε.ne'
  have hT := Nat.floor_le (show 0 ≤ L0_inst L * Δ / (48 * ε ^ 2) by positivity)
  refine (mul_le_mul_of_nonneg_left hT (by positivity)).trans_eq ?_
  rw [lam_inst]; field_simp; ring

end Parameters

/-! ### 2. Dual Box, Coordinate Accessors, Coupling `qVec`, `H_sep`, and `hardProblem` -/

section Definitions

/-- Canonical partition equivalence `Fin (T - 1) ⊕ Fin (T - 1) ≃ Fin (2 * (T - 1))`. -/
def dualEquiv (T : ℕ) : Fin (T - 1) ⊕ Fin (T - 1) ≃ Fin (2 * (T - 1)) :=
  finSumFinEquiv.trans (finCongr (two_mul (T - 1)).symm)

/-- Index of the `y_i^+` coordinate in `Fin (2 * (T - 1))`. -/
def dualPlusIdx (T : ℕ) (i : Fin (T - 1)) : Fin (2 * (T - 1)) := dualEquiv T (Sum.inl i)

/-- Index of the `y_i^-` coordinate in `Fin (2 * (T - 1))`. -/
def dualMinusIdx (T : ℕ) (i : Fin (T - 1)) : Fin (2 * (T - 1)) := dualEquiv T (Sum.inr i)

theorem sum_dual_coords (T : ℕ) (f : Fin (2 * (T - 1)) → ℝ) :
    ∑ j : Fin (2 * (T - 1)), f j =
      ∑ i : Fin (T - 1), (f (dualPlusIdx T i) + f (dualMinusIdx T i)) := by
  rw [← Equiv.sum_comp (dualEquiv T) f, Fintype.sum_sum_type, ← Finset.sum_add_distrib]; rfl

/-- Accessor for the `y_i^+` coordinate of `y ∈ ℝ^{2(T - 1)}`. -/
def dualPlus {T : ℕ} (y : EuclideanSpace ℝ (Fin (2 * (T - 1)))) (i : Fin (T - 1)) : ℝ :=
  y (dualPlusIdx T i)

/-- Accessor for the `y_i^-` coordinate of `y ∈ ℝ^{2(T - 1)}`. -/
def dualMinus {T : ℕ} (y : EuclideanSpace ℝ (Fin (2 * (T - 1)))) (i : Fin (T - 1)) : ℝ :=
  y (dualMinusIdx T i)

/-- Assemble a vector `[yp; ym] ∈ ℝ^{2(T - 1)}` from `yp, ym : Fin (T - 1) → ℝ`. -/
def dualOfCoords {T : ℕ} (yp ym : Fin (T - 1) → ℝ) : EuclideanSpace ℝ (Fin (2 * (T - 1))) :=
  WithLp.toLp 2 fun j ↦ Sum.elim yp ym ((dualEquiv T).symm j)

@[simp] theorem dualPlus_dualOfCoords {T : ℕ} (yp ym : Fin (T - 1) → ℝ) (i : Fin (T - 1)) :
    dualPlus (dualOfCoords yp ym) i = yp i := by simp [dualPlus, dualOfCoords, dualPlusIdx]
@[simp] theorem dualMinus_dualOfCoords {T : ℕ} (yp ym : Fin (T - 1) → ℝ) (i : Fin (T - 1)) :
    dualMinus (dualOfCoords yp ym) i = ym i := by simp [dualMinus, dualOfCoords, dualMinusIdx]
@[simp] theorem dualPlus_zero {T : ℕ} (i : Fin (T - 1)) :
    dualPlus (0 : EuclideanSpace ℝ (Fin (2 * (T - 1)))) i = 0 := rfl
@[simp] theorem dualMinus_zero {T : ℕ} (i : Fin (T - 1)) :
    dualMinus (0 : EuclideanSpace ℝ (Fin (2 * (T - 1)))) i = 0 := rfl
@[simp] theorem dualPlus_add {T : ℕ} (y z : EuclideanSpace ℝ (Fin (2 * (T - 1))))
    (i : Fin (T - 1)) : dualPlus (y + z) i = dualPlus y i + dualPlus z i := rfl
@[simp] theorem dualMinus_add {T : ℕ} (y z : EuclideanSpace ℝ (Fin (2 * (T - 1))))
    (i : Fin (T - 1)) : dualMinus (y + z) i = dualMinus y i + dualMinus z i := rfl
@[simp] theorem dualPlus_sub {T : ℕ} (y z : EuclideanSpace ℝ (Fin (2 * (T - 1))))
    (i : Fin (T - 1)) : dualPlus (y - z) i = dualPlus y i - dualPlus z i := rfl
@[simp] theorem dualMinus_sub {T : ℕ} (y z : EuclideanSpace ℝ (Fin (2 * (T - 1))))
    (i : Fin (T - 1)) : dualMinus (y - z) i = dualMinus y i - dualMinus z i := rfl
@[simp] theorem dualPlus_smul {T : ℕ} (a : ℝ) (y : EuclideanSpace ℝ (Fin (2 * (T - 1))))
    (i : Fin (T - 1)) : dualPlus (a • y) i = a * dualPlus y i := rfl
@[simp] theorem dualMinus_smul {T : ℕ} (a : ℝ) (y : EuclideanSpace ℝ (Fin (2 * (T - 1))))
    (i : Fin (T - 1)) : dualMinus (a • y) i = a * dualMinus y i := rfl

theorem real_norm_sq_dual_eq (T : ℕ) (y : EuclideanSpace ℝ (Fin (2 * (T - 1)))) :
    ‖y‖ ^ 2 = ∑ i : Fin (T - 1), (dualPlus y i ^ 2 + dualMinus y i ^ 2) := by
  rw [EuclideanSpace.real_norm_sq_eq, sum_dual_coords]; rfl

theorem real_inner_dual_eq (T : ℕ) (y z : EuclideanSpace ℝ (Fin (2 * (T - 1)))) :
    ⟪y, z⟫_ℝ =
      ∑ i : Fin (T - 1), (dualPlus y i * dualPlus z i + dualMinus y i * dualMinus z i) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, sum_dual_coords]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [dualPlus, dualMinus, mul_comm]

/-- Bounded symmetric dual box `Y = [-R, R]^{2(T - 1)}` via `BoxProjection.extendedBox`. -/
def dualBox (T : ℕ) (R : ℝ) : Set (EuclideanSpace ℝ (Fin (2 * (T - 1)))) :=
  BoxProjection.extendedBox
    (fun _ : Fin (2 * (T - 1)) ↦ (-R : EReal)) (fun _ : Fin (2 * (T - 1)) ↦ (R : EReal))

theorem mem_dualBox_iff {T : ℕ} {R : ℝ} {y : EuclideanSpace ℝ (Fin (2 * (T - 1)))} :
    y ∈ dualBox T R ↔ ∀ j : Fin (2 * (T - 1)), -R ≤ y j ∧ y j ≤ R := by
  simp [dualBox, BoxProjection.mem_extendedBox_iff, ← EReal.coe_neg]

theorem abs_dualPlus_le_of_mem_dualBox {T : ℕ} {R : ℝ} {y : EuclideanSpace ℝ (Fin (2 * (T - 1)))}
    (hy : y ∈ dualBox T R) (i : Fin (T - 1)) : |dualPlus y i| ≤ R :=
  abs_le.mpr (mem_dualBox_iff.mp hy (dualPlusIdx T i))

theorem abs_dualMinus_le_of_mem_dualBox {T : ℕ} {R : ℝ} {y : EuclideanSpace ℝ (Fin (2 * (T - 1)))}
    (hy : y ∈ dualBox T R) (i : Fin (T - 1)) : |dualMinus y i| ≤ R :=
  abs_le.mpr (mem_dualBox_iff.mp hy (dualMinusIdx T i))

theorem isBoundedBox_dualBox (T : ℕ) {R : ℝ} (hR : 0 ≤ R) : IsBoundedBox (dualBox T R) :=
  isBoundedBox_symmetricCube hR

theorem isAdmissibleDomain_dualBox (T : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    IsAdmissibleDomain (dualBox T R) :=
  (isBoundedBox_dualBox T hR).isAdmissibleDomain

/-- Dual link vector `q(u) = [q^+(u); q^-(u)] ∈ ℝ^{2(T - 1)}`. -/
def qVec (T : ℕ) (u : EuclideanSpace ℝ (Fin T)) : EuclideanSpace ℝ (Fin (2 * (T - 1))) :=
  dualOfCoords
    (fun i : Fin (T - 1) ↦ chainPsi (u ⟨i.1, by omega⟩) - chainBarPhi (u ⟨i.1 + 1, by omega⟩))
    (fun i : Fin (T - 1) ↦ chainPsi (-u ⟨i.1, by omega⟩) + chainBarPhi (-u ⟨i.1 + 1, by omega⟩))

@[simp] theorem dualPlus_qVec (T : ℕ) (u : EuclideanSpace ℝ (Fin T)) (i : Fin (T - 1)) :
    dualPlus (qVec T u) i =
      chainPsi (u ⟨i.1, by omega⟩) - chainBarPhi (u ⟨i.1 + 1, by omega⟩) := by simp [qVec]

@[simp] theorem dualMinus_qVec (T : ℕ) (u : EuclideanSpace ℝ (Fin T)) (i : Fin (T - 1)) :
    dualMinus (qVec T u) i =
      chainPsi (-u ⟨i.1, by omega⟩) + chainBarPhi (-u ⟨i.1 + 1, by omega⟩) := by simp [qVec]

theorem abs_qVec_apply_lt_4_8 (T : ℕ) (u : EuclideanSpace ℝ (Fin T)) (j : Fin (2 * (T - 1))) :
    |qVec T u j| < 4.8 := by
  rw [← (dualEquiv T).apply_symm_apply j]
  cases h : (dualEquiv T).symm j with
  | inl i =>
    change |dualPlus (qVec T u) i| < 4.8; rw [dualPlus_qVec]
    have h1 : |chainPsi (u ⟨i.1, by omega⟩)| < Real.exp 1 := by
      rw [abs_of_nonneg (chainPsi_nonneg _)]; exact chainPsi_lt_exp_one _
    have := abs_sub (chainPsi (u ⟨i.1, by omega⟩)) (chainBarPhi (u ⟨i.1 + 1, by omega⟩))
    linarith [abs_chainBarPhi_lt (u ⟨i.1 + 1, by omega⟩), exp_one_add_chainPhi0_lt]
  | inr i =>
    change |dualMinus (qVec T u) i| < 4.8; rw [dualMinus_qVec]
    have h1 : |chainPsi (-u ⟨i.1, by omega⟩)| < Real.exp 1 := by
      rw [abs_of_nonneg (chainPsi_nonneg _)]; exact chainPsi_lt_exp_one _
    have := abs_add_le (chainPsi (-u ⟨i.1, by omega⟩)) (chainBarPhi (-u ⟨i.1 + 1, by omega⟩))
    linarith [abs_chainBarPhi_lt (-u ⟨i.1 + 1, by omega⟩), exp_one_add_chainPhi0_lt]

/-- Separable link correction `S_i(u)`. -/
def S_link (T : ℕ) (u : EuclideanSpace ℝ (Fin T)) (i : Fin (T - 1)) : ℝ :=
  (1 / 2) * chainPsi (u ⟨i.1, by omega⟩) ^ 2 + (1 / 2) * chainPsi (-u ⟨i.1, by omega⟩) ^ 2 +
    chainPhi0 * (chainPsi (u ⟨i.1, by omega⟩) - chainPsi (-u ⟨i.1, by omega⟩)) +
    chainBarPhi (u ⟨i.1 + 1, by omega⟩) ^ 2

/-- Separable primal potential `H(u) = -φ(u_1) - ∑_{i=1}^{T-1} S_i(u)`. -/
def H_sep (T : ℕ) (u : EuclideanSpace ℝ (Fin T)) : ℝ :=
  if hT : 0 < T then -chainPhi (u ⟨0, hT⟩) - ∑ i : Fin (T - 1), S_link T u i else 0

theorem H_sep_of_pos {T : ℕ} (hT : 0 < T) (u : EuclideanSpace ℝ (Fin T)) :
    H_sep T u = -chainPhi (u ⟨0, hT⟩) - ∑ i : Fin (T - 1), S_link T u i := by simp [H_sep, hT]

/-- Hard-instance minimax objective `f(x, y)`. -/
def hardObj (L μ Δ ε : ℝ)
    (x : EuclideanSpace ℝ (Fin (T_inst L Δ ε)))
    (y : EuclideanSpace ℝ (Fin (2 * (T_inst L Δ ε - 1)))) : ℝ :=
  L0_inst L * lam_inst L ε ^ 2 * H_sep (T_inst L Δ ε) ((lam_inst L ε)⁻¹ • x) +
    c_inst L μ ε * ⟪qVec (T_inst L Δ ε) ((lam_inst L ε)⁻¹ • x), y⟫_ℝ - (μ / 2) * ‖y‖ ^ 2

/-- Hard-instance `MinimaxProblem` on `ℝ^T × [-R, R]^{2(T - 1)}`. -/
def hardProblem (L μ Δ ε : ℝ) : MinimaxProblem (T_inst L Δ ε) (2 * (T_inst L Δ ε - 1)) where
  Y := dualBox (T_inst L Δ ε) (R_inst L μ ε)
  f := hardObj L μ Δ ε

@[simp] theorem hardProblem_Y (L μ Δ ε : ℝ) :
    (hardProblem L μ Δ ε).Y = dualBox (T_inst L Δ ε) (R_inst L μ ε) := rfl

@[simp] theorem hardProblem_f (L μ Δ ε : ℝ) :
    (hardProblem L μ Δ ε).f = hardObj L μ Δ ε := rfl

end Definitions

/-! ### 3. Cancellation Identity, Completed Square, and Dual Maximizer -/

section PrimalReduction

/-- Exact cancellation identity:
`H(u) + (1 / 2) ‖q(u)‖^2 = F_T(u)` for every `T : ℕ` and `u ∈ ℝ^T`. -/
theorem H_sep_add_half_norm_sq_qVec (T : ℕ) (u : EuclideanSpace ℝ (Fin T)) :
    H_sep T u + (1 / 2) * ‖qVec T u‖ ^ 2 = chainF T u := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · have hq0 : qVec 0 u = 0 := by ext j; exact Fin.elim0 j
    rw [hq0]; simp [H_sep]
  · rw [H_sep_of_pos hT, chainF_of_pos hT, real_norm_sq_dual_eq, Finset.mul_sum]
    have hcomb : -chainPhi (u ⟨0, hT⟩) - ∑ i : Fin (T - 1), S_link T u i +
          ∑ i : Fin (T - 1), (1 / 2) * (dualPlus (qVec T u) i ^ 2 + dualMinus (qVec T u) i ^ 2) =
        -chainPhi (u ⟨0, hT⟩) + ∑ i : Fin (T - 1),
          ((1 / 2) * (dualPlus (qVec T u) i ^ 2 + dualMinus (qVec T u) i ^ 2) - S_link T u i) := by
      simp only [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, add_assoc]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hcomb]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dualPlus_qVec, dualMinus_qVec, S_link, chainBarPhi_neg]
    have hp := chainPhi_eq_chainBarPhi_add (u ⟨i.1 + 1, by omega⟩)
    have hm := chainPhi_eq_chainBarPhi_add (-u ⟨i.1 + 1, by omega⟩)
    rw [chainBarPhi_neg] at hm; rw [hp, hm]; ring

/-- Completed-square identity:
`f(x, y) = L_0 λ^2 F_T(x / λ) - (μ / 2) ‖y - (c / μ) q(x / λ)‖^2`. -/
theorem hardObj_eq_completed_square {L μ Δ ε : ℝ} (hL : 0 < L) (hμ : 0 < μ)
    (x : EuclideanSpace ℝ (Fin (T_inst L Δ ε)))
    (y : EuclideanSpace ℝ (Fin (2 * (T_inst L Δ ε - 1)))) :
    hardObj L μ Δ ε x y =
      L0_inst L * lam_inst L ε ^ 2 * chainF (T_inst L Δ ε) ((lam_inst L ε)⁻¹ • x) -
        (μ / 2) *
          ‖y - (c_inst L μ ε / μ) • qVec (T_inst L Δ ε) ((lam_inst L ε)⁻¹ • x)‖ ^ 2 := by
  rw [hardObj]
  set q := qVec (T_inst L Δ ε) ((lam_inst L ε)⁻¹ • x); set yStar := (c_inst L μ ε / μ) • q
  have hnorm : ‖y - yStar‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪y, yStar⟫_ℝ + ‖yStar‖ ^ 2 :=
    norm_sub_sq_real y yStar
  have hinner : ⟪y, yStar⟫_ℝ = (c_inst L μ ε / μ) * ⟪q, y⟫_ℝ := by
    rw [real_inner_comm, real_inner_smul_left]
  have hqnorm : ‖yStar‖ ^ 2 = (c_inst L μ ε / μ) ^ 2 * ‖q‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hcsq := c_inst_sq_div_mu (ε := ε) hL hμ; have hμ_ne : μ ≠ 0 := hμ.ne'
  rw [hnorm, hinner, hqnorm, ← H_sep_add_half_norm_sq_qVec (T_inst L Δ ε) ((lam_inst L ε)⁻¹ • x)]
  have h1 : L0_inst L * lam_inst L ε ^ 2 * H_sep (T_inst L Δ ε) ((lam_inst L ε)⁻¹ • x) +
      c_inst L μ ε * ⟪q, y⟫_ℝ - (μ / 2) * ‖y‖ ^ 2 =
      L0_inst L * lam_inst L ε ^ 2 *
        (H_sep (T_inst L Δ ε) ((lam_inst L ε)⁻¹ • x) + (1 / 2) * ‖q‖ ^ 2) -
      (1 / 2) * (c_inst L μ ε ^ 2 / μ) * ‖q‖ ^ 2 +
      c_inst L μ ε * ⟪q, y⟫_ℝ - (μ / 2) * ‖y‖ ^ 2 := by rw [hcsq]; ring
  rw [h1]; dsimp [q]; field_simp; ring

theorem hardObj_le_chainF {L μ Δ ε : ℝ} (hL : 0 < L) (hμ : 0 < μ)
    (x : EuclideanSpace ℝ (Fin (T_inst L Δ ε)))
    (y : EuclideanSpace ℝ (Fin (2 * (T_inst L Δ ε - 1)))) :
    hardObj L μ Δ ε x y ≤
      L0_inst L * lam_inst L ε ^ 2 * chainF (T_inst L Δ ε) ((lam_inst L ε)⁻¹ • x) := by
  rw [hardObj_eq_completed_square hL hμ]
  have : 0 ≤ (μ / 2) *
      ‖y - (c_inst L μ ε / μ) • qVec (T_inst L Δ ε) ((lam_inst L ε)⁻¹ • x)‖ ^ 2 := by positivity
  linarith

/-- The unconstrained dual maximizer `(c / μ) q(x / λ)` lies in the interior of `dualBox T R`. -/
theorem unconstrained_dualMaximizer_mem_interior {L μ Δ ε : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin (T_inst L Δ ε))) :
    (c_inst L μ ε / μ) • qVec (T_inst L Δ ε) ((lam_inst L ε)⁻¹ • x) ∈
      interior (dualBox (T_inst L Δ ε) (R_inst L μ ε)) := by
  set yStar := (c_inst L μ ε / μ) • qVec (T_inst L Δ ε) ((lam_inst L ε)⁻¹ • x)
  have hcμ : 0 < c_inst L μ ε / μ := div_pos (c_inst_pos hL hμ hε) hμ
  set δ : ℝ := R_inst L μ ε - 4.8 * (c_inst L μ ε / μ)
  have hδ : 0 < δ := by
    dsimp [δ]; rw [R_inst]
    have : 5 * c_inst L μ ε / μ = 5 * (c_inst L μ ε / μ) := by ring
    linarith
  rw [mem_interior_iff_mem_nhds]
  refine Metric.nhds_basis_ball.mem_iff.mpr ⟨δ, hδ, fun y hy ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hy; rw [mem_dualBox_iff]; intro j
  have hcoord_diff : |y j - yStar j| < δ :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (y - yStar) j).trans_lt hy
  have hyStar_j : |yStar j| < 4.8 * (c_inst L μ ε / μ) := by
    change |((c_inst L μ ε / μ) • qVec (T_inst L Δ ε) ((lam_inst L ε)⁻¹ • x)) j| < _
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hcμ]
    nlinarith [abs_qVec_apply_lt_4_8 (T_inst L Δ ε) ((lam_inst L ε)⁻¹ • x) j]
  have htri := abs_add_le (y j - yStar j) (yStar j); rw [sub_add_cancel] at htri
  exact abs_le.mp (by dsimp [δ] at hcoord_diff; linarith)

theorem isMaxOn_hardObj_unconstrained_dualMaximizer {L μ Δ ε : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (x : EuclideanSpace ℝ (Fin (T_inst L Δ ε))) :
    IsMaxOn (hardObj L μ Δ ε x) (dualBox (T_inst L Δ ε) (R_inst L μ ε))
      ((c_inst L μ ε / μ) • qVec (T_inst L Δ ε) ((lam_inst L ε)⁻¹ • x)) := by
  intro y _
  refine (hardObj_le_chainF hL hμ x y).trans_eq ?_
  rw [hardObj_eq_completed_square hL hμ]; simp

end PrimalReduction

/-! ### 4. Explicit Partial Gradients and `C^∞` Regularity -/

section GradientsAndRegularity

/-- Scalar `k`-th partial derivative `h_k(t)` of the separable potential `H_sep T` at `u_k = t`. -/
def hSepDerivCoord (T : ℕ) (k : Fin T) (t : ℝ) : ℝ :=
  (if k.1 = 0 then -deriv chainPhi t else -2 * chainBarPhi t * deriv chainPhi t) +
  (if k.1 + 1 < T then
    -(chainPsi t * deriv chainPsi t - chainPsi (-t) * deriv chainPsi (-t) +
      chainPhi0 * (deriv chainPsi t + deriv chainPsi (-t)))
   else 0)

/-- Explicit gradient vector `h(u) = ∇ H(u)` of the separable primal potential `H_sep T`. -/
def hSepGrad (T : ℕ) (u : EuclideanSpace ℝ (Fin T)) : EuclideanSpace ℝ (Fin T) :=
  WithLp.toLp 2 fun k : Fin T ↦ hSepDerivCoord T k (u k)

@[simp] theorem hSepGrad_apply (T : ℕ) (u : EuclideanSpace ℝ (Fin T)) (k : Fin T) :
    hSepGrad T u k = hSepDerivCoord T k (u k) := rfl

private lemma hasGradientAt_scaledCoord {T : ℕ} (a : ℝ) {g : ℝ → ℝ} {g' : ℝ} (k : Fin T)
    (u : EuclideanSpace ℝ (Fin T)) (hg : HasDerivAt g g' (a * u k)) :
    HasGradientAt (fun v : EuclideanSpace ℝ (Fin T) ↦ g (a * v k))
      (EuclideanSpace.single k (a * g')) u := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let L : EuclideanSpace ℝ (Fin T) →L[ℝ] ℝ :=
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin T)) (EuclideanSpace.single k a)
  have hproj : ∀ v : EuclideanSpace ℝ (Fin T), a * v.ofLp k = L v := fun v ↦ by
    simp [L, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
  have hg' : HasDerivAt g g' (L u) := hproj u ▸ hg
  simp_rw [hproj]; refine (hg'.comp_hasFDerivAt u L.hasFDerivAt).congr_fderiv ?_
  ext v; simp [L, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]; ring

private lemma hasGradientAt_coord {T : ℕ} {g : ℝ → ℝ} {g' : ℝ} (k : Fin T)
    (u : EuclideanSpace ℝ (Fin T)) (hg : HasDerivAt g g' (u k)) :
    HasGradientAt (fun v : EuclideanSpace ℝ (Fin T) ↦ g (v k))
      (EuclideanSpace.single k g') u := by
  simpa using hasGradientAt_scaledCoord 1 k u (by simpa using hg)

private lemma hasGradientAt_negCoord {T : ℕ} {g : ℝ → ℝ} {g' : ℝ} (k : Fin T)
    (u : EuclideanSpace ℝ (Fin T)) (hg : HasDerivAt g g' (-u k)) :
    HasGradientAt (fun v : EuclideanSpace ℝ (Fin T) ↦ g (-v k))
      (EuclideanSpace.single k (-g')) u := by
  simpa using hasGradientAt_scaledCoord (-1) k u (by simpa using hg)

private lemma hasGradientAt_congr_grad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {g g' u : E}
    (hf : HasGradientAt f g u) (hgg' : g = g') : HasGradientAt f g' u :=
  hgg' ▸ hf

private lemma hasGradientAt_add_fn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f₁ f₂ : E → ℝ} {g₁ g₂ u : E}
    (hf₁ : HasGradientAt f₁ g₁ u) (hf₂ : HasGradientAt f₂ g₂ u) :
    HasGradientAt (fun v ↦ f₁ v + f₂ v) (g₁ + g₂) u := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]; exact hf₁.hasFDerivAt.add hf₂.hasFDerivAt

private lemma hasGradientAt_sub_fn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f₁ f₂ : E → ℝ} {g₁ g₂ u : E}
    (hf₁ : HasGradientAt f₁ g₁ u) (hf₂ : HasGradientAt f₂ g₂ u) :
    HasGradientAt (fun v ↦ f₁ v - f₂ v) (g₁ - g₂) u := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sub]; exact hf₁.hasFDerivAt.sub hf₂.hasFDerivAt

private lemma hasGradientAt_const_mul_fn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (c : ℝ) {f : E → ℝ} {g u : E}
    (hf : HasGradientAt f g u) : HasGradientAt (fun v ↦ c * f v) (c • g) u := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]; exact hf.hasFDerivAt.const_mul c

private lemma hasGradientAt_sum_fn {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (s : Finset ι) {f : ι → E → ℝ} {g : ι → E} {u : E}
    (hf : ∀ i ∈ s, HasGradientAt (f i) (g i) u) :
    HasGradientAt (fun v ↦ ∑ i ∈ s, f i v) (∑ i ∈ s, g i) u := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sum]
  exact (HasFDerivAt.sum fun i hi ↦ (hf i hi).hasFDerivAt).congr_of_eventuallyEq
    (Eventually.of_forall fun v ↦ (Finset.sum_apply v s f).symm)

private lemma single_sum_pred (T : ℕ) (a : Fin (T - 1) → ℝ) (k : Fin T) :
    (∑ i : Fin (T - 1), EuclideanSpace.single (⟨i.1, by omega⟩ : Fin T) (a i)) k =
      if hk : k.1 + 1 < T then a ⟨k.1, by omega⟩ else 0 := by
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.single_apply, Fin.ext_iff]
  split_ifs with hkT
  · rw [Finset.sum_eq_single ⟨k.1, by omega⟩]
    · simp
    · intro i _ hne; split_ifs with hi <;> [exact absurd (Fin.ext hi.symm) hne; rfl]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · exact Finset.sum_eq_zero fun i _ ↦ by split_ifs with hi <;> [omega; rfl]

private lemma single_sum_succ (T : ℕ) (b : Fin (T - 1) → ℝ) (k : Fin T) :
    (∑ i : Fin (T - 1), EuclideanSpace.single (⟨i.1 + 1, by omega⟩ : Fin T) (b i)) k =
      if hk : k.1 ≠ 0 then b ⟨k.1 - 1, by omega⟩ else 0 := by
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.single_apply, Fin.ext_iff]
  split_ifs with hk0
  · rw [Finset.sum_eq_single ⟨k.1 - 1, by omega⟩]
    · split_ifs with hk_cond <;> [rfl; (dsimp at hk_cond; omega)]
    · intro i _ hne
      split_ifs with hi <;> [exact absurd (Fin.ext (by dsimp at hi ⊢; omega)) hne; rfl]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · exact Finset.sum_eq_zero fun i _ ↦ by split_ifs with hi <;> [omega; rfl]

private lemma hasDerivAt_S_link_fst (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ (1 / 2) * chainPsi s ^ 2 + (1 / 2) * chainPsi (-s) ^ 2 +
        chainPhi0 * (chainPsi s - chainPsi (-s)))
      (chainPsi t * deriv chainPsi t - chainPsi (-t) * deriv chainPsi (-t) +
        chainPhi0 * (deriv chainPsi t + deriv chainPsi (-t))) t := by
  have hd1 := (differentiable_chainPsi t).hasDerivAt
  have hd2 : HasDerivAt (fun s : ℝ ↦ chainPsi (-s)) (-deriv chainPsi (-t)) t :=
    ((differentiable_chainPsi (-t)).hasDerivAt.comp t (hasDerivAt_neg t)).congr_deriv (by ring)
  exact ((((hd1.pow 2).const_mul (1 / 2 : ℝ)).add ((hd2.pow 2).const_mul (1 / 2 : ℝ))).add
    ((hd1.sub hd2).const_mul chainPhi0)).congr_deriv (by ring)

private lemma hasDerivAt_chainBarPhi_sq (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ chainBarPhi s ^ 2) (2 * chainBarPhi t * deriv chainPhi t) t := by
  have hd : HasDerivAt chainBarPhi (deriv chainPhi t) t := by
    rw [deriv_chainPhi]; exact hasDerivAt_chainBarPhi t
  exact (hd.pow 2).congr_deriv (by ring)

/-- `H_sep T` has explicit gradient `hSepGrad T u` at every `u ∈ ℝ^T`. -/
theorem hasGradientAt_H_sep (T : ℕ) (u : EuclideanSpace ℝ (Fin T)) :
    HasGradientAt (H_sep T) (hSepGrad T u) u := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · have hfun : H_sep 0 = fun _ ↦ (0 : ℝ) := funext fun v ↦ by simp [H_sep]
    rw [hfun, Subsingleton.elim (hSepGrad 0 u) 0]; exact hasGradientAt_const u 0
  · rw [show H_sep T = fun v : EuclideanSpace ℝ (Fin T) ↦
        -chainPhi (v ⟨0, hT⟩) - ∑ i : Fin (T - 1), S_link T v i from funext (H_sep_of_pos hT)]
    let a : Fin (T - 1) → ℝ := fun i ↦
      chainPsi (u ⟨i.1, by omega⟩) * deriv chainPsi (u ⟨i.1, by omega⟩) -
        chainPsi (-u ⟨i.1, by omega⟩) * deriv chainPsi (-u ⟨i.1, by omega⟩) +
        chainPhi0 * (deriv chainPsi (u ⟨i.1, by omega⟩) + deriv chainPsi (-u ⟨i.1, by omega⟩))
    let b : Fin (T - 1) → ℝ := fun i ↦
      2 * chainBarPhi (u ⟨i.1 + 1, by omega⟩) * deriv chainPhi (u ⟨i.1 + 1, by omega⟩)
    have hraw := hasGradientAt_sub_fn
      (hasGradientAt_sub_fn (hasGradientAt_const u 0)
        (hasGradientAt_coord ⟨0, hT⟩ u (differentiable_chainPhi _).hasDerivAt))
      (hasGradientAt_sum_fn (Finset.univ : Finset (Fin (T - 1))) fun i _ ↦
        hasGradientAt_add_fn (hasGradientAt_coord ⟨i.1, by omega⟩ u (hasDerivAt_S_link_fst _))
          (hasGradientAt_coord ⟨i.1 + 1, by omega⟩ u (hasDerivAt_chainBarPhi_sq _)))
    refine hasGradientAt_congr_grad
      (hraw.congr_of_eventuallyEq (Eventually.of_forall fun v ↦ by simp [S_link, one_div])) ?_
    ext k
    rw [PiLp.sub_apply, PiLp.sub_apply, PiLp.zero_apply, zero_sub, Finset.sum_add_distrib,
      PiLp.add_apply, single_sum_pred T a k, single_sum_succ T b k, hSepGrad_apply,
      hSepDerivCoord, PiLp.single_apply]
    by_cases hk0 : k.1 = 0
    · have hk_eq : k = ⟨0, hT⟩ := Fin.ext hk0
      subst hk_eq
      by_cases hkT : (0 : ℕ) + 1 < T
      · simp only [a, hkT, ne_eq, not_true_eq_false, ↓reduceDIte, ↓reduceIte, add_zero]; ring
      · simp only [hkT, ne_eq, not_true_eq_false, ↓reduceDIte, ↓reduceIte, sub_zero, add_zero]
    · have hk_ne : k ≠ ⟨0, hT⟩ := fun h ↦ hk0 (congrArg Fin.val h)
      have hk_succ : (⟨k.1 - 1 + 1, by omega⟩ : Fin T) = k := Fin.ext (by dsimp; omega)
      have hk_val : (⟨k.1, by omega⟩ : Fin T) = k := Fin.ext rfl
      by_cases hkT : k.1 + 1 < T <;>
        simp only [a, b, hk0, hk_ne, hkT, hk_succ, hk_val, ne_eq, not_false_eq_true,
          ↓reduceDIte, ↓reduceIte, add_zero, zero_add] <;> ring

/-- Scalar `k`-th partial derivative of `u ↦ ⟪qVec T u, y⟫_ℝ` evaluated at `u_k = t`. -/
def qInnerDerivCoord (T : ℕ) (y : EuclideanSpace ℝ (Fin (2 * (T - 1))))
    (k : Fin T) (t : ℝ) : ℝ :=
  (if hkT : k.1 + 1 < T then
    dualPlus y ⟨k.1, by omega⟩ * deriv chainPsi t -
      dualMinus y ⟨k.1, by omega⟩ * deriv chainPsi (-t)
   else 0) +
  (if hk0 : k.1 ≠ 0 then
    -dualPlus y ⟨k.1 - 1, by omega⟩ * deriv chainPhi t -
      dualMinus y ⟨k.1 - 1, by omega⟩ * deriv chainPhi (-t)
   else 0)

/-- Explicit primal partial gradient vector `∇_x f(x, y)`. -/
def hardObjGradX (L μ Δ ε : ℝ)
    (x : EuclideanSpace ℝ (Fin (T_inst L Δ ε)))
    (y : EuclideanSpace ℝ (Fin (2 * (T_inst L Δ ε - 1)))) :
    EuclideanSpace ℝ (Fin (T_inst L Δ ε)) :=
  WithLp.toLp 2 fun k : Fin (T_inst L Δ ε) ↦
    L0_inst L * lam_inst L ε *
      hSepDerivCoord (T_inst L Δ ε) k (((lam_inst L ε)⁻¹ • x) k) +
      (c_inst L μ ε / lam_inst L ε) *
        qInnerDerivCoord (T_inst L Δ ε) y k (((lam_inst L ε)⁻¹ • x) k)

@[simp] theorem hardObjGradX_apply (L μ Δ ε : ℝ)
    (x : EuclideanSpace ℝ (Fin (T_inst L Δ ε)))
    (y : EuclideanSpace ℝ (Fin (2 * (T_inst L Δ ε - 1))))
    (k : Fin (T_inst L Δ ε)) :
    hardObjGradX L μ Δ ε x y k =
      L0_inst L * lam_inst L ε *
        hSepDerivCoord (T_inst L Δ ε) k (((lam_inst L ε)⁻¹ • x) k) +
        (c_inst L μ ε / lam_inst L ε) *
          qInnerDerivCoord (T_inst L Δ ε) y k (((lam_inst L ε)⁻¹ • x) k) := rfl

private lemma hasGradientAt_qVec_inner (T : ℕ) (u : EuclideanSpace ℝ (Fin T))
    (y : EuclideanSpace ℝ (Fin (2 * (T - 1)))) :
    HasGradientAt (fun v : EuclideanSpace ℝ (Fin T) ↦ ⟪qVec T v, y⟫_ℝ)
      (WithLp.toLp 2 fun k : Fin T ↦ qInnerDerivCoord T y k (u k)) u := by
  have heq : (fun v : EuclideanSpace ℝ (Fin T) ↦ ⟪qVec T v, y⟫_ℝ) =
      fun v : EuclideanSpace ℝ (Fin T) ↦ ∑ i : Fin (T - 1),
        ((dualPlus y i * chainPsi (v ⟨i.1, by omega⟩) -
            dualPlus y i * chainBarPhi (v ⟨i.1 + 1, by omega⟩)) +
         (dualMinus y i * chainPsi (-v ⟨i.1, by omega⟩) +
            dualMinus y i * chainBarPhi (-v ⟨i.1 + 1, by omega⟩))) := by
    funext v; rw [real_inner_dual_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [dualPlus_qVec, dualMinus_qVec]; ring
  rw [heq]
  let a : Fin (T - 1) → ℝ := fun i ↦
    dualPlus y i * deriv chainPsi (u ⟨i.1, by omega⟩) -
      dualMinus y i * deriv chainPsi (-u ⟨i.1, by omega⟩)
  let b : Fin (T - 1) → ℝ := fun i ↦
    -dualPlus y i * deriv chainPhi (u ⟨i.1 + 1, by omega⟩) -
      dualMinus y i * deriv chainPhi (-u ⟨i.1 + 1, by omega⟩)
  have hraw := hasGradientAt_sum_fn (Finset.univ : Finset (Fin (T - 1))) fun i _ ↦ by
    have hphi1 : HasDerivAt chainBarPhi (deriv chainPhi (u ⟨i.1 + 1, by omega⟩))
        (u ⟨i.1 + 1, by omega⟩) := by rw [deriv_chainPhi]; exact hasDerivAt_chainBarPhi _
    have hphi2 : HasDerivAt chainBarPhi (deriv chainPhi (-u ⟨i.1 + 1, by omega⟩))
        (-u ⟨i.1 + 1, by omega⟩) := by rw [deriv_chainPhi]; exact hasDerivAt_chainBarPhi _
    have hg := hasGradientAt_add_fn
      (hasGradientAt_sub_fn
        (hasGradientAt_const_mul_fn (dualPlus y i)
          (hasGradientAt_coord ⟨i.1, by omega⟩ u (differentiable_chainPsi _).hasDerivAt))
        (hasGradientAt_const_mul_fn (dualPlus y i)
          (hasGradientAt_coord ⟨i.1 + 1, by omega⟩ u hphi1)))
      (hasGradientAt_add_fn
        (hasGradientAt_const_mul_fn (dualMinus y i)
          (hasGradientAt_negCoord ⟨i.1, by omega⟩ u (differentiable_chainPsi _).hasDerivAt))
        (hasGradientAt_const_mul_fn (dualMinus y i)
          (hasGradientAt_negCoord ⟨i.1 + 1, by omega⟩ u hphi2)))
    refine hasGradientAt_congr_grad
      (g' := EuclideanSpace.single (⟨i.1, by omega⟩ : Fin T) (a i) +
        EuclideanSpace.single (⟨i.1 + 1, by omega⟩ : Fin T) (b i)) hg ?_
    ext k
    simp only [a, b, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.single_apply]
    split_ifs <;> ring
  refine hasGradientAt_congr_grad hraw ?_; ext k
  rw [Finset.sum_add_distrib, PiLp.add_apply, single_sum_pred T a k, single_sum_succ T b k]
  by_cases hk0 : k.1 = 0
  · have hk_pos : 0 < T := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 k)
    have hk_eq : k = ⟨0, hk_pos⟩ := Fin.ext hk0
    subst hk_eq; simp [a, qInnerDerivCoord]
  · have hk_succ : (⟨k.1 - 1 + 1, by omega⟩ : Fin T) = k := Fin.ext (by dsimp; omega)
    simp [a, b, qInnerDerivCoord, hk0, hk_succ]

private lemma hasGradientAt_comp_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (a : ℝ) {f : E → ℝ} {g : E → E} (hf : ∀ u, HasGradientAt f (g u) u)
    (x : E) : HasGradientAt (fun w ↦ f (a • w)) (a • g (a • x)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hlin : HasFDerivAt (fun w : E ↦ a • w) (a • ContinuousLinearMap.id ℝ E) x :=
    (ContinuousLinearMap.id ℝ E).hasFDerivAt.const_smul a
  refine ((hasGradientAt_iff_hasFDerivAt.mp (hf (a • x))).comp x hlin).congr_fderiv ?_
  ext v; simp

/-- `w ↦ hardObj L μ Δ ε w y` has gradient `hardObjGradX L μ Δ ε x y` at `x`. -/
theorem hasGradientAt_hardObj_fst {L μ Δ ε : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin (T_inst L Δ ε)))
    (y : EuclideanSpace ℝ (Fin (2 * (T_inst L Δ ε - 1)))) :
    HasGradientAt (fun w ↦ hardObj L μ Δ ε w y) (hardObjGradX L μ Δ ε x y) x := by
  have hlam_ne : lam_inst L ε ≠ 0 := (lam_inst_pos hL hε).ne'
  have h3 := hasGradientAt_sub_fn
    (hasGradientAt_add_fn
      (hasGradientAt_const_mul_fn (L0_inst L * lam_inst L ε ^ 2)
        (hasGradientAt_comp_smul (lam_inst L ε)⁻¹ (hasGradientAt_H_sep (T_inst L Δ ε)) x))
      (hasGradientAt_const_mul_fn (c_inst L μ ε)
        (hasGradientAt_comp_smul (lam_inst L ε)⁻¹
          (fun u ↦ hasGradientAt_qVec_inner (T_inst L Δ ε) u y) x)))
    (hasGradientAt_const x ((μ / 2) * ‖y‖ ^ 2))
  refine hasGradientAt_congr_grad h3 ?_; ext k
  simp only [hardObjGradX_apply, hSepGrad_apply, sub_zero, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  field_simp

/-- Explicit primal partial gradient identity:
`gradX (hardObj L μ Δ ε) x y = hardObjGradX L μ Δ ε x y`. -/
theorem gradX_hardObj {L μ Δ ε : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin (T_inst L Δ ε)))
    (y : EuclideanSpace ℝ (Fin (2 * (T_inst L Δ ε - 1)))) :
    gradX (hardObj L μ Δ ε) x y = hardObjGradX L μ Δ ε x y :=
  (hasGradientAt_hardObj_fst hL hε x y).gradient

theorem gradX_hardObj_apply {L μ Δ ε : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin (T_inst L Δ ε)))
    (y : EuclideanSpace ℝ (Fin (2 * (T_inst L Δ ε - 1))))
    (k : Fin (T_inst L Δ ε)) :
    gradX (hardObj L μ Δ ε) x y k = hardObjGradX L μ Δ ε x y k := by
  rw [gradX_hardObj hL hε]

/-- `y' ↦ hardObj L μ Δ ε x y'` has gradient `c • q(x / λ) - μ • y` at `y`. -/
theorem hasGradientAt_hardObj_snd (L μ Δ ε : ℝ)
    (x : EuclideanSpace ℝ (Fin (T_inst L Δ ε)))
    (y : EuclideanSpace ℝ (Fin (2 * (T_inst L Δ ε - 1)))) :
    HasGradientAt (hardObj L μ Δ ε x)
      (c_inst L μ ε • qVec (T_inst L Δ ε) ((lam_inst L ε)⁻¹ • x) - μ • y) y := by
  set q := qVec (T_inst L Δ ε) ((lam_inst L ε)⁻¹ • x)
  have hlin : HasGradientAt (fun w ↦ c_inst L μ ε * ⟪q, w⟫_ℝ) (c_inst L μ ε • q) y := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine ((innerSL ℝ q).hasFDerivAt.const_mul (c_inst L μ ε)).congr_fderiv ?_
    ext v; simp
  have hquad : HasGradientAt (fun w ↦ (μ / 2) * ‖w‖ ^ 2) (μ • y) y := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hsq : HasFDerivAt
        (fun w : EuclideanSpace ℝ (Fin (2 * (T_inst L Δ ε - 1))) ↦ ⟪w, w⟫_ℝ)
        ((2 : ℝ) • innerSL ℝ y) y := by
      rw [hasFDerivAt_iff_tendsto]
      refine squeeze_zero_norm' (Eventually.of_forall fun w ↦ ?_) (tendsto_norm_sub_self y)
      have hid : ⟪w, w⟫_ℝ - ⟪y, y⟫_ℝ - ((2 : ℝ) • innerSL ℝ y) (w - y) = ⟪w - y, w - y⟫_ℝ := by
        simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
          smul_eq_mul, inner_sub_left, inner_sub_right, real_inner_comm y w]
        ring
      rw [hid, real_inner_self_eq_norm_sq, Real.norm_eq_abs, Real.norm_eq_abs, abs_sq,
        abs_mul, abs_inv, abs_norm, abs_of_nonneg (sq_nonneg _), sq]
      by_cases hw : ‖w - y‖ = 0
      · simp [hw]
      · rw [← mul_assoc, inv_mul_cancel₀ hw, one_mul]
    have hnormSq :
        (fun w : EuclideanSpace ℝ (Fin (2 * (T_inst L Δ ε - 1))) ↦ (μ / 2) * ‖w‖ ^ 2) =
        fun w ↦ (μ / 2) * ⟪w, w⟫_ℝ := funext fun w ↦ by rw [real_inner_self_eq_norm_sq]
    rw [hnormSq]; refine (hsq.const_mul (μ / 2)).congr_fderiv ?_
    ext v; simp; ring
  have htot := hasGradientAt_sub_fn
    (hasGradientAt_add_fn
      (hasGradientAt_const y
        (L0_inst L * lam_inst L ε ^ 2 * H_sep (T_inst L Δ ε) ((lam_inst L ε)⁻¹ • x))) hlin)
    hquad
  change HasGradientAt
    (fun v ↦ L0_inst L * lam_inst L ε ^ 2 * H_sep (T_inst L Δ ε) ((lam_inst L ε)⁻¹ • x) +
      c_inst L μ ε * ⟪q, v⟫_ℝ - (μ / 2) * ‖v‖ ^ 2)
    (c_inst L μ ε • q - μ • y) y
  simpa only [zero_add] using htot

/-- Explicit dual partial gradient identity:
`gradY (hardObj L μ Δ ε) x y = c • q(x / λ) - μ • y`. -/
theorem gradY_hardObj (L μ Δ ε : ℝ)
    (x : EuclideanSpace ℝ (Fin (T_inst L Δ ε)))
    (y : EuclideanSpace ℝ (Fin (2 * (T_inst L Δ ε - 1)))) :
    gradY (hardObj L μ Δ ε) x y =
      c_inst L μ ε • qVec (T_inst L Δ ε) ((lam_inst L ε)⁻¹ • x) - μ • y :=
  (hasGradientAt_hardObj_snd L μ Δ ε x y).gradient

theorem dualPlus_gradY_hardObj (L μ Δ ε : ℝ)
    (x : EuclideanSpace ℝ (Fin (T_inst L Δ ε)))
    (y : EuclideanSpace ℝ (Fin (2 * (T_inst L Δ ε - 1))))
    (i : Fin (T_inst L Δ ε - 1)) :
    dualPlus (gradY (hardObj L μ Δ ε) x y) i =
      c_inst L μ ε * (chainPsi (((lam_inst L ε)⁻¹ • x) ⟨i.1, by omega⟩) -
        chainBarPhi (((lam_inst L ε)⁻¹ • x) ⟨i.1 + 1, by omega⟩)) - μ * dualPlus y i := by
  rw [gradY_hardObj]; simp

theorem dualMinus_gradY_hardObj (L μ Δ ε : ℝ)
    (x : EuclideanSpace ℝ (Fin (T_inst L Δ ε)))
    (y : EuclideanSpace ℝ (Fin (2 * (T_inst L Δ ε - 1))))
    (i : Fin (T_inst L Δ ε - 1)) :
    dualMinus (gradY (hardObj L μ Δ ε) x y) i =
      c_inst L μ ε * (chainPsi (-((lam_inst L ε)⁻¹ • x) ⟨i.1, by omega⟩) +
        chainBarPhi (-((lam_inst L ε)⁻¹ • x) ⟨i.1 + 1, by omega⟩)) - μ * dualMinus y i := by
  rw [gradY_hardObj]; simp

/-- `Function.uncurry (hardObj L μ Δ ε)` is `C^∞` on the ambient space. -/
theorem contDiff_uncurry_hardObj (L μ Δ ε : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (hardObj L μ Δ ε)) := by
  set T := T_inst L Δ ε; set lam := lam_inst L ε
  let P := EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin (2 * (T - 1)))
  have hu (k : Fin T) : ContDiff ℝ ∞ (fun p : P ↦ lam⁻¹ * p.1 k) :=
    contDiff_const.mul ((PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin T ↦ ℝ) k).contDiff.comp
      contDiff_fst)
  have hy (j : Fin (2 * (T - 1))) : ContDiff ℝ ∞ (fun p : P ↦ p.2 j) :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin (2 * (T - 1)) ↦ ℝ) j).contDiff.comp
      contDiff_snd
  have hS (i : Fin (T - 1)) : ContDiff ℝ ∞ (fun p : P ↦ S_link T (lam⁻¹ • p.1) i) := by
    have hfun : (fun p : P ↦ S_link T (lam⁻¹ • p.1) i) =
        fun p ↦ (1 / 2) * chainPsi (lam⁻¹ * p.1 ⟨i.1, by omega⟩) ^ 2 +
          (1 / 2) * chainPsi (-(lam⁻¹ * p.1 ⟨i.1, by omega⟩)) ^ 2 +
          chainPhi0 * (chainPsi (lam⁻¹ * p.1 ⟨i.1, by omega⟩) -
            chainPsi (-(lam⁻¹ * p.1 ⟨i.1, by omega⟩))) +
          chainBarPhi (lam⁻¹ * p.1 ⟨i.1 + 1, by omega⟩) ^ 2 := by ext p; simp [S_link]
    rw [hfun]
    exact (((contDiff_const.mul ((contDiff_chainPsi.comp (hu _)).pow 2)).add
      (contDiff_const.mul ((contDiff_chainPsi.comp (hu _).neg).pow 2))).add
      (contDiff_const.mul ((contDiff_chainPsi.comp (hu _)).sub
        (contDiff_chainPsi.comp (hu _).neg)))).add ((contDiff_chainBarPhi.comp (hu _)).pow 2)
  have hH : ContDiff ℝ ∞ (fun p : P ↦ H_sep T (lam⁻¹ • p.1)) := by
    rcases Nat.eq_zero_or_pos T with hT0 | hT
    · have : (fun p : P ↦ H_sep T (lam⁻¹ • p.1)) = fun _ ↦ (0 : ℝ) := by
        ext p; simp [H_sep, hT0]
      rw [this]; exact contDiff_const
    · have : (fun p : P ↦ H_sep T (lam⁻¹ • p.1)) = fun p ↦
          -chainPhi (lam⁻¹ * p.1 ⟨0, hT⟩) - ∑ i : Fin (T - 1), S_link T (lam⁻¹ • p.1) i := by
        ext p; simp [H_sep_of_pos hT]
      rw [this]; exact (contDiff_chainPhi.comp (hu _)).neg.sub (ContDiff.sum fun i _ ↦ hS i)
  have hq : ContDiff ℝ ∞ (fun p : P ↦ ⟪qVec T (lam⁻¹ • p.1), p.2⟫_ℝ) := by
    have : (fun p : P ↦ ⟪qVec T (lam⁻¹ • p.1), p.2⟫_ℝ) =
        fun p ↦ ∑ i : Fin (T - 1),
          ((chainPsi (lam⁻¹ * p.1 ⟨i.1, by omega⟩) -
              chainBarPhi (lam⁻¹ * p.1 ⟨i.1 + 1, by omega⟩)) * p.2 (dualPlusIdx T i) +
           (chainPsi (-(lam⁻¹ * p.1 ⟨i.1, by omega⟩)) +
              chainBarPhi (-(lam⁻¹ * p.1 ⟨i.1 + 1, by omega⟩))) * p.2 (dualMinusIdx T i)) := by
      ext p; rw [real_inner_dual_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [dualPlus_qVec, dualMinus_qVec, PiLp.smul_apply, smul_eq_mul, chainBarPhi_neg]
      rfl
    rw [this]
    exact ContDiff.sum fun i _ ↦
      (((contDiff_chainPsi.comp (hu _)).sub (contDiff_chainBarPhi.comp (hu _))).mul (hy _)).add
      (((contDiff_chainPsi.comp (hu _).neg).add (contDiff_chainBarPhi.comp (hu _).neg)).mul (hy _))
  have hnorm : ContDiff ℝ ∞ (fun p : P ↦ ‖p.2‖ ^ 2) := by
    simp_rw [EuclideanSpace.real_norm_sq_eq]; exact ContDiff.sum fun j _ ↦ (hy j).pow 2
  change ContDiff ℝ ∞ fun p : P ↦ L0_inst L * lam ^ 2 * H_sep T (lam⁻¹ • p.1) +
    c_inst L μ ε * ⟪qVec T (lam⁻¹ • p.1), p.2⟫_ℝ - (μ / 2) * ‖p.2‖ ^ 2
  exact ((contDiff_const.mul hH).add (contDiff_const.mul hq)).sub (contDiff_const.mul hnorm)

theorem isJointlyC2On_hardObj (L μ Δ ε : ℝ) :
    IsJointlyC2On (hardObj L μ Δ ε) (dualBox (T_inst L Δ ε) (R_inst L μ ε)) :=
  ⟨Set.univ, isOpen_univ, Set.subset_univ _,
    contDiffOn_univ.mpr ((contDiff_uncurry_hardObj L μ Δ ε).of_le (by simp))⟩

end GradientsAndRegularity

/-! ### 5. Cross Derivative Bound, Joint Smoothness, and Strong Concavity -/

section SmoothnessAndConcavity

/-- Continuous linear map realizing the cross second derivative `∇²_{xy} f(x, y)`. -/
def hardObjCrossCLM (L μ Δ ε : ℝ) (x : EuclideanSpace ℝ (Fin (T_inst L Δ ε))) :
    EuclideanSpace ℝ (Fin (2 * (T_inst L Δ ε - 1))) →L[ℝ]
      EuclideanSpace ℝ (Fin (T_inst L Δ ε)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun k : Fin (T_inst L Δ ε) ↦
        (c_inst L μ ε / lam_inst L ε) *
          qInnerDerivCoord (T_inst L Δ ε) v k (((lam_inst L ε)⁻¹ • x) k)
      map_add' := fun v w ↦ by
        ext k; simp only [qInnerDerivCoord, PiLp.add_apply, dualPlus_add, dualMinus_add]
        split_ifs <;> ring
      map_smul' := fun a v ↦ by
        ext k; simp only [qInnerDerivCoord, PiLp.smul_apply, dualPlus_smul, dualMinus_smul,
          RingHom.id_apply, smul_eq_mul]
        split_ifs <;> ring }

theorem crossSecondDeriv_hardObj_eq {L μ Δ ε : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin (T_inst L Δ ε)))
    (y : EuclideanSpace ℝ (Fin (2 * (T_inst L Δ ε - 1)))) :
    crossSecondDeriv (hardObj L μ Δ ε) x y = hardObjCrossCLM L μ Δ ε x := by
  rw [crossSecondDeriv_def]
  have heq : (fun y' ↦ gradX (hardObj L μ Δ ε) x y') =
      fun y' ↦ hardObjCrossCLM L μ Δ ε x y' + hardObjGradX L μ Δ ε x 0 := by
    funext y'; rw [gradX_hardObj hL hε]; ext k
    simp only [hardObjGradX_apply, hardObjCrossCLM, qInnerDerivCoord,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, PiLp.add_apply,
      dualPlus_zero, dualMinus_zero, zero_mul, neg_zero, sub_self]
    split_ifs <;> ring
  rw [heq]
  exact ((hardObjCrossCLM L μ Δ ε x).hasFDerivAt.add_const (hardObjGradX L μ Δ ε x 0)).fderiv

private lemma deriv_chainPhi_lt_1_65 (t : ℝ) : deriv chainPhi t < 1.65 := by
  refine (deriv_chainPhi_le t).trans_lt ?_
  rw [Real.sqrt_lt' (by norm_num)]; linarith [Real.exp_one_lt_d9]

private lemma weighted_four_sq_le {w₁ w₂ w₃ w₄ z₁ z₂ z₃ z₄ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (hw₄ : 0 ≤ w₄) :
    (w₁ * z₁ + w₂ * z₂ + w₃ * z₃ + w₄ * z₄) ^ 2 ≤
      (w₁ + w₂ + w₃ + w₄) * (w₁ * z₁ ^ 2 + w₂ * z₂ ^ 2 + w₃ * z₃ ^ 2 + w₄ * z₄ ^ 2) := by
  have : 0 ≤ w₁ * w₂ * (z₁ - z₂) ^ 2 := by positivity
  have : 0 ≤ w₁ * w₃ * (z₁ - z₃) ^ 2 := by positivity
  have : 0 ≤ w₁ * w₄ * (z₁ - z₄) ^ 2 := by positivity
  have : 0 ≤ w₂ * w₃ * (z₂ - z₃) ^ 2 := by positivity
  have : 0 ≤ w₂ * w₄ * (z₂ - z₄) ^ 2 := by positivity
  have : 0 ≤ w₃ * w₄ * (z₃ - z₄) ^ 2 := by positivity
  linarith

private lemma sum_fin_pred_eq_sum_fin_sub_one :
    ∀ (T : ℕ) (g : Fin (T - 1) → ℝ),
      ∑ k : Fin T, (if hk : k.1 + 1 < T then g ⟨k.1, by omega⟩ else 0) =
        ∑ i : Fin (T - 1), g i
  | 0, _ => by simp
  | n + 1, g => by rw [Fin.sum_univ_castSucc]; simp

private lemma sum_fin_succ_eq_sum_fin_sub_one :
    ∀ (T : ℕ) (g : Fin (T - 1) → ℝ),
      ∑ k : Fin T, (if hk : k.1 ≠ 0 then g ⟨k.1 - 1, by omega⟩ else 0) =
        ∑ i : Fin (T - 1), g i
  | 0, _ => by simp
  | n + 1, g => by rw [Fin.sum_univ_succ]; simp

private lemma opNorm_hardObjCrossCLM_le {L μ Δ ε : ℝ} (hL : 0 < L) (hμ : 0 < μ) (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin (T_inst L Δ ε))) :
    ‖hardObjCrossCLM L μ Δ ε x‖ ≤ 8.8 * Real.sqrt (μ * L0_inst L) := by
  have hL0 := L0_inst_pos hL; have hratio := c_inst_div_lam_inst (μ := μ) hL hε
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hsq : ‖hardObjCrossCLM L μ Δ ε x v‖ ^ 2 ≤ (8.8 * Real.sqrt (μ * L0_inst L) * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq (hardObjCrossCLM L μ Δ ε x v)]
    let u := (lam_inst L ε)⁻¹ • x
    let w1 : Fin (T_inst L Δ ε) → ℝ :=
      fun k ↦ if k.1 + 1 < T_inst L Δ ε then deriv chainPsi (u k) else 0
    let w2 : Fin (T_inst L Δ ε) → ℝ :=
      fun k ↦ if k.1 + 1 < T_inst L Δ ε then deriv chainPsi (-u k) else 0
    let w3 : Fin (T_inst L Δ ε) → ℝ :=
      fun k ↦ if k.1 ≠ 0 then deriv chainPhi (u k) else 0
    let w4 : Fin (T_inst L Δ ε) → ℝ :=
      fun k ↦ if k.1 ≠ 0 then deriv chainPhi (-u k) else 0
    let z1 : Fin (T_inst L Δ ε) → ℝ :=
      fun k ↦ if hk : k.1 + 1 < T_inst L Δ ε then dualPlus v ⟨k.1, by omega⟩ else 0
    let z2 : Fin (T_inst L Δ ε) → ℝ :=
      fun k ↦ if hk : k.1 + 1 < T_inst L Δ ε then -dualMinus v ⟨k.1, by omega⟩ else 0
    let z3 : Fin (T_inst L Δ ε) → ℝ :=
      fun k ↦ if hk : k.1 ≠ 0 then -dualPlus v ⟨k.1 - 1, by omega⟩ else 0
    let z4 : Fin (T_inst L Δ ε) → ℝ :=
      fun k ↦ if hk : k.1 ≠ 0 then -dualMinus v ⟨k.1 - 1, by omega⟩ else 0
    have hw_nn : ∀ k, 0 ≤ w1 k ∧ 0 ≤ w2 k ∧ 0 ≤ w3 k ∧ 0 ≤ w4 k := fun k ↦
      ⟨by by_cases hk : k.1 + 1 < T_inst L Δ ε <;> simp [w1, hk, deriv_chainPsi_nonneg],
       by by_cases hk : k.1 + 1 < T_inst L Δ ε <;> simp [w2, hk, deriv_chainPsi_nonneg],
       by by_cases hk : k.1 = 0
          · simp only [w3, hk, ne_eq, not_true_eq_false, ↓reduceIte, le_rfl]
          · simp only [w3, hk, ne_eq, not_false_eq_true, ↓reduceIte]
            exact (deriv_chainPhi_pos _).le,
       by by_cases hk : k.1 = 0
          · simp only [w4, hk, ne_eq, not_true_eq_false, ↓reduceIte, le_rfl]
          · simp only [w4, hk, ne_eq, not_false_eq_true, ↓reduceIte]
            exact (deriv_chainPhi_pos _).le⟩
    have hw_sum : ∀ k, w1 k + w2 k + w3 k + w4 k ≤ 12.3 := fun k ↦ by
      have h1 : w1 k ≤ 4.46 := by
        by_cases hk : k.1 + 1 < T_inst L Δ ε
        · simp [w1, hk, (deriv_chainPsi_lt _).le]
        · simp [w1, hk]; norm_num
      have h2 : w2 k ≤ 4.46 := by
        by_cases hk : k.1 + 1 < T_inst L Δ ε
        · simp [w2, hk, (deriv_chainPsi_lt _).le]
        · simp [w2, hk]; norm_num
      have h3 : w3 k ≤ 1.65 := by
        by_cases hk : k.1 = 0
        · simp only [w3, hk, ne_eq, not_true_eq_false, ↓reduceIte]; norm_num
        · simp only [w3, hk, ne_eq, not_false_eq_true, ↓reduceIte]
          exact (deriv_chainPhi_lt_1_65 _).le
      have h4 : w4 k ≤ 1.65 := by
        by_cases hk : k.1 = 0
        · simp only [w4, hk, ne_eq, not_true_eq_false, ↓reduceIte]; norm_num
        · simp only [w4, hk, ne_eq, not_false_eq_true, ↓reduceIte]
          exact (deriv_chainPhi_lt_1_65 _).le
      linarith
    have hrow : ∀ k : Fin (T_inst L Δ ε),
        (hardObjCrossCLM L μ Δ ε x v k) ^ 2 ≤ (c_inst L μ ε / lam_inst L ε) ^ 2 * 12.3 *
          (w1 k * z1 k ^ 2 + w2 k * z2 k ^ 2 + w3 k * z3 k ^ 2 + w4 k * z4 k ^ 2) := fun k ↦ by
      have hlin_k : hardObjCrossCLM L μ Δ ε x v k = (c_inst L μ ε / lam_inst L ε) *
          (w1 k * z1 k + w2 k * z2 k + w3 k * z3 k + w4 k * z4 k) := by
        simp only [hardObjCrossCLM, qInnerDerivCoord, LinearMap.coe_toContinuousLinearMap',
          LinearMap.coe_mk, AddHom.coe_mk, w1, w2, w3, w4, z1, z2, z3, z4]
        congr 1; split_ifs <;> ring
      rw [hlin_k, mul_pow]; obtain ⟨hw1, hw2, hw3, hw4⟩ := hw_nn k
      have := (weighted_four_sq_le (z₁ := z1 k) (z₂ := z2 k) (z₃ := z3 k) (z₄ := z4 k)
        hw1 hw2 hw3 hw4).trans (mul_le_mul_of_nonneg_right (hw_sum k) (by positivity))
      nlinarith [sq_nonneg (c_inst L μ ε / lam_inst L ε)]
    have hpred_sum (f : ℝ → ℝ) (y : Fin (T_inst L Δ ε - 1) → ℝ) (w z : Fin (T_inst L Δ ε) → ℝ)
        (hwz : ∀ k, w k * z k ^ 2 = if hk : k.1 + 1 < T_inst L Δ ε then
          f (u ⟨k.1, by omega⟩) * y ⟨k.1, by omega⟩ ^ 2 else 0) :
        ∑ k : Fin (T_inst L Δ ε), w k * z k ^ 2 =
          ∑ i : Fin (T_inst L Δ ε - 1), f (u ⟨i.1, by omega⟩) * y i ^ 2 := by
      rw [← sum_fin_pred_eq_sum_fin_sub_one]; exact Finset.sum_congr rfl fun k _ ↦ hwz k
    have hsucc_sum (f : ℝ → ℝ) (y : Fin (T_inst L Δ ε - 1) → ℝ) (w z : Fin (T_inst L Δ ε) → ℝ)
        (hwz : ∀ k, w k * z k ^ 2 =
          if hk : k.1 ≠ 0 then f (u ⟨k.1 - 1 + 1, by omega⟩) * y ⟨k.1 - 1, by omega⟩ ^ 2 else 0) :
        ∑ k : Fin (T_inst L Δ ε), w k * z k ^ 2 =
          ∑ i : Fin (T_inst L Δ ε - 1), f (u ⟨i.1 + 1, by omega⟩) * y i ^ 2 := by
      rw [← sum_fin_succ_eq_sum_fin_sub_one]; exact Finset.sum_congr rfl fun k _ ↦ hwz k
    have h1_sum := hpred_sum (deriv chainPsi) (dualPlus v) w1 z1
      (fun k ↦ by dsimp [w1, z1]; split_ifs <;> ring)
    have h2_sum := hpred_sum (fun s ↦ deriv chainPsi (-s)) (dualMinus v) w2 z2
      (fun k ↦ by dsimp [w2, z2]; split_ifs <;> ring)
    have h3_sum := hsucc_sum (deriv chainPhi) (dualPlus v) w3 z3 (fun k ↦ by
      by_cases hk : k.1 = 0
      · simp [w3, z3, hk]
      · have hk_eq : (⟨k.1 - 1 + 1, by omega⟩ : Fin (T_inst L Δ ε)) = k := by ext; dsimp; omega
        simp only [w3, z3, hk, ne_eq, not_false_eq_true, ↓reduceIte, ↓reduceDIte, hk_eq]; ring)
    have h4_sum := hsucc_sum (fun s ↦ deriv chainPhi (-s)) (dualMinus v) w4 z4 (fun k ↦ by
      by_cases hk : k.1 = 0
      · simp [w4, z4, hk]
      · have hk_eq : (⟨k.1 - 1 + 1, by omega⟩ : Fin (T_inst L Δ ε)) = k := by ext; dsimp; omega
        simp only [w4, z4, hk, ne_eq, not_false_eq_true, ↓reduceIte, ↓reduceDIte, hk_eq]; ring)
    have hsum_k :
        ∑ k : Fin (T_inst L Δ ε),
          (w1 k * z1 k ^ 2 + w2 k * z2 k ^ 2 + w3 k * z3 k ^ 2 + w4 k * z4 k ^ 2) ≤
          6.2 * ‖v‖ ^ 2 := by
      simp only [Finset.sum_add_distrib, h1_sum, h2_sum, h3_sum, h4_sum, real_norm_sq_dual_eq]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have := (deriv_chainPsi_lt (u ⟨i.1, by omega⟩)).le
      have := (deriv_chainPsi_lt (-u ⟨i.1, by omega⟩)).le
      have := (deriv_chainPhi_lt_1_65 (u ⟨i.1 + 1, by omega⟩)).le
      have := (deriv_chainPhi_lt_1_65 (-u ⟨i.1 + 1, by omega⟩)).le
      nlinarith [sq_nonneg (dualPlus v i), sq_nonneg (dualMinus v i)]
    have htot :
        ∑ k : Fin (T_inst L Δ ε), (hardObjCrossCLM L μ Δ ε x v k) ^ 2 ≤
          (c_inst L μ ε / lam_inst L ε) ^ 2 * 12.3 *
            ∑ k : Fin (T_inst L Δ ε),
              (w1 k * z1 k ^ 2 + w2 k * z2 k ^ 2 + w3 k * z3 k ^ 2 + w4 k * z4 k ^ 2) :=
      (Finset.sum_le_sum fun k _ ↦ hrow k).trans_eq (Finset.mul_sum ..).symm
    have htot' := htot.trans (mul_le_mul_of_nonneg_left hsum_k (by positivity))
    rw [hratio, Real.sq_sqrt (by positivity)] at htot'
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [mul_nonneg hμ.le hL0.le, sq_nonneg ‖v‖]
  exact le_of_sq_le_sq hsq (by positivity)

/-- Cross second-derivative operator norm bound:
`‖∇²_{xy} f(x, y)‖ ≤ 8.8 √(μ L_0) < √(μ L)` for all `(x, y)`. -/
theorem norm_crossSecondDeriv_hardObj_le {L μ Δ ε : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin (T_inst L Δ ε)))
    (y : EuclideanSpace ℝ (Fin (2 * (T_inst L Δ ε - 1)))) :
    ‖crossSecondDeriv (hardProblem L μ Δ ε).f x y‖ ≤ 8.8 * Real.sqrt (μ * L0_inst L) ∧
      8.8 * Real.sqrt (μ * L0_inst L) < Real.sqrt (μ * L) := by
  refine ⟨?_, ?_⟩
  · rw [hardProblem_f, crossSecondDeriv_hardObj_eq hL hε]
    exact opNorm_hardObjCrossCLM_le hL hμ hε x
  · have hL0 := L0_inst_pos hL
    refine (sq_lt_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), L0_inst, C_const]
    have : 0 < μ * L := mul_pos hμ hL; nlinarith

private def dHsepDerivCoord (T : ℕ) (k : Fin T) (t : ℝ) : ℝ :=
  (if k.1 = 0 then -deriv (deriv chainPhi) t
   else -(2 * deriv chainPhi t ^ 2 + 2 * chainBarPhi t * deriv (deriv chainPhi) t)) +
  (if k.1 + 1 < T then
    -(deriv chainPsi t ^ 2 + chainPsi t * deriv (deriv chainPsi) t +
      deriv chainPsi (-t) ^ 2 + chainPsi (-t) * deriv (deriv chainPsi) (-t) +
      chainPhi0 * (deriv (deriv chainPsi) t - deriv (deriv chainPsi) (-t)))
   else 0)

private def dQInnerDerivCoord (T : ℕ) (y : EuclideanSpace ℝ (Fin (2 * (T - 1))))
    (k : Fin T) (t : ℝ) : ℝ :=
  (if hkT : k.1 + 1 < T then
    dualPlus y ⟨k.1, by omega⟩ * deriv (deriv chainPsi) t +
      dualMinus y ⟨k.1, by omega⟩ * deriv (deriv chainPsi) (-t)
   else 0) +
  (if hk0 : k.1 ≠ 0 then
    -dualPlus y ⟨k.1 - 1, by omega⟩ * deriv (deriv chainPhi) t +
      dualMinus y ⟨k.1 - 1, by omega⟩ * deriv (deriv chainPhi) (-t)
   else 0)

private lemma hasDerivAt_deriv_chainPsi_self (t : ℝ) :
    HasDerivAt (deriv chainPsi) (deriv (deriv chainPsi) t) t := by
  rw [deriv_deriv_chainPsi_eq]; exact hasDerivAt_deriv_chainPsi t

private lemma hasDerivAt_deriv_chainPhi_self (t : ℝ) :
    HasDerivAt (deriv chainPhi) (deriv (deriv chainPhi) t) t := by
  rw [deriv_deriv_chainPhi]; exact hasDerivAt_deriv_chainPhi t

private lemma hasDerivAt_comp_neg {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' (-t)) :
    HasDerivAt (fun s : ℝ ↦ f (-s)) (-f') t :=
  (hf.comp t (hasDerivAt_neg t)).congr_deriv (by ring)

private lemma hasDerivAt_hSepDerivCoord (T : ℕ) (k : Fin T) (t : ℝ) :
    HasDerivAt (hSepDerivCoord T k) (dHsepDerivCoord T k t) t := by
  have hd_phi : HasDerivAt chainBarPhi (deriv chainPhi t) t := by
    rw [deriv_chainPhi]; exact hasDerivAt_chainBarPhi t
  have hdd_phi := hasDerivAt_deriv_chainPhi_self t
  have hd_psi1 := (differentiable_chainPsi t).hasDerivAt
  have hd_psi2 := hasDerivAt_comp_neg (differentiable_chainPsi (-t)).hasDerivAt
  have hdd_psi1 := hasDerivAt_deriv_chainPsi_self t
  have hdd_psi2 := hasDerivAt_comp_neg (hasDerivAt_deriv_chainPsi_self (-t))
  refine (HasDerivAt.add ?_ ?_)
  · split_ifs with hk0
    · exact hdd_phi.neg
    · exact ((hd_phi.const_mul (-2 : ℝ)).mul hdd_phi).congr_deriv (by ring)
  · split_ifs with hkT
    · exact (((hd_psi1.mul hdd_psi1).sub (hd_psi2.mul hdd_psi2)).add
        ((hdd_psi1.add hdd_psi2).const_mul chainPhi0)).neg.congr_deriv (by ring)
    · exact hasDerivAt_const t 0

private lemma abs_dHsepDerivCoord_le (T : ℕ) (k : Fin T) (t : ℝ) :
    |dHsepDerivCoord T k t| ≤ 187 := by
  dsimp [dHsepDerivCoord]
  have h1 : |(if k.1 = 0 then -deriv (deriv chainPhi) t
      else -(2 * deriv chainPhi t ^ 2 + 2 * chainBarPhi t * deriv (deriv chainPhi) t))| ≤ 9.6 := by
    split_ifs with hk0
    · rw [abs_neg]; exact (abs_deriv_deriv_chainPhi_le t).trans (by norm_num)
    · rw [abs_neg]
      have hphi_sq : |2 * deriv chainPhi t ^ 2| ≤ 2 * Real.exp 1 := by
        rw [abs_of_nonneg (by positivity)]
        have := (pow_le_pow_left₀ (deriv_chainPhi_pos t).le (deriv_chainPhi_le t) 2).trans_eq
          (Real.sq_sqrt (Real.exp_pos 1).le)
        linarith
      have hphi_bar : |2 * chainBarPhi t * deriv (deriv chainPhi) t| ≤ 2 * chainPhi0 := by
        rw [abs_mul, abs_mul, abs_of_pos two_pos]
        have := (abs_chainBarPhi_lt t).le; have := abs_deriv_deriv_chainPhi_le t
        nlinarith [chainPhi0_pos, abs_nonneg (chainBarPhi t), abs_nonneg (deriv (deriv chainPhi) t)]
      have := abs_add_le (2 * deriv chainPhi t ^ 2) (2 * chainBarPhi t * deriv (deriv chainPhi) t)
      linarith [exp_one_add_chainPhi0_lt]
  have h2 : |(if k.1 + 1 < T then
      -(deriv chainPsi t ^ 2 + chainPsi t * deriv (deriv chainPsi) t +
        deriv chainPsi (-t) ^ 2 + chainPsi (-t) * deriv (deriv chainPsi) (-t) +
        chainPhi0 * (deriv (deriv chainPsi) t - deriv (deriv chainPsi) (-t))) else 0)| ≤
      54 / Real.exp 1 + Real.exp 1 * 32.5 + chainPhi0 * 32.5 := by
    split_ifs with hkT
    · rw [abs_neg]
      have h_single (s : ℝ) : |deriv chainPsi s ^ 2 + chainPsi s * deriv (deriv chainPsi) s| +
          chainPhi0 * |deriv (deriv chainPsi) s| ≤
          54 / Real.exp 1 + Real.exp 1 * 32.5 + chainPhi0 * 32.5 := by
        have hpsi_sq : |deriv chainPsi s ^ 2| ≤ 54 / Real.exp 1 := by
          rw [abs_of_nonneg (sq_nonneg _)]
          exact (pow_le_pow_left₀ (deriv_chainPsi_nonneg s) (deriv_chainPsi_le s) 2).trans_eq
            (Real.sq_sqrt (by positivity))
        have hpsi_dd : |chainPsi s * deriv (deriv chainPsi) s| ≤ Real.exp 1 * 32.5 := by
          rw [abs_mul, abs_of_nonneg (chainPsi_nonneg s)]
          exact mul_le_mul (chainPsi_lt_exp_one s).le (abs_deriv_deriv_chainPsi_le s)
            (abs_nonneg _) (Real.exp_pos 1).le
        have := mul_le_mul_of_nonneg_left (abs_deriv_deriv_chainPsi_le s) chainPhi0_pos.le
        have := abs_add_le (deriv chainPsi s ^ 2) (chainPsi s * deriv (deriv chainPsi) s)
        linarith
      rcases le_or_gt t (1 / 2) with ht | ht
      · simp only [chainPsi_of_le ht, deriv_chainPsi_of_le ht, deriv_deriv_chainPsi_of_le ht,
          ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero, zero_add,
          zero_sub, mul_neg]
        have htri := abs_add_le
          (deriv chainPsi (-t) ^ 2 + chainPsi (-t) * deriv (deriv chainPsi) (-t))
          (-(chainPhi0 * deriv (deriv chainPsi) (-t)))
        rw [abs_neg, abs_mul, abs_of_pos chainPhi0_pos] at htri; linarith [h_single (-t)]
      · have ht' : -t ≤ 1 / 2 := by linarith
        simp only [chainPsi_of_le ht', deriv_chainPsi_of_le ht', deriv_deriv_chainPsi_of_le ht',
          ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero, sub_zero]
        have htri := abs_add_le
          (deriv chainPsi t ^ 2 + chainPsi t * deriv (deriv chainPsi) t)
          (chainPhi0 * deriv (deriv chainPsi) t)
        rw [abs_mul, abs_of_pos chainPhi0_pos] at htri; linarith [h_single t]
    · rw [abs_zero]; have hphi0 := chainPhi0_pos; positivity
  have hnum : 9.6 + (54 / Real.exp 1 + Real.exp 1 * 32.5 + chainPhi0 * 32.5) < 187 := by
    have he_gt : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he_lt : Real.exp 1 < 2.7183 := by linarith [Real.exp_one_lt_d9]
    have := div_lt_div_of_pos_left (a := (54 : ℝ)) (by norm_num) (by norm_num) he_gt
    have : chainPhi0 < 2.08 := by
      rw [chainPhi0_def, Real.sqrt_lt' (by norm_num)]
      have := Real.pi_lt_d4; nlinarith [Real.pi_pos, Real.exp_pos 1]
    linarith
  exact (abs_add_le _ _).trans (by linarith)

private lemma hasDerivAt_qInnerDerivCoord (T : ℕ)
    (y : EuclideanSpace ℝ (Fin (2 * (T - 1)))) (k : Fin T) (t : ℝ) :
    HasDerivAt (qInnerDerivCoord T y k) (dQInnerDerivCoord T y k t) t := by
  refine HasDerivAt.add ?_ ?_
  · split_ifs with hkT
    · exact (((hasDerivAt_deriv_chainPsi_self t).const_mul _).sub
        ((hasDerivAt_comp_neg (hasDerivAt_deriv_chainPsi_self (-t))).const_mul _)).congr_deriv
        (by ring)
    · exact hasDerivAt_const t 0
  · split_ifs with hk0
    · exact (((hasDerivAt_deriv_chainPhi_self t).const_mul _).sub
        ((hasDerivAt_comp_neg (hasDerivAt_deriv_chainPhi_self (-t))).const_mul _)).congr_deriv
        (by ring)
    · exact hasDerivAt_const t 0

private lemma abs_dQInnerDerivCoord_le {T : ℕ} {R : ℝ} (hR : 0 < R)
    {y : EuclideanSpace ℝ (Fin (2 * (T - 1)))} (hy : y ∈ dualBox T R)
    (k : Fin T) (t : ℝ) : |dQInnerDerivCoord T y k t| ≤ R * 34.5 := by
  dsimp [dQInnerDerivCoord]
  have hpsi_part : |(if hkT : k.1 + 1 < T then
      dualPlus y ⟨k.1, by omega⟩ * deriv (deriv chainPsi) t +
        dualMinus y ⟨k.1, by omega⟩ * deriv (deriv chainPsi) (-t) else 0)| ≤ R * 32.5 := by
    split_ifs with hkT
    · rcases deriv_deriv_chainPsi_eq_zero_or_neg_eq_zero t with h0 | h0
      · rw [h0, mul_zero, zero_add, abs_mul]
        exact mul_le_mul (abs_dualMinus_le_of_mem_dualBox hy _)
          (abs_deriv_deriv_chainPsi_le (-t)) (abs_nonneg _) hR.le
      · rw [h0, mul_zero, add_zero, abs_mul]
        exact mul_le_mul (abs_dualPlus_le_of_mem_dualBox hy _)
          (abs_deriv_deriv_chainPsi_le t) (abs_nonneg _) hR.le
    · rw [abs_zero]; positivity
  have hphi_part : |(if hk0 : k.1 ≠ 0 then
      -dualPlus y ⟨k.1 - 1, by omega⟩ * deriv (deriv chainPhi) t +
        dualMinus y ⟨k.1 - 1, by omega⟩ * deriv (deriv chainPhi) (-t) else 0)| ≤ R * 2 := by
    split_ifs with hk0
    · have ht1 : |-dualPlus y ⟨k.1 - 1, by omega⟩ * deriv (deriv chainPhi) t| ≤ R := by
        rw [abs_mul, abs_neg]
        exact (mul_le_mul (abs_dualPlus_le_of_mem_dualBox hy _)
          (abs_deriv_deriv_chainPhi_le t) (abs_nonneg _) hR.le).trans_eq (mul_one _)
      have ht2 : |dualMinus y ⟨k.1 - 1, by omega⟩ * deriv (deriv chainPhi) (-t)| ≤ R := by
        rw [abs_mul]
        exact (mul_le_mul (abs_dualMinus_le_of_mem_dualBox hy _)
          (abs_deriv_deriv_chainPhi_le (-t)) (abs_nonneg _) hR.le).trans_eq (mul_one _)
      have := abs_add_le (-dualPlus y ⟨k.1 - 1, by omega⟩ * deriv (deriv chainPhi) t)
        (dualMinus y ⟨k.1 - 1, by omega⟩ * deriv (deriv chainPhi) (-t))
      linarith
    · rw [abs_zero]; positivity
  exact (abs_add_le _ _).trans (by linarith)

private lemma norm_gradX_hardObj_sub_fst_le {L μ Δ ε : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hε : 0 < ε)
    (x x' : EuclideanSpace ℝ (Fin (T_inst L Δ ε)))
    {y : EuclideanSpace ℝ (Fin (2 * (T_inst L Δ ε - 1)))}
    (hy : y ∈ dualBox (T_inst L Δ ε) (R_inst L μ ε)) :
    ‖gradX (hardObj L μ Δ ε) x y - gradX (hardObj L μ Δ ε) x' y‖ ≤
      359.5 * L0_inst L * ‖x - x'‖ := by
  have hlam_pos := lam_inst_pos hL hε; have hL0_pos := L0_inst_pos hL
  have hcoord : ∀ k : Fin (T_inst L Δ ε),
      |gradX (hardObj L μ Δ ε) x y k - gradX (hardObj L μ Δ ε) x' y k| ≤
        359.5 * L0_inst L * |x k - x' k| := fun k ↦ by
    let φk : ℝ → ℝ := fun s ↦
      L0_inst L * lam_inst L ε * hSepDerivCoord (T_inst L Δ ε) k ((lam_inst L ε)⁻¹ * s) +
        (c_inst L μ ε / lam_inst L ε) *
          qInnerDerivCoord (T_inst L Δ ε) y k ((lam_inst L ε)⁻¹ * s)
    let dφk : ℝ → ℝ := fun s ↦
      L0_inst L * dHsepDerivCoord (T_inst L Δ ε) k ((lam_inst L ε)⁻¹ * s) +
        (c_inst L μ ε / lam_inst L ε ^ 2) *
          dQInnerDerivCoord (T_inst L Δ ε) y k ((lam_inst L ε)⁻¹ * s)
    have hgrad_eq (z : EuclideanSpace ℝ (Fin (T_inst L Δ ε))) :
        gradX (hardObj L μ Δ ε) z y k = φk (z k) := by rw [gradX_hardObj_apply hL hε]; simp [φk]
    rw [hgrad_eq x, hgrad_eq x']
    have hderiv_φk (s : ℝ) : HasDerivAt φk (dφk s) s := by
      have hlin : HasDerivAt (fun r : ℝ ↦ (lam_inst L ε)⁻¹ * r) (lam_inst L ε)⁻¹ s := by
        simpa using (hasDerivAt_id' s).const_mul (lam_inst L ε)⁻¹
      have h1 := ((hasDerivAt_hSepDerivCoord (T_inst L Δ ε) k ((lam_inst L ε)⁻¹ * s)).comp
        s hlin).const_mul (L0_inst L * lam_inst L ε)
      have h2 := ((hasDerivAt_qInnerDerivCoord (T_inst L Δ ε) y k ((lam_inst L ε)⁻¹ * s)).comp
        s hlin).const_mul (c_inst L μ ε / lam_inst L ε)
      have hlam_ne : lam_inst L ε ≠ 0 := hlam_pos.ne'
      refine (h1.add h2).congr_deriv ?_; dsimp [dφk]; field_simp
    have hbound_deriv (s : ℝ) : |dφk s| ≤ 359.5 * L0_inst L := by
      dsimp [dφk]
      have hc_lam : 0 ≤ c_inst L μ ε / lam_inst L ε ^ 2 := by
        have := (c_inst_pos hL hμ hε).le; positivity
      have hb1 : |L0_inst L * dHsepDerivCoord (T_inst L Δ ε) k ((lam_inst L ε)⁻¹ * s)| ≤
          187 * L0_inst L := by
        rw [abs_mul, abs_of_pos hL0_pos]
        nlinarith [abs_dHsepDerivCoord_le (T_inst L Δ ε) k ((lam_inst L ε)⁻¹ * s)]
      have hb2 : |(c_inst L μ ε / lam_inst L ε ^ 2) *
          dQInnerDerivCoord (T_inst L Δ ε) y k ((lam_inst L ε)⁻¹ * s)| ≤ 172.5 * L0_inst L := by
        rw [abs_mul, abs_of_nonneg hc_lam]
        have h1 := mul_le_mul_of_nonneg_left
          (abs_dQInnerDerivCoord_le (R_inst_pos hL hμ hε) hy k ((lam_inst L ε)⁻¹ * s)) hc_lam
        have h2 :
            (c_inst L μ ε / lam_inst L ε ^ 2) * (R_inst L μ ε * 34.5) = 172.5 * L0_inst L := by
          have := c_inst_mul_R_inst_div_lam_inst_sq hL hμ hε; linarith [show
            (c_inst L μ ε / lam_inst L ε ^ 2) * (R_inst L μ ε * 34.5) =
              (c_inst L μ ε * R_inst L μ ε / lam_inst L ε ^ 2) * 34.5 by ring]
        linarith
      exact (abs_add_le _ _).trans (by linarith)
    simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ ↦ (hderiv_φk s).hasDerivWithinAt)
      (fun s _ ↦ by simpa [Real.norm_eq_abs] using hbound_deriv s)
      (mem_univ (x' k)) (mem_univ (x k))
  have hsq : ‖gradX (hardObj L μ Δ ε) x y - gradX (hardObj L μ Δ ε) x' y‖ ^ 2 ≤
      (359.5 * L0_inst L * ‖x - x'‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq (gradX (hardObj L μ Δ ε) x y -
        gradX (hardObj L μ Δ ε) x' y), EuclideanSpace.real_norm_sq_eq (x - x'), Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk := pow_le_pow_left₀ (abs_nonneg _) (hcoord k) 2
    rw [sq_abs, mul_pow, sq_abs] at hk; exact hk
  exact le_of_sq_le_sq hsq (by positivity)

/-- Joint `L`-smoothness of `hardObj L μ Δ ε` on `ℝ^T × dualBox T R`. -/
theorem isJointlySmoothOn_hardObj {L μ Δ ε : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hε : 0 < ε) (hκ : C_const ≤ L / μ) :
    IsJointlySmoothOn (hardObj L μ Δ ε) (dualBox (T_inst L Δ ε) (R_inst L μ ε)) L := by
  have hL0 := L0_inst_pos hL; have hμ_le_L0 := mu_le_L0_inst hμ hκ
  have hc2 := isJointlyC2On_hardObj L μ Δ ε
  have hconv : Convex ℝ (dualBox (T_inst L Δ ε) (R_inst L μ ε)) :=
    BoxProjection.convex_extendedBox _ _
  have hb_le : 8.8 * Real.sqrt (μ * L0_inst L) ≤ 8.8 * L0_inst L := by
    have : Real.sqrt (μ * L0_inst L) ≤ L0_inst L := Real.sqrt_le_iff.mpr ⟨hL0.le, by nlinarith⟩
    linarith
  have hb_cross : ∀ (x : EuclideanSpace ℝ (Fin (T_inst L Δ ε))),
      ∀ y ∈ dualBox (T_inst L Δ ε) (R_inst L μ ε),
      ‖crossSecondDeriv (hardObj L μ Δ ε) x y‖ ≤ 8.8 * L0_inst L := fun x y _ ↦
    (norm_crossSecondDeriv_hardObj_le hL hμ hε x y).1.trans hb_le
  refine ⟨hL.le, ⟨Set.univ, isOpen_univ, Set.subset_univ _,
    contDiffOn_univ.mpr ((contDiff_uncurry_hardObj L μ Δ ε).of_le (by simp))⟩, ?_⟩
  intro x x' y hy y' hy'
  have hgx1 := norm_gradX_hardObj_sub_fst_le hL hμ hε x x' hy
  have hgx2 := norm_gradX_sub_le_of_norm_crossSecondDeriv_le hconv hc2 hb_cross x' hy hy'
  have hgy1 := norm_gradY_sub_le_of_norm_crossSecondDeriv_le hc2 (by positivity) hb_cross x x' hy
  have hgy2 : ‖gradY (hardObj L μ Δ ε) x' y - gradY (hardObj L μ Δ ε) x' y'‖ ≤
      359.5 * L0_inst L * ‖y - y'‖ := by
    rw [gradY_hardObj, gradY_hardObj]
    have hsub :
        (c_inst L μ ε • qVec (T_inst L Δ ε) ((lam_inst L ε)⁻¹ • x') - μ • y) -
          (c_inst L μ ε • qVec (T_inst L Δ ε) ((lam_inst L ε)⁻¹ • x') - μ • y') =
        (-μ) • (y - y') := by ext i; simp; ring
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hμ]
    nlinarith [norm_nonneg (y - y')]
  have hgx := (norm_sub_le_norm_sub_add_norm_sub (gradX (hardObj L μ Δ ε) x y)
    (gradX (hardObj L μ Δ ε) x' y) (gradX (hardObj L μ Δ ε) x' y')).trans (add_le_add hgx1 hgx2)
  have hgy := (norm_sub_le_norm_sub_add_norm_sub (gradY (hardObj L μ Δ ε) x y)
    (gradY (hardObj L μ Δ ε) x' y) (gradY (hardObj L μ Δ ε) x' y')).trans (add_le_add hgy1 hgy2)
  have hL_eq : 368.3 * L0_inst L ≤ L := by rw [L0_inst, C_const]; linarith
  have hsq :
      ‖WithLp.toLp 2 (gradX (hardObj L μ Δ ε) x y - gradX (hardObj L μ Δ ε) x' y',
          gradY (hardObj L μ Δ ε) x y - gradY (hardObj L μ Δ ε) x' y')‖ ^ 2 ≤
        (L * ‖WithLp.toLp 2 (x - x', y - y')‖) ^ 2 := by
    rw [norm_toLp_prod_sq, mul_pow, norm_toLp_prod_sq]
    set a := ‖x - x'‖; set b := ‖y - y'‖
    set mA := 359.5 * L0_inst L; set mB := 8.8 * L0_inst L
    have ha : 0 ≤ a := norm_nonneg _; have hb : 0 ≤ b := norm_nonneg _
    have hmA : 0 ≤ mA := by positivity
    have hmB : 0 ≤ mB := by positivity
    have := pow_le_pow_left₀ (norm_nonneg _) hgx 2
    have := pow_le_pow_left₀ (norm_nonneg _) hgy 2
    have : 0 ≤ 2 * mA * mB * (a - b) ^ 2 := by positivity
    have hm_le : (mA + mB) ^ 2 ≤ L ^ 2 := by
      have : mA + mB = 368.3 * L0_inst L := by dsimp [mA, mB]; ring
      rw [this]; exact pow_le_pow_left₀ (by positivity) hL_eq 2
    have := mul_le_mul_of_nonneg_right hm_le (show 0 ≤ a ^ 2 + b ^ 2 by positivity)
    linarith
  exact le_of_sq_le_sq hsq (by positivity)

/-- Uniform `μ`-strong concavity of `y ↦ hardObj L μ Δ ε x y` on `dualBox T R`. -/
theorem isStronglyConcaveInY_hardObj {L μ Δ ε : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hε : 0 < ε) (hκ : C_const ≤ L / μ) :
    IsStronglyConcaveInY (hardObj L μ Δ ε) (dualBox (T_inst L Δ ε) (R_inst L μ ε)) μ := by
  refine (isStronglyConcaveInY_iff_grad_ineq (BoxProjection.convex_extendedBox _ _)
    (isJointlySmoothOn_hardObj hL hμ hε hκ)).mpr ⟨hμ, fun x y _ y' _ ↦ ?_⟩
  rw [gradY_hardObj, hardObj, hardObj]; set q := qVec (T_inst L Δ ε) ((lam_inst L ε)⁻¹ • x)
  have hnorm := norm_sub_sq_real y y'
  have hinner : ⟪c_inst L μ ε • q - μ • y', y - y'⟫_ℝ =
      c_inst L μ ε * ⟪q, y⟫_ℝ - c_inst L μ ε * ⟪q, y'⟫_ℝ - μ * ⟪y, y'⟫_ℝ + μ * ‖y'‖ ^ 2 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm y' y,
      real_inner_self_eq_norm_sq]; ring
  have hid :
      L0_inst L * lam_inst L ε ^ 2 * H_sep (T_inst L Δ ε) ((lam_inst L ε)⁻¹ • x) +
          c_inst L μ ε * ⟪q, y⟫_ℝ - μ / 2 * ‖y‖ ^ 2 =
        L0_inst L * lam_inst L ε ^ 2 * H_sep (T_inst L Δ ε) ((lam_inst L ε)⁻¹ • x) +
          c_inst L μ ε * ⟪q, y'⟫_ℝ - μ / 2 * ‖y'‖ ^ 2 +
          ⟪c_inst L μ ε • q - μ • y', y - y'⟫_ℝ - μ / 2 * ‖y - y'‖ ^ 2 := by
    rw [hnorm, hinner]; ring
  exact hid.le

end SmoothnessAndConcavity

/-! ### 6. Primal Maximizer, Gap Bounds, and Problem Class Membership -/

section ClassMembership

/-- Dual maximizer identity: `y^*(x) = (c / μ) q(x / λ)`. -/
theorem dualMaximizer_hardProblem {L μ Δ ε : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hε : 0 < ε) (hκ : C_const ≤ L / μ)
    (x : EuclideanSpace ℝ (Fin (T_inst L Δ ε))) :
    dualMaximizer (hardProblem L μ Δ ε).f (hardProblem L μ Δ ε).Y x =
      (c_inst L μ ε / μ) • qVec (T_inst L Δ ε) ((lam_inst L ε)⁻¹ • x) := by
  have hR := (R_inst_pos hL hμ hε).le; simp only [hardProblem_f, hardProblem_Y]
  rw [dualMaximizer_eq_iff (isAdmissibleDomain_dualBox _ hR)
    (isJointlySmoothOn_hardObj hL hμ hε hκ) (isStronglyConcaveInY_hardObj hL hμ hε hκ)]
  exact ⟨interior_subset (unconstrained_dualMaximizer_mem_interior hL hμ hε x),
    isMaxOn_hardObj_unconstrained_dualMaximizer hL hμ x⟩

/-- Interiority of the dual maximizer. -/
theorem dualMaximizer_hardProblem_mem_interior {L μ Δ ε : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hε : 0 < ε) (hκ : C_const ≤ L / μ)
    (x : EuclideanSpace ℝ (Fin (T_inst L Δ ε))) :
    dualMaximizer (hardProblem L μ Δ ε).f (hardProblem L μ Δ ε).Y x ∈
      interior (hardProblem L μ Δ ε).Y := by
  rw [dualMaximizer_hardProblem hL hμ hε hκ x]
  exact unconstrained_dualMaximizer_mem_interior hL hμ hε x

/-- Primal value identity:
`Φ(x) = L_0 λ^2 F_T(x / λ)` for all `x ∈ ℝ^T`. -/
theorem primalFun_hardProblem {L μ Δ ε : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hε : 0 < ε) (hκ : C_const ≤ L / μ)
    (x : EuclideanSpace ℝ (Fin (T_inst L Δ ε))) :
    primalFun (hardProblem L μ Δ ε).f (hardProblem L μ Δ ε).Y x =
      L0_inst L * lam_inst L ε ^ 2 * chainF (T_inst L Δ ε) ((lam_inst L ε)⁻¹ • x) := by
  have hR := (R_inst_pos hL hμ hε).le
  have heval := primalFun_eq_eval_dualMaximizer (isAdmissibleDomain_dualBox _ hR)
    (isJointlySmoothOn_hardObj hL hμ hε hκ) (isStronglyConcaveInY_hardObj hL hμ hε hκ) x
  change primalFun (hardProblem L μ Δ ε).f (hardProblem L μ Δ ε).Y x =
    (hardProblem L μ Δ ε).f x (dualMaximizer (hardProblem L μ Δ ε).f (hardProblem L μ Δ ε).Y x)
    at heval
  rw [heval, dualMaximizer_hardProblem hL hμ hε hκ x, hardProblem_f,
    hardObj_eq_completed_square hL hμ]; simp

private lemma chainPhi0_lt_2_067 : chainPhi0 < 2.067 := by
  rw [chainPhi0_def, Real.sqrt_lt' (by norm_num)]
  have := Real.pi_lt_d4; have : Real.exp 1 < 2.7183 := by linarith [Real.exp_one_lt_d9]
  nlinarith [Real.pi_pos, Real.exp_pos 1]

private lemma S_link_lt_13_6 (T : ℕ) (u : EuclideanSpace ℝ (Fin T)) (i : Fin (T - 1)) :
    S_link T u i < 13.6 := by
  rw [S_link]
  have h1 : (1 / 2) * chainPsi (u ⟨i.1, by omega⟩) ^ 2 +
      (1 / 2) * chainPsi (-u ⟨i.1, by omega⟩) ^ 2 +
      chainPhi0 * (chainPsi (u ⟨i.1, by omega⟩) - chainPsi (-u ⟨i.1, by omega⟩)) ≤
      (1 / 2) * Real.exp 1 ^ 2 + chainPhi0 * Real.exp 1 := by
    have := chainPsi_nonneg (u ⟨i.1, by omega⟩); have := chainPsi_nonneg (-u ⟨i.1, by omega⟩)
    have := (chainPsi_lt_exp_one (u ⟨i.1, by omega⟩)).le
    have := (chainPsi_lt_exp_one (-u ⟨i.1, by omega⟩)).le; have := chainPhi0_pos
    rcases chainPsi_eq_zero_or_neg_eq_zero (u ⟨i.1, by omega⟩) with hz | hz <;>
      · rw [hz]; nlinarith
  have h2 : chainBarPhi (u ⟨i.1 + 1, by omega⟩) ^ 2 ≤ chainPhi0 ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_chainBarPhi_lt _).le 2
  have : Real.exp 1 < 2.7183 := by linarith [Real.exp_one_lt_d9]
  have := chainPhi0_lt_2_067; have := chainPhi0_pos.le; have := (Real.exp_pos 1).le; nlinarith

private lemma H_sep_ge_bound {T : ℕ} (hT : 1 ≤ T) (u : EuclideanSpace ℝ (Fin T)) :
    -(2 * chainPhi0 + 13.6 * ((T : ℝ) - 1)) ≤ H_sep T u := by
  rw [H_sep_of_pos hT]
  have hphi : chainPhi (u ⟨0, hT⟩) ≤ 2 * chainPhi0 := by
    rw [two_mul_chainPhi0]; exact (chainPhi_lt _).le
  have hsum : ∑ i : Fin (T - 1), S_link T u i ≤ 13.6 * ((T : ℝ) - 1) :=
    (Finset.sum_le_sum fun i _ ↦ (S_link_lt_13_6 T u i).le).trans_eq
      (by simp [Nat.cast_sub hT, mul_comm])
  linarith

theorem hasPrimalGapBound_hardProblem {L μ Δ ε : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hΔ : 0 < Δ) (hε : 0 < ε) (hκ : C_const ≤ L / μ)
    (hε_dom : ε ^ 2 ≤ L * Δ / (96 * C_const)) :
    HasPrimalGapBound (hardProblem L μ Δ ε).f (hardProblem L μ Δ ε).Y Δ := by
  set T := T_inst L Δ ε; have hT := one_le_T_inst hε hε_dom
  have hcoeff : 0 ≤ L0_inst L * lam_inst L ε ^ 2 := by have := L0_inst_pos hL; positivity
  have hlow : ∀ x : EuclideanSpace ℝ (Fin T),
      -(12 * (L0_inst L * lam_inst L ε ^ 2 * (T : ℝ))) ≤
        primalFun (hardProblem L μ Δ ε).f (hardProblem L μ Δ ε).Y x := fun x ↦ by
    rw [primalFun_hardProblem hL hμ hε hκ x]
    have := chainF_ge_neg_twelve_mul T ((lam_inst L ε)⁻¹ • x); nlinarith
  refine ⟨⟨-(12 * (L0_inst L * lam_inst L ε ^ 2 * (T : ℝ))),
      Set.forall_mem_range.mpr hlow⟩, ?_⟩
  have hinf := le_csInf (Set.range_nonempty _) (Set.forall_mem_range.mpr hlow)
  have h0 : primalFun (hardProblem L μ Δ ε).f (hardProblem L μ Δ ε).Y 0 ≤ 0 := by
    rw [primalFun_hardProblem hL hμ hε hκ 0, smul_zero, chainF_zero hT]
    have := chainPhi0_pos; nlinarith
  have := L0_inst_mul_lam_inst_sq_mul_T_inst_le hL hΔ hε; linarith

theorem pdGap_hardProblem_le {L μ Δ ε : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hΔ : 0 < Δ) (hε : 0 < ε) (hκ : C_const ≤ L / μ)
    (hε_dom : ε ^ 2 ≤ L * Δ / (96 * C_const)) :
    pdGap (hardProblem L μ Δ ε).f (hardProblem L μ Δ ε).Y ≤ 1.14 * Δ := by
  set T := T_inst L Δ ε; have hT := one_le_T_inst hε hε_dom
  have hcoeff : 0 ≤ L0_inst L * lam_inst L ε ^ 2 := by have := L0_inst_pos hL; positivity
  have hsup : sSup ((hardProblem L μ Δ ε).f 0 '' (hardProblem L μ Δ ε).Y) =
      -(L0_inst L * lam_inst L ε ^ 2 * chainPhi0) := by
    change primalFun (hardProblem L μ Δ ε).f (hardProblem L μ Δ ε).Y 0 = _
    rw [primalFun_hardProblem hL hμ hε hκ 0, smul_zero, chainF_zero hT]; ring
  have hf0 : ∀ x : EuclideanSpace ℝ (Fin T),
      -(L0_inst L * lam_inst L ε ^ 2 * (2 * chainPhi0 + 13.6 * ((T : ℝ) - 1))) ≤
        (hardProblem L μ Δ ε).f x 0 := fun x ↦ by
    simp only [hardProblem_f, hardObj, inner_zero_right, mul_zero, add_zero, norm_zero, sq,
      sub_zero]
    have := H_sep_ge_bound hT ((lam_inst L ε)⁻¹ • x); nlinarith
  have hinf0 := le_csInf (Set.range_nonempty _) (Set.forall_mem_range.mpr hf0)
  rw [pdGap_def, hsup]
  have hphi0_le : chainPhi0 ≤ 13.6 := (chainPhi0_lt_2_067.trans (by norm_num)).le
  have := L0_inst_mul_lam_inst_sq_mul_T_inst_le hL hΔ hε
  have : L0_inst L * lam_inst L ε ^ 2 * (chainPhi0 + 13.6 * ((T : ℝ) - 1)) ≤
      13.6 * (L0_inst L * lam_inst L ε ^ 2 * (T : ℝ)) := by nlinarith
  linarith

/-- Membership of `hardProblem L μ Δ ε` in `InClassF L μ Δ`. -/
theorem hardProblem_inClassF {L μ Δ ε : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hΔ : 0 < Δ) (hε : 0 < ε) (hκ : C_const ≤ L / μ)
    (hε_dom : ε ^ 2 ≤ L * Δ / (96 * C_const)) :
    InClassF L μ Δ (hardProblem L μ Δ ε) := by
  have hR := (R_inst_pos hL hμ hε).le
  have hμL : μ ≤ L := (mu_le_L0_inst hμ hκ).trans (div_le_self hL.le (by norm_num [C_const]))
  exact ⟨hμ, hμL, isAdmissibleDomain_dualBox _ hR, isJointlySmoothOn_hardObj hL hμ hε hκ,
    isStronglyConcaveInY_hardObj hL hμ hε hκ, hasPrimalGapBound_hardProblem hL hμ hΔ hε hκ hε_dom⟩

/-- Membership of `hardProblem L μ Δ ε` in `InClassM L μ (1.14 * Δ)`. -/
theorem hardProblem_inClassM {L μ Δ ε : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hΔ : 0 < Δ) (hε : 0 < ε) (hκ : C_const ≤ L / μ)
    (hε_dom : ε ^ 2 ≤ L * Δ / (96 * C_const)) :
    InClassM L μ (1.14 * Δ) (hardProblem L μ Δ ε) := by
  have hR := (R_inst_pos hL hμ hε).le; have hT := one_le_T_inst hε hε_dom
  have hμL : μ ≤ L := (mu_le_L0_inst hμ hκ).trans (div_le_self hL.le (by norm_num [C_const]))
  refine ⟨hμ, hμL, isAdmissibleDomain_dualBox _ hR, isJointlySmoothOn_hardObj hL hμ hε hκ,
    isStronglyConcaveInY_hardObj hL hμ hε hκ, isBoundedBox_dualBox _ hR,
    isJointlyC2On_hardObj L μ Δ ε, ?_, pdGap_hardProblem_le hL hμ hΔ hε hκ hε_dom⟩
  intro y _
  have hq_sq : ∀ u : EuclideanSpace ℝ (Fin (T_inst L Δ ε)),
      ‖qVec (T_inst L Δ ε) u‖ ^ 2 ≤ 50 * ((T_inst L Δ ε : ℝ) - 1) := fun u ↦ by
    rw [real_norm_sq_dual_eq]
    have hsum : ∑ i : Fin (T_inst L Δ ε - 1),
        (dualPlus (qVec (T_inst L Δ ε) u) i ^ 2 + dualMinus (qVec (T_inst L Δ ε) u) i ^ 2) ≤
        ∑ _i : Fin (T_inst L Δ ε - 1), (50 : ℝ) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hp := abs_qVec_apply_lt_4_8 (T_inst L Δ ε) u (dualPlusIdx (T_inst L Δ ε) i)
      have hm := abs_qVec_apply_lt_4_8 (T_inst L Δ ε) u (dualMinusIdx (T_inst L Δ ε) i)
      change |dualPlus (qVec (T_inst L Δ ε) u) i| < 4.8 at hp
      change |dualMinus (qVec (T_inst L Δ ε) u) i| < 4.8 at hm
      rw [← sq_abs (dualPlus (qVec (T_inst L Δ ε) u) i),
        ← sq_abs (dualMinus (qVec (T_inst L Δ ε) u) i)]
      nlinarith [abs_nonneg (dualPlus (qVec (T_inst L Δ ε) u) i),
        abs_nonneg (dualMinus (qVec (T_inst L Δ ε) u) i)]
    simpa [Finset.sum_const, nsmul_eq_mul, Nat.cast_sub hT, mul_comm] using hsum
  refine ⟨L0_inst L * lam_inst L ε ^ 2 * (-(12 * (T_inst L Δ ε : ℝ))) -
      μ * (‖y‖ ^ 2 + (c_inst L μ ε / μ) ^ 2 * (50 * ((T_inst L Δ ε : ℝ) - 1))), ?_⟩
  rintro _ ⟨x, rfl⟩; dsimp only; rw [hardProblem_f, hardObj_eq_completed_square hL hμ]
  set u := (lam_inst L ε)⁻¹ • x; set q := (c_inst L μ ε / μ) • qVec (T_inst L Δ ε) u
  have hF := chainF_ge_neg_twelve_mul (T_inst L Δ ε) u
  have hcoeff : 0 ≤ L0_inst L * lam_inst L ε ^ 2 := by have := L0_inst_pos hL; positivity
  have hsub_sq : ‖y - q‖ ^ 2 ≤ 2 * (‖y‖ ^ 2 + ‖q‖ ^ 2) := by
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le y q) 2; nlinarith [sq_nonneg (‖y‖ - ‖q‖)]
  have hq_norm : ‖q‖ ^ 2 ≤ (c_inst L μ ε / μ) ^ 2 * (50 * ((T_inst L Δ ε : ℝ) - 1)) := by
    dsimp [q]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    exact mul_le_mul_of_nonneg_left (hq_sq u) (sq_nonneg _)
  nlinarith

/-- Membership of `hardProblem L μ Δ ε` in `InClassC L μ (1.14 * Δ)`. -/
theorem hardProblem_inClassC {L μ Δ ε : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hΔ : 0 < Δ) (hε : 0 < ε) (hκ : C_const ≤ L / μ)
    (hε_dom : ε ^ 2 ≤ L * Δ / (96 * C_const)) :
    InClassC L μ (1.14 * Δ) (hardProblem L μ Δ ε) :=
  ⟨hardProblem_inClassM hL hμ hΔ hε hκ hε_dom, fun x y _ ↦
    (norm_crossSecondDeriv_hardObj_le hL hμ hε x y).1.trans
      (norm_crossSecondDeriv_hardObj_le hL hμ hε x y).2.le⟩

end ClassMembership

end Papers.arxiv_2609_30877

end
