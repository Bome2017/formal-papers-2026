module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Atenas, Minh N. Dao, Matthew K. Tam,
   "Variable Stepsize Distributed Forward-Backward Splitting Methods as Relocated Fixed-Point
   Iterations", arXiv:2601.15531v2, https://arxiv.org/abs/2601.15531. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15531.RelocatedDavisYin

/-!
# Distributed Forward-Backward Formalization Notes Counterexamples

Genuine-carrier counterexamples on `ℝ` and `PiLp 2 _ ℝ` demonstrating the distributed
forward-backward statement discrepancies in `final-arxiv.tex` (`arXiv:2601.15531v2`) while
satisfying all standing paper assumptions of the respective statements:

1. `errata_l_con_ave_omitting_triangular` and `errata_l_known_e_0_omitting_triangular`: Lemma
   `\label{l:con-ave}` (`final-arxiv.tex` L504–506) and Proposition
   `\label{l:known-e}\ref{l:known-e-0}` (`final-arxiv.tex` L527–529) fail without Assumption
   `\ref{a:stand}\ref{a:stand_triangular}` even when `\ref{a:stand}`(i)–(v) hold.

## Main results

- `errata_l_con_ave_omitting_triangular`
- `errata_l_known_e_0_omitting_triangular`

## References

- `final-arxiv.tex` (`arXiv:2601.15531v2`): lines 504–506 and 527–529.
- See `Papers/arxiv_2601_15531/README.md` (`## Formalization Notes`).
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2601_15531

open MonotoneOperator

/-! ### Real Operator Helpers for Counterexamples -/

section RealHelpers

/-- Real inner product equals ordinary multiplication. -/
private lemma real_inner_eq_mul (x y : ℝ) : ⟪x, y⟫_ℝ = x * y := by
  simp [RCLike.inner_apply, mul_comm]

/-- Any affine function `x ↦ a * x + b` with `a ≥ 0` induces a maximally monotone operator on
`ℝ`. -/
lemma isMaximalMonotone_ofFun_affine (a b : ℝ) (ha : 0 ≤ a) :
    IsMaximalMonotone (ofFun fun x : ℝ ↦ a * x + b) := by
  refine isMaximalMonotone_ofFun_of_continuous (fun x y ↦ ?_) (by fun_prop)
  rw [real_inner_eq_mul]
  nlinarith [sq_nonneg (x - y)]

/-- Closed-form resolvent for an affine operator `x ↦ a * x + b` with `a ≥ 0` and `γ > 0`. -/
lemma resolvent_ofFun_affine {a b γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ) (z : ℝ) :
    resolvent (ofFun fun x : ℝ ↦ a * x + b) γ z = (z - γ * b) / (1 + γ * a) := by
  have hmono := isMaximalMonotone_ofFun_affine a b ha
  have hden : (1 + γ * a : ℝ) ≠ 0 := by positivity
  refine ((hmono.eq_resolvent_iff hγ).mpr ⟨a * ((z - γ * b) / (1 + γ * a)) + b, rfl, ?_⟩).symm
  calc (z - γ * b) / (1 + γ * a) + γ • (a * ((z - γ * b) / (1 + γ * a)) + b)
      = (1 + γ * a) * ((z - γ * b) / (1 + γ * a)) + γ * b := by
          rw [smul_eq_mul]
          ring
    _ = (z - γ * b) + γ * b := by rw [mul_div_cancel₀ _ hden]
    _ = z := by ring

/-- Closed-form resolvent for a constant operator `x ↦ c` at parameter `γ > 0`. -/
lemma resolvent_ofFun_const {c γ : ℝ} (hγ : 0 < γ) (z : ℝ) :
    resolvent (ofFun fun _ : ℝ ↦ c) γ z = z - γ * c := by
  have hres := resolvent_ofFun_affine (a := 0) (b := c) le_rfl hγ z
  have hfn : (fun x : ℝ ↦ (0 : ℝ) * x + c) = fun _ : ℝ ↦ c := funext fun x ↦ by ring
  rw [hfn, mul_zero, add_zero, div_one] at hres
  exact hres

/-- Resolvent of the zero operator `ofFun (0 : ℝ → ℝ)` is the identity. -/
lemma resolvent_ofFun_zero {γ : ℝ} (hγ : 0 < γ) (z : ℝ) :
    resolvent (ofFun (0 : ℝ → ℝ)) γ z = z := by
  have h0 : (0 : ℝ → ℝ) = fun _ : ℝ ↦ (0 : ℝ) := rfl
  rw [h0, resolvent_ofFun_const hγ z, mul_zero, sub_zero]

/-- Resolvent of `ofFun (id : ℝ → ℝ)` at parameter `γ > 0` scales by `(1 + γ)⁻¹`. -/
lemma resolvent_ofFun_id {γ : ℝ} (hγ : 0 < γ) (z : ℝ) :
    resolvent (ofFun (id : ℝ → ℝ)) γ z = z / (1 + γ) := by
  have hid : (id : ℝ → ℝ) = fun x : ℝ ↦ 1 * x + 0 := funext fun x ↦ by simp [id]
  have hres := resolvent_ofFun_affine (a := 1) (b := 0) zero_le_one hγ z
  simp only [mul_zero, sub_zero, mul_one] at hres
  rwa [hid]

/-- Sufficient `2 × 2` positive semidefiniteness criterion via symmetry, nonnegative diagonal, and
determinant inequality. -/
lemma posSemidef_two_by_two (A : Matrix (Fin 2) (Fin 2) ℝ)
    (h01 : A 0 1 = A 1 0) (h00 : 0 ≤ A 0 0) (h11 : 0 ≤ A 1 1)
    (hdet : (A 0 1 + A 1 0) ^ 2 ≤ 4 * A 0 0 * A 1 1) : A.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [h01]
  · have hq : (star v) ⬝ᵥ (A *ᵥ v) =
        A 0 0 * v 0 ^ 2 + (A 0 1 + A 1 0) * v 0 * v 1 + A 1 1 * v 1 ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hq]
    by_cases h0 : A 0 0 = 0
    · have hcross : A 0 1 + A 1 0 = 0 := by nlinarith [sq_nonneg (A 0 1 + A 1 0), h0]
      rw [h0, hcross]
      simp only [zero_mul, zero_add]
      exact mul_nonneg h11 (sq_nonneg (v 1))
    · have h0_pos : 0 < A 0 0 := lt_of_le_of_ne h00 (Ne.symm h0)
      have hmul : 4 * A 0 0 *
          (A 0 0 * v 0 ^ 2 + (A 0 1 + A 1 0) * v 0 * v 1 + A 1 1 * v 1 ^ 2) =
          (2 * A 0 0 * v 0 + (A 0 1 + A 1 0) * v 1) ^ 2 +
            (4 * A 0 0 * A 1 1 - (A 0 1 + A 1 0) ^ 2) * v 1 ^ 2 := by
        ring
      have hrhs : 0 ≤ (2 * A 0 0 * v 0 + (A 0 1 + A 1 0) * v 1) ^ 2 +
          (4 * A 0 0 * A 1 1 - (A 0 1 + A 1 0) ^ 2) * v 1 ^ 2 :=
        add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hdet) (sq_nonneg _))
      nlinarith

/-- Kernel of `Mᵀ` for the `2 × 1` consensus incidence column `[1; -1]`. -/
lemma posSemidef_one_col_ker (M : Matrix (Fin 2) (Fin 1) ℝ)
    (hM0 : M 0 0 = 1) (hM1 : M 1 0 = -1) :
    LinearMap.ker Mᵀ.mulVecLin = Submodule.span ℝ {fun _ : Fin 2 ↦ (1 : ℝ)} := by
  ext v
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
  constructor
  · intro hv
    have hv0 := congr_fun hv 0
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two, hM0, hM1,
      Pi.zero_apply] at hv0
    refine ⟨v 0, funext fun i ↦ ?_⟩
    fin_cases i
    · simp
    · simp; linarith
  · rintro ⟨c, rfl⟩
    ext j
    have hj : j = 0 := Fin.ext (by omega)
    subst hj
    simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two, hM0, hM1]

end RealHelpers

/-! ### Shared 2-Operator Standing-Assumption Tuple -/

section TwoOperatorStandHelpers

/-- Diagonal weights `(1/2, 1/2)` for 2-operator standing-assumption counterexamples. -/
@[expose] noncomputable def ce2StandD : Fin 2 → ℝ := fun _ ↦ 1 / 2

/-- Coordinatewise evaluation of `ce2StandD`. -/
@[simp, grind =] theorem ce2StandD_apply (i : Fin 2) : ce2StandD i = 1 / 2 := rfl

/-- Consensus incidence matrix `[1; -1]` for 2-operator standing-assumption counterexamples. -/
@[expose] def ce2StandM : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if (i : ℕ) = 0 then 1 else -1

/-- Entrywise evaluation of `ce2StandM`. -/
@[simp, grind =] theorem ce2StandM_apply (i : Fin 2) (j : Fin 1) :
    ce2StandM i j = if (i : ℕ) = 0 then 1 else -1 := rfl

/-- Strictly lower-triangular coupling matrix for 2-operator counterexamples. -/
@[expose] def ce2StandN : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if (i : ℕ) = 1 ∧ (j : ℕ) = 0 then 1 else 0

/-- Entrywise evaluation of `ce2StandN`. -/
@[simp, grind =] theorem ce2StandN_apply (i j : Fin 2) :
    ce2StandN i j = if (i : ℕ) = 1 ∧ (j : ℕ) = 0 then 1 else 0 := rfl

/-- Forward selection matrix `[0; 1]` for 2-operator counterexamples. -/
@[expose] def ce2StandP : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if (i : ℕ) = 1 then 1 else 0

/-- Entrywise evaluation of `ce2StandP`. -/
@[simp, grind =] theorem ce2StandP_apply (i : Fin 2) (j : Fin 1) :
    ce2StandP i j = if (i : ℕ) = 1 then 1 else 0 := rfl

/-- Forward evaluation matrix `[1, 0]` for 2-operator counterexamples. -/
@[expose] def ce2StandR : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ t ↦ if (t : ℕ) = 0 then 1 else 0

/-- Entrywise evaluation of `ce2StandR`. -/
@[simp, grind =] theorem ce2StandR_apply (j : Fin 1) (t : Fin 2) :
    ce2StandR j t = if (t : ℕ) = 0 then 1 else 0 := rfl

/-- The 2-operator tuple `(ce2StandD, ce2StandM, ce2StandN, ce2StandP, ce2StandR)` satisfies all
clauses of Assumption `\label{a:stand}`. -/
lemma ce2Stand_isDistFBStand :
    IsDistFBStand ce2StandD ce2StandM ce2StandN ce2StandP ce2StandR := by
  refine ⟨posSemidef_one_col_ker ce2StandM rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext j; fin_cases j
    rw [Matrix.mulVec_apply]
    simp only [dotProduct]
    rw [Fin.sum_univ_two]; norm_num
  · ext j; fin_cases j
    rw [Matrix.mulVec_apply]
    simp only [dotProduct]
    rw [Fin.sum_univ_two]; norm_num
  · refine posSemidef_two_by_two _ ?_ ?_ ?_ ?_
    · simp [Matrix.mul_apply, Matrix.transpose_apply, ce2StandN_apply, ce2StandM_apply]
    · simp [Matrix.mul_apply, Matrix.transpose_apply, ce2StandD_apply, ce2StandN_apply,
        ce2StandM_apply]
    · simp [Matrix.mul_apply, Matrix.transpose_apply, ce2StandD_apply, ce2StandN_apply,
        ce2StandM_apply]
    · simp [Matrix.mul_apply, Matrix.transpose_apply, ce2StandD_apply, ce2StandN_apply,
        ce2StandM_apply]
  · rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [ce2StandN_apply, ce2StandD_apply]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [ce2StandN_apply] at hij ⊢
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [ce2StandP_apply] at hij ⊢
  · intro j t hjt
    fin_cases j; fin_cases t <;> simp [ce2StandR_apply] at hjt ⊢

end TwoOperatorStandHelpers

/-! ### 1. Omitting `\ref{a:stand_triangular}` in `l:con-ave` and `l:known-e-0` -/

section CounterexampleOmitTriangular

/-- Upper-triangular coupling matrix violating `\ref{a:stand_triangular}` while keeping (i)–(v). -/
@[expose] def ceUpperN : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then 1 else 0

/-- Entrywise evaluation of `ceUpperN`. -/
@[simp, grind =] theorem ceUpperN_apply (i j : Fin 2) :
    ceUpperN i j = if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then 1 else 0 := rfl

private lemma ceUpper_stand_i_to_v :
    (LinearMap.ker ce2StandMᵀ.mulVecLin = Submodule.span ℝ {fun _ : Fin 2 ↦ (1 : ℝ)}) ∧
    (ce2StandPᵀ *ᵥ (fun _ : Fin 2 ↦ (1 : ℝ)) = fun _ : Fin 1 ↦ (1 : ℝ)) ∧
    (ce2StandR *ᵥ (fun _ : Fin 2 ↦ (1 : ℝ)) = fun _ : Fin 1 ↦ (1 : ℝ)) ∧
    ((2 : ℝ) • Matrix.diagonal ce2StandD - ceUpperN - ceUpperNᵀ -
      ce2StandM * ce2StandMᵀ).PosSemidef ∧
    (∑ i : Fin 2, ∑ j : Fin 2, ceUpperN i j = ∑ i : Fin 2, ce2StandD i) := by
  refine ⟨posSemidef_one_col_ker ce2StandM rfl rfl,
    ce2Stand_isDistFBStand.transpose_mulVec_P,
    ce2Stand_isDistFBStand.mulVec_R, ?_, ?_⟩
  · refine posSemidef_two_by_two _ ?_ ?_ ?_ ?_
    · simp [Matrix.mul_apply, Matrix.transpose_apply, ceUpperN_apply, ce2StandM_apply]
    · simp [Matrix.mul_apply, Matrix.transpose_apply, ce2StandD_apply, ceUpperN_apply,
        ce2StandM_apply]
    · simp [Matrix.mul_apply, Matrix.transpose_apply, ce2StandD_apply, ceUpperN_apply,
        ce2StandM_apply]
    · simp [Matrix.mul_apply, Matrix.transpose_apply, ce2StandD_apply, ceUpperN_apply,
        ce2StandM_apply]
  · rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [ceUpperN_apply, ce2StandD_apply]

/-- Counterexample to Lemma `\label{l:con-ave}` (`final-arxiv.tex` L504–506, `arXiv:2601.15531v2`)
when `\ref{a:stand_triangular}` is omitted: `(d, M, N, P, R)` satisfies `\ref{a:stand}`(i)–(v),
$A_i = \{0\}$, $B_0 = 0$ is $1$-cocoercive, yet `fbOp ... 1 (1/2)` fails conical
`η(1, 1/2)`-averagedness (it acts as `(-3) • Id`). -/
theorem errata_l_con_ave_omitting_triangular :
    let A : Fin 2 → ℝ → Set ℝ := fun _ ↦ ofFun (0 : ℝ → ℝ)
    let B : Fin 1 → ℝ → ℝ := fun _ _ ↦ 0
    (LinearMap.ker ce2StandMᵀ.mulVecLin = Submodule.span ℝ {fun _ : Fin 2 ↦ (1 : ℝ)}) ∧
      (ce2StandPᵀ *ᵥ (fun _ : Fin 2 ↦ (1 : ℝ)) = fun _ : Fin 1 ↦ (1 : ℝ)) ∧
      (ce2StandR *ᵥ (fun _ : Fin 2 ↦ (1 : ℝ)) = fun _ : Fin 1 ↦ (1 : ℝ)) ∧
      ((2 : ℝ) • Matrix.diagonal ce2StandD - ceUpperN - ceUpperNᵀ -
        ce2StandM * ce2StandMᵀ).PosSemidef ∧
      (∑ i : Fin 2, ∑ j : Fin 2, ceUpperN i j = ∑ i : Fin 2, ce2StandD i) ∧
      (1 / 2 : ℝ) * fbCocoConstant ce2StandP ce2StandR ce2StandM 1 < 2 ∧
      ¬ IsConicallyAveraged (2 * 1 / (2 - (1 / 2 : ℝ) * fbCocoConstant ce2StandP ce2StandR
        ce2StandM 1)) (fbOp ce2StandD ce2StandM ceUpperN ce2StandP ce2StandR A B 1 (1 / 2)) := by
  intro A B
  let Pinv : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if (i : ℕ) = 0 then 1 / 2 else -1 / 2
  have hPinv : ce2StandMᵀ.pinv = Pinv := by
    rw [Matrix.pinv_eq_iff_isMoorePenroseInverse]
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i; fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, ce2StandM, Pinv] <;> norm_num
    · ext i j; fin_cases i <;>
        (fin_cases j; simp [Matrix.mul_apply, Fin.sum_univ_two, ce2StandM, Pinv]; norm_num)
    · ext i j; fin_cases i; fin_cases j
      simp [Matrix.mul_apply, Fin.sum_univ_two, ce2StandM, Pinv]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, ce2StandM, Pinv] <;> norm_num
  have hK : (ce2StandPᵀ - ce2StandR) * ce2StandMᵀ.pinv = -(1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hPinv]
    ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, ce2StandP_apply,
      ce2StandR_apply, Pinv]
    norm_num
  have hmu : fbCocoConstant ce2StandP ce2StandR ce2StandM 1 = 1 := by
    rw [fbCocoConstant_def, hK, one_mul]
    have hact : ∀ u : PiLp 2 (fun _ : Fin 1 ↦ ℝ),
        kroneckerActCLM (H := ℝ) (-(1 : Matrix (Fin 1) (Fin 1) ℝ)) u = -u := fun u ↦ by
      ext i
      have hi : i = 0 := Fin.ext (by omega)
      subst hi
      simp [kroneckerActCLM_apply]
    have hn : ‖kroneckerActCLM (H := ℝ) (-(1 : Matrix (Fin 1) (Fin 1) ℝ))‖ = 1 := by
      refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
        rw [hact u, norm_neg, one_mul]) ?_
      let e0 : PiLp 2 (fun _ : Fin 1 ↦ ℝ) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
      have he0 : ‖e0‖ = 1 := by
        have hsq : ‖e0‖ ^ 2 = 1 := by rw [PiLp.norm_sq_eq_of_L2]; simp [e0]
        nlinarith [norm_nonneg e0]
      have hle := (kroneckerActCLM (H := ℝ) (-(1 : Matrix (Fin 1) (Fin 1) ℝ))).le_opNorm e0
      rwa [hact e0, norm_neg, he0, mul_one] at hle
    rw [hn, one_pow]
  have hstand := ceUpper_stand_i_to_v
  refine ⟨hstand.1, hstand.2.1, hstand.2.2.1, hstand.2.2.2.1, hstand.2.2.2.2,
    by rw [hmu]; norm_num, ?_⟩
  rw [hmu]
  intro hca
  let z1 : PiLp 2 (fun _ : Fin 1 ↦ ℝ) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have hineq := hca.2 z1 0
  have hx_eq : ∀ u : PiLp 2 (fun _ : Fin 1 ↦ ℝ),
      fbResolvent ce2StandD ce2StandM ceUpperN ce2StandP ce2StandR A B (1 / 2) u 0 = 2 * u 0 ∧
      fbResolvent ce2StandD ce2StandM ceUpperN ce2StandP ce2StandR A B (1 / 2) u 1 =
        -2 * u 0 := by
    intro u
    have h0 : fbResolvent ce2StandD ce2StandM ceUpperN ce2StandP ce2StandR A B (1 / 2) u 0 =
        2 * u 0 := by
      rw [fbResolvent_apply, fbResolventStep_def]
      have hIio0 : Finset.Iio (0 : Fin 2) = ∅ := by ext j; simp
      have hf0 : Finset.univ.filter (fun j : Fin 1 ↦ (j : ℕ) < 0) = ∅ := by ext j; simp
      simp only [hIio0, Finset.sum_empty, fbStepP_def, Fin.val_zero, hf0, add_zero, A]
      rw [resolvent_ofFun_zero (div_pos (by norm_num) (by simp [ce2StandD]))]
      simp [ce2StandD, ce2StandM, kroneckerActLp_apply]
    have h1 : fbResolvent ce2StandD ce2StandM ceUpperN ce2StandP ce2StandR A B (1 / 2) u 1 =
        -2 * u 0 := by
      rw [fbResolvent_apply, fbResolventStep_def]
      have hIio1 : Finset.Iio (1 : Fin 2) = {0} := by ext j; fin_cases j <;> simp
      have hf : Finset.univ.filter (fun j : Fin 1 ↦ (j : ℕ) < 1) = {0} := by
        ext j; fin_cases j; simp
      simp only [hIio1, Finset.sum_singleton, fbStepP_def, Fin.val_one, hf, A]
      rw [resolvent_ofFun_zero (div_pos (by norm_num) (by simp [ce2StandD]))]
      simp [ce2StandD, ce2StandM, ceUpperN, B, kroneckerActLp_apply]
    exact ⟨h0, h1⟩
  have hTz1 : fbOp ce2StandD ce2StandM ceUpperN ce2StandP ce2StandR A B 1 (1 / 2) z1 =
      WithLp.toLp 2 fun _ ↦ (-3 : ℝ) := by
    ext j
    have hj : j = 0 := Fin.ext (by omega)
    subst hj
    rw [fbOp_apply, one_smul, Fin.sum_univ_two, (hx_eq z1).1, (hx_eq z1).2]
    simp [ce2StandM, z1]
    norm_num
  have hT0 : fbOp ce2StandD ce2StandM ceUpperN ce2StandP ce2StandR A B 1 (1 / 2) 0 = 0 := by
    ext j
    have hj : j = 0 := Fin.ext (by omega)
    subst hj
    rw [fbOp_apply, PiLp.zero_apply, one_smul, zero_sub, Fin.sum_univ_two,
      (hx_eq 0).1, (hx_eq 0).2]
    simp
  have hnz1 : ‖z1 - 0‖ ^ 2 = 1 := by
    rw [sub_zero, PiLp.norm_sq_eq_of_L2]; simp [z1]
  have hnTz : ‖fbOp ce2StandD ce2StandM ceUpperN ce2StandP ce2StandR A B 1 (1 / 2) z1 -
      fbOp ce2StandD ce2StandM ceUpperN ce2StandP ce2StandR A B 1 (1 / 2) 0‖ ^ 2 = 9 := by
    rw [hTz1, hT0, sub_zero, PiLp.norm_sq_eq_of_L2]; simp; norm_num
  have hnres : ‖(z1 - fbOp ce2StandD ce2StandM ceUpperN ce2StandP ce2StandR A B 1 (1 / 2) z1) -
      (0 - fbOp ce2StandD ce2StandM ceUpperN ce2StandP ce2StandR A B 1 (1 / 2) 0)‖ ^ 2 = 16 := by
    rw [hTz1, hT0, sub_zero, sub_zero, PiLp.norm_sq_eq_of_L2]; simp [z1]; norm_num
  rw [hnTz, hnres, hnz1] at hineq
  norm_num at hineq

/-- Counterexample to Proposition `\label{l:known-e}`\ref{l:known-e-0} (`final-arxiv.tex` L527–529,
`arXiv:2601.15531v2`) when `\ref{a:stand_triangular}` is omitted: `(d, M, N, P, R)` satisfies
`\ref{a:stand}`(i)–(v), `z = -1/2` is a fixed point of `fbOp ... 1 1`, yet
`zer(A₀ + A₁ + B₀) = ∅`. -/
theorem errata_l_known_e_0_omitting_triangular :
    let A : Fin 2 → ℝ → Set ℝ := ![ofFun (0 : ℝ → ℝ), ofFun fun _ ↦ (1 : ℝ)]
    let B : Fin 1 → ℝ → ℝ := fun _ _ ↦ 0
    (LinearMap.ker ce2StandMᵀ.mulVecLin = Submodule.span ℝ {fun _ : Fin 2 ↦ (1 : ℝ)}) ∧
      (ce2StandPᵀ *ᵥ (fun _ : Fin 2 ↦ (1 : ℝ)) = fun _ : Fin 1 ↦ (1 : ℝ)) ∧
      (ce2StandR *ᵥ (fun _ : Fin 2 ↦ (1 : ℝ)) = fun _ : Fin 1 ↦ (1 : ℝ)) ∧
      ((2 : ℝ) • Matrix.diagonal ce2StandD - ceUpperN - ceUpperNᵀ -
        ce2StandM * ce2StandMᵀ).PosSemidef ∧
      (∑ i : Fin 2, ∑ j : Fin 2, ceUpperN i j = ∑ i : Fin 2, ce2StandD i) ∧
      (Function.fixedPoints
        (fbOp ce2StandD ce2StandM ceUpperN ce2StandP ce2StandR A B 1 1)).Nonempty ∧
      ¬ (zeroSet (opAdd (opSum Finset.univ A) (ofFun fun x ↦ ∑ j : Fin 1, B j x))).Nonempty := by
  intro A B
  have hstand := ceUpper_stand_i_to_v
  refine ⟨hstand.1, hstand.2.1, hstand.2.2.1, hstand.2.2.2.1, hstand.2.2.2.2, ?_, ?_⟩
  · let z : PiLp 2 (fun _ : Fin 1 ↦ ℝ) := WithLp.toLp 2 fun _ ↦ (-1 / 2 : ℝ)
    refine ⟨z, ?_⟩
    rw [mem_fixedPoints_fbOp_iff_const (posSemidef_one_col_ker ce2StandM rfl rfl)
      _ _ _ _ A B one_pos]
    refine ⟨-1, fun i ↦ ?_⟩
    have hx₀ : fbResolvent ce2StandD ce2StandM ceUpperN ce2StandP ce2StandR A B 1 z 0 = -1 := by
      rw [fbResolvent_apply, fbResolventStep_def]
      have hIio0 : Finset.Iio (0 : Fin 2) = ∅ := by ext j; simp
      have hf0 : Finset.univ.filter (fun j : Fin 1 ↦ (j : ℕ) < 0) = ∅ := by ext j; simp
      simp only [hIio0, Finset.sum_empty, fbStepP_def, Fin.val_zero, hf0, add_zero, A,
        Matrix.cons_val_zero]
      rw [resolvent_ofFun_zero (div_pos one_pos (by simp [ce2StandD]))]
      simp [ce2StandD, ce2StandM, kroneckerActLp_apply, z]
      norm_num
    have hx₁ : fbResolvent ce2StandD ce2StandM ceUpperN ce2StandP ce2StandR A B 1 z 1 = -1 := by
      rw [fbResolvent_apply, fbResolventStep_def]
      have hIio1 : Finset.Iio (1 : Fin 2) = {0} := by ext j; fin_cases j <;> simp
      have hf : Finset.univ.filter (fun j : Fin 1 ↦ (j : ℕ) < 1) = {0} := by
        ext j; fin_cases j; simp
      simp only [hIio1, Finset.sum_singleton, fbStepP_def, Fin.val_one, hf, A,
        Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [show (1 : ℝ) / ce2StandD 1 = 2 by simp [ce2StandD],
        resolvent_ofFun_const (by norm_num) _]
      simp [ce2StandD, ce2StandM, ceUpperN, B, kroneckerActLp_apply, z]
      norm_num
    fin_cases i
    · exact hx₀
    · exact hx₁
  · rintro ⟨x, u, ⟨w, hw, rfl⟩, v, rfl, h0⟩
    have hw0 : w 0 = 0 := by simpa [A] using hw 0 (Finset.mem_univ 0)
    have hw1 : w 1 = 1 := by simpa [A] using hw 1 (Finset.mem_univ 1)
    simp [Fin.sum_univ_two, hw0, hw1, B] at h0

end CounterexampleOmitTriangular

end Papers.arxiv_2601_15531
