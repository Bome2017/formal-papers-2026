module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr N. Vabishchevich, "Splitting schemes
   for problems with memory", arXiv:2606.28883, https://arxiv.org/abs/2606.28883v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_28883.ExtendedSystem

/-!
# Time Approximations and Component-Wise Splitting Schemes for Problems with Memory

This module formalizes Section 4 of P. N. Vabishchevich, *Splitting schemes for problems with
memory* (`arXiv:2606.28883`):

1. **Weighted two-level vector schemes and Theorem 2** (Section 4.1, eqs. (4.1)--(4.4)):
unconditional energy-norm stability `‖y^{n+1}‖_{B_vec}^2 ≤ ‖u^0‖_{B_vec}^2`
   for `B_vec = B_vec^* > 0`, accretive `A_vec ≥ 0`, `τ > 0`, and `σ ≥ 1/2`.
2. **Component-wise weighted schemes and Schur-complement elimination** (Section 4.1,
   eqs. (4.5)--(4.12)): equivalence of the coupled component-wise scheme (eqs. (4.5)--(4.7))
   with the vector weighted scheme on `ExtHilbert H m`, stability estimate (eq. (4.8)), and
   exact elimination of the auxiliary weights `y_i^{n+σ}` (eqs. (4.9)--(4.12)).
3. **Component-wise splitting schemes and Theorem 3** (Section 4.2, eqs. (4.13)--(4.15)):
unconditional stability for additive decompositions `A_vec = ∑_{γ=1}^d A_γ`
   with `A_γ ≥ 0` and `σ ≥ 1/2`.
4. **Specific operator decompositions** (Section 4.2, eqs. (4.16)--(4.19)):
   - two-component local/nonlocal splitting `A_vec = A_1 + A_2` and fractional-step formulas;
   - `(p + 1)`-component splitting when `A = ∑_{γ=1}^p A_γ`;
   - factorized memory operator `B = C^* C` with `C = ∑_{β=1}^q C_β`, reformulated with
     parameter-independent mass operator `diag(I, a_1 I, ..., a_m I)` and `(p + q)`-component
     splitting.

## Main declarations

* `Papers.arxiv_2606_28883.IsWeightedVectorScheme`,
  `Papers.arxiv_2606_28883.weightedVectorScheme_step`,
  `Papers.arxiv_2606_28883.weightedVectorScheme_stability`: two-level weighted scheme and
  Theorem 2 (`\label{t-2}`, eq. (4.3)).
* `Papers.arxiv_2606_28883.IsComponentWeightedMemScheme`,
  `Papers.arxiv_2606_28883.componentWeightedMemScheme_iff_vector`,
  `Papers.arxiv_2606_28883.weightedScheme_memory_stability`,
  `Papers.arxiv_2606_28883.weightedMemScheme_aux_half_eq`,
  `Papers.arxiv_2606_28883.weightedMemScheme_schur_eq`: component-wise weighted scheme
  (eqs. (4.5)--(4.8)) and Schur-complement elimination (eqs. (4.9)--(4.12)).
* `Papers.arxiv_2606_28883.IsComponentSplittingVectorScheme`,
  `Papers.arxiv_2606_28883.componentSplittingVectorScheme_stability`: component-wise splitting
  scheme and Theorem 3 (`\label{t-3}`, eq. (4.15)).
* `Papers.arxiv_2606_28883.memSplitLocalOp`, `Papers.arxiv_2606_28883.memSplitNonlocalOp`,
  `Papers.arxiv_2606_28883.memMultiSplitOp`, `Papers.arxiv_2606_28883.factorizedMassOp`,
  `Papers.arxiv_2606_28883.factorizedMainOp`, `Papers.arxiv_2606_28883.factorizedSplitOp`:
  additive operator decompositions in Section 4.2 (eqs. (4.16)--(4.19)).

## Source correspondence

* `split-mem.tex` (`arXiv:2606.28883`):
  - Section 4.1, eqs. (4.1)--(4.4), Theorem 2: `IsWeightedVectorScheme`,
    `weightedVectorScheme_step`, `weightedVectorScheme_energyNorm_le`,
    `weightedVectorScheme_stability`.
  - Section 4.1, eqs. (4.5)--(4.12): `IsComponentWeightedMemScheme`,
    `componentWeightedMemScheme_iff_vector`, `weightedScheme_memory_stability`,
    `componentWeightedMemScheme_iff_halfForm`, `weightedMemScheme_aux_half_eq`,
    `schurComplementOp`, `weightedMemScheme_schur_eq`, `weightedMemScheme_recover_fst`,
    `weightedMemScheme_recover_snd`.
  - Section 4.2, eqs. (4.13)--(4.15), Theorem 3:
    `IsComponentSplittingVectorScheme`, `componentSplittingVectorScheme_substep_le`,
    `componentSplittingVectorScheme_last_stability`, `componentSplittingVectorScheme_stability`.
  - Section 4.2, lines 551--611: `memSplitLocalOp`, `memSplitNonlocalOp`,
    `memSplitLocalOp_add_memSplitNonlocalOp`, `memSplitLocalOp_isAccretive`,
    `memSplitNonlocalOp_isAccretive`, `IsTwoStageMemSplitting`, `twoStageMemSplitting_iff_vector`,
    `twoStageMemSplitting_stability`, `memMultiSplitOp`, `sum_memMultiSplitOp`,
    `memMultiSplitOp_isAccretive`.
  - Section 4.2, eqs. (4.16)--(4.19) and lines 666--680: `factorizedMassOp`,
    `factorizedMassOp_isStrictlyPositive`, `factorizedMainOp`, `factorizedMainOp_inner_self`,
    `factorizedMainOp_isAccretive`, `factorizedSplitOp`, `sum_factorizedSplitOp`,
    `factorizedSplitOp_isAccretive`, `factorizedComponentSplitting_stability`.

## Formalization Notes

* Eq. (4.12) (Section 4.1, lines 495--500) omits a second factor of `σ τ` in the `B` term and
  writes `y^n + χ^n` with `χ^n = y^n - ∑_{i=1}^m a_i B χ_i^n` (which would yield `2 y^n` on the
  right-hand side). Substituting eq. (4.11) into eq. (4.9) yields the exact Schur-complement
  equation `(I + σ τ A + σ^2 τ^2 (∑_{i=1}^m a_i r_i) B) y^{n+σ} = y^n - σ τ ∑_{i=1}^m a_i B χ_i^n`
  proved in `weightedMemScheme_schur_eq`.
-/

public section

noncomputable section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2606_28883

/-! ### Section 4.1: Weighted two-level vector schemes and Theorem 2 -/

section WeightedVectorScheme

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Two-level weighted operator-difference scheme on a Hilbert space `E` (eqs. (4.1)--(4.2)):
`B_vec ((y^{n+1} - y^n) / τ) + A_vec (σ y^{n+1} + (1 - σ) y^n) = 0` with `y^0 = u₀`. -/
def IsWeightedVectorScheme (Bvec Avec : E →L[ℝ] E) (u₀ : E) (τ σ : ℝ) (y : ℕ → E) : Prop :=
  y 0 = u₀ ∧ ∀ n : ℕ,
    Bvec ((τ⁻¹) • (y (n + 1) - y n)) + Avec (σ • y (n + 1) + (1 - σ) • y n) = 0

theorem isWeightedVectorScheme_def (Bvec Avec : E →L[ℝ] E) (u₀ : E) (τ σ : ℝ) (y : ℕ → E) :
    IsWeightedVectorScheme Bvec Avec u₀ τ σ y ↔
      y 0 = u₀ ∧ ∀ n : ℕ,
        Bvec ((τ⁻¹) • (y (n + 1) - y n)) + Avec (σ • y (n + 1) + (1 - σ) • y n) = 0 :=
  Iff.rfl

/-- Single-step energy-norm contraction for the two-level weighted scheme (eq. (4.4)):
if `B_vec = B_vec^* > 0`, `A_vec ≥ 0`, `τ > 0`, `σ ≥ 1/2`, and
`B_vec (τ⁻¹ • (y₁ - y₀)) + A_vec (σ • y₁ + (1 - σ) • y₀) = 0`,
then `‖y₁‖_{B_vec} ≤ ‖y₀‖_{B_vec}`. -/
theorem weightedVectorScheme_step [CompleteSpace E] {Bvec Avec : E →L[ℝ] E}
    (hB : IsStrictlyPositive Bvec) (hA : IsAccretive Avec) {τ σ : ℝ} (hτ : 0 < τ)
    (hσ : (1 / 2 : ℝ) ≤ σ) {y₀ y₁ : E}
    (heq : Bvec ((τ⁻¹) • (y₁ - y₀)) + Avec (σ • y₁ + (1 - σ) • y₀) = 0) :
    Bvec.energyNorm y₁ ≤ Bvec.energyNorm y₀ := by
  set w := σ • y₁ + (1 - σ) • y₀
  have hinner_eq : τ⁻¹ * ⟪Bvec (y₁ - y₀), w⟫ + ⟪Avec w, w⟫ = 0 := by
    have h := congrArg (fun z : E ↦ ⟪z, w⟫) heq
    simpa [map_smul, inner_add_left, inner_smul_left, RCLike.conj_to_real] using h
  have hAw : 0 ≤ ⟪Avec w, w⟫ := isAccretive_def.mp hA w
  have hmul_nonpos : τ⁻¹ * ⟪Bvec (y₁ - y₀), w⟫ ≤ 0 := by linarith
  have hτinv_pos : 0 < τ⁻¹ := inv_pos.mpr hτ
  have hB_nonpos : ⟪Bvec (y₁ - y₀), w⟫ ≤ 0 := nonpos_of_mul_nonpos_right hmul_nonpos hτinv_pos
  exact energyNorm_le_of_weighted_inner_nonpos hB hσ hB_nonpos

/-- Unconditional energy-norm stability bound `‖y^{n+1}‖_{B_vec} ≤ ‖u₀‖_{B_vec}` for the
two-level weighted scheme (eqs. (4.1)--(4.2)) when `B_vec = B_vec^* > 0`, `A_vec ≥ 0`, `τ > 0`,
and `σ ≥ 1/2`. -/
theorem weightedVectorScheme_energyNorm_le [CompleteSpace E] {Bvec Avec : E →L[ℝ] E}
    (hB : IsStrictlyPositive Bvec) (hA : IsAccretive Avec) {u₀ : E} {τ σ : ℝ} (hτ : 0 < τ)
    (hσ : (1 / 2 : ℝ) ≤ σ) {y : ℕ → E} (hy : IsWeightedVectorScheme Bvec Avec u₀ τ σ y)
    (n : ℕ) :
    Bvec.energyNorm (y (n + 1)) ≤ Bvec.energyNorm u₀ := by
  induction n with
  | zero =>
    rw [← hy.1]
    exact weightedVectorScheme_step hB hA hτ hσ (hy.2 0)
  | succ m ih =>
    exact le_trans (weightedVectorScheme_step hB hA hτ hσ (hy.2 (m + 1))) ih

/-- **Theorem 2** (`\label{t-2}`, eq. (4.3), Section 4.1): under conditions `B_vec = B_vec^* > 0`
and `A_vec ≥ 0`, the two-level weighted scheme (eqs. (4.1)--(4.2)) is unconditionally stable for
`σ ≥ 1/2` and satisfies `‖y^{n+1}‖_{B_vec}^2 ≤ ‖u₀‖_{B_vec}^2` for all `n`. -/
theorem weightedVectorScheme_stability [CompleteSpace E] {Bvec Avec : E →L[ℝ] E}
    (hB : IsStrictlyPositive Bvec) (hA : IsAccretive Avec) {u₀ : E} {τ σ : ℝ} (hτ : 0 < τ)
    (hσ : (1 / 2 : ℝ) ≤ σ) {y : ℕ → E} (hy : IsWeightedVectorScheme Bvec Avec u₀ τ σ y)
    (n : ℕ) :
    Bvec.energyNorm (y (n + 1)) ^ 2 ≤ Bvec.energyNorm u₀ ^ 2 := by
  have hle := weightedVectorScheme_energyNorm_le hB hA hτ hσ hy n
  exact pow_le_pow_left₀ (Bvec.energyNorm_nonneg _) hle 2

end WeightedVectorScheme

/-! ### Section 4.1: Component-wise weighted scheme and Schur-complement elimination -/

section ComponentWeightedScheme

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Component-wise two-level weighted difference scheme (eqs. (4.5)--(4.7)) for the extended
local memory system:
- `(y^{n+1} - y^n) / τ + A y^{n+σ} + ∑_{i=1}^m a_i B y_i^{n+σ} = 0`,
- `(y_i^{n+1} - y_i^n) / τ + b_i y_i^{n+σ} - y^{n+σ} = 0`,
- `y^0 = u₀`, `y_i^0 = 0`. -/
def IsComponentWeightedMemScheme {m : ℕ} (A B : H →L[ℝ] H) (a b : Fin m → ℝ) (u₀ : H)
    (τ σ : ℝ) (y : ℕ → H) (yi : Fin m → ℕ → H) : Prop :=
  y 0 = u₀ ∧
  (∀ i : Fin m, yi i 0 = 0) ∧
  ∀ n : ℕ,
    ((τ⁻¹) • (y (n + 1) - y n) + A (σ • y (n + 1) + (1 - σ) • y n) +
        ∑ i : Fin m, a i • B (σ • yi i (n + 1) + (1 - σ) • yi i n) = 0) ∧
    ∀ i : Fin m,
      (τ⁻¹) • (yi i (n + 1) - yi i n) + b i • (σ • yi i (n + 1) + (1 - σ) • yi i n) -
        (σ • y (n + 1) + (1 - σ) • y n) = 0

/-- Equivalence between the component-wise weighted scheme (eqs. (4.5)--(4.7)) and the vector
weighted scheme (eqs. (4.1)--(4.2)) on `ExtHilbert H m` when `B = B^* > 0` and `a_i > 0`. -/
theorem componentWeightedMemScheme_iff_vector {m : ℕ} {A B : H →L[ℝ] H}
    (hB : IsStrictlyPositive B) {a b : Fin m → ℝ} (ha : ∀ i, 0 < a i)
    (u₀ : H) (τ σ : ℝ) (y : ℕ → H) (yi : Fin m → ℕ → H) :
    IsComponentWeightedMemScheme A B a b u₀ τ σ y yi ↔
      IsWeightedVectorScheme (extMassOp B a) (extMainOp A B a b) (initVecState u₀) τ σ
        (fun n ↦ mkVecState (y n) (fun i ↦ yi i n)) := by
  constructor
  · rintro ⟨hy0, hyi0, hstep⟩
    refine ⟨?_, fun n ↦ ?_⟩
    · apply extHilbert_ext
      · exact hy0
      · intro i
        exact hyi0 i
    · rcases hstep n with ⟨h1, h2⟩
      apply extHilbert_ext
      · simp only [WithLp.ofLp_add, Prod.fst_add, extMassOp_fst, extMainOp_fst,
          WithLp.ofLp_smul, WithLp.ofLp_sub, WithLp.ofLp_zero, Prod.fst_zero]
        rw [← add_assoc]
        exact h1
      · intro i
        simp only [WithLp.ofLp_add, Prod.snd_add, Pi.add_apply,
          extMassOp_snd, extMainOp_snd, WithLp.ofLp_smul,
          WithLp.ofLp_sub, WithLp.ofLp_zero, Prod.snd_zero, Pi.zero_apply]
        have hB2i : a i • B ((τ⁻¹) • (yi i (n + 1) - yi i n)) +
            a i • B (b i • (σ • yi i (n + 1) + (1 - σ) • yi i n)) -
            a i • B (σ • y (n + 1) + (1 - σ) • y n) = 0 := by
          have h0 := congrArg (fun z : H ↦ a i • B z) (h2 i)
          simpa only [map_sub, map_add, smul_sub, smul_add, map_zero, smul_zero] using h0
        have hbi : a i • B (b i • (σ • yi i (n + 1) + (1 - σ) • yi i n)) =
            (a i * b i) • B (σ • yi i (n + 1) + (1 - σ) • yi i n) := by
          rw [map_smul, smul_smul]
        rw [hbi] at hB2i
        calc a i • B (τ⁻¹ • (yi i (n + 1) - yi i n)) +
              (-(a i • B (σ • y (n + 1) + (1 - σ) • y n)) +
                (a i * b i) • B (σ • yi i (n + 1) + (1 - σ) • yi i n))
            = a i • B (τ⁻¹ • (yi i (n + 1) - yi i n)) +
                (a i * b i) • B (σ • yi i (n + 1) + (1 - σ) • yi i n) -
                a i • B (σ • y (n + 1) + (1 - σ) • y n) := by module
          _ = 0 := hB2i
  · rintro ⟨hinit, hvec⟩
    refine ⟨?_, fun i ↦ ?_, fun n ↦ ⟨?_, fun i ↦ ?_⟩⟩
    · exact congrArg (fun x : ExtHilbert H m ↦ x.ofLp.1) hinit
    · exact congrArg (fun x : ExtHilbert H m ↦ x.ofLp.2.ofLp i) hinit
    · have heq1 := congrArg (fun x : ExtHilbert H m ↦ x.ofLp.1) (hvec n)
      simp only [WithLp.ofLp_add, Prod.fst_add, extMassOp_fst, extMainOp_fst,
        WithLp.ofLp_smul, WithLp.ofLp_sub, WithLp.ofLp_zero, Prod.fst_zero] at heq1
      rwa [add_assoc]
    · have heq2 := congrArg (fun x : ExtHilbert H m ↦ x.ofLp.2.ofLp i) (hvec n)
      simp only [WithLp.ofLp_add, Prod.snd_add, Pi.add_apply,
        extMassOp_snd, extMainOp_snd, WithLp.ofLp_smul,
        WithLp.ofLp_sub, WithLp.ofLp_zero, Prod.snd_zero, Pi.zero_apply] at heq2
      have hB_eq : B ((τ⁻¹) • (yi i (n + 1) - yi i n) +
          b i • (σ • yi i (n + 1) + (1 - σ) • yi i n) -
          (σ • y (n + 1) + (1 - σ) • y n)) = 0 := by
        have hscale : a i • B ((τ⁻¹) • (yi i (n + 1) - yi i n) +
            b i • (σ • yi i (n + 1) + (1 - σ) • yi i n) -
            (σ • y (n + 1) + (1 - σ) • y n)) = 0 := by
          have hbi : a i • B (b i • (σ • yi i (n + 1) + (1 - σ) • yi i n)) =
              (a i * b i) • B (σ • yi i (n + 1) + (1 - σ) • yi i n) := by
            rw [map_smul, smul_smul]
          rw [map_sub, map_add, smul_sub, smul_add, hbi]
          calc a i • B (τ⁻¹ • (yi i (n + 1) - yi i n)) +
                (a i * b i) • B (σ • yi i (n + 1) + (1 - σ) • yi i n) -
                a i • B (σ • y (n + 1) + (1 - σ) • y n)
              = a i • B (τ⁻¹ • (yi i (n + 1) - yi i n)) +
                  (-(a i • B (σ • y (n + 1) + (1 - σ) • y n)) +
                    (a i * b i) • B (σ • yi i (n + 1) + (1 - σ) • yi i n)) := by module
            _ = 0 := heq2
        rcases smul_eq_zero.mp hscale with ha0 | h0
        · exact absurd ha0 (ne_of_gt (ha i))
        · exact h0
      exact hB.injective (hB_eq.trans (map_zero B).symm)

/-- Discrete energy stability estimate (eq. (4.8), Section 4.1) for the component-wise weighted
scheme (eqs. (4.5)--(4.7)): for `A ≥ 0`, `B = B^* > 0`, `a_i > 0`, `b_i ≥ 0`, `τ > 0`, and
`σ ≥ 1/2`, `‖y^{n+1}‖^2 + ∑_{i=1}^m a_i ‖y_i^{n+1}‖_B^2 ≤ ‖u₀‖^2`. -/
theorem weightedScheme_memory_stability [CompleteSpace H] {m : ℕ} {A B : H →L[ℝ] H}
    (hA : IsAccretive A) (hB : IsStrictlyPositive B) {a b : Fin m → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 ≤ b i) {u₀ : H} {τ σ : ℝ} (hτ : 0 < τ)
    (hσ : (1 / 2 : ℝ) ≤ σ) {y : ℕ → H} {yi : Fin m → ℕ → H}
    (hscheme : IsComponentWeightedMemScheme A B a b u₀ τ σ y yi) (n : ℕ) :
    ‖y (n + 1)‖ ^ 2 + ∑ i : Fin m, a i * B.energyNorm (yi i (n + 1)) ^ 2 ≤ ‖u₀‖ ^ 2 := by
  have hvec := (componentWeightedMemScheme_iff_vector hB ha u₀ τ σ y yi).mp hscheme
  have hest := weightedVectorScheme_stability
    (extMassOp_isStrictlyPositive hB ha)
    (extMainOp_isAccretive hA hB.isSymmetric hB.isAccretive (fun i ↦ le_of_lt (ha i)) hb)
    hτ hσ hvec n
  rw [extMassOp_energyNorm_sq hB ha, extMassOp_energyNorm_init_sq hB ha] at hest
  simpa only [mkVecState_fst, mkVecState_snd] using hest

private lemma half_diff_div_sigma_tau {σ τ : ℝ} (hσ : σ ≠ 0) (y0 y1 : H) :
    ((σ * τ)⁻¹) • ((σ • y1 + (1 - σ) • y0) - y0) = (τ⁻¹) • (y1 - y0) := by
  have hdiff : (σ • y1 + (1 - σ) • y0) - y0 = σ • (y1 - y0) := by module
  have hcoeff : σ⁻¹ * τ⁻¹ * σ = τ⁻¹ := by
    rw [mul_comm σ⁻¹ τ⁻¹, mul_assoc, inv_mul_cancel₀ hσ, mul_one]
  rw [hdiff, smul_smul, mul_inv, hcoeff]

/-- Equivalence between the step equations (4.5)--(4.6) and their `y^{n+σ}` formulation
(eqs. (4.9)--(4.10)) for `σ ≠ 0`. -/
theorem componentWeightedMemScheme_iff_halfForm {m : ℕ} (A B : H →L[ℝ] H) (a b : Fin m → ℝ)
    {τ σ : ℝ} (hσ : σ ≠ 0) (y0 y1 : H) (yi0 yi1 : Fin m → H) :
    let y_half := σ • y1 + (1 - σ) • y0
    let yi_half : Fin m → H := fun i ↦ σ • yi1 i + (1 - σ) • yi0 i
    (((τ⁻¹) • (y1 - y0) + A y_half + ∑ i : Fin m, a i • B (yi_half i) = 0) ∧
        ∀ i : Fin m, (τ⁻¹) • (yi1 i - yi0 i) + b i • (yi_half i) - y_half = 0) ↔
      ((((σ * τ)⁻¹) • (y_half - y0) + A y_half + ∑ i : Fin m, a i • B (yi_half i) = 0) ∧
        ∀ i : Fin m, ((σ * τ)⁻¹) • (yi_half i - yi0 i) + b i • (yi_half i) - y_half = 0) := by
  dsimp only
  simp only [half_diff_div_sigma_tau hσ]

/-- Elimination of the auxiliary weighted variable `y_i^{n+σ}` from eq. (4.10) to obtain
eq. (4.11): `y_i^{n+σ} = σ τ r_i y^{n+σ} + χ_i^n` where `r_i = (1 + σ b_i τ)⁻¹` and
`χ_i^n = r_i y_i^n`. -/
theorem weightedMemScheme_aux_half_eq {σ τ bi : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hb : 0 ≤ bi)
    {y_half yi0 yi_half : H}
    (heq : ((σ * τ)⁻¹) • (yi_half - yi0) + bi • yi_half - y_half = 0) :
    let r := (1 + σ * bi * τ)⁻¹
    let χi := r • yi0
    yi_half = (σ * τ * r) • y_half + χi := by
  dsimp only
  have hστ_pos : 0 < σ * τ := mul_pos hσ hτ
  have hστ_ne : σ * τ ≠ 0 := ne_of_gt hστ_pos
  have hden_pos : 0 < 1 + σ * bi * τ := by
    have : 0 ≤ σ * bi * τ := mul_nonneg (mul_nonneg (le_of_lt hσ) hb) (le_of_lt hτ)
    linarith
  have hden_ne : 1 + σ * bi * τ ≠ 0 := ne_of_gt hden_pos
  have hmul : (σ * τ) • (((σ * τ)⁻¹) • (yi_half - yi0) + bi • yi_half - y_half) = 0 := by
    rw [heq, smul_zero]
  rw [smul_sub, smul_add, smul_smul, mul_inv_cancel₀ hστ_ne, one_smul, smul_smul] at hmul
  have hlin : (1 + σ * bi * τ) • yi_half = (σ * τ) • y_half + yi0 := by
    calc (1 + σ * bi * τ) • yi_half
        = ((yi_half - yi0) + (σ * τ * bi) • yi_half - (σ * τ) • y_half) +
            ((σ * τ) • y_half + yi0) := by module
      _ = (σ * τ) • y_half + yi0 := by rw [hmul, zero_add]
  calc yi_half = (1 + σ * bi * τ)⁻¹ • ((1 + σ * bi * τ) • yi_half) := by
        rw [inv_smul_smul₀ hden_ne]
    _ = (1 + σ * bi * τ)⁻¹ • ((σ * τ) • y_half + yi0) := by rw [hlin]
    _ = (σ * τ * (1 + σ * bi * τ)⁻¹) • y_half + (1 + σ * bi * τ)⁻¹ • yi0 := by
        rw [smul_add, smul_smul]
        congr 2
        ring

/-- Schur-complement operator `I + σ τ A + σ^2 τ^2 (∑_{i=1}^m a_i r_i) B` arising when
eliminating the auxiliary equations (4.10) into (4.9). -/
@[expose]
def schurComplementOp {m : ℕ} (A B : H →L[ℝ] H) (a b : Fin m → ℝ) (τ σ : ℝ) : H →L[ℝ] H :=
  ContinuousLinearMap.id ℝ H + (σ * τ) • A +
    (σ ^ 2 * τ ^ 2 * ∑ i : Fin m, a i * (1 + σ * b i * τ)⁻¹) • B

theorem schurComplementOp_def {m : ℕ} (A B : H →L[ℝ] H) (a b : Fin m → ℝ) (τ σ : ℝ) :
    schurComplementOp A B a b τ σ =
      ContinuousLinearMap.id ℝ H + (σ * τ) • A +
        (σ ^ 2 * τ ^ 2 * ∑ i : Fin m, a i * (1 + σ * b i * τ)⁻¹) • B :=
  rfl

@[simp]
theorem schurComplementOp_apply {m : ℕ} (A B : H →L[ℝ] H) (a b : Fin m → ℝ) (τ σ : ℝ) (x : H) :
    schurComplementOp A B a b τ σ x =
      x + (σ * τ) • A x +
        (σ ^ 2 * τ ^ 2 * ∑ i : Fin m, a i * (1 + σ * b i * τ)⁻¹) • B x :=
  rfl

/-- Coercivity lower bound `‖x‖^2 ≤ ⟪schurComplementOp A B a b τ σ x, x⟫` for `A ≥ 0`, `B ≥ 0`,
`a_i ≥ 0`, `b_i ≥ 0`, `τ > 0`, and `σ > 0`, ensuring unique solvability of the reduced step
system. -/
theorem schurComplementOp_inner_ge {m : ℕ} {A B : H →L[ℝ] H} (hA : IsAccretive A)
    (hB : IsAccretive B) {a b : Fin m → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (x : H) :
    ‖x‖ ^ 2 ≤ ⟪schurComplementOp A B a b τ σ x, x⟫ := by
  simp only [schurComplementOp_apply, inner_add_left, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq]
  have h1 : 0 ≤ (σ * τ) * ⟪A x, x⟫ :=
    mul_nonneg (mul_nonneg (le_of_lt hσ) (le_of_lt hτ)) (isAccretive_def.mp hA x)
  have hsum_nonneg : 0 ≤ ∑ i : Fin m, a i * (1 + σ * b i * τ)⁻¹ := by
    refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha i) (inv_nonneg.mpr ?_)
    have : 0 ≤ σ * b i * τ := mul_nonneg (mul_nonneg (le_of_lt hσ) (hb i)) (le_of_lt hτ)
    linarith
  have h2 : 0 ≤ (σ ^ 2 * τ ^ 2 * ∑ i : Fin m, a i * (1 + σ * b i * τ)⁻¹) * ⟪B x, x⟫ :=
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg σ) (sq_nonneg τ)) hsum_nonneg)
      (isAccretive_def.mp hB x)
  linarith

/-- Injectivity of the Schur-complement operator `schurComplementOp A B a b τ σ`. -/
theorem schurComplementOp_injective {m : ℕ} {A B : H →L[ℝ] H} (hA : IsAccretive A)
    (hB : IsAccretive B) {a b : Fin m → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) :
    Function.Injective (schurComplementOp A B a b τ σ) := by
  rw [injective_iff_map_eq_zero (schurComplementOp A B a b τ σ)]
  intro x hx
  have hle := schurComplementOp_inner_ge hA hB ha hb hτ hσ x
  rw [hx, inner_zero_left] at hle
  have hnorm0 : ‖x‖ = 0 := by nlinarith [norm_nonneg x]
  exact norm_eq_zero.mp hnorm0

/-- Exact Schur-complement equation (repaired eq. (4.12), Section 4.1): substituting eq. (4.11)
into eq. (4.9) yields
`(I + σ τ A + σ^2 τ^2 (∑_{i=1}^m a_i r_i) B) y^{n+σ} = y^n - σ τ ∑_{i=1}^m a_i B χ_i^n`. -/
theorem weightedMemScheme_schur_eq {m : ℕ} (A B : H →L[ℝ] H) (a b : Fin m → ℝ)
    {τ σ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hb : ∀ i, 0 ≤ b i)
    {y0 y_half : H} {yi0 yi_half : Fin m → H}
    (heq1 : ((σ * τ)⁻¹) • (y_half - y0) + A y_half + ∑ i : Fin m, a i • B (yi_half i) = 0)
    (heq2 : ∀ i : Fin m, ((σ * τ)⁻¹) • (yi_half i - yi0 i) + b i • (yi_half i) - y_half = 0) :
    let r : Fin m → ℝ := fun i ↦ (1 + σ * b i * τ)⁻¹
    let χi : Fin m → H := fun i ↦ r i • yi0 i
    schurComplementOp A B a b τ σ y_half = y0 - (σ * τ) • ∑ i : Fin m, a i • B (χi i) := by
  dsimp only
  have hστ_ne : σ * τ ≠ 0 := ne_of_gt (mul_pos hσ hτ)
  have haux : ∀ i : Fin m,
      yi_half i = (σ * τ * (1 + σ * b i * τ)⁻¹) • y_half + (1 + σ * b i * τ)⁻¹ • yi0 i :=
    fun i ↦ weightedMemScheme_aux_half_eq hσ hτ (hb i) (heq2 i)
  have hmul : (σ * τ) •
      (((σ * τ)⁻¹) • (y_half - y0) + A y_half + ∑ i : Fin m, a i • B (yi_half i)) = 0 := by
    rw [heq1, smul_zero]
  rw [smul_add, smul_add, smul_smul, mul_inv_cancel₀ hστ_ne, one_smul] at hmul
  have hsum_expand :
      (σ * τ) • ∑ i : Fin m, a i • B (yi_half i) =
        (σ ^ 2 * τ ^ 2 * ∑ i : Fin m, a i * (1 + σ * b i * τ)⁻¹) • B y_half +
          (σ * τ) • ∑ i : Fin m, a i • B ((1 + σ * b i * τ)⁻¹ • yi0 i) := by
    have hterm (i : Fin m) :
        a i • B (yi_half i) =
          (a i * (σ * τ * (1 + σ * b i * τ)⁻¹)) • B y_half +
            a i • B ((1 + σ * b i * τ)⁻¹ • yi0 i) := by
      rw [haux i, map_add, map_smul, smul_add, smul_smul]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_smul, smul_add, smul_smul]
    congr 2
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum_expand] at hmul
  simp only [schurComplementOp_apply]
  calc y_half + (σ * τ) • A y_half +
        (σ ^ 2 * τ ^ 2 * ∑ i : Fin m, a i * (1 + σ * b i * τ)⁻¹) • B y_half
      = ((y_half - y0) + (σ * τ) • A y_half +
          ((σ ^ 2 * τ ^ 2 * ∑ i : Fin m, a i * (1 + σ * b i * τ)⁻¹) • B y_half +
            (σ * τ) • ∑ i : Fin m, a i • B ((1 + σ * b i * τ)⁻¹ • yi0 i))) +
          (y0 - (σ * τ) • ∑ i : Fin m, a i • B ((1 + σ * b i * τ)⁻¹ • yi0 i)) := by module
    _ = y0 - (σ * τ) • ∑ i : Fin m, a i • B ((1 + σ * b i * τ)⁻¹ • yi0 i) := by
        rw [hmul, zero_add]

/-- Recovery of the main state `y^{n+1}` from `y^{n+σ}` and `y^n` (line 506):
`y^{n+1} = σ⁻¹ (y^{n+σ} - (1 - σ) y^n)` for `σ ≠ 0`. -/
theorem weightedMemScheme_recover_fst {σ : ℝ} (hσ : σ ≠ 0) (y0 y1 : H) :
    y1 = σ⁻¹ • ((σ • y1 + (1 - σ) • y0) - (1 - σ) • y0) := by
  have hsub : (σ • y1 + (1 - σ) • y0) - (1 - σ) • y0 = σ • y1 := by module
  rw [hsub, inv_smul_smul₀ hσ]

/-- Recovery of each auxiliary state `y_i^{n+1}` from `y_i^{n+σ}` and `y_i^n` (line 507):
`y_i^{n+1} = σ⁻¹ (y_i^{n+σ} - (1 - σ) y_i^n)` for `σ ≠ 0`. -/
theorem weightedMemScheme_recover_snd {m : ℕ} {σ : ℝ} (hσ : σ ≠ 0)
    (yi0 yi1 : Fin m → H) (i : Fin m) :
    yi1 i = σ⁻¹ • ((σ • yi1 i + (1 - σ) • yi0 i) - (1 - σ) • yi0 i) :=
  weightedMemScheme_recover_fst hσ (yi0 i) (yi1 i)

end ComponentWeightedScheme

/-! ### Section 4.2: Component-wise splitting schemes and Theorem 3 -/

section ComponentSplittingScheme

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Component-wise splitting scheme on a Hilbert space `E` for an additive decomposition
`A_vec = ∑_{γ=1}^d A_γ` (eqs. (4.13)--(4.14)):
`B_vec ((y^{n + γ/d} - y^{n + (γ-1)/d}) / τ) + A_γ (σ y^{n + γ/d} + (1 - σ) y^{n + (γ-1)/d}) = 0`,
with `y^{n+1, 0} = y^{n, d}` and `y^{0, 0} = u₀`. -/
def IsComponentSplittingVectorScheme {d : ℕ} (Bvec : E →L[ℝ] E) (Avec : Fin d → E →L[ℝ] E)
    (u₀ : E) (τ σ : ℝ) (y : ℕ → Fin (d + 1) → E) : Prop :=
  y 0 0 = u₀ ∧
  (∀ n : ℕ, y (n + 1) 0 = y n ⟨d, Nat.lt_succ_self d⟩) ∧
  ∀ (n : ℕ) (γ : Fin d),
    Bvec ((τ⁻¹) • (y n γ.succ - y n γ.castSucc)) +
      Avec γ (σ • y n γ.succ + (1 - σ) • y n γ.castSucc) = 0

/-- Single fractional-step contraction `‖y^{n + γ/d}‖_{B_vec} ≤ ‖y^{n + (γ-1)/d}‖_{B_vec}`
(line 543) for `B_vec = B_vec^* > 0`, `A_γ ≥ 0`, `τ > 0`, and `σ ≥ 1/2`. -/
theorem componentSplittingVectorScheme_substep_le [CompleteSpace E] {d : ℕ}
    {Bvec : E →L[ℝ] E} {Avec : Fin d → E →L[ℝ] E} (hB : IsStrictlyPositive Bvec)
    (hA : ∀ γ : Fin d, IsAccretive (Avec γ)) {u₀ : E} {τ σ : ℝ} (hτ : 0 < τ)
    (hσ : (1 / 2 : ℝ) ≤ σ) {y : ℕ → Fin (d + 1) → E}
    (hy : IsComponentSplittingVectorScheme Bvec Avec u₀ τ σ y) (n : ℕ) (γ : Fin d) :
    Bvec.energyNorm (y n γ.succ) ≤ Bvec.energyNorm (y n γ.castSucc) :=
  weightedVectorScheme_step hB (hA γ) hτ hσ (hy.2.2 n γ)

/-- End-of-step stability estimate `‖y^{n, d}‖_{B_vec}^2 ≤ ‖u₀‖_{B_vec}^2` for the
component-wise splitting scheme (eqs. (4.13)--(4.14)). -/
theorem componentSplittingVectorScheme_last_stability [CompleteSpace E] {d : ℕ}
    {Bvec : E →L[ℝ] E} {Avec : Fin d → E →L[ℝ] E} (hB : IsStrictlyPositive Bvec)
    (hA : ∀ γ : Fin d, IsAccretive (Avec γ)) {u₀ : E} {τ σ : ℝ} (hτ : 0 < τ)
    (hσ : (1 / 2 : ℝ) ≤ σ) {y : ℕ → Fin (d + 1) → E}
    (hy : IsComponentSplittingVectorScheme Bvec Avec u₀ τ σ y) (n : ℕ) :
    Bvec.energyNorm (y n ⟨d, Nat.lt_succ_self d⟩) ^ 2 ≤ Bvec.energyNorm u₀ ^ 2 := by
  have hlevel : ∀ k : ℕ,
      Bvec.energyNorm (y k ⟨d, Nat.lt_succ_self d⟩) ≤ Bvec.energyNorm (y k 0) := by
    intro k
    have hchain : ∀ (j : ℕ) (hj : j ≤ d),
        Bvec.energyNorm (y k ⟨j, Nat.lt_succ_of_le hj⟩) ≤ Bvec.energyNorm (y k 0) := by
      intro j
      induction j with
      | zero => intro _; exact le_rfl
      | succ j ih =>
        intro hj
        have hj' : j < d := Nat.lt_of_succ_le hj
        exact le_trans
          (componentSplittingVectorScheme_substep_le hB hA hτ hσ hy k ⟨j, hj'⟩)
          (ih (Nat.le_of_lt hj'))
    exact hchain d le_rfl
  have hnorm_le : ∀ m : ℕ,
      Bvec.energyNorm (y m ⟨d, Nat.lt_succ_self d⟩) ≤ Bvec.energyNorm u₀ := by
    intro m
    induction m with
    | zero =>
      rw [← hy.1]
      exact hlevel 0
    | succ k ih =>
      calc Bvec.energyNorm (y (k + 1) ⟨d, Nat.lt_succ_self d⟩)
          ≤ Bvec.energyNorm (y (k + 1) 0) := hlevel (k + 1)
        _ = Bvec.energyNorm (y k ⟨d, Nat.lt_succ_self d⟩) := by rw [hy.2.1 k]
        _ ≤ Bvec.energyNorm u₀ := ih
  exact pow_le_pow_left₀ (Bvec.energyNorm_nonneg _) (hnorm_le n) 2

/-- **Theorem 3** (`\label{t-3}`, eq. (4.15), Section 4.2): the component-wise splitting scheme
(eqs. (4.13)--(4.14)) with `B_vec = B_vec^* > 0` and `A_γ ≥ 0` (`γ = 1, ..., d`) is
unconditionally stable for `σ ≥ 1/2` and satisfies `‖y^{n+1}‖_{B_vec}^2 ≤ ‖u₀‖_{B_vec}^2`. -/
theorem componentSplittingVectorScheme_stability [CompleteSpace E] {d : ℕ}
    {Bvec : E →L[ℝ] E} {Avec : Fin d → E →L[ℝ] E} (hB : IsStrictlyPositive Bvec)
    (hA : ∀ γ : Fin d, IsAccretive (Avec γ)) {u₀ : E} {τ σ : ℝ} (hτ : 0 < τ)
    (hσ : (1 / 2 : ℝ) ≤ σ) {y : ℕ → Fin (d + 1) → E}
    (hy : IsComponentSplittingVectorScheme Bvec Avec u₀ τ σ y) (n : ℕ) :
    Bvec.energyNorm (y (n + 1) 0) ^ 2 ≤ Bvec.energyNorm u₀ ^ 2 := by
  rw [hy.2.1 n]
  exact componentSplittingVectorScheme_last_stability hB hA hτ hσ hy n

end ComponentSplittingScheme

/-! ### Section 4.2: Two-component and `(p + 1)`-component memory splittings -/

section MemoryOperatorSplittings

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Local operator part `A_1 = diag(A, 0, ..., 0)` in the two-component memory splitting
(line 553). -/
@[expose]
def memSplitLocalOp {m : ℕ} (A : H →L[ℝ] H) : ExtHilbert H m →L[ℝ] ExtHilbert H m :=
  extDiagOp A 0

theorem memSplitLocalOp_def {m : ℕ} (A : H →L[ℝ] H) :
    memSplitLocalOp (m := m) A = extDiagOp A 0 :=
  rfl

@[simp]
theorem memSplitLocalOp_fst {m : ℕ} (A : H →L[ℝ] H) (x : ExtHilbert H m) :
    WithLp.fst (memSplitLocalOp A x) = A x.ofLp.1 :=
  rfl

@[simp]
theorem memSplitLocalOp_snd {m : ℕ} (A : H →L[ℝ] H) (x : ExtHilbert H m) (i : Fin m) :
    (WithLp.snd (memSplitLocalOp A x)).ofLp i = 0 :=
  rfl

/-- Nonlocal memory-coupling operator part `A_2` in the two-component splitting (lines 555--561),
obtained by setting `A = 0` in `extMainOp`. -/
@[expose]
def memSplitNonlocalOp {m : ℕ} (B : H →L[ℝ] H) (a b : Fin m → ℝ) :
    ExtHilbert H m →L[ℝ] ExtHilbert H m :=
  extMainOp 0 B a b

theorem memSplitNonlocalOp_def {m : ℕ} (B : H →L[ℝ] H) (a b : Fin m → ℝ) :
    memSplitNonlocalOp B a b = extMainOp 0 B a b :=
  rfl

@[simp]
theorem memSplitNonlocalOp_fst {m : ℕ} (B : H →L[ℝ] H) (a b : Fin m → ℝ) (x : ExtHilbert H m) :
    WithLp.fst (memSplitNonlocalOp B a b x) = ∑ i : Fin m, a i • B (x.ofLp.2.ofLp i) :=
  (extMainOp_fst 0 B a b x).trans (zero_add _)

@[simp]
theorem memSplitNonlocalOp_snd {m : ℕ} (B : H →L[ℝ] H) (a b : Fin m → ℝ)
    (x : ExtHilbert H m) (i : Fin m) :
    (WithLp.snd (memSplitNonlocalOp B a b x)).ofLp i =
      -(a i • B x.ofLp.1) + (a i * b i) • B (x.ofLp.2.ofLp i) :=
  rfl

omit [InnerProductSpace ℝ H] in
private lemma extHilbert_sum_fst {ι : Type*} {m : ℕ} (s : Finset ι) (f : ι → ExtHilbert H m) :
    (∑ j ∈ s, f j).ofLp.1 = ∑ j ∈ s, (f j).ofLp.1 := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact congrArg ((f j).ofLp.1 + ·) ih

omit [InnerProductSpace ℝ H] in
private lemma extHilbert_sum_snd {ι : Type*} {m : ℕ} (s : Finset ι)
    (f : ι → ExtHilbert H m) (i : Fin m) :
    (∑ j ∈ s, f j).ofLp.2.ofLp i = ∑ j ∈ s, (f j).ofLp.2.ofLp i := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact congrArg ((f j).ofLp.2.ofLp i + ·) ih

/-- Additive decomposition `A_1 + A_2 = A_vec` (lines 551--562). -/
theorem memSplitLocalOp_add_memSplitNonlocalOp {m : ℕ} (A B : H →L[ℝ] H) (a b : Fin m → ℝ) :
    memSplitLocalOp A + memSplitNonlocalOp B a b = extMainOp A B a b := by
  refine ContinuousLinearMap.ext fun x ↦ extHilbert_ext ?_ fun i ↦ ?_
  · rw [add_apply, WithLp.ofLp_add, Prod.fst_add]
    change WithLp.fst (memSplitLocalOp A x) + WithLp.fst (memSplitNonlocalOp B a b x) =
      (extMainOp A B a b x).ofLp.1
    simp only [memSplitLocalOp_fst, memSplitNonlocalOp_fst, extMainOp_fst]
  · rw [add_apply, WithLp.ofLp_add, Prod.snd_add, WithLp.ofLp_add, Pi.add_apply]
    change (WithLp.snd (memSplitLocalOp A x)).ofLp i +
      (WithLp.snd (memSplitNonlocalOp B a b x)).ofLp i = (extMainOp A B a b x).ofLp.2.ofLp i
    simp only [memSplitLocalOp_snd, memSplitNonlocalOp_snd, extMainOp_snd, zero_add]

/-- Accretivity `A_1 ≥ 0` (line 564) for `A ≥ 0`. -/
theorem memSplitLocalOp_isAccretive {m : ℕ} {A : H →L[ℝ] H} (hA : IsAccretive A) :
    IsAccretive (memSplitLocalOp (m := m) A) :=
  extDiagOp_isAccretive hA fun _ ↦ isAccretive_zero

/-- Accretivity `A_2 ≥ 0` (line 564) for symmetric `B ≥ 0`, `a_i ≥ 0`, and `b_i ≥ 0`. -/
theorem memSplitNonlocalOp_isAccretive {m : ℕ} {B : H →L[ℝ] H} (hBSym : B.IsSymmetric)
    (hBAcc : IsAccretive B) {a b : Fin m → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    IsAccretive (memSplitNonlocalOp B a b) :=
  extMainOp_isAccretive isAccretive_zero hBSym hBAcc ha hb

/-- Component-wise two-stage fractional-step scheme (`d = 2`, lines 568--580) separating the
local operator `A` at the first half-step (`y^{n+1/2}`, `y_i^{n+1/2} = y_i^n`) from the memory
coupling at the second half-step (`y^{n+1}`, `y_i^{n+1}`). -/
def IsTwoStageMemSplitting {m : ℕ} (A B : H →L[ℝ] H) (a b : Fin m → ℝ) (u₀ : H)
    (τ σ : ℝ) (y yHalf : ℕ → H) (yi : Fin m → ℕ → H) : Prop :=
  y 0 = u₀ ∧
  (∀ i : Fin m, yi i 0 = 0) ∧
  ∀ n : ℕ,
    ((τ⁻¹) • (yHalf n - y n) + A (σ • yHalf n + (1 - σ) • y n) = 0) ∧
    ((τ⁻¹) • (y (n + 1) - yHalf n) +
        ∑ i : Fin m, a i • B (σ • yi i (n + 1) + (1 - σ) • yi i n) = 0) ∧
    ∀ i : Fin m,
      (τ⁻¹) • (yi i (n + 1) - yi i n) + b i • (σ • yi i (n + 1) + (1 - σ) • yi i n) -
        (σ • y (n + 1) + (1 - σ) • yHalf n) = 0

/-- Equivalence between the component-wise two-stage fractional-step equations (lines 568--580)
and the `d = 2` vector splitting scheme (eq. (4.14)) with operators
`![memSplitLocalOp A, memSplitNonlocalOp B a b]` when `B = B^* > 0` and `a_i > 0`. -/
theorem twoStageMemSplitting_iff_vector {m : ℕ} {A B : H →L[ℝ] H}
    (hB : IsStrictlyPositive B) {a b : Fin m → ℝ} (ha : ∀ i, 0 < a i)
    (u₀ : H) (τ σ : ℝ) (y yHalf : ℕ → H) (yi : Fin m → ℕ → H) :
    IsTwoStageMemSplitting A B a b u₀ τ σ y yHalf yi ↔
      IsComponentSplittingVectorScheme (extMassOp B a)
        ![memSplitLocalOp A, memSplitNonlocalOp B a b] (initVecState u₀) τ σ
        (fun n ↦ ![mkVecState (y n) (fun i ↦ yi i n),
          mkVecState (yHalf n) (fun i ↦ yi i n),
          mkVecState (y (n + 1)) (fun i ↦ yi i (n + 1))]) := by
  constructor
  · rintro ⟨hy0, hyi0, hstep⟩
    refine ⟨?_, fun _ ↦ rfl, fun n γ ↦ ?_⟩
    · apply extHilbert_ext
      · exact hy0
      · intro i
        exact hyi0 i
    · rcases hstep n with ⟨hhalf1, hhalf2_fst, hhalf2_snd⟩
      fin_cases γ
      · apply extHilbert_ext
        · change (τ⁻¹) • (yHalf n - y n) + A (σ • yHalf n + (1 - σ) • y n) = 0
          exact hhalf1
        · intro i
          change a i • B (τ⁻¹ • (yi i n - yi i n)) + 0 = 0
          simp
      · apply extHilbert_ext
        · change (τ⁻¹) • (y (n + 1) - yHalf n) +
            WithLp.fst (memSplitNonlocalOp B a b
              (σ • mkVecState (y (n + 1)) (fun i ↦ yi i (n + 1)) +
                (1 - σ) • mkVecState (yHalf n) (fun i ↦ yi i n))) = 0
          rw [memSplitNonlocalOp_fst]
          exact hhalf2_fst
        · intro i
          change a i • B (τ⁻¹ • (yi i (n + 1) - yi i n)) +
              (-(a i • B (σ • y (n + 1) + (1 - σ) • yHalf n)) +
                (a i * b i) • B (σ • yi i (n + 1) + (1 - σ) • yi i n)) = 0
          have hB2i : a i • B ((τ⁻¹) • (yi i (n + 1) - yi i n)) +
              a i • B (b i • (σ • yi i (n + 1) + (1 - σ) • yi i n)) -
              a i • B (σ • y (n + 1) + (1 - σ) • yHalf n) = 0 := by
            have h0 := congrArg (fun z : H ↦ a i • B z) (hhalf2_snd i)
            simpa only [map_sub, map_add, smul_sub, smul_add, map_zero, smul_zero] using h0
          have hbi : a i • B (b i • (σ • yi i (n + 1) + (1 - σ) • yi i n)) =
              (a i * b i) • B (σ • yi i (n + 1) + (1 - σ) • yi i n) := by
            rw [map_smul, smul_smul]
          rw [hbi] at hB2i
          calc a i • B (τ⁻¹ • (yi i (n + 1) - yi i n)) +
                (-(a i • B (σ • y (n + 1) + (1 - σ) • yHalf n)) +
                  (a i * b i) • B (σ • yi i (n + 1) + (1 - σ) • yi i n))
              = a i • B (τ⁻¹ • (yi i (n + 1) - yi i n)) +
                  (a i * b i) • B (σ • yi i (n + 1) + (1 - σ) • yi i n) -
                  a i • B (σ • y (n + 1) + (1 - σ) • yHalf n) := by module
            _ = 0 := hB2i
  · rintro ⟨hinit, _, hvec⟩
    refine ⟨?_, fun i ↦ ?_, fun n ↦ ⟨?_, ?_, fun i ↦ ?_⟩⟩
    · exact congrArg (fun x : ExtHilbert H m ↦ x.ofLp.1) hinit
    · exact congrArg (fun x : ExtHilbert H m ↦ x.ofLp.2.ofLp i) hinit
    · have heq := congrArg (fun x : ExtHilbert H m ↦ x.ofLp.1) (hvec n 0)
      change (τ⁻¹) • (yHalf n - y n) + A (σ • yHalf n + (1 - σ) • y n) = 0 at heq
      exact heq
    · have heq := congrArg (fun x : ExtHilbert H m ↦ x.ofLp.1) (hvec n 1)
      change (τ⁻¹) • (y (n + 1) - yHalf n) +
        WithLp.fst (memSplitNonlocalOp B a b
          (σ • mkVecState (y (n + 1)) (fun i ↦ yi i (n + 1)) +
            (1 - σ) • mkVecState (yHalf n) (fun i ↦ yi i n))) = 0 at heq
      rw [memSplitNonlocalOp_fst] at heq
      exact heq
    · have heq := congrArg (fun x : ExtHilbert H m ↦ x.ofLp.2.ofLp i) (hvec n 1)
      change a i • B (τ⁻¹ • (yi i (n + 1) - yi i n)) +
          (-(a i • B (σ • y (n + 1) + (1 - σ) • yHalf n)) +
            (a i * b i) • B (σ • yi i (n + 1) + (1 - σ) • yi i n)) = 0 at heq
      have hB_eq : B ((τ⁻¹) • (yi i (n + 1) - yi i n) +
          b i • (σ • yi i (n + 1) + (1 - σ) • yi i n) -
          (σ • y (n + 1) + (1 - σ) • yHalf n)) = 0 := by
        have hscale : a i • B ((τ⁻¹) • (yi i (n + 1) - yi i n) +
            b i • (σ • yi i (n + 1) + (1 - σ) • yi i n) -
            (σ • y (n + 1) + (1 - σ) • yHalf n)) = 0 := by
          have hbi : a i • B (b i • (σ • yi i (n + 1) + (1 - σ) • yi i n)) =
              (a i * b i) • B (σ • yi i (n + 1) + (1 - σ) • yi i n) := by
            rw [map_smul, smul_smul]
          rw [map_sub, map_add, smul_sub, smul_add, hbi]
          calc a i • B (τ⁻¹ • (yi i (n + 1) - yi i n)) +
                (a i * b i) • B (σ • yi i (n + 1) + (1 - σ) • yi i n) -
                a i • B (σ • y (n + 1) + (1 - σ) • yHalf n)
              = a i • B (τ⁻¹ • (yi i (n + 1) - yi i n)) +
                  (-(a i • B (σ • y (n + 1) + (1 - σ) • yHalf n)) +
                    (a i * b i) • B (σ • yi i (n + 1) + (1 - σ) • yi i n)) := by module
            _ = 0 := heq
        rcases smul_eq_zero.mp hscale with ha0 | h0
        · exact absurd ha0 (ne_of_gt (ha i))
        · exact h0
      exact hB.injective (hB_eq.trans (map_zero B).symm)

/-- Unconditional energy stability of the two-stage local/nonlocal component-wise splitting
scheme (lines 568--580) for `A ≥ 0`, `B = B^* > 0`, `a_i > 0`, `b_i ≥ 0`, `τ > 0`, and
`σ ≥ 1/2`: `‖y^{n+1}‖^2 + ∑_{i=1}^m a_i ‖y_i^{n+1}‖_B^2 ≤ ‖u₀‖^2`. -/
theorem twoStageMemSplitting_stability [CompleteSpace H] {m : ℕ} {A B : H →L[ℝ] H}
    (hA : IsAccretive A) (hB : IsStrictlyPositive B) {a b : Fin m → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 ≤ b i) {u₀ : H} {τ σ : ℝ} (hτ : 0 < τ)
    (hσ : (1 / 2 : ℝ) ≤ σ) {y yHalf : ℕ → H} {yi : Fin m → ℕ → H}
    (hsplit : IsTwoStageMemSplitting A B a b u₀ τ σ y yHalf yi) (n : ℕ) :
    ‖y (n + 1)‖ ^ 2 + ∑ i : Fin m, a i * B.energyNorm (yi i (n + 1)) ^ 2 ≤ ‖u₀‖ ^ 2 := by
  have hvec := (twoStageMemSplitting_iff_vector hB ha u₀ τ σ y yHalf yi).mp hsplit
  have hAvec : ∀ γ : Fin 2, IsAccretive (![memSplitLocalOp A, memSplitNonlocalOp B a b] γ) := by
    intro γ
    fin_cases γ
    · exact memSplitLocalOp_isAccretive hA
    · exact memSplitNonlocalOp_isAccretive hB.isSymmetric hB.isAccretive
        (fun i ↦ le_of_lt (ha i)) hb
  have hest := componentSplittingVectorScheme_stability
    (extMassOp_isStrictlyPositive hB ha) hAvec hτ hσ hvec n
  rw [extMassOp_energyNorm_sq hB ha, extMassOp_energyNorm_init_sq hB ha] at hest
  simpa only [Matrix.cons_val_zero, mkVecState_fst, mkVecState_snd] using hest

/-- `(p + 1)`-component splitting operators (lines 599--610): `A_γ = diag(A_γ, 0, ..., 0)` for
`γ = 1, ..., p` (`γ.castSucc`) and `A_{p+1} = memSplitNonlocalOp B a b` (`Fin.last p`). -/
@[expose]
def memMultiSplitOp {m p : ℕ} (A : Fin p → H →L[ℝ] H) (B : H →L[ℝ] H) (a b : Fin m → ℝ) :
    Fin (p + 1) → ExtHilbert H m →L[ℝ] ExtHilbert H m :=
  Fin.lastCases (memSplitNonlocalOp B a b) (fun γ ↦ memSplitLocalOp (A γ))

@[simp]
theorem memMultiSplitOp_castSucc {m p : ℕ} (A : Fin p → H →L[ℝ] H) (B : H →L[ℝ] H)
    (a b : Fin m → ℝ) (γ : Fin p) :
    memMultiSplitOp A B a b γ.castSucc = memSplitLocalOp (A γ) := by
  simp [memMultiSplitOp]

@[simp]
theorem memMultiSplitOp_last {m p : ℕ} (A : Fin p → H →L[ℝ] H) (B : H →L[ℝ] H)
    (a b : Fin m → ℝ) :
    memMultiSplitOp A B a b (Fin.last p) = memSplitNonlocalOp B a b := by
  simp [memMultiSplitOp]

/-- Additive decomposition `∑_{j=0}^p A_j = A_vec` (lines 597--611) when `∑_{γ=0}^{p-1} A_γ = A`. -/
theorem sum_memMultiSplitOp {m p : ℕ} {A : Fin p → H →L[ℝ] H} {Asum B : H →L[ℝ] H}
    (hAsum : ∑ γ : Fin p, A γ = Asum) (a b : Fin m → ℝ) :
    ∑ j : Fin (p + 1), memMultiSplitOp A B a b j = extMainOp Asum B a b := by
  rw [Fin.sum_univ_castSucc]
  simp only [memMultiSplitOp_castSucc, memMultiSplitOp_last]
  have hsum_local : ∑ γ : Fin p, memSplitLocalOp (m := m) (A γ) = memSplitLocalOp Asum := by
    refine ContinuousLinearMap.ext fun x ↦ extHilbert_ext ?_ fun i ↦ ?_
    · rw [sum_apply, extHilbert_sum_fst]
      change ∑ γ : Fin p, WithLp.fst (memSplitLocalOp (A γ) x) =
        WithLp.fst (memSplitLocalOp Asum x)
      simp only [memSplitLocalOp_fst, ← sum_apply, hAsum]
    · rw [sum_apply, extHilbert_sum_snd]
      change ∑ γ : Fin p, (WithLp.snd (memSplitLocalOp (A γ) x)).ofLp i =
        (WithLp.snd (memSplitLocalOp Asum x)).ofLp i
      simp only [memSplitLocalOp_snd, Finset.sum_const_zero]
  rw [hsum_local, memSplitLocalOp_add_memSplitNonlocalOp]

/-- Accretivity `A_j ≥ 0` for all `j ∈ Fin (p + 1)` in the `(p + 1)`-component splitting when
each `A_γ ≥ 0`, `B = B^* ≥ 0`, `a_i ≥ 0`, and `b_i ≥ 0`. -/
theorem memMultiSplitOp_isAccretive {m p : ℕ} {A : Fin p → H →L[ℝ] H}
    (hA : ∀ γ : Fin p, IsAccretive (A γ)) {B : H →L[ℝ] H} (hBSym : B.IsSymmetric)
    (hBAcc : IsAccretive B) {a b : Fin m → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    ∀ j : Fin (p + 1), IsAccretive (memMultiSplitOp A B a b j) := by
  intro j
  refine Fin.lastCases ?_ (fun γ ↦ ?_) j
  · rw [memMultiSplitOp_last]
    exact memSplitNonlocalOp_isAccretive hBSym hBAcc ha hb
  · rw [memMultiSplitOp_castSucc]
    exact memSplitLocalOp_isAccretive (hA γ)

end MemoryOperatorSplittings

/-! ### Section 4.2: Factorized memory operator `B = C^* C` and `(p + q)`-component splitting -/

section FactorizedMassOp

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Parameter-independent block mass operator `B_vec = diag(I, a_1 I, ..., a_m I)` (eq. (4.19))
for the factorized memory formulation `B = C^* C` (eq. (4.16)). -/
@[expose]
def factorizedMassOp (m : ℕ) (a : Fin m → ℝ) : ExtHilbert H m →L[ℝ] ExtHilbert H m :=
  extDiagOp (ContinuousLinearMap.id ℝ H) (fun i ↦ a i • ContinuousLinearMap.id ℝ H)

end FactorizedMassOp

section FactorizedSplitting

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

@[simp]
theorem factorizedMassOp_fst {m : ℕ} (a : Fin m → ℝ) (x : ExtHilbert H m) :
    WithLp.fst (factorizedMassOp H m a x) = x.ofLp.1 :=
  rfl

@[simp]
theorem factorizedMassOp_snd {m : ℕ} (a : Fin m → ℝ) (x : ExtHilbert H m) (i : Fin m) :
    (WithLp.snd (factorizedMassOp H m a x)).ofLp i = a i • x.ofLp.2.ofLp i :=
  rfl

/-- Strict positivity `B_vec = B_vec^* > 0` of `factorizedMassOp H m a` for nontrivial `H` and
`a_i > 0`. -/
theorem factorizedMassOp_isStrictlyPositive {m : ℕ} {a : Fin m → ℝ}
    (ha : ∀ i, 0 < a i) :
    IsStrictlyPositive (factorizedMassOp H m a) :=
  extMassOp_isStrictlyPositive isStrictlyPositive_id ha

/-- Exact energy-norm identity for `factorizedMassOp H m a`:
`‖x‖_{B_vec}^2 = ‖x_0‖^2 + ∑_{i=1}^m a_i ‖x_i‖^2`. -/
theorem factorizedMassOp_energyNorm_sq {m : ℕ}
    {a : Fin m → ℝ} (ha : ∀ i, 0 < a i) (x : ExtHilbert H m) :
    (factorizedMassOp H m a).energyNorm x ^ 2 =
      ‖x.ofLp.1‖ ^ 2 + ∑ i : Fin m, a i * ‖x.ofLp.2.ofLp i‖ ^ 2 := by
  change (extMassOp (ContinuousLinearMap.id ℝ H) a).energyNorm x ^ 2 = _
  have hsq := extMassOp_energyNorm_sq isStrictlyPositive_id ha x
  have hid (z : H) : (ContinuousLinearMap.id ℝ H).energyNorm z = ‖z‖ := by
    rw [ContinuousLinearMap.energyNorm_def, ContinuousLinearMap.energyNormSq_def]
    simp [RCLike.re_to_real, Real.sqrt_sq (norm_nonneg z)]
  simpa only [hid] using hsq

/-- Energy norm of `initVecState u₀` under `factorizedMassOp H m a`:
`‖u^0‖_{B_vec}^2 = ‖u₀‖^2`. -/
theorem factorizedMassOp_energyNorm_init_sq {m : ℕ}
    {a : Fin m → ℝ} (ha : ∀ i, 0 < a i) (u₀ : H) :
    (factorizedMassOp H m a).energyNorm (initVecState u₀) ^ 2 = ‖u₀‖ ^ 2 :=
  extMassOp_energyNorm_init_sq isStrictlyPositive_id ha u₀

/-- Factorized block main operator `A_vec` (eq. (4.19)) for `B = C^* C`:
`(u, (u_i)) ↦ (A u + ∑_i a_i C^* u_i, (-a_i C u + a_i b_i u_i)_i)`. -/
@[expose]
def factorizedMainOp {m : ℕ} (A C Cstar : H →L[ℝ] H) (a b : Fin m → ℝ) :
    ExtHilbert H m →L[ℝ] ExtHilbert H m :=
  mkExtOp
    (A.comp (extFstCLM H m) + ∑ i : Fin m, (a i • Cstar).comp (extSndCLM H m i))
    (fun i ↦ -((a i • C).comp (extFstCLM H m)) +
      ((a i * b i) • ContinuousLinearMap.id ℝ H).comp (extSndCLM H m i))

@[simp]
theorem factorizedMainOp_fst {m : ℕ} (A C Cstar : H →L[ℝ] H) (a b : Fin m → ℝ)
    (x : ExtHilbert H m) :
    WithLp.fst (factorizedMainOp A C Cstar a b x) =
      A x.ofLp.1 + ∑ i : Fin m, a i • Cstar (x.ofLp.2.ofLp i) := by
  change (factorizedMainOp A C Cstar a b x).ofLp.1 = _
  rw [factorizedMainOp, mkExtOp_fst, add_apply, ContinuousLinearMap.comp_apply, sum_apply]
  rfl

@[simp]
theorem factorizedMainOp_snd {m : ℕ} (A C Cstar : H →L[ℝ] H) (a b : Fin m → ℝ)
    (x : ExtHilbert H m) (i : Fin m) :
    (WithLp.snd (factorizedMainOp A C Cstar a b x)).ofLp i =
      -(a i • C x.ofLp.1) + (a i * b i) • x.ofLp.2.ofLp i :=
  rfl

/-- Quadratic-form identity for `factorizedMainOp A C Cstar a b` under the Hilbert adjoint
relation `⟪C x, y⟫ = ⟪x, Cstar y⟫`:
`⟪A_vec x, x⟫ = ⟪A x_0, x_0⟫ + ∑_{i=1}^m a_i b_i ‖x_i‖^2`. -/
theorem factorizedMainOp_inner_self {m : ℕ} (A : H →L[ℝ] H) {C Cstar : H →L[ℝ] H}
    (hAdj : ∀ x y : H, ⟪C x, y⟫ = ⟪x, Cstar y⟫) (a b : Fin m → ℝ) (x : ExtHilbert H m) :
    ⟪factorizedMainOp A C Cstar a b x, x⟫ =
      ⟪A x.ofLp.1, x.ofLp.1⟫ +
        ∑ i : Fin m, a i * b i * ⟪x.ofLp.2.ofLp i, x.ofLp.2.ofLp i⟫ := by
  rw [extHilbert_inner]
  change ⟪WithLp.fst (factorizedMainOp A C Cstar a b x), x.ofLp.1⟫ +
    ∑ i : Fin m, ⟪(WithLp.snd (factorizedMainOp A C Cstar a b x)).ofLp i, x.ofLp.2.ofLp i⟫ = _
  simp only [factorizedMainOp_fst, factorizedMainOp_snd, inner_add_left,
    sum_inner, inner_neg_left, inner_smul_left, RCLike.conj_to_real]
  have hcancel :
      (∑ i : Fin m, a i * ⟪Cstar (x.ofLp.2.ofLp i), x.ofLp.1⟫) +
        ∑ i : Fin m, (-(a i * ⟪C x.ofLp.1, x.ofLp.2.ofLp i⟫) +
          a i * b i * ⟪x.ofLp.2.ofLp i, x.ofLp.2.ofLp i⟫) =
        ∑ i : Fin m, a i * b i * ⟪x.ofLp.2.ofLp i, x.ofLp.2.ofLp i⟫ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hadj_i : ⟪Cstar (x.ofLp.2.ofLp i), x.ofLp.1⟫ = ⟪C x.ofLp.1, x.ofLp.2.ofLp i⟫ := by
      rw [real_inner_comm, ← hAdj]
    rw [hadj_i]
    ring
  linarith

/-- Accretivity `A_vec ≥ 0` of `factorizedMainOp A C Cstar a b` for `A ≥ 0`, adjoint pair
`(C, Cstar)`, `a_i ≥ 0`, and `b_i ≥ 0`. -/
theorem factorizedMainOp_isAccretive {m : ℕ} {A C Cstar : H →L[ℝ] H}
    (hA : IsAccretive A) (hAdj : ∀ x y : H, ⟪C x, y⟫ = ⟪x, Cstar y⟫)
    {a b : Fin m → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    IsAccretive (factorizedMainOp A C Cstar a b) := by
  rw [isAccretive_def]
  intro x
  rw [factorizedMainOp_inner_self A hAdj a b x]
  refine add_nonneg (isAccretive_def.mp hA _) (Finset.sum_nonneg fun i _ ↦ ?_)
  exact mul_nonneg (mul_nonneg (ha i) (hb i)) real_inner_self_nonneg

/-- `(p + q)`-component splitting operators (lines 666--678) for the factorized operator
`B = C^* C`, `C = ∑_{β=1}^q C_β` (eq. (4.16)):
- for `γ = 1, ..., p` (`Fin.castAdd q γ`), `A_γ = diag(A_γ, 0, ..., 0)`;
- for `γ = p + 1, ..., p + q` (`Fin.natAdd p β`),
  `A_{p+β} = factorizedMainOp 0 C_β C_β^* a (b/q)`. -/
@[expose]
def factorizedSplitOp {m p q : ℕ} (A : Fin p → H →L[ℝ] H)
    (Cβ Cβstar : Fin q → H →L[ℝ] H) (a b : Fin m → ℝ) :
    Fin (p + q) → ExtHilbert H m →L[ℝ] ExtHilbert H m :=
  Fin.addCases
    (fun γ ↦ memSplitLocalOp (A γ))
    (fun β ↦ factorizedMainOp 0 (Cβ β) (Cβstar β) a (fun i ↦ b i / (q : ℝ)))

@[simp]
theorem factorizedSplitOp_castAdd {m p q : ℕ} (A : Fin p → H →L[ℝ] H)
    (Cβ Cβstar : Fin q → H →L[ℝ] H) (a b : Fin m → ℝ) (γ : Fin p) :
    factorizedSplitOp A Cβ Cβstar a b (Fin.castAdd q γ) = memSplitLocalOp (A γ) := by
  simp [factorizedSplitOp]

@[simp]
theorem factorizedSplitOp_natAdd {m p q : ℕ} (A : Fin p → H →L[ℝ] H)
    (Cβ Cβstar : Fin q → H →L[ℝ] H) (a b : Fin m → ℝ) (β : Fin q) :
    factorizedSplitOp A Cβ Cβstar a b (Fin.natAdd p β) =
      factorizedMainOp 0 (Cβ β) (Cβstar β) a (fun i ↦ b i / (q : ℝ)) := by
  simp [factorizedSplitOp]

/-- Additive decomposition `∑_{k=0}^{p+q-1} A_k = A_vec` (lines 664--678) for `q > 0`,
`∑_{γ=0}^{p-1} A_γ = A`, `∑_{β=0}^{q-1} C_β = C`, and `∑_{β=0}^{q-1} C_β^* = C^*`. -/
theorem sum_factorizedSplitOp {m p q : ℕ} (hq : 0 < q) {A : Fin p → H →L[ℝ] H}
    {Asum C Cstar : H →L[ℝ] H} {Cβ Cβstar : Fin q → H →L[ℝ] H}
    (hAsum : ∑ γ : Fin p, A γ = Asum) (hC : ∑ β : Fin q, Cβ β = C)
    (hCstar : ∑ β : Fin q, Cβstar β = Cstar) (a b : Fin m → ℝ) :
    ∑ k : Fin (p + q), factorizedSplitOp A Cβ Cβstar a b k =
      factorizedMainOp Asum C Cstar a b := by
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
  rw [Fin.sum_univ_add]
  simp only [factorizedSplitOp_castAdd, factorizedSplitOp_natAdd]
  refine ContinuousLinearMap.ext fun x ↦ extHilbert_ext ?_ fun i ↦ ?_
  · rw [add_apply, WithLp.ofLp_add, Prod.fst_add, sum_apply, sum_apply,
      extHilbert_sum_fst, extHilbert_sum_fst]
    change (∑ γ : Fin p, WithLp.fst (memSplitLocalOp (A γ) x)) +
      (∑ β : Fin q,
        WithLp.fst (factorizedMainOp 0 (Cβ β) (Cβstar β) a (fun i ↦ b i / (q : ℝ)) x)) =
      WithLp.fst (factorizedMainOp Asum C Cstar a b x)
    simp only [memSplitLocalOp_fst, factorizedMainOp_fst, zero_apply, zero_add]
    have h1 : (∑ γ : Fin p, A γ x.ofLp.1) = Asum x.ofLp.1 := by
      rw [← sum_apply, hAsum]
    have h2 : (∑ β : Fin q, ∑ i : Fin m, a i • Cβstar β (x.ofLp.2.ofLp i)) =
        ∑ i : Fin m, a i • Cstar (x.ofLp.2.ofLp i) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.smul_sum, ← sum_apply, hCstar]
    rw [h1, h2]
  · rw [add_apply, WithLp.ofLp_add, Prod.snd_add, WithLp.ofLp_add, Pi.add_apply,
      sum_apply, sum_apply, extHilbert_sum_snd, extHilbert_sum_snd]
    change (∑ γ : Fin p, (WithLp.snd (memSplitLocalOp (A γ) x)).ofLp i) +
      (∑ β : Fin q,
        (WithLp.snd (factorizedMainOp 0 (Cβ β) (Cβstar β) a (fun i ↦ b i / (q : ℝ)) x)).ofLp i) =
      (WithLp.snd (factorizedMainOp Asum C Cstar a b x)).ofLp i
    simp only [memSplitLocalOp_snd, Finset.sum_const_zero, zero_add,
      factorizedMainOp_snd, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    have hC_term : (∑ β : Fin q, a i • Cβ β x.ofLp.1) = a i • C x.ofLp.1 := by
      rw [← Finset.smul_sum, ← sum_apply, hC]
    have hb_term : (∑ _β : Fin q, (a i * (b i / (q : ℝ))) • x.ofLp.2.ofLp i) =
        (a i * b i) • x.ofLp.2.ofLp i := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      congr 1
      calc (q : ℝ) * (a i * (b i / (q : ℝ))) = a i * ((q : ℝ) * (b i / (q : ℝ))) := by ring
        _ = a i * b i := by rw [mul_div_cancel₀ _ hq_ne]
    rw [hC_term, hb_term]

/-- Accretivity `A_k ≥ 0` for all `k ∈ Fin (p + q)` (both `1 ≤ γ ≤ p` and `p + 1 ≤ γ ≤ p + q`,
line 679) when each `A_γ ≥ 0`, `(C_β, C_β^*)` are Hilbert adjoints, `a_i ≥ 0`, and `b_i ≥ 0`. -/
theorem factorizedSplitOp_isAccretive {m p q : ℕ} {A : Fin p → H →L[ℝ] H}
    (hA : ∀ γ : Fin p, IsAccretive (A γ)) {Cβ Cβstar : Fin q → H →L[ℝ] H}
    (hAdjβ : ∀ (β : Fin q) (x y : H), ⟪Cβ β x, y⟫ = ⟪x, Cβstar β y⟫)
    {a b : Fin m → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    ∀ k : Fin (p + q), IsAccretive (factorizedSplitOp A Cβ Cβstar a b k) := by
  intro k
  refine Fin.addCases (fun γ ↦ ?_) (fun β ↦ ?_) k
  · rw [factorizedSplitOp_castAdd]
    exact memSplitLocalOp_isAccretive (hA γ)
  · rw [factorizedSplitOp_natAdd]
    exact factorizedMainOp_isAccretive isAccretive_zero (hAdjβ β) ha
      fun i ↦ div_nonneg (hb i) (Nat.cast_nonneg q)

/-- Unconditional energy stability of the `(p + q)`-component factorized splitting scheme
(eqs. (4.16)--(4.19)) for `A_γ ≥ 0`, adjoint pairs `(C_β, C_β^*)`, `a_i > 0`,
`b_i ≥ 0`, `τ > 0`, and `σ ≥ 1/2`:
`‖y^{n+1, 0}‖^2 + ∑_{i=1}^m a_i ‖y_i^{n+1, 0}‖^2 ≤ ‖u₀‖^2`. -/
theorem factorizedComponentSplitting_stability [CompleteSpace H] {m p q : ℕ}
    {A : Fin p → H →L[ℝ] H} (hA : ∀ γ : Fin p, IsAccretive (A γ))
    {Cβ Cβstar : Fin q → H →L[ℝ] H}
    (hAdjβ : ∀ (β : Fin q) (x y : H), ⟪Cβ β x, y⟫ = ⟪x, Cβstar β y⟫)
    {a b : Fin m → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 ≤ b i) {u₀ : H} {τ σ : ℝ}
    (hτ : 0 < τ) (hσ : (1 / 2 : ℝ) ≤ σ) {y : ℕ → Fin (p + q + 1) → ExtHilbert H m}
    (hy : IsComponentSplittingVectorScheme (factorizedMassOp H m a)
      (factorizedSplitOp A Cβ Cβstar a b) (initVecState u₀) τ σ y) (n : ℕ) :
    ‖(y (n + 1) 0).ofLp.1‖ ^ 2 + ∑ i : Fin m, a i * ‖(y (n + 1) 0).ofLp.2.ofLp i‖ ^ 2 ≤
      ‖u₀‖ ^ 2 := by
  have hest := componentSplittingVectorScheme_stability
    (factorizedMassOp_isStrictlyPositive ha)
    (factorizedSplitOp_isAccretive hA hAdjβ (fun i ↦ le_of_lt (ha i)) hb)
    hτ hσ hy n
  rwa [factorizedMassOp_energyNorm_sq ha, factorizedMassOp_energyNorm_init_sq ha] at hest

end FactorizedSplitting

end Papers.arxiv_2606_28883
