module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoni López-Martínez, Quentin Menet,
   "Expansive operators on Fréchet spaces without continuous norm", arXiv:2610.19954,
   https://arxiv.org/abs/2610.19954. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_19954.Basic
public import PaperLib.Analysis.UnconditionalBasisRigidity.Equivalence
public import Mathlib.Topology.Algebra.Module.Complement

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Expansive Operators on Direct Sums `X ⊕ ω` (`X × (ℕ → 𝕜)`)

This module formalizes Theorems 3.1 and 3.2 from Section 3 of Antoni López-Martínez and Quentin
Menet, *Expansive operators on Fréchet spaces without continuous norm* (`arXiv:2610.19954`):

- **Coordinate functional norm bound**: `norm_coord_le_two_mul_nnnormProjBound_div`, proving the
  classical Lindenstrauss–Tzafriri inequality `‖b.coord k‖ ≤ 2 * b.nnnormProjBound / ‖b k‖` for any
  `SchauderBasis 𝕜 M` of a Banach space `M`.
- **Canonical backward/forward shifts on `ω = ℕ → 𝕜`**: `omegaBackwardShift` (`B_e`) and
  `omegaForwardShift` (`F_e`), together with the coordinate functional intertwining identities for
  forward and backward shifts along a Schauder basis `b : SchauderBasis 𝕜 M`.
- **Theorem 3.1 (`\label{The:X+omega.pos-exp}`)**:
  `exists_positivelyExpansive_prod_pi_nat_of_schauderBasis` (and its `0 < ⨅ k, ‖b k‖` formulation
  `exists_positivelyExpansive_prod_pi_nat_of_iInf_pos`), constructing the operator
  `Tz = 2 P_Y z + 2 F_u(P_M z) + [P_ω z]_0 u_0 + B_e(P_ω z)` on `X × (ℕ → 𝕜)` whenever `X` has a
  topologically complemented closed subspace `M` with a Schauder basis `b` bounded away from zero
  in norm and a continuous forward shift `F_u` along `b`, and proving positive expansivity with
  respect to every translation-invariant pseudometric inducing the product topology.
- **Theorem 3.2 (`\label{The:X+omega.exp}`)**:
  `exists_expansive_prod_pi_nat_of_schauderBasis` (and its `0 < ⨅ k, ‖b k‖` formulation
  `exists_expansive_prod_pi_nat_of_iInf_pos`), showing that when the backward shift `B_u` along `b`
  is also continuous on `M`, the operator `T` from Theorem 3.1 is invertible with explicit inverse
  `T⁻¹ z = (1/2) P_Y z + (1/2) B_u(P_M z) + [P_M z]_0 e_0 + F_e(P_ω z)` and hence both positively
  expansive and two-sided expansive.

## Source correspondence

Corresponds to Section 3 (`\label{The:X+omega.pos-exp}` and `\label{The:X+omega.exp}`) of
`2026_10_14_arXiv_Expansivity_on_omega.tex`.
-/

@[expose] public section

namespace Papers.arxiv_2610_19954

open Filter Topology
open scoped NNReal

section CoordinateFunctionalBound

variable {𝕜 M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup M] [NormedSpace 𝕜 M]

/-- For a classical Schauder basis `b : SchauderBasis 𝕜 M`, consecutive partial-sum projections
satisfy `b.proj (k + 1) m - b.proj k m = b.coord k m • b k`. -/
lemma schauderBasis_proj_succ_sub_apply (b : SchauderBasis 𝕜 M) (k : ℕ) (m : M) :
    b.proj (k + 1) m - b.proj k m = b.coord k m • b k := by
  rw [SchauderBasis.proj_apply, SchauderBasis.proj_apply, Finset.sum_range_succ,
    add_sub_cancel_left]

/-- **Lindenstrauss–Tzafriri coordinate functional bound** (Section 3, Proof of Theorem 3.1): for
every classical Schauder basis `b : SchauderBasis 𝕜 M` of a Banach space `M` and every `k : ℕ`,
`‖b.coord k‖ ≤ 2 * b.nnnormProjBound / ‖b k‖`. -/
theorem norm_coord_le_two_mul_nnnormProjBound_div [CompleteSpace M]
    (b : SchauderBasis 𝕜 M) (k : ℕ) :
    ‖b.coord k‖ ≤ 2 * (b.nnNormProjBound : ℝ) / ‖b k‖ := by
  have hbk_pos : 0 < ‖b k‖ := b.norm_pos k
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun m ↦ ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hbk_pos]
  calc ‖b.coord k m‖ * ‖b k‖
      = ‖b.coord k m • b k‖ := (norm_smul _ _).symm
    _ = ‖b.proj (k + 1) m - b.proj k m‖ := by rw [← schauderBasis_proj_succ_sub_apply]
    _ ≤ ‖b.proj (k + 1) m‖ + ‖b.proj k m‖ := norm_sub_le _ _
    _ ≤ ‖b.proj (k + 1)‖ * ‖m‖ + ‖b.proj k‖ * ‖m‖ :=
        add_le_add ((b.proj (k + 1)).le_opNorm m) ((b.proj k).le_opNorm m)
    _ ≤ (b.nnNormProjBound : ℝ) * ‖m‖ + (b.nnNormProjBound : ℝ) * ‖m‖ :=
        add_le_add
          (mul_le_mul_of_nonneg_right (b.norm_proj_le_nnNormProjBound (k + 1)) (norm_nonneg m))
          (mul_le_mul_of_nonneg_right (b.norm_proj_le_nnNormProjBound k) (norm_nonneg m))
    _ = 2 * (b.nnNormProjBound : ℝ) * ‖m‖ := by ring

/-- Equivalence between `0 < ⨅ k : ℕ, ‖b k‖` and the uniform lower bound `∃ δ > 0, ∀ k, δ ≤ ‖b k‖`
for any `ℕ`-indexed sequence of vectors. -/
theorem pos_ciInf_norm_iff_exists_pos_le {E : Type*} [SeminormedAddCommGroup E] (u : ℕ → E) :
    0 < (⨅ k : ℕ, ‖u k‖) ↔ ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℕ, δ ≤ ‖u k‖ := by
  have hbdd : BddBelow (Set.range fun k : ℕ ↦ ‖u k‖) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact norm_nonneg (u k)
  refine ⟨fun hpos ↦ ⟨⨅ k : ℕ, ‖u k‖, hpos, fun k ↦ ciInf_le hbdd k⟩, ?_⟩
  rintro ⟨δ, hδ, hle⟩
  exact lt_of_lt_of_le hδ (le_ciInf hle)

end CoordinateFunctionalBound

section OmegaAndBasisShifts

/-- The canonical backward shift `B_e : ω →L[𝕜] ω` sending `(w_0, w_1, w_2, …) ↦ (w_1, w_2, …)`. -/
def omegaBackwardShift (𝕜 : Type*) [Semiring 𝕜] [TopologicalSpace 𝕜] :
    (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜) where
  toFun w k := w (k + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun k ↦ continuous_apply (k + 1)

@[simp]
lemma omegaBackwardShift_apply {𝕜 : Type*} [Semiring 𝕜] [TopologicalSpace 𝕜]
    (w : ℕ → 𝕜) (k : ℕ) : omegaBackwardShift 𝕜 w k = w (k + 1) :=
  rfl

/-- Iterates of `omegaBackwardShift` shift coordinates by `n`:
`((omegaBackwardShift 𝕜 ^ n) w) k = w (k + n)`. -/
lemma omegaBackwardShift_pow_apply {𝕜 : Type*} [Semiring 𝕜] [TopologicalSpace 𝕜]
    (n : ℕ) (w : ℕ → 𝕜) (k : ℕ) :
    ((omegaBackwardShift 𝕜 ^ n) w) k = w (k + n) := by
  induction n generalizing w k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change omegaBackwardShift 𝕜 ((omegaBackwardShift 𝕜 ^ n) w) k = w (k + (n + 1))
    rw [omegaBackwardShift_apply, ih]
    congr 1
    omega

/-- The canonical forward shift `F_e : ω →L[𝕜] ω` sending `(w_0, w_1, …) ↦ (0, w_0, w_1, …)`. -/
def omegaForwardShift (𝕜 : Type*) [Semiring 𝕜] [TopologicalSpace 𝕜] :
    (ℕ → 𝕜) →L[𝕜] (ℕ → 𝕜) where
  toFun w k := match k with
    | 0 => 0
    | j + 1 => w j
  map_add' w₁ w₂ := funext fun k ↦ by cases k <;> simp
  map_smul' c w := funext fun k ↦ by cases k <;> simp
  cont := continuous_pi fun k ↦ by
    cases k with
    | zero => exact continuous_const
    | succ j => exact continuous_apply j

@[simp]
lemma omegaForwardShift_apply_zero {𝕜 : Type*} [Semiring 𝕜] [TopologicalSpace 𝕜] (w : ℕ → 𝕜) :
    omegaForwardShift 𝕜 w 0 = 0 :=
  rfl

@[simp]
lemma omegaForwardShift_apply_succ {𝕜 : Type*} [Semiring 𝕜] [TopologicalSpace 𝕜]
    (w : ℕ → 𝕜) (j : ℕ) : omegaForwardShift 𝕜 w (j + 1) = w j :=
  rfl

/-- First-coordinate injection `c ↦ (c, 0, 0, …)` into `ω = ℕ → 𝕜` as a continuous linear map. -/
def omegaSingleZeroCLM (𝕜 : Type*) [Semiring 𝕜] [TopologicalSpace 𝕜] :
    𝕜 →L[𝕜] (ℕ → 𝕜) where
  toFun c k := match k with
    | 0 => c
    | _ + 1 => 0
  map_add' c₁ c₂ := funext fun k ↦ by cases k <;> simp
  map_smul' r c := funext fun k ↦ by cases k <;> simp
  cont := continuous_pi fun k ↦ by
    cases k with
    | zero => exact continuous_id
    | succ _ => exact continuous_const

@[simp]
lemma omegaSingleZeroCLM_apply_zero {𝕜 : Type*} [Semiring 𝕜] [TopologicalSpace 𝕜] (c : 𝕜) :
    omegaSingleZeroCLM 𝕜 c 0 = c :=
  rfl

@[simp]
lemma omegaSingleZeroCLM_apply_succ {𝕜 : Type*} [Semiring 𝕜] [TopologicalSpace 𝕜]
    (c : 𝕜) (j : ℕ) : omegaSingleZeroCLM 𝕜 c (j + 1) = 0 :=
  rfl

section BasisShiftIdentities

variable {𝕜 M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup M] [NormedSpace 𝕜 M]

/-- If `F : M →L[𝕜] M` shifts a Schauder basis `b` forward (`F (b k) = b (k + 1)`), then `F` shifts
coordinate functionals by `b.coord (k + 1) (F m) = b.coord k m` and `b.coord 0 (F m) = 0`. -/
lemma coord_forwardShift (b : SchauderBasis 𝕜 M) {F : M →L[𝕜] M}
    (hF : ∀ k : ℕ, F (b k) = b (k + 1)) :
    (∀ m : M, b.coord 0 (F m) = 0) ∧ (∀ (k : ℕ) (m : M), b.coord (k + 1) (F m) = b.coord k m) := by
  have h0_eq : (b.coord 0).comp F = 0 := by
    refine ContinuousLinearMap.ext_on b.dense_span ?_
    rintro _ ⟨j, rfl⟩
    simp [hF j, b.ortho]
  have hsucc_eq : ∀ k : ℕ, (b.coord (k + 1)).comp F = b.coord k := fun k ↦ by
    refine ContinuousLinearMap.ext_on b.dense_span ?_
    rintro _ ⟨j, rfl⟩
    simp only [ContinuousLinearMap.comp_apply, hF j, b.ortho, Pi.single_apply]
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj]
  exact ⟨fun m ↦ DFunLike.congr_fun h0_eq m, fun k m ↦ DFunLike.congr_fun (hsucc_eq k) m⟩

/-- If `F, B : M →L[𝕜] M` are forward and backward shifts along `b : SchauderBasis 𝕜 M`, then
`B ∘ F = id` and `F (B m) + b.coord 0 m • b 0 = m` for all `m : M`. -/
lemma backward_forward_shift_identities (b : SchauderBasis 𝕜 M) {F B : M →L[𝕜] M}
    (hF : ∀ k : ℕ, F (b k) = b (k + 1)) (hB0 : B (b 0) = 0)
    (hB_succ : ∀ k : ℕ, B (b (k + 1)) = b k) :
    (∀ m : M, B (F m) = m) ∧ (∀ m : M, F (B m) + b.coord 0 m • b 0 = m) := by
  have hBF : B.comp F = ContinuousLinearMap.id 𝕜 M := by
    refine ContinuousLinearMap.ext_on b.dense_span ?_
    rintro _ ⟨j, rfl⟩
    simp [hF j, hB_succ j]
  have hFB : F.comp B + (b.coord 0).smulRight (b 0) = ContinuousLinearMap.id 𝕜 M := by
    refine ContinuousLinearMap.ext_on b.dense_span ?_
    rintro _ ⟨j, rfl⟩
    cases j with
    | zero =>
      simp [hB0, b.ortho]
    | succ k =>
      simp [hB_succ k, hF k, b.ortho]
  exact ⟨fun m ↦ DFunLike.congr_fun hBF m, fun m ↦ DFunLike.congr_fun hFB m⟩

end BasisShiftIdentities

end OmegaAndBasisShifts

section Theorems31And32

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Continuous linear equivalence on products induced by `e₁ : E₁ ≃L[𝕜] F₁` and
`e₂ : E₂ ≃L[𝕜] F₂` over any topological semiring `𝕜`. -/
private def cleProdCongr {R E₁ E₂ F₁ F₂ : Type*} [Semiring R]
    [AddCommMonoid E₁] [AddCommMonoid E₂] [AddCommMonoid F₁] [AddCommMonoid F₂]
    [Module R E₁] [Module R E₂] [Module R F₁] [Module R F₂]
    [TopologicalSpace E₁] [TopologicalSpace E₂] [TopologicalSpace F₁] [TopologicalSpace F₂]
    (e₁ : E₁ ≃L[R] F₁) (e₂ : E₂ ≃L[R] F₂) : (E₁ × E₂) ≃L[R] (F₁ × F₂) where
  toLinearEquiv := e₁.toLinearEquiv.prodCongr e₂.toLinearEquiv
  continuous_toFun := (e₁.continuous.comp continuous_fst).prodMk (e₂.continuous.comp continuous_snd)
  continuous_invFun :=
    (e₁.symm.continuous.comp continuous_fst).prodMk (e₂.symm.continuous.comp continuous_snd)

/-- The explicit continuous linear operator on `(M × Q) × (ℕ → 𝕜)` representing the model operator
`Tz = 2 P_Y z + 2 F_u(P_M z) + [P_ω z]_0 u_0 + B_e(P_ω z)` from the proof of Theorem 3.1 (where `Q`
plays the role of the topological complement `Y` of `M`). -/
noncomputable def splitShiftOperator {M Q : Submodule 𝕜 X} (b0 : M) (F : M →L[𝕜] M) :
    ((M × Q) × (ℕ → 𝕜)) →L[𝕜] ((M × Q) × (ℕ → 𝕜)) :=
  let fstMQ := ContinuousLinearMap.fst 𝕜 (M × Q) (ℕ → 𝕜)
  let sndOmega := ContinuousLinearMap.snd 𝕜 (M × Q) (ℕ → 𝕜)
  let projM : ((M × Q) × (ℕ → 𝕜)) →L[𝕜] M := (ContinuousLinearMap.fst 𝕜 M Q).comp fstMQ
  let projQ : ((M × Q) × (ℕ → 𝕜)) →L[𝕜] Q := (ContinuousLinearMap.snd 𝕜 M Q).comp fstMQ
  let eval0 : ((M × Q) × (ℕ → 𝕜)) →L[𝕜] 𝕜 := (ContinuousLinearMap.proj (R := 𝕜) 0).comp sndOmega
  let mPart : ((M × Q) × (ℕ → 𝕜)) →L[𝕜] M :=
    (2 : 𝕜) • (F.comp projM) + eval0.smulRight b0
  let qPart : ((M × Q) × (ℕ → 𝕜)) →L[𝕜] Q := (2 : 𝕜) • projQ
  let wPart : ((M × Q) × (ℕ → 𝕜)) →L[𝕜] (ℕ → 𝕜) := (omegaBackwardShift 𝕜).comp sndOmega
  (mPart.prod qPart).prod wPart

@[simp]
lemma splitShiftOperator_apply {M Q : Submodule 𝕜 X} (b0 : M) (F : M →L[𝕜] M)
    (m : M) (y : Q) (w : ℕ → 𝕜) :
    splitShiftOperator b0 F ((m, y), w) =
      (((2 : 𝕜) • F m + w 0 • b0, (2 : 𝕜) • y), omegaBackwardShift 𝕜 w) :=
  rfl

/-- Iterates of `splitShiftOperator` scale the `Q`-component by `2^n` and shift the `ω`-component
by `n`. -/
private lemma splitShiftOperator_pow_q_and_w {M Q : Submodule 𝕜 X} (b0 : M) (F : M →L[𝕜] M)
    (n : ℕ) (m : M) (y : Q) (w : ℕ → 𝕜) :
    ((splitShiftOperator b0 F ^ n) ((m, y), w)).1.2 = (2 : 𝕜) ^ n • y ∧
      ((splitShiftOperator b0 F ^ n) ((m, y), w)).2 = (omegaBackwardShift 𝕜 ^ n) w := by
  induction n generalizing m y w with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    let z_n := (splitShiftOperator b0 F ^ n) ((m, y), w)
    change (splitShiftOperator b0 F ((z_n.1.1, z_n.1.2), z_n.2)).1.2 = _ ∧
      (splitShiftOperator b0 F ((z_n.1.1, z_n.1.2), z_n.2)).2 = _
    rw [splitShiftOperator_apply]
    rcases ih m y w with ⟨hq, hw⟩
    constructor
    · dsimp only
      rw [hq, smul_smul, ← pow_succ']
    · dsimp only
      rw [hw, pow_succ']
      rfl

/-- Along a Schauder basis `b : SchauderBasis 𝕜 M` with forward shift `F`, iterating
`splitShiftOperator (b 0) F` transforms the `M`-coordinates by
`b.coord (k + n) (P_M (S^n z)) = 2^n * b.coord k m` and, at index `0`, injects `w n`:
`b.coord 0 (P_M (S^(n + 1) z)) = w n`. -/
private lemma splitShiftOperator_pow_coord {M Q : Submodule 𝕜 X}
    (b : SchauderBasis 𝕜 M) {F : M →L[𝕜] M} (hF : ∀ k : ℕ, F (b k) = b (k + 1))
    (m : M) (y : Q) (w : ℕ → 𝕜) :
    (∀ (n k : ℕ),
      b.coord (k + n) (((splitShiftOperator (b 0) F ^ n) ((m, y), w)).1.1) =
        (2 : 𝕜) ^ n * b.coord k m) ∧
    (∀ n : ℕ,
      b.coord 0 (((splitShiftOperator (b 0) F ^ (n + 1)) ((m, y), w)).1.1) = w n) := by
  obtain ⟨hF0, hF_succ⟩ := coord_forwardShift b hF
  refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
  · induction n with
    | zero => intro k; simp
    | succ n ih =>
      intro k
      rw [pow_succ']
      let z_n := (splitShiftOperator (b 0) F ^ n) ((m, y), w)
      change b.coord (k + (n + 1)) ((splitShiftOperator (b 0) F ((z_n.1.1, z_n.1.2), z_n.2)).1.1) =
        (2 : 𝕜) ^ (n + 1) * b.coord k m
      rw [splitShiftOperator_apply]
      dsimp only
      have hk_eq : k + (n + 1) = (k + n) + 1 := by omega
      have hb0_zero : b.coord ((k + n) + 1) (b 0) = 0 := by
        rw [b.ortho]
        simp
      rw [hk_eq, map_add, map_smul, map_smul, hF_succ, hb0_zero, smul_zero, add_zero,
        ih k, smul_eq_mul, pow_succ']
      ring
  · rw [pow_succ']
    let z_n := (splitShiftOperator (b 0) F ^ n) ((m, y), w)
    change b.coord 0 ((splitShiftOperator (b 0) F ((z_n.1.1, z_n.1.2), z_n.2)).1.1) = w n
    rw [splitShiftOperator_apply]
    dsimp only
    have hw_n : z_n.2 0 = w n := by
      have hw := (splitShiftOperator_pow_q_and_w (b 0) F n m y w).2
      have h0 := congrFun hw 0
      rwa [omegaBackwardShift_pow_apply, zero_add] at h0
    have hb0_one : b.coord 0 (b 0) = 1 := by
      rw [b.ortho]
      simp
    rw [map_add, map_smul, map_smul, hF0, smul_zero, zero_add, hb0_one,
      smul_eq_mul, mul_one, hw_n]

/-- Single-seminorm orbit unboundedness for the conjugated Theorem 3.1 operator `T` on
`X × (ℕ → 𝕜)` with respect to the continuous seminorm `q(x, w) = ‖x‖`. -/
private lemma prodShiftOperator_norm_fst_unbounded
    {M Q : Submodule 𝕜 X} [CompleteSpace M] (eSplit : X ≃L[𝕜] M × Q)
    (b : SchauderBasis 𝕜 M) {δ : ℝ} (hδ : 0 < δ) (hb_low : ∀ k : ℕ, δ ≤ ‖b k‖)
    {F : M →L[𝕜] M} (hF : ∀ k : ℕ, F (b k) = b (k + 1)) :
    let eFull : (X × (ℕ → 𝕜)) ≃L[𝕜] ((M × Q) × (ℕ → 𝕜)) :=
      cleProdCongr eSplit (ContinuousLinearEquiv.refl 𝕜 (ℕ → 𝕜))
    let S := splitShiftOperator (Q := Q) (b 0) F
    let T : (X × (ℕ → 𝕜)) →L[𝕜] (X × (ℕ → 𝕜)) :=
      (eFull.symm : ((M × Q) × (ℕ → 𝕜)) →L[𝕜] (X × (ℕ → 𝕜))).comp
        (S.comp (eFull : (X × (ℕ → 𝕜)) →L[𝕜] ((M × Q) × (ℕ → 𝕜))))
    let q : Seminorm 𝕜 (X × (ℕ → 𝕜)) :=
      (normSeminorm 𝕜 X).comp (ContinuousLinearMap.fst 𝕜 X (ℕ → 𝕜)).toLinearMap
    ∀ z : X × (ℕ → 𝕜), z ≠ 0 → ¬ BddAbove (Set.range fun n : ℕ ↦ q ((T ^ n) z)) := by
  intro eFull S T q z hz ⟨B_ub, hB_ub⟩
  have hT_pow : ∀ n : ℕ, ∀ u : X × (ℕ → 𝕜), (T ^ n) u = eFull.symm ((S ^ n) (eFull u)) := by
    intro n
    induction n with
    | zero => intro u; simp
    | succ n ih =>
      intro u
      rw [pow_succ', pow_succ']
      change eFull.symm (S (eFull ((T ^ n) u))) = eFull.symm (S ((S ^ n) (eFull u)))
      rw [ih u, eFull.apply_symm_apply]
  set C_split : ℝ := max ‖(eSplit : X →L[𝕜] M × Q)‖ 1
  have hC_pos : 0 < C_split := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have h_bound_MQ : ∀ n : ℕ,
      ‖((S ^ n) (eFull z)).1‖ ≤ C_split * q ((T ^ n) z) := by
    intro n
    have hfst : ((T ^ n) z).1 = eSplit.symm (((S ^ n) (eFull z)).1) := by
      rw [hT_pow n z]
      rfl
    have h1 : ‖((S ^ n) (eFull z)).1‖ = ‖eSplit ((T ^ n) z).1‖ := by
      rw [hfst, eSplit.apply_symm_apply]
    rw [h1]
    calc ‖eSplit ((T ^ n) z).1‖
        ≤ ‖(eSplit : X →L[𝕜] M × Q)‖ * ‖((T ^ n) z).1‖ := (eSplit : X →L[𝕜] M × Q).le_opNorm _
      _ ≤ C_split * q ((T ^ n) z) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  let m₀ : M := (eFull z).1.1
  let y₀ : Q := (eFull z).1.2
  let w₀ : ℕ → 𝕜 := (eFull z).2
  have hz_split : eFull z = ((m₀, y₀), w₀) := rfl
  have hm_growth : ∀ (z_star : X × (ℕ → 𝕜)),
      (∀ r : ℕ, q ((T ^ r) z_star) ≤ max B_ub 0) →
      (eFull z_star).1.1 = 0 := by
    intro z_star hq_le
    by_contra hm_ne
    have h_not_all_zero : ¬ ∀ k : ℕ, b.coord k (eFull z_star).1.1 = 0 := by
      intro hall
      have hproj0 : ∀ n : ℕ, b.proj n (eFull z_star).1.1 = 0 := fun n ↦ by
        simp [SchauderBasis.proj_apply, hall]
      have htend := b.tendsto_proj (eFull z_star).1.1
      simp only [hproj0] at htend
      exact hm_ne (tendsto_nhds_unique htend tendsto_const_nhds)
    push Not at h_not_all_zero
    obtain ⟨k₀, hk₀⟩ := h_not_all_zero
    have hk₀_pos : 0 < ‖b.coord k₀ (eFull z_star).1.1‖ := norm_pos_iff.mpr hk₀
    let K_const : ℝ := (2 * (b.nnNormProjBound : ℝ) / δ) * C_split * (max B_ub 0 + 1)
    have htend : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n * ‖b.coord k₀ (eFull z_star).1.1‖)
        atTop atTop :=
      Tendsto.atTop_mul_const hk₀_pos (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    obtain ⟨n, hn_gt⟩ := (tendsto_atTop.mp htend (K_const + 1)).exists
    have hcoord_n :=
      (splitShiftOperator_pow_coord b hF (eFull z_star).1.1 (eFull z_star).1.2 (eFull z_star).2).1
        n k₀
    have hlhs : (2 : ℝ) ^ n * ‖b.coord k₀ (eFull z_star).1.1‖ =
        ‖b.coord (k₀ + n) (((S ^ n) (eFull z_star)).1.1)‖ := by
      have h1 : ‖(2 : 𝕜) ^ n * b.coord k₀ (eFull z_star).1.1‖ =
          (2 : ℝ) ^ n * ‖b.coord k₀ (eFull z_star).1.1‖ := by
        rw [norm_mul, norm_pow]; norm_num
      rw [← h1, ← hcoord_n]
    have hcoord_norm : ‖b.coord (k₀ + n)‖ ≤ 2 * (b.nnNormProjBound : ℝ) / δ := by
      calc ‖b.coord (k₀ + n)‖
          ≤ 2 * (b.nnNormProjBound : ℝ) / ‖b (k₀ + n)‖ :=
            norm_coord_le_two_mul_nnnormProjBound_div b (k₀ + n)
        _ ≤ 2 * (b.nnNormProjBound : ℝ) / δ :=
            div_le_div_of_nonneg_left (by positivity) hδ (hb_low (k₀ + n))
    have hM_le_MQ : ‖((S ^ n) (eFull z_star)).1.1‖ ≤ ‖((S ^ n) (eFull z_star)).1‖ := by
      rw [Prod.norm_def]
      exact le_max_left _ _
    have hq_n : q ((T ^ n) z_star) ≤ max B_ub 0 := hq_le n
    have h_Sn_le : ‖((S ^ n) (eFull z_star)).1.1‖ ≤ C_split * (max B_ub 0 + 1) := by
      have h1 : ((T ^ n) z_star).1 = eSplit.symm (((S ^ n) (eFull z_star)).1) := by
        rw [hT_pow n z_star]; rfl
      have h2 : ‖((S ^ n) (eFull z_star)).1‖ ≤ C_split * q ((T ^ n) z_star) := by
        have heq : ‖((S ^ n) (eFull z_star)).1‖ = ‖eSplit ((T ^ n) z_star).1‖ := by
          rw [h1, eSplit.apply_symm_apply]
        rw [heq]
        exact ((eSplit : X →L[𝕜] M × Q).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      exact hM_le_MQ.trans (h2.trans (mul_le_mul_of_nonneg_left (by linarith) hC_pos.le))
    have hrhs : ‖b.coord (k₀ + n) (((S ^ n) (eFull z_star)).1.1)‖ ≤ K_const := by
      calc ‖b.coord (k₀ + n) (((S ^ n) (eFull z_star)).1.1)‖
          ≤ ‖b.coord (k₀ + n)‖ * ‖((S ^ n) (eFull z_star)).1.1‖ :=
            (b.coord (k₀ + n)).le_opNorm _
        _ ≤ (2 * (b.nnNormProjBound : ℝ) / δ) * (C_split * (max B_ub 0 + 1)) :=
            mul_le_mul hcoord_norm h_Sn_le (norm_nonneg _) (by positivity)
        _ = K_const := by dsimp only [K_const]; ring
    linarith
  have hq_le_z : ∀ r : ℕ, q ((T ^ r) z) ≤ max B_ub 0 := fun r ↦
    (hB_ub ⟨r, rfl⟩).trans (le_max_left _ _)
  have hm₀_zero : m₀ = 0 := hm_growth z hq_le_z
  have hy₀_zero : y₀ = 0 := by
    by_contra hy_ne
    have hy_pos : 0 < ‖y₀‖ := norm_pos_iff.mpr hy_ne
    have htend : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n * ‖y₀‖) atTop atTop :=
      Tendsto.atTop_mul_const hy_pos (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    obtain ⟨n, hn_gt⟩ := (tendsto_atTop.mp htend (C_split * max B_ub 0 + 1)).exists
    have hqn_eq := (splitShiftOperator_pow_q_and_w (b 0) F n m₀ y₀ w₀).1
    have hnorm_y : (2 : ℝ) ^ n * ‖y₀‖ = ‖((S ^ n) (eFull z)).1.2‖ := by
      change _ = ‖((splitShiftOperator (b 0) F ^ n) ((m₀, y₀), w₀)).1.2‖
      rw [hqn_eq, norm_smul, norm_pow]
      norm_num
    have hle_MQ : ‖((S ^ n) (eFull z)).1.2‖ ≤ ‖((S ^ n) (eFull z)).1‖ := by
      rw [Prod.norm_def]
      exact le_max_right _ _
    have hle_B : ‖((S ^ n) (eFull z)).1‖ ≤ C_split * max B_ub 0 :=
      (h_bound_MQ n).trans (mul_le_mul_of_nonneg_left (hq_le_z n) hC_pos.le)
    linarith
  have hw₀_zero : w₀ = 0 := by
    ext k₀
    have hk₀_coord :=
      (splitShiftOperator_pow_coord b hF m₀ y₀ w₀).2 k₀
    let z_shift : X × (ℕ → 𝕜) := (T ^ (k₀ + 1)) z
    have hq_le_shift : ∀ r : ℕ, q ((T ^ r) z_shift) ≤ max B_ub 0 := fun r ↦ by
      have hpow : (T ^ r) z_shift = (T ^ (r + (k₀ + 1))) z := by
        dsimp only [z_shift]
        rw [pow_add T r (k₀ + 1)]
        rfl
      rw [hpow]
      exact hq_le_z (r + (k₀ + 1))
    have hm_shift_zero : (eFull z_shift).1.1 = 0 := hm_growth z_shift hq_le_shift
    have heFull_shift : eFull z_shift = (S ^ (k₀ + 1)) (eFull z) := by
      dsimp only [z_shift]
      rw [hT_pow (k₀ + 1) z, eFull.apply_symm_apply]
    rw [heFull_shift] at hm_shift_zero
    have h0 : b.coord 0 (((S ^ (k₀ + 1)) (eFull z)).1.1) = 0 := by
      rw [hm_shift_zero, map_zero]
    exact hk₀_coord.symm.trans h0
  have hez0 : eFull z = 0 := by
    rw [hz_split, hm₀_zero, hy₀_zero, hw₀_zero]
    rfl
  exact hz (eFull.injective (hez0.trans (map_zero eFull).symm))

/-- The explicit continuous linear inverse on `(M × Q) × (ℕ → 𝕜)` corresponding to
`T⁻¹ z = (1/2) P_Y z + (1/2) B_u(P_M z) + [P_M z]_0 e_0 + F_e(P_ω z)` in the proof of Theorem 3.2.
Note the factor `2⁻¹` on `B m` and on `y`, matching `(2 • F m + w 0 • b 0, 2 • y)`. -/
noncomputable def splitShiftInverse {M Q : Submodule 𝕜 X} (coord0 : StrongDual 𝕜 M)
    (B : M →L[𝕜] M) :
    ((M × Q) × (ℕ → 𝕜)) →L[𝕜] ((M × Q) × (ℕ → 𝕜)) :=
  let fstMQ := ContinuousLinearMap.fst 𝕜 (M × Q) (ℕ → 𝕜)
  let sndOmega := ContinuousLinearMap.snd 𝕜 (M × Q) (ℕ → 𝕜)
  let projM : ((M × Q) × (ℕ → 𝕜)) →L[𝕜] M := (ContinuousLinearMap.fst 𝕜 M Q).comp fstMQ
  let projQ : ((M × Q) × (ℕ → 𝕜)) →L[𝕜] Q := (ContinuousLinearMap.snd 𝕜 M Q).comp fstMQ
  let mPart : ((M × Q) × (ℕ → 𝕜)) →L[𝕜] M := (2 : 𝕜)⁻¹ • (B.comp projM)
  let qPart : ((M × Q) × (ℕ → 𝕜)) →L[𝕜] Q := (2 : 𝕜)⁻¹ • projQ
  let wPart : ((M × Q) × (ℕ → 𝕜)) →L[𝕜] (ℕ → 𝕜) :=
    (omegaSingleZeroCLM 𝕜).comp (coord0.comp projM) + (omegaForwardShift 𝕜).comp sndOmega
  (mPart.prod qPart).prod wPart

@[simp]
lemma splitShiftInverse_apply {M Q : Submodule 𝕜 X} (coord0 : StrongDual 𝕜 M) (B : M →L[𝕜] M)
    (m : M) (y : Q) (w : ℕ → 𝕜) :
    splitShiftInverse coord0 B ((m, y), w) =
      (((2 : 𝕜)⁻¹ • B m, (2 : 𝕜)⁻¹ • y),
        omegaSingleZeroCLM 𝕜 (coord0 m) + omegaForwardShift 𝕜 w) :=
  rfl

/-- **Theorem 3.1 (`\label{The:X+omega.pos-exp}`)**: if a Banach space `X` over `ℝ` or `ℂ` admits a
topologically complemented closed subspace `M ≤ X` with a Schauder basis `b : SchauderBasis 𝕜 M`
whose vectors are uniformly bounded away from zero in norm (`∃ δ > 0, ∀ k, δ ≤ ‖b k‖`) and along
which the forward shift `F : M →L[𝕜] M` (`∀ k, F (b k) = b (k + 1)`) is continuous, then the
Fréchet space `X × (ℕ → 𝕜)` (`X ⊕ ω`) admits a continuous linear operator `T` that is positively
expansive both in the seminorm sense (`Dynamics.IsPositivelyExpansiveCLM T`) and metrically with
respect to **every** translation-invariant pseudometric inducing the product topology. -/
theorem exists_positivelyExpansive_prod_pi_nat_of_schauderBasis [CompleteSpace X]
    {M : Submodule 𝕜 X} (hM_compl : M.ClosedComplemented)
    (b : SchauderBasis 𝕜 M) (hb_low : ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℕ, δ ≤ ‖b k‖)
    {F : M →L[𝕜] M} (hF : ∀ k : ℕ, F (b k) = b (k + 1)) :
    ∃ T : (X × (ℕ → 𝕜)) →L[𝕜] (X × (ℕ → 𝕜)),
      Dynamics.IsPositivelyExpansiveCLM T ∧
      ∀ (pm : PseudoMetricSpace (X × (ℕ → 𝕜))),
        pm.toUniformSpace.toTopologicalSpace = instTopologicalSpaceProd →
        (∀ x y z : X × (ℕ → 𝕜), @dist _ pm.toDist (x + z) (y + z) = @dist _ pm.toDist x y) →
        @Dynamics.IsPositivelyExpansive (X × (ℕ → 𝕜)) pm ⇑T := by
  have : CompleteSpace M := hM_compl.isClosed.completeSpace_coe
  obtain ⟨δ, hδ, hb_δ⟩ := hb_low
  obtain ⟨Q, eSplit, _, _, _⟩ := hM_compl.exists_submodule_equiv_prod
  let eFull : (X × (ℕ → 𝕜)) ≃L[𝕜] ((M × Q) × (ℕ → 𝕜)) :=
    cleProdCongr eSplit (ContinuousLinearEquiv.refl 𝕜 (ℕ → 𝕜))
  let S := splitShiftOperator (Q := Q) (b 0) F
  let T : (X × (ℕ → 𝕜)) →L[𝕜] (X × (ℕ → 𝕜)) :=
    (eFull.symm : ((M × Q) × (ℕ → 𝕜)) →L[𝕜] (X × (ℕ → 𝕜))).comp
      (S.comp (eFull : (X × (ℕ → 𝕜)) →L[𝕜] ((M × Q) × (ℕ → 𝕜))))
  let q : Seminorm 𝕜 (X × (ℕ → 𝕜)) :=
    (normSeminorm 𝕜 X).comp (ContinuousLinearMap.fst 𝕜 X (ℕ → 𝕜)).toLinearMap
  have hq_cont : Continuous q := continuous_norm.comp continuous_fst
  have hunb := prodShiftOperator_norm_fst_unbounded eSplit b hδ hb_δ hF
  obtain ⟨hpos_clm, hpos_met⟩ :=
    isPositivelyExpansive_of_exists_fixed_seminorm_unbounded hq_cont hunb
  exact ⟨T, hpos_clm, hpos_met⟩

/-- Infimum-formulation of **Theorem 3.1 (`\label{The:X+omega.pos-exp}`)** using
`0 < ⨅ k, ‖b k‖`. -/
theorem exists_positivelyExpansive_prod_pi_nat_of_iInf_pos [CompleteSpace X]
    {M : Submodule 𝕜 X} (hM_compl : M.ClosedComplemented)
    (b : SchauderBasis 𝕜 M) (hb_inf : 0 < ⨅ k : ℕ, ‖b k‖)
    {F : M →L[𝕜] M} (hF : ∀ k : ℕ, F (b k) = b (k + 1)) :
    ∃ T : (X × (ℕ → 𝕜)) →L[𝕜] (X × (ℕ → 𝕜)),
      Dynamics.IsPositivelyExpansiveCLM T ∧
      ∀ (pm : PseudoMetricSpace (X × (ℕ → 𝕜))),
        pm.toUniformSpace.toTopologicalSpace = instTopologicalSpaceProd →
        (∀ x y z : X × (ℕ → 𝕜), @dist _ pm.toDist (x + z) (y + z) = @dist _ pm.toDist x y) →
        @Dynamics.IsPositivelyExpansive (X × (ℕ → 𝕜)) pm ⇑T :=
  exists_positivelyExpansive_prod_pi_nat_of_schauderBasis hM_compl b
    ((pos_ciInf_norm_iff_exists_pos_le b).mp hb_inf) hF

/-- **Theorem 3.2 (`\label{The:X+omega.exp}`)**: if a Banach space `X` over `ℝ` or `ℂ` admits a
topologically complemented closed subspace `M ≤ X` with a Schauder basis `b : SchauderBasis 𝕜 M`
uniformly bounded away from zero in norm (`∃ δ > 0, ∀ k, δ ≤ ‖b k‖`) along which both the forward
shift `F : M →L[𝕜] M` (`∀ k, F (b k) = b (k + 1)`) and the backward shift `B : M →L[𝕜] M`
(`B (b 0) = 0` and `∀ k, B (b (k + 1)) = b k`) are continuous, then `X × (ℕ → 𝕜)` (`X ⊕ ω`) admits
a continuous linear automorphism `T : (X × (ℕ → 𝕜)) ≃L[𝕜] (X × (ℕ → 𝕜))` that is positively
expansive and two-sided expansive (both in the seminorm sense and with respect to every
translation-invariant pseudometric inducing the product topology). -/
theorem exists_expansive_prod_pi_nat_of_schauderBasis [CompleteSpace X]
    {M : Submodule 𝕜 X} (hM_compl : M.ClosedComplemented)
    (b : SchauderBasis 𝕜 M) (hb_low : ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℕ, δ ≤ ‖b k‖)
    {F B : M →L[𝕜] M} (hF : ∀ k : ℕ, F (b k) = b (k + 1))
    (hB0 : B (b 0) = 0) (hB_succ : ∀ k : ℕ, B (b (k + 1)) = b k) :
    ∃ T : (X × (ℕ → 𝕜)) ≃L[𝕜] (X × (ℕ → 𝕜)),
      Dynamics.IsPositivelyExpansiveCLM (T : (X × (ℕ → 𝕜)) →L[𝕜] (X × (ℕ → 𝕜))) ∧
      Dynamics.IsExpansiveCLM T ∧
      ∀ (pm : PseudoMetricSpace (X × (ℕ → 𝕜)))
        (htop : pm.toUniformSpace.toTopologicalSpace = instTopologicalSpaceProd),
        (∀ x y z : X × (ℕ → 𝕜), @dist _ pm.toDist (x + z) (y + z) = @dist _ pm.toDist x y) →
        @Dynamics.IsPositivelyExpansive (X × (ℕ → 𝕜)) pm ⇑T ∧
          @Dynamics.IsTwoSidedExpansive (X × (ℕ → 𝕜)) pm
            (cleToHomeomorph T pm.toUniformSpace.toTopologicalSpace htop) := by
  have : CompleteSpace M := hM_compl.isClosed.completeSpace_coe
  obtain ⟨δ, hδ, hb_δ⟩ := hb_low
  obtain ⟨Q, eSplit, _, _, _⟩ := hM_compl.exists_submodule_equiv_prod
  obtain ⟨hF0, _⟩ := coord_forwardShift b hF
  obtain ⟨hBF, hFB⟩ := backward_forward_shift_identities b hF hB0 hB_succ
  have h2_ne : (2 : 𝕜) ≠ 0 := two_ne_zero
  let S := splitShiftOperator (Q := Q) (b 0) F
  let Sinv := splitShiftInverse (Q := Q) (b.coord 0) B
  have hleft : Function.LeftInverse Sinv S := by
    rintro ⟨⟨m, y⟩, w⟩
    rw [splitShiftOperator_apply, splitShiftInverse_apply]
    have hb0_one : b.coord 0 (b 0) = 1 := by
      rw [b.ortho]
      simp
    refine Prod.ext (Prod.ext ?_ ?_) (funext fun k ↦ ?_)
    · dsimp only
      rw [map_add, map_smul, map_smul, hBF m, hB0, smul_zero, add_zero, smul_smul,
        inv_mul_cancel₀ h2_ne, one_smul]
    · dsimp only
      rw [smul_smul, inv_mul_cancel₀ h2_ne, one_smul]
    · dsimp only [Pi.add_apply]
      rw [map_add, map_smul, map_smul, hF0 m, smul_zero, zero_add, hb0_one,
        smul_eq_mul, mul_one]
      cases k with
      | zero => simp
      | succ j => simp
  have hright : Function.RightInverse Sinv S := by
    rintro ⟨⟨m, y⟩, w⟩
    rw [splitShiftInverse_apply, splitShiftOperator_apply]
    refine Prod.ext (Prod.ext ?_ ?_) (funext fun k ↦ ?_)
    · dsimp only [Pi.add_apply, omegaSingleZeroCLM_apply_zero, omegaForwardShift_apply_zero]
      rw [add_zero, map_smul, smul_smul, mul_inv_cancel₀ h2_ne, one_smul]
      exact hFB m
    · dsimp only
      rw [smul_smul, mul_inv_cancel₀ h2_ne, one_smul]
    · dsimp only [omegaBackwardShift_apply, Pi.add_apply]
      simp
  let Se : ((M × Q) × (ℕ → 𝕜)) ≃L[𝕜] ((M × Q) × (ℕ → 𝕜)) :=
    ContinuousLinearEquiv.equivOfInverse S Sinv hleft hright
  let eFull : (X × (ℕ → 𝕜)) ≃L[𝕜] ((M × Q) × (ℕ → 𝕜)) :=
    cleProdCongr eSplit (ContinuousLinearEquiv.refl 𝕜 (ℕ → 𝕜))
  let T : (X × (ℕ → 𝕜)) ≃L[𝕜] (X × (ℕ → 𝕜)) := eFull.trans (Se.trans eFull.symm)
  have hT_coe : (T : (X × (ℕ → 𝕜)) →L[𝕜] (X × (ℕ → 𝕜))) =
      (eFull.symm : ((M × Q) × (ℕ → 𝕜)) →L[𝕜] (X × (ℕ → 𝕜))).comp
        (S.comp (eFull : (X × (ℕ → 𝕜)) →L[𝕜] ((M × Q) × (ℕ → 𝕜)))) := by
    ext z <;> rfl
  let q : Seminorm 𝕜 (X × (ℕ → 𝕜)) :=
    (normSeminorm 𝕜 X).comp (ContinuousLinearMap.fst 𝕜 X (ℕ → 𝕜)).toLinearMap
  have hq_cont : Continuous q := continuous_norm.comp continuous_fst
  have hunb : ∀ z : X × (ℕ → 𝕜), z ≠ 0 →
      ¬ BddAbove (Set.range fun n : ℕ ↦
        q (((T : (X × (ℕ → 𝕜)) →L[𝕜] (X × (ℕ → 𝕜))) ^ n) z)) := by
    rw [hT_coe]
    exact prodShiftOperator_norm_fst_unbounded eSplit b hδ hb_δ hF
  obtain ⟨hpos_clm, hpos_met⟩ :=
    isPositivelyExpansive_of_exists_fixed_seminorm_unbounded hq_cont hunb
  obtain ⟨hexp_clm, hexp_met⟩ :=
    isTwoSidedExpansive_of_exists_fixed_seminorm_unbounded hq_cont hunb
  exact ⟨T, hpos_clm, hexp_clm, fun pm htop hinv ↦ ⟨hpos_met pm htop hinv, hexp_met pm htop hinv⟩⟩

/-- Infimum-formulation of **Theorem 3.2 (`\label{The:X+omega.exp}`)** using `0 < ⨅ k, ‖b k‖`. -/
theorem exists_expansive_prod_pi_nat_of_iInf_pos [CompleteSpace X]
    {M : Submodule 𝕜 X} (hM_compl : M.ClosedComplemented)
    (b : SchauderBasis 𝕜 M) (hb_inf : 0 < ⨅ k : ℕ, ‖b k‖)
    {F B : M →L[𝕜] M} (hF : ∀ k : ℕ, F (b k) = b (k + 1))
    (hB0 : B (b 0) = 0) (hB_succ : ∀ k : ℕ, B (b (k + 1)) = b k) :
    ∃ T : (X × (ℕ → 𝕜)) ≃L[𝕜] (X × (ℕ → 𝕜)),
      Dynamics.IsPositivelyExpansiveCLM (T : (X × (ℕ → 𝕜)) →L[𝕜] (X × (ℕ → 𝕜))) ∧
      Dynamics.IsExpansiveCLM T ∧
      ∀ (pm : PseudoMetricSpace (X × (ℕ → 𝕜)))
        (htop : pm.toUniformSpace.toTopologicalSpace = instTopologicalSpaceProd),
        (∀ x y z : X × (ℕ → 𝕜), @dist _ pm.toDist (x + z) (y + z) = @dist _ pm.toDist x y) →
        @Dynamics.IsPositivelyExpansive (X × (ℕ → 𝕜)) pm ⇑T ∧
          @Dynamics.IsTwoSidedExpansive (X × (ℕ → 𝕜)) pm
            (cleToHomeomorph T pm.toUniformSpace.toTopologicalSpace htop) :=
  exists_expansive_prod_pi_nat_of_schauderBasis hM_compl b
    ((pos_ciInf_norm_iff_exists_pos_le b).mp hb_inf) hF hB0 hB_succ

end Theorems31And32

end Papers.arxiv_2610_19954
