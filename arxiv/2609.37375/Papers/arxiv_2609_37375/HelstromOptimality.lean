module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Lesniewski, "Consistent histories
   and the ultrametric on infinite tensor products", arXiv:2609.37375 (v1),
   https://arxiv.org/abs/2609.37375. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2609_37375.Basic

/-!
# Pure-State Helstrom Optimality and Binary POVM Discrimination

This module formalizes two-outcome operator POVMs on complex inner product spaces, the spectral
decomposition of the pure-state difference operator
$\rho_0 - \rho_1 = \sqrt{1 - q^2}(|w_+\rangle\langle w_+| - |w_-\rangle\langle w_-|)$, and
pure-state Helstrom optimality used in Section 6 of Andrew Lesniewski,
*"Consistent histories and the ultrametric on infinite tensor products of Hilbert spaces"*
(`arXiv:2609.37375v1`), under standard Lean axioms.

## Main declarations

* `BinaryPOVM`, `BinaryPOVM.isSelfAdjoint`, `BinaryPOVM.errorProb`, `BinaryPOVM.errorProb_def`:
  genuine two-outcome operator POVMs on arbitrary complex inner product spaces and their equal-prior
  pure-state discrimination error probability.
* `rankOneCLM`, `pureStateDiff`, `pureStateDiff_spectral_decomposition`: rank-one projectors and
  spectral decomposition of the pure-state difference operator $|u_0\rangle\langle u_0| -
  |u_1\rangle\langle u_1|$ for non-collinear unit vectors.
* `BinaryPOVM.helstrom_lower_bound`, `projectiveBinaryPOVM`, `helstromOptimalPOVM`,
  `helstromOptimalPOVM_errorProb`, `isLeast_binaryPOVM_errorProb`: pure-state Helstrom lower
  bound, optimal projective measurement, and variational characterization of the minimum error
  probability $\frac{1}{2}(1 - \sqrt{1 - |\langle u_0, u_1\rangle|^2})$.

## Source correspondence

* Section 6, Theorem 6.4 (`\label{thm:helstrom}`, Equations
  `\eqref{eq:helstrom}`--`\eqref{eq:helstrom-SN}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_37375

open Filter Set
open scoped Real NNReal ComplexInnerProductSpace BigOperators Topology

/-! ### 1. Binary POVMs, Rank-One Spectral Identity, and Pure-State Helstrom Optimality -/

/-- A two-outcome positive operator-valued measure (binary POVM) on a complex inner product space
`E`, consisting of bounded symmetric positive semidefinite operators `M₀, M₁ : E →L[ℂ] E` summing
to the identity operator `1`. Formulating symmetry via `⟪Mᵢ x, y⟫ = ⟪x, Mᵢ y⟫` avoids completeness
requirements on `E`, so `BinaryPOVM (IteratedRegister H N)` applies to arbitrary complex inner
product register spaces `H`. -/
structure BinaryPOVM (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  /-- Effect operator associated with outcome `0`. -/
  M₀ : E →L[ℂ] E
  /-- Effect operator associated with outcome `1`. -/
  M₁ : E →L[ℂ] E
  /-- Symmetry (Hermiticity) of `M₀`. -/
  isSymm_M₀ : ∀ x y : E, ⟪M₀ x, y⟫ = ⟪x, M₀ y⟫
  /-- Symmetry (Hermiticity) of `M₁`. -/
  isSymm_M₁ : ∀ x y : E, ⟪M₁ x, y⟫ = ⟪x, M₁ y⟫
  /-- Positive semidefiniteness of `M₀`. -/
  nonneg_M₀ : ∀ x : E, 0 ≤ (⟪x, M₀ x⟫).re
  /-- Positive semidefiniteness of `M₁`. -/
  nonneg_M₁ : ∀ x : E, 0 ≤ (⟪x, M₁ x⟫).re
  /-- Normalization `M₀ + M₁ = 1`. -/
  add_eq_one : M₀ + M₁ = 1

section PureStateHelstrom

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- On a complete complex Hilbert space `E`, both effect operators of a `BinaryPOVM` coincide with
their Hilbert-space adjoints. -/
theorem BinaryPOVM.isSelfAdjoint [CompleteSpace E] (M : BinaryPOVM E) :
    ContinuousLinearMap.adjoint M.M₀ = M.M₀ ∧
      ContinuousLinearMap.adjoint M.M₁ = M.M₁ := by
  constructor <;>
  · ext x
    refine ext_inner_right ℂ fun y ↦ ?_
    first
    | rw [ContinuousLinearMap.adjoint_inner_left, M.isSymm_M₀]
    | rw [ContinuousLinearMap.adjoint_inner_left, M.isSymm_M₁]

/-- Equal-prior error probability of a binary POVM `M` when deciding between pure-state vectors
`u₀` and `u₁`:
$$\mathbb{P}_{\mathrm{err}}(M; u_0, u_1) =
\frac{1}{2}\mathrm{Re}\langle u_0, M_1 u_0\rangle +
\frac{1}{2}\mathrm{Re}\langle u_1, M_0 u_1\rangle.$$ -/
noncomputable def BinaryPOVM.errorProb (M : BinaryPOVM E) (u₀ u₁ : E) : ℝ :=
  (1 / 2 : ℝ) * (⟪u₀, M.M₁ u₀⟫).re + (1 / 2 : ℝ) * (⟪u₁, M.M₀ u₁⟫).re

theorem BinaryPOVM.errorProb_def (M : BinaryPOVM E) (u₀ u₁ : E) :
    M.errorProb u₀ u₁ =
      (1 / 2 : ℝ) * (⟪u₀, M.M₁ u₀⟫).re + (1 / 2 : ℝ) * (⟪u₁, M.M₀ u₁⟫).re := by
  rfl

/-- Real part of the self inner product equals the squared norm. -/
theorem re_inner_self (x : E) : (⟪x, x⟫).re = ‖x‖ ^ 2 :=
  (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm

private lemma BinaryPOVM.re_add_eq_norm_sq (M : BinaryPOVM E) (x : E) :
    (⟪x, M.M₀ x⟫).re + (⟪x, M.M₁ x⟫).re = ‖x‖ ^ 2 := by
  have hsum : ⟪x, M.M₀ x⟫ + ⟪x, M.M₁ x⟫ = ⟪x, x⟫ := by
    rw [← inner_add_right, ← add_apply, M.add_eq_one, one_apply_eq_self]
  have hre := congrArg Complex.re hsum
  rw [Complex.add_re, re_inner_self] at hre
  linarith

private lemma BinaryPOVM.re_M₀_le_one (M : BinaryPOVM E) {x : E} (hx : ‖x‖ = 1) :
    (⟪x, M.M₀ x⟫).re ≤ 1 := by
  have hsum := M.re_add_eq_norm_sq x
  rw [hx, one_pow] at hsum
  linarith [M.nonneg_M₁ x]

private lemma BinaryPOVM.errorProb_eq_sub_M₀ (M : BinaryPOVM E) {u₀ u₁ : E} (hu₀ : ‖u₀‖ = 1) :
    M.errorProb u₀ u₁ =
      (1 / 2 : ℝ) * (1 - ((⟪u₀, M.M₀ u₀⟫).re - (⟪u₁, M.M₀ u₁⟫).re)) := by
  have hsum := M.re_add_eq_norm_sq u₀
  rw [hu₀, one_pow] at hsum
  rw [M.errorProb_def]
  linarith

/-- Rank-one operator $|v\rangle\langle v| : \psi \mapsto \langle v, \psi\rangle v$ on a complex
inner product space `E`. -/
noncomputable def rankOneCLM (v : E) : E →L[ℂ] E :=
  (innerSL ℂ v).smulRight v

@[simp]
theorem rankOneCLM_apply (v ψ : E) : rankOneCLM v ψ = ⟪v, ψ⟫ • v := by
  rfl

/-- Pure-state density-operator difference $|u_0\rangle\langle u_0| - |u_1\rangle\langle u_1|$ on a
complex inner product space `E`. -/
noncomputable def pureStateDiff (u₀ u₁ : E) : E →L[ℂ] E :=
  rankOneCLM u₀ - rankOneCLM u₁

theorem pureStateDiff_def (u₀ u₁ : E) :
    pureStateDiff u₀ u₁ = rankOneCLM u₀ - rankOneCLM u₁ := by
  rfl

private lemma rankOneCLM_isSymm (v x y : E) :
    ⟪rankOneCLM v x, y⟫ = ⟪x, rankOneCLM v y⟫ := by
  rw [rankOneCLM_apply, rankOneCLM_apply, inner_smul_left, inner_smul_right, inner_conj_symm,
    mul_comm]

/-- Expectation value of the rank-one operator `|v⟩⟨v|` at `x` equals `‖⟪v, x⟫‖ ^ 2`. -/
theorem re_inner_rankOneCLM_self (v x : E) :
    (⟪x, rankOneCLM v x⟫).re = ‖⟪v, x⟫‖ ^ 2 := by
  rw [rankOneCLM_apply, inner_smul_right, ← inner_conj_symm x v, mul_comm,
    ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

private lemma rankOneCLM_smul_of_norm_eq_one {c : ℂ} (hc : ‖c‖ = 1) (v : E) :
    rankOneCLM (c • v) = rankOneCLM v := by
  ext ψ
  rw [rankOneCLM_apply, rankOneCLM_apply, inner_smul_left, smul_smul]
  congr 1
  calc
    starRingEnd ℂ c * ⟪v, ψ⟫ * c = (starRingEnd ℂ c * c) * ⟪v, ψ⟫ := by ring
    _ = ⟪v, ψ⟫ := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hc]
      simp

/-- Phase invariance of matrix elements `⟪c • v, A (c • v)⟫ = ⟪v, A v⟫` when `‖c‖ = 1`. -/
theorem inner_op_smul_of_norm_eq_one (A : E →L[ℂ] E) {c : ℂ} (hc : ‖c‖ = 1) (v : E) :
    ⟪c • v, A (c • v)⟫ = ⟪v, A v⟫ := by
  rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc,
    ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hc]
  simp

private lemma norm_eq_one_of_inner_self {v : E} (hv : ⟪v, v⟫ = 1) : ‖v‖ = 1 := by
  rw [inner_self_eq_norm_sq_to_K] at hv
  have hnorm : ‖(‖v‖ : ℂ) ^ 2‖ = ‖(1 : ℂ)‖ := congrArg norm hv
  rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg v), norm_one] at hnorm
  nlinarith [norm_nonneg v]

private lemma inner_real_smul (r s : ℝ) (x y : E) :
    ⟪r • x, s • y⟫ = ((r * s : ℝ) : ℂ) * ⟪x, y⟫ := by
  rw [← Complex.coe_smul r, ← Complex.coe_smul s, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal]
  push_cast
  ring

private lemma rankOneCLM_symm_combo_sub (wPos wNeg : E) (α β : ℝ) :
    rankOneCLM (α • wPos + β • wNeg) - rankOneCLM (β • wPos + α • wNeg) =
      ((α ^ 2 - β ^ 2 : ℝ) : ℂ) • (rankOneCLM wPos - rankOneCLM wNeg) := by
  have hlin (a b : ℝ) (ψ : E) :
      rankOneCLM (a • wPos + b • wNeg) ψ =
        (((a ^ 2 : ℝ) : ℂ) * ⟪wPos, ψ⟫ + ((a * b : ℝ) : ℂ) * ⟪wNeg, ψ⟫) • wPos +
          (((a * b : ℝ) : ℂ) * ⟪wPos, ψ⟫ + ((b ^ 2 : ℝ) : ℂ) * ⟪wNeg, ψ⟫) • wNeg := by
    rw [rankOneCLM_apply, ← Complex.coe_smul a, ← Complex.coe_smul b, inner_add_left,
      inner_smul_left, inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal, smul_add,
      smul_smul, smul_smul]
    congr 1 <;>
    · congr 1; push_cast; ring
  have hsub_pair (c₁ c₂ d₁ d₂ : ℂ) :
      (c₁ • wPos + c₂ • wNeg) - (d₁ • wPos + d₂ • wNeg) =
        (c₁ - d₁) • wPos - (d₂ - c₂) • wNeg := by
    rw [sub_smul, sub_smul]
    abel
  ext ψ
  rw [sub_apply, smul_apply, sub_apply, hlin α β ψ, hlin β α ψ,
    rankOneCLM_apply, rankOneCLM_apply, smul_sub, smul_smul, smul_smul, hsub_pair]
  congr 1 <;>
  · congr 1; push_cast; ring

private lemma inner_symm_combo_sub (A : E →L[ℂ] E) (wPos wNeg : E) (α β : ℝ) :
    ⟪α • wPos + β • wNeg, A (α • wPos + β • wNeg)⟫ -
        ⟪β • wPos + α • wNeg, A (β • wPos + α • wNeg)⟫ =
      ((α ^ 2 - β ^ 2 : ℝ) : ℂ) * (⟪wPos, A wPos⟫ - ⟪wNeg, A wNeg⟫) := by
  simp only [← Complex.coe_smul, map_add, map_smul, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  push_cast
  ring

private noncomputable def alignPhase (u₀ u₁ : E) : ℂ :=
  if ⟪u₀, u₁⟫ = 0 then 1 else ⟪u₀, u₁⟫ / ‖⟪u₀, u₁⟫‖

private lemma norm_alignPhase (u₀ u₁ : E) : ‖alignPhase u₀ u₁‖ = 1 := by
  dsimp [alignPhase]
  split_ifs with h
  · exact norm_one
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact div_self (norm_ne_zero_iff.mpr h)

private lemma inner_alignPhase_smul (u₀ u₁ : E) :
    ⟪alignPhase u₀ u₁ • u₀, u₁⟫ = (‖⟪u₀, u₁⟫‖ : ℂ) := by
  dsimp [alignPhase]
  split_ifs with h
  · simp [h]
  · rw [inner_smul_left, map_div₀, Complex.conj_ofReal]
    have hmul : starRingEnd ℂ ⟪u₀, u₁⟫ * ⟪u₀, u₁⟫ = (‖⟪u₀, u₁⟫‖ : ℂ) ^ 2 := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      push_cast; rfl
    have hne : (‖⟪u₀, u₁⟫‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
    calc
      starRingEnd ℂ ⟪u₀, u₁⟫ / (‖⟪u₀, u₁⟫‖ : ℂ) * ⟪u₀, u₁⟫
        = (starRingEnd ℂ ⟪u₀, u₁⟫ * ⟪u₀, u₁⟫) / (‖⟪u₀, u₁⟫‖ : ℂ) := div_mul_eq_mul_div _ _ _
      _ = (‖⟪u₀, u₁⟫‖ : ℂ) ^ 2 / (‖⟪u₀, u₁⟫‖ : ℂ) := by rw [hmul]
      _ = (‖⟪u₀, u₁⟫‖ : ℂ) := by rw [sq, mul_div_cancel_right₀ _ hne]

private noncomputable def helstromEigenvecPos (u₀ u₁ : E) : E :=
  let q := ‖⟪u₀, u₁⟫‖
  let e₀ := alignPhase u₀ u₁ • u₀
  let vPos := (Real.sqrt (2 * (1 + q)))⁻¹ • (e₀ + u₁)
  let vNeg := (Real.sqrt (2 * (1 - q)))⁻¹ • (e₀ - u₁)
  (Real.sqrt 2)⁻¹ • (vPos + vNeg)

private noncomputable def helstromEigenvecNeg (u₀ u₁ : E) : E :=
  let q := ‖⟪u₀, u₁⟫‖
  let e₀ := alignPhase u₀ u₁ • u₀
  let vPos := (Real.sqrt (2 * (1 + q)))⁻¹ • (e₀ + u₁)
  let vNeg := (Real.sqrt (2 * (1 - q)))⁻¹ • (e₀ - u₁)
  (Real.sqrt 2)⁻¹ • (vPos - vNeg)

private lemma inv_sqrt_mul_self {x : ℝ} (hx : 0 < x) :
    (Real.sqrt x)⁻¹ * (Real.sqrt x)⁻¹ * x = 1 := by
  calc
    (Real.sqrt x)⁻¹ * (Real.sqrt x)⁻¹ * x = (Real.sqrt x * Real.sqrt x)⁻¹ * x := by ring
    _ = 1 := by rw [Real.mul_self_sqrt hx.le, inv_mul_cancel₀ hx.ne']

private lemma helstromEigenvec_properties {u₀ u₁ : E} (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1)
    (hq : ‖⟪u₀, u₁⟫‖ < 1) :
    let wPos := helstromEigenvecPos u₀ u₁
    let wNeg := helstromEigenvecNeg u₀ u₁
    ‖wPos‖ = 1 ∧ ‖wNeg‖ = 1 ∧ ⟪wPos, wNeg⟫ = 0 ∧
      pureStateDiff u₀ u₁ =
        (Real.sqrt (1 - ‖⟪u₀, u₁⟫‖ ^ 2) : ℂ) • (rankOneCLM wPos - rankOneCLM wNeg) ∧
      ∀ A : E →L[ℂ] E,
        ⟪u₀, A u₀⟫ - ⟪u₁, A u₁⟫ =
          (Real.sqrt (1 - ‖⟪u₀, u₁⟫‖ ^ 2) : ℂ) * (⟪wPos, A wPos⟫ - ⟪wNeg, A wNeg⟫) := by
  intro wPos wNeg
  set q : ℝ := ‖⟪u₀, u₁⟫‖
  have hq_nn : 0 ≤ q := norm_nonneg _
  set c : ℂ := alignPhase u₀ u₁
  have hc : ‖c‖ = 1 := norm_alignPhase u₀ u₁
  set e₀ : E := c • u₀
  have he₀_norm : ‖e₀‖ = 1 := by rw [norm_smul, hc, hu₀, mul_one]
  have he₀_self : ⟪e₀, e₀⟫ = 1 := by rw [inner_self_eq_norm_sq_to_K, he₀_norm]; simp
  have hu₁_self : ⟪u₁, u₁⟫ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu₁]; simp
  have he₀_u₁ : ⟪e₀, u₁⟫ = (q : ℂ) := inner_alignPhase_smul u₀ u₁
  have hu₁_e₀ : ⟪u₁, e₀⟫ = (q : ℂ) := by
    rw [← inner_conj_symm, he₀_u₁, Complex.conj_ofReal]
  have h1q_pos : 0 < 1 + q := by linarith
  have h1mq_pos : 0 < 1 - q := by linarith
  set sPos : ℝ := Real.sqrt (2 * (1 + q))
  set sNeg : ℝ := Real.sqrt (2 * (1 - q))
  have hsPos_pos : 0 < sPos := Real.sqrt_pos.mpr (by positivity)
  have hsNeg_pos : 0 < sNeg := Real.sqrt_pos.mpr (by positivity)
  set vPos : E := sPos⁻¹ • (e₀ + u₁)
  set vNeg : E := sNeg⁻¹ • (e₀ - u₁)
  have hvPos_self : ⟪vPos, vPos⟫ = 1 := by
    change ⟪sPos⁻¹ • (e₀ + u₁), sPos⁻¹ • (e₀ + u₁)⟫ = 1
    rw [inner_real_smul, inner_add_left, inner_add_right, inner_add_right, he₀_self, he₀_u₁,
      hu₁_e₀, hu₁_self]
    calc
      ((sPos⁻¹ * sPos⁻¹ : ℝ) : ℂ) * (1 + (q : ℂ) + ((q : ℂ) + 1))
        = ((sPos⁻¹ * sPos⁻¹ * (2 * (1 + q)) : ℝ) : ℂ) := by push_cast; ring
      _ = 1 := by dsimp [sPos]; rw [inv_sqrt_mul_self (by positivity)]; simp
  have hvNeg_self : ⟪vNeg, vNeg⟫ = 1 := by
    change ⟪sNeg⁻¹ • (e₀ - u₁), sNeg⁻¹ • (e₀ - u₁)⟫ = 1
    rw [inner_real_smul, inner_sub_left, inner_sub_right, inner_sub_right, he₀_self, he₀_u₁,
      hu₁_e₀, hu₁_self]
    calc
      ((sNeg⁻¹ * sNeg⁻¹ : ℝ) : ℂ) * (1 - (q : ℂ) - ((q : ℂ) - 1))
        = ((sNeg⁻¹ * sNeg⁻¹ * (2 * (1 - q)) : ℝ) : ℂ) := by push_cast; ring
      _ = 1 := by dsimp [sNeg]; rw [inv_sqrt_mul_self (by positivity)]; simp
  have hvPos_vNeg : ⟪vPos, vNeg⟫ = 0 := by
    change ⟪sPos⁻¹ • (e₀ + u₁), sNeg⁻¹ • (e₀ - u₁)⟫ = 0
    rw [inner_real_smul, inner_add_left, inner_sub_right, inner_sub_right, he₀_self, he₀_u₁,
      hu₁_e₀, hu₁_self]
    ring
  have hvNeg_vPos : ⟪vNeg, vPos⟫ = 0 := by
    rw [← inner_conj_symm, hvPos_vNeg, map_zero]
  have hwPos_eq : wPos = (Real.sqrt 2)⁻¹ • (vPos + vNeg) := rfl
  have hwNeg_eq : wNeg = (Real.sqrt 2)⁻¹ • (vPos - vNeg) := rfl
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hinv_sqrt2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ * 2 = 1 := inv_sqrt_mul_self two_pos
  have hwPos_self : ⟪wPos, wPos⟫ = 1 := by
    rw [hwPos_eq, inner_real_smul, inner_add_left, inner_add_right, inner_add_right, hvPos_self,
      hvPos_vNeg, hvNeg_vPos, hvNeg_self]
    calc
      (((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (1 + 0 + (0 + 1))
        = (((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ * 2 : ℝ) : ℂ) := by push_cast; ring
      _ = 1 := by rw [hinv_sqrt2]; simp
  have hwNeg_self : ⟪wNeg, wNeg⟫ = 1 := by
    rw [hwNeg_eq, inner_real_smul, inner_sub_left, inner_sub_right, inner_sub_right, hvPos_self,
      hvPos_vNeg, hvNeg_vPos, hvNeg_self]
    calc
      (((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (1 - 0 - (0 - 1))
        = (((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ * 2 : ℝ) : ℂ) := by push_cast; ring
      _ = 1 := by rw [hinv_sqrt2]; simp
  have hwPos_wNeg : ⟪wPos, wNeg⟫ = 0 := by
    rw [hwPos_eq, hwNeg_eq, inner_real_smul, inner_add_left, inner_sub_right, inner_sub_right,
      hvPos_self, hvPos_vNeg, hvNeg_vPos, hvNeg_self]
    ring
  set α : ℝ := (Real.sqrt (1 + q) + Real.sqrt (1 - q)) / 2
  set β : ℝ := (Real.sqrt (1 + q) - Real.sqrt (1 - q)) / 2
  have hvPos_w : vPos = (Real.sqrt 2)⁻¹ • (wPos + wNeg) := by
    rw [hwPos_eq, hwNeg_eq, ← smul_add, smul_smul]
    have hsum : vPos + vNeg + (vPos - vNeg) = (2 : ℝ) • vPos := by
      rw [two_smul]; abel
    rw [hsum, smul_smul, hinv_sqrt2, one_smul]
  have hvNeg_w : vNeg = (Real.sqrt 2)⁻¹ • (wPos - wNeg) := by
    rw [hwPos_eq, hwNeg_eq, ← smul_sub, smul_smul]
    have hsub : vPos + vNeg - (vPos - vNeg) = (2 : ℝ) • vNeg := by
      rw [two_smul]; abel
    rw [hsub, smul_smul, hinv_sqrt2, one_smul]
  have he₀_add_u₁ : e₀ + u₁ = Real.sqrt (1 + q) • (wPos + wNeg) := by
    have h1 : sPos • vPos = e₀ + u₁ := by
      change sPos • (sPos⁻¹ • (e₀ + u₁)) = e₀ + u₁
      rw [smul_smul, mul_inv_cancel₀ hsPos_pos.ne', one_smul]
    rw [← h1, hvPos_w, smul_smul]
    congr 1
    dsimp [sPos]
    rw [Real.sqrt_mul zero_le_two]
    field_simp [hsqrt2_pos.ne']
  have he₀_sub_u₁ : e₀ - u₁ = Real.sqrt (1 - q) • (wPos - wNeg) := by
    have h1 : sNeg • vNeg = e₀ - u₁ := by
      change sNeg • (sNeg⁻¹ • (e₀ - u₁)) = e₀ - u₁
      rw [smul_smul, mul_inv_cancel₀ hsNeg_pos.ne', one_smul]
    rw [← h1, hvNeg_w, smul_smul]
    congr 1
    dsimp [sNeg]
    rw [Real.sqrt_mul zero_le_two]
    field_simp [hsqrt2_pos.ne']
  have he₀_decomp : e₀ = α • wPos + β • wNeg := by
    have h2 : (2 : ℝ) • e₀ = (e₀ + u₁) + (e₀ - u₁) := by rw [two_smul]; abel
    have heq : e₀ = (2⁻¹ : ℝ) • ((e₀ + u₁) + (e₀ - u₁)) := by
      rw [← h2, smul_smul]; norm_num
    rw [heq, he₀_add_u₁, he₀_sub_u₁, smul_add, smul_add, smul_sub, smul_add, smul_smul,
      smul_smul, smul_sub, smul_smul, smul_smul]
    have hα : (2⁻¹ : ℝ) * Real.sqrt (1 + q) + (2⁻¹ : ℝ) * Real.sqrt (1 - q) = α := by
      dsimp [α]; ring
    have hβ : (2⁻¹ : ℝ) * Real.sqrt (1 + q) - (2⁻¹ : ℝ) * Real.sqrt (1 - q) = β := by
      dsimp [β]; ring
    rw [← hα, ← hβ, add_smul, sub_smul]
    abel
  have hu₁_decomp : u₁ = β • wPos + α • wNeg := by
    have h2 : (2 : ℝ) • u₁ = (e₀ + u₁) - (e₀ - u₁) := by rw [two_smul]; abel
    have heq : u₁ = (2⁻¹ : ℝ) • ((e₀ + u₁) - (e₀ - u₁)) := by
      rw [← h2, smul_smul]; norm_num
    rw [heq, he₀_add_u₁, he₀_sub_u₁, smul_sub, smul_add, smul_sub, smul_add, smul_smul,
      smul_smul, smul_sub, smul_smul, smul_smul]
    have hα : (2⁻¹ : ℝ) * Real.sqrt (1 + q) + (2⁻¹ : ℝ) * Real.sqrt (1 - q) = α := by
      dsimp [α]; ring
    have hβ : (2⁻¹ : ℝ) * Real.sqrt (1 + q) - (2⁻¹ : ℝ) * Real.sqrt (1 - q) = β := by
      dsimp [β]; ring
    rw [← hα, ← hβ, add_smul, sub_smul]
    abel
  have hαβ_sq : α ^ 2 - β ^ 2 = Real.sqrt (1 - q ^ 2) := by
    have hprod : α ^ 2 - β ^ 2 = Real.sqrt (1 + q) * Real.sqrt (1 - q) := by
      dsimp [α, β]; ring
    rw [hprod, ← Real.sqrt_mul h1q_pos.le]
    congr 1
    ring
  refine ⟨norm_eq_one_of_inner_self hwPos_self, norm_eq_one_of_inner_self hwNeg_self,
    hwPos_wNeg, ?_, fun A ↦ ?_⟩
  · rw [pureStateDiff_def, ← rankOneCLM_smul_of_norm_eq_one hc u₀,
      show c • u₀ = e₀ from rfl, he₀_decomp, hu₁_decomp,
      rankOneCLM_symm_combo_sub, hαβ_sq]
  · rw [← inner_op_smul_of_norm_eq_one A hc u₀, show c • u₀ = e₀ from rfl,
      he₀_decomp, hu₁_decomp, inner_symm_combo_sub, hαβ_sq]

/-- Spectral decomposition of the pure-state difference operator
$|u_0\rangle\langle u_0| - |u_1\rangle\langle u_1|$ for non-collinear unit vectors `u₀, u₁` with
$q = |\langle u_0, u_1\rangle| < 1$: there exist orthonormal unit vectors `wPos, wNeg ∈ E` such
that
$$|u_0\rangle\langle u_0| - |u_1\rangle\langle u_1| =
\sqrt{1 - q^2}\bigl(|w_+\rangle\langle w_+| - |w_-\rangle\langle w_-|\bigr),$$
identifying its nonzero eigenvalues as $\pm\sqrt{1 - q^2}$ and half their absolute sum
$\frac{1}{2}\|\rho_0 - \rho_1\|_1$ as $\sqrt{1 - q^2}$. -/
theorem pureStateDiff_spectral_decomposition {u₀ u₁ : E} (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1)
    (hq : ‖⟪u₀, u₁⟫‖ < 1) :
    ∃ wPos wNeg : E,
      ‖wPos‖ = 1 ∧ ‖wNeg‖ = 1 ∧ ⟪wPos, wNeg⟫ = 0 ∧
        pureStateDiff u₀ u₁ =
          (Real.sqrt (1 - ‖⟪u₀, u₁⟫‖ ^ 2) : ℂ) •
            (rankOneCLM wPos - rankOneCLM wNeg) := by
  obtain ⟨hw1, hw2, horth, hdiff, _⟩ := helstromEigenvec_properties hu₀ hu₁ hq
  exact ⟨helstromEigenvecPos u₀ u₁, helstromEigenvecNeg u₀ u₁, hw1, hw2, horth, hdiff⟩

private lemma alignPhase_smul_eq_of_norm_inner_eq_one {u₀ u₁ : E}
    (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1) (hq1 : ‖⟪u₀, u₁⟫‖ = 1) :
    alignPhase u₀ u₁ • u₀ = u₁ := by
  set e₀ := alignPhase u₀ u₁ • u₀
  have he₀ : ‖e₀‖ = 1 := by rw [norm_smul, norm_alignPhase, hu₀, mul_one]
  have hinner : ⟪e₀, u₁⟫ = 1 := by rw [inner_alignPhase_smul, hq1]; simp
  have hsq : ‖e₀ - u₁‖ ^ 2 = 0 := by
    rw [norm_sub_sq (𝕜 := ℂ), he₀, hu₁, hinner]
    simp
    norm_num
  have hnorm0 : ‖e₀ - u₁‖ = 0 := sq_eq_zero_iff.mp hsq
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- Pure-state Helstrom lower bound: for any unit vectors `u₀, u₁ ∈ E` and any binary POVM `M` on
`E`,
$$\frac{1}{2}\Bigl(1 - \sqrt{1 - |\langle u_0, u_1\rangle|^2}\Bigr) \le
\mathbb{P}_{\mathrm{err}}(M; u_0, u_1).$$ -/
theorem BinaryPOVM.helstrom_lower_bound (M : BinaryPOVM E) {u₀ u₁ : E}
    (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1) :
    (1 / 2 : ℝ) * (1 - Real.sqrt (1 - ‖⟪u₀, u₁⟫‖ ^ 2)) ≤ M.errorProb u₀ u₁ := by
  have hq_le : ‖⟪u₀, u₁⟫‖ ≤ 1 := pureFidelity_le_one hu₀ hu₁
  rcases lt_or_eq_of_le hq_le with hq_lt | hq_eq
  · obtain ⟨hwPos, _, _, _, hA⟩ := helstromEigenvec_properties hu₀ hu₁ hq_lt
    set wPos := helstromEigenvecPos u₀ u₁
    set wNeg := helstromEigenvecNeg u₀ u₁
    have hre := congrArg Complex.re (hA M.M₀)
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero] at hre
    have hdiff_le : (⟪wPos, M.M₀ wPos⟫).re - (⟪wNeg, M.M₀ wNeg⟫).re ≤ 1 := by
      linarith [M.re_M₀_le_one hwPos, M.nonneg_M₀ wNeg]
    have hmul_le :
        Real.sqrt (1 - ‖⟪u₀, u₁⟫‖ ^ 2) *
          ((⟪wPos, M.M₀ wPos⟫).re - (⟪wNeg, M.M₀ wNeg⟫).re) ≤
        Real.sqrt (1 - ‖⟪u₀, u₁⟫‖ ^ 2) :=
      mul_le_of_le_one_right (Real.sqrt_nonneg _) hdiff_le
    rw [M.errorProb_eq_sub_M₀ hu₀, hre]
    linarith
  · have heq := alignPhase_smul_eq_of_norm_inner_eq_one hu₀ hu₁ hq_eq
    have hM₀_eq : ⟪u₁, M.M₀ u₁⟫ = ⟪u₀, M.M₀ u₀⟫ := by
      rw [← heq, inner_op_smul_of_norm_eq_one M.M₀ (norm_alignPhase u₀ u₁) u₀]
    rw [M.errorProb_eq_sub_M₀ hu₀, hM₀_eq, sub_self, sub_zero, hq_eq, one_pow, sub_self,
      Real.sqrt_zero, sub_zero]

/-- The projective binary POVM `{|w⟩⟨w|, 1 - |w⟩⟨w|}` associated with a unit vector `w ∈ E`. -/
noncomputable def projectiveBinaryPOVM {w : E} (hw : ‖w‖ = 1) : BinaryPOVM E where
  M₀ := rankOneCLM w
  M₁ := 1 - rankOneCLM w
  isSymm_M₀ := rankOneCLM_isSymm w
  isSymm_M₁ x y := by
    rw [sub_apply, sub_apply, one_apply_eq_self, one_apply_eq_self, inner_sub_left,
      inner_sub_right, rankOneCLM_isSymm w x y]
  nonneg_M₀ x := by
    rw [re_inner_rankOneCLM_self]
    exact sq_nonneg _
  nonneg_M₁ x := by
    rw [sub_apply, one_apply_eq_self, inner_sub_right, Complex.sub_re, re_inner_self,
      re_inner_rankOneCLM_self]
    have hcs : ‖⟪w, x⟫‖ ≤ ‖x‖ := by
      calc
        ‖⟪w, x⟫‖ ≤ ‖w‖ * ‖x‖ := norm_inner_le_norm w x
        _ = ‖x‖ := by rw [hw, one_mul]
    nlinarith [norm_nonneg ⟪w, x⟫]
  add_eq_one := add_sub_cancel (rankOneCLM w) 1

/-- First effect operator of `projectiveBinaryPOVM hw` is `rankOneCLM w`. -/
@[simp]
theorem projectiveBinaryPOVM_M₀ {w : E} (hw : ‖w‖ = 1) :
    (projectiveBinaryPOVM hw).M₀ = rankOneCLM w := by
  rfl

/-- Second effect operator of `projectiveBinaryPOVM hw` is `1 - rankOneCLM w`. -/
@[simp]
theorem projectiveBinaryPOVM_M₁ {w : E} (hw : ‖w‖ = 1) :
    (projectiveBinaryPOVM hw).M₁ = 1 - rankOneCLM w := by
  rfl

private noncomputable def trivialBinaryPOVM : BinaryPOVM E where
  M₀ := 1
  M₁ := 0
  isSymm_M₀ _ _ := rfl
  isSymm_M₁ x y := by simp
  nonneg_M₀ x := by
    rw [one_apply_eq_self, re_inner_self]
    exact sq_nonneg _
  nonneg_M₁ x := by simp
  add_eq_one := add_zero 1

/-- The Helstrom optimal binary POVM deciding between unit vectors `u₀` and `u₁` with equal prior
probabilities: for $|\langle u_0, u_1\rangle| < 1$ it projects onto the positive eigenspace
`helstromEigenvecPos u₀ u₁` of $|u_0\rangle\langle u_0| - |u_1\rangle\langle u_1|$, and for
collinear states $|\langle u_0, u_1\rangle| = 1$ it takes $M_0 = 1$, $M_1 = 0$. -/
noncomputable def helstromOptimalPOVM (u₀ u₁ : E) (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1) :
    BinaryPOVM E := by
  classical
  exact if hq : ‖⟪u₀, u₁⟫‖ < 1 then
    projectiveBinaryPOVM (helstromEigenvec_properties hu₀ hu₁ hq).1
  else
    trivialBinaryPOVM

/-- The Helstrom optimal binary POVM achieves the exact Helstrom minimum error probability
$\frac{1}{2}(1 - \sqrt{1 - |\langle u_0, u_1\rangle|^2})$. -/
theorem helstromOptimalPOVM_errorProb {u₀ u₁ : E} (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1) :
    (helstromOptimalPOVM u₀ u₁ hu₀ hu₁).errorProb u₀ u₁ =
      (1 / 2 : ℝ) * (1 - Real.sqrt (1 - ‖⟪u₀, u₁⟫‖ ^ 2)) := by
  have hq_le : ‖⟪u₀, u₁⟫‖ ≤ 1 := pureFidelity_le_one hu₀ hu₁
  dsimp [helstromOptimalPOVM]
  split_ifs with hq_lt
  · obtain ⟨hwPos, _, horth, _, hA⟩ := helstromEigenvec_properties hu₀ hu₁ hq_lt
    set wPos := helstromEigenvecPos u₀ u₁
    set wNeg := helstromEigenvecNeg u₀ u₁
    set M := projectiveBinaryPOVM hwPos
    have hre := congrArg Complex.re (hA M.M₀)
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero] at hre
    have hwPos_M₀ : (⟪wPos, M.M₀ wPos⟫).re = 1 := by
      change (⟪wPos, rankOneCLM wPos wPos⟫).re = 1
      rw [re_inner_rankOneCLM_self, inner_self_eq_norm_sq_to_K, hwPos]
      simp
    have hwNeg_M₀ : (⟪wNeg, M.M₀ wNeg⟫).re = 0 := by
      change (⟪wNeg, rankOneCLM wPos wNeg⟫).re = 0
      rw [re_inner_rankOneCLM_self, horth]
      simp
    rw [M.errorProb_eq_sub_M₀ hu₀, hre, hwPos_M₀, hwNeg_M₀, sub_zero, mul_one]
  · have hq_eq : ‖⟪u₀, u₁⟫‖ = 1 := le_antisymm hq_le (not_lt.mp hq_lt)
    have heq := alignPhase_smul_eq_of_norm_inner_eq_one hu₀ hu₁ hq_eq
    have hM₀_eq : ⟪u₁, (trivialBinaryPOVM : BinaryPOVM E).M₀ u₁⟫ =
        ⟪u₀, (trivialBinaryPOVM : BinaryPOVM E).M₀ u₀⟫ := by
      rw [← heq, inner_op_smul_of_norm_eq_one _ (norm_alignPhase u₀ u₁) u₀]
    rw [(trivialBinaryPOVM : BinaryPOVM E).errorProb_eq_sub_M₀ hu₀, hM₀_eq, sub_self, sub_zero,
      hq_eq, one_pow, sub_self, Real.sqrt_zero, sub_zero]

/-- Variational characterization of the pure-state Helstrom bound as the minimum equal-prior error
probability over all binary POVMs on `E`. -/
theorem isLeast_binaryPOVM_errorProb {u₀ u₁ : E} (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1) :
    IsLeast {p : ℝ | ∃ M : BinaryPOVM E, p = M.errorProb u₀ u₁}
      ((1 / 2 : ℝ) * (1 - Real.sqrt (1 - ‖⟪u₀, u₁⟫‖ ^ 2))) := by
  refine ⟨⟨helstromOptimalPOVM u₀ u₁ hu₀ hu₁,
    (helstromOptimalPOVM_errorProb hu₀ hu₁).symm⟩, ?_⟩
  rintro _ ⟨M, rfl⟩
  exact M.helstrom_lower_bound hu₀ hu₁

end PureStateHelstrom

end Papers.arxiv_2609_37375
