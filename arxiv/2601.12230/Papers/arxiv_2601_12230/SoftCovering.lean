module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Koki Takahashi, Shun Watanabe, "Classical-Quantum Channel Resolvability Using Matrix Multiplicative
Weight Update Algorithm", arXiv:2601.12230 (v1), https://arxiv.org/abs/2601.12230.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2601_12230.SoftCoveringStrategy

import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Quantum Hypergraph Soft Covering via Pinched MMWU (Subsection IV-B & Theorem 1)

This module formalizes Subsection IV-B of `arXiv:2601.12230v1`:

- Pinching map `pinch` and spectral projectors `highEigenProj` ($\Pi_1$) and
  `lowEigenProj` ($\Pi_0$)
- Lemma 6 (`maxLambdaCost_pinch_highEigenProj_le`, `dMax_pinch_highEigenProj_le`)
- Gentle Measurement trace-norm bound `gentle_measurement_traceNorm_le` and
  `traceNorm_sub_le_two_mul_re_trace_of_le`
- Theorem 1 (`softCoveringPinchedCodebook`, `quantum_hypergraph_soft_covering`).

## Main declarations

- `Papers.arxiv_2601_12230.pinch`, `Papers.arxiv_2601_12230.highEigenProj`,
  `Papers.arxiv_2601_12230.lowEigenProj`,
  `Papers.arxiv_2601_12230.maxLambdaCost_pinch_highEigenProj_le`,
  `Papers.arxiv_2601_12230.dMax_pinch_highEigenProj_le`,
  `Papers.arxiv_2601_12230.gentle_measurement_traceNorm_le`,
  `Papers.arxiv_2601_12230.traceNorm_sub_le_two_mul_re_trace_of_le`,
  `Papers.arxiv_2601_12230.softCoveringPinchedCodebook`,
  `Papers.arxiv_2601_12230.quantum_hypergraph_soft_covering`

## Formalization Notes

Theorem 1 (`\label{the:Single-shot_for_non-regular_MMWU}`, lines 274 and 294 of
`arXiv:2601.12230v1`) omits `Tr(E_x) ≤ 1`, assuming only `0 ≤ E_x ≤ I_V`.
We include `hEtr : ∀ x, RCLike.re (E x).trace ≤ 1` in `quantum_hypergraph_soft_covering`.
See `README.md#formalization-notes`.
-/

public section

noncomputable section

open Matrix ProbabilityTheory Set
open scoped ComplexOrder InnerProductSpace MatrixOrder

namespace Papers.arxiv_2601_12230

/-! ### 3. Subsection IV-B: Pinching Map, Spectral Projectors, Lemma 6, and Theorem 1 -/

section UnderEdgeAssumptions

variable {X V : Type*}

/-! #### Pinching Map -/

section Pinch

variable [Fintype V]

/-- The pinching map $A^P := P A P$ by a matrix `P : Matrix V V ℂ` (Subsection IV-B, line 472). -/
def pinch (P A : Matrix V V ℂ) : Matrix V V ℂ := P * A * P

theorem pinch_def (P A : Matrix V V ℂ) : pinch P A = P * A * P := by rfl

/-- If `P` is Hermitian and `A` is positive semidefinite, then `pinch P A` is positive
semidefinite. -/
theorem posSemidef_pinch {P A : Matrix V V ℂ} (hP : P.IsHermitian) (hA : A.PosSemidef) :
    (pinch P A).PosSemidef := by
  have h := hA.mul_mul_conjTranspose_same P
  rwa [hP.eq, ← pinch_def] at h

/-- If `P` and `A` are Hermitian, then `pinch P A` is Hermitian. -/
theorem isHermitian_pinch {P A : Matrix V V ℂ} (hP : P.IsHermitian) (hA : A.IsHermitian) :
    (pinch P A).IsHermitian := by
  rw [IsHermitian, pinch_def, conjTranspose_mul, conjTranspose_mul, hP.eq, hA.eq, Matrix.mul_assoc]

/-- If `P` is idempotent (`P * P = P`), then `P * pinch P A = pinch P A`. -/
theorem mul_pinch_of_idempotent {P A : Matrix V V ℂ} (hP : P * P = P) :
    P * pinch P A = pinch P A := by
  rw [pinch_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP]

/-- Linearity of `channelOutput` under pinching:
`channelOutput (fun x ↦ pinch P (E x)) p = pinch P (channelOutput E p)`. -/
theorem channelOutput_pinch [Fintype X] (P : Matrix V V ℂ) (E : X → Matrix V V ℂ) (p : X → ℝ) :
    channelOutput (fun x ↦ pinch P (E x)) p = pinch P (channelOutput E p) := by
  simp only [channelOutput_def, pinch_def, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
    smul_mul_assoc]

/-- Linearity of `codebookOutput` under pinching:
`codebookOutput (fun x ↦ pinch P (E x)) C = pinch P (codebookOutput E C)`. -/
theorem codebookOutput_pinch {L : ℕ} (P : Matrix V V ℂ) (E : X → Matrix V V ℂ) (C : Fin L → X) :
    codebookOutput (fun x ↦ pinch P (E x)) C = pinch P (codebookOutput E C) := by
  simp only [codebookOutput_def, pinch_def, mul_smul_comm, smul_mul_assoc, Finset.mul_sum,
    Finset.sum_mul]

end Pinch

variable [Fintype V] [DecidableEq V]

/-! #### Spectral Projectors $\Pi_1$ (`highEigenProj`) and $\Pi_0$ (`lowEigenProj`) -/

/-- The high-eigenvalue spectral projector
$\Pi_1 := \sum_{j : r_j > \tau_0 / \dim(\mathcal{V})} \pi_j$ of `Ep : Matrix V V ℂ`
(Subsection IV-B, line 475). -/
def highEigenProj (Ep : Matrix V V ℂ) (τ₀ : ℝ) : Matrix V V ℂ :=
  cfc (fun r : ℝ ↦ if τ₀ / (Fintype.card V : ℝ) < r then (1 : ℝ) else 0) Ep

theorem highEigenProj_def (Ep : Matrix V V ℂ) (τ₀ : ℝ) :
    highEigenProj Ep τ₀ =
      cfc (fun r : ℝ ↦ if τ₀ / (Fintype.card V : ℝ) < r then (1 : ℝ) else 0) Ep := by rfl

/-- The low-eigenvalue spectral projector
$\Pi_0 := \sum_{j : r_j \le \tau_0 / \dim(\mathcal{V})} \pi_j$ of `Ep : Matrix V V ℂ`
(Subsection IV-B, line 475). -/
def lowEigenProj (Ep : Matrix V V ℂ) (τ₀ : ℝ) : Matrix V V ℂ :=
  cfc (fun r : ℝ ↦ if r ≤ τ₀ / (Fintype.card V : ℝ) then (1 : ℝ) else 0) Ep

theorem lowEigenProj_def (Ep : Matrix V V ℂ) (τ₀ : ℝ) :
    lowEigenProj Ep τ₀ =
      cfc (fun r : ℝ ↦ if r ≤ τ₀ / (Fintype.card V : ℝ) then (1 : ℝ) else 0) Ep := by rfl

private lemma isStarProjection_cfc_ite (Ep : Matrix V V ℂ) (P : ℝ → Prop) [DecidablePred P] :
    IsStarProjection (cfc (fun r : ℝ ↦ if P r then (1 : ℝ) else 0) Ep) := by
  refine { isSelfAdjoint := IsSelfAdjoint.cfc, isIdempotentElem := ?_ }
  rw [isIdempotentElem_iff]
  by_cases hEp : Ep.IsHermitian
  · have hfin := Ep.finite_real_spectrum
    rw [← cfc_mul _ _ Ep (hfin.continuousOn _) (hfin.continuousOn _)]
    refine cfc_congr fun r _ ↦ ?_
    by_cases hr : P r <;> simp [hr]
  · have hEp' : ¬ IsSelfAdjoint Ep := by rwa [← isHermitian_iff_isSelfAdjoint]
    simp [cfc_apply_of_not_predicate Ep hEp']

/-- `highEigenProj Ep τ₀` is an orthogonal projector. -/
theorem isStarProjection_highEigenProj (Ep : Matrix V V ℂ) (τ₀ : ℝ) :
    IsStarProjection (highEigenProj Ep τ₀) :=
  isStarProjection_cfc_ite Ep (fun r ↦ τ₀ / (Fintype.card V : ℝ) < r)

/-- `lowEigenProj Ep τ₀` is an orthogonal projector. -/
theorem isStarProjection_lowEigenProj (Ep : Matrix V V ℂ) (τ₀ : ℝ) :
    IsStarProjection (lowEigenProj Ep τ₀) :=
  isStarProjection_cfc_ite Ep (fun r ↦ r ≤ τ₀ / (Fintype.card V : ℝ))

/-- For a Hermitian matrix `Ep`, $\Pi_1 + \Pi_0 = I$. -/
theorem highEigenProj_add_lowEigenProj {Ep : Matrix V V ℂ} (hEp : Ep.IsHermitian) (τ₀ : ℝ) :
    highEigenProj Ep τ₀ + lowEigenProj Ep τ₀ = 1 := by
  have hfin := Ep.finite_real_spectrum
  rw [highEigenProj_def, lowEigenProj_def,
    ← cfc_add Ep _ _ (hfin.continuousOn _) (hfin.continuousOn _),
    ← cfc_one ℝ Ep hEp.isSelfAdjoint]
  refine cfc_congr fun r _ ↦ ?_
  by_cases hr : τ₀ / (Fintype.card V : ℝ) < r
  · simp [hr, not_le.mpr hr]
  · simp [hr, not_lt.mp hr]

/-- Functional-calculus representation of `pinch (highEigenProj Ep τ₀) Ep` ($E_p^{\Pi_1}$). -/
theorem pinch_highEigenProj_eq_cfc {Ep : Matrix V V ℂ} (hEp : Ep.IsHermitian) (τ₀ : ℝ) :
    pinch (highEigenProj Ep τ₀) Ep =
      cfc (fun r : ℝ ↦ if τ₀ / (Fintype.card V : ℝ) < r then r else 0) Ep := by
  have hfin := Ep.finite_real_spectrum
  rw [pinch_def, highEigenProj_def, hEp.cfc_mul,
    ← cfc_mul _ _ Ep (hfin.continuousOn _) (hfin.continuousOn _)]
  refine cfc_congr fun r _ ↦ ?_
  by_cases hr : τ₀ / (Fintype.card V : ℝ) < r <;> simp [hr]

/-- Functional-calculus representation of `pinch (lowEigenProj Ep τ₀) Ep` ($E_p^{\Pi_0}$). -/
theorem pinch_lowEigenProj_eq_cfc {Ep : Matrix V V ℂ} (hEp : Ep.IsHermitian) (τ₀ : ℝ) :
    pinch (lowEigenProj Ep τ₀) Ep =
      cfc (fun r : ℝ ↦ if r ≤ τ₀ / (Fintype.card V : ℝ) then r else 0) Ep := by
  have hfin := Ep.finite_real_spectrum
  rw [pinch_def, lowEigenProj_def, hEp.cfc_mul,
    ← cfc_mul _ _ Ep (hfin.continuousOn _) (hfin.continuousOn _)]
  refine cfc_congr fun r _ ↦ ?_
  by_cases hr : r ≤ τ₀ / (Fintype.card V : ℝ) <;> simp [hr]

/-- Orthogonal spectral decomposition $E_p^{\Pi_1} + E_p^{\Pi_0} = E_p$ for Hermitian `Ep`. -/
theorem pinch_highEigenProj_add_pinch_lowEigenProj {Ep : Matrix V V ℂ} (hEp : Ep.IsHermitian)
    (τ₀ : ℝ) : pinch (highEigenProj Ep τ₀) Ep + pinch (lowEigenProj Ep τ₀) Ep = Ep := by
  have hfin := Ep.finite_real_spectrum
  rw [pinch_highEigenProj_eq_cfc hEp, pinch_lowEigenProj_eq_cfc hEp,
    ← cfc_add Ep _ _ (hfin.continuousOn _) (hfin.continuousOn _)]
  conv_rhs => rw [← cfc_id' ℝ Ep hEp.isSelfAdjoint]
  refine cfc_congr fun r _ ↦ ?_
  by_cases hr : τ₀ / (Fintype.card V : ℝ) < r
  · simp [hr, not_le.mpr hr]
  · simp [hr, not_lt.mp hr]

/-- For a Hermitian matrix `Ep`, $E_p - E_p^{\Pi_1} = E_p^{\Pi_0}$. -/
theorem sub_pinch_highEigenProj_eq_pinch_lowEigenProj {Ep : Matrix V V ℂ} (hEp : Ep.IsHermitian)
    (τ₀ : ℝ) : Ep - pinch (highEigenProj Ep τ₀) Ep = pinch (lowEigenProj Ep τ₀) Ep :=
  sub_eq_of_eq_add' (pinch_highEigenProj_add_pinch_lowEigenProj hEp τ₀).symm

/-- **Equation (12) (`\eqref{eq:Tr_rho_pi_0}`)**: for a positive semidefinite matrix `Ep` and
`0 ≤ τ₀`, $\mathrm{Re}\mathrm{Tr}(E_p^{\Pi_0}) \le \tau_0$. -/
theorem re_trace_pinch_lowEigenProj_le [Nonempty V] {Ep : Matrix V V ℂ} (hEp : Ep.PosSemidef)
    {τ₀ : ℝ} (hτ₀ : 0 ≤ τ₀) :
    RCLike.re (pinch (lowEigenProj Ep τ₀) Ep).trace ≤ τ₀ := by
  have hfin := Ep.finite_real_spectrum
  have hle : pinch (lowEigenProj Ep τ₀) Ep ≤
      (τ₀ / (Fintype.card V : ℝ)) • lowEigenProj Ep τ₀ := by
    rw [pinch_lowEigenProj_eq_cfc hEp.isHermitian, lowEigenProj_def,
      ← cfc_const_mul (τ₀ / (Fintype.card V : ℝ)) _ Ep (hfin.continuousOn _)]
    refine cfc_mono (fun r _ ↦ ?_) (hfin.continuousOn _) (hfin.continuousOn _)
    by_cases hr : r ≤ τ₀ / (Fintype.card V : ℝ) <;> simp [hr]
  have htr_diff := re_trace_mono_of_le hle
  rw [trace_smul, RCLike.smul_re] at htr_diff
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hP₀_le : RCLike.re (lowEigenProj Ep τ₀).trace ≤ Fintype.card V :=
    re_trace_le_card_of_isStarProjection (isStarProjection_lowEigenProj Ep τ₀)
  calc RCLike.re (pinch (lowEigenProj Ep τ₀) Ep).trace
      ≤ (τ₀ / (Fintype.card V : ℝ)) * RCLike.re (lowEigenProj Ep τ₀).trace := htr_diff
    _ ≤ (τ₀ / (Fintype.card V : ℝ)) * (Fintype.card V : ℝ) :=
        mul_le_mul_of_nonneg_left hP₀_le (div_nonneg hτ₀ hcard_pos.le)
    _ = τ₀ := div_mul_cancel₀ τ₀ hcard_pos.ne'

/-- **Equation (13) (`\eqref{eq:Tr_rho_pi_1}`)**: for a positive semidefinite matrix `Ep` with
`1 - τ ≤ RCLike.re Ep.trace` and `0 ≤ τ₀`,
$1 - \tau - \tau_0 \le \mathrm{Re}\mathrm{Tr}(E_p^{\Pi_1})$. -/
theorem re_trace_pinch_highEigenProj_ge [Nonempty V] {Ep : Matrix V V ℂ} (hEp : Ep.PosSemidef)
    {τ τ₀ : ℝ} (hEptr : 1 - τ ≤ RCLike.re Ep.trace) (hτ₀ : 0 ≤ τ₀) :
    1 - τ - τ₀ ≤ RCLike.re (pinch (highEigenProj Ep τ₀) Ep).trace := by
  have hadd := congrArg (fun M : Matrix V V ℂ ↦ RCLike.re M.trace)
    (pinch_highEigenProj_add_pinch_lowEigenProj hEp.isHermitian τ₀)
  rw [trace_add, map_add] at hadd
  have hlow := re_trace_pinch_lowEigenProj_le hEp hτ₀
  linarith

/-- For a Hermitian matrix `Ep` and `0 ≤ τ₀`, the range projector of $E_p^{\Pi_1}$ is $\Pi_1$:
`(pinch (highEigenProj Ep τ₀) Ep).hermitianRangeProj = highEigenProj Ep τ₀`. -/
theorem hermitianRangeProj_pinch_highEigenProj {Ep : Matrix V V ℂ} (hEp : Ep.IsHermitian)
    {τ₀ : ℝ} (hτ₀ : 0 ≤ τ₀) :
    (pinch (highEigenProj Ep τ₀) Ep).hermitianRangeProj = highEigenProj Ep τ₀ := by
  have hfin := Ep.finite_real_spectrum
  have hH : (pinch (highEigenProj Ep τ₀) Ep).IsHermitian :=
    isHermitian_pinch (isStarProjection_highEigenProj Ep τ₀).isHermitian hEp
  rw [hermitianRangeProj_eq_cfc_indicator hH, pinch_highEigenProj_eq_cfc hEp, highEigenProj_def,
    ← cfc_comp' (({(0 : ℝ)}ᶜ : Set ℝ).indicator 1)
      (fun r : ℝ ↦ if τ₀ / (Fintype.card V : ℝ) < r then r else 0) Ep
      ((hfin.image _).continuousOn _) (hfin.continuousOn _) hEp.isSelfAdjoint]
  refine cfc_congr fun r _ ↦ ?_
  have hc : 0 ≤ τ₀ / (Fintype.card V : ℝ) := div_nonneg hτ₀ (Nat.cast_nonneg _)
  by_cases hr : τ₀ / (Fintype.card V : ℝ) < r
  · have hr_ne : r ≠ 0 := (lt_of_le_of_lt hc hr).ne'
    simp [hr, hr_ne]
  · simp [hr]

/-- **Equation (14) (`\eqref{eq:rho_pi_1_property}`)**: for a Hermitian matrix `Ep` and `0 < τ₀`,
$(E_p^{\Pi_1})^{-1} \preceq \frac{\dim(\mathcal{V})}{\tau_0} \Pi_1$. -/
theorem hermitianPseudoInverse_pinch_highEigenProj_le [Nonempty V] {Ep : Matrix V V ℂ}
    (hEp : Ep.IsHermitian) {τ₀ : ℝ} (hτ₀ : 0 < τ₀) :
    (pinch (highEigenProj Ep τ₀) Ep).hermitianPseudoInverse ≤
      ((Fintype.card V : ℝ) / τ₀) • highEigenProj Ep τ₀ := by
  have hfin := Ep.finite_real_spectrum
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  rw [hermitianPseudoInverse_def, pinch_highEigenProj_eq_cfc hEp, highEigenProj_def,
    ← cfc_comp' (fun x : ℝ ↦ x⁻¹)
      (fun r : ℝ ↦ if τ₀ / (Fintype.card V : ℝ) < r then r else 0) Ep
      ((hfin.image _).continuousOn _) (hfin.continuousOn _) hEp.isSelfAdjoint,
    ← cfc_const_mul ((Fintype.card V : ℝ) / τ₀) _ Ep (hfin.continuousOn _)]
  refine cfc_mono (fun r _ ↦ ?_) (hfin.continuousOn _) (hfin.continuousOn _)
  by_cases hr : τ₀ / (Fintype.card V : ℝ) < r
  · simp only [hr, ↓reduceIte, mul_one]
    have hc_pos : 0 < τ₀ / (Fintype.card V : ℝ) := div_pos hτ₀ hcard_pos
    calc r⁻¹ ≤ (τ₀ / (Fintype.card V : ℝ))⁻¹ := (inv_le_inv₀ (hc_pos.trans hr) hc_pos).mpr hr.le
      _ = (Fintype.card V : ℝ) / τ₀ := inv_div τ₀ (Fintype.card V : ℝ)
  · simp [hr]

/-! #### Lemma 6: Bound on $D_{\max}$ for Pinched Edges -/

section Lemma6

variable [Fintype X] [Nonempty X] [Nonempty V]

/-- **Lemma 6, eigenvalue form**: if every `E x` is positive
semidefinite and $E_x \preceq \eta \mathbf{1}_{\mathcal{V}}$ (`\eqref{eq:assumption_E_x}`) with
`0 < η` and `0 < τ₀`, then
$\max_x \lambda_{\max}((E_p^{\Pi_1})^{-1/2} E_x^{\Pi_1} (E_p^{\Pi_1})^{-1/2}) \le
\eta \dim(\mathcal{V}) / \tau_0$. -/
theorem maxLambdaCost_pinch_highEigenProj_le {E : X → Matrix V V ℂ} {p : X → ℝ}
    (hp : IsProbDist p) (hE0 : ∀ x, (E x).PosSemidef)
    {η τ₀ : ℝ} (hEη : ∀ x, E x ≤ η • (1 : Matrix V V ℂ)) (hη : 0 < η) (hτ₀ : 0 < τ₀) :
    maxLambdaCost (fun x ↦ pinch (highEigenProj (channelOutput E p) τ₀) (E x)) p ≤
      η * (Fintype.card V : ℝ) / τ₀ := by
  set Ep := channelOutput E p
  set P₁ := highEigenProj Ep τ₀
  set E' : X → Matrix V V ℂ := fun x ↦ pinch P₁ (E x)
  have hEp : Ep.PosSemidef := posSemidef_channelOutput hE0 hp.nonneg
  have hP₁ : IsStarProjection P₁ := isStarProjection_highEigenProj Ep τ₀
  have hEp' : (channelOutput E' p).PosSemidef := by
    rw [channelOutput_pinch]; exact posSemidef_pinch hP₁.isHermitian hEp
  rw [maxLambdaCost_def]
  refine Finset.sup'_le _ _ fun x _ ↦ ?_
  have hEx' : (E' x).PosSemidef := posSemidef_pinch hP₁.isHermitian (hE0 x)
  have hW' : (whitenedEdge E' p x).IsHermitian := isHermitian_whitenedEdge p hEx'.isHermitian
  simp only [hW', ↓reduceDIte]
  refine maxEigenvalue_le_of_le_smul_one hW' ?_
  have hE'le : E' x ≤ η • (1 : Matrix V V ℂ) := by
    have h1 : E' x ≤ η • P₁ := by
      have hconj := (Matrix.le_iff.mp (hEη x)).mul_mul_conjTranspose_same P₁
      rw [hP₁.isHermitian.eq, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one,
        hP₁.isIdempotentElem.eq, ← pinch_def] at hconj
      exact Matrix.le_iff.mpr hconj
    refine h1.trans ?_
    rw [Matrix.le_iff, ← smul_sub]; exact (Matrix.le_iff.mp hP₁.le_one).smul hη.le
  set S := hermitianInvSqrt (channelOutput E' p)
  have hS : S.IsHermitian := isHermitian_hermitianInvSqrt (channelOutput E' p)
  have hWle1 : whitenedEdge E' p x ≤ η • (pinch P₁ Ep).hermitianPseudoInverse := by
    have hconj := (Matrix.le_iff.mp hE'le).mul_mul_conjTranspose_same S
    rw [hS.eq, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one,
      hermitianInvSqrt_mul_self hEp', channelOutput_pinch, ← whitenedEdge_def] at hconj
    exact Matrix.le_iff.mpr hconj
  have hWle2 : η • (pinch P₁ Ep).hermitianPseudoInverse ≤
      (η * (Fintype.card V : ℝ) / τ₀) • P₁ := by
    have hinv := hermitianPseudoInverse_pinch_highEigenProj_le hEp.isHermitian hτ₀
    rw [Matrix.le_iff] at hinv ⊢
    have hsmul := hinv.smul hη.le
    rwa [smul_sub, smul_smul, mul_div_assoc'] at hsmul
  have hWle3 : (η * (Fintype.card V : ℝ) / τ₀) • P₁ ≤
      (η * (Fintype.card V : ℝ) / τ₀) • (1 : Matrix V V ℂ) := by
    have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    rw [Matrix.le_iff, ← smul_sub]
    exact (Matrix.le_iff.mp hP₁.le_one).smul (div_nonneg (mul_nonneg hη.le hcard_pos.le) hτ₀.le)
  exact (hWle1.trans hWle2).trans hWle3

/-- **Lemma 6 (`\label{lem:d_max_bound}`, `\eqref{eq:bound_of_D_max_0}`)**: under the hypotheses of
`maxLambdaCost_pinch_highEigenProj_le`, if
`pinch (highEigenProj (channelOutput E p) τ₀) (channelOutput E p) ≠ 0`, then
$D_{\max} \le \ln (\eta \dim(\mathcal{V}) / \tau_0)$. -/
theorem dMax_pinch_highEigenProj_le {E : X → Matrix V V ℂ} {p : X → ℝ}
    (hp : IsProbDist p) (hE0 : ∀ x, (E x).PosSemidef)
    {η τ₀ : ℝ} (hEη : ∀ x, E x ≤ η • (1 : Matrix V V ℂ)) (hη : 0 < η) (hτ₀ : 0 < τ₀)
    (hEp'_ne : pinch (highEigenProj (channelOutput E p) τ₀) (channelOutput E p) ≠ 0) :
    dMax (fun x ↦ pinch (highEigenProj (channelOutput E p) τ₀) (E x)) p ≤
      Real.log (η * (Fintype.card V : ℝ) / τ₀) := by
  set E' : X → Matrix V V ℂ := fun x ↦ pinch (highEigenProj (channelOutput E p) τ₀) (E x)
  have hE'0 : ∀ x, (E' x).PosSemidef := fun x ↦
    posSemidef_pinch (isStarProjection_highEigenProj _ τ₀).isHermitian (hE0 x)
  have hne : channelOutput E' p ≠ 0 := by rwa [channelOutput_pinch]
  have hm_pos := lt_of_lt_of_le zero_lt_one (one_le_maxLambdaCost hp hE'0 hne)
  rw [dMax_def]
  exact Real.log_le_log hm_pos (maxLambdaCost_pinch_highEigenProj_le hp hE0 hEη hη hτ₀)

end Lemma6

/-! #### Gentle Measurement Lemma and Trace-Norm Bound for Density Matrix Differences -/

section GentleMeasurementAndPositivePart

open scoped Matrix.Norms.Frobenius in
/-- Cauchy–Schwarz inequality for trace norm and Frobenius norm: `‖A * B‖₁ ≤ ‖A‖_F * ‖B‖_F`. -/
theorem traceNorm_mul_le_frobenius (A B : Matrix V V ℂ) : (A * B).traceNorm ≤ ‖A‖ * ‖B‖ := by
  obtain ⟨U, hU, hUAB⟩ := exists_unitary_mul_posSemidef (A * B)
  have hU_left : Uᴴ * U = 1 := by
    simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff'.mp hU)
  have hnorm_AU : ‖Aᴴ * Uᴴ‖ = ‖A‖ := by
    have hsq (M : Matrix V V ℂ) : ‖M‖ ^ 2 = RCLike.re (Mᴴ * M).trace := by
      rw [← frobenius_inner_eq_trace_conjTranspose_mul]
      exact (inner_self_eq_norm_sq (𝕜 := ℂ) M).symm
    have htr_eq : ((Aᴴ * Uᴴ)ᴴ * (Aᴴ * Uᴴ)).trace = (Aᴴ * A).trace := by
      calc ((Aᴴ * Uᴴ)ᴴ * (Aᴴ * Uᴴ)).trace
          = ((U * A) * (Aᴴ * Uᴴ)).trace := by
            simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = ((Aᴴ * Uᴴ) * (U * A)).trace := trace_mul_comm (U * A) (Aᴴ * Uᴴ)
        _ = (Aᴴ * (Uᴴ * U) * A).trace := by simp only [Matrix.mul_assoc]
        _ = (Aᴴ * A).trace := by rw [hU_left, mul_one]
    have hsq_eq : ‖Aᴴ * Uᴴ‖ ^ 2 = ‖A‖ ^ 2 := by rw [hsq, hsq, htr_eq]
    nlinarith [norm_nonneg (Aᴴ * Uᴴ), norm_nonneg A]
  have htn_eq : (A * B).traceNorm = RCLike.re ⟪Aᴴ * Uᴴ, B⟫_ℂ := by
    calc (A * B).traceNorm
        = (U * (A * B)).traceNorm := (traceNorm_unitary_mul ⟨U, hU⟩ (A * B)).symm
      _ = RCLike.re (U * (A * B)).trace := hUAB.traceNorm_eq_re_trace
      _ = RCLike.re ((Aᴴ * Uᴴ)ᴴ * B).trace := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = RCLike.re ⟪Aᴴ * Uᴴ, B⟫_ℂ := by rw [frobenius_inner_eq_trace_conjTranspose_mul]
  rw [htn_eq]
  calc RCLike.re ⟪Aᴴ * Uᴴ, B⟫_ℂ
      ≤ ‖⟪Aᴴ * Uᴴ, B⟫_ℂ‖ := RCLike.re_le_norm _
    _ ≤ ‖Aᴴ * Uᴴ‖ * ‖B‖ := norm_inner_le_norm (Aᴴ * Uᴴ) B
    _ = ‖A‖ * ‖B‖ := by rw [hnorm_AU]

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_mul_cfc_sqrt_eq_sqrt_re_trace_pinch {ρ P : Matrix V V ℂ}
    (hρ : ρ.PosSemidef) (hP : IsStarProjection P) :
    ‖P * CFC.sqrt ρ‖ = Real.sqrt (RCLike.re (pinch P ρ).trace) ∧
      ‖CFC.sqrt ρ * P‖ = Real.sqrt (RCLike.re (pinch P ρ).trace) := by
  have hS : (CFC.sqrt ρ).IsHermitian :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian
  have hSS : CFC.sqrt ρ * CFC.sqrt ρ = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.nonneg
  have hsq (M : Matrix V V ℂ) : ‖M‖ ^ 2 = RCLike.re (Mᴴ * M).trace := by
    rw [← frobenius_inner_eq_trace_conjTranspose_mul]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) M).symm
  have h1 : ‖P * CFC.sqrt ρ‖ ^ 2 = RCLike.re (pinch P ρ).trace := by
    rw [hsq]; congr 1
    calc ((P * CFC.sqrt ρ)ᴴ * (P * CFC.sqrt ρ)).trace
        = ((CFC.sqrt ρ * P) * (P * CFC.sqrt ρ)).trace := by
          simp only [conjTranspose_mul, hS.eq, hP.isHermitian.eq, Matrix.mul_assoc]
      _ = ((P * CFC.sqrt ρ) * (CFC.sqrt ρ * P)).trace :=
          trace_mul_comm (CFC.sqrt ρ * P) (P * CFC.sqrt ρ)
      _ = (P * (CFC.sqrt ρ * CFC.sqrt ρ) * P).trace := by simp only [Matrix.mul_assoc]
      _ = (pinch P ρ).trace := by rw [hSS, pinch_def]
  have h2 : ‖CFC.sqrt ρ * P‖ ^ 2 = RCLike.re (pinch P ρ).trace := by
    rw [hsq]; congr 1
    calc ((CFC.sqrt ρ * P)ᴴ * (CFC.sqrt ρ * P)).trace
        = (P * (CFC.sqrt ρ * CFC.sqrt ρ) * P).trace := by
          simp only [conjTranspose_mul, hS.eq, hP.isHermitian.eq, Matrix.mul_assoc]
      _ = (pinch P ρ).trace := by rw [hSS, pinch_def]
  exact ⟨by rw [← h1, Real.sqrt_sq (norm_nonneg _)], by rw [← h2, Real.sqrt_sq (norm_nonneg _)]⟩

private lemma re_trace_pinch_one_sub {ρ P : Matrix V V ℂ} (hP : IsStarProjection P) :
    RCLike.re (pinch (1 - P) ρ).trace = RCLike.re ρ.trace - RCLike.re (pinch P ρ).trace := by
  have htr_eq : (pinch (1 - P) ρ).trace = ρ.trace - (pinch P ρ).trace := by
    calc (pinch (1 - P) ρ).trace
        = ((1 - P) * ((1 - P) * ρ)).trace := trace_mul_comm ((1 - P) * ρ) (1 - P)
      _ = (((1 - P) * (1 - P)) * ρ).trace := by rw [Matrix.mul_assoc]
      _ = ((1 - P) * ρ).trace := by rw [hP.one_sub.isIdempotentElem.eq]
      _ = ρ.trace - ((P * P) * ρ).trace := by
          rw [sub_mul, one_mul, trace_sub, hP.isIdempotentElem.eq]
      _ = ρ.trace - (P * (P * ρ)).trace := by rw [Matrix.mul_assoc]
      _ = ρ.trace - ((P * ρ) * P).trace := by rw [trace_mul_comm P (P * ρ)]
      _ = ρ.trace - (pinch P ρ).trace := rfl
  rw [htr_eq, map_sub]

omit [DecidableEq V] in
/-- **Gentle Measurement Lemma** (`\eqref{eq:the:Single-shot_for_non-regular_MMWU_b1}`): if `ρ` is
positive semidefinite with `RCLike.re ρ.trace ≤ 1`, `P` is an orthogonal projector, and
`1 - δ ≤ RCLike.re (pinch P ρ).trace`, then `‖ρ - P ρ P‖₁ ≤ 2 √δ`. -/
theorem gentle_measurement_traceNorm_le {ρ P : Matrix V V ℂ} (hρ : ρ.PosSemidef)
    (htr : RCLike.re ρ.trace ≤ 1) (hP : IsStarProjection P) {δ : ℝ}
    (hδ : 1 - δ ≤ RCLike.re (pinch P ρ).trace) :
    (ρ - pinch P ρ).traceNorm ≤ 2 * Real.sqrt δ := by
  classical
  open scoped Matrix.Norms.Frobenius in
  set S := CFC.sqrt ρ
  have hSS : S * S = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.nonneg
  have hdecomp : ρ - pinch P ρ = (P * S) * (S * (1 - P)) + ((1 - P) * S) * S := by
    calc ρ - pinch P ρ
        = S * S - P * (S * S) * P := by rw [pinch_def, hSS]
      _ = (P * S) * (S * (1 - P)) + ((1 - P) * S) * S := by noncomm_ring
  have hP_norm := (frobenius_norm_mul_cfc_sqrt_eq_sqrt_re_trace_pinch hρ hP).1
  have h1_norm := (frobenius_norm_mul_cfc_sqrt_eq_sqrt_re_trace_pinch hρ (IsStarProjection.one _)).2
  have h1P_norm := frobenius_norm_mul_cfc_sqrt_eq_sqrt_re_trace_pinch hρ hP.one_sub
  have htr_pinch_1P := re_trace_pinch_one_sub (ρ := ρ) hP
  have hPS_le1 : ‖P * S‖ ≤ 1 := by
    rw [hP_norm]
    have h0 := re_trace_nonneg_of_posSemidef (posSemidef_pinch hP.one_sub.isHermitian hρ)
    exact Real.sqrt_le_one.mpr (by linarith)
  have hS_le1 : ‖S‖ ≤ 1 := by
    have hS1 : S * 1 = S := mul_one S
    have hpinch_one : pinch 1 ρ = ρ := by simp [pinch_def]
    rw [← hS1, h1_norm, hpinch_one]
    exact Real.sqrt_le_one.mpr htr
  have h1P_le_δ : RCLike.re (pinch (1 - P) ρ).trace ≤ δ := by linarith
  have hS1P_le : ‖S * (1 - P)‖ ≤ Real.sqrt δ := h1P_norm.2 ▸ Real.sqrt_le_sqrt h1P_le_δ
  have h1PS_le : ‖(1 - P) * S‖ ≤ Real.sqrt δ := h1P_norm.1 ▸ Real.sqrt_le_sqrt h1P_le_δ
  rw [hdecomp]
  calc ((P * S) * (S * (1 - P)) + ((1 - P) * S) * S).traceNorm
      ≤ ((P * S) * (S * (1 - P))).traceNorm + (((1 - P) * S) * S).traceNorm :=
        traceNorm_add_le _ _
    _ ≤ ‖P * S‖ * ‖S * (1 - P)‖ + ‖(1 - P) * S‖ * ‖S‖ :=
        add_le_add (traceNorm_mul_le_frobenius _ _) (traceNorm_mul_le_frobenius _ _)
    _ ≤ 1 * Real.sqrt δ + Real.sqrt δ * 1 :=
        add_le_add (mul_le_mul hPS_le1 hS1P_le (norm_nonneg _) zero_le_one)
          (mul_le_mul h1PS_le hS_le1 (norm_nonneg _) (Real.sqrt_nonneg δ))
    _ = 2 * Real.sqrt δ := by ring

/-- For any Hermitian matrix `A : Matrix V V ℂ`, its trace norm satisfies
`A.traceNorm = 2 * RCLike.re hA.posSemidefPart.trace - RCLike.re A.trace`. -/
theorem traceNorm_eq_two_mul_re_trace_posSemidefPart_sub {A : Matrix V V ℂ}
    (hA : A.IsHermitian) :
    A.traceNorm = 2 * RCLike.re hA.posSemidefPart.trace - RCLike.re A.trace := by
  have htr_pos : RCLike.re hA.posSemidefPart.trace = ∑ i : V, max (hA.eigenvalues i) 0 := by
    have hdiag : hA.posSemidefPart.trace =
        (diagonal (RCLike.ofReal ∘ (fun t : ℝ ↦ max t 0) ∘ hA.eigenvalues)).trace := by
      rw [hA.posSemidefPart_eq_conjStarAlgAut, Unitary.conjStarAlgAut_apply,
        trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]
    rw [hdiag, trace_diagonal, map_sum]; simp
  rw [hA.traceNorm_eq_sum_abs_eigenvalues, htr_pos, hA.trace_eq_sum_eigenvalues, map_sum,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.ofReal_re]
  rcases le_total 0 (hA.eigenvalues i) with h | h
  · rw [abs_of_nonneg h, max_eq_left h]; ring
  · rw [abs_of_nonpos h, max_eq_right h]; ring

/-- If `A` is Hermitian, `B` is positive semidefinite, and `A ≤ B`, then
`RCLike.re hA.posSemidefPart.trace ≤ RCLike.re B.trace`. -/
theorem re_trace_posSemidefPart_le_of_le_posSemidef {A B : Matrix V V ℂ}
    (hA : A.IsHermitian) (hB : B.PosSemidef) (hle : A ≤ B) :
    RCLike.re hA.posSemidefPart.trace ≤ RCLike.re B.trace := by
  set P := cfc (fun t : ℝ ↦ if 0 < t then (1 : ℝ) else 0) A
  have hP : IsStarProjection P := isStarProjection_cfc_ite A (fun t ↦ 0 < t)
  have hPA : P * A = hA.posSemidefPart := by
    rw [hA.posSemidefPart_eq_cfc]; dsimp [P]; rw [hA.cfc_mul]
    refine cfc_congr fun t _ ↦ ?_
    by_cases ht : 0 < t
    · simp [ht, max_eq_left ht.le]
    · simp [ht, max_eq_right (not_lt.mp ht)]
  have hdecomp : B - hA.posSemidefPart = P * (B - A) + (1 - P) * B := by
    rw [← hPA, mul_sub, sub_mul, one_mul]; abel
  have htr_nonneg (X Y : Matrix V V ℂ) (hX : X.PosSemidef) (hY : Y.PosSemidef) :
      0 ≤ RCLike.re (X * Y).trace := by
    rw [show X * Y = cfc (fun x : ℝ ↦ x) X * cfc (fun x : ℝ ↦ x) Y by
      rw [cfc_id' ℝ X hX.isHermitian.isSelfAdjoint, cfc_id' ℝ Y hY.isHermitian.isSelfAdjoint],
      IsHermitian.re_trace_cfc_mul_cfc hX.isHermitian hY.isHermitian]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (hX.eigenvalues_nonneg i) (hY.eigenvalues_nonneg j)) (sq_nonneg _)
  have h1 := htr_nonneg P (B - A) (posSemidef_of_isStarProjection hP) (Matrix.le_iff.mp hle)
  have h2 := htr_nonneg (1 - P) B (posSemidef_of_isStarProjection hP.one_sub) hB
  have hsum : 0 ≤ RCLike.re (B - hA.posSemidefPart).trace := by
    rw [hdecomp, trace_add, map_add]; exact add_nonneg h1 h2
  rwa [trace_sub, map_sub, sub_nonneg] at hsum

omit [DecidableEq V] in
/-- **Equation (22) (`\eqref{eq:the:Single-shot_for_non-regular_MMWU_c2}`)**: for any two density
matrices `σ₁ σ₂ : Matrix V V ℂ` and any positive semidefinite matrix `B` with `σ₁ - σ₂ ≤ B`,
`‖σ₁ - σ₂‖₁ = 2 Re Tr(σ₁ - σ₂)_+ ≤ 2 Re Tr(B)`. -/
theorem traceNorm_sub_le_two_mul_re_trace_of_le {σ₁ σ₂ B : Matrix V V ℂ}
    (hσ₁ : σ₁.IsDensityMatrix) (hσ₂ : σ₂.IsDensityMatrix) (hB : B.PosSemidef)
    (hle : σ₁ - σ₂ ≤ B) :
    (σ₁ - σ₂).traceNorm ≤ 2 * RCLike.re B.trace := by
  classical
  have hΔ : (σ₁ - σ₂).IsHermitian := hσ₁.isHermitian.sub hσ₂.isHermitian
  have htr0 : RCLike.re (σ₁ - σ₂).trace = 0 := by
    rw [trace_sub, map_sub, hσ₁.re_trace, hσ₂.re_trace, sub_self]
  rw [traceNorm_eq_two_mul_re_trace_posSemidefPart_sub hΔ, htr0, sub_zero]
  exact mul_le_mul_of_nonneg_left (re_trace_posSemidefPart_le_of_le_posSemidef hΔ hB hle)
    zero_le_two

end GentleMeasurementAndPositivePart

/-! #### Theorem 1 -/

section Theorem1

variable [Fintype X] [Nonempty X] [Nonempty V]

omit [DecidableEq V] [Nonempty V] in
private lemma isDensityMatrix_inv_re_trace_smul {A : Matrix V V ℂ}
    (hA : A.PosSemidef) (hpos : 0 < RCLike.re A.trace) :
    ((RCLike.re A.trace)⁻¹ • A).IsDensityMatrix := by
  classical
  rw [isDensityMatrix_iff]
  refine ⟨hA.smul (inv_nonneg.mpr hpos.le), ?_⟩
  have htr_eq : A.trace = RCLike.ofReal (RCLike.re A.trace) := by
    rw [hA.isHermitian.trace_eq_sum_eigenvalues, map_sum]; simp
  rw [trace_smul, htr_eq, RCLike.ofReal_re, RCLike.real_smul_eq_coe_mul, ← RCLike.ofReal_mul,
    inv_mul_cancel₀ hpos.ne', RCLike.ofReal_one]

omit [DecidableEq V] [Nonempty V] in
private lemma traceNorm_inv_re_trace_smul_sub {A : Matrix V V ℂ}
    (hA : A.PosSemidef) (hpos : 0 < RCLike.re A.trace) (hle1 : RCLike.re A.trace ≤ 1) :
    (((RCLike.re A.trace)⁻¹ • A) - A).traceNorm = 1 - RCLike.re A.trace := by
  have hinv_ge1 : 1 ≤ (RCLike.re A.trace)⁻¹ := one_le_inv₀ hpos |>.mpr hle1
  have hpsd : (((RCLike.re A.trace)⁻¹ • A) - A).PosSemidef := by
    rw [show (RCLike.re A.trace)⁻¹ • A - A = ((RCLike.re A.trace)⁻¹ - 1) • A by
      rw [sub_smul, one_smul]]
    exact hA.smul (sub_nonneg.mpr hinv_ge1)
  rw [hpsd.traceNorm_eq_re_trace, trace_sub, map_sub,
    (isDensityMatrix_inv_re_trace_smul hA hpos).re_trace]

/-- The MMWU codebook $\mathcal{C} : \mathrm{Fin}\,L \to X$ obtained by running the hypergraph
soft-covering MMWU algorithm on the $\Pi_1$-pinched hypergraph edges
`fun x ↦ pinch (highEigenProj (channelOutput E p) τ₀) (E x)` (Subsection IV-B, line 519). -/
def softCoveringPinchedCodebook (ε τ₀ : ℝ) (E : X → Matrix V V ℂ) (p : X → ℝ) (L : ℕ) :
    Fin L → X :=
  softCoveringCodebook ε (fun x ↦ pinch (highEigenProj (channelOutput E p) τ₀) (E x)) p L

theorem softCoveringPinchedCodebook_def (ε τ₀ : ℝ) (E : X → Matrix V V ℂ) (p : X → ℝ) (L : ℕ) :
    softCoveringPinchedCodebook ε τ₀ E p L =
      softCoveringCodebook ε (fun x ↦ pinch (highEigenProj (channelOutput E p) τ₀) (E x)) p L := by
  rfl

/-- **Theorem 1 (`\label{the:Single-shot_for_non-regular_MMWU}`, Quantum hypergraph soft
covering)**: for `ε ∈ (0, 1 / 2)`, `τ ∈ (0, 1 / 2)`, `τ₀ ∈ (0, 1 / 2 - τ)`, `0 < η`, a probability
distribution `p` on `X`, positive semidefinite edges `E x` with `RCLike.re (E x).trace ≤ 1`,
$E_x \preceq \eta \mathbf{1}_{\mathcal{V}}$ (`\eqref{eq:assumption_E_x}`),
$\mathrm{Re}\mathrm{Tr}(E_p) \ge 1 - \tau$ (`\eqref{eq:assumption_Tr_rho_pi}`), and `0 < L` with
$L \ge \eta \dim(\mathcal{V}) \ln\dim(\mathcal{V}) / (\varepsilon^2 \tau_0)$
(`\eqref{eq:the:Single-shot_for_non-regular_MMWU_L_size}`), the MMWU codebook
`softCoveringPinchedCodebook ε τ₀ E p L` satisfies
$d_{\mathrm{tr}}(E_p, E_{\mathcal{C}}) \le 3\varepsilon + 3\tau + \frac{7}{2}\tau_0 +
\sqrt{2\varepsilon + \tau + \tau_0}$ (`\eqref{eq:the:Single-shot_for_non-regular_MMWU}`). -/
theorem quantum_hypergraph_soft_covering
    {ε τ τ₀ η : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hτ : τ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hτ₀ : τ₀ ∈ Set.Ioo (0 : ℝ) (1 / 2 - τ)) (hη : 0 < η)
    {E : X → Matrix V V ℂ} {p : X → ℝ} (hp : IsProbDist p)
    (hE0 : ∀ x, (E x).PosSemidef) (hEtr : ∀ x, RCLike.re (E x).trace ≤ 1)
    (hEη : ∀ x, E x ≤ η • (1 : Matrix V V ℂ))
    (hEptr : 1 - τ ≤ RCLike.re (channelOutput E p).trace)
    {L : ℕ} (hL0 : 0 < L)
    (hL : η * (Fintype.card V : ℝ) * Real.log (Fintype.card V) / (ε ^ 2 * τ₀) ≤ L) :
    Matrix.traceDist (channelOutput E p)
        (codebookOutput E (softCoveringPinchedCodebook ε τ₀ E p L)) ≤
      3 * ε + 3 * τ + (7 / 2 : ℝ) * τ₀ + Real.sqrt (2 * ε + τ + τ₀) := by
  rcases hε with ⟨hε0, hε1⟩; rcases hτ with ⟨hτ0, hτ1⟩; rcases hτ₀ with ⟨hτ₀0, hτ₀1⟩
  set Ep := channelOutput E p
  set C := softCoveringPinchedCodebook ε τ₀ E p L
  set Ec := codebookOutput E C
  have hEp0 : Ep.PosSemidef := posSemidef_channelOutput hE0 hp.nonneg
  have hEc0 : Ec.PosSemidef := posSemidef_codebookOutput C fun l ↦ hE0 (C l)
  have hEp_tr_le1 : RCLike.re Ep.trace ≤ 1 := by
    rw [re_trace_channelOutput]
    calc ∑ x : X, p x * RCLike.re (E x).trace
        ≤ ∑ x : X, p x * 1 :=
          Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hEtr x) (hp.nonneg x)
      _ = 1 := by simp [hp.sum_eq_one]
  have hEc_tr_le1 : RCLike.re Ec.trace ≤ 1 := by
    have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL0
    dsimp only [Ec]; rw [codebookOutput_def, trace_smul, trace_sum, RCLike.smul_re, map_sum]
    have hsum_le : ∑ l : Fin L, RCLike.re (E (C l)).trace ≤ L := by
      calc ∑ l : Fin L, RCLike.re (E (C l)).trace
          ≤ ∑ _l : Fin L, (1 : ℝ) := Finset.sum_le_sum fun l _ ↦ hEtr (C l)
        _ = L := by simp
    exact (inv_mul_le_iff₀ hL_pos).mpr (by linarith)
  by_cases hδ_ge : 1 ≤ 2 * ε + τ + τ₀
  · have htd_le1 := traceDist_le_one_of_posSemidef hEp0 hEc0 hEp_tr_le1 hEc_tr_le1
    have h1_le_sqrt : 1 ≤ Real.sqrt (2 * ε + τ + τ₀) := Real.one_le_sqrt.mpr hδ_ge
    linarith
  · have hδ_lt : 2 * ε + τ + τ₀ < 1 := lt_of_not_ge hδ_ge
    set P₁ := highEigenProj Ep τ₀
    set E' : X → Matrix V V ℂ := fun x ↦ pinch P₁ (E x)
    set Ep' := pinch P₁ Ep
    set Ec' := pinch P₁ Ec
    have hP₁ : IsStarProjection P₁ := isStarProjection_highEigenProj Ep τ₀
    have hEp'0 : Ep'.PosSemidef := posSemidef_pinch hP₁.isHermitian hEp0
    have hEc'0 : Ec'.PosSemidef := posSemidef_pinch hP₁.isHermitian hEc0
    have hEp'_eq : channelOutput E' p = Ep' := channelOutput_pinch P₁ E p
    have hEc'_eq : codebookOutput E' C = Ec' := codebookOutput_pinch P₁ E C
    have hEp'_tr_ge := re_trace_pinch_highEigenProj_ge hEp0 hEptr hτ₀0.le
    have hEp'_tr_pos : 0 < RCLike.re Ep'.trace := by linarith
    have hEp'_ne : channelOutput E' p ≠ 0 := by
      rw [hEp'_eq]; intro h0; rw [h0, trace_zero, map_zero] at hEp'_tr_pos
      exact lt_irrefl 0 hEp'_tr_pos
    have hE'0 : ∀ x, (E' x).PosSemidef := fun x ↦ posSemidef_pinch hP₁.isHermitian (hE0 x)
    have hEp_sub_Ep' : (Ep - Ep').traceNorm ≤ τ₀ := by
      have hP₀ := posSemidef_pinch (isStarProjection_lowEigenProj Ep τ₀).isHermitian hEp0
      rw [sub_pinch_highEigenProj_eq_pinch_lowEigenProj hEp0.isHermitian τ₀,
        hP₀.traceNorm_eq_re_trace]
      exact re_trace_pinch_lowEigenProj_le hEp0 hτ₀0.le
    have hEp'_tr_le1 : RCLike.re Ep'.trace ≤ 1 := by
      have hadd := congrArg (fun M : Matrix V V ℂ ↦ RCLike.re M.trace)
        (pinch_highEigenProj_add_pinch_lowEigenProj hEp0.isHermitian τ₀)
      rw [trace_add, map_add] at hadd
      have hP₀_nonneg := re_trace_nonneg_of_posSemidef
        (posSemidef_pinch (isStarProjection_lowEigenProj Ep τ₀).isHermitian hEp0)
      linarith
    have hL_E' : Real.exp (dMax E' p) * Real.log (Fintype.card V) / ε ^ 2 ≤ L := by
      have hexp_le : Real.exp (dMax E' p) ≤ η * (Fintype.card V : ℝ) / τ₀ := by
        rw [exp_dMax_eq_maxLambdaCost hp hE'0 hEp'_ne]
        exact maxLambdaCost_pinch_highEigenProj_le hp hE0 hEη hη hτ₀0
      have hlog_nonneg : 0 ≤ Real.log (Fintype.card V) :=
        Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
      calc Real.exp (dMax E' p) * Real.log (Fintype.card V) / ε ^ 2
          ≤ (η * (Fintype.card V : ℝ) / τ₀) * Real.log (Fintype.card V) / ε ^ 2 :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hexp_le hlog_nonneg) (sq_nonneg ε)
        _ = η * (Fintype.card V : ℝ) * Real.log (Fintype.card V) / (ε ^ 2 * τ₀) := by
            rw [div_mul_eq_mul_div, div_div, mul_comm τ₀ (ε ^ 2)]
        _ ≤ L := hL
    have hsupp_E' : ∀ x, (channelOutput E' p).hermitianRangeProj * E' x = E' x := by
      intro x; rw [hEp'_eq, hermitianRangeProj_pinch_highEigenProj hEp0.isHermitian hτ₀0.le]
      exact mul_pinch_of_idempotent hP₁.isIdempotentElem.eq
    have hlem5 : Ep' - Ec' ≤ (2 * ε) • Ep' := by
      have h := channelOutput_sub_codebookOutput_le hε0 hε1.le hp hE'0 hsupp_E' hL0 hL_E'
      rwa [hEp'_eq, ← softCoveringPinchedCodebook_def, hEc'_eq] at h
    have hEp'_sub_Ec'_tr : RCLike.re Ep'.trace - RCLike.re Ec'.trace ≤ 2 * ε := by
      have htr_le := re_trace_mono_of_le hlem5
      rw [trace_sub, trace_smul, map_sub, RCLike.smul_re] at htr_le; nlinarith
    have hEc'_tr_ge : 1 - (2 * ε + τ + τ₀) ≤ RCLike.re Ec'.trace := by linarith
    have hEc'_tr_pos : 0 < RCLike.re Ec'.trace := by linarith
    have hEc'_tr_le1 : RCLike.re Ec'.trace ≤ 1 := by
      have h1P_nonneg := re_trace_nonneg_of_posSemidef
        (posSemidef_pinch hP₁.one_sub.isHermitian hEc0)
      have htr_1P := re_trace_pinch_one_sub (ρ := Ec) hP₁; linarith
    have hgentle : (Ec - Ec').traceNorm ≤ 2 * Real.sqrt (2 * ε + τ + τ₀) :=
      gentle_measurement_traceNorm_le hEc0 hEc_tr_le1 hP₁ hEc'_tr_ge
    set σp := (RCLike.re Ep'.trace)⁻¹ • Ep'
    set σc := (RCLike.re Ec'.trace)⁻¹ • Ec'
    have hσp : σp.IsDensityMatrix := isDensityMatrix_inv_re_trace_smul hEp'0 hEp'_tr_pos
    have hσc : σc.IsDensityMatrix := isDensityMatrix_inv_re_trace_smul hEc'0 hEc'_tr_pos
    have hσp_sub_Ep' : (σp - Ep').traceNorm ≤ τ + τ₀ := by
      rw [traceNorm_inv_re_trace_smul_sub hEp'0 hEp'_tr_pos hEp'_tr_le1]; linarith
    have hσc_sub_Ec' : (σc - Ec').traceNorm ≤ 2 * ε + τ + τ₀ := by
      rw [traceNorm_inv_re_trace_smul_sub hEc'0 hEc'_tr_pos hEc'_tr_le1]; linarith
    have hσp_sub_σc_loew : σp - σc ≤ (2 * (ε + τ + τ₀)) • Ep' := by
      have hinv_Ep'_le : (RCLike.re Ep'.trace)⁻¹ ≤ 1 + 2 * (τ + τ₀) := by
        have h1z_pos : 0 < 1 - (τ + τ₀) := by linarith
        have h1 := (inv_le_inv₀ hEp'_tr_pos h1z_pos).mpr (by linarith)
        have h2 : (1 - (τ + τ₀))⁻¹ ≤ 1 + 2 * (τ + τ₀) := by
          rw [inv_le_iff_one_le_mul₀' h1z_pos]; nlinarith
        exact h1.trans h2
      have hinv_Ec'_ge1 := (one_le_inv₀ hEc'_tr_pos).mpr hEc'_tr_le1
      have h1 : σp ≤ (1 + 2 * (τ + τ₀)) • Ep' := by
        rw [Matrix.le_iff, ← sub_smul]; exact hEp'0.smul (sub_nonneg.mpr hinv_Ep'_le)
      have h2 : Ec' ≤ σc := by
        rw [Matrix.le_iff, show σc - Ec' = ((RCLike.re Ec'.trace)⁻¹ - 1) • Ec' by
          rw [sub_smul, one_smul]]
        exact hEc'0.smul (sub_nonneg.mpr hinv_Ec'_ge1)
      have hdecomp : (2 * (ε + τ + τ₀)) • Ep' - (σp - σc) =
          ((1 + 2 * (τ + τ₀)) • Ep' - σp) + (σc - Ec') + ((2 * ε) • Ep' - (Ep' - Ec')) := by
        rw [show (2 * (ε + τ + τ₀) : ℝ) = (1 + 2 * (τ + τ₀)) + 2 * ε - 1 by ring,
          sub_smul, add_smul, one_smul]; abel
      rw [Matrix.le_iff, hdecomp]
      exact ((Matrix.le_iff.mp h1).add (Matrix.le_iff.mp h2)).add (Matrix.le_iff.mp hlem5)
    have hσp_sub_σc_tr : (σp - σc).traceNorm ≤ 4 * (ε + τ + τ₀) := by
      have hB_psd : ((2 * (ε + τ + τ₀)) • Ep').PosSemidef := hEp'0.smul (by linarith)
      have hle := traceNorm_sub_le_two_mul_re_trace_of_le hσp hσc hB_psd hσp_sub_σc_loew
      rw [trace_smul, RCLike.smul_re] at hle; nlinarith
    have hEp'_sub_Ec' : (Ep' - Ec').traceNorm ≤ 6 * ε + 6 * τ + 6 * τ₀ := by
      have hsplit : Ep' - Ec' = (σp - σc) + -(σp - Ep') + (σc - Ec') := by abel
      rw [hsplit]
      calc ((σp - σc) + -(σp - Ep') + (σc - Ec')).traceNorm
          ≤ ((σp - σc) + -(σp - Ep')).traceNorm + (σc - Ec').traceNorm := traceNorm_add_le _ _
        _ ≤ ((σp - σc).traceNorm + (-(σp - Ep')).traceNorm) + (σc - Ec').traceNorm :=
            add_le_add (traceNorm_add_le _ _) le_rfl
        _ = (σp - σc).traceNorm + (σp - Ep').traceNorm + (σc - Ec').traceNorm := by
            rw [traceNorm_neg]
        _ ≤ 4 * (ε + τ + τ₀) + (τ + τ₀) + (2 * ε + τ + τ₀) := by linarith
        _ = 6 * ε + 6 * τ + 6 * τ₀ := by ring
    have htri1 := Matrix.traceDist_triangle Ep Ep' Ec
    have htri2 := Matrix.traceDist_triangle Ep' Ec' Ec
    rw [Matrix.traceDist_comm Ec' Ec] at htri2
    have h12 := htri1.trans (add_le_add le_rfl htri2)
    rw [traceDist_eq_half_traceNorm Ep Ep', traceDist_eq_half_traceNorm Ep' Ec',
      traceDist_eq_half_traceNorm Ec Ec'] at h12
    linarith

end Theorem1

end UnderEdgeAssumptions

end Papers.arxiv_2601_12230
