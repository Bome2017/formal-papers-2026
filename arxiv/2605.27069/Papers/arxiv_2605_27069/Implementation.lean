module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick E. Farrell, Michael Neilan,
   Charles Parker, L. Ridgway Scott, "On the convergence of iterated penalty methods for
   structure-preserving discretizations of saddle point problems", arXiv:2605.27069 (v1),
   https://arxiv.org/abs/2605.27069v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_27069.PenaltyWellPosed

/-!
# Stopping Criteria and Basis-Free Implementation of the Iterated Penalty Method

This module formalizes the augmented saddle-point error recurrence, residual-based stopping
criteria, basis-free primal-space reformulation, auxiliary Riesz representation saddle-point
system, and two-tolerance computable iterated penalty procedure for generalized linear
saddle-point problems on real Hilbert spaces `V` and `Q` (without finite-dimensionality).

## Main declarations

- **Augmented equivalence and error recurrence**: `isSaddleSolution_iff_augmented`,
  `isSaddleSolution_iff_penalizedForm_inv`, `D_eq_toDual_symm_of_isSaddleSolution`,
  `augmentedForm_sub_iterPenaltyU_succ`, `sub_iterPenaltyP_succ`,
  `sub_iterPenaltyU_succ_mem_leftAOrth`, `norm_sub_iterPenaltyP_succ_le`,
  `norm_sub_iterPenaltyP_same_succ_le`.
- **Constraint residual and stopping criteria**: `constraintResidual`,
  `constraintResidual_eq_sub_of_isSaddleSolution`, `norm_constraintResidual_le`,
  `constraintResidual_saddle_eq_and_norm_le`, `iterPenalty1_error_le_residual_{gen,A1,A2,A3}`.
- **Basis-free primal-space iteration**: `computablePair`, `computableU`, `computableW`,
  `augmentedForm_computableU_succ`, `eq_computableU_succ_of_augmentedForm`,
  `computableU_eq_iterPenaltyU`, `iterPenaltyP_eq_D_computableW_sub`,
  `iterPenaltyP_zero_G_eq_D_computableW`, `iterPenalty_eq_computable_{gen,A1,A2,A3}`.
- **Auxiliary Riesz system and stopping tolerances**: `rieszInnerForm`,
  `satisfiesA3_rieszInnerForm`, `norm_rieszInnerForm_le`,
  `isInvertible_augmentedForm_rieszInnerForm`, `isSaddleSolution_rieszAux_iff`, `rieszApprox`,
  `approxMultiplier`, `rieszApprox_eq_iterPenaltyP`, `rieszApprox_error_le_norm_D_computableU`,
  `norm_sub_approxMultiplier_le`, `abs_norm_constraintResidual_sub_le`,
  `norm_constraintResidual_lt_add`, `exists_stopping_step_of_tendsto`, `toDual_symm_eq_of_inner`,
  `iterPenaltyP_eq_D_computableW_sub_of_inner`.

## Source correspondence

- `paper-ima.tex` (arXiv:2605.27069v1):
  - `\label{eqn:iter-penalty-2param}`,
    `\label{eqn:proof:p-error-by-e-error}` (lines 1313–1346, 1416–1426, 1728–1760):
    `isSaddleSolution_iff_augmented`, `isSaddleSolution_iff_penalizedForm_inv`,
    `augmentedForm_sub_iterPenaltyU_succ`, `sub_iterPenaltyP_succ`,
    `sub_iterPenaltyU_succ_mem_leftAOrth`, `norm_sub_iterPenaltyP_succ_le`,
    `norm_sub_iterPenaltyP_same_succ_le`.
  - `\label{eqn:iter-penalty-1param-error-by-residual}`, `\label{eqn:residual-stopping-criteria}`
    (Section 4.1, lines 1938–1984): `constraintResidual`, `D_eq_toDual_symm_of_isSaddleSolution`,
    `constraintResidual_eq_sub_of_isSaddleSolution`, `norm_constraintResidual_le`,
    `constraintResidual_saddle_eq_and_norm_le`, `iterPenalty1_error_le_residual_{gen,A1,A2,A3}`.
  - `\label{lem:iter-penalty-u-computable}`, `\label{eqn:iter-penalty-decoupled-computable}`
    (Section 4.2, lines 1985–2086): `computablePair`, `computableU`, `computableW`,
    `augmentedForm_computableU_succ`, `eq_computableU_succ_of_augmentedForm`,
    `computableU_eq_iterPenaltyU`, `iterPenaltyP_eq_D_computableW_sub`,
    `iterPenaltyP_zero_G_eq_D_computableW`, `iterPenalty_eq_computable_{gen,A1,A2,A3}`.
  - `\label{eqn:q-inverse-reisz-by-saddle}`, `\label{alg:iter-penalty-computable}` (Section 4.2,
    lines 2087–2228): `rieszInnerForm`, `satisfiesA3_rieszInnerForm`, `norm_rieszInnerForm_le`,
    `isInvertible_augmentedForm_rieszInnerForm`, `isSaddleSolution_rieszAux_iff`, `rieszApprox`,
    `approxMultiplier`, `rieszApprox_eq_iterPenaltyP`, `rieszApprox_error_le_norm_D_computableU`,
    `norm_sub_approxMultiplier_le`, `abs_norm_constraintResidual_sub_le`,
    `norm_constraintResidual_lt_add`, `exists_stopping_step_of_tendsto`,
    `toDual_symm_eq_of_inner`, `iterPenaltyP_eq_D_computableW_sub_of_inner`.

## Formalization Notes

None.
-/

public section
noncomputable section
open scoped InnerProductSpace

namespace Papers.arxiv_2605_27069

/-! ### 1. Augmented Saddle-Point Equivalence and Two-Parameter Error Recurrence -/

section AugmentedEquivalence
variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]

/-- Equivalence between the unpenalized linear saddle-point problem and the augmented Lagrangian
formulation with parameter `lam : ℝ`. -/
theorem isSaddleSolution_iff_augmented {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} (lam : ℝ)
    {F : StrongDual ℝ V} {G : StrongDual ℝ Q} {uX : V} {pX : Q} :
    IsSaddleSolution a D F G uX pX ↔
      (∀ v : V, augmentedForm a D lam uX v + ⟪D v, pX⟫_ℝ = F v + lam * G (D v)) ∧
        (∀ q : Q, ⟪D uX, q⟫_ℝ = G q) := by
  rw [isSaddleSolution_def]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun v ↦ ?_, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun v ↦ ?_, h2⟩⟩
  · rw [augmentedForm_apply, h2 (D v)]; linarith [h1 v]
  · have hv := h1 v; rw [augmentedForm_apply, h2 (D v)] at hv; linarith

/-- Equivalent augmented saddle-point formulation written via `penalizedForm a D lam⁻¹`. -/
theorem isSaddleSolution_iff_penalizedForm_inv {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} (lam : ℝ)
    {F : StrongDual ℝ V} {G : StrongDual ℝ Q} {uX : V} {pX : Q} :
    IsSaddleSolution a D F G uX pX ↔
      (∀ v : V, penalizedForm a D lam⁻¹ uX v + ⟪D v, pX⟫_ℝ = F v + lam * G (D v)) ∧
        (∀ q : Q, ⟪D uX, q⟫_ℝ = G q) := by
  simp_rw [penalizedForm_inv]; exact isSaddleSolution_iff_augmented lam

/-- For any saddle-point solution `(uX, pX)`, `D uX` equals the Riesz representative of `G`. -/
theorem D_eq_toDual_symm_of_isSaddleSolution {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {F : StrongDual ℝ V} {G : StrongDual ℝ Q} {uX : V} {pX : Q}
    (hsol : IsSaddleSolution a D F G uX pX) :
    D uX = (InnerProductSpace.toDual ℝ Q).symm G := by
  apply (InnerProductSpace.toDual ℝ Q).injective
  rw [LinearIsometryEquiv.apply_symm_apply]; ext q
  exact (isSaddleSolution_def a D F G uX pX ▸ hsol).2 q

/-- Primal error variational identity for the two-parameter iterated penalty method: when
`augmentedForm a D lam` is invertible and `(uX, pX)` solves the saddle-point system,
`augmentedForm a D lam (uX - u^{n+1}) v = -⟪D v, pX - p^n⟫_ℝ`. -/
theorem augmentedForm_sub_iterPenaltyU_succ {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {lam : ℝ}
    {F : StrongDual ℝ V} {G : StrongDual ℝ Q} {uX : V} {pX : Q}
    (hinv : (augmentedForm a D lam).IsInvertible) (hsol : IsSaddleSolution a D F G uX pX)
    (rho : ℝ) (n : ℕ) (v : V) :
    augmentedForm a D lam (uX - iterPenaltyU a D lam rho F G (n + 1)) v =
      -⟪D v, pX - iterPenaltyP a D lam rho F G n⟫_ℝ := by
  have huX := ((isSaddleSolution_iff_augmented lam).mp hsol).1 v
  have hun := augmentedForm_iterPenaltyU_succ (rho := rho) (F := F) (G := G) hinv n v
  rw [map_sub, sub_apply, inner_sub_right]; linarith

/-- Multiplier error recurrence `pX - p^{n+1} = (pX - p^n) + rho • D (uX - u^{n+1})` for any
saddle-point solution `(uX, pX)`. -/
theorem sub_iterPenaltyP_succ {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {F : StrongDual ℝ V} {G : StrongDual ℝ Q} {uX : V} {pX : Q}
    (hsol : IsSaddleSolution a D F G uX pX) (lam rho : ℝ) (n : ℕ) :
    pX - iterPenaltyP a D lam rho F G (n + 1) =
      (pX - iterPenaltyP a D lam rho F G n) +
        rho • D (uX - iterPenaltyU a D lam rho F G (n + 1)) := by
  rw [iterPenaltyP_succ, ← D_eq_toDual_symm_of_isSaddleSolution hsol, map_sub, smul_sub, smul_sub]
  abel

/-- For every `n : ℕ`, the `(n + 1)`-th primal error `uX - u^{n+1}` of the two-parameter iterated
penalty method belongs to `leftAOrth a D`. -/
theorem sub_iterPenaltyU_succ_mem_leftAOrth {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {lam : ℝ}
    {F : StrongDual ℝ V} {G : StrongDual ℝ Q} {uX : V} {pX : Q}
    (hinv : (augmentedForm a D lam).IsInvertible) (hsol : IsSaddleSolution a D F G uX pX)
    (rho : ℝ) (n : ℕ) :
    uX - iterPenaltyU a D lam rho F G (n + 1) ∈ leftAOrth a D := by
  rw [mem_leftAOrth_iff]; intro z hz
  have hid := augmentedForm_sub_iterPenaltyU_succ hinv hsol rho n z
  rw [augmentedForm_apply, mem_kerD_iff.mp hz, inner_zero_right, mul_zero, add_zero,
    inner_zero_left, neg_zero] at hid
  exact hid

end AugmentedEquivalence

section MultiplierErrorRecurrence
variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]

/-- One-step multiplier error bound for the two-parameter iterated penalty method in terms of the
primal error at step `n + 1` and the multiplier error at step `n`. -/
theorem norm_sub_iterPenaltyP_succ_le {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a β lam rho : ℝ} {F : StrongDual ℝ V} {G : StrongDual ℝ Q} {uX : V} {pX : Q}
    (hlam : 0 < lam) (hrho : 0 < rho) (hMa : ‖a‖ ≤ M_a)
    (hβ : (DStar D).SatisfiesInfSupWith β) (hinv : (augmentedForm a D lam).IsInvertible)
    (hsol : IsSaddleSolution a D F G uX pX) (n : ℕ) :
    ‖pX - iterPenaltyP a D lam rho F G (n + 1)‖ ≤
      (rho * M_a / (lam * β)) * ‖uX - iterPenaltyU a D lam rho F G (n + 1)‖ +
        |1 - rho / lam| * ‖pX - iterPenaltyP a D lam rho F G n‖ := by
  let e : V := uX - iterPenaltyU a D lam rho F G (n + 1)
  let rPrev : Q := pX - iterPenaltyP a D lam rho F G n
  let rNext : Q := pX - iterPenaltyP a D lam rho F G (n + 1)
  have hMa_nn : 0 ≤ M_a := (norm_nonneg a).trans hMa
  have hβ_pos : 0 < β := hβ.pos
  obtain ⟨w, hDw, hw_norm⟩ := exists_D_eq_with_norm_le hβ rNext
  have hkey : ⟪rNext, D w⟫_ℝ = -(rho / lam) * a e w + (1 - rho / lam) * ⟪rPrev, D w⟫_ℝ := by
    have hp : rNext = rPrev + rho • D e := sub_iterPenaltyP_succ hsol lam rho n
    have hu : a e w + lam * ⟪D e, D w⟫_ℝ = -⟪rPrev, D w⟫_ℝ := by
      have h1 : augmentedForm a D lam e w = -⟪D w, rPrev⟫_ℝ :=
        augmentedForm_sub_iterPenaltyU_succ hinv hsol rho n w
      rwa [augmentedForm_apply, real_inner_comm rPrev (D w)] at h1
    have hDe : lam * ⟪D e, D w⟫_ℝ = -⟪rPrev, D w⟫_ℝ - a e w := by linarith
    have hinner : ⟪rNext, D w⟫_ℝ = ⟪rPrev, D w⟫_ℝ + rho * ⟪D e, D w⟫_ℝ := by
      rw [hp, inner_add_left, inner_smul_left]; simp only [conj_trivial]
    apply mul_left_cancel₀ hlam.ne'
    calc lam * ⟪rNext, D w⟫_ℝ
        = lam * ⟪rPrev, D w⟫_ℝ + rho * (lam * ⟪D e, D w⟫_ℝ) := by rw [hinner]; ring
      _ = lam * ⟪rPrev, D w⟫_ℝ + rho * (-⟪rPrev, D w⟫_ℝ - a e w) := by rw [hDe]
      _ = lam * (-(rho / lam) * a e w + (1 - rho / lam) * ⟪rPrev, D w⟫_ℝ) := by
          field_simp [hlam.ne']; ring
  have hterm1 : -(rho / lam) * a e w ≤ ((rho * M_a / (lam * β)) * ‖e‖) * ‖rNext‖ := by
    calc -(rho / lam) * a e w ≤ |-(rho / lam) * a e w| := le_abs_self _
      _ = (rho / lam) * |a e w| := by rw [abs_mul, abs_neg, abs_of_pos (div_pos hrho hlam)]
      _ ≤ (rho / lam) * (M_a * ‖e‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_left (abs_apply_le_of_opNorm_le hMa e w) (div_nonneg hrho.le hlam.le)
      _ ≤ (rho / lam) * (M_a * ‖e‖ * (β⁻¹ * ‖rNext‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hw_norm (mul_nonneg hMa_nn (norm_nonneg e)))
            (div_nonneg hrho.le hlam.le)
      _ = ((rho * M_a / (lam * β)) * ‖e‖) * ‖rNext‖ := by field_simp [hlam.ne', hβ_pos.ne']
  have hterm2 : (1 - rho / lam) * ⟪rPrev, D w⟫_ℝ ≤ (|1 - rho / lam| * ‖rPrev‖) * ‖rNext‖ := by
    rw [hDw]
    calc (1 - rho / lam) * ⟪rPrev, rNext⟫_ℝ
        ≤ |(1 - rho / lam) * ⟪rPrev, rNext⟫_ℝ| := le_abs_self _
      _ = |1 - rho / lam| * |⟪rPrev, rNext⟫_ℝ| := abs_mul _ _
      _ ≤ |1 - rho / lam| * (‖rPrev‖ * ‖rNext‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm rPrev rNext) (abs_nonneg _)
      _ = (|1 - rho / lam| * ‖rPrev‖) * ‖rNext‖ := by ring
  have hsq : ‖rNext‖ * ‖rNext‖ ≤
      ((rho * M_a / (lam * β)) * ‖e‖ + |1 - rho / lam| * ‖rPrev‖) * ‖rNext‖ := by
    have hnorm_sq : ‖rNext‖ * ‖rNext‖ = ⟪rNext, D w⟫_ℝ := by
      rw [hDw, real_inner_self_eq_norm_sq, sq]
    rw [hnorm_sq, hkey, add_mul]; exact add_le_add hterm1 hterm2
  rcases (norm_nonneg rNext).eq_or_lt with hr0 | hr_pos
  · rw [← hr0]; positivity
  · exact le_of_mul_le_mul_right hsq hr_pos

/-- Specialization of `norm_sub_iterPenaltyP_succ_le` to `lam = rho` (`0 < rho`):
`‖pX - p^{n+1}‖ ≤ (M_a / β) * ‖uX - u^{n+1}‖`. -/
theorem norm_sub_iterPenaltyP_same_succ_le {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a β rho : ℝ} {F : StrongDual ℝ V} {G : StrongDual ℝ Q} {uX : V} {pX : Q}
    (hrho : 0 < rho) (hMa : ‖a‖ ≤ M_a) (hβ : (DStar D).SatisfiesInfSupWith β)
    (hinv : (augmentedForm a D rho).IsInvertible) (hsol : IsSaddleSolution a D F G uX pX)
    (n : ℕ) :
    ‖pX - iterPenaltyP a D rho rho F G (n + 1)‖ ≤
      (M_a / β) * ‖uX - iterPenaltyU a D rho rho F G (n + 1)‖ := by
  have h := norm_sub_iterPenaltyP_succ_le hrho hrho hMa hβ hinv hsol n
  rwa [mul_div_mul_left M_a β hrho.ne', div_self hrho.ne', sub_self, abs_zero, zero_mul,
    add_zero] at h

end MultiplierErrorRecurrence

/-! ### 2. Constraint Residual and A Posteriori Stopping Criteria -/

section ConstraintResidual
variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]

/-- Constraint residual `D u - R_Q⁻¹ G` in `Q` measuring violation of `⟪D u, q⟫_ℝ = G q`. -/
def constraintResidual (D : V →L[ℝ] Q) (G : StrongDual ℝ Q) (u : V) : Q :=
  D u - (InnerProductSpace.toDual ℝ Q).symm G
/-- Definitional unfolding of `constraintResidual`. -/
lemma constraintResidual_def (D : V →L[ℝ] Q) (G : StrongDual ℝ Q) :
    constraintResidual D G = fun u ↦ D u - (InnerProductSpace.toDual ℝ Q).symm G := by rfl
@[simp, grind =]
lemma constraintResidual_apply (D : V →L[ℝ] Q) (G : StrongDual ℝ Q) (u : V) :
    constraintResidual D G u = D u - (InnerProductSpace.toDual ℝ Q).symm G := by rfl

/-- For any saddle-point solution `(uX, pX)`, the constraint residual at `u` equals `D u - D uX`. -/
theorem constraintResidual_eq_sub_of_isSaddleSolution {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {F : StrongDual ℝ V} {G : StrongDual ℝ Q} {uX : V} {pX : Q}
    (hsol : IsSaddleSolution a D F G uX pX) (u : V) :
    constraintResidual D G u = D u - D uX := by
  rw [constraintResidual_apply, D_eq_toDual_symm_of_isSaddleSolution hsol]

/-- Upper bound `‖constraintResidual D G u‖ ≤ M_D * ‖u - uX‖` whenever `(uX, pX)` solves the
saddle-point problem and `‖D‖ ≤ M_D`. -/
theorem norm_constraintResidual_le {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {M_D : ℝ}
    {F : StrongDual ℝ V} {G : StrongDual ℝ Q} {uX : V} {pX : Q}
    (hsol : IsSaddleSolution a D F G uX pX) (hMD : ‖D‖ ≤ M_D) (u : V) :
    ‖constraintResidual D G u‖ ≤ M_D * ‖u - uX‖ := by
  rw [constraintResidual_eq_sub_of_isSaddleSolution hsol, ← map_sub]
  exact (D.le_opNorm (u - uX)).trans (mul_le_mul_of_nonneg_right hMD (norm_nonneg (u - uX)))

/-- Combined residual identity and continuity upper bound for any saddle-point solution `(uX, pX)`
under `‖D‖ ≤ M_D`. -/
theorem constraintResidual_saddle_eq_and_norm_le {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {M_D : ℝ}
    {F : StrongDual ℝ V} {G : StrongDual ℝ Q} {uX : V} {pX : Q}
    (hsol : IsSaddleSolution a D F G uX pX) (hMD : ‖D‖ ≤ M_D) (u : V) :
    D uX = (InnerProductSpace.toDual ℝ Q).symm G ∧ constraintResidual D G u = D u - D uX ∧
      ‖constraintResidual D G u‖ ≤ M_D * ‖u - uX‖ :=
  ⟨D_eq_toDual_symm_of_isSaddleSolution hsol, constraintResidual_eq_sub_of_isSaddleSolution hsol u,
    norm_constraintResidual_le hsol hMD u⟩

end ConstraintResidual

section ResidualErrorBounds
variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]

private lemma iterPenalty1_error_le_residual_aux {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a β Υ rho : ℝ} {F : StrongDual ℝ V} {G : StrongDual ℝ Q} {uX : V} {pX : Q}
    (hrho : 0 < rho) (hMa : ‖a‖ ≤ M_a) (hβ : (DStar D).SatisfiesInfSupWith β)
    (hinv : (augmentedForm a D rho).IsInvertible)
    (horth : ∀ zt ∈ leftAOrth a D, ‖zt‖ ≤ (Υ / β) * ‖D zt‖)
    (hsol : IsSaddleSolution a D F G uX pX) {n : ℕ} (hn : 1 ≤ n) :
    ‖iterPenaltyU a D rho rho F G n - uX‖ ≤
        (Υ / β) * ‖constraintResidual D G (iterPenaltyU a D rho rho F G n)‖ ∧
      ‖iterPenaltyP a D rho rho F G n - pX‖ ≤
        (M_a * Υ / β ^ 2) * ‖constraintResidual D G (iterPenaltyU a D rho rho F G n)‖ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hmem := sub_iterPenaltyU_succ_mem_leftAOrth hinv hsol rho k
  have hD_eq : ‖D (uX - iterPenaltyU a D rho rho F G (k + 1))‖ =
      ‖constraintResidual D G (iterPenaltyU a D rho rho F G (k + 1))‖ := by
    rw [constraintResidual_eq_sub_of_isSaddleSolution hsol, map_sub, norm_sub_rev]
  have hu_le : ‖iterPenaltyU a D rho rho F G (k + 1) - uX‖ ≤
      (Υ / β) * ‖constraintResidual D G (iterPenaltyU a D rho rho F G (k + 1))‖ := by
    rw [norm_sub_rev, ← hD_eq]; exact horth _ hmem
  have hMa_nn : 0 ≤ M_a := (norm_nonneg a).trans hMa
  refine ⟨hu_le, ?_⟩
  calc ‖iterPenaltyP a D rho rho F G (k + 1) - pX‖
      = ‖pX - iterPenaltyP a D rho rho F G (k + 1)‖ := norm_sub_rev _ _
    _ ≤ (M_a / β) * ‖uX - iterPenaltyU a D rho rho F G (k + 1)‖ :=
        norm_sub_iterPenaltyP_same_succ_le hrho hMa hβ hinv hsol k
    _ = (M_a / β) * ‖iterPenaltyU a D rho rho F G (k + 1) - uX‖ := by rw [norm_sub_rev]
    _ ≤ (M_a / β) * ((Υ / β) * ‖constraintResidual D G (iterPenaltyU a D rho rho F G (k + 1))‖) :=
        mul_le_mul_of_nonneg_left hu_le (div_nonneg hMa_nn hβ.pos.le)
    _ = (M_a * Υ / β ^ 2) * ‖constraintResidual D G (iterPenaltyU a D rho rho F G (k + 1))‖ := by
        ring

/-- Residual-based primal and multiplier error bounds for the one-parameter iterated penalty method
in the general well-posed regime (`1 / eps0Gen M_a α β < rho`, `1 ≤ n`). -/
theorem iterPenalty1_error_le_residual_gen {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a α β rho : ℝ} {F : StrongDual ℝ V} {G : StrongDual ℝ Q} {uX : V} {pX : Q}
    (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hwp : IsSaddleWellPosed a D α β)
    (hrho : 1 / eps0Gen M_a α β < rho) (hsol : IsSaddleSolution a D F G uX pX)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖iterPenaltyU a D rho rho F G n - uX‖ ≤
        (upsilonGen M_a α / β) * ‖constraintResidual D G (iterPenaltyU a D rho rho F G n)‖ ∧
      ‖iterPenaltyP a D rho rho F G n - pX‖ ≤ (M_a * upsilonGen M_a α / β ^ 2) *
        ‖constraintResidual D G (iterPenaltyU a D rho rho F G n)‖ :=
  iterPenalty1_error_le_residual_aux
    ((one_div_pos.mpr (eps0Gen_pos hMa_pos hwp.alpha_pos hwp.beta_pos)).trans hrho)
    hMa hwp.DStar_infSup (isInvertible_augmentedForm_gen hMa_pos hMa hwp hrho)
    (fun _ hzt ↦ norm_leftAOrth_le_norm_D_gen hMa hwp hzt) hsol hn

/-- Residual-based primal and multiplier error bounds under `(A1)` (`0 < rho`, `1 ≤ n`). -/
theorem iterPenalty1_error_le_residual_A1 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a αt β rho : ℝ} {F : StrongDual ℝ V} {G : StrongDual ℝ Q} {uX : V} {pX : Q}
    (hMa : ‖a‖ ≤ M_a) (hA1 : SatisfiesA1 a D αt) (hβ : (DStar D).SatisfiesInfSupWith β)
    (hrho : 0 < rho) (hsol : IsSaddleSolution a D F G uX pX) {n : ℕ} (hn : 1 ≤ n) :
    ‖iterPenaltyU a D rho rho F G n - uX‖ ≤
        (upsilonA1 M_a αt / β) * ‖constraintResidual D G (iterPenaltyU a D rho rho F G n)‖ ∧
      ‖iterPenaltyP a D rho rho F G n - pX‖ ≤ (M_a * upsilonA1 M_a αt / β ^ 2) *
        ‖constraintResidual D G (iterPenaltyU a D rho rho F G n)‖ :=
  iterPenalty1_error_le_residual_aux hrho hMa hβ
    (isInvertible_augmentedForm_A1 (by positivity : 0 < ‖a‖ + 1) (by linarith) hA1 hβ hrho)
    (fun _ hzt ↦ norm_leftAOrth_le_norm_D_A1 hMa hA1 hβ hzt) hsol hn

/-- Residual-based primal and multiplier error bounds under `(A2)` (`0 < rho`, `1 ≤ n`). -/
theorem iterPenalty1_error_le_residual_A2 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a αt β rho : ℝ} {F : StrongDual ℝ V} {G : StrongDual ℝ Q} {uX : V} {pX : Q}
    (hMa : ‖a‖ ≤ M_a) (hA2 : SatisfiesA2 a αt) (hβ : (DStar D).SatisfiesInfSupWith β)
    (hrho : 0 < rho) (hsol : IsSaddleSolution a D F G uX pX) {n : ℕ} (hn : 1 ≤ n) :
    ‖iterPenaltyU a D rho rho F G n - uX‖ ≤
        (upsilonA2 M_a αt / β) * ‖constraintResidual D G (iterPenaltyU a D rho rho F G n)‖ ∧
      ‖iterPenaltyP a D rho rho F G n - pX‖ ≤ (M_a * upsilonA2 M_a αt / β ^ 2) *
        ‖constraintResidual D G (iterPenaltyU a D rho rho F G n)‖ :=
  iterPenalty1_error_le_residual_aux hrho hMa hβ
    (isInvertible_augmentedForm_A2 (by positivity : 0 < ‖a‖ + 1) (by linarith) hA2 hβ hrho)
    (fun _ hzt ↦ norm_leftAOrth_le_norm_D_A2 hMa hA2 hβ hzt) hsol hn

/-- Residual-based primal and multiplier error bounds under `(A3)` (`0 < rho`, `1 ≤ n`). -/
theorem iterPenalty1_error_le_residual_A3 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a αt β rho : ℝ} {F : StrongDual ℝ V} {G : StrongDual ℝ Q} {uX : V} {pX : Q}
    (hMa : ‖a‖ ≤ M_a) (hA3 : SatisfiesA3 a αt) (hβ : (DStar D).SatisfiesInfSupWith β)
    (hrho : 0 < rho) (hsol : IsSaddleSolution a D F G uX pX) {n : ℕ} (hn : 1 ≤ n) :
    ‖iterPenaltyU a D rho rho F G n - uX‖ ≤
        (upsilonA3 M_a αt / β) * ‖constraintResidual D G (iterPenaltyU a D rho rho F G n)‖ ∧
      ‖iterPenaltyP a D rho rho F G n - pX‖ ≤ (M_a * upsilonA3 M_a αt / β ^ 2) *
        ‖constraintResidual D G (iterPenaltyU a D rho rho F G n)‖ :=
  iterPenalty1_error_le_residual_aux hrho hMa hβ
    (isInvertible_augmentedForm_A3 (by positivity : 0 < ‖a‖ + 1) (by linarith) hA3 hβ hrho)
    (fun _ hzt ↦ norm_leftAOrth_le_norm_D_A3 hMa hA3 hβ hzt) hsol hn

end ResidualErrorBounds

/-! ### 3. Basis-Free Primal-Space Implementation -/

section BasisFreeIteration
variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]

/-- Basis-free primal-space sequence `(uBar^n, w^n)` in `V × V` with initial state `(0, 0)`,
requiring only evaluations in `V` and inner products of `D`-images in `Q`. -/
def computablePair (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q) (rho : ℝ)
    (F : StrongDual ℝ V) (G : StrongDual ℝ Q) : ℕ → V × V
  | 0 => (0, 0)
  | n + 1 =>
    let wPrev := (computablePair a D rho F G n).2
    let uBar := (augmentedForm a D rho).inverse
      (F - DStar D (D wPrev) + (((n + 1 : ℕ) : ℝ) * rho) • (G.comp D))
    (uBar, wPrev + rho • uBar)

section ExplicitComputable
variable (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q) (rho : ℝ)
  (F : StrongDual ℝ V) (G : StrongDual ℝ Q)
/-- Primal iterate `uBar^n` of the basis-free iterated penalty algorithm in `V`. -/
def computableU (n : ℕ) : V := (computablePair a D rho F G n).1
/-- Cumulative primal auxiliary iterate `w^n` in `V` of the basis-free algorithm. -/
def computableW (n : ℕ) : V := (computablePair a D rho F G n).2
/-- Initial-step unfolding of `computablePair`. -/
lemma computablePair_zero_def : computablePair a D rho F G 0 = (0, 0) := by rfl
/-- Successor-step unfolding of `computablePair`. -/
lemma computablePair_succ_def (n : ℕ) : computablePair a D rho F G (n + 1) =
    (let wPrev := (computablePair a D rho F G n).2
     let uBar := (augmentedForm a D rho).inverse
       (F - DStar D (D wPrev) + (((n + 1 : ℕ) : ℝ) * rho) • (G.comp D))
     (uBar, wPrev + rho • uBar)) := by rfl
/-- Definitional unfolding of `computableU`. -/
lemma computableU_def (n : ℕ) : computableU a D rho F G n = (computablePair a D rho F G n).1 := by
  rfl
/-- Definitional unfolding of `computableW`. -/
lemma computableW_def (n : ℕ) : computableW a D rho F G n = (computablePair a D rho F G n).2 := by
  rfl
end ExplicitComputable

variable {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {rho : ℝ}
  {F : StrongDual ℝ V} {G : StrongDual ℝ Q}
@[simp] lemma computableU_zero : computableU a D rho F G 0 = 0 := by rfl
@[simp] lemma computableW_zero : computableW a D rho F G 0 = 0 := by rfl
@[simp] lemma computableU_succ (n : ℕ) : computableU a D rho F G (n + 1) =
    (augmentedForm a D rho).inverse (F - DStar D (D (computableW a D rho F G n)) +
      (((n + 1 : ℕ) : ℝ) * rho) • (G.comp D)) := by rfl
@[simp] lemma computableW_succ (n : ℕ) : computableW a D rho F G (n + 1) =
    computableW a D rho F G n + rho • computableU a D rho F G (n + 1) := by rfl

/-- Variational characterization of `computableU` at step `n + 1`. -/
theorem augmentedForm_computableU_succ (hinv : (augmentedForm a D rho).IsInvertible) (n : ℕ)
    (v : V) : augmentedForm a D rho (computableU a D rho F G (n + 1)) v =
      F v - ⟪D v, D (computableW a D rho F G n)⟫_ℝ + ((n + 1 : ℕ) : ℝ) * rho * G (D v) := by
  rw [computableU_succ, hinv.self_apply_inverse]
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
    DStar_apply]

/-- Uniqueness characterization of `computableU` at step `n + 1`. -/
theorem eq_computableU_succ_of_augmentedForm (hinv : (augmentedForm a D rho).IsInvertible)
    {n : ℕ} {u : V} (hu : ∀ v : V, augmentedForm a D rho u v =
      F v - ⟪D v, D (computableW a D rho F G n)⟫_ℝ + ((n + 1 : ℕ) : ℝ) * rho * G (D v)) :
    u = computableU a D rho F G (n + 1) :=
  hinv.injective <| ContinuousLinearMap.ext fun v ↦
    (hu v).trans (augmentedForm_computableU_succ hinv n v).symm

private lemma computable_eq_iterPenalty_aux (hinv : (augmentedForm a D rho).IsInvertible) (n : ℕ) :
    computableU a D rho F G n = iterPenaltyU a D rho rho F G n ∧ iterPenaltyP a D rho rho F G n =
      D (computableW a D rho F G n) - ((n : ℝ) * rho) • (InnerProductSpace.toDual ℝ Q).symm G := by
  induction n with
  | zero => simp
  | succ n ih =>
    let rG : Q := (InnerProductSpace.toDual ℝ Q).symm G
    have hrG (q : Q) : ⟪q, rG⟫_ℝ = G q := real_inner_comm rG q ▸ InnerProductSpace.toDual_symm_apply
    have hDw : D (computableW a D rho F G n) =
        iterPenaltyP a D rho rho F G n + ((n : ℝ) * rho) • rG := eq_add_of_sub_eq ih.2.symm
    have hu_eq : computableU a D rho F G (n + 1) = iterPenaltyU a D rho rho F G (n + 1) :=
      eq_iterPenaltyU_succ_of_augmentedForm hinv fun v ↦ by
        rw [augmentedForm_computableU_succ hinv n v, hDw, inner_add_right, inner_smul_right,
          hrG (D v), Nat.cast_add, Nat.cast_one]; ring
    refine ⟨hu_eq, ?_⟩
    rw [iterPenaltyP_succ, computableW_succ, map_add, map_smul, ← hu_eq, ih.2, smul_sub,
      Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_smul]; abel

/-- Equivalence of `computableU` and `iterPenaltyU` when `augmentedForm a D rho` is invertible. -/
theorem computableU_eq_iterPenaltyU (hinv : (augmentedForm a D rho).IsInvertible) (n : ℕ) :
    computableU a D rho F G n = iterPenaltyU a D rho rho F G n :=
  (computable_eq_iterPenalty_aux hinv n).1

/-- Recovery of `iterPenaltyP` from `D (computableW)` and the Riesz representative of `G`. -/
theorem iterPenaltyP_eq_D_computableW_sub (hinv : (augmentedForm a D rho).IsInvertible) (n : ℕ) :
    iterPenaltyP a D rho rho F G n =
      D (computableW a D rho F G n) - ((n : ℝ) * rho) • (InnerProductSpace.toDual ℝ Q).symm G :=
  (computable_eq_iterPenalty_aux hinv n).2

/-- When `G = 0`, `iterPenaltyP` coincides directly with `D (computableW)`. -/
theorem iterPenaltyP_zero_G_eq_D_computableW (hinv : (augmentedForm a D rho).IsInvertible)
    (n : ℕ) : iterPenaltyP a D rho rho F 0 n = D (computableW a D rho F 0 n) := by
  simpa using iterPenaltyP_eq_D_computableW_sub (F := F) (G := 0) hinv n

end BasisFreeIteration

section BasisFreeRegimes
variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]

/-- Basis-free primal and multiplier identities in the general regime (`1 / eps0Gen < rho`). -/
theorem iterPenalty_eq_computable_gen {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {M_a α β rho : ℝ} (hMa_pos : 0 < M_a) (hMa : ‖a‖ ≤ M_a) (hwp : IsSaddleWellPosed a D α β)
    (hrho : 1 / eps0Gen M_a α β < rho) (F : StrongDual ℝ V) (G : StrongDual ℝ Q) (n : ℕ) :
    iterPenaltyU a D rho rho F G n = computableU a D rho F G n ∧
      iterPenaltyP a D rho rho F G n =
        D (computableW a D rho F G n) - ((n : ℝ) * rho) • (InnerProductSpace.toDual ℝ Q).symm G :=
  let hinv := isInvertible_augmentedForm_gen hMa_pos hMa hwp hrho
  ⟨(computableU_eq_iterPenaltyU hinv n).symm, iterPenaltyP_eq_D_computableW_sub hinv n⟩

/-- Basis-free primal and multiplier identities under `(A1)` (`0 < rho`). -/
theorem iterPenalty_eq_computable_A1 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {αt β rho : ℝ} (hA1 : SatisfiesA1 a D αt) (hβ : (DStar D).SatisfiesInfSupWith β)
    (hrho : 0 < rho) (F : StrongDual ℝ V) (G : StrongDual ℝ Q) (n : ℕ) :
    iterPenaltyU a D rho rho F G n = computableU a D rho F G n ∧
      iterPenaltyP a D rho rho F G n =
        D (computableW a D rho F G n) - ((n : ℝ) * rho) • (InnerProductSpace.toDual ℝ Q).symm G :=
  let hinv := isInvertible_augmentedForm_A1 (by positivity : 0 < ‖a‖ + 1) (by linarith) hA1 hβ hrho
  ⟨(computableU_eq_iterPenaltyU hinv n).symm, iterPenaltyP_eq_D_computableW_sub hinv n⟩

/-- Basis-free primal and multiplier identities under `(A2)` (`0 < rho`). -/
theorem iterPenalty_eq_computable_A2 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {αt β rho : ℝ} (hA2 : SatisfiesA2 a αt) (hβ : (DStar D).SatisfiesInfSupWith β)
    (hrho : 0 < rho) (F : StrongDual ℝ V) (G : StrongDual ℝ Q) (n : ℕ) :
    iterPenaltyU a D rho rho F G n = computableU a D rho F G n ∧
      iterPenaltyP a D rho rho F G n =
        D (computableW a D rho F G n) - ((n : ℝ) * rho) • (InnerProductSpace.toDual ℝ Q).symm G :=
  let hinv := isInvertible_augmentedForm_A2 (by positivity : 0 < ‖a‖ + 1) (by linarith) hA2 hβ hrho
  ⟨(computableU_eq_iterPenaltyU hinv n).symm, iterPenaltyP_eq_D_computableW_sub hinv n⟩

/-- Basis-free primal and multiplier identities under `(A3)` (`0 < rho`). -/
theorem iterPenalty_eq_computable_A3 {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {αt β rho : ℝ} (hA3 : SatisfiesA3 a αt) (hβ : (DStar D).SatisfiesInfSupWith β)
    (hrho : 0 < rho) (F : StrongDual ℝ V) (G : StrongDual ℝ Q) (n : ℕ) :
    iterPenaltyU a D rho rho F G n = computableU a D rho F G n ∧
      iterPenaltyP a D rho rho F G n =
        D (computableW a D rho F G n) - ((n : ℝ) * rho) • (InnerProductSpace.toDual ℝ Q).symm G :=
  let hinv := isInvertible_augmentedForm_A3 (by positivity : 0 < ‖a‖ + 1) (by linarith) hA3 hβ hrho
  ⟨(computableU_eq_iterPenaltyU hinv n).symm, iterPenaltyP_eq_D_computableW_sub hinv n⟩

end BasisFreeRegimes

/-! ### 4. Auxiliary Riesz System, Computable Multiplier, and Stopping Tolerances -/

section RieszInnerForm
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Continuous bilinear form `(u, v) ↦ ⟪u, v⟫_ℝ` on a real Hilbert space `V` induced by the Riesz
isometry `InnerProductSpace.toDual ℝ V`. -/
def rieszInnerForm : V →L[ℝ] V →L[ℝ] ℝ :=
  (InnerProductSpace.toDual ℝ V).toContinuousLinearEquiv.toContinuousLinearMap
/-- Definitional unfolding of `rieszInnerForm`. -/
lemma rieszInnerForm_def : rieszInnerForm (V := V) =
    (InnerProductSpace.toDual ℝ V).toContinuousLinearEquiv.toContinuousLinearMap := by rfl
@[simp, grind =]
lemma rieszInnerForm_apply (u v : V) : rieszInnerForm u v = ⟪u, v⟫_ℝ := by rfl

/-- The inner-product bilinear form `rieszInnerForm` satisfies `(A3)` with constant `1`. -/
theorem satisfiesA3_rieszInnerForm : SatisfiesA3 (rieszInnerForm (V := V)) 1 := by
  rw [satisfiesA3_def, isSymmForm_def, satisfiesA2_def]
  refine ⟨fun u v ↦ by simp [real_inner_comm], zero_lt_one, fun u ↦ ?_⟩
  rw [rieszInnerForm_apply, real_inner_self_eq_norm_sq, one_mul]

/-- The operator norm of `rieszInnerForm` on `V` is bounded above by `1`. -/
theorem norm_rieszInnerForm_le : ‖rieszInnerForm (V := V)‖ ≤ 1 := by
  refine rieszInnerForm.opNorm_le_bound zero_le_one fun u ↦ ?_
  rw [one_mul]; exact ((InnerProductSpace.toDual ℝ V).norm_map u).le

end RieszInnerForm

section RieszAuxiliarySystem
variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]

/-- For every bounded operator `D : V →L[ℝ] Q` and `0 ≤ rho`, `augmentedForm rieszInnerForm D rho`
is coercive with constant `1` on `V` and hence invertible. -/
theorem isInvertible_augmentedForm_rieszInnerForm (D : V →L[ℝ] Q) {rho : ℝ} (hrho : 0 ≤ rho) :
    (augmentedForm rieszInnerForm D rho).IsInvertible := by
  let B := augmentedForm rieszInnerForm D rho
  have hcoer (u : V) : ‖u‖ ^ 2 ≤ B u u := by
    change ‖u‖ ^ 2 ≤ augmentedForm rieszInnerForm D rho u u
    rw [augmentedForm_apply, rieszInnerForm_apply, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
    nlinarith [mul_nonneg hrho (sq_nonneg ‖D u‖)]
  rw [ContinuousLinearMap.isInvertible_iff_infSup_and_isAdjointNondegenerate]
  refine ⟨⟨1, ContinuousLinearMap.satisfiesInfSupWith_iff.mpr ⟨zero_lt_one, fun u ↦ ?_⟩⟩,
    ContinuousLinearMap.isAdjointNondegenerate_iff.mpr fun v hv ↦ ?_⟩
  · rcases (norm_nonneg u).eq_or_lt with hu0 | hu_pos
    · rw [← hu0, mul_zero]; exact norm_nonneg _
    · have h1 : ‖u‖ * ‖u‖ ≤ ‖B u‖ * ‖u‖ := by
        calc ‖u‖ * ‖u‖ = ‖u‖ ^ 2 := (sq ‖u‖).symm
          _ ≤ B u u := hcoer u
          _ ≤ |B u u| := le_abs_self _
          _ = ‖B u u‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖B u‖ * ‖u‖ := (B u).le_opNorm u
      simpa only [one_mul] using le_of_mul_le_mul_right h1 hu_pos
  · have hsq : ‖v‖ ^ 2 ≤ 0 := (hcoer v).trans_eq (hv v)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg ‖v‖)))

/-- Characterization of the auxiliary Riesz saddle-point problem under
`(DStar D).SatisfiesInfSupWith β`: `(ζ, g)` solves `IsSaddleSolution rieszInnerForm D (G.comp D) 0`
if and only if `ζ = 0` and `g = (InnerProductSpace.toDual ℝ Q).symm G`. -/
theorem isSaddleSolution_rieszAux_iff {D : V →L[ℝ] Q} {β : ℝ}
    (hβ : (DStar D).SatisfiesInfSupWith β) (G : StrongDual ℝ Q) (ζ : V) (g : Q) :
    IsSaddleSolution rieszInnerForm D (G.comp D) 0 ζ g ↔
      ζ = 0 ∧ g = (InnerProductSpace.toDual ℝ Q).symm G := by
  let rG : Q := (InnerProductSpace.toDual ℝ Q).symm G
  have hrG (q : Q) : ⟪q, rG⟫_ℝ = G q := by
    rw [real_inner_comm]; exact InnerProductSpace.toDual_symm_apply
  rw [isSaddleSolution_def]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨hζ, hg⟩ ↦ ?_⟩
  · have hDζ : D ζ = 0 := by simpa using h2 (D ζ)
    have hζ0 : ζ = 0 := by
      have htest := h1 ζ
      simp only [rieszInnerForm_apply, ContinuousLinearMap.comp_apply, hDζ, inner_zero_left,
        add_zero, map_zero] at htest
      exact inner_self_eq_zero.mp htest
    have hdiff : DStar D (g - rG) = 0 := by
      ext v; have hv := h1 v
      rw [hζ0, rieszInnerForm_apply, inner_zero_left, zero_add, ContinuousLinearMap.comp_apply,
        ← hrG (D v)] at hv
      rw [map_sub, sub_apply, DStar_apply, DStar_apply, zero_apply]; linarith
    exact ⟨hζ0, sub_eq_zero.mp (hβ.injective (hdiff.trans (map_zero (DStar D)).symm))⟩
  · subst hζ; subst hg
    refine ⟨fun v ↦ ?_, fun q ↦ by simp⟩
    rw [rieszInnerForm_apply, inner_zero_left, zero_add, ContinuousLinearMap.comp_apply, hrG (D v)]

/-- Basis-free `m`-step iterated penalty approximation `g_{X, rho}^m = D y_{X, rho}^m` to the Riesz
representative `(InnerProductSpace.toDual ℝ Q).symm G`. -/
def rieszApprox (D : V →L[ℝ] Q) (rho : ℝ) (G : StrongDual ℝ Q) (m : ℕ) : Q :=
  D (computableW rieszInnerForm D rho (G.comp D) 0 m)
/-- Definitional unfolding of `rieszApprox`. -/
lemma rieszApprox_def (D : V →L[ℝ] Q) (rho : ℝ) (G : StrongDual ℝ Q) (m : ℕ) :
    rieszApprox D rho G m = D (computableW rieszInnerForm D rho (G.comp D) 0 m) := by rfl
@[simp] lemma rieszApprox_zero (D : V →L[ℝ] Q) (rho : ℝ) (G : StrongDual ℝ Q) :
    rieszApprox D rho G 0 = 0 := by simp [rieszApprox_def]

/-- Two-stage computable multiplier approximation `D w^n - (n * rho) • g^m` obtained by replacing
`R_Q⁻¹ G` with `rieszApprox D rho G m`. -/
def approxMultiplier (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q) (rho : ℝ)
    (F : StrongDual ℝ V) (G : StrongDual ℝ Q) (n m : ℕ) : Q :=
  D (computableW a D rho F G n) - ((n : ℝ) * rho) • rieszApprox D rho G m
/-- Definitional unfolding of `approxMultiplier`. -/
lemma approxMultiplier_def (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q) (rho : ℝ)
    (F : StrongDual ℝ V) (G : StrongDual ℝ Q) (n m : ℕ) :
    approxMultiplier a D rho F G n m =
      D (computableW a D rho F G n) - ((n : ℝ) * rho) • rieszApprox D rho G m := by rfl
@[simp] lemma approxMultiplier_zero_left (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q) (rho : ℝ)
    (F : StrongDual ℝ V) (G : StrongDual ℝ Q) (m : ℕ) :
    approxMultiplier a D rho F G 0 m = 0 := by simp [approxMultiplier_def]

/-- For `0 < rho`, `rieszApprox D rho G m` coincides with the `m`-th multiplier iterate
`iterPenaltyP` of the one-parameter iterated penalty method on the auxiliary Riesz system. -/
theorem rieszApprox_eq_iterPenaltyP (D : V →L[ℝ] Q) {rho : ℝ} (hrho : 0 < rho)
    (G : StrongDual ℝ Q) (m : ℕ) :
    rieszApprox D rho G m = iterPenaltyP rieszInnerForm D rho rho (G.comp D) 0 m := by
  rw [rieszApprox_def]
  exact (iterPenaltyP_zero_G_eq_D_computableW
    (isInvertible_augmentedForm_rieszInnerForm D hrho.le) m).symm

/-- A posteriori error bound for `rieszApprox D rho G m` (`1 ≤ m`, `0 < rho`) in terms of the
computable auxiliary primal constraint norm
`‖D (computableU rieszInnerForm D rho (G.comp D) 0 m)‖`. -/
theorem rieszApprox_error_le_norm_D_computableU {D : V →L[ℝ] Q} {β rho : ℝ}
    (hβ : (DStar D).SatisfiesInfSupWith β) (hrho : 0 < rho) (G : StrongDual ℝ Q)
    {m : ℕ} (hm : 1 ≤ m) :
    ‖rieszApprox D rho G m - (InnerProductSpace.toDual ℝ Q).symm G‖ ≤
      (1 / β ^ 2) * ‖D (computableU rieszInnerForm D rho (G.comp D) 0 m)‖ := by
  have hsol : IsSaddleSolution rieszInnerForm D (G.comp D) 0 0
      ((InnerProductSpace.toDual ℝ Q).symm G) :=
    (isSaddleSolution_rieszAux_iff hβ G 0 ((InnerProductSpace.toDual ℝ Q).symm G)).mpr ⟨rfl, rfl⟩
  have herr := (iterPenalty1_error_le_residual_A3 norm_rieszInnerForm_le
    satisfiesA3_rieszInnerForm hβ hrho hsol hm).2
  have hinv := isInvertible_augmentedForm_rieszInnerForm D hrho.le
  rw [rieszApprox_eq_iterPenaltyP D hrho G m]
  simpa [upsilonA3_def, ← computableU_eq_iterPenaltyU hinv m] using herr

/-- Combined multiplier error bound decomposing `‖pX - approxMultiplier a D rho F G n m‖` into the
exact `n`-step multiplier error and `(n * rho)` times the `m`-step Riesz approximation error. -/
theorem norm_sub_approxMultiplier_le {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q} {rho : ℝ}
    (hrho : 0 < rho) (hinv : (augmentedForm a D rho).IsInvertible)
    (F : StrongDual ℝ V) (G : StrongDual ℝ Q) (pX : Q) (n m : ℕ) :
    ‖pX - approxMultiplier a D rho F G n m‖ ≤
      ‖pX - iterPenaltyP a D rho rho F G n‖ +
        (n : ℝ) * rho * ‖(InnerProductSpace.toDual ℝ Q).symm G - rieszApprox D rho G m‖ := by
  have hsplit : pX - approxMultiplier a D rho F G n m =
      (pX - iterPenaltyP a D rho rho F G n) -
        ((n : ℝ) * rho) • ((InnerProductSpace.toDual ℝ Q).symm G - rieszApprox D rho G m) := by
    rw [approxMultiplier_def, iterPenaltyP_eq_D_computableW_sub hinv n, smul_sub]; abel
  calc ‖pX - approxMultiplier a D rho F G n m‖
      ≤ ‖pX - iterPenaltyP a D rho rho F G n‖ +
          ‖((n : ℝ) * rho) • ((InnerProductSpace.toDual ℝ Q).symm G - rieszApprox D rho G m)‖ := by
        rw [hsplit]; exact norm_sub_le _ _
    _ = ‖pX - iterPenaltyP a D rho rho F G n‖ +
          (n : ℝ) * rho * ‖(InnerProductSpace.toDual ℝ Q).symm G - rieszApprox D rho G m‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) hrho.le)]

end RieszAuxiliarySystem

section StoppingTolerancesAndDirectG
variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]

/-- Reverse triangle inequality lower-bounding `‖D u - gm‖` by
`|‖constraintResidual D G u‖ - ‖gm - R_Q⁻¹ G‖|`. -/
theorem abs_norm_constraintResidual_sub_le (D : V →L[ℝ] Q) (G : StrongDual ℝ Q) (u : V) (gm : Q) :
    |‖constraintResidual D G u‖ - ‖gm - (InnerProductSpace.toDual ℝ Q).symm G‖| ≤
      ‖D u - gm‖ := by
  rw [constraintResidual_apply]
  have hsub : (D u - (InnerProductSpace.toDual ℝ Q).symm G) -
      (gm - (InnerProductSpace.toDual ℝ Q).symm G) = D u - gm := sub_sub_sub_cancel_right _ _ _
  exact hsub ▸ abs_norm_sub_norm_le _ _

/-- Accuracy transfer: if `‖D u - gm‖ < tol2` and `‖gm - R_Q⁻¹ G‖ < tol1`, then
`‖constraintResidual D G u‖ < tol1 + tol2`. -/
theorem norm_constraintResidual_lt_add {D : V →L[ℝ] Q} {G : StrongDual ℝ Q} {u : V} {gm : Q}
    {tol1 tol2 : ℝ} (hgm : ‖gm - (InnerProductSpace.toDual ℝ Q).symm G‖ < tol1)
    (hu : ‖D u - gm‖ < tol2) :
    ‖constraintResidual D G u‖ < tol1 + tol2 := by
  have hsplit : constraintResidual D G u =
      (gm - (InnerProductSpace.toDual ℝ Q).symm G) + (D u - gm) := by
    rw [constraintResidual_apply]; abel
  calc ‖constraintResidual D G u‖
      ≤ ‖gm - (InnerProductSpace.toDual ℝ Q).symm G‖ + ‖D u - gm‖ := by
        rw [hsplit]; exact norm_add_le _ _
    _ < tol1 + tol2 := add_lt_add hgm hu

/-- Finite-iteration termination of the approximate stopping test: whenever
`‖constraintResidual D G (u n)‖ → 0` as `n → ∞` and `‖gm - R_Q⁻¹ G‖ ≤ tol1` with `tol1 < tol2`,
there exists `n ≥ 1` with `‖D (u n) - gm‖ < tol2`. -/
theorem exists_stopping_step_of_tendsto {D : V →L[ℝ] Q} {G : StrongDual ℝ Q} {u : ℕ → V} {gm : Q}
    {tol1 tol2 : ℝ}
    (htend : Filter.Tendsto (fun n : ℕ ↦ ‖constraintResidual D G (u n)‖) Filter.atTop (nhds 0))
    (hgm : ‖gm - (InnerProductSpace.toDual ℝ Q).symm G‖ ≤ tol1) (htol : tol1 < tol2) :
    ∃ n ≥ 1, ‖D (u n) - gm‖ < tol2 := by
  have hmem : Set.Iio (tol2 - tol1) ∈ nhds (0 : ℝ) := Iio_mem_nhds (sub_pos.mpr htol)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually hmem)
  refine ⟨max N 1, le_max_right N 1, ?_⟩
  have hres : ‖constraintResidual D G (u (max N 1))‖ < tol2 - tol1 :=
    hN (max N 1) (le_max_left N 1)
  have hsplit : D (u (max N 1)) - gm =
      constraintResidual D G (u (max N 1)) - (gm - (InnerProductSpace.toDual ℝ Q).symm G) := by
    rw [constraintResidual_apply]; abel
  calc ‖D (u (max N 1)) - gm‖
      ≤ ‖constraintResidual D G (u (max N 1))‖ +
          ‖gm - (InnerProductSpace.toDual ℝ Q).symm G‖ := by rw [hsplit]; exact norm_sub_le _ _
    _ < (tol2 - tol1) + tol1 := add_lt_add_of_lt_of_le hres hgm
    _ = tol2 := sub_add_cancel tol2 tol1

/-- Direct Riesz identification: if `G q = ⟪gX, q⟫_ℝ` for all `q : Q`, then the inverse Riesz map
evaluated at `G` equals `gX`. -/
theorem toDual_symm_eq_of_inner {G : StrongDual ℝ Q} {gX : Q} (hG : ∀ q : Q, G q = ⟪gX, q⟫_ℝ) :
    (InnerProductSpace.toDual ℝ Q).symm G = gX := by
  apply (InnerProductSpace.toDual ℝ Q).injective
  rw [LinearIsometryEquiv.apply_symm_apply]; ext q; exact hG q

/-- When `G` is represented directly by `gX : Q` via `G q = ⟪gX, q⟫_ℝ` and `augmentedForm a D rho`
is invertible, `iterPenaltyP` equals `D (computableW a D rho F G n) - ((n : ℝ) * rho) • gX`
without solving the auxiliary Riesz problem. -/
theorem iterPenaltyP_eq_D_computableW_sub_of_inner {a : V →L[ℝ] V →L[ℝ] ℝ} {D : V →L[ℝ] Q}
    {rho : ℝ} (hinv : (augmentedForm a D rho).IsInvertible) (F : StrongDual ℝ V)
    {G : StrongDual ℝ Q} {gX : Q} (hG : ∀ q : Q, G q = ⟪gX, q⟫_ℝ) (n : ℕ) :
    iterPenaltyP a D rho rho F G n =
      D (computableW a D rho F G n) - ((n : ℝ) * rho) • gX := by
  rw [iterPenaltyP_eq_D_computableW_sub hinv n, toDual_symm_eq_of_inner hG]

end StoppingTolerancesAndDirectG

end Papers.arxiv_2605_27069
end
