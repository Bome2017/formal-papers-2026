module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunhui He, Leo Rebholz, "On a blended
   Anderson / NGMRES acceleration for the Navier-Stokes Picard iteration: convergence analysis
   and adaptive depth selection", arXiv:2605.17664, https://arxiv.org/abs/2605.17664. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_17664.NonlinearResidual
public import PaperLib.Analysis.FixedPoint.DifferenceCoordinates

/-!
# Dual-Norm Bounds, Affine Weight Bridges, Classical `AA`, and `NGMRES`

Dual-norm boundedness closure and triangle inequalities, the bijection between unconstrained
difference weights and unit-sum affine weights, classical Anderson acceleration (`AA`), and
nonlinear GMRES (`NGMRES`) with inner-product and dual-norm minimizer existence, proved under
standard Lean axioms.

## Main declarations

- **Dual-norm triangle inequalities**: `dualFormNorm_bddAbove_smul`,
  `dualFormNorm_bddAbove_add`, `dualFormNorm_bddAbove_sum`, `dualFormNorm_add_le`,
  `dualFormNorm_sub_le`, `dualFormNorm_sum_le`.
- **Unconstrained vs. unit-sum affine weights**: `aaUnconstrainedToWeight`,
  `aaWeightToUnconstrained`, `aaWeightEquiv`, `affineComb_aaUnconstrainedToWeight`.
- **Classical Anderson acceleration (`AA`)**: `aaResidualComb`, `aaStep`, `IsAAMinimizer`,
  `IsAATrajectory`, `isAAMinimizer_iff_isAndersonMinimizer`, `exists_isAAMinimizer`,
  `aaStep_eq_andersonStep`.
- **Nonlinear GMRES (`NGMRES`)**: `ngmresResidualComb`, `ngmresStep`, `IsNGMRESMinimizer`,
  `IsNGMRESDualMinimizer`, `IsNGMRESTrajectory`, `IsNGMRESDualTrajectory`,
  `exists_isNGMRESMinimizer`, `exists_isNGMRESDualMinimizer_of_finiteDimensional`,
  `exists_isNGMRESDualMinimizer_hilbert`.

## Source correspondence

- `Modified_AA_NSE.tex` (`arXiv:2605.17664`, Section 1):
  - Algorithm 1 (`\label{alg:AA}`, eqs. `\eqref{eq:ukp1-AA}`, `\eqref{eq:min-AA}`):
    `aaResidualComb`, `aaStep`, `IsAAMinimizer`, `IsAATrajectory`.
  - Algorithm 2 (`\label{alg:NGMRES}`, eqs. `\eqref{eq:ukp1-NG}`, `\eqref{eq:min-NG}`):
    `ngmresResidualComb`, `ngmresStep`, `IsNGMRESMinimizer`, `IsNGMRESDualMinimizer`,
    `IsNGMRESTrajectory`, `IsNGMRESDualTrajectory`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_17664

open TauCeti.PDE

/-! ### Dual norm boundedness closure and triangle inequalities -/

section DualNormTriangle

variable {Vh : Type*} [AddCommGroup Vh] [Module ℝ Vh]

private theorem dualFormNorm_bddAbove_of_exists {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {f : Vh →ₗ[ℝ] ℝ}
    (hbdd : ∃ C : ℝ, ∀ v : Vh, |f v| ≤ C * formNorm A v) :
    BddAbove {r : ℝ | ∃ v : Vh, formNorm A v ≤ 1 ∧ r = |f v|} := by
  obtain ⟨C, hC⟩ := hbdd
  refine ⟨max C 0, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  calc |f v| ≤ C * formNorm A v := hC v
    _ ≤ max C 0 * formNorm A v :=
        mul_le_mul_of_nonneg_right (le_max_left C 0) (formNorm_nonneg A v)
    _ ≤ max C 0 * 1 := mul_le_mul_of_nonneg_left hv (le_max_right C 0)
    _ = max C 0 := mul_one _

private theorem abs_apply_le_dualFormNorm_of_norm_le_one {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ}
    {f : Vh →ₗ[ℝ] ℝ} (hbdd : ∃ C : ℝ, ∀ v : Vh, |f v| ≤ C * formNorm A v)
    {v : Vh} (hv : formNorm A v ≤ 1) : |f v| ≤ dualFormNorm A f := by
  rw [dualFormNorm_def]
  exact le_csSup (dualFormNorm_bddAbove_of_exists hbdd) ⟨v, hv, rfl⟩

/-- Scaling a `formNorm A`-bounded linear functional preserves boundedness. -/
theorem dualFormNorm_bddAbove_smul {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (c : ℝ) {f : Vh →ₗ[ℝ] ℝ}
    (hbdd : ∃ C : ℝ, ∀ v : Vh, |f v| ≤ C * formNorm A v) :
    ∃ C : ℝ, ∀ v : Vh, |(c • f) v| ≤ C * formNorm A v := by
  obtain ⟨C, hC⟩ := hbdd
  refine ⟨|c| * max C 0, fun v ↦ ?_⟩
  rw [LinearMap.smul_apply, smul_eq_mul, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((hC v).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (formNorm_nonneg A v)))
    (abs_nonneg c)

/-- Adding two `formNorm A`-bounded linear functionals preserves boundedness. -/
theorem dualFormNorm_bddAbove_add {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {f₁ f₂ : Vh →ₗ[ℝ] ℝ}
    (hbdd₁ : ∃ C : ℝ, ∀ v : Vh, |f₁ v| ≤ C * formNorm A v)
    (hbdd₂ : ∃ C : ℝ, ∀ v : Vh, |f₂ v| ≤ C * formNorm A v) :
    ∃ C : ℝ, ∀ v : Vh, |(f₁ + f₂) v| ≤ C * formNorm A v := by
  obtain ⟨C₁, hC₁⟩ := hbdd₁
  obtain ⟨C₂, hC₂⟩ := hbdd₂
  refine ⟨C₁ + C₂, fun v ↦ ?_⟩
  rw [LinearMap.add_apply, add_mul]
  exact (abs_add_le (f₁ v) (f₂ v)).trans (add_le_add (hC₁ v) (hC₂ v))

/-- Summing `formNorm A`-bounded linear functionals over a finite index set preserves
boundedness. -/
theorem dualFormNorm_bddAbove_sum {ι : Type*} {s : Finset ι} {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ}
    {f : ι → Vh →ₗ[ℝ] ℝ} (hbdd : ∀ i ∈ s, ∃ C : ℝ, ∀ v : Vh, |f i v| ≤ C * formNorm A v) :
    ∃ C : ℝ, ∀ v : Vh, |(∑ i ∈ s, f i) v| ≤ C * formNorm A v := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun v ↦ by simp⟩
  | @insert a s ha ih =>
    have ha_bdd := hbdd a (Finset.mem_insert_self a s)
    have hs_bdd := ih fun i hi ↦ hbdd i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using dualFormNorm_bddAbove_add ha_bdd hs_bdd

/-- Triangle inequality for `dualFormNorm`:
`‖f₁ + f₂‖_{A⁻¹} ≤ ‖f₁‖_{A⁻¹} + ‖f₂‖_{A⁻¹}` for `formNorm A`-bounded functionals `f₁, f₂`. -/
theorem dualFormNorm_add_le {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {f₁ f₂ : Vh →ₗ[ℝ] ℝ}
    (hbdd₁ : ∃ C : ℝ, ∀ v : Vh, |f₁ v| ≤ C * formNorm A v)
    (hbdd₂ : ∃ C : ℝ, ∀ v : Vh, |f₂ v| ≤ C * formNorm A v) :
    dualFormNorm A (f₁ + f₂) ≤ dualFormNorm A f₁ + dualFormNorm A f₂ := by
  rw [dualFormNorm_def]
  refine csSup_le ⟨0, 0, by simp, by simp⟩ ?_
  rintro _ ⟨v, hv, rfl⟩
  rw [LinearMap.add_apply]
  exact (abs_add_le (f₁ v) (f₂ v)).trans
    (add_le_add (abs_apply_le_dualFormNorm_of_norm_le_one hbdd₁ hv)
      (abs_apply_le_dualFormNorm_of_norm_le_one hbdd₂ hv))

/-- Difference triangle inequality for `dualFormNorm`:
`‖f₁ - f₂‖_{A⁻¹} ≤ ‖f₁‖_{A⁻¹} + ‖f₂‖_{A⁻¹}` for `formNorm A`-bounded functionals `f₁, f₂`. -/
theorem dualFormNorm_sub_le {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {f₁ f₂ : Vh →ₗ[ℝ] ℝ}
    (hbdd₁ : ∃ C : ℝ, ∀ v : Vh, |f₁ v| ≤ C * formNorm A v)
    (hbdd₂ : ∃ C : ℝ, ∀ v : Vh, |f₂ v| ≤ C * formNorm A v) :
    dualFormNorm A (f₁ - f₂) ≤ dualFormNorm A f₁ + dualFormNorm A f₂ := by
  rw [sub_eq_add_neg]
  have hneg : ∃ C : ℝ, ∀ v : Vh, |(-f₂) v| ≤ C * formNorm A v := by simpa [abs_neg] using hbdd₂
  exact (dualFormNorm_add_le hbdd₁ hneg).trans_eq (by rw [dualFormNorm_neg])

/-- Finite-sum triangle inequality for `dualFormNorm`:
`‖∑ i ∈ s, f i‖_{A⁻¹} ≤ ∑ i ∈ s, ‖f i‖_{A⁻¹}` for `formNorm A`-bounded functionals. -/
theorem dualFormNorm_sum_le {ι : Type*} {s : Finset ι} {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ}
    {f : ι → Vh →ₗ[ℝ] ℝ} (hbdd : ∀ i ∈ s, ∃ C : ℝ, ∀ v : Vh, |f i v| ≤ C * formNorm A v) :
    dualFormNorm A (∑ i ∈ s, f i) ≤ ∑ i ∈ s, dualFormNorm A (f i) := by
  rw [dualFormNorm_def]
  refine csSup_le ⟨0, 0, by simp, by simp⟩ ?_
  rintro _ ⟨v, hv, rfl⟩
  rw [LinearMap.sum_apply]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i hi ↦ abs_apply_le_dualFormNorm_of_norm_le_one (hbdd i hi) hv)

end DualNormTriangle

/-! ### Unconstrained vs. unit-sum affine weight bridge -/

section WeightBridge

/-- Map unconstrained combination weights `ξ : Fin r → ℝ` (appearing in unconstrained difference
combinations `w₀ + ∑ i, ξ_i (w₀ - w_{i+1})`) to unit-sum affine weights `α : Fin (r + 1) → ℝ` with
`α₀ = 1 + ∑ i, ξ_i` and `α_{i+1} = -ξ_i`. -/
def aaUnconstrainedToWeight {r : ℕ} (ξ : Fin r → ℝ) : Fin (r + 1) → ℝ :=
  Fin.cons (α := fun _ ↦ ℝ) (1 + ∑ i : Fin r, ξ i) (-ξ)

/-- Explicit formula unfolding `aaUnconstrainedToWeight`. -/
theorem aaUnconstrainedToWeight_def {r : ℕ} (ξ : Fin r → ℝ) :
    aaUnconstrainedToWeight ξ = Fin.cons (α := fun _ ↦ ℝ) (1 + ∑ i : Fin r, ξ i) (-ξ) := by rfl

/-- Pointwise evaluation formula for `aaUnconstrainedToWeight`. -/
@[simp, grind =]
theorem aaUnconstrainedToWeight_apply {r : ℕ} (ξ : Fin r → ℝ) (j : Fin (r + 1)) :
    aaUnconstrainedToWeight ξ j =
      Fin.cons (α := fun _ ↦ ℝ) (1 + ∑ i : Fin r, ξ i) (-ξ) j := by rfl

/-- Leading entry `(aaUnconstrainedToWeight ξ) 0 = 1 + ∑ i, ξ i`. -/
theorem aaUnconstrainedToWeight_zero {r : ℕ} (ξ : Fin r → ℝ) :
    aaUnconstrainedToWeight ξ 0 = 1 + ∑ i : Fin r, ξ i := by
  rw [aaUnconstrainedToWeight_apply, Fin.cons_zero]

/-- Tail entry `(aaUnconstrainedToWeight ξ) i.succ = -ξ i`. -/
theorem aaUnconstrainedToWeight_succ {r : ℕ} (ξ : Fin r → ℝ) (i : Fin r) :
    aaUnconstrainedToWeight ξ i.succ = -ξ i := by
  rw [aaUnconstrainedToWeight_apply, Fin.cons_succ, Pi.neg_apply]

/-- Inverse map extracting `ξ_i = -α_{i+1}` from `α : Fin (r + 1) → ℝ`. -/
def aaWeightToUnconstrained {r : ℕ} (α : Fin (r + 1) → ℝ) : Fin r → ℝ := fun i ↦ -α i.succ

/-- Explicit formula unfolding `aaWeightToUnconstrained`. -/
theorem aaWeightToUnconstrained_def {r : ℕ} (α : Fin (r + 1) → ℝ) :
    aaWeightToUnconstrained α = fun i ↦ -α i.succ := by rfl

/-- Pointwise evaluation formula for `aaWeightToUnconstrained`. -/
@[simp, grind =]
theorem aaWeightToUnconstrained_apply {r : ℕ} (α : Fin (r + 1) → ℝ) (i : Fin r) :
    aaWeightToUnconstrained α i = -α i.succ := by rfl

/-- Entries of `aaUnconstrainedToWeight ξ` always sum to `1`. -/
theorem sum_aaUnconstrainedToWeight {r : ℕ} (ξ : Fin r → ℝ) :
    ∑ j : Fin (r + 1), aaUnconstrainedToWeight ξ j = 1 := by
  rw [Fin.sum_univ_succ, aaUnconstrainedToWeight_zero]
  simp

/-- Every weight vector produced by `aaUnconstrainedToWeight` is a unit-sum affine weight. -/
theorem isAffineWeight_aaUnconstrainedToWeight {r : ℕ} (ξ : Fin r → ℝ) :
    IsAffineWeight (aaUnconstrainedToWeight ξ) :=
  isAffineWeight_iff.mpr (sum_aaUnconstrainedToWeight ξ)

/-- Left-inverse identity: `aaWeightToUnconstrained (aaUnconstrainedToWeight ξ) = ξ`. -/
@[simp, grind =]
theorem aaWeightToUnconstrained_aaUnconstrainedToWeight {r : ℕ} (ξ : Fin r → ℝ) :
    aaWeightToUnconstrained (aaUnconstrainedToWeight ξ) = ξ := by
  ext i
  rw [aaWeightToUnconstrained_apply, aaUnconstrainedToWeight_succ, neg_neg]

/-- Right-inverse identity on unit-sum weights: whenever `IsAffineWeight α`,
`aaUnconstrainedToWeight (aaWeightToUnconstrained α) = α`. -/
theorem aaUnconstrainedToWeight_aaWeightToUnconstrained {r : ℕ} {α : Fin (r + 1) → ℝ}
    (hα : IsAffineWeight α) : aaUnconstrainedToWeight (aaWeightToUnconstrained α) = α := by
  ext j
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · have hsum := isAffineWeight_iff.mp hα
    rw [Fin.sum_univ_succ] at hsum
    rw [aaUnconstrainedToWeight_zero]
    simp only [aaWeightToUnconstrained_apply, Finset.sum_neg_distrib]
    linarith
  · rw [aaUnconstrainedToWeight_succ, aaWeightToUnconstrained_apply, neg_neg]

/-- Canonical equivalence between `Fin r → ℝ` and `{α : Fin (r + 1) → ℝ // IsAffineWeight α}`. -/
def aaWeightEquiv (r : ℕ) : (Fin r → ℝ) ≃ {α : Fin (r + 1) → ℝ // IsAffineWeight α} where
  toFun ξ := ⟨aaUnconstrainedToWeight ξ, isAffineWeight_aaUnconstrainedToWeight ξ⟩
  invFun α := aaWeightToUnconstrained α.1
  left_inv ξ := aaWeightToUnconstrained_aaUnconstrainedToWeight ξ
  right_inv α := Subtype.ext (aaUnconstrainedToWeight_aaWeightToUnconstrained α.2)

/-- Explicit formula unfolding `aaWeightEquiv`. -/
theorem aaWeightEquiv_def (r : ℕ) :
    aaWeightEquiv r =
      { toFun := fun ξ ↦ ⟨aaUnconstrainedToWeight ξ, isAffineWeight_aaUnconstrainedToWeight ξ⟩
        invFun := fun α ↦ aaWeightToUnconstrained α.1
        left_inv := aaWeightToUnconstrained_aaUnconstrainedToWeight
        right_inv :=
          fun α ↦ Subtype.ext (aaUnconstrainedToWeight_aaWeightToUnconstrained α.2) } := by rfl

/-- Coercion of `aaWeightEquiv r ξ` equals `aaUnconstrainedToWeight ξ`. -/
@[simp, grind =]
theorem coe_aaWeightEquiv_apply {r : ℕ} (ξ : Fin r → ℝ) :
    ((aaWeightEquiv r ξ : {α : Fin (r + 1) → ℝ // IsAffineWeight α}) : Fin (r + 1) → ℝ) =
      aaUnconstrainedToWeight ξ := by rfl

/-- Inverse evaluation of `aaWeightEquiv` equals `aaWeightToUnconstrained`. -/
@[simp, grind =]
theorem aaWeightEquiv_symm_apply {r : ℕ} (α : {α : Fin (r + 1) → ℝ // IsAffineWeight α}) :
    (aaWeightEquiv r).symm α = aaWeightToUnconstrained α.1 := by rfl

/-- Rewriting `affineComb w (aaUnconstrainedToWeight ξ)` as `w 0 + ∑ i, ξ i • (w 0 - w i.succ)`. -/
theorem affineComb_aaUnconstrainedToWeight {E : Type*} [AddCommGroup E] [Module ℝ E] {r : ℕ}
    (w : Fin (r + 1) → E) (ξ : Fin r → ℝ) :
    affineComb w (aaUnconstrainedToWeight ξ) = w 0 + ∑ i : Fin r, ξ i • (w 0 - w i.succ) := by
  rw [affineComb_eq_sub_sum_sub w (isAffineWeight_aaUnconstrainedToWeight ξ)]
  simp only [aaUnconstrainedToWeight_succ, neg_smul, Finset.sum_neg_distrib, sub_neg_eq_add]

end WeightBridge

/-! ### Classical Anderson Acceleration (`AA`) -/

section AlgorithmOne

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Fixed-point residual linear combination in classical Anderson acceleration (`AA`):
`w(u_k) + ∑_{i=1}^{m_k} τ_i (w(u_k) - w(u_{k-i}))` where `w(v) = q(v) - v`. -/
def aaResidualComb (q : E → E) (u : ℕ → E) (m k : ℕ) (τ : Fin (min k m) → ℝ) : E :=
  andersonResidual q (u k) +
    ∑ i : Fin (min k m),
      τ i • (andersonResidual q (u k) - andersonResidual q (u (k - (i.1 + 1))))

/-- Explicit formula unfolding `aaResidualComb`. -/
theorem aaResidualComb_def (q : E → E) (u : ℕ → E) (m k : ℕ) :
    aaResidualComb q u m k = fun τ : Fin (min k m) → ℝ ↦
      andersonResidual q (u k) +
        ∑ i : Fin (min k m),
          τ i • (andersonResidual q (u k) - andersonResidual q (u (k - (i.1 + 1)))) := by rfl

/-- Pointwise evaluation formula for `aaResidualComb`. -/
@[simp, grind =]
theorem aaResidualComb_apply (q : E → E) (u : ℕ → E) (m k : ℕ) (τ : Fin (min k m) → ℝ) :
    aaResidualComb q u m k τ =
      andersonResidual q (u k) +
        ∑ i : Fin (min k m),
          τ i • (andersonResidual q (u k) - andersonResidual q (u (k - (i.1 + 1)))) := by rfl

/-- Bridge from `aaResidualComb` to `affineComb` on the sliding window of fixed-point residuals. -/
theorem aaResidualComb_eq_affineComb (q : E → E) (u : ℕ → E) (m k : ℕ)
    (τ : Fin (min k m) → ℝ) :
    aaResidualComb q u m k τ =
      affineComb (fun j : Fin (min k m + 1) ↦ andersonResidual q (andersonWindow u m k j))
        (aaUnconstrainedToWeight τ) := by
  rw [affineComb_aaUnconstrainedToWeight]
  rfl

/-- Iterate update formula in classical Anderson acceleration (`AA`):
`q(u_k) + ∑_{i=1}^{m_k} τ_i (q(u_k) - q(u_{k-i}))`. -/
def aaStep (q : E → E) (u : ℕ → E) (m k : ℕ) (τ : Fin (min k m) → ℝ) : E :=
  q (u k) + ∑ i : Fin (min k m), τ i • (q (u k) - q (u (k - (i.1 + 1))))

/-- Explicit formula unfolding `aaStep`. -/
theorem aaStep_def (q : E → E) (u : ℕ → E) (m k : ℕ) :
    aaStep q u m k = fun τ : Fin (min k m) → ℝ ↦
      q (u k) + ∑ i : Fin (min k m), τ i • (q (u k) - q (u (k - (i.1 + 1)))) := by rfl

/-- Pointwise evaluation formula for `aaStep`. -/
@[simp, grind =]
theorem aaStep_apply (q : E → E) (u : ℕ → E) (m k : ℕ) (τ : Fin (min k m) → ℝ) :
    aaStep q u m k τ =
      q (u k) + ∑ i : Fin (min k m), τ i • (q (u k) - q (u (k - (i.1 + 1)))) := by rfl

/-- Equivalence between `aaStep` and the undamped canonical `andersonStep` on `andersonWindow`. -/
theorem aaStep_eq_andersonStep (q : E → E) (u : ℕ → E) (m k : ℕ) (τ : Fin (min k m) → ℝ) :
    aaStep q u m k τ = andersonStep q (andersonWindow u m k) (aaUnconstrainedToWeight τ) 1 := by
  rw [andersonStep_one_eq_affineComb, affineComb_aaUnconstrainedToWeight]
  rfl

/-- Least-squares optimality predicate for classical Anderson acceleration under `formNorm B`. -/
def IsAAMinimizer (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (q : E → E) (u : ℕ → E) (m k : ℕ)
    (τ : Fin (min k m) → ℝ) : Prop :=
  ∀ τ' : Fin (min k m) → ℝ,
    formNorm B (aaResidualComb q u m k τ) ^ 2 ≤ formNorm B (aaResidualComb q u m k τ') ^ 2

/-- Defining equivalence unfolding `IsAAMinimizer`. -/
@[simp, grind =]
theorem isAAMinimizer_iff {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {q : E → E} {u : ℕ → E} {m k : ℕ}
    {τ : Fin (min k m) → ℝ} :
    IsAAMinimizer B q u m k τ ↔
      ∀ τ' : Fin (min k m) → ℝ,
        formNorm B (aaResidualComb q u m k τ) ^ 2 ≤
          formNorm B (aaResidualComb q u m k τ') ^ 2 := by rfl

/-- Unsquared `formNorm` optimality consequence of `IsAAMinimizer`. -/
theorem IsAAMinimizer.formNorm_le {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {q : E → E} {u : ℕ → E} {m k : ℕ}
    {τ : Fin (min k m) → ℝ} (hτ : IsAAMinimizer B q u m k τ) (τ' : Fin (min k m) → ℝ) :
    formNorm B (aaResidualComb q u m k τ) ≤ formNorm B (aaResidualComb q u m k τ') :=
  (sq_le_sq₀ (formNorm_nonneg B _) (formNorm_nonneg B _)).mp (hτ τ')

/-- Exact equivalence between `IsAAMinimizer` and `IsAndersonMinimizer`. -/
theorem isAAMinimizer_iff_isAndersonMinimizer (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (q : E → E) (u : ℕ → E)
    (m k : ℕ) (τ : Fin (min k m) → ℝ) :
    IsAAMinimizer B q u m k τ ↔
      IsAndersonMinimizer B (fun j ↦ andersonResidual q (andersonWindow u m k j))
        (aaUnconstrainedToWeight τ) := by
  rw [isAAMinimizer_iff, isAndersonMinimizer_iff]
  constructor
  · intro h
    refine ⟨isAffineWeight_aaUnconstrainedToWeight τ, fun α' hα' ↦ ?_⟩
    have hα'_eq : α' = aaUnconstrainedToWeight (aaWeightToUnconstrained α') :=
      (aaUnconstrainedToWeight_aaWeightToUnconstrained hα').symm
    rw [hα'_eq, ← aaResidualComb_eq_affineComb, ← aaResidualComb_eq_affineComb]
    exact (sq_le_sq₀ (formNorm_nonneg B _) (formNorm_nonneg B _)).mp
      (h (aaWeightToUnconstrained α'))
  · intro ⟨_, h⟩ τ'
    rw [aaResidualComb_eq_affineComb, aaResidualComb_eq_affineComb]
    exact (sq_le_sq₀ (formNorm_nonneg B _) (formNorm_nonneg B _)).mpr
      (h (aaUnconstrainedToWeight τ') (isAffineWeight_aaUnconstrainedToWeight τ'))

/-- Unconditional existence of a classical Anderson acceleration minimizer for every inner-product
form `B`. -/
theorem exists_isAAMinimizer {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hB : IsInnerProductForm B) (q : E → E)
    (u : ℕ → E) (m k : ℕ) :
    ∃ τ : Fin (min k m) → ℝ, IsAAMinimizer B q u m k τ := by
  obtain ⟨α, hα⟩ :=
    exists_isAndersonMinimizer hB
      (fun j : Fin (min k m + 1) ↦ andersonResidual q (andersonWindow u m k j))
  refine ⟨aaWeightToUnconstrained α, (isAAMinimizer_iff_isAndersonMinimizer B q u m k _).mpr ?_⟩
  rwa [aaUnconstrainedToWeight_aaWeightToUnconstrained hα.isAffineWeight]

/-- Full classical Anderson acceleration (`AA(m)`) trajectory predicate (`k = 0, 1, ...`). -/
def IsAATrajectory (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (q : E → E) (m : ℕ) (u : ℕ → E)
    (τ : ∀ k : ℕ, Fin (min k m) → ℝ) : Prop :=
  ∀ k : ℕ, IsAAMinimizer B q u m k (τ k) ∧ u (k + 1) = aaStep q u m k (τ k)

/-- Defining equivalence unfolding `IsAATrajectory`. -/
@[simp, grind =]
theorem isAATrajectory_iff {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {q : E → E} {m : ℕ} {u : ℕ → E}
    {τ : ∀ k : ℕ, Fin (min k m) → ℝ} :
    IsAATrajectory B q m u τ ↔
      ∀ k : ℕ, IsAAMinimizer B q u m k (τ k) ∧ u (k + 1) = aaStep q u m k (τ k) := by rfl

/-- A classical Anderson acceleration trajectory yields an undamped `IsAndersonTrajectory`. -/
theorem IsAATrajectory.isAndersonTrajectory {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {q : E → E} {m : ℕ}
    {u : ℕ → E} {τ : ∀ k : ℕ, Fin (min k m) → ℝ} (hu : IsAATrajectory B q m u τ) :
    IsAndersonTrajectory B q m (fun _ ↦ 1) u (fun k ↦ aaUnconstrainedToWeight (τ k)) := by
  refine ⟨?_, fun k _ ↦ ?_⟩
  · simpa [aaStep_apply] using (hu 0).2
  · exact ⟨(isAAMinimizer_iff_isAndersonMinimizer B q u m k (τ k)).mp (hu k).1,
      (hu k).2.trans (aaStep_eq_andersonStep q u m k (τ k))⟩

end AlgorithmOne

/-! ### Nonlinear GMRES (`NGMRES`) -/

section AlgorithmTwo

section NGMRESResidual

variable {E G : Type*} [AddCommGroup G] [Module ℝ G]

/-- Residual combination in `NGMRES`: `g(q(u_k)) + ∑_{i=0}^{m_k} β_i (g(q(u_k)) - g(u_{k-i}))`. -/
def ngmresResidualComb (g : E → G) (q : E → E) (u : ℕ → E) (m k : ℕ)
    (β : Fin (min k m + 1) → ℝ) : G :=
  g (q (u k)) + ∑ i : Fin (min k m + 1), β i • (g (q (u k)) - g (u (k - i.1)))

/-- Explicit formula unfolding `ngmresResidualComb`. -/
theorem ngmresResidualComb_def (g : E → G) (q : E → E) (u : ℕ → E) (m k : ℕ) :
    ngmresResidualComb g q u m k = fun β : Fin (min k m + 1) → ℝ ↦
      g (q (u k)) + ∑ i : Fin (min k m + 1), β i • (g (q (u k)) - g (u (k - i.1))) := by rfl

/-- Pointwise evaluation formula for `ngmresResidualComb`. -/
@[simp, grind =]
theorem ngmresResidualComb_apply (g : E → G) (q : E → E) (u : ℕ → E) (m k : ℕ)
    (β : Fin (min k m + 1) → ℝ) :
    ngmresResidualComb g q u m k β =
      g (q (u k)) + ∑ i : Fin (min k m + 1), β i • (g (q (u k)) - g (u (k - i.1))) := by rfl

/-- Bridge from `ngmresResidualComb` to `affineComb` on
`Fin.cons (g (q (u k))) (fun i ↦ g (u (k - i.1)))`. -/
theorem ngmresResidualComb_eq_affineComb (g : E → G) (q : E → E) (u : ℕ → E) (m k : ℕ)
    (β : Fin (min k m + 1) → ℝ) :
    ngmresResidualComb g q u m k β =
      affineComb (Fin.cons (g (q (u k))) (fun i : Fin (min k m + 1) ↦ g (u (k - i.1))))
        (aaUnconstrainedToWeight β) := by
  rw [affineComb_aaUnconstrainedToWeight]
  simp [ngmresResidualComb_apply]

/-- Least-squares optimality predicate for `NGMRES` under `formNorm Bg`. -/
def IsNGMRESMinimizer (Bg : G →ₗ[ℝ] G →ₗ[ℝ] ℝ) (g : E → G) (q : E → E) (u : ℕ → E) (m k : ℕ)
    (β : Fin (min k m + 1) → ℝ) : Prop :=
  ∀ β' : Fin (min k m + 1) → ℝ,
    formNorm Bg (ngmresResidualComb g q u m k β) ^ 2 ≤
      formNorm Bg (ngmresResidualComb g q u m k β') ^ 2

/-- Defining equivalence unfolding `IsNGMRESMinimizer`. -/
@[simp, grind =]
theorem isNGMRESMinimizer_iff {Bg : G →ₗ[ℝ] G →ₗ[ℝ] ℝ} {g : E → G} {q : E → E} {u : ℕ → E}
    {m k : ℕ} {β : Fin (min k m + 1) → ℝ} :
    IsNGMRESMinimizer Bg g q u m k β ↔
      ∀ β' : Fin (min k m + 1) → ℝ,
        formNorm Bg (ngmresResidualComb g q u m k β) ^ 2 ≤
          formNorm Bg (ngmresResidualComb g q u m k β') ^ 2 := by rfl

/-- Unsquared `formNorm` optimality consequence of `IsNGMRESMinimizer`. -/
theorem IsNGMRESMinimizer.formNorm_le {Bg : G →ₗ[ℝ] G →ₗ[ℝ] ℝ} {g : E → G} {q : E → E}
    {u : ℕ → E} {m k : ℕ} {β : Fin (min k m + 1) → ℝ}
    (hβ : IsNGMRESMinimizer Bg g q u m k β) (β' : Fin (min k m + 1) → ℝ) :
    formNorm Bg (ngmresResidualComb g q u m k β) ≤
      formNorm Bg (ngmresResidualComb g q u m k β') :=
  (sq_le_sq₀ (formNorm_nonneg Bg _) (formNorm_nonneg Bg _)).mp (hβ β')

/-- Exact equivalence between `IsNGMRESMinimizer` and `IsAndersonMinimizer` on
`Fin.cons (g (q (u k))) (fun i ↦ g (u (k - i.1)))`. -/
theorem isNGMRESMinimizer_iff_isAndersonMinimizer (Bg : G →ₗ[ℝ] G →ₗ[ℝ] ℝ) (g : E → G)
    (q : E → E) (u : ℕ → E) (m k : ℕ) (β : Fin (min k m + 1) → ℝ) :
    IsNGMRESMinimizer Bg g q u m k β ↔
      IsAndersonMinimizer Bg
        (Fin.cons (g (q (u k))) (fun i : Fin (min k m + 1) ↦ g (u (k - i.1))))
        (aaUnconstrainedToWeight β) := by
  rw [isNGMRESMinimizer_iff, isAndersonMinimizer_iff]
  constructor
  · intro h
    refine ⟨isAffineWeight_aaUnconstrainedToWeight β, fun α' hα' ↦ ?_⟩
    have hα'_eq : α' = aaUnconstrainedToWeight (aaWeightToUnconstrained α') :=
      (aaUnconstrainedToWeight_aaWeightToUnconstrained hα').symm
    rw [hα'_eq, ← ngmresResidualComb_eq_affineComb, ← ngmresResidualComb_eq_affineComb]
    exact (sq_le_sq₀ (formNorm_nonneg Bg _) (formNorm_nonneg Bg _)).mp
      (h (aaWeightToUnconstrained α'))
  · intro ⟨_, h⟩ β'
    rw [ngmresResidualComb_eq_affineComb, ngmresResidualComb_eq_affineComb]
    exact (sq_le_sq₀ (formNorm_nonneg Bg _) (formNorm_nonneg Bg _)).mpr
      (h (aaUnconstrainedToWeight β') (isAffineWeight_aaUnconstrainedToWeight β'))

/-- Unconditional existence of an `NGMRES` minimizer for any inner-product form `Bg`. -/
theorem exists_isNGMRESMinimizer {Bg : G →ₗ[ℝ] G →ₗ[ℝ] ℝ} (hBg : IsInnerProductForm Bg)
    (g : E → G) (q : E → E) (u : ℕ → E) (m k : ℕ) :
    ∃ β : Fin (min k m + 1) → ℝ, IsNGMRESMinimizer Bg g q u m k β := by
  obtain ⟨α, hα⟩ :=
    exists_isAndersonMinimizer hBg
      (Fin.cons (g (q (u k))) (fun i : Fin (min k m + 1) ↦ g (u (k - i.1))))
  refine ⟨aaWeightToUnconstrained α,
    (isNGMRESMinimizer_iff_isAndersonMinimizer Bg g q u m k _).mpr ?_⟩
  rwa [aaUnconstrainedToWeight_aaWeightToUnconstrained hα.isAffineWeight]

end NGMRESResidual

/-- Iterate update formula in `NGMRES`: `q(u_k) + ∑_{i=0}^{m_k} β_i (q(u_k) - u_{k-i})`. -/
def ngmresStep {E : Type*} [AddCommGroup E] [Module ℝ E] (q : E → E) (u : ℕ → E) (m k : ℕ)
    (β : Fin (min k m + 1) → ℝ) : E :=
  q (u k) + ∑ i : Fin (min k m + 1), β i • (q (u k) - u (k - i.1))

/-- Explicit formula unfolding `ngmresStep`. -/
theorem ngmresStep_def {E : Type*} [AddCommGroup E] [Module ℝ E] (q : E → E) (u : ℕ → E)
    (m k : ℕ) :
    ngmresStep q u m k = fun β : Fin (min k m + 1) → ℝ ↦
      q (u k) + ∑ i : Fin (min k m + 1), β i • (q (u k) - u (k - i.1)) := by rfl

/-- Pointwise evaluation formula for `ngmresStep`. -/
@[simp, grind =]
theorem ngmresStep_apply {E : Type*} [AddCommGroup E] [Module ℝ E] (q : E → E) (u : ℕ → E)
    (m k : ℕ) (β : Fin (min k m + 1) → ℝ) :
    ngmresStep q u m k β =
      q (u k) + ∑ i : Fin (min k m + 1), β i • (q (u k) - u (k - i.1)) := by rfl

/-- Dual-norm optimality predicate for `NGMRES` under `dualFormNorm A`. -/
def IsNGMRESDualMinimizer {E Vh : Type*} [AddCommGroup Vh] [Module ℝ Vh]
    (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (g : E → Vh →ₗ[ℝ] ℝ) (q : E → E) (u : ℕ → E) (m k : ℕ)
    (β : Fin (min k m + 1) → ℝ) : Prop :=
  ∀ β' : Fin (min k m + 1) → ℝ,
    dualFormNorm A (ngmresResidualComb g q u m k β) ^ 2 ≤
      dualFormNorm A (ngmresResidualComb g q u m k β') ^ 2

/-- Defining equivalence unfolding `IsNGMRESDualMinimizer`. -/
@[simp, grind =]
theorem isNGMRESDualMinimizer_iff {E Vh : Type*} [AddCommGroup Vh] [Module ℝ Vh]
    {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {g : E → Vh →ₗ[ℝ] ℝ} {q : E → E} {u : ℕ → E} {m k : ℕ}
    {β : Fin (min k m + 1) → ℝ} :
    IsNGMRESDualMinimizer A g q u m k β ↔
      ∀ β' : Fin (min k m + 1) → ℝ,
        dualFormNorm A (ngmresResidualComb g q u m k β) ^ 2 ≤
          dualFormNorm A (ngmresResidualComb g q u m k β') ^ 2 := by rfl

/-- Unsquared `dualFormNorm` optimality consequence of `IsNGMRESDualMinimizer`. -/
theorem IsNGMRESDualMinimizer.dualFormNorm_le {E Vh : Type*} [AddCommGroup Vh] [Module ℝ Vh]
    {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {g : E → Vh →ₗ[ℝ] ℝ} {q : E → E} {u : ℕ → E} {m k : ℕ}
    {β : Fin (min k m + 1) → ℝ} (hβ : IsNGMRESDualMinimizer A g q u m k β)
    (β' : Fin (min k m + 1) → ℝ) :
    dualFormNorm A (ngmresResidualComb g q u m k β) ≤
      dualFormNorm A (ngmresResidualComb g q u m k β') :=
  (sq_le_sq₀ (dualFormNorm_nonneg A _) (dualFormNorm_nonneg A _)).mp (hβ β')

/-- Existence of an `NGMRES` minimizer in `dualFormNorm A` when `Vh` is finite-dimensional. -/
theorem exists_isNGMRESDualMinimizer_of_finiteDimensional {E Vh : Type*} [AddCommGroup Vh]
    [Module ℝ Vh] [FiniteDimensional ℝ Vh] {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    (g : E → Vh →ₗ[ℝ] ℝ) (q : E → E) (u : ℕ → E) (m k : ℕ) :
    ∃ β : Fin (min k m + 1) → ℝ, IsNGMRESDualMinimizer A g q u m k β := by
  obtain ⟨β, hβ⟩ := exists_isNGMRESMinimizer (isInnerProductForm_finiteDimDualForm hA) g q u m k
  refine ⟨β, fun β' ↦ ?_⟩
  have h := hβ β'
  rwa [formNorm_finiteDimDualForm_eq hA, formNorm_finiteDimDualForm_eq hA] at h

private theorem ngmresResidualComb_toLinearMap {E H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (g : E → StrongDual ℝ H) (q : E → E) (u : ℕ → E) (m k : ℕ)
    (β : Fin (min k m + 1) → ℝ) :
    ngmresResidualComb (fun x ↦ (g x).toLinearMap) q u m k β =
      (ngmresResidualComb g q u m k β).toLinearMap := by
  ext v
  simp only [ngmresResidualComb_apply, ContinuousLinearMap.coe_coe,
    LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    smul_eq_mul, add_apply, sum_apply, smul_apply, sub_apply]

/-- Existence of an `NGMRES` minimizer in `dualFormNorm A` for continuous dual residuals
`g : E → StrongDual ℝ H` on a Hilbert space `H` with `A`-equivalent norm. -/
theorem exists_isNGMRESDualMinimizer_hilbert {E H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H →ₗ[ℝ] H →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {c C : ℝ} (hc : 0 < c) (hlo : ∀ v : H, c * ‖v‖ ≤ formNorm A v)
    (hhi : ∀ v : H, formNorm A v ≤ C * ‖v‖) (g : E → StrongDual ℝ H) (q : E → E) (u : ℕ → E)
    (m k : ℕ) :
    ∃ β : Fin (min k m + 1) → ℝ,
      IsNGMRESDualMinimizer A (fun x ↦ (g x).toLinearMap) q u m k β := by
  obtain ⟨β, hβ⟩ :=
    exists_isNGMRESMinimizer (isInnerProductForm_hilbertDualForm hA hc hlo hhi) g q u m k
  refine ⟨β, fun β' ↦ ?_⟩
  have h := hβ β'
  rw [formNorm_hilbertDualForm_eq hA hc hlo hhi, formNorm_hilbertDualForm_eq hA hc hlo hhi,
    ← ngmresResidualComb_toLinearMap, ← ngmresResidualComb_toLinearMap] at h
  exact h

/-- Full `NGMRES(m)` trajectory predicate under `formNorm Bg`. -/
def IsNGMRESTrajectory {E G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup G] [Module ℝ G]
    (Bg : G →ₗ[ℝ] G →ₗ[ℝ] ℝ) (g : E → G) (q : E → E) (m : ℕ) (u : ℕ → E)
    (β : ∀ k : ℕ, Fin (min k m + 1) → ℝ) : Prop :=
  ∀ k : ℕ, IsNGMRESMinimizer Bg g q u m k (β k) ∧ u (k + 1) = ngmresStep q u m k (β k)

/-- Defining equivalence unfolding `IsNGMRESTrajectory`. -/
@[simp, grind =]
theorem isNGMRESTrajectory_iff {E G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup G]
    [Module ℝ G] {Bg : G →ₗ[ℝ] G →ₗ[ℝ] ℝ} {g : E → G} {q : E → E} {m : ℕ} {u : ℕ → E}
    {β : ∀ k : ℕ, Fin (min k m + 1) → ℝ} :
    IsNGMRESTrajectory Bg g q m u β ↔
      ∀ k : ℕ, IsNGMRESMinimizer Bg g q u m k (β k) ∧ u (k + 1) = ngmresStep q u m k (β k) := by
  rfl

/-- Full `NGMRES(m)` trajectory predicate under `dualFormNorm A`. -/
def IsNGMRESDualTrajectory {E Vh : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup Vh]
    [Module ℝ Vh] (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (g : E → Vh →ₗ[ℝ] ℝ) (q : E → E) (m : ℕ)
    (u : ℕ → E) (β : ∀ k : ℕ, Fin (min k m + 1) → ℝ) : Prop :=
  ∀ k : ℕ, IsNGMRESDualMinimizer A g q u m k (β k) ∧ u (k + 1) = ngmresStep q u m k (β k)

/-- Defining equivalence unfolding `IsNGMRESDualTrajectory`. -/
@[simp, grind =]
theorem isNGMRESDualTrajectory_iff {E Vh : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup Vh] [Module ℝ Vh] {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {g : E → Vh →ₗ[ℝ] ℝ} {q : E → E}
    {m : ℕ} {u : ℕ → E} {β : ∀ k : ℕ, Fin (min k m + 1) → ℝ} :
    IsNGMRESDualTrajectory A g q m u β ↔
      ∀ k : ℕ, IsNGMRESDualMinimizer A g q u m k (β k) ∧ u (k + 1) = ngmresStep q u m k (β k) := by
  rfl

end AlgorithmTwo

/-! ### Non-vacuity positive and negative witnesses on `ℝ` for `AA` and `NGMRES` -/

section NonVacuityWitnesses

private def realAAWeights : ∀ k : ℕ, Fin (min k 1) → ℝ
  | 0 => Fin.elim0
  | 1 => fun _ ↦ 1
  | _ + 2 => 0

private def ngmresHalvingSeq : ℕ → ℝ
  | 0 => 2
  | _ + 1 => 0

private def realNGMRESWeights : ∀ k : ℕ, Fin (min k 1 + 1) → ℝ
  | 0 => fun _ ↦ 1
  | _ + 1 => 0

private theorem formNorm_mul_real (c : ℝ) : formNorm (LinearMap.mul ℝ ℝ) c = |c| := by
  rw [formNorm_def]; change Real.sqrt (c * c) = |c|; rw [← sq, Real.sqrt_sq_eq_abs]

private theorem ngmresResidualComb_mul_real (g₀ : ℝ → ℝ) (q : ℝ → ℝ) (u : ℕ → ℝ) (m k : ℕ)
    (β : Fin (min k m + 1) → ℝ) :
    ngmresResidualComb (fun x ↦ LinearMap.mul ℝ ℝ (g₀ x)) q u m k β =
      LinearMap.mul ℝ ℝ (ngmresResidualComb g₀ q u m k β) := by
  simp only [ngmresResidualComb_apply, map_add, map_sum, map_smul, map_sub]

private theorem sum_fin_min_zero {M : Type*} [AddCommMonoid M] (f : Fin (min 0 1) → M) :
    ∑ i : Fin (min 0 1), f i = 0 :=
  Finset.sum_eq_zero fun i _ ↦
    False.elim (Nat.not_lt_zero i.1 (lt_of_lt_of_eq i.2 (Nat.zero_min 1)))

private theorem sum_fin_min_one {M : Type*} [AddCommMonoid M] (f : Fin (min 1 1) → M) :
    ∑ i : Fin (min 1 1), f i = f ⟨0, by decide⟩ := by
  have h : Finset.univ = ({⟨0, by decide⟩} : Finset (Fin (min 1 1))) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]
    have hi := i.2
    have hm : min 1 1 = 1 := by decide
    omega
  rw [h, Finset.sum_singleton]

private theorem realAA_residual_eq_zero : ∀ k : ℕ,
    aaResidualComb (fun x : ℝ ↦ x / 2) halvingTrajectorySeq 1 (k + 1)
      (realAAWeights (k + 1)) = 0
  | 0 => by
    rw [aaResidualComb_apply, sum_fin_min_one]
    simp only [andersonResidual_apply, realAAWeights, one_smul]
    norm_num [halvingTrajectorySeq_zero, halvingTrajectorySeq_one]
  | k + 1 => by
    simp only [aaResidualComb_apply, andersonResidual_apply, halvingTrajectorySeq_add_two,
      realAAWeights, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
    norm_num

private theorem realAA_step_eq : ∀ k : ℕ,
    halvingTrajectorySeq (k + 1) =
      aaStep (fun x : ℝ ↦ x / 2) halvingTrajectorySeq 1 k (realAAWeights k)
  | 0 => by
    rw [aaStep_apply, sum_fin_min_zero, add_zero, halvingTrajectorySeq_zero,
      halvingTrajectorySeq_one]; norm_num
  | 1 => by
    rw [aaStep_apply, sum_fin_min_one]
    simp only [halvingTrajectorySeq_add_two, halvingTrajectorySeq_one, realAAWeights, one_smul]
    norm_num [halvingTrajectorySeq_zero]
  | k + 2 => by
    simp only [aaStep_apply, halvingTrajectorySeq_add_two, realAAWeights, Pi.zero_apply,
      zero_smul, Finset.sum_const_zero, add_zero]; norm_num

private theorem realNGMRES_residual_eq_zero : ∀ k : ℕ,
    ngmresResidualComb (fun x : ℝ ↦ x) (fun x : ℝ ↦ x / 2) ngmresHalvingSeq 1 k
      (realNGMRESWeights k) = 0
  | 0 => by
    rw [ngmresResidualComb_apply, Fin.sum_univ_succ, sum_fin_min_zero, add_zero]
    simp only [ngmresHalvingSeq, realNGMRESWeights, Fin.val_zero, Nat.sub_zero, one_smul]
    norm_num
  | k + 1 => by
    simp only [ngmresResidualComb_apply, ngmresHalvingSeq, realNGMRESWeights, Pi.zero_apply,
      zero_smul, Finset.sum_const_zero, add_zero]; norm_num

private theorem realNGMRES_step_eq : ∀ k : ℕ,
    ngmresHalvingSeq (k + 1) =
      ngmresStep (fun x : ℝ ↦ x / 2) ngmresHalvingSeq 1 k (realNGMRESWeights k)
  | 0 => by
    rw [ngmresStep_apply, Fin.sum_univ_succ, sum_fin_min_zero, add_zero]
    simp only [ngmresHalvingSeq, realNGMRESWeights, Fin.val_zero, Nat.sub_zero, one_smul]
    norm_num
  | k + 1 => by
    simp only [ngmresStep_apply, ngmresHalvingSeq, realNGMRESWeights, Pi.zero_apply,
      zero_smul, Finset.sum_const_zero, add_zero]; norm_num

/-- Positive non-vacuity witness for `IsAATrajectory` on `ℝ`. -/
theorem exists_isAATrajectory_real :
    ∃ (u : ℕ → ℝ) (τ : ∀ k : ℕ, Fin (min k 1) → ℝ),
      IsAATrajectory (LinearMap.mul ℝ ℝ) (fun x : ℝ ↦ x / 2) 1 u τ := by
  refine ⟨halvingTrajectorySeq, realAAWeights, fun k ↦ ⟨?_, realAA_step_eq k⟩⟩
  cases k with
  | zero =>
    intro τ'
    rw [aaResidualComb_apply, aaResidualComb_apply, sum_fin_min_zero, sum_fin_min_zero]
  | succ k =>
    intro τ'; rw [realAA_residual_eq_zero k, formNorm_zero]; norm_num; exact sq_nonneg _

/-- Negative non-vacuity witness: the constant sequence `2` is never an `AA(1)` trajectory for
`x ↦ x / 2`. -/
theorem not_isAATrajectory_const_two (τ : ∀ k : ℕ, Fin (min k 1) → ℝ) :
    ¬ IsAATrajectory (LinearMap.mul ℝ ℝ) (fun x : ℝ ↦ x / 2) 1 (fun _ : ℕ ↦ (2 : ℝ)) τ := by
  intro h; have hstep := (h 0).2
  rw [aaStep_apply, sum_fin_min_zero, add_zero] at hstep; norm_num at hstep

/-- Positive non-vacuity witness for `IsNGMRESTrajectory` and `IsNGMRESDualTrajectory` on `ℝ`. -/
theorem exists_isNGMRESTrajectory_real :
    ∃ (u : ℕ → ℝ) (β : ∀ k : ℕ, Fin (min k 1 + 1) → ℝ),
      IsNGMRESTrajectory (LinearMap.mul ℝ ℝ) (fun x : ℝ ↦ x) (fun x : ℝ ↦ x / 2) 1 u β ∧
        IsNGMRESDualTrajectory (LinearMap.mul ℝ ℝ) (fun x : ℝ ↦ LinearMap.mul ℝ ℝ x)
          (fun x : ℝ ↦ x / 2) 1 u β := by
  refine ⟨ngmresHalvingSeq, realNGMRESWeights,
    fun k ↦ ⟨fun β' ↦ ?_, realNGMRES_step_eq k⟩, fun k ↦ ⟨fun β' ↦ ?_, realNGMRES_step_eq k⟩⟩
  · rw [realNGMRES_residual_eq_zero k, formNorm_zero]; norm_num; exact sq_nonneg _
  · rw [ngmresResidualComb_mul_real, realNGMRES_residual_eq_zero k, map_zero, dualFormNorm_zero]
    norm_num; exact sq_nonneg _

/-- Negative non-vacuity witness: `0` is not an `NGMRES` minimizer for the constant sequence `2`
at `k = 0`. -/
theorem not_isNGMRESMinimizer_zero_real :
    ¬ IsNGMRESMinimizer (LinearMap.mul ℝ ℝ) (fun x : ℝ ↦ x) (fun x : ℝ ↦ x / 2)
      (fun _ : ℕ ↦ (2 : ℝ)) 1 0 0 := by
  intro h; have hle := h (fun _ ↦ 1)
  have hlhs : ngmresResidualComb (fun x : ℝ ↦ x) (fun x : ℝ ↦ x / 2)
      (fun _ : ℕ ↦ (2 : ℝ)) 1 0 0 = 1 := by
    simp only [ngmresResidualComb_apply, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
    norm_num
  have hrhs : ngmresResidualComb (fun x : ℝ ↦ x) (fun x : ℝ ↦ x / 2)
      (fun _ : ℕ ↦ (2 : ℝ)) 1 0 (fun _ ↦ 1) = 0 := by
    rw [ngmresResidualComb_apply, Fin.sum_univ_succ, sum_fin_min_zero, add_zero]; norm_num
  rw [hlhs, hrhs, formNorm_mul_real, formNorm_mul_real] at hle; norm_num at hle

end NonVacuityWitnesses

end Papers.arxiv_2605_17664

end
