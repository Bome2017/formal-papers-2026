module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serena Landers, Sahil Pontula, Shiekh Zia
   Uddin, Sachin Vaidya, Marin Soljačić, Steven G. Johnson, "CLUSTER: Derivative-free
   optimization of smooth functions with parameter-change costs", arXiv:2606.20498,
   https://arxiv.org/abs/2606.20498. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_20498.ClusterStep
public import Papers.arxiv_2606_20498.Poisedness

/-!
# CLUSTER-Conn Trust-Region Step, Safeguards, and Step-Level Guarantees

Formalization under standard Lean axioms of the CLUSTER-Conn trust-region step and its three
step-level convergence ingredients on `EuclideanSpace ℝ (Fin n)`:

1. **Criticality tolerances & evaluation bank**: Conn criticality threshold `connCritGradTol`,
   radius-to-gradient scaling `connCritMu` / `connCritMuSimple`, candidate bank filtering
   `connBankCandidates`, and post-step bank augmentation `connUpdatedBank` incorporating
   intermediate single-cluster evaluations.
2. **Underdetermined poisedness-to-full-linearity bridge**:
   `isFullyLinearOnBall_of_isLambdaPoised_of_interp`, showing that every centered quadratic
   interpolant `q` of `f` on a `Λ`-poised set `X` with bounded Hessian `‖hessCLM q.H‖ ≤ M_H` is
   fully linear on `Metric.closedBall q.xc R` with explicit constants depending only on `m`, `Λ`,
   `L`, and `M_H`.
3. **LU-pivot and cardinality-guarded intermediate updater**: maximum quadratic interpolation
   cardinality `quadMaxInterpSize`, pivot-acceptance predicate `CanAddPivotPoint`, and
   `connGuardedUpdater`, which skips intermediate model updates once `m ≥ (n + 1)(n + 2)/2` or
   when the augmented Vandermonde pivot bound fails, preserving full linearity and Hessian bounds
   across the CLUSTER loop.
4. **Full CLUSTER-Conn trust-region step (`clusterConnStep`)**: combines `connGuardedUpdater` with
   the criticality fallback (`‖qFinal.g‖ < a * min εc (μ⁻¹ * R)`) and the Cauchy sufficient
   decrease fallback (`qFinal(xc) - qFinal(xNew) ≤ κ₃ * (qFinal(xc) - qFinal(x*))`), proving
   Component 1 (`clusterConnStep_isFullyLinearOnBall`), Component 2 (`clusterConnStep_norm_g_ge`),
   and Component 3 (`clusterConnStep_sufficient_decrease`), plus a two-dimensional coupled
   intended-domain witness.

## Main declarations

- **Criticality tolerances & evaluation bank**: `connCritGradTol`, `connCritMu`,
  `connCritMuSimple`, `connCritMu_mul_critGrad`, `connBankCandidates`, `connUpdatedBank`,
  `mem_connBankCandidates_iff`, `mem_connUpdatedBank_iff`.
- **Underdetermined full linearity**: `isFullyLinearOnBall_of_isLambdaPoised_of_interp`,
  `isFullyLinearOnBall_of_hasLUPartialPivotBound_of_interp`.
- **Guarded updater & invariants**: `quadMaxInterpSize`, `CanAddPivotPoint`,
  `connGuardedUpdater`, `connGuardedUpdater_xc`, `connGuardedUpdater_c`,
  `connGuardedUpdater_interp_X`, `connGuardedUpdater_preserves_isFullyLinearOnBall`.
- **CLUSTER-Conn trust-region step & guarantees**: `ClusterConnStepResult`, `clusterConnStep`,
  `clusterConnStep_xc`, `clusterConnStep_c`, `clusterConnStep_xNew_mem_closedBall`,
  `clusterConnStep_isFullyLinearOnBall`, `clusterConnStep_norm_hessCLM_le`,
  `clusterConnStep_norm_g_ge`, `clusterConnStep_sufficient_decrease`,
  `clusterConnStep_eq_inner_of_checks_pass`, `clusterConnStep_coupled_quadratic_witness`.

## Source correspondence

- `article.tex`:
  - Appendix C  (lines 333–353): `connCritGradTol`, `connCritMu`,
    `connCritMuSimple`, `connCritMu_mul_critGrad`, `connBankCandidates`, `connUpdatedBank`,
    `quadMaxInterpSize`, `connGuardedUpdater`.
  - Appendix D  (lines 377–419):
    - Lines 384–399 (Component 1, well-poisedness):
      `isFullyLinearOnBall_of_isLambdaPoised_of_interp`,
      `isFullyLinearOnBall_of_hasLUPartialPivotBound_of_interp`, `CanAddPivotPoint`,
      `connGuardedUpdater_preserves_isFullyLinearOnBall`, `clusterConnStep_isFullyLinearOnBall`.
    - Lines 400–406 (Component 2, additional criticality step): `clusterConnStep`,
      `clusterConnStep_norm_g_ge`.
    - Lines 407–419 (Component 3, sufficient decrease): `clusterConnStep_sufficient_decrease`,
      `clusterConnStep_xNew_mem_closedBall`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ContDiff Gradient InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2606_20498

/-! ### Criticality Step Tolerances and Evaluation Bank -/

/-- Criticality-step gradient threshold `ε_c = r₁ * g_tol` (`r₁ > 1`). -/
noncomputable def connCritGradTol (r₁ gTol : ℝ) : ℝ := r₁ * gTol

lemma connCritGradTol_def (r₁ gTol : ℝ) : connCritGradTol r₁ gTol = r₁ * gTol := rfl

lemma connCritGradTol_pos {r₁ gTol : ℝ} (hr₁ : 0 < r₁) (hg : 0 < gTol) :
    0 < connCritGradTol r₁ gTol :=
  mul_pos hr₁ hg

/-- Criticality-step radius-to-gradient scaling `μ = (r₂ / r₁) * (R_tol / g_tol)`. -/
noncomputable def connCritMu (r₁ r₂ R_tol gTol : ℝ) : ℝ := (r₂ / r₁) * (R_tol / gTol)

lemma connCritMu_def (r₁ r₂ R_tol gTol : ℝ) :
    connCritMu r₁ r₂ R_tol gTol = (r₂ / r₁) * (R_tol / gTol) := rfl

/-- Simplified criticality-step scaling `μ = R_tol / g_tol` corresponding to `r₁ = r₂`. -/
noncomputable def connCritMuSimple (R_tol gTol : ℝ) : ℝ := R_tol / gTol

lemma connCritMuSimple_def (R_tol gTol : ℝ) : connCritMuSimple R_tol gTol = R_tol / gTol := rfl

lemma connCritMu_eq_simple_of_eq {r R_tol gTol : ℝ} (hr : r ≠ 0) :
    connCritMu r r R_tol gTol = connCritMuSimple R_tol gTol := by
  rw [connCritMu_def, connCritMuSimple_def, div_self hr, one_mul]

lemma connCritMu_pos {r₁ r₂ R_tol gTol : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hR : 0 < R_tol) (hg : 0 < gTol) : 0 < connCritMu r₁ r₂ R_tol gTol :=
  mul_pos (div_pos hr₂ hr₁) (div_pos hR hg)

/-- Exact criticality exit relation `μ * ε_c = r₂ * R_tol` when `r₁ ≠ 0` and `g_tol ≠ 0`. -/
theorem connCritMu_mul_critGrad {r₁ r₂ R_tol gTol : ℝ} (hr₁ : r₁ ≠ 0) (hg : gTol ≠ 0) :
    connCritMu r₁ r₂ R_tol gTol * connCritGradTol r₁ gTol = r₂ * R_tol := by
  rw [connCritMu_def, connCritGradTol_def]
  field_simp [hr₁, hg]

/-- Candidate interpolation points filtered from the evaluation bank inside
`Metric.closedBall xc (t * R)`. -/
noncomputable def connBankCandidates {n : ℕ} (bank : List (EuclideanSpace ℝ (Fin n)))
    (xc : EuclideanSpace ℝ (Fin n)) (t R : ℝ) : List (EuclideanSpace ℝ (Fin n)) := by
  classical
  exact bank.filter fun x ↦ decide (x ∈ Metric.closedBall xc (t * R))

lemma connBankCandidates_def {n : ℕ} (bank : List (EuclideanSpace ℝ (Fin n)))
    (xc : EuclideanSpace ℝ (Fin n)) (t R : ℝ) :
    connBankCandidates bank xc t R =
      by
        classical
        exact bank.filter fun x ↦ decide (x ∈ Metric.closedBall xc (t * R)) := rfl

@[simp, grind =]
lemma mem_connBankCandidates_iff {n : ℕ} {bank : List (EuclideanSpace ℝ (Fin n))}
    {xc x : EuclideanSpace ℝ (Fin n)} {t R : ℝ} :
    x ∈ connBankCandidates bank xc t R ↔ x ∈ bank ∧ x ∈ Metric.closedBall xc (t * R) := by
  classical
  rw [connBankCandidates_def, List.mem_filter]
  simp

lemma connBankCandidates_subset_bank {n : ℕ} (bank : List (EuclideanSpace ℝ (Fin n)))
    (xc : EuclideanSpace ℝ (Fin n)) (t R : ℝ) :
    connBankCandidates bank xc t R ⊆ bank :=
  fun _ hx ↦ (mem_connBankCandidates_iff.mp hx).1

lemma connBankCandidates_subset_of_le {n : ℕ} (bank : List (EuclideanSpace ℝ (Fin n)))
    (xc : EuclideanSpace ℝ (Fin n)) {t₁ t₂ R₁ R₂ : ℝ} (hle : t₁ * R₁ ≤ t₂ * R₂) :
    connBankCandidates bank xc t₁ R₁ ⊆ connBankCandidates bank xc t₂ R₂ := by
  intro x hx
  rcases mem_connBankCandidates_iff.mp hx with ⟨hmem, hball⟩
  exact mem_connBankCandidates_iff.mpr ⟨hmem, Metric.closedBall_subset_closedBall hle hball⟩

/-- Evaluation bank updated after a CLUSTER-Conn trust-region step by appending all intermediate
single-cluster evaluation points `res.evalPoints`. -/
def connUpdatedBank {n : ℕ} (bank : List (EuclideanSpace ℝ (Fin n)))
    (res : ClusterStepResult n) : List (EuclideanSpace ℝ (Fin n)) :=
  bank ++ res.evalPoints

lemma connUpdatedBank_def {n : ℕ} (bank : List (EuclideanSpace ℝ (Fin n)))
    (res : ClusterStepResult n) :
    connUpdatedBank bank res = bank ++ res.evalPoints := rfl

@[simp, grind =]
lemma mem_connUpdatedBank_iff {n : ℕ} {bank : List (EuclideanSpace ℝ (Fin n))}
    {res : ClusterStepResult n} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ connUpdatedBank bank res ↔ x ∈ bank ∨ x ∈ res.evalPoints :=
  List.mem_append

lemma subset_connUpdatedBank {n : ℕ} (bank : List (EuclideanSpace ℝ (Fin n)))
    (res : ClusterStepResult n) :
    bank ⊆ connUpdatedBank bank res :=
  List.subset_append_left bank res.evalPoints

lemma evalPoints_subset_connUpdatedBank {n : ℕ} (bank : List (EuclideanSpace ℝ (Fin n)))
    (res : ClusterStepResult n) :
    res.evalPoints ⊆ connUpdatedBank bank res :=
  List.subset_append_right bank res.evalPoints

/-! ### Underdetermined Poisedness-to-Full-Linearity Theorem -/

private lemma differentiable_sub_quadEval {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_diff : Differentiable ℝ f) (q : CenteredQuadPoly n) :
    Differentiable ℝ (fun y ↦ f y - q.eval y) :=
  hf_diff.sub fun y ↦ (q.hasGradientAt_eval y).differentiableAt

private lemma gradient_sub_quadEval {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_diff : Differentiable ℝ f) (q : CenteredQuadPoly n) (z : EuclideanSpace ℝ (Fin n)) :
    gradient (fun w ↦ f w - q.eval w) z =
      gradient f z - (q.g + hessCLM q.H (z - q.xc)) := by
  have hfd : HasGradientAt (fun w ↦ f w - q.eval w)
      (gradient f z - (q.g + hessCLM q.H (z - q.xc))) z := by
    change HasFDerivAt (fun w ↦ f w - q.eval w)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)))
        (gradient f z - (q.g + hessCLM q.H (z - q.xc)))) z
    rw [map_sub]
    exact (hf_diff z).hasGradientAt.sub (q.hasGradientAt_eval z)
  exact hfd.gradient

private lemma lipschitzWith_gradient_sub_quadEval {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {L : ℝ≥0} {M_H : ℝ} (hf_diff : Differentiable ℝ f)
    (hf_lip : LipschitzWith L (gradient f)) (q : CenteredQuadPoly n)
    (hH : ‖hessCLM q.H‖ ≤ M_H) :
    LipschitzWith (L + Real.toNNReal M_H) (gradient (fun y ↦ f y - q.eval y)) := by
  have hM_nonneg : 0 ≤ M_H := (norm_nonneg (hessCLM q.H)).trans hH
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, gradient_sub_quadEval hf_diff q x, gradient_sub_quadEval hf_diff q y]
  have hrearr :
      (gradient f x - (q.g + hessCLM q.H (x - q.xc))) -
        (gradient f y - (q.g + hessCLM q.H (y - q.xc))) =
      (gradient f x - gradient f y) - hessCLM q.H (x - y) := by
    simp only [map_sub]; abel
  have h1 : ‖gradient f x - gradient f y‖ ≤ (L : ℝ) * ‖x - y‖ := by
    simpa [dist_eq_norm] using hf_lip.dist_le_mul x y
  have h2 : ‖hessCLM q.H (x - y)‖ ≤ M_H * ‖x - y‖ :=
    (ContinuousLinearMap.le_opNorm (hessCLM q.H) (x - y)).trans
      (mul_le_mul_of_nonneg_right hH (norm_nonneg (x - y)))
  calc ‖(gradient f x - (q.g + hessCLM q.H (x - q.xc))) -
          (gradient f y - (q.g + hessCLM q.H (y - q.xc)))‖
      = ‖(gradient f x - gradient f y) - hessCLM q.H (x - y)‖ := by rw [hrearr]
    _ ≤ ‖gradient f x - gradient f y‖ + ‖hessCLM q.H (x - y)‖ := norm_sub_le _ _
    _ ≤ (L : ℝ) * ‖x - y‖ + M_H * ‖x - y‖ := add_le_add h1 h2
    _ = ((L + Real.toNNReal M_H : ℝ≥0) : ℝ) * dist x y := by
        rw [NNReal.coe_add, Real.coe_toNNReal M_H hM_nonneg, dist_eq_norm]; ring

/-- **Underdetermined poisedness implies full linearity**: if `X` (`m` points) is `Λ`-poised on
`Metric.closedBall q.xc R` (`0 < R`), `f` is differentiable with `L`-Lipschitz gradient, `q`
interpolates `f` on `X`, and `‖hessCLM q.H‖ ≤ M_H`, then `q` is fully linear on
`Metric.closedBall q.xc R` with explicit constants `2 * m * Λ * (L + M_H)` and
`10 * m * Λ * (L + M_H)`. -/
theorem isFullyLinearOnBall_of_isLambdaPoised_of_interp {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {X : Fin m → EuclideanSpace ℝ (Fin n)}
    {q : CenteredQuadPoly n} {R Λ M_H : ℝ} {L : ℝ≥0}
    (hR : 0 < R) (hf_diff : Differentiable ℝ f) (hf_lip : LipschitzWith L (gradient f))
    (hpoised : IsLambdaPoised X q.xc R Λ) (hinterp : ∀ j, q.eval (X j) = f (X j))
    (hH : ‖hessCLM q.H‖ ≤ M_H) :
    IsFullyLinearOnBall f q R
      (2 * (m : ℝ) * Λ * ((L : ℝ) + M_H)) (10 * (m : ℝ) * Λ * ((L : ℝ) + M_H)) := by
  obtain ⟨l, hl⟩ := hpoised
  have hM_nonneg : 0 ≤ M_H := (norm_nonneg (hessCLM q.H)).trans hH
  have hΛ : 0 ≤ Λ := zero_le_one.trans hl.one_le_lambda
  have hball_l : ∀ i, ∀ y ∈ Metric.closedBall (l i).xc R, |(l i).eval y| ≤ Λ := by
    intro i y hy; rw [hl.1 i] at hy; exact hl.2.2.2.2 i y hy
  let r : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ f y - q.eval y
  have hr_diff : Differentiable ℝ r := differentiable_sub_quadEval hf_diff q
  have hr_lip : LipschitzWith (L + Real.toNNReal M_H) (gradient r) :=
    lipschitzWith_gradient_sub_quadEval hf_diff hf_lip q hH
  have hr_X : ∀ i : Fin m, r (X i) = 0 := fun i ↦ sub_eq_zero.mpr (hinterp i).symm
  have hsym0 : ((0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsSymmetric := fun _ _ ↦ by simp
  intro s hs
  set x : EuclideanSpace ℝ (Fin n) := q.xc + s
  have hx_mem : x ∈ Metric.closedBall q.xc R := by
    rwa [mem_closedBall_iff_norm, add_sub_cancel_left]
  let px : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ r x + ⟪gradient r x, y - x⟫_ℝ
  have hpx_eq : px = (lagrangeInterpPoly px X q.xc l).eval := by
    ext y
    rw [eval_lagrangeInterpPoly px X q.xc l hl.1 y]
    have hy : px y = (r x + ⟪gradient r x, q.xc - x⟫_ℝ) + ⟪gradient r x, y - q.xc⟫_ℝ := by
      have hsub : y - x = (q.xc - x) + (y - q.xc) := by abel
      simp only [px]; rw [hsub, inner_add_right]; ring
    rw [hy, hl.2.2.2.1 (r x + ⟪gradient r x, q.xc - x⟫_ℝ) (gradient r x) y]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (r x + ⟪gradient r x, q.xc - x⟫_ℝ) + ⟪gradient r x, X i - q.xc⟫_ℝ = px (X i) := by
      have hsub : X i - x = (q.xc - x) + (X i - q.xc) := by abel
      simp only [px]; rw [hsub, inner_add_right]; ring
    rw [hi]
  have hpx_qm : px = Optimization.quadraticModel (r x) (gradient r x) 0 x :=
    funext fun y ↦ (Optimization.quadraticModel_zero_operator (r x) (gradient r x) x y).symm
  have hgrad_px : gradient px x = gradient r x := by
    rw [hpx_qm, Optimization.gradient_quadraticModel (r x) (gradient r x) hsym0 x x,
      sub_self, map_zero, add_zero]
  have hrem_i : ∀ i : Fin m, |px (X i)| ≤ 2 * ((L : ℝ) + M_H) * R ^ 2 := fun i ↦ by
    have hXi : ‖X i - q.xc‖ ≤ R := mem_closedBall_iff_norm.mp (hl.2.1 i)
    have hXi_dist : ‖X i - x‖ ≤ 2 * R := by
      have hsub : X i - x = (X i - q.xc) - s := by simp only [x]; abel
      calc ‖X i - x‖ = ‖(X i - q.xc) - s‖ := by rw [hsub]
        _ ≤ ‖X i - q.xc‖ + ‖s‖ := norm_sub_le _ _
        _ ≤ 2 * R := by linarith
    have hsq : ‖X i - x‖ ^ 2 ≤ 4 * R ^ 2 := by nlinarith [norm_nonneg (X i - x)]
    have hsub0 : |r (X i) - px (X i)| = |px (X i)| := by rw [hr_X i, zero_sub, abs_neg]
    calc |px (X i)| = |r (X i) - px (X i)| := hsub0.symm
      _ ≤ (((L + Real.toNNReal M_H : ℝ≥0) : ℝ) / 2) * ‖X i - x‖ ^ 2 :=
          abs_sub_firstOrderTaylor_le hr_diff hr_lip x (X i)
      _ ≤ (((L : ℝ) + M_H) / 2) * (4 * R ^ 2) := by
          rw [NNReal.coe_add, Real.coe_toNNReal M_H hM_nonneg]
          exact mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 2 * ((L : ℝ) + M_H) * R ^ 2 := by ring
  refine ⟨?_, ?_⟩
  · rw [CenteredQuadPoly.gradient_eval, ← gradient_sub_quadEval hf_diff q x, ← hgrad_px, hpx_eq,
      gradient_eval_lagrangeInterpPoly px X q.xc l hl.1 x]
    calc ‖∑ i, px (X i) • gradient (l i).eval x‖
        ≤ ∑ i, ‖px (X i) • gradient (l i).eval x‖ := norm_sum_le _ _
      _ = ∑ i, |px (X i)| * ‖gradient (l i).eval x‖ :=
          Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ _i : Fin m, (2 * ((L : ℝ) + M_H) * R ^ 2) * (5 * Λ / R) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hgi := norm_gradient_le_of_ball_bound (l i) hR (hball_l i) hs
          rw [hl.1 i] at hgi
          exact mul_le_mul (hrem_i i) hgi (norm_nonneg _) (by positivity)
      _ = 10 * (m : ℝ) * Λ * ((L : ℝ) + M_H) * R := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hR.ne']; ring
  · change |r x| ≤ _
    have hrx : r x = px x := by simp [px]
    rw [hrx, hpx_eq, eval_lagrangeInterpPoly px X q.xc l hl.1 x]
    calc |∑ i, px (X i) * (l i).eval x|
        ≤ ∑ i, |px (X i) * (l i).eval x| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, |px (X i)| * |(l i).eval x| :=
          Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
      _ ≤ ∑ _i : Fin m, (2 * ((L : ℝ) + M_H) * R ^ 2) * Λ :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul (hrem_i i) (hl.2.2.2.2 i x hx_mem) (abs_nonneg _) (by positivity)
      _ = 2 * (m : ℝ) * Λ * ((L : ℝ) + M_H) * R ^ 2 := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

/-- **LU partial-pivoting full-linearity theorem for quadratic interpolants**: if `X` (`m` points)
lies in `Metric.closedBall q.xc R` (`0 < R`) and has scaled quadratic Vandermonde pivots `≥ τ > 0`,
and `q` interpolates `f` on `X` with `‖hessCLM q.H‖ ≤ M_H`, then `q` is fully linear on
`Metric.closedBall q.xc R` with dimension-only poisedness constant `luPoisedConst n τ`. -/
theorem isFullyLinearOnBall_of_hasLUPartialPivotBound_of_interp {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {X : Fin m → EuclideanSpace ℝ (Fin n)}
    {q : CenteredQuadPoly n} {R τ M_H : ℝ} {L : ℝ≥0}
    {cols : Fin m ↪ QuadMonomialIdx n} (hR : 0 < R) (hτ : 0 < τ)
    (hf_diff : Differentiable ℝ f) (hf_lip : LipschitzWith L (gradient f))
    (hX : ∀ i, X i ∈ Metric.closedBall q.xc R) (hconst : ∃ j, cols j = Sum.inl ())
    (hlin : ∀ d : Fin n, ∃ j, cols j = Sum.inr (Sum.inl d))
    (hlu : HasLUPartialPivotBound (scaledVandermonde q.xc R X cols) τ)
    (hinterp : ∀ j, q.eval (X j) = f (X j)) (hH : ‖hessCLM q.H‖ ≤ M_H) :
    IsFullyLinearOnBall f q R
      (2 * (m : ℝ) * luPoisedConst n τ * ((L : ℝ) + M_H))
      (10 * (m : ℝ) * luPoisedConst n τ * ((L : ℝ) + M_H)) :=
  isFullyLinearOnBall_of_isLambdaPoised_of_interp hR hf_diff hf_lip
    (isLambdaPoised_luPoisedConst_of_hasLUPartialPivotBound hR hτ hX hconst hlin hlu)
    hinterp hH

/-! ### Guarded CLUSTER-Conn Intermediate Model Updater -/

/-- Dimension of the quadratic polynomial interpolation space `(n + 1)(n + 2) / 2` in `ℝ^n`. -/
def quadMaxInterpSize (n : ℕ) : ℕ := (n + 1) * (n + 2) / 2

lemma quadMaxInterpSize_def (n : ℕ) : quadMaxInterpSize n = (n + 1) * (n + 2) / 2 := rfl

lemma quadMaxInterpSize_eq_card (n : ℕ) :
    quadMaxInterpSize n = Fintype.card (QuadMonomialIdx n) :=
  (card_quadMonomialIdx n).symm

/-- Acceptance condition for updating the quadratic model with candidate point `xCand` during a
CLUSTER-Conn trust-region loop: `X` is underdetermined (`m < (n + 1)(n + 2) / 2`), `xCand` lies
in `Metric.closedBall xc R`, and `augPoints X xCand` admits a scaled Vandermonde partial-pivoted
LU factorization with all pivots `≥ τ`. -/
def CanAddPivotPoint {n m : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin n))
    (xc : EuclideanSpace ℝ (Fin n)) (R τ : ℝ) (xCand : EuclideanSpace ℝ (Fin n)) : Prop :=
  m < quadMaxInterpSize n ∧
    xCand ∈ Metric.closedBall xc R ∧
    ∃ cols : Fin (m + 1) ↪ QuadMonomialIdx n,
      (∃ j, cols j = Sum.inl ()) ∧
        (∀ d : Fin n, ∃ j, cols j = Sum.inr (Sum.inl d)) ∧
        HasLUPartialPivotBound (scaledVandermonde xc R (augPoints X xCand) cols) τ

lemma canAddPivotPoint_def {n m : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin n))
    (xc : EuclideanSpace ℝ (Fin n)) (R τ : ℝ) (xCand : EuclideanSpace ℝ (Fin n)) :
    CanAddPivotPoint X xc R τ xCand =
      (m < quadMaxInterpSize n ∧
        xCand ∈ Metric.closedBall xc R ∧
        ∃ cols : Fin (m + 1) ↪ QuadMonomialIdx n,
          (∃ j, cols j = Sum.inl ()) ∧
            (∀ d : Fin n, ∃ j, cols j = Sum.inr (Sum.inl d)) ∧
            HasLUPartialPivotBound (scaledVandermonde xc R (augPoints X xCand) cols) τ) := rfl

/-- Guarded intermediate quadratic model updater for CLUSTER-Conn: applies `frobUpdateQuadPoly`
iff `CanAddPivotPoint X q.xc R τ xCand` holds and the updated Hessian satisfies the uniform
operator-norm bound `‖hessCLM q'.H‖ ≤ M_H`; otherwise skips the update and returns `q`. -/
noncomputable def connGuardedUpdater {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin n)) (R τ M_H : ℝ)
    (xCand : EuclideanSpace ℝ (Fin n)) (q : CenteredQuadPoly n) : CenteredQuadPoly n := by
  classical
  exact if CanAddPivotPoint X q.xc R τ xCand ∧
      ‖hessCLM (frobUpdateQuadPoly f X xCand q).H‖ ≤ M_H then
    frobUpdateQuadPoly f X xCand q
  else
    q

lemma connGuardedUpdater_def {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin n)) (R τ M_H : ℝ)
    (xCand : EuclideanSpace ℝ (Fin n)) (q : CenteredQuadPoly n) :
    connGuardedUpdater f X R τ M_H xCand q =
      by
        classical
        exact if CanAddPivotPoint X q.xc R τ xCand ∧
            ‖hessCLM (frobUpdateQuadPoly f X xCand q).H‖ ≤ M_H then
          frobUpdateQuadPoly f X xCand q
        else
          q := rfl

/-- When `m ≥ (n + 1)(n + 2) / 2` (so `q` is already fully determined by `X`),
`connGuardedUpdater` skips the intermediate model update. -/
theorem connGuardedUpdater_of_max_interp_le {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin n)) (R τ M_H : ℝ)
    (hm : quadMaxInterpSize n ≤ m) (xCand : EuclideanSpace ℝ (Fin n)) (q : CenteredQuadPoly n) :
    connGuardedUpdater f X R τ M_H xCand q = q := by
  classical
  rw [connGuardedUpdater_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h.1.1 (Nat.not_lt.mpr hm)

/-- `connGuardedUpdater` preserves the trust-region center `q.xc`. -/
@[simp, grind =]
theorem connGuardedUpdater_xc {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin n)) (R τ M_H : ℝ)
    (xCand : EuclideanSpace ℝ (Fin n)) (q : CenteredQuadPoly n) :
    (connGuardedUpdater f X R τ M_H xCand q).xc = q.xc := by
  classical
  rw [connGuardedUpdater_def]
  split_ifs
  · exact frobUpdateQuadPoly_xc f X xCand q
  · rfl

/-- `connGuardedUpdater` preserves the center value `q.c`. -/
@[simp, grind =]
theorem connGuardedUpdater_c {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Fin m → EuclideanSpace ℝ (Fin n)) (R τ M_H : ℝ)
    (xCand : EuclideanSpace ℝ (Fin n)) (q : CenteredQuadPoly n) :
    (connGuardedUpdater f X R τ M_H xCand q).c = q.c := by
  classical
  rw [connGuardedUpdater_def]
  split_ifs
  · exact frobUpdateQuadPoly_c f X xCand q
  · rfl

/-- If `q` already interpolates `f` on `X`, then `connGuardedUpdater f X R τ M_H xCand q` still
interpolates `f` on `X`. -/
theorem connGuardedUpdater_interp_X {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Fin m → EuclideanSpace ℝ (Fin n)} {R τ M_H : ℝ}
    {xCand : EuclideanSpace ℝ (Fin n)} {q : CenteredQuadPoly n}
    (hOld : ∀ j : Fin m, q.eval (X j) = f (X j)) :
    ∀ j : Fin m, (connGuardedUpdater f X R τ M_H xCand q).eval (X j) = f (X j) := by
  classical
  intro j
  rw [connGuardedUpdater_def]
  split_ifs with hcond
  · by_cases hfeas : ∃ (Δg : EuclideanSpace ℝ (Fin n)) (ΔH : Matrix (Fin n) (Fin n) ℝ),
        ΔH.IsSymm ∧ IsFrobUpdateFeasible q.xc X xCand (f xCand - q.eval xCand) 0 Δg ΔH
    · exact (frobUpdateQuadPoly_spec hOld hfeas).1 j
    · have hnofeas : frobUpdateQuadPoly f X xCand q = q := by
        rw [frobUpdateQuadPoly_def, dite_eq_right_of_eq_false (eq_false hfeas)]
      rw [hnofeas]
      exact hOld j
  · exact hOld j

/-- **Guarded updater preserves full linearity and Hessian bound**: if `q` interpolates `f` on `X`,
satisfies `‖hessCLM q.H‖ ≤ M_H`, and is `(κef, κeg)`-fully linear on `Metric.closedBall q.xc R`
with `κef ≥ 2 * quadMaxInterpSize n * luPoisedConst n τ * (L + M_H)` and
`κeg ≥ 10 * quadMaxInterpSize n * luPoisedConst n τ * (L + M_H)`, then `connGuardedUpdater`
preserves both full linearity with the same constants `(κef, κeg)` and `‖hessCLM ·.H‖ ≤ M_H`. -/
theorem connGuardedUpdater_preserves_isFullyLinearOnBall {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {X : Fin m → EuclideanSpace ℝ (Fin n)}
    {R τ M_H κef κeg : ℝ} {L : ℝ≥0} {xCand : EuclideanSpace ℝ (Fin n)} {q : CenteredQuadPoly n}
    (hR : 0 < R) (hτ : 0 < τ)
    (hf_diff : Differentiable ℝ f) (hf_lip : LipschitzWith L (gradient f))
    (hX : ∀ i, X i ∈ Metric.closedBall q.xc R)
    (hkef : 2 * (quadMaxInterpSize n : ℝ) * luPoisedConst n τ * ((L : ℝ) + M_H) ≤ κef)
    (hkeg : 10 * (quadMaxInterpSize n : ℝ) * luPoisedConst n τ * ((L : ℝ) + M_H) ≤ κeg)
    (hOld : ∀ j : Fin m, q.eval (X j) = f (X j))
    (hH : ‖hessCLM q.H‖ ≤ M_H) (hfl : IsFullyLinearOnBall f q R κef κeg) :
    IsFullyLinearOnBall f (connGuardedUpdater f X R τ M_H xCand q) R κef κeg ∧
      ‖hessCLM (connGuardedUpdater f X R τ M_H xCand q).H‖ ≤ M_H := by
  classical
  rw [connGuardedUpdater_def]
  split_ifs with hcond
  · rcases hcond with ⟨⟨hm_lt, hxCand_ball, cols, hconst, hlin, hlu⟩, hH'⟩
    have hM_nonneg : 0 ≤ M_H := (norm_nonneg (hessCLM q.H)).trans hH
    have hΛ_nonneg : 0 ≤ luPoisedConst n τ := (luPoisedConst_pos n hτ).le
    by_cases hfeas : ∃ (Δg : EuclideanSpace ℝ (Fin n)) (ΔH : Matrix (Fin n) (Fin n) ℝ),
        ΔH.IsSymm ∧ IsFrobUpdateFeasible q.xc X xCand (f xCand - q.eval xCand) 0 Δg ΔH
    · have hspec := frobUpdateQuadPoly_spec hOld hfeas
      have hX_aug : ∀ i : Fin (m + 1), augPoints X xCand i ∈ Metric.closedBall q.xc R := by
        intro i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simpa only [augPoints_last] using hxCand_ball
        · simpa only [augPoints_castSucc] using hX j
      have hinterp_aug : ∀ i : Fin (m + 1),
          (frobUpdateQuadPoly f X xCand q).eval (augPoints X xCand i) =
            f (augPoints X xCand i) := by
        intro i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simpa only [augPoints_last] using hspec.2.1
        · simpa only [augPoints_castSucc] using hspec.1 j
      have hxc_eq : (frobUpdateQuadPoly f X xCand q).xc = q.xc :=
        frobUpdateQuadPoly_xc f X xCand q
      have hfl_raw := isFullyLinearOnBall_of_hasLUPartialPivotBound_of_interp hR hτ
        hf_diff hf_lip (by simpa only [hxc_eq] using hX_aug) hconst hlin
        (by simpa only [hxc_eq] using hlu) hinterp_aug hH'
      have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ (quadMaxInterpSize n : ℝ) :=
        Nat.cast_le.mpr hm_lt
      have hkef_step : 2 * ((m + 1 : ℕ) : ℝ) * luPoisedConst n τ * ((L : ℝ) + M_H) ≤ κef := by
        refine le_trans ?_ hkef
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm1_le zero_le_two) hΛ_nonneg)
          (by positivity)
      have hkeg_step : 10 * ((m + 1 : ℕ) : ℝ) * luPoisedConst n τ * ((L : ℝ) + M_H) ≤ κeg := by
        refine le_trans ?_ hkeg
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hm1_le (by norm_num)) hΛ_nonneg)
          (by positivity)
      exact ⟨hfl_raw.mono hkef_step hkeg_step, hH'⟩
    · have hnofeas : frobUpdateQuadPoly f X xCand q = q := by
        rw [frobUpdateQuadPoly_def, dite_eq_right_of_eq_false (eq_false hfeas)]
      rw [hnofeas]
      exact ⟨hfl, hH⟩
  · exact ⟨hfl, hH⟩

/-! ### Full CLUSTER-Conn Trust-Region Step and Step-Level Guarantees -/

/-- Criticality gradient fallback selector for CLUSTER-Conn: reverts to `(xPotOrig, q₀)` when
`‖qCand.g‖ < a * min εc (μ⁻¹ * R)`. -/
noncomputable def clusterConnCritSelect {n : ℕ} (xPotOrig xCand : EuclideanSpace ℝ (Fin n))
    (q₀ qCand : CenteredQuadPoly n) (R εc μ a : ℝ) :
    EuclideanSpace ℝ (Fin n) × CenteredQuadPoly n × Bool := by
  classical
  exact if ‖qCand.g‖ < a * min εc (μ⁻¹ * R) then
    (xPotOrig, q₀, true)
  else
    (xCand, qCand, false)

/-- Cauchy sufficient-decrease fallback selector for CLUSTER-Conn: reverts to
`trBallMinimizer q R` when `q.eval q.xc - q.eval xCand ≤ κ₃ * (q.eval q.xc - q.eval x*)`. -/
noncomputable def clusterConnSuffDecSelect {n : ℕ} (xCand : EuclideanSpace ℝ (Fin n))
    (q : CenteredQuadPoly n) (R κ₃ : ℝ) : EuclideanSpace ℝ (Fin n) × Bool := by
  classical
  let xStar := trBallMinimizer q R
  exact if q.eval q.xc - q.eval xCand ≤ κ₃ * (q.eval q.xc - q.eval xStar) then
    (xStar, true)
  else
    (xCand, false)

/-- Output returned by a CLUSTER-Conn trust-region step, bundling the final trial point `xNew`,
final quadratic model `qFinal`, underlying CLUSTER loop result `innerResult`, and flags
indicating whether the criticality or sufficient-decrease safeguards triggered. -/
@[ext]
structure ClusterConnStepResult (n : ℕ) where
  /-- Final trial point returned after the criticality and sufficient-decrease checks. -/
  xNew : EuclideanSpace ℝ (Fin n)
  /-- Final centered quadratic model returned after the criticality check. -/
  qFinal : CenteredQuadPoly n
  /-- Underlying `clusterStepWithUpdater` result prior to the CLUSTER-Conn outer checks. -/
  innerResult : ClusterStepResult n
  /-- Whether the criticality gradient check `‖qFinal.g‖ < a * min εc (μ⁻¹ * R)` reverted to
  `(xPotOrig, q₀)`. -/
  usedCriticalityFallback : Bool
  /-- Whether the Cauchy sufficient-decrease check reverted to `trBallMinimizer qFinal R`. -/
  usedSufficientDecreaseFallback : Bool

/-- **CLUSTER-Conn trust-region step** combining the LU-pivot-guarded CLUSTER loop with the
criticality fallback (`‖qFinal.g‖ < a * min εc (μ⁻¹ * R)`) and the Cauchy sufficient-decrease
fallback (`qFinal(xc) - qFinal(xCand) ≤ κ₃ * (qFinal(xc) - qFinal(x*))`). -/
noncomputable def clusterConnStep {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : ClusterPartition n) (R : ℝ) (xPotOrig xRec : EuclideanSpace ℝ (Fin n))
    (X : Fin m → EuclideanSpace ℝ (Fin n)) (q₀ : CenteredQuadPoly n)
    (κ₁ κ₂ τ M_H εc μ a κ₃ : ℝ) : ClusterConnStepResult n :=
  let inner := clusterStepWithUpdater f P R xPotOrig xRec q₀ κ₁ κ₂
    (connGuardedUpdater f X R τ M_H)
  let crit := clusterConnCritSelect xPotOrig inner.xNew q₀ inner.qFinal R εc μ a
  let suff := clusterConnSuffDecSelect crit.1 crit.2.1 R κ₃
  { xNew := suff.1
    qFinal := crit.2.1
    innerResult := inner
    usedCriticalityFallback := crit.2.2
    usedSufficientDecreaseFallback := suff.2 }

lemma clusterConnStep_def {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : ClusterPartition n) (R : ℝ) (xPotOrig xRec : EuclideanSpace ℝ (Fin n))
    (X : Fin m → EuclideanSpace ℝ (Fin n)) (q₀ : CenteredQuadPoly n)
    (κ₁ κ₂ τ M_H εc μ a κ₃ : ℝ) :
    clusterConnStep f P R xPotOrig xRec X q₀ κ₁ κ₂ τ M_H εc μ a κ₃ =
      let inner := clusterStepWithUpdater f P R xPotOrig xRec q₀ κ₁ κ₂
        (connGuardedUpdater f X R τ M_H)
      let crit := clusterConnCritSelect xPotOrig inner.xNew q₀ inner.qFinal R εc μ a
      let suff := clusterConnSuffDecSelect crit.1 crit.2.1 R κ₃
      { xNew := suff.1
        qFinal := crit.2.1
        innerResult := inner
        usedCriticalityFallback := crit.2.2
        usedSufficientDecreaseFallback := suff.2 } := rfl

/-- `clusterConnStep` leaves the trust-region center `q₀.xc` unchanged. -/
@[simp, grind =]
theorem clusterConnStep_xc {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : ClusterPartition n) (R : ℝ) (xPotOrig xRec : EuclideanSpace ℝ (Fin n))
    (X : Fin m → EuclideanSpace ℝ (Fin n)) (q₀ : CenteredQuadPoly n)
    (κ₁ κ₂ τ M_H εc μ a κ₃ : ℝ) :
    (clusterConnStep f P R xPotOrig xRec X q₀ κ₁ κ₂ τ M_H εc μ a κ₃).qFinal.xc = q₀.xc := by
  classical
  rw [clusterConnStep_def]
  dsimp only [clusterConnCritSelect]
  split_ifs
  · rfl
  · exact clusterStepWithUpdater_xc f P R xPotOrig xRec q₀ κ₁ κ₂
      (fun x q ↦ connGuardedUpdater_xc f X R τ M_H x q)

/-- `clusterConnStep` leaves the center model value `q₀.c` unchanged. -/
@[simp, grind =]
theorem clusterConnStep_c {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : ClusterPartition n) (R : ℝ) (xPotOrig xRec : EuclideanSpace ℝ (Fin n))
    (X : Fin m → EuclideanSpace ℝ (Fin n)) (q₀ : CenteredQuadPoly n)
    (κ₁ κ₂ τ M_H εc μ a κ₃ : ℝ) :
    (clusterConnStep f P R xPotOrig xRec X q₀ κ₁ κ₂ τ M_H εc μ a κ₃).qFinal.c = q₀.c := by
  classical
  rw [clusterConnStep_def]
  dsimp only [clusterConnCritSelect]
  split_ifs
  · rfl
  · exact clusterStepWithUpdater_c f P R xPotOrig xRec q₀ κ₁ κ₂
      (fun x q ↦ connGuardedUpdater_c f X R τ M_H x q)

/-- **Closed-ball containment for CLUSTER-Conn**: whenever `0 ≤ R`, `xRec = q₀.xc`, and
`xPotOrig ∈ Metric.closedBall q₀.xc R`, the returned trial point `xNew` lies inside
`Metric.closedBall q₀.xc R`. -/
theorem clusterConnStep_xNew_mem_closedBall {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : ClusterPartition n) {R : ℝ} (hR : 0 ≤ R) {xPotOrig xRec : EuclideanSpace ℝ (Fin n)}
    (X : Fin m → EuclideanSpace ℝ (Fin n)) (q₀ : CenteredQuadPoly n)
    (κ₁ κ₂ τ M_H εc μ a κ₃ : ℝ)
    (hxRec : xRec = q₀.xc) (hxPot : xPotOrig ∈ Metric.closedBall q₀.xc R) :
    (clusterConnStep f P R xPotOrig xRec X q₀ κ₁ κ₂ τ M_H εc μ a κ₃).xNew ∈
      Metric.closedBall q₀.xc R := by
  classical
  have hinner := (clusterStepWithUpdater_mem_closedBall f P R q₀ κ₁ κ₂
    (fun x _ q hq ↦ (connGuardedUpdater_xc f X R τ M_H x q).trans hq) hxRec hxPot).2.2.2
  have hxc : (clusterConnStep f P R xPotOrig xRec X q₀ κ₁ κ₂ τ M_H εc μ a κ₃).qFinal.xc = q₀.xc :=
    clusterConnStep_xc f P R xPotOrig xRec X q₀ κ₁ κ₂ τ M_H εc μ a κ₃
  rw [clusterConnStep_def] at hxc ⊢
  dsimp only [clusterConnSuffDecSelect] at hxc ⊢
  split_ifs with hsuff
  · rw [← hxc]
    exact trBallMinimizer_mem_closedBall _ hR
  · dsimp only [clusterConnCritSelect]
    split_ifs
    · exact hxPot
    · exact hinner

/-- **Component 1 (Preservation of well-poisedness / full linearity and Hessian bound)**: if `q₀`
interpolates `f` on `X`, satisfies `‖hessCLM q₀.H‖ ≤ M_H`, and is `(κef, κeg)`-fully linear on
`Metric.closedBall q₀.xc R` with `κef ≥ 2 * quadMaxInterpSize n * luPoisedConst n τ * (L + M_H)`
and `κeg ≥ 10 * quadMaxInterpSize n * luPoisedConst n τ * (L + M_H)`, then `qFinal` returned by
`clusterConnStep` is `(κef, κeg)`-fully linear on `Metric.closedBall q₀.xc R` and satisfies
`‖hessCLM qFinal.H‖ ≤ M_H`. -/
theorem clusterConnStep_isFullyLinearOnBall {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (P : ClusterPartition n) {R : ℝ}
    (xPotOrig xRec : EuclideanSpace ℝ (Fin n)) {X : Fin m → EuclideanSpace ℝ (Fin n)}
    {q₀ : CenteredQuadPoly n} (κ₁ κ₂ : ℝ) {τ M_H κef κeg : ℝ} (εc μ a κ₃ : ℝ) {L : ℝ≥0}
    (hR : 0 < R) (hτ : 0 < τ)
    (hf_diff : Differentiable ℝ f) (hf_lip : LipschitzWith L (gradient f))
    (hX : ∀ i, X i ∈ Metric.closedBall q₀.xc R)
    (hkef : 2 * (quadMaxInterpSize n : ℝ) * luPoisedConst n τ * ((L : ℝ) + M_H) ≤ κef)
    (hkeg : 10 * (quadMaxInterpSize n : ℝ) * luPoisedConst n τ * ((L : ℝ) + M_H) ≤ κeg)
    (hOld : ∀ j : Fin m, q₀.eval (X j) = f (X j))
    (hH : ‖hessCLM q₀.H‖ ≤ M_H) (hfl : IsFullyLinearOnBall f q₀ R κef κeg) :
    let res := clusterConnStep f P R xPotOrig xRec X q₀ κ₁ κ₂ τ M_H εc μ a κ₃
    IsFullyLinearOnBall f res.qFinal R κef κeg ∧ ‖hessCLM res.qFinal.H‖ ≤ M_H := by
  classical
  let S : Set (CenteredQuadPoly n) :=
    {q | q.xc = q₀.xc ∧ (∀ j : Fin m, q.eval (X j) = f (X j)) ∧
      IsFullyLinearOnBall f q R κef κeg ∧ ‖hessCLM q.H‖ ≤ M_H}
  have hq₀S : q₀ ∈ S := ⟨rfl, hOld, hfl, hH⟩
  have hstep : ∀ x ∈ (clusterStepWithUpdater f P R xPotOrig xRec q₀ κ₁ κ₂
      (connGuardedUpdater f X R τ M_H)).evalPoints,
      ∀ q ∈ S, connGuardedUpdater f X R τ M_H x q ∈ S := by
    intro x _ q hq
    rcases hq with ⟨hxc_q, hinterp_q, hfl_q, hH_q⟩
    have hX_q : ∀ i, X i ∈ Metric.closedBall q.xc R := fun i ↦ by rw [hxc_q]; exact hX i
    obtain ⟨hfl_next, hH_next⟩ :=
      connGuardedUpdater_preserves_isFullyLinearOnBall hR hτ hf_diff hf_lip hX_q
        hkef hkeg hinterp_q hH_q hfl_q
    exact ⟨(connGuardedUpdater_xc f X R τ M_H x q).trans hxc_q,
      connGuardedUpdater_interp_X hinterp_q, hfl_next, hH_next⟩
  have hinnerS := clusterStepWithUpdater_qFinal_mem hq₀S hstep
  dsimp only
  rw [clusterConnStep_def]
  dsimp only [clusterConnCritSelect]
  split_ifs
  · exact ⟨hfl, hH⟩
  · exact ⟨hinnerS.2.2.1, hinnerS.2.2.2⟩

/-- Uniform Hessian operator-norm bound `‖hessCLM qFinal.H‖ ≤ M_H` for `clusterConnStep`
whenever `‖hessCLM q₀.H‖ ≤ M_H`. -/
theorem clusterConnStep_norm_hessCLM_le {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : ClusterPartition n) (R : ℝ) (xPotOrig xRec : EuclideanSpace ℝ (Fin n))
    (X : Fin m → EuclideanSpace ℝ (Fin n)) {q₀ : CenteredQuadPoly n}
    (κ₁ κ₂ τ M_H εc μ a κ₃ : ℝ) (hH : ‖hessCLM q₀.H‖ ≤ M_H) :
    ‖hessCLM (clusterConnStep f P R xPotOrig xRec X q₀ κ₁ κ₂ τ M_H εc μ a κ₃).qFinal.H‖ ≤ M_H := by
  classical
  let S : Set (CenteredQuadPoly n) := {q | ‖hessCLM q.H‖ ≤ M_H}
  have hstep : ∀ x ∈ (clusterStepWithUpdater f P R xPotOrig xRec q₀ κ₁ κ₂
      (connGuardedUpdater f X R τ M_H)).evalPoints,
      ∀ q ∈ S, connGuardedUpdater f X R τ M_H x q ∈ S := by
    intro x _ q hq
    change ‖hessCLM (connGuardedUpdater f X R τ M_H x q).H‖ ≤ M_H
    rw [connGuardedUpdater_def]
    split_ifs with hcond
    · exact hcond.2
    · exact hq
  have hinnerS := clusterStepWithUpdater_qFinal_mem (S := S) hH hstep
  rw [clusterConnStep_def]
  dsimp only [clusterConnCritSelect]
  split_ifs
  · exact hH
  · exact hinnerS

/-- **Component 2 (Additional criticality guarantee)**: if the incoming model satisfies
`‖q₀.g‖ ≥ a * min εc (μ⁻¹ * R)`, then the model `qFinal` returned by `clusterConnStep` still
satisfies `‖qFinal.g‖ ≥ a * min εc (μ⁻¹ * R)`. -/
theorem clusterConnStep_norm_g_ge {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : ClusterPartition n) (R : ℝ) (xPotOrig xRec : EuclideanSpace ℝ (Fin n))
    (X : Fin m → EuclideanSpace ℝ (Fin n)) {q₀ : CenteredQuadPoly n}
    (κ₁ κ₂ τ M_H εc μ a κ₃ : ℝ)
    (hg₀ : a * min εc (μ⁻¹ * R) ≤ ‖q₀.g‖) :
    a * min εc (μ⁻¹ * R) ≤
      ‖(clusterConnStep f P R xPotOrig xRec X q₀ κ₁ κ₂ τ M_H εc μ a κ₃).qFinal.g‖ := by
  classical
  rw [clusterConnStep_def]
  dsimp only [clusterConnCritSelect]
  split_ifs with hcrit
  · exact hg₀
  · exact not_lt.mp hcrit

/-- **Component 3 (Cauchy sufficient-decrease guarantee)**: for `0 ≤ R`, `0 < κ₃ ≤ 1`, and
`1 ≤ M_H` with `‖hessCLM q₀.H‖ ≤ M_H`, the point `xNew` and model `qFinal` returned by
`clusterConnStep` satisfy both the `κ₃`-fraction trust-region decrease bound and the explicit
Cauchy sufficient decrease bound
`qFinal.eval qFinal.xc - qFinal.eval xNew ≥ (κ₃ / 2) * ‖qFinal.g‖ * min (‖qFinal.g‖ / M_H) R`. -/
theorem clusterConnStep_sufficient_decrease {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : ClusterPartition n) {R : ℝ} (hR : 0 ≤ R) (xPotOrig xRec : EuclideanSpace ℝ (Fin n))
    (X : Fin m → EuclideanSpace ℝ (Fin n)) {q₀ : CenteredQuadPoly n}
    (κ₁ κ₂ τ M_H εc μ a κ₃ : ℝ)
    (hκ₃_pos : 0 < κ₃) (hκ₃_le : κ₃ ≤ 1) (hM_one : 1 ≤ M_H) (hH : ‖hessCLM q₀.H‖ ≤ M_H) :
    let res := clusterConnStep f P R xPotOrig xRec X q₀ κ₁ κ₂ τ M_H εc μ a κ₃
    κ₃ * (res.qFinal.eval res.qFinal.xc - res.qFinal.eval (trBallMinimizer res.qFinal R)) ≤
        res.qFinal.eval res.qFinal.xc - res.qFinal.eval res.xNew ∧
      (κ₃ / 2) * ‖res.qFinal.g‖ * min (‖res.qFinal.g‖ / M_H) R ≤
        res.qFinal.eval res.qFinal.xc - res.qFinal.eval res.xNew := by
  classical
  have hH_final :
      ‖hessCLM (clusterConnStep f P R xPotOrig xRec X q₀ κ₁ κ₂ τ M_H εc μ a κ₃).qFinal.H‖ ≤ M_H :=
    clusterConnStep_norm_hessCLM_le f P R xPotOrig xRec X κ₁ κ₂ τ M_H εc μ a κ₃ hH
  dsimp only
  set res := clusterConnStep f P R xPotOrig xRec X q₀ κ₁ κ₂ τ M_H εc μ a κ₃
  have hM_pos : 0 < M_H := zero_lt_one.trans_le hM_one
  have hopt_nonneg : 0 ≤ res.qFinal.eval res.qFinal.xc -
      res.qFinal.eval (trBallMinimizer res.qFinal R) := by
    rw [res.qFinal.eval_xc]
    exact sub_nonneg.mpr (eval_trBallMinimizer_le_xc res.qFinal hR)
  have hfrac : κ₃ * (res.qFinal.eval res.qFinal.xc -
      res.qFinal.eval (trBallMinimizer res.qFinal R)) ≤
      res.qFinal.eval res.qFinal.xc - res.qFinal.eval res.xNew := by
    have hres_eq : res = clusterConnStep f P R xPotOrig xRec X q₀ κ₁ κ₂ τ M_H εc μ a κ₃ := rfl
    rw [hres_eq, clusterConnStep_def]
    dsimp only [clusterConnSuffDecSelect]
    split_ifs with hsuff
    · dsimp only at *
      have hD0 : 0 ≤ (clusterConnCritSelect xPotOrig
          (clusterStepWithUpdater f P R xPotOrig xRec q₀ κ₁ κ₂
            (connGuardedUpdater f X R τ M_H)).xNew q₀
          (clusterStepWithUpdater f P R xPotOrig xRec q₀ κ₁ κ₂
            (connGuardedUpdater f X R τ M_H)).qFinal R εc μ a).2.1.eval
          (clusterConnCritSelect xPotOrig
            (clusterStepWithUpdater f P R xPotOrig xRec q₀ κ₁ κ₂
              (connGuardedUpdater f X R τ M_H)).xNew q₀
            (clusterStepWithUpdater f P R xPotOrig xRec q₀ κ₁ κ₂
              (connGuardedUpdater f X R τ M_H)).qFinal R εc μ a).2.1.xc -
          (clusterConnCritSelect xPotOrig
            (clusterStepWithUpdater f P R xPotOrig xRec q₀ κ₁ κ₂
              (connGuardedUpdater f X R τ M_H)).xNew q₀
            (clusterStepWithUpdater f P R xPotOrig xRec q₀ κ₁ κ₂
              (connGuardedUpdater f X R τ M_H)).qFinal R εc μ a).2.1.eval
            (trBallMinimizer
              (clusterConnCritSelect xPotOrig
                (clusterStepWithUpdater f P R xPotOrig xRec q₀ κ₁ κ₂
                  (connGuardedUpdater f X R τ M_H)).xNew q₀
                (clusterStepWithUpdater f P R xPotOrig xRec q₀ κ₁ κ₂
                  (connGuardedUpdater f X R τ M_H)).qFinal R εc μ a).2.1 R) := by
        rw [CenteredQuadPoly.eval_xc]
        exact sub_nonneg.mpr (eval_trBallMinimizer_le_xc _ hR)
      nlinarith
    · dsimp only at *
      exact (not_le.mp hsuff).le
  have hcauchy_raw := eval_xc_sub_trBallMinimizer_ge res.qFinal hR
  have hmin_mono : min (‖res.qFinal.g‖ / M_H) R ≤
      min R (‖res.qFinal.g‖ / max ‖hessCLM res.qFinal.H‖ 1) := by
    rw [min_comm]
    refine min_le_min_left R ?_
    exact div_le_div_of_nonneg_left (norm_nonneg _)
      (zero_lt_one.trans_le (le_max_right _ _)) (max_le hH_final hM_one)
  have hcauchy_M : (1 / 2 : ℝ) * ‖res.qFinal.g‖ * min (‖res.qFinal.g‖ / M_H) R ≤
      res.qFinal.eval res.qFinal.xc - res.qFinal.eval (trBallMinimizer res.qFinal R) :=
    (mul_le_mul_of_nonneg_left hmin_mono (by positivity)).trans hcauchy_raw
  refine ⟨hfrac, ?_⟩
  calc (κ₃ / 2) * ‖res.qFinal.g‖ * min (‖res.qFinal.g‖ / M_H) R
      = κ₃ * ((1 / 2 : ℝ) * ‖res.qFinal.g‖ * min (‖res.qFinal.g‖ / M_H) R) := by ring
    _ ≤ κ₃ * (res.qFinal.eval res.qFinal.xc -
          res.qFinal.eval (trBallMinimizer res.qFinal R)) :=
        mul_le_mul_of_nonneg_left hcauchy_M hκ₃_pos.le
    _ ≤ res.qFinal.eval res.qFinal.xc - res.qFinal.eval res.xNew := hfrac

/-- When neither the criticality fallback nor the sufficient-decrease fallback triggers,
`clusterConnStep` returns the exact `(xNew, qFinal)` produced by the underlying guarded CLUSTER
loop. -/
theorem clusterConnStep_eq_inner_of_checks_pass {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : ClusterPartition n) (R : ℝ) (xPotOrig xRec : EuclideanSpace ℝ (Fin n))
    (X : Fin m → EuclideanSpace ℝ (Fin n)) (q₀ : CenteredQuadPoly n)
    (κ₁ κ₂ τ M_H εc μ a κ₃ : ℝ)
    (hcrit :
      ¬(clusterConnStep f P R xPotOrig xRec X q₀ κ₁ κ₂ τ M_H εc μ a κ₃).usedCriticalityFallback)
    (hsuff :
      ¬(clusterConnStep f P R xPotOrig xRec X q₀ κ₁ κ₂ τ M_H εc μ a
        κ₃).usedSufficientDecreaseFallback) :
    let res := clusterConnStep f P R xPotOrig xRec X q₀ κ₁ κ₂ τ M_H εc μ a κ₃
    res.xNew = res.innerResult.xNew ∧ res.qFinal = res.innerResult.qFinal := by
  classical
  dsimp only
  set res := clusterConnStep f P R xPotOrig xRec X q₀ κ₁ κ₂ τ M_H εc μ a κ₃
  have h1 : res.usedCriticalityFallback = false := Bool.eq_false_iff.mpr hcrit
  have h2 : res.usedSufficientDecreaseFallback = false := Bool.eq_false_iff.mpr hsuff
  have hres_def : res = clusterConnStep f P R xPotOrig xRec X q₀ κ₁ κ₂ τ M_H εc μ a κ₃ := rfl
  rw [hres_def, clusterConnStep_def] at h1 h2 ⊢
  dsimp only [clusterConnCritSelect, clusterConnSuffDecSelect] at h1 h2 ⊢
  split_ifs at h1 h2 ⊢; simp_all

/-! ### Two-Dimensional Intended-Domain Witness for CLUSTER-Conn -/

/-- Two-dimensional coupled strictly convex quadratic test objective
`f(x) = x₀² + x₀ x₁ + x₁² - x₀`. -/
noncomputable def coupledQuadWitnessObj (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x.ofLp 0) ^ 2 + x.ofLp 0 * x.ofLp 1 + (x.ofLp 1) ^ 2 - x.ofLp 0

/-- Initial zero-Hessian centered quadratic model at the origin for `coupledQuadWitnessObj`. -/
def coupledQuadWitnessModel : CenteredQuadPoly 2 :=
  { xc := 0, c := 0, g := WithLp.toLp 2 ![-1, 0], H := 0, hSymm := Matrix.isSymm_zero }

/-- Single-point initial interpolation set `{0}` for the two-dimensional witness. -/
def coupledQuadWitnessX : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0

/-- Initial trust-region potential step `(4 / 5, 0)` inside the unit ball around `0`. -/
noncomputable def coupledQuadWitnessPot : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4 / 5, 0]

/-- **Two-dimensional coupled quadratic CLUSTER-Conn witness**: on `EuclideanSpace ℝ (Fin 2)` with
a coupled strictly convex quadratic objective `f(x) = x₀² + x₀ x₁ + x₁² - x₀` and coordinate
clusters `{{0}, {1}}`, `clusterConnStep` evaluates an intermediate point inside the unit ball,
preserves `q₀.xc` and `‖hessCLM qFinal.H‖ ≤ 4`, satisfies `‖qFinal.g‖ ≥ min 1 1`, and achieves
both `xNew ∈ Metric.closedBall 0 1` and strict Cauchy sufficient decrease. -/
theorem clusterConnStep_coupled_quadratic_witness :
    let res := clusterConnStep coupledQuadWitnessObj (coordClusterPartition 2) 1
      coupledQuadWitnessPot 0 coupledQuadWitnessX coupledQuadWitnessModel
      (1 / 100) (1 / 10) (1 / 10) 4 1 1 1 (1 / 100)
    coupledQuadWitnessPot ∈ Metric.closedBall coupledQuadWitnessModel.xc 1 ∧
      res.qFinal.xc = coupledQuadWitnessModel.xc ∧
      ‖hessCLM res.qFinal.H‖ ≤ 4 ∧
      1 * min (1 : ℝ) ((1 : ℝ)⁻¹ * 1) ≤ ‖res.qFinal.g‖ ∧
      res.xNew ∈ Metric.closedBall coupledQuadWitnessModel.xc 1 ∧
      res.innerResult.evalPoints ≠ [] ∧
      ((1 / 100 : ℝ) / 2) * ‖res.qFinal.g‖ * min (‖res.qFinal.g‖ / 4) 1 ≤
        res.qFinal.eval res.qFinal.xc - res.qFinal.eval res.xNew := by
  intro res
  have hxPot_ball : coupledQuadWitnessPot ∈ Metric.closedBall coupledQuadWitnessModel.xc 1 := by
    change coupledQuadWitnessPot ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
    rw [mem_closedBall_iff_norm, sub_zero]
    have hsq : ‖coupledQuadWitnessPot‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by
      have hnorm : ‖coupledQuadWitnessPot‖ ^ 2 =
          ∑ i : Fin 2, (coupledQuadWitnessPot.ofLp i) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [RCLike.inner_apply, conj_trivial, sq]
      rw [hnorm, Fin.sum_univ_two]
      simp only [coupledQuadWitnessPot, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    nlinarith [norm_nonneg coupledQuadWitnessPot]
  have hg₀_norm : ‖coupledQuadWitnessModel.g‖ = 1 := by
    have hsq : ‖coupledQuadWitnessModel.g‖ ^ 2 = 1 ^ 2 := by
      have hnorm : ‖coupledQuadWitnessModel.g‖ ^ 2 =
          ∑ i : Fin 2, (coupledQuadWitnessModel.g.ofLp i) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [RCLike.inner_apply, conj_trivial, sq]
      rw [hnorm, Fin.sum_univ_two]
      simp only [coupledQuadWitnessModel, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    nlinarith [norm_nonneg coupledQuadWitnessModel.g]
  have hg₀_ge : (1 : ℝ) * min (1 : ℝ) ((1 : ℝ)⁻¹ * 1) ≤ ‖coupledQuadWitnessModel.g‖ := by
    rw [hg₀_norm]; norm_num
  have hH₀ : ‖hessCLM coupledQuadWitnessModel.H‖ ≤ 4 := by
    change ‖hessCLM (0 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 4
    rw [hessCLM_zero, norm_zero]; norm_num
  have hne_nil : res.innerResult.evalPoints ≠ [] := by
    dsimp only [res]
    rw [clusterConnStep_def]
    exact clusterStepWithUpdater_evalPoints_ne_nil coupledQuadWitnessObj
      (coordClusterPartition 2) Nat.zero_lt_two 1 coupledQuadWitnessPot 0
      coupledQuadWitnessModel (1 / 100) (1 / 10) _
  exact ⟨hxPot_ball,
    clusterConnStep_xc coupledQuadWitnessObj (coordClusterPartition 2) 1 coupledQuadWitnessPot 0
      coupledQuadWitnessX coupledQuadWitnessModel _ _ _ _ _ _ _ _,
    clusterConnStep_norm_hessCLM_le coupledQuadWitnessObj (coordClusterPartition 2) 1
      coupledQuadWitnessPot 0 coupledQuadWitnessX _ _ _ _ _ _ _ _ hH₀,
    clusterConnStep_norm_g_ge coupledQuadWitnessObj (coordClusterPartition 2) 1
      coupledQuadWitnessPot 0 coupledQuadWitnessX _ _ _ _ _ _ _ _ hg₀_ge,
    clusterConnStep_xNew_mem_closedBall coupledQuadWitnessObj (coordClusterPartition 2)
      zero_le_one coupledQuadWitnessX coupledQuadWitnessModel _ _ _ _ _ _ _ _ rfl hxPot_ball,
    hne_nil,
    (clusterConnStep_sufficient_decrease coupledQuadWitnessObj (coordClusterPartition 2)
      zero_le_one coupledQuadWitnessPot 0 coupledQuadWitnessX _ _ _ _ _ _ _ _
      (by norm_num) (by norm_num) (by norm_num) hH₀).2⟩

end Papers.arxiv_2606_20498
