module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael C. H. Choi, Youjia Wang, "Spectral
   partitioning for $k$-block averaging kernels of finite Markov chains", arXiv:2608.21466 (v1),
   https://arxiv.org/abs/2608.21466. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21466.ChiSquareInfo
public import Papers.arxiv_2608_21466.MultiwaySweep
public import Mathlib.Probability.Distributions.Geometric

/-!
# Multi-Horizon Distance to Stationarity and Filtered Spectral Sweeps

Formalization of Section 6 (`\label{sec:multi-horizon}`) of `arXiv:2608.21466v1`:

1. **Lagged and aggregated objectives & kernels (Section 6.1)**: `finiteHorizonObj` ($F_w^T$),
   `finiteHorizonKernel` ($B_w^T$), `discountedHorizonObj` ($F_\gamma^\infty$),
   `discountedHorizonKernel` ($B_\gamma^\infty = P^2 (I - \gamma P^2)^{-1}$), Proposition 3
   (`\label{prop:multi-horizon-identities}`), lagged monotonicity $F(P^{t+1}, \mathcal O) \le
   F(P^t, \mathcal O)$, and multi-horizon normalized-cut identities.
2. **Spectral filters & persistent modes (Sections 6.2–6.3)**: `finiteFilterEigenval`
   ($\beta_{w,j}^T$), `discountedFilterEigenval` ($\beta_{\gamma,j}^\infty$), strict monotonicity
   on $[0, 1]$, mode expansions (`\label{eq:F-w-mode-expansion}`,
   `\label{eq:F-gamma-mode-expansion}`), and single-mode persistence and amplification
   (`\label{eq:single-mode-lag-cost}`, `\label{eq:single-mode-discounted-cost}`,
   `\label{eq:multi-horizon-amplification}`).
3. **Multi-horizon spectral sweep, Theorem 4 (`\label{thm:multi-horizon-sandwich}`), and
   Corollary 4 (`\label{cor:multi-horizon-algorithm}`) (Section 6.4)**: `multiHorizonLowerBound`,
   `multiHorizonGap`, `multiHorizonWidth`, and sandwich/algorithmic guarantees for both $F_w^T$ and
   $F_\gamma^\infty$.
4. **Choosing the horizon weights (Section 6.5)**: $T = 1$ reduction, uniform-weight closed form,
   and geometric random horizon expectation identity via `ProbabilityTheory.geometricMeasure`.
-/

public section

open scoped BigOperators Matrix RealInnerProductSpace Topology
open Filter Finset Matrix MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2608_21466

/-! ### 1. Finite- and Infinite-Horizon Objectives and Kernels (Section 6.1) -/

section MatrixSumHelpers
private lemma summable_matrix_iff {X : Type*} {f : ℕ → Matrix X X ℝ} :
    Summable f ↔ ∀ x y : X, Summable (fun t ↦ f t x y) := by
  let e : Matrix X X ℝ ≃+ (X → X → ℝ) :=
    { toFun := fun M x y ↦ M x y, invFun := Matrix.of,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  rw [← Summable.map_iff_of_equiv e
    (continuous_pi fun x ↦ continuous_pi fun y ↦ continuous_id.matrix_elem x y)
    (continuous_matrix fun x y ↦ (continuous_apply y).comp (continuous_apply x))]
  simp only [Pi.summable]; rfl

private lemma hasSum_matrix_apply {X : Type*} {f : ℕ → Matrix X X ℝ} (hf : Summable f)
    (x y : X) : HasSum (fun t ↦ f t x y) ((∑' t : ℕ, f t) x y) :=
  let g : Matrix X X ℝ →+ ℝ :=
    { toFun := fun M ↦ M x y, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  hf.hasSum.map g (continuous_id.matrix_elem x y)

private lemma hasSum_matrix_mul_left {X : Type*} [Fintype X] {f : ℕ → Matrix X X ℝ}
    (hf : Summable f) (A : Matrix X X ℝ) : HasSum (fun t ↦ A * f t) (A * ∑' t : ℕ, f t) :=
  let g : Matrix X X ℝ →+ Matrix X X ℝ :=
    { toFun := fun M ↦ A * M, map_zero' := Matrix.mul_zero A, map_add' := Matrix.mul_add A }
  hf.hasSum.map g (continuous_const.matrix_mul continuous_id)

private lemma hasSum_matrix_mulVec {X : Type*} [Fintype X] {f : ℕ → Matrix X X ℝ}
    (hf : Summable f) (v : X → ℝ) : HasSum (fun t ↦ f t *ᵥ v) ((∑' t : ℕ, f t) *ᵥ v) :=
  let g : Matrix X X ℝ →+ (X → ℝ) :=
    { toFun := fun M ↦ M *ᵥ v, map_zero' := Matrix.zero_mulVec v,
      map_add' := fun A B ↦ Matrix.add_mulVec A B v }
  hf.hasSum.map g (continuous_id.matrix_mulVec continuous_const)
end MatrixSumHelpers

section MultiHorizonObjectives
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Finite-horizon aggregated Frobenius objective
$F_w^T(\mathcal O) = \sum_{t=1}^T w_t F(P^t, \mathcal O)$ (`\label{eq:F-wT}`). -/
noncomputable def finiteHorizonObj {T : ℕ} (P : Matrix X X ℝ) (π : X → ℝ) (w : Fin T → ℝ)
    (O : Finpartition (Finset.univ : Finset X)) : ℝ :=
  ∑ t : Fin T, w t * frobeniusObjAt P π (t.1 + 1) O
lemma finiteHorizonObj_def {T : ℕ} (P : Matrix X X ℝ) (π : X → ℝ) (w : Fin T → ℝ)
    (O : Finpartition (Finset.univ : Finset X)) : finiteHorizonObj P π w O =
      ∑ t : Fin T, w t * frobeniusObjAt P π (t.1 + 1) O := by rfl
lemma finiteHorizonObj_nonneg {T : ℕ} (P : Matrix X X ℝ) {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x)
    {w : Fin T → ℝ} (hw : ∀ t, 0 ≤ w t) (O : Finpartition (Finset.univ : Finset X)) :
    0 ≤ finiteHorizonObj P π w O :=
  sum_nonneg fun t _ ↦ mul_nonneg (hw t) (frobeniusObjAt_nonneg P hπ_pos (t.1 + 1) O)
lemma finiteHorizonObj_smul {T : ℕ} (P : Matrix X X ℝ) (π : X → ℝ) (c : ℝ) (w : Fin T → ℝ)
    (O : Finpartition (Finset.univ : Finset X)) :
    finiteHorizonObj P π (c • w) O = c * finiteHorizonObj P π w O := by
  simp only [finiteHorizonObj_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]

/-- Finite-horizon filtered kernel $B_w^T = \sum_{t=1}^T w_t P^{2t}$ (`\label{eq:F-wT-trace}`). -/
def finiteHorizonKernel {T : ℕ} (P : Matrix X X ℝ) (w : Fin T → ℝ) : Matrix X X ℝ :=
  ∑ t : Fin T, w t • P ^ (2 * (t.1 + 1))
lemma finiteHorizonKernel_def {T : ℕ} (P : Matrix X X ℝ) (w : Fin T → ℝ) :
    finiteHorizonKernel P w = ∑ t : Fin T, w t • P ^ (2 * (t.1 + 1)) := by rfl
@[simp, grind =] lemma finiteHorizonKernel_apply {T : ℕ} (P : Matrix X X ℝ) (w : Fin T → ℝ)
    (x y : X) : finiteHorizonKernel P w x y = ∑ t : Fin T, w t * (P ^ (2 * (t.1 + 1))) x y := by
  rw [finiteHorizonKernel_def]; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- Discounted infinite-horizon Frobenius objective
$F_\gamma^\infty(\mathcal O) = \sum_{t=1}^\infty \gamma^{t-1} F(P^t, \mathcal O)$
(`\label{eq:F-gamma-infinity}`). -/
noncomputable def discountedHorizonObj (P : Matrix X X ℝ) (π : X → ℝ) (γ : ℝ)
    (O : Finpartition (Finset.univ : Finset X)) : ℝ :=
  ∑' t : ℕ, γ ^ t * frobeniusObjAt P π (t + 1) O
lemma discountedHorizonObj_def (P : Matrix X X ℝ) (π : X → ℝ) (γ : ℝ)
    (O : Finpartition (Finset.univ : Finset X)) : discountedHorizonObj P π γ O =
      ∑' t : ℕ, γ ^ t * frobeniusObjAt P π (t + 1) O := by rfl

/-- Discounted infinite-horizon filtered kernel
$B_\gamma^\infty = \sum_{t=1}^\infty \gamma^{t-1} P^{2t}$ (`\label{eq:F-gamma-trace}`). -/
noncomputable def discountedHorizonKernel (P : Matrix X X ℝ) (γ : ℝ) : Matrix X X ℝ :=
  ∑' t : ℕ, γ ^ t • P ^ (2 * (t + 1))
lemma discountedHorizonKernel_def (P : Matrix X X ℝ) (γ : ℝ) :
    discountedHorizonKernel P γ = ∑' t : ℕ, γ ^ t • P ^ (2 * (t + 1)) := by rfl

section NeumannAndIdentities
lemma pow_apply_nonneg {P : Matrix X X ℝ} (hP : IsStochasticMatrix P) (m : ℕ) (x y : X) :
    0 ≤ (P ^ m) x y := (hP.pow m).nonneg x y
lemma pow_apply_le_one {P : Matrix X X ℝ} (hP : IsStochasticMatrix P) (m : ℕ) (x y : X) :
    (P ^ m) x y ≤ 1 :=
  (single_le_sum (fun z _ ↦ (hP.pow m).nonneg x z) (mem_univ y)).trans_eq ((hP.pow m).row_sum x)
lemma abs_pow_apply_le_one {P : Matrix X X ℝ} (hP : IsStochasticMatrix P) (m : ℕ) (x y : X) :
    |(P ^ m) x y| ≤ 1 := by
  rw [abs_of_nonneg (pow_apply_nonneg hP m x y)]; exact pow_apply_le_one hP m x y

lemma summable_discounted_pow_apply {P : Matrix X X ℝ} (hP : IsStochasticMatrix P)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (f : ℕ → ℕ) (x y : X) :
    Summable (fun t : ℕ ↦ γ ^ t * (P ^ (f t)) x y) := by
  refine (summable_geometric_of_lt_one hγ0 hγ1).of_norm_bounded fun t ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ0 t)]
  exact mul_le_of_le_one_right (pow_nonneg hγ0 t) (abs_pow_apply_le_one hP (f t) x y)

lemma summable_discounted_pow {P : Matrix X X ℝ} (hP : IsStochasticMatrix P)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (f : ℕ → ℕ) :
    Summable (fun t : ℕ ↦ γ ^ t • P ^ (f t)) :=
  summable_matrix_iff.mpr fun x y ↦ by
    simpa [Matrix.smul_apply, smul_eq_mul] using summable_discounted_pow_apply hP hγ0 hγ1 f x y

lemma summable_discountedHorizonKernel {P : Matrix X X ℝ} (hP : IsStochasticMatrix P)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) : Summable (fun t : ℕ ↦ γ ^ t • P ^ (2 * (t + 1))) :=
  summable_discounted_pow hP hγ0 hγ1 (fun t ↦ 2 * (t + 1))

lemma discountedHorizonKernel_apply {P : Matrix X X ℝ} (hP : IsStochasticMatrix P)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (x y : X) :
    discountedHorizonKernel P γ x y = ∑' t : ℕ, γ ^ t * (P ^ (2 * (t + 1))) x y := by
  rw [discountedHorizonKernel_def]
  exact (hasSum_matrix_apply (summable_discountedHorizonKernel hP hγ0 hγ1) x y).tsum_eq.symm

private lemma summable_discounted_sq_pow {P : Matrix X X ℝ} (hP : IsStochasticMatrix P)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) : Summable (fun t : ℕ ↦ γ ^ t • (P ^ 2) ^ t) := by
  simpa [← pow_mul] using summable_discounted_pow hP hγ0 hγ1 (fun t ↦ 2 * t)

lemma one_add_smul_discountedHorizonKernel_eq {P : Matrix X X ℝ} (hP : IsStochasticMatrix P)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    1 + γ • discountedHorizonKernel P γ = ∑' t : ℕ, γ ^ t • (P ^ 2) ^ t := by
  have hshift : ∑' t : ℕ, γ ^ (t + 1) • (P ^ 2) ^ (t + 1) = γ • discountedHorizonKernel P γ := by
    have h1 := (summable_discountedHorizonKernel hP hγ0 hγ1).hasSum.const_smul γ
    rw [← discountedHorizonKernel_def] at h1
    refine Eq.trans ?_ h1.tsum_eq; congr 1; funext t; rw [pow_succ', mul_smul, ← pow_mul]
  rw [(summable_discounted_sq_pow hP hγ0 hγ1).tsum_eq_zero_add, pow_zero, pow_zero,
    one_smul, hshift]

lemma sq_mul_neumann_eq_discountedHorizonKernel {P : Matrix X X ℝ} (hP : IsStochasticMatrix P)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    P ^ 2 * (1 + γ • discountedHorizonKernel P γ) = discountedHorizonKernel P γ := by
  rw [one_add_smul_discountedHorizonKernel_eq hP hγ0 hγ1]
  have hm := hasSum_matrix_mul_left (summable_discounted_sq_pow hP hγ0 hγ1) (P ^ 2)
  have heq : (fun t : ℕ ↦ P ^ 2 * (γ ^ t • (P ^ 2) ^ t)) =
      fun t : ℕ ↦ γ ^ t • P ^ (2 * (t + 1)) := by
    funext t; rw [Matrix.mul_smul, ← pow_succ', ← pow_mul]
  rw [heq] at hm; exact hm.tsum_eq.symm.trans (discountedHorizonKernel_def P γ).symm

lemma one_sub_smul_sq_mul_neumann {P : Matrix X X ℝ} (hP : IsStochasticMatrix P)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (1 - γ • P ^ 2) * (1 + γ • discountedHorizonKernel P γ) = 1 := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul,
    sq_mul_neumann_eq_discountedHorizonKernel hP hγ0 hγ1]; abel

lemma neumann_mul_one_sub_smul_sq {P : Matrix X X ℝ} (hP : IsStochasticMatrix P)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (1 + γ • discountedHorizonKernel P γ) * (1 - γ • P ^ 2) = 1 :=
  mul_eq_one_comm.mp (one_sub_smul_sq_mul_neumann hP hγ0 hγ1)

lemma isUnit_one_sub_smul_sq {P : Matrix X X ℝ} (hP : IsStochasticMatrix P)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) : IsUnit (1 - γ • P ^ 2) :=
  ⟨⟨1 - γ • P ^ 2, 1 + γ • discountedHorizonKernel P γ,
    one_sub_smul_sq_mul_neumann hP hγ0 hγ1, neumann_mul_one_sub_smul_sq hP hγ0 hγ1⟩, rfl⟩

/-- Neumann-series inverse representation
$B_\gamma^\infty = P^2 (I - \gamma P^2)^{-1}$ (`\label{eq:F-gamma-trace}`). -/
theorem discountedHorizonKernel_eq_sq_mul_inv {P : Matrix X X ℝ} (hP : IsStochasticMatrix P)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    discountedHorizonKernel P γ = P ^ 2 * (1 - γ • P ^ 2)⁻¹ := by
  rw [Matrix.inv_eq_right_inv (one_sub_smul_sq_mul_neumann hP hγ0 hγ1),
    sq_mul_neumann_eq_discountedHorizonKernel hP hγ0 hγ1]

/-- Proposition 3 (`\label{prop:multi-horizon-identities}`, `\label{eq:F-lag-trace}`):
$F(P^t, \mathcal O) = \mathrm{Tr}(Q_{\mathcal O} P^{2t})$ for every lag $t$. -/
theorem frobeniusObjAt_eq_trace {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    (t : ℕ) (O : Finpartition (Finset.univ : Finset X)) :
    frobeniusObjAt P π t O = (centeredGibbs π O * P ^ (2 * t)).trace := by
  have hne : ∀ x, π x ≠ 0 := fun x ↦ (hπ_pos x).ne'
  have hPi_Pt : stationaryProj π * P ^ t = stationaryProj π :=
    stationaryProj_mul_of_invariant fun y ↦ by
      simpa [Matrix.vecMul, dotProduct] using
        congrFun ((isStationaryMeasure_iff (P ^ t) π).mp ((hrev.isStationaryMeasure hP).pow t)) y
  have hGPt : gibbsKernelOfPart π O * P ^ t - stationaryProj π = centeredGibbs π O * P ^ t := by
    rw [centeredGibbs_def, Matrix.sub_mul, hPi_Pt]
  rw [frobeniusObjAt_def, hGPt, weightedFrobeniusNormSq_def,
    weightedFrobeniusInner_eq_trace_weightedAdjoint_mul, weightedAdjoint_mul hne,
    (isReversibleMeasure_iff_weightedAdjoint_eq hπ_pos (P ^ t)).mp (hrev.pow t),
    (isReversibleMeasure_iff_weightedAdjoint_eq hπ_pos _).mp
      (isReversibleMeasure_centeredGibbs π O)]
  calc (P ^ t * centeredGibbs π O * (centeredGibbs π O * P ^ t)).trace
      = (P ^ t * (centeredGibbs π O * centeredGibbs π O) * P ^ t).trace := by
        simp only [Matrix.mul_assoc]
    _ = (P ^ t * (centeredGibbs π O * P ^ t)).trace := by
        rw [centeredGibbs_mul_self hπ_pos O hπ, Matrix.mul_assoc]
    _ = ((centeredGibbs π O * P ^ t) * P ^ t).trace :=
        Matrix.trace_mul_comm (P ^ t) (centeredGibbs π O * P ^ t)
    _ = (centeredGibbs π O * P ^ (2 * t)).trace := by rw [Matrix.mul_assoc, ← pow_add, two_mul]

/-- Proposition 3 (`\label{prop:multi-horizon-identities}`, `\label{eq:F-wT-trace}`):
$F_w^T(\mathcal O) = \mathrm{Tr}(Q_{\mathcal O} B_w^T)$. -/
theorem finiteHorizonObj_eq_trace {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {T : ℕ} (w : Fin T → ℝ) (O : Finpartition (Finset.univ : Finset X)) :
    finiteHorizonObj P π w O = (centeredGibbs π O * finiteHorizonKernel P w).trace := by
  rw [finiteHorizonObj_def, finiteHorizonKernel_def, Matrix.mul_sum, Matrix.trace_sum]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    frobeniusObjAt_eq_trace hP hrev hπ hπ_pos (t.1 + 1) O]

omit [DecidableEq X] in
private lemma isStochasticMatrix_weightedAdjoint {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π) (hπ_pos : ∀ x, 0 < π x) :
    IsStochasticMatrix (weightedAdjoint π P) := by
  refine ⟨fun x y ↦ mul_nonneg (div_nonneg (hπ_pos y).le (hπ_pos x).le) (hP.nonneg y x), fun x ↦ ?_⟩
  simp only [weightedAdjoint_apply]
  have hdiv : ∑ y : X, (π y / π x) * P y x = (∑ y : X, π y * P y x) / π x := by
    rw [sum_div]; exact sum_congr rfl fun y _ ↦ by ring
  have hst := congrFun ((isStationaryMeasure_iff P π).mp hstat) x
  simp only [Matrix.vecMul, dotProduct] at hst; rw [hdiv, hst, div_self (hπ_pos x).ne']

omit [DecidableEq X] in
private lemma isStationaryMeasure_weightedAdjoint {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hπ_pos : ∀ x, 0 < π x) :
    IsStationaryMeasure (weightedAdjoint π P) π := by
  rw [isStationaryMeasure_iff]; ext y; simp only [Matrix.vecMul, dotProduct, weightedAdjoint_apply]
  calc ∑ x : X, π x * ((π y / π x) * P y x)
      = ∑ x : X, π y * P y x := sum_congr rfl fun x _ ↦ by field_simp [(hπ_pos x).ne']
    _ = π y * ∑ x : X, P y x := (mul_sum _ _ _).symm
    _ = π y := by rw [hP.row_sum y, mul_one]

omit [DecidableEq X] in
/-- Right multiplication by a $\pi$-stationary stochastic matrix contracts the weighted Frobenius
norm: $\|A P\|_{F,\pi}^2 \le \|A\|_{F,\pi}^2$. -/
lemma weightedFrobeniusNormSq_mul_right_le {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π) (hπ_pos : ∀ x, 0 < π x)
    (A : Matrix X X ℝ) : weightedFrobeniusNormSq π (A * P) ≤ weightedFrobeniusNormSq π A := by
  have hne : ∀ x, π x ≠ 0 := fun x ↦ (hπ_pos x).ne'
  rw [← weightedFrobeniusNormSq_weightedAdjoint hne (A * P), weightedAdjoint_mul hne,
    ← weightedFrobeniusNormSq_weightedAdjoint hne A]
  exact weightedFrobeniusNormSq_mul_le_of_isStochasticMatrix
    (isStochasticMatrix_weightedAdjoint hP hstat hπ_pos)
    (isStationaryMeasure_weightedAdjoint hP hπ_pos) hπ_pos _

/-- Lagged Frobenius distance is nonincreasing in the lag $t$:
$F(P^{t+1}, \mathcal O) \le F(P^t, \mathcal O)$ (Section 6.1). -/
theorem frobeniusObjAt_succ_le {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P)
    (hstat : IsStationaryMeasure P π) (hπ_pos : ∀ x, 0 < π x) (t : ℕ)
    (O : Finpartition (Finset.univ : Finset X)) :
    frobeniusObjAt P π (t + 1) O ≤ frobeniusObjAt P π t O := by
  have hPiP : stationaryProj π * P = stationaryProj π :=
    stationaryProj_mul_of_invariant fun y ↦ by
      simpa [Matrix.vecMul, dotProduct] using congrFun ((isStationaryMeasure_iff P π).mp hstat) y
  have hfac : (gibbsKernelOfPart π O * P ^ t - stationaryProj π) * P =
      gibbsKernelOfPart π O * P ^ (t + 1) - stationaryProj π := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, ← pow_succ, hPiP]
  rw [frobeniusObjAt_def, frobeniusObjAt_def, ← hfac]
  exact weightedFrobeniusNormSq_mul_right_le hP hstat hπ_pos _

theorem frobeniusObjAt_antitone {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P)
    (hstat : IsStationaryMeasure P π) (hπ_pos : ∀ x, 0 < π x)
    (O : Finpartition (Finset.univ : Finset X)) : Antitone (fun t : ℕ ↦ frobeniusObjAt P π t O) :=
  antitone_nat_of_succ_le fun t ↦ frobeniusObjAt_succ_le hP hstat hπ_pos t O

lemma summable_discountedHorizonObj {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P)
    (hstat : IsStationaryMeasure P π) (hπ_pos : ∀ x, 0 < π x) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (O : Finpartition (Finset.univ : Finset X)) :
    Summable (fun t : ℕ ↦ γ ^ t * frobeniusObjAt P π (t + 1) O) := by
  refine ((summable_geometric_of_lt_one hγ0 hγ1).mul_left (frobeniusObjAt P π 0 O)).of_norm_bounded
    fun t ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hγ0 t)
    (frobeniusObjAt_nonneg P hπ_pos (t + 1) O)), mul_comm]
  exact mul_le_mul_of_nonneg_right
    (frobeniusObjAt_antitone hP hstat hπ_pos O (Nat.zero_le (t + 1))) (pow_nonneg hγ0 t)

/-- Proposition 3 (`\label{prop:multi-horizon-identities}`, `\label{eq:F-gamma-trace}`):
$F_\gamma^\infty(\mathcal O) = \mathrm{Tr}(Q_{\mathcal O} B_\gamma^\infty)$. -/
theorem discountedHorizonObj_eq_trace {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (O : Finpartition (Finset.univ : Finset X)) :
    discountedHorizonObj P π γ O = (centeredGibbs π O * discountedHorizonKernel P γ).trace := by
  have hm := hasSum_matrix_mul_left (summable_discountedHorizonKernel hP hγ0 hγ1)
    (centeredGibbs π O)
  rw [← discountedHorizonKernel_def] at hm
  have htr := hm.matrix_trace
  have heq : (fun t : ℕ ↦ (centeredGibbs π O * (γ ^ t • P ^ (2 * (t + 1)))).trace) =
      fun t : ℕ ↦ γ ^ t * frobeniusObjAt P π (t + 1) O := by
    ext t; rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      frobeniusObjAt_eq_trace hP hrev hπ hπ_pos (t + 1) O]
  rw [heq] at htr; exact htr.tsum_eq

theorem discountedHorizonObj_eq_trace_inv {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (O : Finpartition (Finset.univ : Finset X)) :
    discountedHorizonObj P π γ O = (centeredGibbs π O * (P ^ 2 * (1 - γ • P ^ 2)⁻¹)).trace := by
  rw [discountedHorizonObj_eq_trace hP hrev hπ hπ_pos hγ0 hγ1 O,
    discountedHorizonKernel_eq_sq_mul_inv hP hγ0 hγ1]

lemma discountedHorizonObj_nonneg (P : Matrix X X ℝ) {π : X → ℝ} (hπ_pos : ∀ x, 0 < π x)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (O : Finpartition (Finset.univ : Finset X)) :
    0 ≤ discountedHorizonObj P π γ O :=
  tsum_nonneg fun t ↦ mul_nonneg (pow_nonneg hγ0 t) (frobeniusObjAt_nonneg P hπ_pos (t + 1) O)
end NeumannAndIdentities

section MultiHorizonNcut
lemma row_sum_finiteHorizonKernel {P : Matrix X X ℝ} (hP : IsStochasticMatrix P)
    {T : ℕ} (w : Fin T → ℝ) (x : X) : ∑ y : X, finiteHorizonKernel P w x y = ∑ t : Fin T, w t := by
  simp_rw [finiteHorizonKernel_apply]; rw [sum_comm]
  exact sum_congr rfl fun t _ ↦ by rw [← mul_sum, (hP.pow (2 * (t.1 + 1))).row_sum x, mul_one]

lemma isStochasticMatrix_finiteHorizonKernel {P : Matrix X X ℝ} (hP : IsStochasticMatrix P)
    {T : ℕ} {w : Fin T → ℝ} (hw_nn : ∀ t, 0 ≤ w t) (hw_sum : ∑ t : Fin T, w t = 1) :
    IsStochasticMatrix (finiteHorizonKernel P w) := by
  refine ⟨fun x y ↦ ?_, fun x ↦ (row_sum_finiteHorizonKernel hP w x).trans hw_sum⟩
  rw [finiteHorizonKernel_apply]
  exact sum_nonneg fun t _ ↦ mul_nonneg (hw_nn t) (pow_apply_nonneg hP (2 * (t.1 + 1)) x y)

lemma isReversibleMeasure_finiteHorizonKernel {P : Matrix X X ℝ} {π : X → ℝ}
    (hrev : IsReversibleMeasure P π) {T : ℕ} (w : Fin T → ℝ) :
    IsReversibleMeasure (finiteHorizonKernel P w) π := fun x y ↦ by
  simp only [finiteHorizonKernel_apply, mul_sum]
  exact sum_congr rfl fun t _ ↦ by
    rw [mul_left_comm, hrev.pow (2 * (t.1 + 1)) x y, mul_left_comm]

/-- Multi-horizon trace-cut identity (Section 6.1):
$\mathrm{Tr}(Q_{\mathcal O} B_w^T) = (\sum_t w_t)(k - 1) - \mathrm{Ncut}_{B_w^T}(\mathcal O)$. -/
theorem trace_centeredGibbs_mul_finiteHorizonKernel {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {T : ℕ} (w : Fin T → ℝ) (O : Finpartition (Finset.univ : Finset X)) :
    (centeredGibbs π O * finiteHorizonKernel P w).trace =
      (∑ t : Fin T, w t) * ((O.parts.card : ℝ) - 1) - ncut π (finiteHorizonKernel P w) O :=
  trace_centeredGibbs_mul_eq_sub_ncut hπ hπ_pos (row_sum_finiteHorizonKernel hP w) O

theorem finiteHorizonObj_eq_ncut {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {T : ℕ} (w : Fin T → ℝ) (O : Finpartition (Finset.univ : Finset X)) :
    finiteHorizonObj P π w O =
      (∑ t : Fin T, w t) * ((O.parts.card : ℝ) - 1) - ncut π (finiteHorizonKernel P w) O := by
  rw [finiteHorizonObj_eq_trace hP hrev hπ hπ_pos w O,
    trace_centeredGibbs_mul_finiteHorizonKernel hP hπ hπ_pos w O]

lemma discountedHorizonKernel_nonneg {P : Matrix X X ℝ} (hP : IsStochasticMatrix P)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (x y : X) : 0 ≤ discountedHorizonKernel P γ x y := by
  rw [discountedHorizonKernel_apply hP hγ0 hγ1]
  exact tsum_nonneg fun t ↦ mul_nonneg (pow_nonneg hγ0 t) (pow_apply_nonneg hP _ x y)

lemma row_sum_discountedHorizonKernel {P : Matrix X X ℝ} (hP : IsStochasticMatrix P)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (x : X) :
    ∑ y : X, discountedHorizonKernel P γ x y = (1 - γ)⁻¹ := by
  simp_rw [discountedHorizonKernel_apply hP hγ0 hγ1]
  rw [← Summable.tsum_finsetSum (s := (univ : Finset X)) fun y _ ↦
    summable_discounted_pow_apply hP hγ0 hγ1 (fun t ↦ 2 * (t + 1)) x y]
  have hrow (t : ℕ) : ∑ y : X, γ ^ t * (P ^ (2 * (t + 1))) x y = γ ^ t := by
    rw [← mul_sum, (hP.pow (2 * (t + 1))).row_sum x, mul_one]
  simp_rw [hrow]; exact tsum_geometric_of_lt_one hγ0 hγ1

lemma isStochasticMatrix_one_sub_smul_discountedHorizonKernel {P : Matrix X X ℝ}
    (hP : IsStochasticMatrix P) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    IsStochasticMatrix ((1 - γ) • discountedHorizonKernel P γ) := by
  refine ⟨fun x y ↦ mul_nonneg (sub_nonneg.mpr hγ1.le)
    (discountedHorizonKernel_nonneg hP hγ0 hγ1 x y), fun x ↦ ?_⟩
  simp only [Matrix.smul_apply, smul_eq_mul, ← mul_sum,
    row_sum_discountedHorizonKernel hP hγ0 hγ1 x]
  exact mul_inv_cancel₀ (sub_ne_zero.mpr hγ1.ne')

lemma isReversibleMeasure_discountedHorizonKernel {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) : IsReversibleMeasure (discountedHorizonKernel P γ) π := fun x y ↦ by
  rw [discountedHorizonKernel_apply hP hγ0 hγ1, discountedHorizonKernel_apply hP hγ0 hγ1,
    ← (summable_discounted_pow_apply hP hγ0 hγ1 (fun t ↦ 2 * (t + 1)) x y).tsum_mul_left (π x),
    ← (summable_discounted_pow_apply hP hγ0 hγ1 (fun t ↦ 2 * (t + 1)) y x).tsum_mul_left (π y)]
  congr 1; ext t; rw [mul_left_comm, hrev.pow (2 * (t + 1)) x y, mul_left_comm]

lemma isReversibleMeasure_one_sub_smul_discountedHorizonKernel {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) : IsReversibleMeasure ((1 - γ) • discountedHorizonKernel P γ) π := fun x y ↦ by
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [mul_left_comm, isReversibleMeasure_discountedHorizonKernel hP hrev hγ0 hγ1 x y, mul_left_comm]

theorem trace_centeredGibbs_mul_discountedHorizonKernel {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (O : Finpartition (Finset.univ : Finset X)) :
    (centeredGibbs π O * discountedHorizonKernel P γ).trace =
      (1 - γ)⁻¹ * ((O.parts.card : ℝ) - 1) - ncut π (discountedHorizonKernel P γ) O :=
  trace_centeredGibbs_mul_eq_sub_ncut hπ hπ_pos (row_sum_discountedHorizonKernel hP hγ0 hγ1) O

theorem discountedHorizonObj_eq_ncut {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (O : Finpartition (Finset.univ : Finset X)) :
    discountedHorizonObj P π γ O =
      (1 - γ)⁻¹ * ((O.parts.card : ℝ) - 1) - ncut π (discountedHorizonKernel P γ) O := by
  rw [discountedHorizonObj_eq_trace hP hrev hπ hπ_pos hγ0 hγ1 O,
    trace_centeredGibbs_mul_discountedHorizonKernel hP hπ hπ_pos hγ0 hγ1 O]

theorem one_sub_mul_discountedHorizonObj_eq_ncut {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (O : Finpartition (Finset.univ : Finset X)) : (1 - γ) * discountedHorizonObj P π γ O =
      ((O.parts.card : ℝ) - 1) - ncut π ((1 - γ) • discountedHorizonKernel P γ) O := by
  have htr := trace_centeredGibbs_mul_eq_sub_ncut hπ hπ_pos
    (isStochasticMatrix_one_sub_smul_discountedHorizonKernel hP hγ0 hγ1).row_sum O
  rw [one_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    ← discountedHorizonObj_eq_trace hP hrev hπ hπ_pos hγ0 hγ1 O] at htr
  exact htr
end MultiHorizonNcut
end MultiHorizonObjectives

/-! ### 2. Spectral Filters and Persistent Modes (Sections 6.2–6.3) -/

section SpectralFilters
/-- Finite-horizon spectral filter $\beta_w^T(u) = \sum_{t=1}^T w_t u^t$
(`\label{eq:filtered-eigenvalues}`). -/
def finiteFilterEigenval {T : ℕ} (w : Fin T → ℝ) (u : ℝ) : ℝ := ∑ t : Fin T, w t * u ^ (t.1 + 1)
lemma finiteFilterEigenval_def {T : ℕ} (w : Fin T → ℝ) (u : ℝ) :
    finiteFilterEigenval w u = ∑ t : Fin T, w t * u ^ (t.1 + 1) := by rfl

/-- Discounted infinite-horizon spectral filter $\beta_\gamma^\infty(u) = u / (1 - \gamma u)$
(`\label{eq:filtered-eigenvalues}`). -/
noncomputable def discountedFilterEigenval (γ u : ℝ) : ℝ := u / (1 - γ * u)
lemma discountedFilterEigenval_def (γ u : ℝ) :
    discountedFilterEigenval γ u = u / (1 - γ * u) := by rfl

lemma monotoneOn_finiteFilterEigenval {T : ℕ} {w : Fin T → ℝ} (hw_nn : ∀ t, 0 ≤ w t) :
    MonotoneOn (finiteFilterEigenval w) (Set.Icc 0 1) := fun _ hu _ _ huv ↦
  sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.1 huv _) (hw_nn t)

/-- Under $w_t \ge 0$ not all zero, $\beta_w^T$ is strictly increasing on $[0, 1]$. -/
theorem strictMonoOn_finiteFilterEigenval {T : ℕ} {w : Fin T → ℝ} (hw_nn : ∀ t, 0 ≤ w t)
    (hw_pos : ∃ t : Fin T, 0 < w t) : StrictMonoOn (finiteFilterEigenval w) (Set.Icc 0 1) := by
  intro u hu v _ huv; obtain ⟨t₀, ht₀⟩ := hw_pos; simp only [finiteFilterEigenval_def]
  exact Finset.sum_lt_sum
    (fun t _ ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.1 huv.le _) (hw_nn t))
    ⟨t₀, mem_univ t₀, mul_lt_mul_of_pos_left (pow_lt_pow_left₀ huv hu.1 (Nat.succ_ne_zero _)) ht₀⟩

/-- For $0 \le \gamma < 1$, $\beta_\gamma^\infty$ is strictly increasing on $[0, 1]$. -/
theorem strictMonoOn_discountedFilterEigenval {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    StrictMonoOn (discountedFilterEigenval γ) (Set.Icc 0 1) := by
  intro u hu v hv huv
  have h1u : 0 < 1 - γ * u := by nlinarith [hu.1, hu.2]
  have h1v : 0 < 1 - γ * v := by nlinarith [hv.1, hv.2]
  simp only [discountedFilterEigenval_def]; rw [div_lt_div_iff₀ h1u h1v]; nlinarith

variable {X : Type*} [Fintype X] [DecidableEq X]

private lemma pow_sq_mulVec_of_eig {P : Matrix X X ℝ} {μ : ℝ} {φ : X → ℝ}
    (hφ : (P ^ 2) *ᵥ φ = μ • φ) (k : ℕ) : P ^ (2 * k) *ᵥ φ = μ ^ k • φ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [mul_add, mul_one, pow_add, ← Matrix.mulVec_mulVec, hφ, Matrix.mulVec_smul, ih,
      smul_smul, ← pow_succ']

lemma isEigenbasisFor_finiteHorizonKernel_of {P : Matrix X X ℝ} {π : X → ℝ}
    {μ : Fin (Fintype.card X - 1) → ℝ} {u : Fin (Fintype.card X - 1) → X → ℝ}
    (hu : IsEigenbasisFor (P ^ 2) π μ u) {T : ℕ} (w : Fin T → ℝ) :
    IsEigenbasisFor (finiteHorizonKernel P w) π (fun j ↦ finiteFilterEigenval w (μ j)) u := by
  have h := (isEigenbasisFor_def (P ^ 2) π μ u).mp hu
  rw [isEigenbasisFor_def]; refine ⟨h.1, h.2.1, fun j ↦ ?_⟩
  rw [finiteHorizonKernel_def, Matrix.sum_mulVec, finiteFilterEigenval_def, Finset.sum_smul]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [Matrix.smul_mulVec, pow_sq_mulVec_of_eig (h.2.2 j) (t.1 + 1), smul_smul]

theorem isEigenbasisFor_finiteHorizonKernel {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {u : Fin (Fintype.card X - 1) → X → ℝ}
    (hu : IsEigenbasisFor (P ^ 2) π (sqEigVal hP hrev hπ hπ_pos) u) {T : ℕ} (w : Fin T → ℝ) :
    IsEigenbasisFor (finiteHorizonKernel P w) π
      (fun j ↦ finiteFilterEigenval w (sqEigVal hP hrev hπ hπ_pos j)) u :=
  isEigenbasisFor_finiteHorizonKernel_of hu w

lemma isEigenbasisFor_discountedHorizonKernel_of {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {μ : Fin (Fintype.card X - 1) → ℝ} (hμ : ∀ j, |μ j| ≤ 1)
    {u : Fin (Fintype.card X - 1) → X → ℝ} (hu : IsEigenbasisFor (P ^ 2) π μ u) :
    IsEigenbasisFor (discountedHorizonKernel P γ) π
      (fun j ↦ discountedFilterEigenval γ (μ j)) u := by
  have h := (isEigenbasisFor_def (P ^ 2) π μ u).mp hu
  rw [isEigenbasisFor_def]; refine ⟨h.1, h.2.1, fun j ↦ ?_⟩
  have hs := hasSum_matrix_mulVec (summable_discountedHorizonKernel hP hγ0 hγ1) (u j)
  rw [← discountedHorizonKernel_def] at hs
  have heq : (fun t : ℕ ↦ (γ ^ t • P ^ (2 * (t + 1))) *ᵥ u j) =
      fun t : ℕ ↦ (μ j * (γ * μ j) ^ t) • u j := by
    ext t x; rw [Matrix.smul_mulVec, pow_sq_mulVec_of_eig (h.2.2 j) (t + 1), smul_smul,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; congr 1; ring
  rw [heq] at hs
  have hnorm : ‖γ * μ j‖ < 1 := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hγ0]
    exact (mul_le_of_le_one_right hγ0 (hμ j)).trans_lt hγ1
  have hgeom := (hasSum_geometric_of_norm_lt_one hnorm).mul_left (μ j)
  let smulHom : ℝ →+ (X → ℝ) :=
    { toFun := fun r ↦ r • u j, map_zero' := zero_smul ℝ (u j),
      map_add' := fun a b ↦ add_smul a b (u j) }
  rw [discountedFilterEigenval_def, div_eq_mul_inv]
  exact hs.unique (hgeom.map smulHom (continuous_id.smul continuous_const))

theorem isEigenbasisFor_discountedHorizonKernel {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {u : Fin (Fintype.card X - 1) → X → ℝ}
    (hu : IsEigenbasisFor (P ^ 2) π (sqEigVal hP hrev hπ hπ_pos) u) :
    IsEigenbasisFor (discountedHorizonKernel P γ) π
      (fun j ↦ discountedFilterEigenval γ (sqEigVal hP hrev hπ hπ_pos j)) u :=
  isEigenbasisFor_discountedHorizonKernel_of hP hγ0 hγ1 (fun j ↦ by
    rw [abs_of_nonneg (sqEigVal_nonneg hP hrev hπ hπ_pos j)]
    exact sqEigVal_le_one hP hrev hπ hπ_pos j) hu

/-- Mode expansion for the finite-horizon objective (`\label{eq:F-w-mode-expansion}`):
$F_w^T(\mathcal O) = \sum_{j=1}^{n-1} \beta_{w,j}^T a_j(\mathcal O)$. -/
theorem finiteHorizonObj_eq_sum_modes {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {u : Fin (Fintype.card X - 1) → X → ℝ}
    (hu : IsEigenbasisFor (P ^ 2) π (sqEigVal hP hrev hπ hπ_pos) u)
    {T : ℕ} (w : Fin T → ℝ) (O : Finpartition (Finset.univ : Finset X)) :
    finiteHorizonObj P π w O = ∑ j : Fin (Fintype.card X - 1),
      finiteFilterEigenval w (sqEigVal hP hrev hπ hπ_pos j) * projMassOf π u O j := by
  rw [finiteHorizonObj_eq_trace hP hrev hπ hπ_pos w O, trace_centeredGibbs_mul_eq_sum_eigenbasis
    hπ hπ_pos (isEigenbasisFor_finiteHorizonKernel hP hrev hπ hπ_pos hu w) O]
  exact sum_congr rfl fun j _ ↦ by rw [projMassOf_def]

/-- Mode expansion for the discounted objective (`\label{eq:F-gamma-mode-expansion}`):
$F_\gamma^\infty(\mathcal O) = \sum_{j=1}^{n-1} \beta_{\gamma,j}^\infty a_j(\mathcal O)$. -/
theorem discountedHorizonObj_eq_sum_modes {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {u : Fin (Fintype.card X - 1) → X → ℝ}
    (hu : IsEigenbasisFor (P ^ 2) π (sqEigVal hP hrev hπ hπ_pos) u)
    (O : Finpartition (Finset.univ : Finset X)) :
    discountedHorizonObj P π γ O = ∑ j : Fin (Fintype.card X - 1),
      discountedFilterEigenval γ (sqEigVal hP hrev hπ hπ_pos j) * projMassOf π u O j := by
  rw [discountedHorizonObj_eq_trace hP hrev hπ hπ_pos hγ0 hγ1 O,
    trace_centeredGibbs_mul_eq_sum_eigenbasis hπ hπ_pos
      (isEigenbasisFor_discountedHorizonKernel hP hrev hπ hπ_pos hγ0 hγ1 hu) O]
  exact sum_congr rfl fun j _ ↦ by rw [projMassOf_def]

/-! #### Single-mode persistence and amplification (Section 6.3) -/

private lemma pow_mulVec_of_eig {P : Matrix X X ℝ} {ξ : ℝ} {φ : X → ℝ}
    (hφ : P *ᵥ φ = ξ • φ) (m : ℕ) : P ^ m *ᵥ φ = ξ ^ m • φ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hφ, smul_smul, ← pow_succ]

/-- Single-mode lag-$t$ contribution (`\label{eq:single-mode-lag-cost}`):
for $P \phi = \xi \phi$ with overlap $a = \|Q_{\mathcal O} \phi\|_\pi^2$, the lag-$t$ trace
contribution is $a |\xi|^{2t}$. -/
theorem singleMode_lag_cost {π : X → ℝ} (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {P : Matrix X X ℝ} {φ : X → ℝ} {ξ : ℝ} (hφ : P *ᵥ φ = ξ • φ) (t : ℕ)
    (O : Finpartition (Finset.univ : Finset X)) :
    l2Inner π φ ((centeredGibbs π O * P ^ (2 * t)) *ᵥ φ) =
      l2Inner π (centeredGibbs π O *ᵥ φ) (centeredGibbs π O *ᵥ φ) * |ξ| ^ (2 * t) := by
  have hqq : l2Inner π φ (centeredGibbs π O *ᵥ φ) =
      l2Inner π (centeredGibbs π O *ᵥ φ) (centeredGibbs π O *ᵥ φ) :=
    (by rw [← l2Inner_mulVec_eq (isReversibleMeasure_centeredGibbs π O), Matrix.mulVec_mulVec,
      centeredGibbs_mul_self hπ_pos O hπ, l2Inner_comm] :
      l2Inner π (centeredGibbs π O *ᵥ φ) (centeredGibbs π O *ᵥ φ) =
        l2Inner π φ (centeredGibbs π O *ᵥ φ)).symm
  rw [← Matrix.mulVec_mulVec, pow_mulVec_of_eig hφ (2 * t), Matrix.mulVec_smul,
    l2Inner_comm, l2Inner_smul_left, l2Inner_comm, hqq, mul_comm]
  congr 1; rw [pow_mul, pow_mul, sq_abs]

theorem trace_rankOneOp_centeredGibbs_mul_pow {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {P : Matrix X X ℝ} {φ : X → ℝ} {ξ : ℝ} (hφ : P *ᵥ φ = ξ • φ)
    (t : ℕ) (O : Finpartition (Finset.univ : Finset X)) :
    (rankOneOp π φ φ * (centeredGibbs π O * P ^ (2 * t))).trace =
      l2Inner π (centeredGibbs π O *ᵥ φ) (centeredGibbs π O *ᵥ φ) * |ξ| ^ (2 * t) := by
  rw [trace_rankOneOp_mul, singleMode_lag_cost hπ hπ_pos hφ t O]

/-- Single-mode discounted persistence sum (`\label{eq:single-mode-discounted-cost}`):
$\sum_{t=1}^\infty \gamma^{t-1} a |\xi|^{2t} = a \frac{|\xi|^2}{1 - \gamma |\xi|^2}
= a \frac{|\xi|^2}{(1 - \gamma) + \gamma (1 - |\xi|^2)}$. -/
theorem singleMode_discounted_cost (a ξ : ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hξ : |ξ| ≤ 1) :
    (∑' t : ℕ, γ ^ t * (a * |ξ| ^ (2 * (t + 1)))) = a * (|ξ| ^ 2 / (1 - γ * |ξ| ^ 2)) ∧
      a * (|ξ| ^ 2 / (1 - γ * |ξ| ^ 2)) = a * (|ξ| ^ 2 / ((1 - γ) + γ * (1 - |ξ| ^ 2))) := by
  have hnorm : ‖γ * |ξ| ^ 2‖ < 1 := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hγ0, abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_of_le_one_right hγ0 (by nlinarith [abs_nonneg ξ])).trans_lt hγ1
  have hgeom := ((hasSum_geometric_of_norm_lt_one hnorm).mul_left (a * |ξ| ^ 2)).tsum_eq
  have heq : (fun t : ℕ ↦ γ ^ t * (a * |ξ| ^ (2 * (t + 1)))) =
      fun t : ℕ ↦ a * |ξ| ^ 2 * (γ * |ξ| ^ 2) ^ t := by
    ext t; rw [mul_add, mul_one, pow_add, pow_mul, mul_pow]; ring
  rw [heq] at *; exact ⟨hgeom.trans (by ring), by congr 2; ring⟩

theorem singleMode_discounted_cost_op {P : Matrix X X ℝ} {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {φ : X → ℝ} {ξ : ℝ} (hφ : P *ᵥ φ = ξ • φ) (hξ : |ξ| ≤ 1)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (O : Finpartition (Finset.univ : Finset X)) :
    ∑' t : ℕ, γ ^ t * l2Inner π φ ((centeredGibbs π O * P ^ (2 * (t + 1))) *ᵥ φ) =
      l2Inner π (centeredGibbs π O *ᵥ φ) (centeredGibbs π O *ᵥ φ) *
        (|ξ| ^ 2 / ((1 - γ) + γ * (1 - |ξ| ^ 2))) := by
  simp_rw [singleMode_lag_cost hπ hπ_pos hφ _ O]
  exact (singleMode_discounted_cost _ ξ hγ0 hγ1 hξ).1.trans
    (singleMode_discounted_cost _ ξ hγ0 hγ1 hξ).2

/-- Discounted amplification multiplier (`\label{eq:multi-horizon-amplification}`):
$\beta_\gamma^\infty(u) = u \cdot (1 - \gamma u)^{-1}$, monotone nondecreasing on $[0, 1]$ for
$0 \le \gamma < 1$ and strictly increasing for $\gamma > 0$. -/
lemma discountedFilterEigenval_eq_mul_amplification (γ u : ℝ) :
    discountedFilterEigenval γ u = u * (1 - γ * u)⁻¹ := div_eq_mul_inv u (1 - γ * u)
theorem monotoneOn_amplification {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    MonotoneOn (fun u : ℝ ↦ (1 - γ * u)⁻¹) (Set.Icc 0 1) := fun _ hu _ hv _ ↦
  inv_anti₀ (by nlinarith [hv.1, hv.2]) (by nlinarith [hu.1, hu.2])
theorem strictMonoOn_amplification {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    StrictMonoOn (fun u : ℝ ↦ (1 - γ * u)⁻¹) (Set.Icc 0 1) := fun _ hu _ hv _ ↦
  inv_strictAnti₀ (by nlinarith [hv.1, hv.2]) (by nlinarith [hu.1, hu.2])
theorem strictMonoOn_sq_amplification {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    StrictMonoOn (fun s : ℝ ↦ (1 - γ * s ^ 2)⁻¹) (Set.Icc 0 1) := fun s hs t ht _ ↦
  strictMonoOn_amplification hγ0 hγ1 ⟨sq_nonneg s, by nlinarith [hs.1, hs.2]⟩
    ⟨sq_nonneg t, by nlinarith [ht.1, ht.2]⟩ (by nlinarith [hs.1, ht.1])
end SpectralFilters

/-! ### 3. Multi-Horizon Sandwich and Algorithmic Guarantees (Section 6.4) -/

section MultiHorizonGuarantees
variable {X : Type*} [Fintype X]

/-- Filtered spectral lower bound $L_\star = \sum_{j=1}^{k-1} \beta_j^\star$
(`\label{eq:multi-L-g-W}`). -/
def multiHorizonLowerBound (β : Fin (Fintype.card X - 1) → ℝ) (k : ℕ) : ℝ :=
  sumBottomEigVals β (k - 1)
lemma multiHorizonLowerBound_def (β : Fin (Fintype.card X - 1) → ℝ) (k : ℕ) :
    multiHorizonLowerBound β k = sumBottomEigVals β (k - 1) := by rfl

/-- Filtered spectral gap $g_\star = \beta_k^\star - \beta_{k-1}^\star$
(`\label{eq:multi-L-g-W}`). -/
def multiHorizonGap (β : Fin (Fintype.card X - 1) → ℝ) (k : ℕ) : ℝ := eigGap β k
lemma multiHorizonGap_def (β : Fin (Fintype.card X - 1) → ℝ) (k : ℕ) :
    multiHorizonGap β k = eigGap β k := by rfl
lemma multiHorizonGap_nonneg {β : Fin (Fintype.card X - 1) → ℝ} (hmono : Monotone β)
    {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card X - 1) : 0 ≤ multiHorizonGap β k :=
  eigGap_nonneg hmono hk2 hkn

/-- Filtered spectral width $W_\star = \beta_{n-1}^\star - \beta_1^\star$
(`\label{eq:multi-L-g-W}`). -/
def multiHorizonWidth (β : Fin (Fintype.card X - 1) → ℝ) : ℝ := eigWidth β
lemma multiHorizonWidth_def (β : Fin (Fintype.card X - 1) → ℝ) :
    multiHorizonWidth β = eigWidth β := by rfl
lemma multiHorizonWidth_nonneg {β : Fin (Fintype.card X - 1) → ℝ} (hmono : Monotone β) :
    0 ≤ multiHorizonWidth β := eigWidth_nonneg hmono

variable [DecidableEq X]

/-- Finite-horizon filtered eigenvalue tuple $(\beta_{w,j}^T)_{j=1}^{n-1}$. -/
noncomputable def finiteFilteredEigVals {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {T : ℕ} (w : Fin T → ℝ) : Fin (Fintype.card X - 1) → ℝ :=
  fun j ↦ finiteFilterEigenval w (sqEigVal hP hrev hπ hπ_pos j)
lemma finiteFilteredEigVals_def {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {T : ℕ} (w : Fin T → ℝ) : finiteFilteredEigVals hP hrev hπ hπ_pos w =
      fun j ↦ finiteFilterEigenval w (sqEigVal hP hrev hπ hπ_pos j) := by rfl
@[simp, grind =] lemma finiteFilteredEigVals_apply {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {T : ℕ} (w : Fin T → ℝ) (j : Fin (Fintype.card X - 1)) :
    finiteFilteredEigVals hP hrev hπ hπ_pos w j =
      finiteFilterEigenval w (sqEigVal hP hrev hπ hπ_pos j) := by rfl

lemma monotone_finiteFilteredEigVals {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {T : ℕ} {w : Fin T → ℝ} (hw_nn : ∀ t, 0 ≤ w t) :
    Monotone (finiteFilteredEigVals hP hrev hπ hπ_pos w) := fun i j hij ↦
  monotoneOn_finiteFilterEigenval hw_nn
    ⟨sqEigVal_nonneg hP hrev hπ hπ_pos i, sqEigVal_le_one hP hrev hπ hπ_pos i⟩
    ⟨sqEigVal_nonneg hP hrev hπ hπ_pos j, sqEigVal_le_one hP hrev hπ hπ_pos j⟩
    (monotone_sqEigVal hP hrev hπ hπ_pos hij)

lemma pos_multiHorizonGap_finite_iff {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {T : ℕ} {w : Fin T → ℝ} (hw_nn : ∀ t, 0 ≤ w t)
    (hw_pos : ∃ t : Fin T, 0 < w t) {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card X - 1) :
    0 < multiHorizonGap (finiteFilteredEigVals hP hrev hπ hπ_pos w) k ↔
      0 < spectralGap hP hrev hπ hπ_pos k := by
  rw [multiHorizonGap_def, eigGap_eq _ hk2 hkn, spectralGap_eq _ _ _ _ hk2 hkn,
    finiteFilteredEigVals_apply, finiteFilteredEigVals_apply, sub_pos, sub_pos]
  exact (strictMonoOn_finiteFilterEigenval hw_nn hw_pos).lt_iff_lt
    ⟨sqEigVal_nonneg hP hrev hπ hπ_pos _, sqEigVal_le_one hP hrev hπ hπ_pos _⟩
    ⟨sqEigVal_nonneg hP hrev hπ hπ_pos _, sqEigVal_le_one hP hrev hπ hπ_pos _⟩

/-- Discounted infinite-horizon filtered eigenvalue tuple
$(\beta_{\gamma,j}^\infty)_{j=1}^{n-1}$. -/
noncomputable def discountedFilteredEigVals {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) (γ : ℝ) : Fin (Fintype.card X - 1) → ℝ :=
  fun j ↦ discountedFilterEigenval γ (sqEigVal hP hrev hπ hπ_pos j)
lemma discountedFilteredEigVals_def {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x) (γ : ℝ) :
    discountedFilteredEigVals hP hrev hπ hπ_pos γ =
      fun j ↦ discountedFilterEigenval γ (sqEigVal hP hrev hπ hπ_pos j) := by rfl
@[simp, grind =] lemma discountedFilteredEigVals_apply {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) (γ : ℝ) (j : Fin (Fintype.card X - 1)) :
    discountedFilteredEigVals hP hrev hπ hπ_pos γ j =
      discountedFilterEigenval γ (sqEigVal hP hrev hπ hπ_pos j) := by rfl

lemma monotone_discountedFilteredEigVals {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    Monotone (discountedFilteredEigVals hP hrev hπ hπ_pos γ) := fun i j hij ↦
  (strictMonoOn_discountedFilterEigenval hγ0 hγ1).monotoneOn
    ⟨sqEigVal_nonneg hP hrev hπ hπ_pos i, sqEigVal_le_one hP hrev hπ hπ_pos i⟩
    ⟨sqEigVal_nonneg hP hrev hπ hπ_pos j, sqEigVal_le_one hP hrev hπ hπ_pos j⟩
    (monotone_sqEigVal hP hrev hπ hπ_pos hij)

lemma pos_multiHorizonGap_discounted_iff {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card X - 1) :
    0 < multiHorizonGap (discountedFilteredEigVals hP hrev hπ hπ_pos γ) k ↔
      0 < spectralGap hP hrev hπ hπ_pos k := by
  rw [multiHorizonGap_def, eigGap_eq _ hk2 hkn, spectralGap_eq _ _ _ _ hk2 hkn,
    discountedFilteredEigVals_apply, discountedFilteredEigVals_apply, sub_pos, sub_pos]
  exact (strictMonoOn_discountedFilterEigenval hγ0 hγ1).lt_iff_lt
    ⟨sqEigVal_nonneg hP hrev hπ hπ_pos _, sqEigVal_le_one hP hrev hπ hπ_pos _⟩
    ⟨sqEigVal_nonneg hP hrev hπ hπ_pos _, sqEigVal_le_one hP hrev hπ hπ_pos _⟩

/-- Theorem 4 (`\label{thm:multi-horizon-sandwich}`, `\label{eq:multi-horizon-sandwich}`) for
$F_w^T$: $L_\star + g_\star \delta(\mathcal O) \le F_w^T(\mathcal O) \le
L_\star + W_\star \delta(\mathcal O)$. -/
theorem finiteHorizon_sandwich {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {T : ℕ} {w : Fin T → ℝ} (hw_nn : ∀ t, 0 ≤ w t) {u : Fin (Fintype.card X - 1) → X → ℝ}
    (hu : IsEigenbasisFor (P ^ 2) π (sqEigVal hP hrev hπ hπ_pos) u) {k : ℕ} (hk2 : 2 ≤ k)
    (hkn : k ≤ Fintype.card X - 1) (O : Finpartition (Finset.univ : Finset X))
    (hO : O.parts.card = k) :
    let β := finiteFilteredEigVals hP hrev hπ hπ_pos w
    multiHorizonLowerBound β k + multiHorizonGap β k * spectralRoundingErr π u k O ≤
        finiteHorizonObj P π w O ∧ finiteHorizonObj P π w O ≤
        multiHorizonLowerBound β k + multiHorizonWidth β * spectralRoundingErr π u k O := by
  dsimp only; rw [finiteHorizonObj_eq_trace hP hrev hπ hπ_pos w O, multiHorizonLowerBound_def,
    multiHorizonGap_def, multiHorizonWidth_def]
  exact trace_centeredGibbs_mul_sandwich hπ hπ_pos
    (monotone_finiteFilteredEigVals hP hrev hπ hπ_pos hw_nn)
    (isEigenbasisFor_finiteHorizonKernel hP hrev hπ hπ_pos hu w) hk2 hkn O hO

/-- Theorem 4 (`\label{thm:multi-horizon-sandwich}`, `\label{eq:multi-horizon-sandwich}`) for
$F_\gamma^\infty$: $L_\star + g_\star \delta(\mathcal O) \le F_\gamma^\infty(\mathcal O) \le
L_\star + W_\star \delta(\mathcal O)$. -/
theorem discountedHorizon_sandwich {P : Matrix X X ℝ} {π : X → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {u : Fin (Fintype.card X - 1) → X → ℝ}
    (hu : IsEigenbasisFor (P ^ 2) π (sqEigVal hP hrev hπ hπ_pos) u) {k : ℕ} (hk2 : 2 ≤ k)
    (hkn : k ≤ Fintype.card X - 1) (O : Finpartition (Finset.univ : Finset X))
    (hO : O.parts.card = k) :
    let β := discountedFilteredEigVals hP hrev hπ hπ_pos γ
    multiHorizonLowerBound β k + multiHorizonGap β k * spectralRoundingErr π u k O ≤
        discountedHorizonObj P π γ O ∧ discountedHorizonObj P π γ O ≤
        multiHorizonLowerBound β k + multiHorizonWidth β * spectralRoundingErr π u k O := by
  dsimp only; rw [discountedHorizonObj_eq_trace hP hrev hπ hπ_pos hγ0 hγ1 O,
    multiHorizonLowerBound_def, multiHorizonGap_def, multiHorizonWidth_def]
  exact trace_centeredGibbs_mul_sandwich hπ hπ_pos
    (monotone_discountedFilteredEigVals hP hrev hπ hπ_pos hγ0 hγ1)
    (isEigenbasisFor_discountedHorizonKernel hP hrev hπ hπ_pos hγ0 hγ1 hu) hk2 hkn O hO

/-- Corollary 4 (`\label{cor:multi-horizon-algorithm}`,
`\label{eq:multi-horizon-algorithm-bound}`) for Algorithm 4 (`multiwaySweepSelect`) on $F_w^T$. -/
theorem finiteHorizon_algorithm_data_bound {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {T : ℕ} {w : Fin T → ℝ} (hw_nn : ∀ t, 0 ≤ w t)
    {u : Fin (Fintype.card X - 1) → X → ℝ}
    (hu : IsEigenbasisFor (P ^ 2) π (sqEigVal hP hrev hπ hπ_pos) u) {k ℓ : ℕ} (hk2 : 2 ≤ k)
    (hkn : k ≤ Fintype.card X - 1) (hℓ : 0 < ℓ)
    (cands : Fin ℓ → Finpartition (Finset.univ : Finset X))
    (hcands : ∀ s, (cands s).parts.card = k) :
    let β := finiteFilteredEigVals hP hrev hπ hπ_pos w
    0 ≤ finiteHorizonObj P π w (multiwaySweepSelect cands hℓ (finiteHorizonObj P π w)) -
        optPartitionObj (finiteHorizonObj P π w) k ∧
      finiteHorizonObj P π w (multiwaySweepSelect cands hℓ (finiteHorizonObj P π w)) -
          optPartitionObj (finiteHorizonObj P π w) k ≤
        multiHorizonWidth β * minCandidateVal cands hℓ (spectralRoundingErr π u k) -
          multiHorizonGap β k * optPartitionObj (spectralRoundingErr π u k) k :=
  algorithmic_guarantee_of_sandwich (finiteHorizonObj P π w) (spectralRoundingErr π u k)
    (by omega) (by omega) hℓ cands hcands
    (multiHorizonGap_nonneg (monotone_finiteFilteredEigVals hP hrev hπ hπ_pos hw_nn) hk2 hkn)
    (finiteHorizon_sandwich hP hrev hπ hπ_pos hw_nn hu hk2 hkn)

/-- Corollary 4 (`\label{eq:multi-horizon-rho-bound}`) for $F_w^T$ with a $\rho$-approximation
candidate for weighted $k$-means. -/
theorem finiteHorizon_algorithm_rho_bound {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {T : ℕ} {w : Fin T → ℝ} (hw_nn : ∀ t, 0 ≤ w t)
    {u : Fin (Fintype.card X - 1) → X → ℝ}
    (hu : IsEigenbasisFor (P ^ 2) π (sqEigVal hP hrev hπ hπ_pos) u) {k ℓ : ℕ} (hk2 : 2 ≤ k)
    (hkn : k ≤ Fintype.card X - 1) (hℓ : 0 < ℓ)
    (cands : Fin ℓ → Finpartition (Finset.univ : Finset X))
    (hcands : ∀ s, (cands s).parts.card = k)
    {ρ : ℝ} (hrho : minCandidateVal cands hℓ (spectralRoundingErr π u k) ≤
      ρ * optPartitionObj (spectralRoundingErr π u k) k) :
    let β := finiteFilteredEigVals hP hrev hπ hπ_pos w
    finiteHorizonObj P π w (multiwaySweepSelect cands hℓ (finiteHorizonObj P π w)) -
        optPartitionObj (finiteHorizonObj P π w) k ≤
      (ρ * multiHorizonWidth β - multiHorizonGap β k) *
        optPartitionObj (spectralRoundingErr π u k) k :=
  rho_bound_of_sandwich (finiteHorizonObj P π w) (spectralRoundingErr π u k) (by omega) (by omega)
    hℓ cands hcands
    (multiHorizonGap_nonneg (monotone_finiteFilteredEigVals hP hrev hπ hπ_pos hw_nn) hk2 hkn)
    (multiHorizonWidth_nonneg (monotone_finiteFilteredEigVals hP hrev hπ hπ_pos hw_nn))
    (finiteHorizon_sandwich hP hrev hπ hπ_pos hw_nn hu hk2 hkn) hrho

/-- Corollary 4 (`\label{cor:multi-horizon-algorithm}`,
`\label{eq:multi-horizon-algorithm-bound}`) for Algorithm 4 (`multiwaySweepSelect`) on
$F_\gamma^\infty$. -/
theorem discountedHorizon_algorithm_data_bound {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {u : Fin (Fintype.card X - 1) → X → ℝ}
    (hu : IsEigenbasisFor (P ^ 2) π (sqEigVal hP hrev hπ hπ_pos) u) {k ℓ : ℕ} (hk2 : 2 ≤ k)
    (hkn : k ≤ Fintype.card X - 1) (hℓ : 0 < ℓ)
    (cands : Fin ℓ → Finpartition (Finset.univ : Finset X))
    (hcands : ∀ s, (cands s).parts.card = k) :
    let β := discountedFilteredEigVals hP hrev hπ hπ_pos γ
    0 ≤ discountedHorizonObj P π γ (multiwaySweepSelect cands hℓ (discountedHorizonObj P π γ)) -
        optPartitionObj (discountedHorizonObj P π γ) k ∧
      discountedHorizonObj P π γ (multiwaySweepSelect cands hℓ (discountedHorizonObj P π γ)) -
          optPartitionObj (discountedHorizonObj P π γ) k ≤
        multiHorizonWidth β * minCandidateVal cands hℓ (spectralRoundingErr π u k) -
          multiHorizonGap β k * optPartitionObj (spectralRoundingErr π u k) k :=
  algorithmic_guarantee_of_sandwich (discountedHorizonObj P π γ) (spectralRoundingErr π u k)
    (by omega) (by omega) hℓ cands hcands
    (multiHorizonGap_nonneg (monotone_discountedFilteredEigVals hP hrev hπ hπ_pos hγ0 hγ1) hk2 hkn)
    (discountedHorizon_sandwich hP hrev hπ hπ_pos hγ0 hγ1 hu hk2 hkn)

/-- Corollary 4 (`\label{eq:multi-horizon-rho-bound}`) for $F_\gamma^\infty$ with a
$\rho$-approximation candidate for weighted $k$-means. -/
theorem discountedHorizon_algorithm_rho_bound {P : Matrix X X ℝ} {π : X → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {u : Fin (Fintype.card X - 1) → X → ℝ}
    (hu : IsEigenbasisFor (P ^ 2) π (sqEigVal hP hrev hπ hπ_pos) u) {k ℓ : ℕ} (hk2 : 2 ≤ k)
    (hkn : k ≤ Fintype.card X - 1) (hℓ : 0 < ℓ)
    (cands : Fin ℓ → Finpartition (Finset.univ : Finset X))
    (hcands : ∀ s, (cands s).parts.card = k)
    {ρ : ℝ} (hrho : minCandidateVal cands hℓ (spectralRoundingErr π u k) ≤
      ρ * optPartitionObj (spectralRoundingErr π u k) k) :
    let β := discountedFilteredEigVals hP hrev hπ hπ_pos γ
    discountedHorizonObj P π γ (multiwaySweepSelect cands hℓ (discountedHorizonObj P π γ)) -
        optPartitionObj (discountedHorizonObj P π γ) k ≤
      (ρ * multiHorizonWidth β - multiHorizonGap β k) *
        optPartitionObj (spectralRoundingErr π u k) k :=
  rho_bound_of_sandwich (discountedHorizonObj P π γ) (spectralRoundingErr π u k) (by omega)
    (by omega) hℓ cands hcands
    (multiHorizonGap_nonneg (monotone_discountedFilteredEigVals hP hrev hπ hπ_pos hγ0 hγ1) hk2 hkn)
    (multiHorizonWidth_nonneg (monotone_discountedFilteredEigVals hP hrev hπ hπ_pos hγ0 hγ1))
    (discountedHorizon_sandwich hP hrev hπ hπ_pos hγ0 hγ1 hu hk2 hkn) hrho
end MultiHorizonGuarantees

/-! ### 4. Choosing the Horizon Weights (Section 6.5) -/

section HorizonWeightChoices
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Unit-horizon specialization (Section 6.5): setting $T = 1$ and $w_0 = 1$ recovers the
one-step Frobenius objective $F(\mathcal O)$. -/
theorem finiteHorizonObj_unit_one (P : Matrix X X ℝ) (π : X → ℝ) {w : Fin 1 → ℝ}
    (hw : w 0 = 1) (O : Finpartition (Finset.univ : Finset X)) :
    finiteHorizonObj P π w O = frobeniusObj P π O := by
  rw [finiteHorizonObj_def, Fin.sum_univ_one]; simp [hw, frobeniusObjAt_one]

/-- Uniform-weight closed form (Section 6.5): for $w_t = 1$ and $u \ne 1$,
$\sum_{t=1}^T u^t = \frac{u(1 - u^T)}{1 - u}$, and at $u = 1$ the value is $T$. -/
theorem finiteFilterEigenval_uniform (T : ℕ) (u : ℝ) :
    (u ≠ 1 → finiteFilterEigenval (fun _ : Fin T ↦ (1 : ℝ)) u = u * (1 - u ^ T) / (1 - u)) ∧
      finiteFilterEigenval (fun _ : Fin T ↦ (1 : ℝ)) 1 = T := by
  have hsum (r : ℝ) : finiteFilterEigenval (fun _ : Fin T ↦ (1 : ℝ)) r =
      r * ∑ t ∈ Finset.range T, r ^ t := by
    simp only [finiteFilterEigenval_def, one_mul, pow_succ', ← mul_sum, Fin.sum_univ_eq_sum_range]
  refine ⟨fun hu ↦ ?_, by simp [hsum 1]⟩
  rw [hsum u, geom_sum_eq hu T]
  have h1 : 1 - u ≠ 0 := sub_ne_zero.mpr hu.symm
  have h2 : u - 1 ≠ 0 := sub_ne_zero.mpr hu
  field_simp [h1, h2]; ring

/-- Geometric random horizon expectation identity (Section 6.5): for $0 \le \gamma < 1$ and
success probability $p = 1 - \gamma$ (so $p \in [0, 1]$ enforces $\gamma \ge 0$),
$(1 - \gamma) F_\gamma^\infty(\mathcal O) = \mathbb E[F(P^{K + 1}, \mathcal O)]$ where
$K \sim \mathrm{Geom}(p)$. -/
theorem discountedHorizonObj_eq_expectation_geometricMeasure (P : Matrix X X ℝ) (π : X → ℝ)
    {γ : ℝ} (hγ1 : γ < 1) {p : unitInterval} (hp_eq : (p : ℝ) = 1 - γ)
    (O : Finpartition (Finset.univ : Finset X)) : (1 - γ) * discountedHorizonObj P π γ O =
      ∫ k : ℕ, frobeniusObjAt P π (k + 1) O ∂(ProbabilityTheory.geometricMeasure p) := by
  have hp : p ≠ 0 := Subtype.coe_ne_coe.mp (by rw [hp_eq]; exact (sub_pos.mpr hγ1).ne')
  rw [ProbabilityTheory.integral_geometricMeasure hp, discountedHorizonObj_def, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_; rw [hp_eq, sub_sub_cancel, smul_eq_mul]; ring

/-- Mean effective horizon (Section 6.5): for $\tau = K + 1$ with $K \sim \mathrm{Geom}(1 - \gamma)$
and $0 \le \gamma < 1$, $\mathbb E[\tau] = (1 - \gamma)^{-1}$. -/
theorem expectation_geometricHorizon_eq_inv {γ : ℝ} (hγ1 : γ < 1)
    {p : unitInterval} (hp_eq : (p : ℝ) = 1 - γ) :
    ∫ k : ℕ, ((k : ℝ) + 1) ∂(ProbabilityTheory.geometricMeasure p) = (1 - γ)⁻¹ := by
  have hp : p ≠ 0 := Subtype.coe_ne_coe.mp (by rw [hp_eq]; exact (sub_pos.mpr hγ1).ne')
  have hγ0 : 0 ≤ γ := by linarith [p.2.2]
  rw [ProbabilityTheory.integral_geometricMeasure hp]
  have hnorm : ‖γ‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hγ0]; exact hγ1
  have hsum1 : Summable (fun k : ℕ ↦ (k : ℝ) * γ ^ k) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable
  have hsum2 : Summable (fun k : ℕ ↦ γ ^ k) := summable_geometric_of_lt_one hγ0 hγ1
  have heq : (fun k : ℕ ↦ ((1 - (p : ℝ)) ^ k * (p : ℝ)) • ((k : ℝ) + 1)) =
      fun k : ℕ ↦ (1 - γ) * ((k : ℝ) * γ ^ k + γ ^ k) := by
    ext k; rw [hp_eq, sub_sub_cancel, smul_eq_mul]; ring
  rw [heq, tsum_mul_left, hsum1.tsum_add hsum2, tsum_coe_mul_geometric_of_norm_lt_one hnorm,
    tsum_geometric_of_lt_one hγ0 hγ1]
  have h1g : 1 - γ ≠ 0 := (sub_pos.mpr hγ1).ne'
  field_simp [h1g]; ring
end HorizonWeightChoices

end Papers.arxiv_2608_21466
