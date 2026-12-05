module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashant Mehta, Sean Meyn, "Optimistic
   Training and Convergence of Q-Learning -- Extended Version", arXiv:2602.06146 (v1),
   https://arxiv.org/abs/2602.06146. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06146.Defs

/-!
# Doeblin Minorization, Deviation Matrices, and Uniform Resolvent Bounds

Dobrushin contraction estimates, closed-form deviation matrices, the Markovian Poisson identity,
and uniform parameter-independent operator-norm bounds on the tamed joint deviation matrix and
shifted resolvent $(I - T_\theta + \mathbf{1}\mathbf{1}^\top)^{-1}$ for `arXiv:2602.06146v1`,
Sections 2.3 and 2.5, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_06146.osc_mulVec_pow_le_of_minorization`: Dobrushin minorization
  oscillation contraction rate $(1 - \delta)^k$.
* `Papers.arxiv_2602_06146.unichainDeviationMatrix`,
  `Papers.arxiv_2602_06146.one_sub_add_ones_inv_eq_of_isUnichain`: closed-form deviation matrix
  and shifted resolvent decomposition for unichain stochastic matrices.
* `Papers.arxiv_2602_06146.tamedDeviationMatrix`,
  `Papers.arxiv_2602_06146.one_sub_tamedJointMatrix_mulVec_tamedDeviationMatrix`: joint
  state-action deviation matrix $D_\theta$ and Poisson equation $(I - T_\theta) D_\theta f =
  f - (\varpi_\theta^\top f)\mathbf{1}$.
* `Papers.arxiv_2602_06146.exists_uniform_bound_tamedDeviationMatrix`,
  `Papers.arxiv_2602_06146.exists_uniform_bound_tamedJoint_shiftedInv`: uniform Doeblin
  bounds on $D_\theta$ and $(I - T_\theta + \mathbf{1}\mathbf{1}^\top)^{-1}$ over all
  $\kappa \in \mathbb{R}$ and $\theta \in \mathbb{R}^d$.
-/

@[expose] public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Topology
open scoped BigOperators Matrix

namespace Papers.arxiv_2602_06146

section DoeblinAndResolvent

/-- Finite-sum bound $| \sum_i a_i b_i | \le |ι| A B$ from coordinatewise bounds
$|a_i| \le A$ and $|b_i| \le B$. -/
lemma abs_sum_mul_le {ι : Type*} [Fintype ι] (a b : ι → ℝ) {A B : ℝ} (hA : 0 ≤ A)
    (ha : ∀ i, |a i| ≤ A) (hb : ∀ i, |b i| ≤ B) :
    |∑ i : ι, a i * b i| ≤ (Fintype.card ι : ℝ) * A * B := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
    show |a i * b i| ≤ A * B by
      rw [abs_mul]; exact mul_le_mul (ha i) (hb i) (abs_nonneg _) hA).trans_eq ?_)
  simp [mul_assoc]

/-- Convex-combination bound $| \sum_i p_i f_i | \le B$ when $p$ is a probability vector and
$|f_i| \le B$ pointwise. -/
lemma abs_sum_prob_mul_le {ι : Type*} [Fintype ι] {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i : ι, p i = 1) (f : ι → ℝ) {B : ℝ} (hf : ∀ i, |f i| ≤ B) :
    |∑ i : ι, p i * f i| ≤ B :=
  calc |∑ i : ι, p i * f i|
      ≤ ∑ i : ι, |p i * f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : ι, p i * B := Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul, abs_of_nonneg (hp i)]
        exact mul_le_mul_of_nonneg_left (hf i) (hp i)
    _ = B := by rw [← Finset.sum_mul, hsum, one_mul]

private lemma isStochasticMatrix_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} (hT : IsStochasticMatrix T) : ∀ n : ℕ, IsStochasticMatrix (T ^ n)
  | 0 => (isStochasticMatrix_iff _).mpr ⟨fun i j ↦ by rw [pow_zero, Matrix.one_apply]; split_ifs <;>
      positivity, fun i ↦ by rw [pow_zero]; simp [Matrix.one_apply]⟩
  | n + 1 => by
    have ih := isStochasticMatrix_pow hT n
    refine (isStochasticMatrix_iff _).mpr ⟨fun i j ↦ by
      rw [pow_succ]; exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (ih.nonneg i k) (hT.nonneg k j),
      fun i ↦ by
        rw [pow_succ]; simp_rw [Matrix.mul_apply]; rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, hT.row_sum, mul_one]; exact ih.row_sum i⟩

private lemma osc_mulVec_le_of_stochastic {ι : Type*} [Fintype ι] {S : Matrix ι ι ℝ}
    (hS : IsStochasticMatrix S) {g : ι → ℝ} {B : ℝ}
    (hg : ∀ w₁ w₂ : ι, |g w₁ - g w₂| ≤ B) (z₁ z₂ : ι) : |(S *ᵥ g) z₁ - (S *ᵥ g) z₂| ≤ B := by
  have hdiff : (S *ᵥ g) z₁ - (S *ᵥ g) z₂ =
      ∑ w₁ : ι, S z₁ w₁ * ∑ w₂ : ι, S z₂ w₂ * (g w₁ - g w₂) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Matrix.mulVec, dotProduct]
    congr 1
    · exact Finset.sum_congr rfl fun w₁ _ ↦ by
        rw [show (∑ w₂ : ι, S z₁ w₁ * (S z₂ w₂ * g w₁)) = (S z₁ w₁ * g w₁) * ∑ w₂ : ι, S z₂ w₂ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hS.row_sum z₂, mul_one]
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun w₂ _ ↦ by
        rw [← Finset.sum_mul, hS.row_sum z₁, one_mul]
  rw [hdiff]; exact abs_sum_prob_mul_le (hS.nonneg z₁) (hS.row_sum z₁) _ fun w₁ ↦
    abs_sum_prob_mul_le (hS.nonneg z₂) (hS.row_sum z₂) _ fun w₂ ↦ hg w₁ w₂

/-- **Dobrushin minorization contraction**: if $(T^m)_{z,z'} \ge \delta \mu(z')$ for a pmf $\mu$
and $\delta \in (0, 1)$, then the oscillation of $T^{km} f$ contracts at rate $(1 - \delta)^k$. -/
theorem osc_mulVec_pow_le_of_minorization {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} (hT : IsStochasticMatrix T) {μ : ι → ℝ} (hμ : IsProbDist μ)
    {δ : ℝ} (hδ₁ : δ < 1) {m : ℕ}
    (hmin : ∀ z z' : ι, δ * μ z' ≤ (T ^ m) z z') :
    ∀ (k : ℕ) (f : ι → ℝ) (z₁ z₂ : ι),
      |((T ^ (k * m)) *ᵥ f) z₁ - ((T ^ (k * m)) *ᵥ f) z₂| ≤ (1 - δ) ^ k * (2 * ‖f‖) := by
  intro k f; have hTm := isStochasticMatrix_pow hT m
  induction k with
  | zero =>
    intro z₁ z₂; simp only [Nat.zero_mul, pow_zero, Matrix.one_mulVec, one_mul]
    exact (abs_sub _ _).trans ((add_le_add (norm_le_pi_norm f z₁)
      (norm_le_pi_norm f z₂)).trans_eq (two_mul ‖f‖).symm)
  | succ k ih =>
    intro z₁ z₂
    let Q : Matrix ι ι ℝ := Matrix.of fun z z' ↦ ((T ^ m) z z' - δ * μ z') / (1 - δ)
    have hQ : IsStochasticMatrix Q := (isStochasticMatrix_iff _).mpr
      ⟨fun z z' ↦ div_nonneg (sub_nonneg.mpr (hmin z z')) (by linarith), fun z ↦ by
        simp only [Q, Matrix.of_apply, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum,
          hTm.row_sum z, hμ.sum_eq_one, mul_one]; exact div_self (by linarith)⟩
    set g := (T ^ (k * m)) *ᵥ f
    have hdecomp (z : ι) : ((T ^ m) *ᵥ g) z = δ * (μ ⬝ᵥ g) + (1 - δ) * (Q *ᵥ g) z := by
      simp only [Matrix.mulVec, dotProduct, Q, Matrix.of_apply, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z' _ ↦ by field_simp [show 1 - δ ≠ 0 by linarith]; ring
    rw [show T ^ ((k + 1) * m) *ᵥ f = (T ^ m) *ᵥ g by
        rw [Nat.add_mul, one_mul, add_comm, pow_add, Matrix.mulVec_mulVec],
      hdecomp z₁, hdecomp z₂, show δ * (μ ⬝ᵥ g) + (1 - δ) * (Q *ᵥ g) z₁ -
        (δ * (μ ⬝ᵥ g) + (1 - δ) * (Q *ᵥ g) z₂) = (1 - δ) * ((Q *ᵥ g) z₁ - (Q *ᵥ g) z₂) by ring,
      abs_mul, abs_of_pos (by linarith), pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left (osc_mulVec_le_of_stochastic hQ ih z₁ z₂) (by linarith)

private lemma norm_mulVec_le_of_stochastic {ι : Type*} [Fintype ι]
    {S : Matrix ι ι ℝ} (hS : IsStochasticMatrix S) (f : ι → ℝ) : ‖S *ᵥ f‖ ≤ ‖f‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg f)).mpr fun z ↦
    abs_sum_prob_mul_le (hS.nonneg z) (hS.row_sum z) f (norm_le_pi_norm f)

private lemma stationary_dotProduct_pow_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} {π : ι → ℝ} (hstat : IsStationaryMeasure T π) :
    ∀ (n : ℕ) (f : ι → ℝ), π ⬝ᵥ ((T ^ n) *ᵥ f) = π ⬝ᵥ f
  | 0, _ => by simp
  | n + 1, f => by
    rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hstat]
    exact stationary_dotProduct_pow_mulVec hstat n f

private lemma abs_pow_sub_stationary_le_of_minorization {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} (hU : T.IsUnichain) {μ : ι → ℝ} (hμ : IsProbDist μ)
    {δ : ℝ} (hδ₁ : δ < 1) {m : ℕ}
    (hmin : ∀ z z' : ι, δ * μ z' ≤ (T ^ m) z z') (k r : ℕ) (z z' : ι) :
    |(T ^ (k * m + r)) z z' - hU.stationary z'| ≤ 2 * (1 - δ) ^ k := by
  let e : ι → ℝ := Pi.single z' 1; let g : ι → ℝ := (T ^ r) *ᵥ e
  have hg_norm : ‖g‖ ≤ 1 := (norm_mulVec_le_of_stochastic
    (isStochasticMatrix_pow hU.isStochasticMatrix r) e).trans
    ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun w ↦ by by_cases hw : w = z' <;> simp [e, hw])
  have heval (w : ι) : ((T ^ (k * m)) *ᵥ g) w = (T ^ (k * m + r)) w z' := by
    rw [show (T ^ (k * m)) *ᵥ g = (T ^ (k * m + r)) *ᵥ e by rw [pow_add, Matrix.mulVec_mulVec],
      Matrix.mulVec, dotProduct]; simp [e, Pi.single_apply]
  have hstat_g : hU.stationary ⬝ᵥ ((T ^ (k * m)) *ᵥ g) = hU.stationary z' := by
    rw [stationary_dotProduct_pow_mulVec hU.isStationaryMeasure_stationary (k * m) g,
      stationary_dotProduct_pow_mulVec hU.isStationaryMeasure_stationary r e]
    simp [dotProduct, e, Pi.single_apply]
  have hdiff : (T ^ (k * m + r)) z z' - hU.stationary z' =
      ∑ w : ι, hU.stationary w * (((T ^ (k * m)) *ᵥ g) z - ((T ^ (k * m)) *ᵥ g) w) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hU.isProbDist_stationary.sum_eq_one, one_mul, heval z]
    exact congrArg (_ - ·) hstat_g.symm
  rw [hdiff]; refine abs_sum_prob_mul_le hU.isProbDist_stationary.nonneg
    hU.isProbDist_stationary.sum_eq_one _ fun w ↦ ?_
  calc |((T ^ (k * m)) *ᵥ g) z - ((T ^ (k * m)) *ᵥ g) w|
      ≤ (1 - δ) ^ k * (2 * ‖g‖) :=
        osc_mulVec_pow_le_of_minorization hU.isStochasticMatrix hμ hδ₁ hmin k g z w
    _ ≤ 2 * (1 - δ) ^ k := by nlinarith [pow_nonneg (show 0 ≤ 1 - δ by linarith) k]

/-- Closed-form deviation matrix $(I - \Pi_M)(I - M + \mathbf{1}\mathbf{1}^\top)^{-1}$. -/
noncomputable def unichainDeviationMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 - Matrix.of fun _ j ↦ unichainStationaryVec M j) *
    (1 - M + Matrix.of fun _ _ : ι ↦ (1 : ℝ))⁻¹

/-- Definitional formula for `unichainDeviationMatrix`. -/
lemma unichainDeviationMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    unichainDeviationMatrix M = (1 - Matrix.of fun _ j ↦ unichainStationaryVec M j) *
      (1 - M + Matrix.of fun _ _ : ι ↦ (1 : ℝ))⁻¹ := rfl

/-- Agreement of `unichainDeviationMatrix` with `Matrix.IsUnichain.deviationMatrix`. -/
lemma unichainDeviationMatrix_eq_deviationMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsUnichain) : unichainDeviationMatrix M = hM.deviationMatrix := by
  rw [unichainDeviationMatrix_def, unichainStationaryVec_eq_stationary hM,
    ← hM.stationaryMatrix_def,
    hM.deviationMatrix_eq_one_sub_stationaryMatrix_mul_one_sub_add_ones_inv]

/-- Formula expressing $(I - P + \mathbf{1}\mathbf{1}^\top)^{-1}$ via `deviationMatrix`. -/
lemma one_sub_add_ones_inv_eq_of_isUnichain {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : P.IsUnichain) :
    (1 - P + Matrix.of fun _ _ : ι ↦ (1 : ℝ))⁻¹ =
      (1 - ((Fintype.card ι : ℝ)⁻¹) • Matrix.of fun _ _ : ι ↦ (1 : ℝ)) * hP.deviationMatrix +
        ((Fintype.card ι : ℝ)⁻¹) • hP.stationaryMatrix := by
  have : Nonempty ι := hP.nonempty
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  set J : Matrix ι ι ℝ := Matrix.of fun _ _ : ι ↦ (1 : ℝ); set c : ℝ := (Fintype.card ι : ℝ)⁻¹
  set R : Matrix ι ι ℝ := (1 - c • J) * hP.deviationMatrix + c • hP.stationaryMatrix
  have hPJ : P * J = J := by ext i j; simp [J, Matrix.mul_apply, hP.isStochasticMatrix.row_sum i]
  have hJJ : J * J = (Fintype.card ι : ℝ) • J := by ext i j; simp [J, Matrix.mul_apply]
  have hJPi : J * hP.stationaryMatrix = (Fintype.card ι : ℝ) • hP.stationaryMatrix := by
    ext i j; simp [J, Matrix.mul_apply, Matrix.IsUnichain.stationaryMatrix_apply]
  have h1 : (1 - P) * R = 1 - hP.stationaryMatrix := by
    have h1PJ : (1 - P) * J = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hPJ, sub_self]
    have h1PPi : (1 - P) * hP.stationaryMatrix = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, hP.mul_stationaryMatrix, sub_self]
    simp only [R, Matrix.mul_add, mul_smul_comm, ← Matrix.mul_assoc, h1PPi, smul_zero, add_zero,
      Matrix.mul_sub, Matrix.mul_one, h1PJ, sub_zero, hP.one_sub_mul_deviationMatrix]
  have h2 : J * R = hP.stationaryMatrix := by
    have hJc : J * (1 - c • J) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, mul_smul_comm, hJJ, smul_smul, inv_mul_cancel₀ hcard,
        one_smul, sub_self]
    simp only [R, c, Matrix.mul_add, ← Matrix.mul_assoc, mul_smul_comm, hJc, Matrix.zero_mul,
      zero_add, hJPi, smul_smul, inv_mul_cancel₀ hcard, one_smul]
  calc (1 - P + J)⁻¹ = ((1 - P + J)⁻¹ * (1 - P + J)) * R := by
        rw [Matrix.mul_assoc, Matrix.add_mul, h1, h2, sub_add_cancel, Matrix.mul_one]
    _ = R := by rw [hP.inv_mul_one_sub_add_ones, Matrix.one_mul]

private lemma abs_deviationMatrix_le_of_minorization {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} (hU : T.IsUnichain) {μ : ι → ℝ} (hμ : IsProbDist μ)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) {m : ℕ} (hm : 1 ≤ m)
    (hmin : ∀ z z' : ι, δ * μ z' ≤ (T ^ m) z z') (z z' : ι) :
    |hU.deviationMatrix z z'| ≤ 2 * (m : ℝ) / δ := by
  have hsum_ident (K : ℕ) :
      (hU.deviationMatrix - hU.deviationMatrix * (T ^ (K * m) - hU.stationaryMatrix)) z z' =
        ∑ t ∈ Finset.range (K * m), ((T ^ t) z z' - hU.stationary z') := by
    rw [show hU.deviationMatrix - hU.deviationMatrix * (T ^ (K * m) - hU.stationaryMatrix) =
      ∑ t ∈ Finset.range (K * m), (T ^ t - hU.stationaryMatrix) by
        calc _ = hU.deviationMatrix * (1 - T ^ (K * m)) +
                hU.deviationMatrix * hU.stationaryMatrix := by
              rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one]; abel
          _ = _ := by rw [hU.deviationMatrix_mul_stationaryMatrix, add_zero,
              hU.deviationMatrix_mul_one_sub_pow], Matrix.sum_apply]
    exact Finset.sum_congr rfl fun t _ ↦ by simp [Matrix.IsUnichain.stationaryMatrix_apply]
  have hpow_tendsto (w : ι) :
      Tendsto (fun K : ℕ ↦ (T ^ (K * m) - hU.stationaryMatrix) w z') atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun K ↦ ?_) (by simpa [mul_zero] using (Tendsto.const_mul (2 : ℝ)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 - δ) (by linarith) (by linarith))))
    rw [Real.norm_eq_abs, Matrix.sub_apply, Matrix.IsUnichain.stationaryMatrix_apply]
    simpa using abs_pow_sub_stationary_le_of_minorization hU hμ hδ₁ hmin K 0 w z'
  have hrhs_tendsto :
      Tendsto (fun K : ℕ ↦ |∑ t ∈ Finset.range (K * m), ((T ^ t) z z' - hU.stationary z')|)
        atTop (𝓝 |hU.deviationMatrix z z'|) := by
    have hmul_zero : Tendsto (fun K : ℕ ↦ ∑ w : ι, hU.deviationMatrix z w *
        (T ^ (K * m) - hU.stationaryMatrix) w z') atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∑ _w : ι, 0 by simp]
      exact tendsto_finsetSum Finset.univ fun w _ ↦ by
        simpa [mul_zero] using Tendsto.const_mul (hU.deviationMatrix z w) (hpow_tendsto w)
    have hlim : Tendsto (fun K : ℕ ↦ |hU.deviationMatrix z z' - ∑ w : ι,
        hU.deviationMatrix z w * (T ^ (K * m) - hU.stationaryMatrix) w z'|)
        atTop (𝓝 |hU.deviationMatrix z z'|) := by
      simpa using ((tendsto_const_nhds (x := hU.deviationMatrix z z')).sub hmul_zero).abs
    refine hlim.congr fun K ↦ ?_
    have hid := hsum_ident K; rw [Matrix.sub_apply, Matrix.mul_apply] at hid
    exact congrArg abs hid
  have hblock (K : ℕ) : ∑ t ∈ Finset.range (K * m), |(T ^ t) z z' - hU.stationary z'| ≤
      2 * (m : ℝ) * ∑ k ∈ Finset.range K, (1 - δ) ^ k := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, mul_add]
      refine add_le_add ih ((Finset.sum_le_sum fun r _ ↦
        abs_pow_sub_stationary_le_of_minorization hU hμ hδ₁ hmin K r z z').trans ?_)
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; linarith
  refine le_of_tendsto hrhs_tendsto (Filter.Eventually.of_forall fun K ↦
    (Finset.abs_sum_le_sum_abs _ _).trans ((hblock K).trans ?_))
  have hgeom : ∑ k ∈ Finset.range K, (1 - δ) ^ k ≤ 1 / δ := by
    rw [le_div_iff₀ hδ₀]; linarith [geom_sum_mul_neg (1 - δ) K,
      pow_nonneg (show 0 ≤ 1 - δ by linarith) K]
  exact (mul_le_mul_of_nonneg_left hgeom (by positivity)).trans_eq (by ring)

/-- Joint state-action deviation matrix $D_\theta$ under the $(\varepsilon, \kappa)$-tamed Gibbs
policy. -/
noncomputable def tamedDeviationMatrix {S A : Type*} {d : ℕ}
    [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (P : S → A → S → ℝ) (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (ν : A → ℝ) (ε κ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) : Matrix (S × A) (S × A) ℝ :=
  unichainDeviationMatrix (tamedJointMatrix P ψ ν ε κ θ)

/-- Definitional formula for `tamedDeviationMatrix`. -/
lemma tamedDeviationMatrix_def {S A : Type*} {d : ℕ}
    [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (P : S → A → S → ℝ) (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (ν : A → ℝ) (ε κ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    tamedDeviationMatrix P ψ ν ε κ θ = unichainDeviationMatrix (tamedJointMatrix P ψ ν ε κ θ) :=
  rfl

/-- Identification of `tamedDeviationMatrix` with `IsUnichain.deviationMatrix` on `S × A`. -/
lemma tamedDeviationMatrix_eq_deviationMatrix {S A : Type*} {d : ℕ}
    [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) {ν : A → ℝ} (hν : IsProbDist ν)
    (hU : (mdpPolicyTransitionMatrix P (obliviousPolicyMatrix ν)).IsUnichain)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (κ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    tamedDeviationMatrix P ψ ν ε κ θ =
      (isUnichain_jointTransitionMatrix_of_isUnichain hP
        (isStochasticMatrix_tamedGibbsPolicy ψ hν hε₀.le hε₁ κ θ)
        (isUnichain_tamedStateMatrix_of_oblivious hP ψ hν hU hε₀ hε₁ κ θ)).deviationMatrix :=
  unichainDeviationMatrix_eq_deviationMatrix _

/-- Poisson equation $(I - T_\theta) D_\theta f = f - (\varpi_\theta^\top f) \mathbf{1}$ for
`tamedDeviationMatrix`. -/
theorem one_sub_tamedJointMatrix_mulVec_tamedDeviationMatrix {S A : Type*} {d : ℕ}
    [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) {ν : A → ℝ} (hν : IsProbDist ν)
    (hU : (mdpPolicyTransitionMatrix P (obliviousPolicyMatrix ν)).IsUnichain)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (κ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) (f : S × A → ℝ) :
    (1 - tamedJointMatrix P ψ ν ε κ θ) *ᵥ (tamedDeviationMatrix P ψ ν ε κ θ *ᵥ f) =
      f - (tamedJointStationary P ψ ν ε κ θ ⬝ᵥ f) • (1 : S × A → ℝ) := by
  rw [tamedDeviationMatrix_eq_deviationMatrix hP ψ hν hU hε₀ hε₁ κ θ,
    tamedJointStationary_eq_stationary hP ψ hν hU hε₀ hε₁ κ θ]
  exact (isUnichain_jointTransitionMatrix_of_isUnichain hP
    (isStochasticMatrix_tamedGibbsPolicy ψ hν hε₀.le hε₁ κ θ)
    (isUnichain_tamedStateMatrix_of_oblivious hP ψ hν hU hε₀ hε₁ κ θ)
    ).one_sub_mulVec_deviationMatrix_mulVec f

/-- Definitional equation for `unichainStationaryVec`. -/
lemma unichainStationaryVec_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (j : ι) :
    unichainStationaryVec M j = ∑ i : ι, (1 - M + Matrix.of fun _ _ : ι ↦ (1 : ℝ))⁻¹ i j := rfl

/-- Entrywise expansion of `tamedStateMatrix`. -/
lemma tamedStateMatrix_apply {S A : Type*} {d : ℕ} [Fintype A]
    (P : S → A → S → ℝ) (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (ν : A → ℝ) (ε κ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) (x x' : S) :
    tamedStateMatrix P ψ ν ε κ θ x x' =
      ∑ u : A, P x u x' * tamedGibbsPolicy ψ ν ε κ θ x u := rfl

/-- Definitional formula for `tamedJointMatrix`. -/
lemma tamedJointMatrix_def {S A : Type*} {d : ℕ} [Fintype A]
    (P : S → A → S → ℝ) (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (ν : A → ℝ) (ε κ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    tamedJointMatrix P ψ ν ε κ θ =
      jointTransitionMatrix P (tamedGibbsPolicy ψ ν ε κ θ) := rfl

/-- Entrywise expansion of `tamedJointMatrix`. -/
lemma tamedJointMatrix_apply {S A : Type*} {d : ℕ} [Fintype A]
    (P : S → A → S → ℝ) (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (ν : A → ℝ) (ε κ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) (z z' : S × A) :
    tamedJointMatrix P ψ ν ε κ θ z z' =
      P z.1 z.2 z'.1 * tamedGibbsPolicy ψ ν ε κ θ z'.1 z'.2 := rfl

/-- Entrywise expansion of `tamedJointStationary`. -/
lemma tamedJointStationary_apply {S A : Type*} {d : ℕ}
    [Fintype S] [DecidableEq S] [Fintype A]
    (P : S → A → S → ℝ) (ψ : S × A → EuclideanSpace ℝ (Fin d))
    (ν : A → ℝ) (ε κ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) (z : S × A) :
    tamedJointStationary P ψ ν ε κ θ z =
      tamedStateStationary P ψ ν ε κ θ z.1 * tamedGibbsPolicy ψ ν ε κ θ z.1 z.2 := rfl

private lemma tamedJointMatrix_minorization {S A : Type*} {d : ℕ}
    [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) {ν : A → ℝ} (hν : IsProbDist ν)
    (hU : (mdpPolicyTransitionMatrix P (obliviousPolicyMatrix ν)).IsUnichain)
    {m : ℕ} (hm : ∀ i j : S, (1 / 2 : ℝ) * hU.stationary j ≤
      ((mdpPolicyTransitionMatrix P (obliviousPolicyMatrix ν)) ^ m) i j)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (κ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) (z z' : S × A) :
    (ε ^ (m + 1) / 2) * jointStationaryOfState hU.stationary (obliviousPolicyMatrix ν) z' ≤
      ((tamedJointMatrix P ψ ν ε κ θ) ^ (m + 1)) z z' := by
  rw [tamedJointMatrix_def, jointTransitionMatrix_pow_succ]
  have hpow := pow_ge_smul_pow_of_entrywise_le hε₀.le
    (fun i j ↦ hU.isStochasticMatrix.nonneg i j)
    (tamedStateMatrix_ge_mul_oblivious hP ψ hε₁ κ θ) m
  have hstate : (ε ^ m / 2) * hU.stationary z'.1 ≤ ∑ x₁ : S, P z.1 z.2 x₁ *
      ((mdpPolicyTransitionMatrix P (tamedGibbsPolicy ψ ν ε κ θ)) ^ m) x₁ z'.1 := by
    rw [show (ε ^ m / 2) * hU.stationary z'.1 =
      ∑ x₁ : S, P z.1 z.2 x₁ * ((ε ^ m / 2) * hU.stationary z'.1) by
        rw [← Finset.sum_mul, hP.sum_eq_one z.1 z.2, one_mul]]
    refine Finset.sum_le_sum fun x₁ _ ↦ mul_le_mul_of_nonneg_left (le_trans ?_ (hpow x₁ z'.1))
      (hP.nonneg z.1 z.2 x₁)
    rw [show ε ^ m / 2 * hU.stationary z'.1 = ε ^ m * ((1 / 2 : ℝ) * hU.stationary z'.1) by ring]
    exact mul_le_mul_of_nonneg_left (hm x₁ z'.1) (pow_nonneg hε₀.le m)
  have hpol : ε * ν z'.2 ≤ tamedGibbsPolicy ψ ν ε κ θ z'.1 z'.2 := by
    rw [tamedGibbsPolicy_apply]; linarith [mul_nonneg (show 0 ≤ 1 - ε by linarith)
      (tamedGibbsCore_pos ψ κ θ z'.1 z'.2).le]
  rw [jointStationaryOfState_apply, obliviousPolicyMatrix_apply,
    show ε ^ (m + 1) / 2 * (hU.stationary z'.1 * ν z'.2) =
      ((ε ^ m / 2) * hU.stationary z'.1) * (ε * ν z'.2) by rw [pow_succ]; ring]
  exact mul_le_mul hstate hpol (mul_nonneg hε₀.le (hν.nonneg z'.2))
    (le_trans (mul_nonneg (by positivity) (hU.isProbDist_stationary.nonneg z'.1)) hstate)

/-- **Uniform parameter-independent bound on `tamedDeviationMatrix`**: when the oblivious chain is
an aperiodic unichain and $\varepsilon \in (0, 1]$, all entries and $L^\infty$ operator norms of
`tamedDeviationMatrix P ψ ν ε κ θ` are bounded uniformly over all $\kappa \in \mathbb{R}$ and
$\theta \in \mathbb{R}^d$. -/
theorem exists_uniform_bound_tamedDeviationMatrix {S A : Type*} {d : ℕ}
    [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) {ν : A → ℝ} (hν : IsProbDist ν)
    (hApU : IsAperiodicUnichain (mdpPolicyTransitionMatrix P (obliviousPolicyMatrix ν)))
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ C_dev > (0 : ℝ), ∀ (κ : ℝ) (θ : EuclideanSpace ℝ (Fin d)),
      (∀ z z' : S × A, |tamedDeviationMatrix P ψ ν ε κ θ z z'| ≤ C_dev) ∧
      (∀ (f : S × A → ℝ) (z : S × A),
        |(tamedDeviationMatrix P ψ ν ε κ θ *ᵥ f) z| ≤
          (Fintype.card (S × A) : ℝ) * C_dev * ‖f‖) := by
  obtain ⟨m, _, hm⟩ := exists_doeblin_minorization_of_isAperiodicUnichain hApU
  set δ : ℝ := ε ^ (m + 1) / 2; have hδ₀ : 0 < δ := by positivity
  have hδ₁ : δ < 1 := by simp only [δ]; linarith [pow_le_one₀ (n := m + 1) hε₀.le hε₁]
  have hμ := isProbDist_jointStationaryOfState hApU.isUnichain.isProbDist_stationary
    (isStochasticMatrix_obliviousPolicyMatrix hν)
  refine ⟨2 * ((m + 1 : ℕ) : ℝ) / δ, by positivity, fun κ θ ↦ ?_⟩
  have hU_joint := isUnichain_jointTransitionMatrix_of_isUnichain hP
    (isStochasticMatrix_tamedGibbsPolicy ψ hν hε₀.le hε₁ κ θ)
    (isUnichain_tamedStateMatrix_of_oblivious hP ψ hν hApU.isUnichain hε₀ hε₁ κ θ)
  have hentry (z z' : S × A) :
      |tamedDeviationMatrix P ψ ν ε κ θ z z'| ≤ 2 * ((m + 1 : ℕ) : ℝ) / δ := by
    rw [tamedDeviationMatrix_eq_deviationMatrix hP ψ hν hApU.isUnichain hε₀ hε₁ κ θ]
    exact abs_deviationMatrix_le_of_minorization hU_joint hμ hδ₀ hδ₁ (Nat.le_add_left 1 m)
      (tamedJointMatrix_minorization hP ψ hν hApU.isUnichain hm hε₀ hε₁ κ θ) z z'
  exact ⟨hentry, fun f z ↦ abs_sum_mul_le _ f (by positivity) (hentry z) (norm_le_pi_norm f)⟩

/-- **Uniform parameter-independent bound on `(1 - T_θ + 11ᵀ)⁻¹`**. -/
theorem exists_uniform_bound_tamedJoint_shiftedInv {S A : Type*} {d : ℕ}
    [Fintype S] [DecidableEq S] [Nonempty S] [Fintype A] [DecidableEq A] [Nonempty A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) {ν : A → ℝ} (hν : IsProbDist ν)
    (hApU : IsAperiodicUnichain (mdpPolicyTransitionMatrix P (obliviousPolicyMatrix ν)))
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ C_inv > (0 : ℝ), ∀ (κ : ℝ) (θ : EuclideanSpace ℝ (Fin d)),
      (∀ z z' : S × A,
        |(1 - tamedJointMatrix P ψ ν ε κ θ + Matrix.of fun _ _ : S × A ↦ (1 : ℝ))⁻¹ z z'| ≤
          C_inv) ∧
      (∀ f : S × A → ℝ, (∑ z : S × A, tamedJointStationary P ψ ν ε κ θ z * f z = 0) →
        ∀ z : S × A,
          |((1 - tamedJointMatrix P ψ ν ε κ θ + Matrix.of fun _ _ : S × A ↦ (1 : ℝ))⁻¹ *ᵥ f) z| ≤
            C_inv * (Finset.univ.sup' Finset.univ_nonempty fun w ↦ |f w|)) := by
  obtain ⟨C_dev, hC_dev, hdev⟩ :=
    exists_uniform_bound_tamedDeviationMatrix hP ψ hν hApU hε₀ hε₁.le
  set N : ℝ := (Fintype.card (S × A) : ℝ); have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr Fintype.card_pos
  set C_mat : ℝ := 2 * C_dev + 1; refine ⟨N * C_mat, by positivity, fun κ θ ↦ ?_⟩
  have hU_joint : (tamedJointMatrix P ψ ν ε κ θ).IsUnichain :=
    isUnichain_jointTransitionMatrix_of_isUnichain hP
      (isStochasticMatrix_tamedGibbsPolicy ψ hν hε₀.le hε₁.le κ θ)
      (isUnichain_tamedStateMatrix_of_oblivious hP ψ hν hApU.isUnichain hε₀ hε₁.le κ θ)
  have hmat_bound (z z' : S × A) : |(1 - tamedJointMatrix P ψ ν ε κ θ +
        Matrix.of fun _ _ : S × A ↦ (1 : ℝ))⁻¹ z z'| ≤ C_mat := by
    have hD_eq : hU_joint.deviationMatrix = tamedDeviationMatrix P ψ ν ε κ θ :=
      (tamedDeviationMatrix_eq_deviationMatrix hP ψ hν hApU.isUnichain hε₀ hε₁.le κ θ).symm
    rw [one_sub_add_ones_inv_eq_of_isUnichain hU_joint, hD_eq, sub_mul, one_mul, smul_mul_assoc]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.of_apply, one_mul, smul_eq_mul, Matrix.IsUnichain.stationaryMatrix_apply]
    have h2 : |N⁻¹ * ∑ w : S × A, tamedDeviationMatrix P ψ ν ε κ θ w z'| ≤ C_dev := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hN)]
      exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun w _ ↦ (hdev κ θ).1 w z')) (by positivity)).trans_eq
        (by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          exact inv_mul_cancel_left₀ hN.ne' C_dev)
    have h3 : |N⁻¹ * hU_joint.stationary z'| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg (by positivity) (hU_joint.isProbDist_stationary.nonneg z'))]
      have hle1 : hU_joint.stationary z' ≤ 1 := by
        rw [← hU_joint.isProbDist_stationary.sum_eq_one]
        exact Finset.single_le_sum (fun w _ ↦ hU_joint.isProbDist_stationary.nonneg w)
          (mem_univ z')
      nlinarith [inv_le_one_of_one_le₀ hN1, hU_joint.isProbDist_stationary.nonneg z']
    have htri := abs_add_le
      (tamedDeviationMatrix P ψ ν ε κ θ z z' -
        N⁻¹ * ∑ w : S × A, tamedDeviationMatrix P ψ ν ε κ θ w z')
      (N⁻¹ * hU_joint.stationary z')
    have htri1 := abs_sub (tamedDeviationMatrix P ψ ν ε κ θ z z')
      (N⁻¹ * ∑ w : S × A, tamedDeviationMatrix P ψ ν ε κ θ w z')
    linarith [(hdev κ θ).1 z z']
  exact ⟨fun z z' ↦ by nlinarith [hmat_bound z z', show (0 : ℝ) < C_mat by positivity],
    fun f _ z ↦ abs_sum_mul_le _ f (by positivity) (hmat_bound z)
      fun w ↦ Finset.le_sup' (f := fun u : S × A ↦ |f u|) (mem_univ w)⟩

end DoeblinAndResolvent

end Papers.arxiv_2602_06146
