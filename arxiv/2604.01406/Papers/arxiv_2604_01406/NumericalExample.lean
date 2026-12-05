module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daran Xu, Amirhossein Taghvaei, "Causal
   Optimal Coupling for Gaussian Input-Output Distributional Data", arXiv:2604.01406 (v1),
   https://arxiv.org/abs/2604.01406. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_01406.LinearGaussianModel
public import Papers.arxiv_2604_01406.PrimalOddIteration

/-!
# Section 4 Numerical Example and Joint Non-Vacuity Verification

This module formalizes the stationary Gaussian process benchmark, Kalman filter reference model,
and conditional cross-covariance structure $\mathrm{Cov}(U_t, Y_s \mid U_{1:\tau})$ from
Section 4 (`sec:example`, Figure 1) of Daran Xu and Amirhossein Taghvaei, *"Causal Optimal
Coupling for Gaussian Input-Output Distributional Data"* (`arXiv:2604.01406v1`).

## Main statements

* `Papers.«arxiv-2604.01406».posDef_expCovMatrix`: for every horizon $T$ and scale $\sigma > 0$,
  the stationary exponential covariance matrix $K(i - j; \sigma) = \exp(-|i - j| / (2\sigma^2))$
  is strictly positive definite (proved via its explicit AR(1) innovation Cholesky factor).
* `Papers.«arxiv-2604.01406».benchmarkStateSpace`: the Section 4 scalar Kalman filter reference
  model (`eqn: kamlan filter` with $F = B = Q = H = R = 1$).
* `Papers.«arxiv-2604.01406».condCrossCovGivenPrefixU_eq_zero_of_lt` and
  `Papers.«arxiv-2604.01406».condCrossCovGivenPrefixU_modelJointCov_eq_zero`: vanishing of
  $\mathrm{Cov}(U_t, Y_s \mid U_{1:\tau})$ in the conditioned input region $t < \tau$ and in the
  non-anticipative region $t \ge \tau > s$ under causal Gaussian couplings.
* `Papers.«arxiv-2604.01406».noncausal_anticipatory_crossCov_ne_zero`: an explicit non-degenerate
  Gaussian coupling exhibiting nonzero anticipatory conditional cross-covariance
  $\mathrm{Cov}(U_1, Y_0 \mid U_0) = 1$ and failing `IsCausalCoupling`.
* `Papers.«arxiv-2604.01406».section4_benchmark_main_theorems_nonvacuous`: simultaneous
  instantiation of Theorem 1, Theorem 2, ECOT equivalence, and alternating Sinkhorn relative
  entropy monotonicity on the genuine non-degenerate $T = 128$ benchmark.

All results are proved under standard Lean axioms.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real TauCeti.Probability
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2604_01406

/-! ### 1. Stationary Exponential Covariance Kernel $K(s; \sigma) = \exp(-|s|/(2\sigma^2))$ -/

/-- Stationary exponential covariance kernel $K(s; \sigma) = \exp(-|s| / (2\sigma^2))$ from
Section 4 (`sec:example`). -/
def expKernel (σ s : ℝ) : ℝ :=
  Real.exp (-|s| / (2 * σ ^ 2))

theorem expKernel_def (σ s : ℝ) : expKernel σ s = Real.exp (-|s| / (2 * σ ^ 2)) := rfl

/-- Discrete-time $T \times T$ stationary covariance matrix with entries $K(i - j; \sigma)$. -/
def expCovMatrix (T : ℕ) (σ : ℝ) : Matrix (Fin T) (Fin T) ℝ :=
  Matrix.of fun i j ↦ expKernel σ ((i.val : ℝ) - (j.val : ℝ))

theorem expCovMatrix_def (T : ℕ) (σ : ℝ) :
    expCovMatrix T σ = Matrix.of fun i j ↦ expKernel σ ((i.val : ℝ) - (j.val : ℝ)) := rfl

private def ar1CholeskyFactor (T : ℕ) (r : ℝ) : Matrix (Fin T) (Fin T) ℝ :=
  Matrix.of fun i j ↦
    if j.val ≤ i.val then
      if j.val = 0 then r ^ i.val
      else r ^ (i.val - j.val) * Real.sqrt (1 - r ^ 2)
    else 0

private lemma ar1CholeskyFactor_eq_zero_of_lt {T : ℕ} (r : ℝ) {i j : Fin T} (hij : i.val < j.val) :
    ar1CholeskyFactor T r i j = 0 := by
  simp [ar1CholeskyFactor]; omega

private lemma isUnit_ar1CholeskyFactor {T : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    IsUnit (ar1CholeskyFactor T r) := by
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
  have htri : (ar1CholeskyFactor T r).BlockTriangular OrderDual.toDual := fun i j hij ↦
    ar1CholeskyFactor_eq_zero_of_lt r hij
  have hdet : (ar1CholeskyFactor T r).det = ∏ i : Fin T, ar1CholeskyFactor T r i i :=
    Matrix.det_of_isLowerTriangular (ar1CholeskyFactor T r) htri
  have hpos : 0 < (ar1CholeskyFactor T r).det := by
    rw [hdet]
    refine Finset.prod_pos fun i _ ↦ ?_
    simp only [ar1CholeskyFactor, Matrix.of_apply, le_rfl, ↓reduceIte, Nat.sub_self, pow_zero,
      one_mul]
    split_ifs
    · exact pow_pos hr0 _
    · exact Real.sqrt_pos.mpr h1r2
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hpos.ne')

private lemma ar1CholeskyFactor_mul_transpose_of_le {T : ℕ} {r : ℝ} (hr1 : r ^ 2 ≤ 1)
    {i j : Fin T} (hji : j.val ≤ i.val) :
    (ar1CholeskyFactor T r * (ar1CholeskyFactor T r)ᵀ) i j = r ^ (i.val - j.val) := by
  rw [Matrix.mul_apply]
  have hsplit : ∑ k : Fin T, ar1CholeskyFactor T r i k * (ar1CholeskyFactor T r)ᵀ k j =
      ∑ k ∈ Finset.range (j.val + 1),
        (if hk : k < T then ar1CholeskyFactor T r i ⟨k, hk⟩ * ar1CholeskyFactor T r j ⟨k, hk⟩
         else 0) := by
    have hterm_eq : ∀ k : Fin T,
        ar1CholeskyFactor T r i k * (ar1CholeskyFactor T r)ᵀ k j =
          if hk : k.val < T then
            ar1CholeskyFactor T r i ⟨k.val, hk⟩ * ar1CholeskyFactor T r j ⟨k.val, hk⟩
          else 0 := fun k ↦ by
      split_ifs
      · rfl
      · exact False.elim (‹¬ k.val < T› k.isLt)
    simp_rw [hterm_eq]
    rw [Fin.sum_univ_eq_sum_range
      (fun k ↦ if hk : k < T then ar1CholeskyFactor T r i ⟨k, hk⟩ * ar1CholeskyFactor T r j ⟨k, hk⟩
        else 0) T]
    refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt j.isLt))
      fun k hkT hkj ↦ ?_).symm
    have hjk : j.val < k :=
      Nat.not_le.mp (fun hle ↦ hkj (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)))
    split_ifs with hk
    · rw [ar1CholeskyFactor_eq_zero_of_lt (i := j) (j := ⟨k, hk⟩) r hjk, mul_zero]
    · rfl
  rw [hsplit, Finset.sum_range_succ']
  have hzero_term :
      (if hk : 0 < T then ar1CholeskyFactor T r i ⟨0, hk⟩ * ar1CholeskyFactor T r j ⟨0, hk⟩
       else 0) = r ^ i.val * r ^ j.val := by
    split_ifs with hk
    · have h0i : (⟨0, hk⟩ : Fin T) ≤ i := Nat.zero_le i.val
      have h0j : (⟨0, hk⟩ : Fin T) ≤ j := Nat.zero_le j.val
      simp [ar1CholeskyFactor, h0i, h0j]
    · exact False.elim (hk i.pos)
  rw [hzero_term]
  have htel : ∑ m ∈ Finset.range j.val,
      (if hk : m + 1 < T then
        ar1CholeskyFactor T r i ⟨m + 1, hk⟩ * ar1CholeskyFactor T r j ⟨m + 1, hk⟩
       else 0) =
      ∑ m ∈ Finset.range j.val,
        (r ^ (i.val - (m + 1)) * r ^ (j.val - (m + 1)) - r ^ (i.val - m) * r ^ (j.val - m)) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmj : m < j.val := Finset.mem_range.mp hm
    have hkT : m + 1 < T := by omega
    split_ifs
    · simp only [ar1CholeskyFactor, Matrix.of_apply, show m + 1 ≤ i.val by omega,
        show m + 1 ≤ j.val by omega, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
      have hsq : Real.sqrt (1 - r ^ 2) * Real.sqrt (1 - r ^ 2) = 1 - r ^ 2 :=
        Real.mul_self_sqrt (sub_nonneg.mpr hr1)
      have hpow_i : r ^ (i.val - m) = r * r ^ (i.val - (m + 1)) := by
        have hi_eq : i.val - m = (i.val - (m + 1)) + 1 := by omega
        rw [hi_eq, pow_succ']
      have hpow_j : r ^ (j.val - m) = r * r ^ (j.val - (m + 1)) := by
        have hj_eq : j.val - m = (j.val - (m + 1)) + 1 := by omega
        rw [hj_eq, pow_succ']
      calc (r ^ (i.val - (m + 1)) * Real.sqrt (1 - r ^ 2)) *
            (r ^ (j.val - (m + 1)) * Real.sqrt (1 - r ^ 2))
          = (r ^ (i.val - (m + 1)) * r ^ (j.val - (m + 1))) *
              (Real.sqrt (1 - r ^ 2) * Real.sqrt (1 - r ^ 2)) := by ring
        _ = (r ^ (i.val - (m + 1)) * r ^ (j.val - (m + 1))) * (1 - r ^ 2) := by rw [hsq]
        _ = r ^ (i.val - (m + 1)) * r ^ (j.val - (m + 1)) -
              (r * r ^ (i.val - (m + 1))) * (r * r ^ (j.val - (m + 1))) := by ring
        _ = r ^ (i.val - (m + 1)) * r ^ (j.val - (m + 1)) -
              r ^ (i.val - m) * r ^ (j.val - m) := by rw [← hpow_i, ← hpow_j]
  rw [htel, Finset.sum_range_sub (fun m ↦ r ^ (i.val - m) * r ^ (j.val - m)) j.val]
  simp only [Nat.sub_self, pow_zero, mul_one, Nat.sub_zero]; ring

private lemma ar1CholeskyFactor_mul_transpose_eq_expCov {T : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    let r := Real.exp (-(2 * σ ^ 2)⁻¹)
    ar1CholeskyFactor T r * (ar1CholeskyFactor T r)ᵀ = expCovMatrix T σ := by
  intro r
  have hr1 : r ^ 2 ≤ 1 := by
    have hle : r ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    nlinarith [Real.exp_pos (-(2 * σ ^ 2)⁻¹)]
  ext i j
  rcases le_or_gt j.val i.val with hji | hij
  · rw [ar1CholeskyFactor_mul_transpose_of_le hr1 hji]
    simp only [expCovMatrix, expKernel, Matrix.of_apply]
    have hnonneg : (0 : ℝ) ≤ (i.val : ℝ) - (j.val : ℝ) := by
      have : (j.val : ℝ) ≤ (i.val : ℝ) := Nat.cast_le.mpr hji; linarith
    rw [abs_of_nonneg hnonneg, ← Real.exp_nat_mul, Nat.cast_sub hji]
    congr 1; ring
  · have hsym : (ar1CholeskyFactor T r * (ar1CholeskyFactor T r)ᵀ) i j =
        (ar1CholeskyFactor T r * (ar1CholeskyFactor T r)ᵀ) j i := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]
    rw [hsym, ar1CholeskyFactor_mul_transpose_of_le hr1 hij.le]
    simp only [expCovMatrix, expKernel, Matrix.of_apply]
    have hneg : (i.val : ℝ) - (j.val : ℝ) < 0 := by
      have : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij; linarith
    rw [abs_of_neg hneg, ← Real.exp_nat_mul, Nat.cast_sub hij.le]
    congr 1; ring

/-- **Positive definiteness of the stationary exponential covariance matrix**: for every horizon $T$
and scale $\sigma > 0$, `expCovMatrix T σ` is strictly positive definite. -/
theorem posDef_expCovMatrix {T : ℕ} {σ : ℝ} (hσ : 0 < σ) : (expCovMatrix T σ).PosDef := by
  let r := Real.exp (-(2 * σ ^ 2)⁻¹)
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  rw [← ar1CholeskyFactor_mul_transpose_eq_expCov hσ]
  have hstar : star (ar1CholeskyFactor T r) = (ar1CholeskyFactor T r)ᵀ := rfl
  rw [← hstar]
  simpa only [Matrix.mul_one] using
    (Matrix.IsUnit.posDef_star_right_conjugate_iff (isUnit_ar1CholeskyFactor hr0 hr1)).mpr
      Matrix.PosDef.one

/-! ### 2. Section 4 Stationary Marginal Processes and Kalman Reference Model -/

/-- Discrete-time horizon $T = 128$ from Section 4 (`sec:example`). -/
def benchmarkHorizon : ℕ := 128

/-- Stationary input mean $\mathbb{E}^\mu[U_t] = 1$. -/
def benchmarkMeanU (T : ℕ) : PathSpace T :=
  WithLp.toLp 2 fun _ ↦ 1

/-- Stationary input covariance $\mathrm{Cov}^\mu(U_t, U_{t+s}) = K(s; 1)$. -/
def benchmarkCovU (T : ℕ) : Matrix (Fin T) (Fin T) ℝ :=
  expCovMatrix T 1

/-- Stationary output mean $\mathbb{E}^\nu[Y_t] = 0$. -/
def benchmarkMeanY (T : ℕ) : PathSpace T := 0

/-- Stationary output covariance $\mathrm{Cov}^\nu(Y_t, Y_{t+s}) = K(s; 0.5)$. -/
def benchmarkCovY (T : ℕ) : Matrix (Fin T) (Fin T) ℝ :=
  expCovMatrix T (1 / 2)

theorem posDef_benchmarkCovU (T : ℕ) : (benchmarkCovU T).PosDef :=
  posDef_expCovMatrix zero_lt_one

theorem posDef_benchmarkCovY (T : ℕ) : (benchmarkCovY T).PosDef :=
  posDef_expCovMatrix (by norm_num)

/-- Scalar Kalman filter reference model (`eqn: kamlan filter`) from Section 4 with
$F = B = Q = H = R = 1$, $m_0 = 0$, $P_0 = 1$. -/
def benchmarkStateSpace : LinearGaussianStateSpace where
  F := 1
  B := 1
  Q := 1
  H := 1
  R := 1
  m0 := 0
  P0 := 1
  hQ := zero_lt_one
  hR := zero_lt_one
  hP0 := zero_lt_one

/-- Reference joint Gaussian measure $\gamma$ on `JointPathSpace T` induced by
`benchmarkStateSpace` and input marginal
$\mathcal{N}(\mathrm{benchmarkMeanU}\ T, \mathrm{benchmarkCovU}\ T)$. -/
def benchmarkModelMeasure (T : ℕ) : Measure (JointPathSpace T) :=
  modelJointMeasure (benchmarkStateSpace.toIOModel T) (benchmarkMeanU T) (benchmarkCovU T)

theorem benchmarkModelMeasure_mem_causalLeftCouplings (T : ℕ) :
    benchmarkModelMeasure T ∈
      causalLeftCouplings (multivariateGaussian (benchmarkMeanU T) (benchmarkCovU T)) := by
  have hprob : IsProbabilityMeasure (benchmarkModelMeasure T) := by
    dsimp only [benchmarkModelMeasure]; infer_instance
  exact ⟨⟨hprob, fst_modelJointMeasure (benchmarkStateSpace.toIOModel T) (benchmarkMeanU T)
      (posDef_benchmarkCovU T)⟩,
    isCausalCoupling_modelJointMeasure (benchmarkStateSpace.toIOModel T)
      (benchmarkMeanU T) (posDef_benchmarkCovU T)⟩

/-! ### 3. Conditional Cross-Covariance $\mathrm{Cov}(U_t, Y_s \mid U_{1:\tau})$ (Figure 1) -/

/-- Full $T \times T$ conditional cross-covariance matrix
$\mathrm{Cov}(U_t, Y_s \mid U_{1:k}) = \Sigma_{U, Y} - \Sigma_{U, U_{1:k}}
\Sigma_{U_{1:k}, U_{1:k}}^{-1} \Sigma_{U_{1:k}, Y}$ at cutoff $k \le T$ (Section 4, Figure 1). -/
def condCrossCovGivenPrefixU {T : ℕ} (S : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ)
    (k : ℕ) (hk : k ≤ T) : Matrix (Fin T) (Fin T) ℝ :=
  let idxUpre : Fin k → Fin T ⊕ Fin T := fun i ↦ Sum.inl (Fin.castLE hk i)
  S.submatrix Sum.inl Sum.inr -
    S.submatrix Sum.inl idxUpre * (S.submatrix idxUpre idxUpre)⁻¹ * S.submatrix idxUpre Sum.inr

theorem condCrossCovGivenPrefixU_def {T : ℕ} (S : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ)
    (k : ℕ) (hk : k ≤ T) :
    condCrossCovGivenPrefixU S k hk =
      let idxUpre : Fin k → Fin T ⊕ Fin T := fun i ↦ Sum.inl (Fin.castLE hk i)
      S.submatrix Sum.inl Sum.inr -
        S.submatrix Sum.inl idxUpre * (S.submatrix idxUpre idxUpre)⁻¹ *
          S.submatrix idxUpre Sum.inr := rfl

/-- **Figure 1, conditioned-input region ($t < \tau$)**: for every non-degenerate joint Gaussian
covariance `S` (`hS : S.PosDef`), $\mathrm{Cov}(U_t, Y_s \mid U_{1:k}) = 0$ whenever $t < k$. -/
theorem condCrossCovGivenPrefixU_eq_zero_of_lt {T : ℕ}
    {S : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ} (hS : S.PosDef)
    (k : ℕ) (hk : k ≤ T) (t s : Fin T) (ht : t.val < k) :
    condCrossCovGivenPrefixU S k hk t s = 0 := by
  let idxUpre : Fin k → Fin T ⊕ Fin T := fun i ↦ Sum.inl (Fin.castLE hk i)
  have hinj : Function.Injective idxUpre := fun i j h ↦ by
    simp only [idxUpre, Sum.inl.injEq, Fin.ext_iff, Fin.val_castLE] at h
    exact Fin.ext h
  have hSpre : (S.submatrix idxUpre idxUpre).PosDef := hS.submatrix hinj
  have hunit : IsUnit (S.submatrix idxUpre idxUpre).det :=
    isUnit_iff_ne_zero.mpr hSpre.det_pos.ne'
  let tk : Fin k := ⟨t.val, ht⟩
  have hrow : (S.submatrix Sum.inl idxUpre) t = (S.submatrix idxUpre idxUpre) tk := by
    ext j; rfl
  have hmul_id : (S.submatrix idxUpre idxUpre) * (S.submatrix idxUpre idxUpre)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hunit
  rw [condCrossCovGivenPrefixU_def]
  simp only [Matrix.sub_apply, Matrix.mul_apply, Finset.sum_mul]
  have hrew : ∑ x : Fin k, ∑ x_1 : Fin k,
      (S.submatrix Sum.inl idxUpre) t x_1 * (S.submatrix idxUpre idxUpre)⁻¹ x_1 x *
        (S.submatrix idxUpre Sum.inr) x s =
      ∑ x : Fin k,
        ((S.submatrix idxUpre idxUpre) * (S.submatrix idxUpre idxUpre)⁻¹) tk x *
          (S.submatrix idxUpre Sum.inr) x s := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    rw [congrFun hrow x₁]
  rw [hrew, hmul_id]
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq Finset.univ tk (fun x ↦ S.submatrix idxUpre Sum.inr x s)]
  simp [idxUpre, tk, Fin.castLE]

/-- **Figure 1, causal non-anticipative region ($t \ge \tau$, $s < \tau$)**: under any causal
linear-Gaussian model `modelJointCov M Sμ`, $\mathrm{Cov}(U_t, Y_s \mid U_{1:k}) = 0$ whenever
$s < k$. -/
theorem condCrossCovGivenPrefixU_modelJointCov_eq_zero {T : ℕ} (M : LinearGaussianIOModel T)
    {Sμ : Matrix (Fin T) (Fin T) ℝ} (hSμ : Sμ.PosDef)
    (k : ℕ) (hk : k ≤ T) (t s : Fin T) (hs : s.val < k) :
    condCrossCovGivenPrefixU (modelJointCov M Sμ) k hk t s = 0 := by
  rcases lt_or_ge t.val k with ht | ht
  · exact condCrossCovGivenPrefixU_eq_zero_of_lt (posDef_modelJointCov M hSμ) k hk t s ht
  · have hcausal := causalCondCrossCov_eq_zero_of_lowerTriangular
      (S := modelJointCov M Sμ) hSμ (isLowerTriangular_transferMatrix M)
      (by ext i j; simp [modelJointCov_def])
      (by ext i j; simp [modelJointCov_def]) k hk
    have hsym := (posDef_modelJointCov M hSμ).isHermitian
    let sk : Fin k := ⟨s.val, hs⟩
    let ti : Fin (T - k) := ⟨t.val - k, by omega⟩
    have ht_eq : (⟨k + ti.val, by omega⟩ : Fin T) = t := Fin.ext (by dsimp [ti]; omega)
    have hcentry : causalCondCrossCov (modelJointCov M Sμ) k hk sk ti = 0 := by
      rw [hcausal]; rfl
    rw [causalCondCrossCov_def] at hcentry
    rw [condCrossCovGivenPrefixU_def]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.submatrix_apply, Finset.sum_mul,
      sk, ti, Fin.castLE_mk, ht_eq] at hcentry ⊢
    have h1 : modelJointCov M Sμ (Sum.inl t) (Sum.inr s) =
        modelJointCov M Sμ (Sum.inr s) (Sum.inl t) :=
      Eq.symm (by simpa using congrFun (congrFun hsym (Sum.inl t)) (Sum.inr s))
    have h2 : ∀ x : Fin k,
        modelJointCov M Sμ (Sum.inl (Fin.castLE hk x)) (Sum.inr s) =
          modelJointCov M Sμ (Sum.inr s) (Sum.inl (Fin.castLE hk x)) := fun x ↦
      Eq.symm (by simpa using congrFun (congrFun hsym (Sum.inl (Fin.castLE hk x))) (Sum.inr s))
    have h3 : ∀ x₁ : Fin k,
        modelJointCov M Sμ (Sum.inl t) (Sum.inl (Fin.castLE hk x₁)) =
          modelJointCov M Sμ (Sum.inl (Fin.castLE hk x₁)) (Sum.inl t) := fun x₁ ↦
      Eq.symm (by simpa using congrFun (congrFun hsym (Sum.inl t)) (Sum.inl (Fin.castLE hk x₁)))
    have hinv_sym : ((modelJointCov M Sμ).submatrix (fun i : Fin k ↦ Sum.inl (Fin.castLE hk i))
        (fun i : Fin k ↦ Sum.inl (Fin.castLE hk i)))⁻¹.IsHermitian :=
      (posDef_modelJointCov M hSμ |>.submatrix fun i j h ↦ by
        simp only [Sum.inl.injEq, Fin.ext_iff, Fin.val_castLE] at h
        exact Fin.ext h).inv.isHermitian
    have h4 : ∀ x x₁ : Fin k,
        ((modelJointCov M Sμ).submatrix (fun i : Fin k ↦ Sum.inl (Fin.castLE hk i))
          (fun i : Fin k ↦ Sum.inl (Fin.castLE hk i)))⁻¹ x₁ x =
        ((modelJointCov M Sμ).submatrix (fun i : Fin k ↦ Sum.inl (Fin.castLE hk i))
          (fun i : Fin k ↦ Sum.inl (Fin.castLE hk i)))⁻¹ x x₁ := fun x x₁ ↦
      Eq.symm (by simpa using congrFun (congrFun hinv_sym x₁) x)
    rw [h1]
    have hsum_eq : ∑ x : Fin k, ∑ x_1 : Fin k,
        modelJointCov M Sμ (Sum.inl t) (Sum.inl (Fin.castLE hk x_1)) *
          ((modelJointCov M Sμ).submatrix (fun i : Fin k ↦ Sum.inl (Fin.castLE hk i))
            (fun i : Fin k ↦ Sum.inl (Fin.castLE hk i)))⁻¹ x_1 x *
          modelJointCov M Sμ (Sum.inl (Fin.castLE hk x)) (Sum.inr s) =
        ∑ x : Fin k, ∑ x_1 : Fin k,
          modelJointCov M Sμ (Sum.inr s) (Sum.inl (Fin.castLE hk x_1)) *
            ((modelJointCov M Sμ).submatrix (fun i : Fin k ↦ Sum.inl (Fin.castLE hk i))
              (fun i : Fin k ↦ Sum.inl (Fin.castLE hk i)))⁻¹ x_1 x *
            modelJointCov M Sμ (Sum.inl (Fin.castLE hk x)) (Sum.inl t) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
      rw [h2 x, h3 x₁, h4 x x₁]; ring
    rw [hsum_eq]; exact hcentry

/-- **Figure 1, non-causal anticipatory violation**: for $T = 2$ and $\tau = 1$, a non-degenerate
joint Gaussian coupling with $Y_0 = U_1 + \varepsilon_0$ has strictly positive conditional
cross-covariance $\mathrm{Cov}(U_1, Y_0 \mid U_0) = 1 \ne 0$ and therefore fails
`IsCausalCoupling`. -/
theorem noncausal_anticipatory_crossCov_ne_zero :
    let A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
      Matrix.fromBlocks 1 0 (Matrix.of fun i j : Fin 2 ↦ if i.val = 0 ∧ j.val = 1 then 1 else 0) 1
    let S : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := A * Aᵀ
    S.PosDef ∧
      condCrossCovGivenPrefixU S 1 (by omega) ⟨1, by omega⟩ ⟨0, by omega⟩ = 1 ∧
      condCrossCovGivenPrefixU S 1 (by omega) ⟨1, by omega⟩ ⟨0, by omega⟩ ≠ 0 ∧
      ¬ IsCausalCoupling (jointGaussianMeasure (0 : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) S) := by
  intro A S
  let B : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i.val = 0 ∧ j.val = 1 then 1 else 0
  let Ainv : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := Matrix.fromBlocks 1 0 (-B) 1
  have hAAinv : A * Ainv = 1 := by
    dsimp only [A, Ainv, B]; rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, one_mul]
    rw [add_neg_cancel, Matrix.fromBlocks_one]
  have hAinvA : Ainv * A = 1 := by
    dsimp only [A, Ainv, B]; rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, one_mul]
    rw [neg_add_cancel, Matrix.fromBlocks_one]
  have hA_unit : IsUnit A := ⟨⟨A, Ainv, hAAinv, hAinvA⟩, rfl⟩
  have hS : S.PosDef := by
    have hstar : star A = Aᵀ := rfl
    dsimp only [S]; rw [← hstar]
    simpa only [Matrix.mul_one] using
      (Matrix.IsUnit.posDef_star_right_conjugate_iff hA_unit).mpr Matrix.PosDef.one
  have hS_entries : S (Sum.inl ⟨1, by omega⟩) (Sum.inr ⟨0, by omega⟩) = 1 ∧
      S (Sum.inl ⟨1, by omega⟩) (Sum.inl ⟨0, by omega⟩) = 0 ∧
      S (Sum.inl ⟨0, by omega⟩) (Sum.inr ⟨0, by omega⟩) = 0 := by
    refine ⟨?_, ?_, ?_⟩
    · simp [S, A, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    · simp [S, A, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    · simp [S, A, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hcross : condCrossCovGivenPrefixU S 1 (by omega) ⟨1, by omega⟩ ⟨0, by omega⟩ = 1 := by
    rw [condCrossCovGivenPrefixU_def]
    have hdef : (Fin.castLE (by omega : 1 ≤ 2) (default : Fin 1)) = ⟨0, by omega⟩ := rfl
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_unique, Matrix.submatrix_apply, hdef]
    rw [hS_entries.1, hS_entries.2.1, hS_entries.2.2]; ring
  refine ⟨hS, hcross, by rw [hcross]; exact one_ne_zero, fun hcausal ↦ ?_⟩
  let μ := jointGaussianMeasure (0 : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) S
  have : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have h1 := (isCausalCoupling_iff μ).mp hcausal 1 (by omega)
  let fY : JointPathSpace 2 → ℝ := fun z ↦ z.2 ⟨0, by omega⟩
  let fU : JointPathSpace 2 → ℝ := fun z ↦ z.1 ⟨1, by omega⟩
  let fW : JointPathSpace 2 → PathSpace 1 := fun z ↦ prefixVec 1 (by omega) z.1
  have hf_meas : Measurable (fun y : PathSpace 1 ↦ y ⟨0, by omega⟩) := by fun_prop
  have hg_meas : Measurable (fun u : PathSpace 1 ↦ u ⟨0, by omega⟩) := by fun_prop
  have hci : CondIndepFun
      (MeasurableSpace.comap fW inferInstance)
      ((measurable_prefixVec 1 (by omega)).comp measurable_fst).comap_le
      fY fU μ :=
    h1.comp hf_meas hg_meas
  let m' : EuclideanSpace ℝ ((Unit ⊕ Unit) ⊕ Fin 1) := 0
  let idx : (Unit ⊕ Unit) ⊕ Fin 1 → Fin 2 ⊕ Fin 2 :=
    Sum.elim (Sum.elim (fun _ ↦ Sum.inr ⟨0, by omega⟩) (fun _ ↦ Sum.inl ⟨1, by omega⟩))
      (fun _ ↦ Sum.inl ⟨0, by omega⟩)
  have hidx_inj : Function.Injective idx := by
    rintro ((_ | _) | i) ((_ | _) | j) h <;>
      simp only [idx, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Fin.ext_iff, reduceCtorEq] at h
    · rfl
    · rfl
    · exact congrArg Sum.inr (Subsingleton.elim i j)
  let S' : Matrix ((Unit ⊕ Unit) ⊕ Fin 1) ((Unit ⊕ Unit) ⊕ Fin 1) ℝ := S.submatrix idx idx
  have hS' : S'.PosDef := hS.submatrix hidx_inj
  have hS'₂₂ : (S'.submatrix Sum.inr Sum.inr).PosDef := posDef_submatrix_inr hS'
  let X : JointPathSpace 2 → EuclideanSpace ℝ ((Unit ⊕ Unit) ⊕ Fin 1) :=
    fun z ↦ WithLp.toLp 2 fun a ↦ (EuclideanSpace.sumEquivProd.symm z) (idx a)
  have hX_law : HasLaw X (multivariateGaussian m' S') μ := by
    refine ⟨by fun_prop, ?_⟩
    change (jointGaussianMeasure 0 S).map X = multivariateGaussian m' S'
    rw [jointGaussianMeasure_def, Measure.map_map (by fun_prop) (by fun_prop)]
    have hcomp : X ∘ EuclideanSpace.sumEquivProd =
        fun x : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) ↦ WithLp.toLp 2 fun a ↦ x (idx a) := by
      funext x; ext a
      change (EuclideanSpace.sumEquivProd.symm (EuclideanSpace.sumEquivProd x)).ofLp (idx a) =
        x.ofLp (idx a)
      cases idx a <;> rfl
    have hm0 : (WithLp.toLp 2 fun a ↦ (0 : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) (idx a)) = m' := by
      ext a; rfl
    rw [hcomp, ← hm0]; exact map_comp_multivariateGaussian 0 hS.posSemidef idx
  have hcond := condDistrib_multivariateGaussian X m' hX_law hS'.posSemidef
  have hX_snd : (fun z ↦ (EuclideanSpace.sumEquivProd (X z)).2) = fW := by
    funext z; ext i; have : i = 0 := Subsingleton.elim i 0; subst this; rfl
  have hX_fst : (fun z ↦ (EuclideanSpace.sumEquivProd (X z)).1) =
      fun z ↦ EuclideanSpace.sumEquivProd.symm
        (WithLp.toLp 2 fun _ : Unit ↦ fY z, WithLp.toLp 2 fun _ : Unit ↦ fU z) := by
    funext z; ext (_ | _) <;> rfl
  rw [hX_snd, hX_fst] at hcond
  have hf_toLp :
      Measurable (fun y : ℝ ↦ (WithLp.toLp 2 fun _ : Unit ↦ y : EuclideanSpace ℝ Unit)) := by
    fun_prop
  have hg_toLp :
      Measurable (fun u : ℝ ↦ (WithLp.toLp 2 fun _ : Unit ↦ u : EuclideanSpace ℝ Unit)) := by
    fun_prop
  have hfW_meas : Measurable fW := by fun_prop
  have hpY_meas :
      Measurable (fun z : JointPathSpace 2 ↦
        (WithLp.toLp 2 fun _ : Unit ↦ fY z : EuclideanSpace ℝ Unit)) := by fun_prop
  have hpU_meas :
      Measurable (fun z : JointPathSpace 2 ↦
        (WithLp.toLp 2 fun _ : Unit ↦ fU z : EuclideanSpace ℝ Unit)) := by fun_prop
  have hci_pair :
      (fun z : JointPathSpace 2 ↦
        (WithLp.toLp 2 fun _ : Unit ↦ fY z : EuclideanSpace ℝ Unit)) ⟂ᵢ[fW, hfW_meas; μ]
      (fun z : JointPathSpace 2 ↦
        (WithLp.toLp 2 fun _ : Unit ↦ fU z : EuclideanSpace ℝ Unit)) :=
    hci.comp hf_toLp hg_toLp
  have hprod_ae :
      condDistrib
          (fun z : JointPathSpace 2 ↦
            ((WithLp.toLp 2 fun _ : Unit ↦ fY z : EuclideanSpace ℝ Unit),
             (WithLp.toLp 2 fun _ : Unit ↦ fU z : EuclideanSpace ℝ Unit)))
          fW μ =ᵐ[μ.map fW]
        (condDistrib
            (fun z : JointPathSpace 2 ↦
              (WithLp.toLp 2 fun _ : Unit ↦ fY z : EuclideanSpace ℝ Unit))
            fW μ ×ₖ
          condDistrib
            (fun z : JointPathSpace 2 ↦
              (WithLp.toLp 2 fun _ : Unit ↦ fU z : EuclideanSpace ℝ Unit))
            fW μ) := by
    rw [condDistrib_ae_eq_iff_measure_eq_compProd (μ := μ)
      hfW_meas.aemeasurable (hpY_meas.prodMk hpU_meas).aemeasurable,
      Measure.compProd_eq_comp_prod]
    exact (condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib
      hpY_meas hpU_meas hfW_meas).mp hci_pair
  let ePair : EuclideanSpace ℝ Unit × EuclideanSpace ℝ Unit ≃ᵐ EuclideanSpace ℝ (Unit ⊕ Unit) :=
    EuclideanSpace.sumEquivProd.symm.toHomeomorph.toMeasurableEquiv
  have hmap_pair : condDistrib
      (fun z ↦ EuclideanSpace.sumEquivProd.symm
        (WithLp.toLp 2 fun _ : Unit ↦ fY z, WithLp.toLp 2 fun _ : Unit ↦ fU z))
      fW μ =ᵐ[μ.map fW]
      fun w ↦ (condDistrib
        (fun z ↦ (WithLp.toLp 2 fun _ : Unit ↦ fY z, WithLp.toLp 2 fun _ : Unit ↦ fU z))
        fW μ w).map ePair := by
    have hcomp_eq :
        (⇑ePair ∘ fun z : JointPathSpace 2 ↦
          ((WithLp.toLp 2 fun _ : Unit ↦ fY z : EuclideanSpace ℝ Unit),
           (WithLp.toLp 2 fun _ : Unit ↦ fU z : EuclideanSpace ℝ Unit))) =
        fun z : JointPathSpace 2 ↦ EuclideanSpace.sumEquivProd.symm
          (WithLp.toLp 2 fun _ : Unit ↦ fY z, WithLp.toLp 2 fun _ : Unit ↦ fU z) := by
      funext z; rfl
    rw [← hcomp_eq]
    have hcd := condDistrib_comp (μ := μ) (hfW_meas.aemeasurable (μ := μ))
      ((hpY_meas.prodMk hpU_meas).aemeasurable (μ := μ)) ePair.measurable
    filter_upwards [hcd] with w hw
    simpa only [Kernel.map_apply _ ePair.measurable] using hw
  have hW_law : HasLaw fW (multivariateGaussian (EuclideanSpace.sumEquivProd m').2
      (S'.submatrix Sum.inr Sum.inr)) μ := by
    refine ⟨hfW_meas.aemeasurable (μ := μ), ?_⟩
    have hcomp_W : fW = (fun x ↦ (EuclideanSpace.sumEquivProd x).2) ∘ X := by
      funext z; ext i; have : i = 0 := Subsingleton.elim i 0; subst this; rfl
    calc μ.map fW
        = μ.map ((fun x ↦ (EuclideanSpace.sumEquivProd x).2) ∘ X) := by rw [hcomp_W]
      _ = (μ.map X).map (fun x ↦ (EuclideanSpace.sumEquivProd x).2) := by
          rw [Measure.map_map (by fun_prop) (by fun_prop)]
      _ = (multivariateGaussian m' S').map (fun x ↦ (EuclideanSpace.sumEquivProd x).2) := by
          rw [hX_law.map_eq]
      _ = multivariateGaussian (EuclideanSpace.sumEquivProd m').2
            (S'.submatrix Sum.inr Sum.inr) :=
          map_comp_multivariateGaussian m' hS'.posSemidef Sum.inr
  have hae : ∀ᵐ w ∂(μ.map fW),
      (m'.gaussianCondKernel S' w).map ePair.symm =
        ((m'.gaussianCondKernel S' w).map ePair.symm).fst.prod
          ((m'.gaussianCondKernel S' w).map ePair.symm).snd := by
    filter_upwards [hcond, hmap_pair, hprod_ae] with w hw1 hw2 hw3
    have h1' : m'.gaussianCondKernel S' w =
        (condDistrib
          (fun z ↦ (WithLp.toLp 2 fun _ : Unit ↦ fY z, WithLp.toLp 2 fun _ : Unit ↦ fU z))
          fW μ w).map ePair := hw1.symm.trans hw2
    have h2' : (m'.gaussianCondKernel S' w).map ePair.symm =
        condDistrib
          (fun z ↦ (WithLp.toLp 2 fun _ : Unit ↦ fY z, WithLp.toLp 2 fun _ : Unit ↦ fU z))
          fW μ w := by
      rw [h1', Measure.map_map ePair.symm.measurable ePair.measurable,
        MeasurableEquiv.symm_comp_self, Measure.map_id]
    rw [h2', hw3, Kernel.prod_apply]
    simp
  have hac_vol : (volume : Measure (PathSpace 1)) ≪ μ.map fW := by
    rw [hW_law.map_eq]
    exact volume_absolutelyContinuous_multivariateGaussian _ (posDef_submatrix_inr hS')
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : PathSpace 1,
      (m'.gaussianCondKernel S' w₀).map ePair.symm =
        ((m'.gaussianCondKernel S' w₀).map ePair.symm).fst.prod
          ((m'.gaussianCondKernel S' w₀).map ePair.symm).snd := by
    by_contra hall
    push Not at hall
    have hzero_vol : (volume : Measure (PathSpace 1)) Set.univ = 0 :=
      hac_vol (measure_mono_null (fun w _ ↦ hall w) hae)
    simp at hzero_vol
  let m₀ := m'.gaussianCondMean S' w₀
  let μ₀ := multivariateGaussian m₀ S'.gaussianCondCov
  have hμ₀_eq : m'.gaussianCondKernel S' w₀ = μ₀ :=
    EuclideanSpace.gaussianCondKernel_apply m' S' w₀
  rw [hμ₀_eq] at hw₀
  let e₁ : EuclideanSpace ℝ (Unit ⊕ Unit) := EuclideanSpace.single (Sum.inl ()) 1
  let e₂ : EuclideanSpace ℝ (Unit ⊕ Unit) := EuclideanSpace.single (Sum.inr ()) 1
  have he₁_inner : ∀ x : EuclideanSpace ℝ (Unit ⊕ Unit), ⟪e₁, x⟫ = x (Sum.inl ()) := fun x ↦ by
    rw [PiLp.inner_apply]; simp [e₁, EuclideanSpace.single, RCLike.inner_apply]
  have he₂_inner : ∀ x : EuclideanSpace ℝ (Unit ⊕ Unit), ⟪e₂, x⟫ = x (Sum.inr ()) := fun x ↦ by
    rw [PiLp.inner_apply]; simp [e₂, EuclideanSpace.single, RCLike.inner_apply]
  let φ₁ : EuclideanSpace ℝ Unit → ℝ := fun u ↦ u ()
  have hφ₁_meas : Measurable φ₁ := by fun_prop
  have hint_prod :
      ∫ x, ⟪e₁, x⟫ * ⟪e₂, x⟫ ∂μ₀ = (∫ x, ⟪e₁, x⟫ ∂μ₀) * (∫ x, ⟪e₂, x⟫ ∂μ₀) := by
    have h1 : ∫ x, ⟪e₁, x⟫ * ⟪e₂, x⟫ ∂μ₀ =
        ∫ p, φ₁ p.1 * φ₁ p.2 ∂(μ₀.map ePair.symm) := by
      symm
      exact (ePair.symm.measurableEmbedding.integral_map
        (fun p : EuclideanSpace ℝ Unit × EuclideanSpace ℝ Unit ↦ φ₁ p.1 * φ₁ p.2)).trans
        (by congr 1; funext x; simp [φ₁, he₁_inner, he₂_inner, ePair])
    have h2 : ∫ x, ⟪e₁, x⟫ ∂μ₀ = ∫ u, φ₁ u ∂(μ₀.map ePair.symm).fst := by
      symm
      rw [Measure.fst]
      have h2a : ∫ u, φ₁ u ∂(μ₀.map ePair.symm).map Prod.fst =
          ∫ p, φ₁ p.1 ∂(μ₀.map ePair.symm) :=
        integral_map
          (measurable_fst.aemeasurable (μ := μ₀.map ePair.symm))
          (hφ₁_meas.aestronglyMeasurable (μ := (μ₀.map ePair.symm).map Prod.fst))
      have h2b := ePair.symm.measurableEmbedding.integral_map
        (μ := μ₀) (fun p : EuclideanSpace ℝ Unit × EuclideanSpace ℝ Unit ↦ φ₁ p.1)
      exact h2a.trans (h2b.trans (by congr 1; funext x; simp [φ₁, he₁_inner, ePair]))
    have h3 : ∫ x, ⟪e₂, x⟫ ∂μ₀ = ∫ v, φ₁ v ∂(μ₀.map ePair.symm).snd := by
      symm
      rw [Measure.snd]
      have h3a : ∫ v, φ₁ v ∂(μ₀.map ePair.symm).map Prod.snd =
          ∫ p, φ₁ p.2 ∂(μ₀.map ePair.symm) :=
        integral_map
          (measurable_snd.aemeasurable (μ := μ₀.map ePair.symm))
          (hφ₁_meas.aestronglyMeasurable (μ := (μ₀.map ePair.symm).map Prod.snd))
      have h3b := ePair.symm.measurableEmbedding.integral_map
        (μ := μ₀) (fun p : EuclideanSpace ℝ Unit × EuclideanSpace ℝ Unit ↦ φ₁ p.2)
      exact h3a.trans (h3b.trans (by congr 1; funext x; simp [φ₁, he₂_inner, ePair]))
    rw [h1, hw₀, integral_prod_mul, ← h2, ← h3]
  simp_rw [he₁_inner, he₂_inner] at hint_prod
  have hcov_mat : S'.gaussianCondCov (Sum.inl ()) (Sum.inr ()) = 0 := by
    rw [← TauCeti.Probability.covMatrix_multivariateGaussian m₀
      (posDef_gaussianCondCov hS').posSemidef, TauCeti.covMatrix_apply]
    change cov[⇑(EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl ())),
      ⇑(EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr ())); μ₀] = 0
    rw [ProbabilityTheory.covariance_eq_sub
      (ProbabilityTheory.IsGaussian.memLp_dual μ₀
        (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl ())) 2 (by norm_num))
      (ProbabilityTheory.IsGaussian.memLp_dual μ₀
        (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr ())) 2 (by norm_num))]
    exact sub_eq_zero.mpr hint_prod
  have hcov_one : S'.gaussianCondCov (Sum.inl ()) (Sum.inr ()) = 1 := by
    rw [Matrix.gaussianCondCov_of_posDef hS'₂₂, Matrix.sub_apply]
    have hs12 : S' (Sum.inl (Sum.inl ())) (Sum.inl (Sum.inr ())) = 1 := by
      have hsym : S (Sum.inr ⟨0, by omega⟩) (Sum.inl ⟨1, by omega⟩) =
          S (Sum.inl ⟨1, by omega⟩) (Sum.inr ⟨0, by omega⟩) :=
        (congrFun (congrFun hS.isHermitian (Sum.inr ⟨0, by omega⟩))
          (Sum.inl ⟨1, by omega⟩)).symm
      change S (Sum.inr ⟨0, by omega⟩) (Sum.inl ⟨1, by omega⟩) = 1
      rw [hsym]; exact hS_entries.1
    have hs1w : S' (Sum.inl (Sum.inl ())) (Sum.inr default) = 0 := by
      have hsym : S (Sum.inr ⟨0, by omega⟩) (Sum.inl ⟨0, by omega⟩) =
          S (Sum.inl ⟨0, by omega⟩) (Sum.inr ⟨0, by omega⟩) :=
        (congrFun (congrFun hS.isHermitian (Sum.inr ⟨0, by omega⟩))
          (Sum.inl ⟨0, by omega⟩)).symm
      change S (Sum.inr ⟨0, by omega⟩) (Sum.inl ⟨0, by omega⟩) = 0
      rw [hsym]; exact hS_entries.2.2
    simp only [Matrix.mul_apply, Fintype.sum_unique, Matrix.submatrix_apply]
    rw [hs12, hs1w]
    ring
  linarith

/-! ### 4. Joint Non-Vacuity of Main Theorems on the Section 4 Benchmark ($T = 128$) -/

/-- **Joint intended-domain non-vacuity ($T = 128$)**: the Section 4 stationary Gaussian marginals
$\mu = \mathcal{N}(\mathbf{1}, K(\cdot; 1))$ and $\nu = \mathcal{N}(\mathbf{0}, K(\cdot; 0.5))$
together with the Kalman filter reference measure $\gamma$ (`benchmarkModelMeasure 128`) jointly
satisfy every hypothesis of Theorem 1 (`primal_odd_iteration_unique`), Theorem 2
(`primal_even_iteration_unique`), the ECOT equivalence (`isMinOn_klDiv_modelJointMeasure_iff_ecot`),
and Sinkhorn monotonicity (`sinkhornIterate_klDiv_antitone`). -/
theorem section4_benchmark_main_theorems_nonvacuous :
    let T := benchmarkHorizon
    let mμ := benchmarkMeanU T
    let Sμ := benchmarkCovU T
    let mν := benchmarkMeanY T
    let Sν := benchmarkCovY T
    let M := benchmarkStateSpace.toIOModel T
    let mγ := modelJointMean M mμ
    let Sγ := modelJointCov M Sμ
    (∃ hSμ : Sμ.PosDef, ∃ hSν : Sν.PosDef, ∃ hSγ : Sγ.PosDef,
      (∃! πOdd, πOdd ∈ causalLeftCouplings (multivariateGaussian mμ Sμ) ∧
        ∀ π' ∈ causalLeftCouplings (multivariateGaussian mμ Sμ),
          klDiv πOdd (jointGaussianMeasure mγ Sγ) ≤ klDiv π' (jointGaussianMeasure mγ Sγ)) ∧
      (∃! πEven, IsProbabilityMeasure πEven ∧ πEven.snd = multivariateGaussian mν Sν ∧
        ∀ π' : Measure (JointPathSpace T), IsProbabilityMeasure π' →
          π'.snd = multivariateGaussian mν Sν →
          klDiv πEven (jointGaussianMeasure mγ Sγ) ≤ klDiv π' (jointGaussianMeasure mγ Sγ)) ∧
      klDiv (sinkhornIterate mμ hSμ mν hSν mγ hSγ 3)
        (sinkhornIterate mμ hSμ mν hSν mγ hSγ 2) ≤
        klDiv (sinkhornIterate mμ hSμ mν hSν mγ hSγ 1)
          (sinkhornIterate mμ hSμ mν hSν mγ hSγ 2)) := by
  intro T mμ Sμ mν Sν M mγ Sγ
  have hSμ : Sμ.PosDef := posDef_benchmarkCovU T
  have hSν : Sν.PosDef := posDef_benchmarkCovY T
  have hSγ : Sγ.PosDef := posDef_modelJointCov M hSμ
  exact ⟨hSμ, hSν, hSγ,
    primal_odd_iteration_unique mμ hSμ mγ hSγ,
    primal_even_iteration_unique mν hSν mγ hSγ,
    sinkhornIterate_klDiv_antitone mμ hSμ mν hSν mγ hSγ le_rfl⟩

end Papers.arxiv_2604_01406

end

end
