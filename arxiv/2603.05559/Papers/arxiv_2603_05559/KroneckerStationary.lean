module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoki Yamagami, Mikio Hasegawa, Takatomo
   Mihana, Ryoichi Horisaki, Atsushi Uchida, "Autocorrelation effects in a stochastic-process
   model for solving two-armed bandit problems", arXiv:2603.05559 (v2),
   https://arxiv.org/abs/2603.05559. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2603_05559.Transition

/-!
# Kronecker Decomposition and Stationary Distribution under `p_A + p_B = 1`

This module formalizes Section 6.4 of Yamagami et
al. (`arXiv:2603.05559v2`), establishing:

1. **Symmetric regime $p_A + p_B = 1$ and Kronecker factorization**: when $p_B = 1 - p_A$, the
   upward transition probability $q(\sigma, i) = 1 - p_A$ is independent of $(\sigma, i)$, so
   $Q(i) = (1 - p_A) I_2$, $P(i) = p_A I_2$, and the joint transition operator decomposes as the
   Kronecker product $M = \mathcal{P} \otimes \Gamma$ (`jointTransition_eq_kronecker`).
2. **Exact $\lambda$-invariance at every finite step**: because $\Gamma (1/2, 1/2)^{\mathsf{T}} =
   (1/2, 1/2)^{\mathsf{T}}$ for all $\gamma \in \mathbb{R}$, the $k$-step distribution factors as
   $\mu_{k+1}(i, \sigma) = (\mathcal{P}^k \delta_0)(i) \cdot \tfrac{1}{2}$
   (`stateDist_eq_threshold_pow_mulVec`), completely independent of $\gamma$ (and hence $\lambda$)
   for every $k \ge 0$ and every $\lambda \in [-1, 1]$.
3. **Closed-form stationary distribution and ergodic convergence**: explicit normalized stationary
   eigenvector $\bfit{u}$ of $\mathcal{P}$ (`thresholdStationary`) and $\bfit{\pi} = \bfit{u}
   \otimes \bfit{v}$ of $M$ (`jointStationary`), uniqueness via `Matrix.IsUnichain`, and
   convergence `tendsto_stateDist` of $\mu_{k+1}$ to $\bfit{\pi}$ as $k \to \infty$.

## Main declarations

* `Papers.arxiv_2603_05559.thresholdTransition`,
  `Papers.arxiv_2603_05559.thresholdRowTransition`,
  `Papers.arxiv_2603_05559.jointTransition_eq_kronecker`,
  `Papers.arxiv_2603_05559.stateDist_eq_threshold_pow_mulVec`.
* `Papers.arxiv_2603_05559.thresholdStationary`,
  `Papers.arxiv_2603_05559.isProbDist_thresholdStationary`,
  `Papers.arxiv_2603_05559.isStationaryMeasure_thresholdRowTransition`,
  `Papers.arxiv_2603_05559.jointStationary`,
  `Papers.arxiv_2603_05559.isProbDist_jointStationary`,
  `Papers.arxiv_2603_05559.isStationaryMeasure_jointRowTransition`.
* `Papers.arxiv_2603_05559.isUnichain_thresholdRowTransition`,
  `Papers.arxiv_2603_05559.tendsto_stateDist`.

## Source correspondence

* `00_tsdm.tex` (`arXiv:2603.05559v2`), Section 6.4:
  * Symmetric regime $p_A + p_B = 1$ simplification: `upwardProb_eq_one_sub`,
    `blockQ_eq_smul_one`, `blockP_eq_smul_one`.
  * Threshold transition matrix $\mathcal{P}$ and Kronecker factorization
    $M = \mathcal{P} \otimes \Gamma$: `thresholdTransition`, `jointTransition_eq_kronecker`.
  * Stationary distribution and ergodic
    convergence: `thresholdStationary`, `jointStationary`, `tendsto_stateDist`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Kronecker Matrix Topology

namespace Papers.arxiv_2603_05559

/-! ### 1. Simplification under `p_A + p_B = 1` and Kronecker product decomposition -/

/-- When $p_A + p_B = 1$ (so $p_B = 1 - p_A$), $q(\sigma, i) = 1 - p_A$ independently of
$\sigma$ and $i$. -/
theorem upwardProb_eq_one_sub (x p : ℝ) (σ : Bool) (i : ℤ) :
    upwardProb x p (1 - p) σ i = 1 - p := by
  simp [upwardProb_def]

/-- Under $p_A + p_B = 1$, $Q(i) = (1 - p_A) I_2$. -/
theorem blockQ_eq_smul_one (x p : ℝ) (i : ℤ) :
    blockQ x p (1 - p) i = (1 - p) • (1 : Matrix Bool Bool ℝ) := by
  ext τ σ
  simp [blockQ_apply, upwardProb_eq_one_sub, Matrix.one_apply]

/-- Under $p_A + p_B = 1$, $P(i) = p_A I_2$. -/
theorem blockP_eq_smul_one (x p : ℝ) (i : ℤ) :
    blockP x p (1 - p) i = p • (1 : Matrix Bool Bool ℝ) := by
  ext τ σ
  simp only [blockP_apply, upwardProb_eq_one_sub, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> ring

/-- Column-stochastic $(2N + 1) \times (2N + 1)$ threshold transition matrix $\mathcal{P}$. -/
noncomputable def thresholdTransition (N : ℕ) (p : ℝ) :
    Matrix (ThresholdState N) (ThresholdState N) ℝ :=
  Matrix.of fun j i ↦
    if j = upIndex N i then 1 - p
    else if j = downIndex N i then p
    else 0

/-- Definitional equality for `thresholdTransition`. -/
theorem thresholdTransition_def (N : ℕ) (p : ℝ) :
    thresholdTransition N p =
      Matrix.of fun j i ↦
        if j = upIndex N i then 1 - p
        else if j = downIndex N i then p
        else 0 :=
  rfl

@[simp]
lemma thresholdTransition_apply (N : ℕ) (p : ℝ) (j i : ThresholdState N) :
    thresholdTransition N p j i =
      if j = upIndex N i then 1 - p
      else if j = downIndex N i then p
      else 0 :=
  rfl

/-- Row-stochastic transpose $\mathcal{P}^{\mathsf{T}}$ of `thresholdTransition N p`. -/
noncomputable def thresholdRowTransition (N : ℕ) (p : ℝ) :
    Matrix (ThresholdState N) (ThresholdState N) ℝ :=
  (thresholdTransition N p)ᵀ

/-- Definitional equality for `thresholdRowTransition`. -/
theorem thresholdRowTransition_def (N : ℕ) (p : ℝ) :
    thresholdRowTransition N p = (thresholdTransition N p)ᵀ := rfl

@[simp]
lemma thresholdRowTransition_apply (N : ℕ) (p : ℝ) (i j : ThresholdState N) :
    thresholdRowTransition N p i j =
      if j = upIndex N i then 1 - p
      else if j = downIndex N i then p
      else 0 :=
  rfl

/-- `thresholdRowTransition N p` is row-stochastic whenever $N \ge 1$ and $0 \le p \le 1$. -/
theorem isStochasticMatrix_thresholdRowTransition {N : ℕ} (hN : 1 ≤ N) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsStochasticMatrix (thresholdRowTransition N p) := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · simp only [thresholdRowTransition_apply]
    split_ifs <;> linarith
  · have hne : downIndex N i ≠ upIndex N i := (upIndex_ne_downIndex hN i).symm
    simp only [thresholdRowTransition_apply]
    rw [Finset.sum_eq_add (upIndex N i) (downIndex N i) (upIndex_ne_downIndex hN i)
      (fun j _ hj ↦ by simp [hj.1, hj.2])
      (fun h ↦ absurd (Finset.mem_univ _) h)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [hne]

/-- **Kronecker product decomposition**: when $p_A + p_B = 1$,
the joint transition matrix $M$ on `ThresholdState N × Bool` factors as
$\mathcal{P} \otimes \Gamma$. -/
theorem jointTransition_eq_kronecker (N : ℕ) (x p γ : ℝ) :
    jointTransition N x p (1 - p) γ =
      thresholdTransition N p ⊗ₖ signalMatrix γ := by
  ext ⟨j, τ⟩ ⟨i, σ⟩
  simp only [jointTransition_apply, thresholdStepProb_def, upwardProb_eq_one_sub,
    Matrix.kronecker_apply, thresholdTransition_apply]
  ring_nf

/-- Transposed Kronecker factorization $M^{\mathsf{T}} = \mathcal{P}^{\mathsf{T}} \otimes
\Gamma^{\mathsf{T}}$. -/
theorem jointRowTransition_eq_kronecker (N : ℕ) (x p γ : ℝ) :
    jointRowTransition N x p (1 - p) γ =
      thresholdRowTransition N p ⊗ₖ signalRowMatrix γ := by
  rw [jointRowTransition_def, jointTransition_eq_kronecker,
    ← Matrix.kroneckerMap_transpose, thresholdRowTransition_def, signalRowMatrix_def]

/-! ### 2. Exact $\lambda$-invariance of finite-step distributions under `p_A + p_B = 1` -/

/-- Unit-mass initial distribution at the origin threshold $\theta_1 = 0$. -/
noncomputable def thresholdInit (N : ℕ) : ThresholdState N → ℝ :=
  fun i ↦ if i = initialThreshold N then 1 else 0

/-- Uniform stationary distribution $(1/2, 1/2)^{\mathsf{T}}$ on signal signs $\{\pm x\}$. -/
noncomputable def signalUniform : Bool → ℝ :=
  fun _ ↦ 1 / 2

lemma initialDist_eq_prod (N : ℕ) (s : JointState N) :
    initialDist N s = thresholdInit N s.1 * signalUniform s.2 := by
  simp only [initialDist_apply, thresholdInit, signalUniform]
  split_ifs <;> ring

lemma signalMatrix_mulVec_signalUniform (γ : ℝ) :
    signalMatrix γ *ᵥ signalUniform = signalUniform := by
  ext τ
  cases τ <;> simp [Matrix.mulVec, dotProduct, signalMatrix_apply, signalUniform] <;> ring

lemma kronecker_mulVec_prod {l m n p : Type*} [Fintype m] [Fintype p]
    (A : Matrix l m ℝ) (B : Matrix n p ℝ) (u : m → ℝ) (v : p → ℝ) :
    ((A ⊗ₖ B) *ᵥ fun x : m × p ↦ u x.1 * v x.2) =
      fun y : l × n ↦ (A *ᵥ u) y.1 * (B *ᵥ v) y.2 := by
  ext ⟨i, τ⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.kronecker_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ by ring

/-- **Finite-step $\lambda$-invariance**: under $p_A + p_B = 1$, for every step $k \ge 0$ and
every $\gamma \in \mathbb{R}$, $\mu_{k+1}(i, \sigma) = (\mathcal{P}^k \delta_0)(i) \cdot
\tfrac{1}{2}$, independent of $\gamma$. -/
theorem stateDist_eq_threshold_pow_mulVec (N : ℕ) (x p γ : ℝ) (k : ℕ) (s : JointState N) :
    stateDist N x p (1 - p) γ k s =
      ((thresholdTransition N p ^ k) *ᵥ thresholdInit N) s.1 * (1 / 2) := by
  have hfun :
      stateDist N x p (1 - p) γ k =
        fun q : JointState N ↦ ((thresholdTransition N p ^ k) *ᵥ thresholdInit N) q.1 *
          signalUniform q.2 := by
    induction k with
    | zero =>
      ext q
      rw [stateDist_zero, initialDist_eq_prod]
      simp
    | succ k ih =>
      rw [stateDist_succ, ih, jointTransition_eq_kronecker,
        kronecker_mulVec_prod, signalMatrix_mulVec_signalUniform,
        pow_succ', Matrix.mulVec_mulVec]
  exact congrFun hfun s

/-! ### 3. Closed-form stationary distribution of `𝒫` and `M` -/

private lemma geom_sum_pair (N : ℕ) (p q : ℝ) :
    (p - q) * ∑ i : Fin (2 * N + 1), p ^ (2 * N - (i : ℕ)) * q ^ (i : ℕ) =
      p ^ (2 * N + 1) - q ^ (2 * N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit_sum :
        (∑ i : Fin (2 * (N + 1) + 1), p ^ (2 * (N + 1) - (i : ℕ)) * q ^ (i : ℕ)) =
          (∑ x : Fin (2 * N + 1), p ^ (2 * (N + 1) - (x : ℕ)) * q ^ (x : ℕ)) +
            p * q ^ (2 * N + 1) + q ^ (2 * N + 2) := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ p ^ (2 * (N + 1) - k) * q ^ k),
        Fin.sum_univ_eq_sum_range (fun k ↦ p ^ (2 * (N + 1) - k) * q ^ k),
        show 2 * (N + 1) + 1 = (2 * N + 1) + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ]
      have h1 : 2 * (N + 1) - (2 * N + 1) = 1 := by omega
      have h2 : 2 * (N + 1) - (2 * N + 1 + 1) = 0 := by omega
      rw [h1, h2]
      ring
    have hshift :
        (∑ x : Fin (2 * N + 1), p ^ (2 * (N + 1) - (x : ℕ)) * q ^ (x : ℕ)) =
          p ^ 2 * ∑ x : Fin (2 * N + 1), p ^ (2 * N - (x : ℕ)) * q ^ (x : ℕ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hidx : 2 * (N + 1) - (x : ℕ) = 2 + (2 * N - (x : ℕ)) := by omega
      rw [hidx, pow_add]
      ring
    rw [hsplit_sum, hshift]
    calc
      (p - q) *
          (p ^ 2 * ∑ x : Fin (2 * N + 1), p ^ (2 * N - (x : ℕ)) * q ^ (x : ℕ) +
            p * q ^ (2 * N + 1) + q ^ (2 * N + 2))
        = p ^ 2 * ((p - q) * ∑ x : Fin (2 * N + 1), p ^ (2 * N - (x : ℕ)) * q ^ (x : ℕ)) +
            (p - q) * (p * q ^ (2 * N + 1) + q ^ (2 * N + 2)) := by ring
      _ = p ^ 2 * (p ^ (2 * N + 1) - q ^ (2 * N + 1)) +
            (p - q) * (p * q ^ (2 * N + 1) + q ^ (2 * N + 2)) := by rw [ih]
      _ = p ^ (2 * (N + 1) + 1) - q ^ (2 * (N + 1) + 1) := by ring

/-- Normalized stationary distribution $\bfit{u}$ of $\mathcal{P}$:
for threshold index `i : Fin (2 * N + 1)` (representing $t = i - N$),
$u_i = \frac{2p - 1}{p^{2N+1} - (1-p)^{2N+1}} p^{2N - i} (1 - p)^i$. -/
noncomputable def thresholdStationary (N : ℕ) (p : ℝ) (i : ThresholdState N) : ℝ :=
  ((2 * p - 1) / (p ^ (2 * N + 1) - (1 - p) ^ (2 * N + 1))) *
    p ^ (2 * N - (i : ℕ)) * (1 - p) ^ (i : ℕ)

/-- Definitional equality for `thresholdStationary`. -/
theorem thresholdStationary_def (N : ℕ) (p : ℝ) (i : ThresholdState N) :
    thresholdStationary N p i =
      ((2 * p - 1) / (p ^ (2 * N + 1) - (1 - p) ^ (2 * N + 1))) *
        p ^ (2 * N - (i : ℕ)) * (1 - p) ^ (i : ℕ) :=
  rfl

/-- `thresholdStationary N p` is a probability distribution on `ThresholdState N` whenever
$1/2 < p \le 1$. -/
theorem isProbDist_thresholdStationary (N : ℕ) {p : ℝ} (hp : 1 / 2 < p) (hp1 : p ≤ 1) :
    IsProbDist (thresholdStationary N p) := by
  have hq0 : 0 ≤ 1 - p := by linarith
  have hlt : 1 - p < p := by linarith
  have hden : 0 < p ^ (2 * N + 1) - (1 - p) ^ (2 * N + 1) :=
    sub_pos.mpr (pow_lt_pow_left₀ hlt hq0 (by omega))
  refine isProbDist_iff.mpr ⟨fun i ↦ ?_, ?_⟩
  · unfold thresholdStationary
    exact mul_nonneg (mul_nonneg (div_nonneg (by linarith) hden.le)
      (pow_nonneg (by linarith) _)) (pow_nonneg hq0 _)
  · simp only [thresholdStationary_def, mul_assoc, ← Finset.mul_sum]
    have hgeom := geom_sum_pair N p (1 - p)
    have hpq : p - (1 - p) = 2 * p - 1 := by ring
    rw [hpq] at hgeom
    rw [div_mul_eq_mul_div, hgeom, div_self hden.ne']

/-- Stationary eigenvector equation $\mathcal{P} \bfit{u} = \bfit{u}$. -/
theorem thresholdTransition_mulVec_thresholdStationary {N : ℕ} (hN : 1 ≤ N) (p : ℝ) :
    thresholdTransition N p *ᵥ thresholdStationary N p = thresholdStationary N p := by
  ext i
  rw [Matrix.mulVec, dotProduct]
  by_cases hi0 : (i : ℕ) = 0
  · let i0 : ThresholdState N := ⟨0, by omega⟩
    let i1 : ThresholdState N := ⟨1, by omega⟩
    have hi_eq : i = i0 := Fin.ext hi0
    rw [hi_eq]
    have hne : i0 ≠ i1 := by simp [Fin.ext_iff, i0, i1]
    rw [Finset.sum_eq_add i0 i1 hne
      (fun j _ hj ↦ by
        have h1 : i0 ≠ upIndex N j := by
          intro h; have := congrArg Fin.val h; simp only [i0, upIndex_def] at this; omega
        have h2 : i0 ≠ downIndex N j := by
          intro h; have := congrArg Fin.val h
          simp only [i0, downIndex_def] at this
          have hj0 : (j : ℕ) ≠ 0 := fun h0 ↦ hj.1 (Fin.ext h0)
          have hj1 : (j : ℕ) ≠ 1 := fun h1' ↦ hj.2 (Fin.ext h1')
          omega
        simp [thresholdTransition_apply, h1, h2])
      (fun h ↦ absurd (Finset.mem_univ _) h)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    have hu0 : i0 ≠ upIndex N i0 := by
      intro h; have := congrArg Fin.val h; simp only [i0, upIndex_def] at this; omega
    have hd0 : i0 = downIndex N i0 := by ext; simp [i0, downIndex_def]
    have hu1 : i0 ≠ upIndex N i1 := by
      intro h; have := congrArg Fin.val h; simp only [i0, i1, upIndex_def] at this; omega
    have hd1 : i0 = downIndex N i1 := by ext; simp [i0, i1, downIndex_def]
    simp only [thresholdTransition_apply, thresholdStationary_def]
    rw [ite_eq_right hu0, ite_eq_left hd0, ite_eq_right hu1, ite_eq_left hd1]
    have hv0 : (i0 : ℕ) = 0 := rfl
    have hv1 : (i1 : ℕ) = 1 := rfl
    rw [hv0, hv1]
    have hpow : 2 * N - 0 = (2 * N - 1) + 1 := by omega
    rw [hpow, pow_add, pow_one]
    simp only [pow_zero, pow_one]
    ring
  · by_cases hiN : (i : ℕ) = 2 * N
    · let iN1 : ThresholdState N := ⟨2 * N - 1, by omega⟩
      let iN : ThresholdState N := ⟨2 * N, by omega⟩
      have hi_eq : i = iN := Fin.ext hiN
      rw [hi_eq]
      have hne : iN1 ≠ iN := by simp [Fin.ext_iff, iN1, iN]; omega
      rw [Finset.sum_eq_add iN1 iN hne
        (fun j _ hj ↦ by
          have h1 : iN ≠ upIndex N j := by
            intro h; have := congrArg Fin.val h
            simp only [iN, upIndex_def] at this
            have hj1 : (j : ℕ) ≠ 2 * N - 1 := fun h1' ↦ hj.1 (Fin.ext h1')
            have hj2 : (j : ℕ) ≠ 2 * N := fun h2' ↦ hj.2 (Fin.ext h2')
            omega
          have h2 : iN ≠ downIndex N j := by
            intro h; have := congrArg Fin.val h; simp only [iN, downIndex_def] at this; omega
          simp [thresholdTransition_apply, h1, h2])
        (fun h ↦ absurd (Finset.mem_univ _) h)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      have hu1 : iN = upIndex N iN1 := by ext; simp [iN, iN1, upIndex_def]; omega
      have hu2 : iN = upIndex N iN := by ext; simp [iN, upIndex_def]
      simp only [thresholdTransition_apply, thresholdStationary_def]
      rw [ite_eq_left hu1, ite_eq_left hu2]
      have hvN1 : (iN1 : ℕ) = 2 * N - 1 := rfl
      have hvN : (iN : ℕ) = 2 * N := rfl
      rw [hvN1, hvN]
      have hsub1 : 2 * N - (2 * N - 1) = 1 := by omega
      have hsub2 : 2 * N - 2 * N = 0 := by omega
      have hq_pow : (1 - p) ^ (2 * N) = (1 - p) ^ ((2 * N - 1) + 1) :=
        congrArg ((1 - p) ^ ·) (by omega : 2 * N = (2 * N - 1) + 1)
      rw [hsub1, hsub2, hq_pow, pow_succ (1 - p) (2 * N - 1)]
      simp only [pow_zero, pow_one]
      ring
    · let im : ThresholdState N := ⟨(i : ℕ) - 1, by omega⟩
      let ip : ThresholdState N := ⟨(i : ℕ) + 1, by omega⟩
      have hne : im ≠ ip := by simp [Fin.ext_iff, im, ip]
      rw [Finset.sum_eq_add im ip hne
        (fun j _ hj ↦ by
          have h1 : i ≠ upIndex N j := by
            intro h; have := congrArg Fin.val h
            simp only [upIndex_def] at this
            have hjm : (j : ℕ) ≠ (i : ℕ) - 1 := fun hm ↦ hj.1 (Fin.ext hm)
            omega
          have h2 : i ≠ downIndex N j := by
            intro h; have := congrArg Fin.val h
            simp only [downIndex_def] at this
            have hjp : (j : ℕ) ≠ (i : ℕ) + 1 := fun hp' ↦ hj.2 (Fin.ext hp')
            omega
          simp [thresholdTransition_apply, h1, h2])
        (fun h ↦ absurd (Finset.mem_univ _) h)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      have hum : i = upIndex N im := by ext; simp [im, upIndex_def]; omega
      have hup : i ≠ upIndex N ip := by
        intro h; have := congrArg Fin.val h; simp only [ip, upIndex_def] at this; omega
      have hdp : i = downIndex N ip := by ext; simp [ip, downIndex_def]
      simp only [thresholdTransition_apply, thresholdStationary_def]
      rw [ite_eq_left hum, ite_eq_right hup, ite_eq_left hdp]
      have hvm : (im : ℕ) = (i : ℕ) - 1 := rfl
      have hvp : (ip : ℕ) = (i : ℕ) + 1 := rfl
      rw [hvm, hvp]
      have hp1 : p ^ (2 * N - ((i : ℕ) - 1)) = p ^ ((2 * N - (i : ℕ)) + 1) :=
        congrArg (p ^ ·) (by omega : 2 * N - ((i : ℕ) - 1) = (2 * N - (i : ℕ)) + 1)
      have hq1 : (1 - p) ^ (i : ℕ) = (1 - p) ^ (((i : ℕ) - 1) + 1) :=
        congrArg ((1 - p) ^ ·) (by omega : (i : ℕ) = ((i : ℕ) - 1) + 1)
      have hp2 : p ^ (2 * N - (i : ℕ)) = p ^ ((2 * N - ((i : ℕ) + 1)) + 1) :=
        congrArg (p ^ ·) (by omega : 2 * N - (i : ℕ) = (2 * N - ((i : ℕ) + 1)) + 1)
      conv_lhs =>
        arg 1
        rw [hp1, pow_succ p (2 * N - (i : ℕ)), hp2, pow_succ p (2 * N - ((i : ℕ) + 1))]
      conv_lhs =>
        arg 2
        rw [pow_succ (1 - p) (i : ℕ), hq1, pow_succ (1 - p) ((i : ℕ) - 1)]
      conv_rhs =>
        rw [hq1, hp2, pow_succ (1 - p) ((i : ℕ) - 1), pow_succ p (2 * N - ((i : ℕ) + 1))]
      ring

/-- `thresholdStationary N p` is a stationary distribution of `thresholdRowTransition N p`. -/
theorem isStationaryMeasure_thresholdRowTransition {N : ℕ} (hN : 1 ≤ N) (p : ℝ) :
    IsStationaryMeasure (thresholdRowTransition N p) (thresholdStationary N p) := by
  rw [isStationaryMeasure_iff, thresholdRowTransition_def, Matrix.vecMul_transpose]
  exact thresholdTransition_mulVec_thresholdStationary hN p

/-- Stationary distribution $\bfit{\pi}(\pm x, i) = \tfrac{1}{2} u_i$ of the coupled Markov
chain (`\label{proof:eq:pi}` and `\label{proof:eq:pientry}`). -/
noncomputable def jointStationary (N : ℕ) (p : ℝ) (s : JointState N) : ℝ :=
  thresholdStationary N p s.1 * (1 / 2)

/-- Definitional equality for `jointStationary`. -/
theorem jointStationary_def (N : ℕ) (p : ℝ) (s : JointState N) :
    jointStationary N p s = thresholdStationary N p s.1 * (1 / 2) := rfl

/-- `jointStationary N p` is a probability distribution on `JointState N` whenever
$1/2 < p \le 1$. -/
theorem isProbDist_jointStationary (N : ℕ) {p : ℝ} (hp : 1 / 2 < p) (hp1 : p ≤ 1) :
    IsProbDist (jointStationary N p) := by
  have hu := isProbDist_thresholdStationary N hp hp1
  refine isProbDist_iff.mpr ⟨fun s ↦ mul_nonneg (hu.nonneg s.1) (by norm_num), ?_⟩
  simp only [jointStationary_def, Fintype.sum_prod_type, Fintype.sum_bool]
  simp_rw [← two_mul, mul_comm (2 : ℝ), mul_assoc, show (1 / 2 : ℝ) * 2 = 1 by norm_num, mul_one]
  exact hu.sum_eq_one

/-- `jointStationary N p` is stationary for `jointRowTransition N x p (1 - p) γ`. -/
theorem isStationaryMeasure_jointRowTransition {N : ℕ} (hN : 1 ≤ N) (x p γ : ℝ) :
    IsStationaryMeasure (jointRowTransition N x p (1 - p) γ) (jointStationary N p) := by
  rw [isStationaryMeasure_iff, jointRowTransition_def, Matrix.vecMul_transpose,
    jointTransition_eq_kronecker]
  have hprod :
      jointStationary N p =
        fun s : JointState N ↦ thresholdStationary N p s.1 * signalUniform s.2 :=
    rfl
  rw [hprod, kronecker_mulVec_prod, thresholdTransition_mulVec_thresholdStationary hN p,
    signalMatrix_mulVec_signalUniform]

/-! ### 4. Unichain ergodicity and convergence of `stateDist` as `k → ∞` -/

private lemma matrix_pow_nonneg {S : Type*} [Fintype S] [DecidableEq S]
    {A : Matrix S S ℝ} (hA : ∀ i j, 0 ≤ A i j) (k : ℕ) (i j : S) :
    0 ≤ (A ^ k) i j := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (hA i m) (ih m j)

private lemma thresholdRowTransition_pow_reach_zero {N : ℕ} (hN : 1 ≤ N) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (m : ℕ) (hm : m < 2 * N + 1) :
    0 < (thresholdRowTransition N p ^ m) ⟨m, hm⟩ ⟨0, by omega⟩ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Matrix.mul_apply]
    let cur : ThresholdState N := ⟨m + 1, hm⟩
    let prev : ThresholdState N := ⟨m, by omega⟩
    have hstep : 0 < thresholdRowTransition N p cur prev := by
      have hne : prev ≠ upIndex N cur := by
        intro h; have := congrArg Fin.val h; simp only [prev, cur, upIndex_def] at this; omega
      have hdn : prev = downIndex N cur := by ext; simp [prev, cur, downIndex_def]
      simp only [thresholdRowTransition_apply]
      rw [ite_eq_right hne, ite_eq_left hdn]
      exact hp0
    have hStoch := isStochasticMatrix_thresholdRowTransition hN hp0.le hp1
    have hnonneg : ∀ j : ThresholdState N,
        0 ≤ thresholdRowTransition N p cur j * (thresholdRowTransition N p ^ m) j ⟨0, by omega⟩ :=
      fun j ↦ mul_nonneg (hStoch.nonneg cur j) (matrix_pow_nonneg hStoch.nonneg m j ⟨0, by omega⟩)
    refine lt_of_lt_of_le (mul_pos hstep (ih (by omega))) ?_
    exact Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ prev)

private lemma thresholdRowTransition_pow_zero_zero {N : ℕ} (hN : 1 ≤ N) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (r : ℕ) :
    0 < (thresholdRowTransition N p ^ r) ⟨0, by omega⟩ ⟨0, by omega⟩ := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', Matrix.mul_apply]
    let z : ThresholdState N := ⟨0, by omega⟩
    have h00 : 0 < thresholdRowTransition N p z z := by
      have hne : z ≠ upIndex N z := by
        intro h; have := congrArg Fin.val h; simp only [z, upIndex_def] at this; omega
      have hdn : z = downIndex N z := by ext; simp [z, downIndex_def]
      simp only [thresholdRowTransition_apply]
      rw [ite_eq_right hne, ite_eq_left hdn]
      exact hp0
    have hStoch := isStochasticMatrix_thresholdRowTransition hN hp0.le hp1
    have hnonneg : ∀ j : ThresholdState N,
        0 ≤ thresholdRowTransition N p z j * (thresholdRowTransition N p ^ r) j z :=
      fun j ↦ mul_nonneg (hStoch.nonneg z j) (matrix_pow_nonneg hStoch.nonneg r j z)
    refine lt_of_lt_of_le (mul_pos h00 ih) ?_
    exact Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ z)

/-- For $N \ge 1$ and $0 < p \le 1$, `thresholdRowTransition N p` is a unichain stochastic
matrix. -/
theorem isUnichain_thresholdRowTransition {N : ℕ} (hN : 1 ≤ N) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (thresholdRowTransition N p).IsUnichain := by
  have hStoch := isStochasticMatrix_thresholdRowTransition hN hp0.le hp1
  refine (Matrix.isUnichain_iff_exists_forall_pow_pos hStoch).mpr ⟨⟨0, by omega⟩, fun x ↦ ?_⟩
  exact ⟨(x : ℕ), thresholdRowTransition_pow_reach_zero hN hp0 hp1 (x : ℕ) x.2⟩

/-- **Convergence of the joint state distribution**: under
$N \ge 1$, $p_A \in (1/2, 1]$, $p_B = 1 - p_A$, and any $\gamma \in \mathbb{R}$,
`stateDist N x pA (1 - pA) γ k s → jointStationary N pA s` as $k \to \infty$. -/
theorem tendsto_stateDist {N : ℕ} (hN : 1 ≤ N) (x : ℝ) {p : ℝ} (hp : 1 / 2 < p) (hp1 : p ≤ 1)
    (γ : ℝ) (s : JointState N) :
    Tendsto (fun k : ℕ ↦ stateDist N x p (1 - p) γ k s) atTop (𝓝 (jointStationary N p s)) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 ≤ 1 - p := by linarith
  have hlt : 1 - p < p := by linarith
  have hden : 0 < p ^ (2 * N + 1) - (1 - p) ^ (2 * N + 1) :=
    sub_pos.mpr (pow_lt_pow_left₀ hlt hq0 (by omega))
  let P := thresholdRowTransition N p
  have hStoch := isStochasticMatrix_thresholdRowTransition hN hp0.le hp1
  have hU := isUnichain_thresholdRowTransition hN hp0 hp1
  have hStatEq : thresholdStationary N p = hU.stationary :=
    hU.eq_stationary (isProbDist_thresholdStationary N hp hp1)
      (isStationaryMeasure_thresholdRowTransition hN p)
  let z : ThresholdState N := ⟨0, by omega⟩
  have hz_pos : 0 < hU.stationary z := by
    rw [← hStatEq]
    simp only [thresholdStationary_def, z, pow_zero, mul_one]
    exact mul_pos (div_pos (by linarith) hden) (pow_pos hp0 _)
  have hz_mem : z ∈ hU.uniqueClosedClass :=
    (hU.stationary_pos_iff_mem_uniqueClosedClass z).mp hz_pos
  have hAp : ∀ y ∈ hU.uniqueClosedClass, ∃ K : ℕ, ∀ k : ℕ, K ≤ k → 0 < (P ^ k) y y := by
    intro y hy
    obtain ⟨w, hw⟩ := hU.uniqueClosedClass_spec.1
    rw [hw] at hy hz_mem
    obtain ⟨⟨m1, hm1⟩, ⟨n1, hn1⟩⟩ := hz_mem
    obtain ⟨⟨m2, hm2⟩, ⟨n2, hn2⟩⟩ := hy
    have hyz : 0 < (P ^ (n2 + m1)) y z := by
      rw [pow_add, Matrix.mul_apply]
      refine lt_of_lt_of_le (mul_pos hn2 hm1) ?_
      exact Finset.single_le_sum (fun j _ ↦ mul_nonneg
        (matrix_pow_nonneg hStoch.nonneg n2 y j) (matrix_pow_nonneg hStoch.nonneg m1 j z))
        (Finset.mem_univ w)
    have hzy : 0 < (P ^ (n1 + m2)) z y := by
      rw [pow_add, Matrix.mul_apply]
      refine lt_of_lt_of_le (mul_pos hn1 hm2) ?_
      exact Finset.single_le_sum (fun j _ ↦ mul_nonneg
        (matrix_pow_nonneg hStoch.nonneg n1 z j) (matrix_pow_nonneg hStoch.nonneg m2 j y))
        (Finset.mem_univ w)
    refine ⟨(n2 + m1) + (n1 + m2), fun k hk ↦ ?_⟩
    set r := k - (n2 + m1) - (n1 + m2)
    have hk_eq : k = (n2 + m1) + (r + (n1 + m2)) := by omega
    have hzz_r : 0 < (P ^ r) z z := thresholdRowTransition_pow_zero_zero hN hp0 hp1 r
    have hzy_r : 0 < (P ^ (r + (n1 + m2))) z y := by
      rw [pow_add, Matrix.mul_apply]
      refine lt_of_lt_of_le (mul_pos hzz_r hzy) ?_
      exact Finset.single_le_sum (fun j _ ↦ mul_nonneg
        (matrix_pow_nonneg hStoch.nonneg r z j) (matrix_pow_nonneg hStoch.nonneg (n1 + m2) j y))
        (Finset.mem_univ z)
    rw [hk_eq, pow_add, Matrix.mul_apply]
    refine lt_of_lt_of_le (mul_pos hyz hzy_r) ?_
    exact Finset.single_le_sum (fun j _ ↦ mul_nonneg
      (matrix_pow_nonneg hStoch.nonneg (n2 + m1) y j)
      (matrix_pow_nonneg hStoch.nonneg (r + (n1 + m2)) j y))
      (Finset.mem_univ z)
  have hlim_entry : Tendsto (fun k : ℕ ↦ (P ^ k) (initialThreshold N) s.1)
      atTop (𝓝 (hU.stationary s.1)) :=
    hU.tendsto_pow_of_isAperiodic_on_closedClass hAp (initialThreshold N) s.1
  have hlim_half :
      Tendsto (fun k : ℕ ↦ (P ^ k) (initialThreshold N) s.1 * (1 / 2))
        atTop (𝓝 (thresholdStationary N p s.1 * (1 / 2))) := by
    rw [hStatEq]
    exact hlim_entry.mul tendsto_const_nhds
  refine hlim_half.congr fun k ↦ ?_
  rw [stateDist_eq_threshold_pow_mulVec]
  congr 1
  simp only [Matrix.mulVec, dotProduct]
  refine Eq.trans ?_ (Finset.sum_eq_single (initialThreshold N)
    (fun j _ hne ↦ by simp [thresholdInit, hne])
    (fun h ↦ absurd (Finset.mem_univ _) h)).symm
  simp only [thresholdInit, P, thresholdRowTransition_def, ← Matrix.transpose_pow,
    Matrix.transpose_apply, ↓reduceIte, mul_one]

end Papers.arxiv_2603_05559
