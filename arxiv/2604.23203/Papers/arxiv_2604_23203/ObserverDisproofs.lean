module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haotian Xu, Bohui Wang, Shuai Liu, Chao
   Shen, Xiangyu Meng, Guanghui Wen, "A Network Transformation Mapping Approach to
   Synchronization of Multi-Agent Systems With Disconnected Switching Topologies",
   arXiv:2604.23203, https://arxiv.org/abs/2604.23203. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23203.Defs
public import Papers.arxiv_2604_23203.AdaptiveAndObserverDisproofs

import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Disproofs of Corollary 2 (Distributed Observers)

This module formally refutes **Corollary 2** (`\label{c2}`, `IEEE_TAC2022-V2.tex:754-756`) of
Haotian Xu, Bohui Wang, Shuai Liu, Chao Shen, Xiangyu Meng, and Guanghui Wen, *A Network
Transformation Mapping Approach to Synchronization of Multi-Agent Systems With Disconnected
Switching Topologies* (`arXiv:2604.23203`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Mathematical mechanism

For the observable pair $(C, A)$ with
$$A = \begin{pmatrix} -1 & 1 \\ 1 & 0 \end{pmatrix}, \qquad
  C = \begin{pmatrix} 0 & 0 \\ 0 & 1 \end{pmatrix}, \qquad
  f(x) = \begin{pmatrix} 2 x_1 \\ 0 \end{pmatrix},$$
the observer Hurwitz–Riccati pair $K = \begin{pmatrix} 0 & 2 \\ 0 & 2 \end{pmatrix}$,
$P = \frac{1}{18}\begin{pmatrix} 8 & -1 \\ -1 & 5 \end{pmatrix}$, $\kappa_* = 1$ yields
$\mathcal{K} = P^{-1} C^T K^T P^2 K C = \begin{pmatrix} 0 & 10/27 \\ 0 & 80/27 \end{pmatrix}$.
On the 2-agent real-time disconnected switching family `adaptiveNets2`, the linear combination
$w_i(t) = 8 e_{i,1}(t) - e_{i,2}(t)$ cancels the innovation feedback term identically
($8 \cdot \frac{10}{27} - \frac{80}{27} = 0$), satisfying $\dot{w}_i = \frac{7}{8} w_i +
\frac{71}{8} e_{i,2}$ while $e_{i,2} \ge 0$ is preserved by the barrier inequality. Hence
$8 e_{i,1}(t) - e_{i,2}(t) \ge 8 e^{7t/8}$ for all $t \ge 0$ under BOTH the fixed-gain
distributed observer (`\label{do21}`–`\label{do22}`, for every nonneg coupling gain $\kappa$) and
the adaptive distributed observer (`\label{do31}`–`\label{do32}`), and under BOTH Assumption 1
(`\label{assum-n}`) and jointly connected switching topologies.
-/

namespace Papers.arxiv_2604_23203

open Filter MeasureTheory ProbabilityTheory Matrix BigOperators
open scoped Topology

public section

noncomputable section

/-! ### 1. Observable Counterexample System and Observer Gain Matrix -/

/-- State matrix $A = \begin{pmatrix} -1 & 1 \\ 1 & 0 \end{pmatrix}$ for the distributed observer
counterexample. -/
def obsA : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-1, 1;
      1, 0]

/-- Measurement matrix $C = \begin{pmatrix} 0 & 0 \\ 0 & 1 \end{pmatrix}$; `(obsC, obsA)` is
observable since $(A^T, C^T)$ is controllable. -/
def obsC : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 0;
     0, 1]

/-- Elementwise Lipschitz nonlinearity $f(x) = [2 x_1, 0]^T$ with $\rho = 2$. -/
def obsF (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![2 * x 0, 0]

/-- Observer feedback parameter $K = \begin{pmatrix} 0 & 2 \\ 0 & 2 \end{pmatrix}$. -/
def obsK : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 2;
     0, 2]

/-- Symmetric positive definite Lyapunov matrix $P = \frac{1}{18}\begin{pmatrix} 8 & -1 \\ -1 & 5
\end{pmatrix}$ solving $\mathrm{sym}\{P(A - K C)\} = -I_2$. -/
def obsP : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 18 : ℝ) • !![8, -1;
                   -1, 5]

/-- Unbounded external reference trajectory solving $\dot{x}_0 = A x_0 + f(x_0)$ with
$x_0(0) = [1, 0]^T$ along the unstable eigenspace $\lambda_1 = (1 + \sqrt{5})/2 > 1$. -/
def obsX0 (t : ℝ) : Fin 2 → ℝ :=
  let sq5 := Real.sqrt 5
  let r1 := (1 + sq5) / 2
  let r2 := (1 - sq5) / 2
  let c1 := r1 / sq5
  let c2 := -r2 / sq5
  ![c1 * Real.exp (r1 * t) + c2 * Real.exp (r2 * t),
    -r2 * c1 * Real.exp (r1 * t) - r1 * c2 * Real.exp (r2 * t)]

/-- Coordinate evaluation of `obsF`. -/
@[simp]
theorem obsF_apply (x : Fin 2 → ℝ) : obsF x = ![2 * x 0, 0] := by rfl

/-- Coordinate evaluation of `obsX0`. -/
@[simp]
theorem obsX0_apply (t : ℝ) :
    obsX0 t =
      ![((1 + Real.sqrt 5) / 2 / Real.sqrt 5) * Real.exp ((1 + Real.sqrt 5) / 2 * t) +
          (-((1 - Real.sqrt 5) / 2) / Real.sqrt 5) * Real.exp ((1 - Real.sqrt 5) / 2 * t),
        -((1 - Real.sqrt 5) / 2) * ((1 + Real.sqrt 5) / 2 / Real.sqrt 5) *
            Real.exp ((1 + Real.sqrt 5) / 2 * t) -
          ((1 + Real.sqrt 5) / 2) * (-((1 - Real.sqrt 5) / 2) / Real.sqrt 5) *
            Real.exp ((1 - Real.sqrt 5) / 2 * t)] := by rfl

/-- `(obsC, obsA)` is observable (`obsAᵀ.IsControllable obsCᵀ`). -/
theorem isObservable_obsC_obsA : obsAᵀ.IsControllable obsCᵀ := by
  rw [Matrix.isControllable_iff, eq_top_iff]
  intro v _
  have he1 : (![0, 1] : Fin 2 → ℝ) ∈ obsAᵀ.reachableSubmodule obsCᵀ := by
    convert Matrix.pow_mul_mulVec_mem_reachableSubmodule obsAᵀ obsCᵀ 0 ![0, 1] using 1
    ext i; fin_cases i <;> simp [obsC, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have he0 : (![1, 0] : Fin 2 → ℝ) ∈ obsAᵀ.reachableSubmodule obsCᵀ := by
    convert Matrix.pow_mul_mulVec_mem_reachableSubmodule obsAᵀ obsCᵀ 1 ![0, 1] using 1
    ext i; fin_cases i <;>
      simp [obsA, obsC, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hv_eq : v = v 0 • (![1, 0] : Fin 2 → ℝ) + v 1 • (![0, 1] : Fin 2 → ℝ) := by
    ext i; fin_cases i <;> simp
  rw [hv_eq]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ he0) (Submodule.smul_mem _ _ he1)

/-- `obsF` satisfies `IsElementwiseLipschitz obsF 2`. -/
theorem isElementwiseLipschitz_obsF : IsElementwiseLipschitz obsF 2 := by
  refine (isElementwiseLipschitz_def obsF 2).mpr ⟨by norm_num, fun x y k ↦ ?_⟩
  fin_cases k <;> dsimp only
  · have h0 : |obsF x 0 - obsF y 0| = 2 * |(x - y) 0| := by
      simp only [obsF_apply, Matrix.cons_val_zero, Pi.sub_apply]
      rw [show 2 * x 0 - 2 * y 0 = 2 * (x 0 - y 0) by ring, abs_mul, abs_of_pos (by norm_num)]
    exact h0.le.trans (mul_le_mul_of_nonneg_left (abs_apply_le_euclidNorm (x - y) 0) (by norm_num))
  · simp [obsF_apply, mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (euclidNorm_nonneg (x - y))]

/-- `obsP` is symmetric (`IsHermitian`). -/
theorem obsP_isHermitian : obsP.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [obsP]

/-- `obsP` is positive definite. -/
theorem obsP_posDef : obsP.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨obsP_isHermitian, fun x hx ↦ ?_⟩
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h; push Not at h; apply hx; ext i; fin_cases i <;> simp [h]
  have hquad : star x ⬝ᵥ (obsP *ᵥ x) =
      (1 / 18 : ℝ) * (8 * (x 0 - x 1 / 8) ^ 2 + (39 / 8) * x 1 ^ 2) := by
    simp [obsP, dotProduct, Fin.sum_univ_two]; ring
  rw [hquad]
  rcases hne with h0 | h1
  · have hsq : 0 < (x 0 - x 1 / 8) ^ 2 + x 1 ^ 2 := by
      by_cases hx1 : x 1 = 0
      · simp [hx1, sq_pos_of_ne_zero h0]
      · positivity
    nlinarith [sq_nonneg (x 0 - x 1 / 8), sq_nonneg (x 1)]
  · have h1sq : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
    nlinarith [sq_nonneg (x 0 - x 1 / 8)]

/-- `(obsA, obsC, 1, obsK, obsP)` is a valid observer Hurwitz–Riccati pair. -/
theorem isObserverHurwitzRiccatiPair_obs :
    IsObserverHurwitzRiccatiPair obsA obsC 1 obsK obsP := by
  rw [isObserverHurwitzRiccatiPair_def]
  refine ⟨one_pos, ?_, obsP_posDef, ?_⟩
  · have hM : obsA - (1 : ℝ) • (obsK * obsC) = !![-1, -1; 1, -2] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [obsA, obsK, obsC]; norm_num
    rw [hM, Matrix.isHurwitzStable_fin_two_iff]
    exact ⟨by simp [Matrix.trace, Fin.sum_univ_two]; norm_num,
      by simp [Matrix.det_fin_two]; norm_num⟩
  · rw [symMat_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp [obsP, obsA, obsK, obsC] <;> norm_num

/-- Inverse of `obsP`. -/
theorem obsP_inv : obsP⁻¹ = (2 / 39 : ℝ) • !![45, 9; 9, 72] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [obsP, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- Explicit evaluation of $\mathcal{K} = P^{-1} C^T K^T P^2 K C = \begin{pmatrix} 0 & 10/27 \\
0 & 80/27 \end{pmatrix}$. -/
theorem observerGainMatrix_obs :
    observerGainMatrix obsP obsC obsK = !![0, 10 / 27; 0, 80 / 27] := by
  rw [observerGainMatrix_def, obsP_inv]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [obsP, obsC, obsK, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Function.swap, Matrix.vecHead, Matrix.vecTail] <;>
    norm_num

/-- `obsX0` solves $\dot{x}_0 = A x_0 + f(x_0)$ everywhere on $\mathbb{R}$. -/
theorem hasDerivAt_obsX0 (t : ℝ) : HasDerivAt obsX0 (obsA *ᵥ obsX0 t + obsF (obsX0 t)) t := by
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq5_3 : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by rw [pow_succ, hsq5]
  have hsq5_ne : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  let sq5 := Real.sqrt 5
  let r1 := (1 + sq5) / 2
  let r2 := (1 - sq5) / 2
  let c1 := r1 / sq5
  let c2 := -r2 / sq5
  have her1 : HasDerivAt (fun s : ℝ ↦ Real.exp (r1 * s)) (r1 * Real.exp (r1 * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul r1).exp
  have her2 : HasDerivAt (fun s : ℝ ↦ Real.exp (r2 * s)) (r2 * Real.exp (r2 * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul r2).exp
  rw [hasDerivAt_pi]; intro i; fin_cases i <;> dsimp only [obsX0]
  · refine ((her1.const_mul c1).add (her2.const_mul c2)).congr_deriv ?_
    simp [obsA, obsF_apply, Matrix.vecHead, Matrix.vecTail]
    dsimp only [c1, c2, r1, r2, sq5]; field_simp [hsq5_ne]; ring_nf
  · refine ((her1.const_mul (-r2 * c1)).sub (her2.const_mul (r1 * c2))).congr_deriv ?_
    simp [obsA, obsF_apply, Matrix.vecHead, Matrix.vecTail]
    dsimp only [c1, c2, r1, r2, sq5]; field_simp [hsq5_ne]; ring_nf; simp only [hsq5, hsq5_3]; ring

/-- `obsX0` is unbounded on $[0, \infty)$. -/
theorem isUnboundedOnNonneg_obsX0 : IsUnboundedOnNonneg obsX0 := by
  rw [isUnboundedOnNonneg_def]
  intro M
  have hsq_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsq_ge2 : 2 ≤ Real.sqrt 5 := Real.le_sqrt_of_sq_le (by norm_num)
  let r1 := (1 + Real.sqrt 5) / 2
  let r2 := (1 - Real.sqrt 5) / 2
  let c1 := r1 / Real.sqrt 5
  let c2 := -r2 / Real.sqrt 5
  have hr1_gt1 : 1 < r1 := by dsimp only [r1]; linarith
  have hc1_pos : 0 < c1 := div_pos (by linarith) hsq_pos
  have hc2_pos : 0 < c2 := div_pos (by dsimp only [r2]; linarith) hsq_pos
  let t : ℝ := max ((|M| + 2) / c1) 0
  have ht0 : 0 ≤ t := le_max_right _ _
  have hge : t + 1 ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have her1 : t + 1 ≤ Real.exp (r1 * t) :=
    hge.trans (Real.exp_le_exp.mpr (le_mul_of_one_le_left ht0 hr1_gt1.le))
  have hc2_exp : 0 ≤ c2 * Real.exp (r2 * t) := mul_nonneg hc2_pos.le (Real.exp_pos _).le
  have hx0 : c1 * (t + 1) ≤ obsX0 t 0 := by
    simp only [obsX0_apply, Matrix.cons_val_zero]
    nlinarith
  have hnorm := abs_apply_le_euclidNorm (obsX0 t) 0
  have habs : c1 * (t + 1) ≤ |obsX0 t 0| := hx0.trans (le_abs_self _)
  have hM : M ≤ |M| := le_abs_self M
  have htM : (|M| + 2) / c1 ≤ t := le_max_left _ _
  have hc1t : |M| + 2 ≤ c1 * t := by rw [mul_comm]; exact (div_le_iff₀ hc1_pos).mp htM
  refine ⟨t, ht0, ?_⟩
  nlinarith

/-! ### 2. Barrier Lower Bound for Fixed and Adaptive Distributed Observers -/

private lemma observerInnovation_adaptiveNets2 (p : Bool)
    [DecidablePred (isLeaderReachable (adaptiveNets2 p))]
    (C : Matrix (Fin 2) (Fin 2) ℝ) (x₀ : Fin 2 → ℝ) (xhat : Fin 2 → Fin 2 → ℝ) (i : Fin 2) :
    observerInnovation (adaptiveNets2 p) C x₀ xhat i =
      if i = (if p then 1 else 0) then C *ᵥ (x₀ - xhat i) else 0 := by
  have h : observerInnovation (adaptiveNets2 p) C x₀ xhat i =
      C *ᵥ neighborSyncSignal (adaptiveNets2 p) x₀ xhat i := by
    simp [observerInnovation_def, neighborSyncSignal_def, Matrix.mulVec_add,
      Matrix.mulVec_sub, Matrix.mulVec_zero, apply_ite (C *ᵥ ·)]
  rw [h, neighborSyncSignal_adaptiveNets2]
  split_ifs <;> simp

/-- Universal exponential lower bound $8 e^{7s/8} \le 8 e_{i,1}(s) - e_{i,2}(s)$ for ANY
switching distributed observer on `adaptiveNets2` (fixed-gain or adaptive) whose innovation gain
$g_i(s)$ is nonnegative on every open dwell interval. -/
theorem observer_barrier_exp_lower_bound
    [∀ G : DirectedCommNetwork (Fin 2), DecidablePred (isLeaderReachable G)]
    (t : ℕ → ℝ) (σ : ℝ → Bool) (xhat : Fin 2 → ℝ → Fin 2 → ℝ) (gain : Fin 2 → ℝ → ℝ)
    (htσ : IsPiecewiseConstantOn t σ)
    (hxhat_c : ∀ i : Fin 2, ContinuousOn (xhat i) (Set.Ici 0))
    (hgain_nn : ∀ (i : Fin 2) (k : ℕ) (s : ℝ),
      s ∈ Set.Ioo (t k) (t (k + 1)) → 0 ≤ gain i s)
    (hode : ∀ (k : ℕ) (s : ℝ), s ∈ Set.Ioo (t k) (t (k + 1)) → ∀ i : Fin 2,
      HasDerivAt (xhat i)
        (obsA *ᵥ xhat i s + obsF (xhat i s) +
          gain i s • (observerGainMatrix obsP obsC obsK *ᵥ
            observerInnovation (adaptiveNets2 (σ (t k))) obsC (obsX0 s) (fun j ↦ xhat j s) i)) s)
    (hinit : ∀ i : Fin 2, xhat i 0 - obsX0 0 = ![1, 0]) :
    ∀ (i : Fin 2) (s : ℝ), 0 ≤ s →
      0 ≤ (xhat i s - obsX0 s) 1 ∧
      8 * Real.exp ((7 / 8 : ℝ) * s) ≤ 8 * (xhat i s - obsX0 s) 0 - (xhat i s - obsX0 s) 1 := by
  have ht : IsSwitchingPartition t := (isPiecewiseConstantOn_def t σ ▸ htσ).1
  have hx0_c : ContinuousOn obsX0 (Set.Ici 0) :=
    fun s _ ↦ (hasDerivAt_obsX0 s).continuousAt.continuousWithinAt
  intro i
  let e : ℝ → Fin 2 → ℝ := fun s ↦ xhat i s - obsX0 s
  let w : ℝ → ℝ := fun s ↦ 8 * e s 0 - e s 1
  let g : ℝ → ℝ := fun s ↦ (71 / 7 : ℝ) * e s 1
  let α : ℕ → ℝ → ℝ := fun k s ↦
    if i = (if σ (t k) then 1 else 0) then (80 / 27 : ℝ) * gain i s else 0
  have he_cont : ContinuousOn e (Set.Ici 0) := (hxhat_c i).sub hx0_c
  have hw_cont : ContinuousOn w (Set.Ici 0) :=
    (continuousOn_const.mul ((continuous_apply 0).comp_continuousOn he_cont)).sub
      ((continuous_apply 1).comp_continuousOn he_cont)
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    continuousOn_const.mul ((continuous_apply 1).comp_continuousOn he_cont)
  have hw_der : ∀ k s, s ∈ Set.Ioo (t k) (t (k + 1)) →
      HasDerivAt w ((7 / 8 : ℝ) * w s + (7 / 8 : ℝ) * g s) s := by
    intro k s hs
    have hd0 :=
      ((hasDerivAt_pi.mp (hode k s hs i)) 0).sub ((hasDerivAt_pi.mp (hasDerivAt_obsX0 s)) 0)
    have hd1 :=
      ((hasDerivAt_pi.mp (hode k s hs i)) 1).sub ((hasDerivAt_pi.mp (hasDerivAt_obsX0 s)) 1)
    refine ((hd0.const_mul 8).sub hd1).congr_deriv ?_
    have hsub : obsX0 s - xhat i s = -e s := by simp [e]
    rw [observerInnovation_adaptiveNets2, hsub, observerGainMatrix_obs]
    by_cases hi : i = (if σ (t k) then 1 else 0)
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]
      simp [w, g, e, obsA, obsC, obsF_apply, Matrix.vecHead, Matrix.vecTail]; ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]
      simp [w, g, e, obsA, obsF_apply, Matrix.vecHead, Matrix.vecTail]; ring
  have hg_der : ∀ k s, s ∈ Set.Ioo (t k) (t (k + 1)) →
      HasDerivAt g ((71 / 56 : ℝ) * w s + ((1 / 8 : ℝ) - α k s) * g s) s := by
    intro k s hs
    have hd1 :=
      ((hasDerivAt_pi.mp (hode k s hs i)) 1).sub ((hasDerivAt_pi.mp (hasDerivAt_obsX0 s)) 1)
    refine (hd1.const_mul (71 / 7 : ℝ)).congr_deriv ?_
    have hsub : obsX0 s - xhat i s = -e s := by simp [e]
    rw [observerInnovation_adaptiveNets2, hsub, observerGainMatrix_obs]
    dsimp only [w, g, α]
    by_cases hi : i = (if σ (t k) then 1 else 0)
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h), ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]
      simp [e, obsA, obsC, obsF_apply, Matrix.vecHead, Matrix.vecTail]; ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi), ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]
      simp [e, obsA, obsF_apply, Matrix.vecHead, Matrix.vecTail]; ring
  have hα_nn : ∀ k s, s ∈ Set.Ioo (t k) (t (k + 1)) → 0 ≤ α k s := fun k s hs ↦ by
    have hgi := hgain_nn i k s hs
    by_cases hi : i = (if σ (t k) then 1 else 0)
    · rw [hi] at hgi; simp only [α, hi, ↓reduceIte]; positivity
    · simp only [α, hi, ↓reduceIte]; exact le_rfl
  have he0_init : e 0 = ![1, 0] := hinit i
  have hres := coupled_barrier_lower_bound ht (by norm_num : (0 : ℝ) < 8)
    (by norm_num : (0 : ℝ) ≤ 7 / 8) (by norm_num : (0 : ℝ) < 71 / 56)
    hw_cont hg_cont (by simp [w, he0_init]) (by simp [g, he0_init]) hw_der hg_der hα_nn
  intro s hs
  have hg1 : 0 ≤ (71 / 7 : ℝ) * (xhat i s - obsX0 s) 1 := (hres s hs).1
  exact ⟨by linarith, (hres s hs).2⟩

/-- Failure of `IsSynchronized` whenever $8 e^{7s/8} \le 8 e_{i,1}(s) - e_{i,2}(s)$ on
$[0, \infty)$. -/
theorem not_isSynchronized_of_observer_barrier {V : Type*}
    {x₀ : ℝ → Fin 2 → ℝ} {xhat : V → ℝ → Fin 2 → ℝ}
    (h : ∃ i : V, ∀ s : ℝ, 0 ≤ s →
      8 * Real.exp ((7 / 8 : ℝ) * s) ≤ 8 * (xhat i s - x₀ s) 0 - (xhat i s - x₀ s) 1) :
    ¬ IsSynchronized x₀ xhat := by
  obtain ⟨i, hi⟩ := h
  rw [isSynchronized_iff_tendsto_euclidNorm]; intro hsync
  rcases (Metric.tendsto_atTop.mp (hsync i)) (1 / 2) (by norm_num) with ⟨N, hN⟩
  let s : ℝ := max N 0
  have hs0 : 0 ≤ s := le_max_right _ _
  have h1 : 8 ≤ 8 * (xhat i s - x₀ s) 0 - (xhat i s - x₀ s) 1 := by
    have hex := Real.one_le_exp (mul_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 8) hs0)
    linarith [hi s hs0]
  have h2 := hN s (le_max_left _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (euclidNorm_nonneg _)] at h2
  have ha0 : |(xhat i s - x₀ s) 0| < 1 / 2 := (abs_apply_le_euclidNorm _ 0).trans_lt h2
  have ha1 : |(xhat i s - x₀ s) 1| < 1 / 2 := (abs_apply_le_euclidNorm _ 1).trans_lt h2
  linarith [(abs_lt.mp ha0).2, (abs_lt.mp ha1).1]

/-! ### 3. Global Trajectory Existence for Fixed-Gain and Adaptive Distributed Observers -/

private noncomputable def obsUnpinnedFlow (y₀ : Fin 2 → ℝ) (τ : ℝ) : Fin 2 → ℝ :=
  let sq5 := Real.sqrt 5
  let r1 := (1 + sq5) / 2
  let r2 := (1 - sq5) / 2
  let c1 := (r1 * y₀ 0 + y₀ 1) / sq5
  let c2 := (-r2 * y₀ 0 - y₀ 1) / sq5
  let e1 := c1 * Real.exp (r1 * τ) + c2 * Real.exp (r2 * τ)
  let e2 := -r2 * c1 * Real.exp (r1 * τ) - r1 * c2 * Real.exp (r2 * τ)
  ![e1, e2]

private lemma obsUnpinnedFlow_zero (y₀ : Fin 2 → ℝ) : obsUnpinnedFlow y₀ 0 = y₀ := by
  have hsq5 : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  ext j; fin_cases j <;> simp [obsUnpinnedFlow] <;> field_simp [hsq5] <;> ring

private lemma hasDerivAt_obsUnpinnedFlow (y₀ : Fin 2 → ℝ) (τ : ℝ) :
    HasDerivAt (obsUnpinnedFlow y₀)
      ![obsUnpinnedFlow y₀ τ 0 + obsUnpinnedFlow y₀ τ 1, obsUnpinnedFlow y₀ τ 0] τ := by
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq5_3 : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by rw [pow_succ, hsq5]
  have hsq5_ne : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  let sq5 := Real.sqrt 5
  let r1 := (1 + sq5) / 2
  let r2 := (1 - sq5) / 2
  let c1 := (r1 * y₀ 0 + y₀ 1) / sq5
  let c2 := (-r2 * y₀ 0 - y₀ 1) / sq5
  have her1 : HasDerivAt (fun s : ℝ ↦ Real.exp (r1 * s)) (r1 * Real.exp (r1 * τ)) τ := by
    simpa [mul_comm] using ((hasDerivAt_id τ).const_mul r1).exp
  have her2 : HasDerivAt (fun s : ℝ ↦ Real.exp (r2 * s)) (r2 * Real.exp (r2 * τ)) τ := by
    simpa [mul_comm] using ((hasDerivAt_id τ).const_mul r2).exp
  rw [hasDerivAt_pi]; intro j
  rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl <;> dsimp only [obsUnpinnedFlow]
  · refine ((her1.const_mul c1).add (her2.const_mul c2)).congr_deriv ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    dsimp only [c1, c2, r1, r2, sq5]; field_simp [hsq5_ne]; ring_nf
  · refine ((her1.const_mul (-r2 * c1)).sub (her2.const_mul (r1 * c2))).congr_deriv ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    dsimp only [c1, c2, r1, r2, sq5]; field_simp [hsq5_ne]; ring_nf; simp only [hsq5, hsq5_3]; ring

private noncomputable def obsPinnedFlow (κi : ℝ) (y₀ : Fin 2 → ℝ) (τ : ℝ) : Fin 2 → ℝ :=
  let a := (10 / 27 : ℝ) * κi
  let b := (80 / 27 : ℝ) * κi
  let disc := 64 * a ^ 2 + 12 * a + 5
  let sqD := Real.sqrt disc
  let r1 := (1 - b + sqD) / 2
  let r2 := (1 - b - sqD) / 2
  let d1 := (y₀ 0 - (r2 + b) * y₀ 1) / sqD
  let d2 := ((r1 + b) * y₀ 1 - y₀ 0) / sqD
  ![(r1 + b) * d1 * Real.exp (r1 * τ) + (r2 + b) * d2 * Real.exp (r2 * τ),
    d1 * Real.exp (r1 * τ) + d2 * Real.exp (r2 * τ)]

private lemma obsPinnedFlow_zero (κi : ℝ) (y₀ : Fin 2 → ℝ) :
    obsPinnedFlow κi y₀ 0 = y₀ := by
  have hdisc : 0 < 64 * ((10 / 27 : ℝ) * κi) ^ 2 + 12 * ((10 / 27 : ℝ) * κi) + 5 := by
    nlinarith [sq_nonneg (8 * ((10 / 27 : ℝ) * κi) + 3 / 4)]
  have hsqD : Real.sqrt (64 * ((10 / 27 : ℝ) * κi) ^ 2 + 12 * ((10 / 27 : ℝ) * κi) + 5) ≠ 0 :=
    (Real.sqrt_pos.mpr hdisc).ne'
  ext j; rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl <;>
    dsimp only [obsPinnedFlow]
  · generalize Real.sqrt (64 * ((10 / 27 : ℝ) * κi) ^ 2 + 12 * ((10 / 27 : ℝ) * κi) + 5) = sqD
      at hsqD ⊢
    simp only [Matrix.cons_val_zero, mul_zero, Real.exp_zero, mul_one]
    field_simp [hsqD]; ring
  · generalize Real.sqrt (64 * ((10 / 27 : ℝ) * κi) ^ 2 + 12 * ((10 / 27 : ℝ) * κi) + 5) = sqD
      at hsqD ⊢
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero, Real.exp_zero, mul_one]
    field_simp [hsqD]; ring

private lemma hasDerivAt_obsPinnedFlow (κi : ℝ) (y₀ : Fin 2 → ℝ) (τ : ℝ) :
    HasDerivAt (obsPinnedFlow κi y₀)
      ![obsPinnedFlow κi y₀ τ 0 + (1 - (10 / 27 : ℝ) * κi) * obsPinnedFlow κi y₀ τ 1,
        obsPinnedFlow κi y₀ τ 0 - (80 / 27 : ℝ) * κi * obsPinnedFlow κi y₀ τ 1] τ := by
  have hdisc_nn : 0 ≤ 64 * ((10 / 27 : ℝ) * κi) ^ 2 + 12 * ((10 / 27 : ℝ) * κi) + 5 := by
    nlinarith [sq_nonneg (8 * ((10 / 27 : ℝ) * κi) + 3 / 4)]
  have hsqD : Real.sqrt (64 * ((10 / 27 : ℝ) * κi) ^ 2 + 12 * ((10 / 27 : ℝ) * κi) + 5) ^ 2 =
      64 * ((10 / 27 : ℝ) * κi) ^ 2 + 12 * ((10 / 27 : ℝ) * κi) + 5 :=
    Real.sq_sqrt hdisc_nn
  let a := (10 / 27 : ℝ) * κi
  let b := (80 / 27 : ℝ) * κi
  let sqD := Real.sqrt (64 * a ^ 2 + 12 * a + 5)
  let r1 := (1 - b + sqD) / 2
  let r2 := (1 - b - sqD) / 2
  let d1 := (y₀ 0 - (r2 + b) * y₀ 1) / sqD
  let d2 := ((r1 + b) * y₀ 1 - y₀ 0) / sqD
  have hba : b = 8 * a := by dsimp [a, b]; ring
  have hsqD' : sqD ^ 2 = 64 * a ^ 2 + 12 * a + 5 := by dsimp [sqD, a]; exact hsqD
  have h1 : (r1 + b) * r1 = (r1 + b) + (1 - a) := by
    dsimp [r1]; rw [hba] at *; nlinarith [hsqD']
  have h2 : (r2 + b) * r2 = (r2 + b) + (1 - a) := by
    dsimp [r2]; rw [hba] at *; nlinarith [hsqD']
  have her1 : HasDerivAt (fun s : ℝ ↦ Real.exp (r1 * s)) (r1 * Real.exp (r1 * τ)) τ := by
    simpa [mul_comm] using ((hasDerivAt_id τ).const_mul r1).exp
  have her2 : HasDerivAt (fun s : ℝ ↦ Real.exp (r2 * s)) (r2 * Real.exp (r2 * τ)) τ := by
    simpa [mul_comm] using ((hasDerivAt_id τ).const_mul r2).exp
  rw [hasDerivAt_pi]; intro j; fin_cases j <;> dsimp only [obsPinnedFlow]
  · refine ((her1.const_mul ((r1 + b) * d1)).add
      (her2.const_mul ((r2 + b) * d2))).congr_deriv ?_
    change ((r1 + b) * d1) * (r1 * Real.exp (r1 * τ)) +
        ((r2 + b) * d2) * (r2 * Real.exp (r2 * τ)) =
      ((r1 + b) * d1 * Real.exp (r1 * τ) + (r2 + b) * d2 * Real.exp (r2 * τ)) +
        (1 - a) * (d1 * Real.exp (r1 * τ) + d2 * Real.exp (r2 * τ))
    calc ((r1 + b) * d1) * (r1 * Real.exp (r1 * τ)) +
          ((r2 + b) * d2) * (r2 * Real.exp (r2 * τ))
        = ((r1 + b) * r1) * (d1 * Real.exp (r1 * τ)) +
            ((r2 + b) * r2) * (d2 * Real.exp (r2 * τ)) := by ring
      _ = _ := by rw [h1, h2]; ring
  · refine ((her1.const_mul d1).add (her2.const_mul d2)).congr_deriv ?_
    change d1 * (r1 * Real.exp (r1 * τ)) + d2 * (r2 * Real.exp (r2 * τ)) =
      ((r1 + b) * d1 * Real.exp (r1 * τ) + (r2 + b) * d2 * Real.exp (r2 * τ)) -
        b * (d1 * Real.exp (r1 * τ) + d2 * Real.exp (r2 * τ))
    ring

/-- Existence of a global switching fixed-gain distributed observer trajectory on `adaptiveNets2`
for ANY piecewise-constant switching signal `(t, σ)` and ANY fixed coupling gains `κ`. -/
theorem exists_switchingObserverTrajectory_obs
    [∀ G : DirectedCommNetwork (Fin 2), DecidablePred (isLeaderReachable G)]
    (t : ℕ → ℝ) (σ : ℝ → Bool) (κ : Fin 2 → ℝ) (htσ : IsPiecewiseConstantOn t σ) :
    ∃ xhat : Fin 2 → ℝ → Fin 2 → ℝ,
      (∀ i : Fin 2, xhat i 0 - obsX0 0 = ![1, 0]) ∧
      IsSwitchingObserverTrajectory obsA obsC obsF ⟨adaptiveNets2, σ⟩ κ
        (observerGainMatrix obsP obsC obsK) t obsX0 xhat := by
  have ht : IsSwitchingPartition t := (isPiecewiseConstantOn_def t σ ▸ htσ).1
  let step : Fin 2 → ℕ → (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ) := fun i k y₀ s ↦
    if i = (if σ (t k) then 1 else 0) then obsPinnedFlow (κ i) y₀ (s - t k)
    else obsUnpinnedFlow y₀ (s - t k)
  have hstep_init : ∀ i k y₀, step i k y₀ (t k) = y₀ := fun i k y₀ ↦ by
    dsimp [step]; split_ifs <;> simp [obsPinnedFlow_zero, obsUnpinnedFlow_zero]
  let e : Fin 2 → ℝ → Fin 2 → ℝ := fun i s ↦ gluedTraj ht ![1, 0] (step i) s
  let xhat : Fin 2 → ℝ → Fin 2 → ℝ := fun i s ↦ obsX0 s + e i s
  refine ⟨xhat, fun i ↦ ?_, ?_⟩
  · have he0 : e i 0 = ![1, 0] := gluedTraj_zero ht ![1, 0] (step i) (hstep_init i)
    ext j; fin_cases j <;> simp [xhat, he0]
  · rw [isSwitchingObserverTrajectory_def]
    refine ⟨htσ, fun s _ ↦ (hasDerivAt_obsX0 s).continuousAt.continuousWithinAt,
      fun i ↦ ?_, fun k ↦ ?_⟩
    · have hx0c : ContinuousOn obsX0 (Set.Ici 0) :=
        fun s _ ↦ (hasDerivAt_obsX0 s).continuousAt.continuousWithinAt
      refine hx0c.add (continuousOn_gluedTraj ht ![1, 0] (step i) (hstep_init i) fun k y₀ ↦ ?_)
      intro τ _
      by_cases hp : i = (if σ (t k) then 1 else 0)
      · simp only [step, hp, ↓reduceIte]
        simpa only [Function.comp_def] using ((hasDerivAt_obsPinnedFlow
          (κ (if σ (t k) then 1 else 0)) y₀ (τ - t k)).scomp τ
            ((hasDerivAt_id' τ).sub_const (t k))).continuousAt.continuousWithinAt
      · simp only [step, hp, ↓reduceIte]
        simpa only [Function.comp_def] using ((hasDerivAt_obsUnpinnedFlow y₀ (τ - t k)).scomp τ
          ((hasDerivAt_id' τ).sub_const (t k))).continuousAt.continuousWithinAt
    · rw [isDistributedObserverTrajectoryOn_def]
      refine fun s hs ↦ ⟨hasDerivAt_obsX0 s, fun i ↦ ?_⟩
      let y₀ := gluedSeg t ![1, 0] (step i) k (t k)
      have hfd : HasDerivAt (step i k y₀)
          (if i = (if σ (t k) then 1 else 0) then
            ![obsPinnedFlow (κ i) y₀ (s - t k) 0 +
                (1 - (10 / 27 : ℝ) * κ i) * obsPinnedFlow (κ i) y₀ (s - t k) 1,
              obsPinnedFlow (κ i) y₀ (s - t k) 0 -
                (80 / 27 : ℝ) * κ i * obsPinnedFlow (κ i) y₀ (s - t k) 1]
          else
            ![obsUnpinnedFlow y₀ (s - t k) 0 + obsUnpinnedFlow y₀ (s - t k) 1,
              obsUnpinnedFlow y₀ (s - t k) 0]) s := by
        by_cases hp : i = (if σ (t k) then 1 else 0)
        · simp only [step, hp, ↓reduceIte]
          simpa only [Function.comp_def, one_smul] using
            (hasDerivAt_obsPinnedFlow (κ (if σ (t k) then 1 else 0)) y₀ (s - t k)).scomp s
              ((hasDerivAt_id' s).sub_const (t k))
        · simp only [step, hp, ↓reduceIte]
          simpa only [Function.comp_def, one_smul] using
            (hasDerivAt_obsUnpinnedFlow y₀ (s - t k)).scomp s
              ((hasDerivAt_id' s).sub_const (t k))
      have hed := hasDerivAt_gluedTraj_of_step ht ![1, 0] (step i) (hstep_init i) hs hfd
      have hseg : e i s = step i k y₀ s := by
        have h1 := gluedTraj_eq_on_Icc ht ![1, 0] (step i) (hstep_init i) k ⟨hs.1.le, hs.2.le⟩
        rwa [gluedSeg_eq_step ![1, 0] (step i) (hstep_init i)] at h1
      dsimp only [step] at hseg
      refine ((hasDerivAt_obsX0 s).add hed).congr_deriv ?_
      have hsub : obsX0 s - xhat i s = -e i s := sub_add_cancel_left (obsX0 s) (e i s)
      rw [SwitchingNetwork.activeGraph_def, observerInnovation_adaptiveNets2, hsub,
        observerGainMatrix_obs]
      by_cases hi : i = (if σ (t k) then 1 else 0)
      · simp only [hi, ↓reduceIte] at hseg ⊢
        rw [← hseg]
        ext j; fin_cases j <;>
          simp [xhat, obsA, obsC, obsF_apply, dotProduct, Fin.sum_univ_two,
            Matrix.vecHead, Matrix.vecTail] <;> ring
      · simp only [hi, ↓reduceIte] at hseg ⊢
        rw [← hseg]
        ext j; fin_cases j <;>
          simp [xhat, obsA, obsF_apply, Matrix.vecHead, Matrix.vecTail]; ring

private noncomputable def obsAdaptivePinnedF (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let ω := (5 / 18 : ℝ) * y 1 ^ 2
  ![y 0 + y 1 - (10 / 27 : ℝ) * (max (y 2) 1 + ω) * y 1,
    y 0 - (80 / 27 : ℝ) * (max (y 2) 1 + ω) * y 1,
    ω]

private lemma obsAdaptivePinnedF_0 (y : Fin 3 → ℝ) :
    obsAdaptivePinnedF y 0 =
      y 0 + y 1 - (10 / 27 : ℝ) * (max (y 2) 1 + (5 / 18 : ℝ) * y 1 ^ 2) * y 1 := rfl

private lemma obsAdaptivePinnedF_1 (y : Fin 3 → ℝ) :
    obsAdaptivePinnedF y 1 =
      y 0 - (80 / 27 : ℝ) * (max (y 2) 1 + (5 / 18 : ℝ) * y 1 ^ 2) * y 1 := rfl

private lemma obsAdaptivePinnedF_2 (y : Fin 3 → ℝ) :
    obsAdaptivePinnedF y 2 = (5 / 18 : ℝ) * y 1 ^ 2 := rfl

private lemma obsAdaptivePinned_ode_box {a b : ℝ} (hab : a < b) (y₀ : Fin 3 → ℝ)
    (E₀ M₀ R₀ B : ℝ) (hE₀ : (8 * y₀ 0 - y₀ 1) ^ 2 + y₀ 1 ^ 2 = E₀)
    (hM₀ : Real.exp (11 * (b - a)) * E₀ = M₀)
    (hR₀ : Real.sqrt M₀ + |y₀ 2| + M₀ * (b - a) + 1 = R₀)
    (hB : R₀ + 1 = B) :
    ∃ y : ℝ → Fin 3 → ℝ, y a = y₀ ∧
      ∀ s ∈ Set.Icc a b, HasDerivWithinAt y (obsAdaptivePinnedF (y s)) (Set.Icc a b) s := by
  have hE₀_nn : 0 ≤ E₀ := hE₀ ▸ add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hM₀_nn : 0 ≤ M₀ := hM₀ ▸ mul_nonneg (Real.exp_pos _).le hE₀_nn
  have hR₀_nn : 0 ≤ R₀ := by
    rw [← hR₀]
    linarith [Real.sqrt_nonneg M₀, abs_nonneg (y₀ 2), mul_nonneg hM₀_nn (sub_nonneg.mpr hab.le)]
  have hB1 : 1 ≤ B := by linarith
  have hBB : B ≤ B ^ 2 := by nlinarith only [hB1]
  have hBB2 : B ^ 2 ≤ B ^ 3 := by nlinarith only [hB1, hBB]
  have hEM : Real.sqrt E₀ ≤ Real.sqrt M₀ := Real.sqrt_le_sqrt <| by
    rw [← hM₀]; exact le_mul_of_one_le_left hE₀_nn (Real.one_le_exp (by linarith))
  refine exists_Icc_ode_of_fin3_apriori hab obsAdaptivePinnedF y₀
    ⟨R₀, hR₀_nn⟩ ⟨20 * B ^ 3, by positivity⟩ ⟨40 * B ^ 2, by positivity⟩ ?_ ?_ ?_ ?_
  · intro j
    have hw : |8 * y₀ 0 - y₀ 1| ≤ Real.sqrt E₀ := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (y₀ 1)])
    have h1 : |y₀ 1| ≤ Real.sqrt E₀ := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (8 * y₀ 0 -
        y₀ 1)])
    have h0 : |y₀ 0| ≤ Real.sqrt E₀ := by
      have h8 : 8 * |y₀ 0| ≤ |8 * y₀ 0 - y₀ 1| + |y₀ 1| := by
        rw [show (8 : ℝ) * |y₀ 0| = |8 * y₀ 0| by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]]
        simpa [sub_add_cancel] using abs_add_le (8 * y₀ 0 - y₀ 1) (y₀ 1)
      linarith [Real.sqrt_nonneg E₀]
    have hle0 : |y₀ 0| ≤ R₀ := by
      linarith [h0, hEM, hR₀, abs_nonneg (y₀ 2),
        mul_nonneg hM₀_nn (sub_nonneg.mpr hab.le), Real.sqrt_nonneg M₀]
    have hle1 : |y₀ 1| ≤ R₀ := by
      linarith [h1, hEM, hR₀, abs_nonneg (y₀ 2),
        mul_nonneg hM₀_nn (sub_nonneg.mpr hab.le), Real.sqrt_nonneg M₀]
    have hle2 : |y₀ 2| ≤ R₀ := by
      linarith [hR₀, Real.sqrt_nonneg M₀, mul_nonneg hM₀_nn (sub_nonneg.mpr hab.le)]
    fin_cases j
    · exact hle0
    · exact hle1
    · exact hle2
  · intro y hy k
    have hyB : ∀ j, |y j| ≤ B := fun j ↦ (hy j).trans hB.le
    have hω_nn : 0 ≤ (5 / 18 : ℝ) * y 1 ^ 2 := by positivity
    have hω_le : (5 / 18 : ℝ) * y 1 ^ 2 ≤ B ^ 2 := by
      nlinarith only [abs_le.mp (hyB 1), sq_nonneg (y 1)]
    have hm_nn : 0 ≤ max (y 2) 1 + (5 / 18 : ℝ) * y 1 ^ 2 :=
      add_nonneg (le_trans zero_le_one (le_max_right _ _)) hω_nn
    have hm_le : max (y 2) 1 + (5 / 18 : ℝ) * y 1 ^ 2 ≤ 2 * B ^ 2 := by
      linarith only [max_le (abs_le.mp (hyB 2)).2 hB1, hω_le, hBB]
    have hk0 : |obsAdaptivePinnedF y 0| ≤ 20 * B ^ 3 := by
      rw [obsAdaptivePinnedF_0]
      have htr : |y 0 + y 1 - (10 / 27 : ℝ) * (max (y 2) 1 + (5 / 18 : ℝ) * y 1 ^ 2) * y 1| ≤
          |y 0| + |y 1| + (10 / 27 : ℝ) * (max (y 2) 1 + (5 / 18 : ℝ) * y 1 ^ 2) * |y 1| := by
        refine (abs_sub _ _).trans (add_le_add (abs_add_le _ _) ?_)
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10 / 27), abs_of_nonneg hm_nn]
      nlinarith only [htr, hyB 0, hyB 1, hm_le, hm_nn, hB1, hBB, hBB2, abs_nonneg (y 1)]
    have hk1 : |obsAdaptivePinnedF y 1| ≤ 20 * B ^ 3 := by
      rw [obsAdaptivePinnedF_1]
      have htr : |y 0 - (80 / 27 : ℝ) * (max (y 2) 1 + (5 / 18 : ℝ) * y 1 ^ 2) * y 1| ≤
          |y 0| + (80 / 27 : ℝ) * (max (y 2) 1 + (5 / 18 : ℝ) * y 1 ^ 2) * |y 1| := by
        refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 80 / 27), abs_of_nonneg hm_nn]
      nlinarith only [htr, hyB 0, hyB 1, hm_le, hm_nn, hB1, hBB, hBB2, abs_nonneg (y 1)]
    have hk2 : |obsAdaptivePinnedF y 2| ≤ 20 * B ^ 3 := by
      rw [obsAdaptivePinnedF_2, abs_of_nonneg hω_nn]; nlinarith only [hω_nn, hω_le, hB1, hBB]
    fin_cases k
    · exact hk0
    · exact hk1
    · exact hk2
  · intro y y' hy hy' k
    have hyB : ∀ j, |y j| ≤ B := fun j ↦ (hy j).trans hB.le
    have hyB' : ∀ j, |y' j| ≤ B := fun j ↦ (hy' j).trans hB.le
    let d : ℝ := ‖y - y'‖
    have hd_nn : 0 ≤ d := norm_nonneg (y - y')
    have hd : ∀ j, |y j - y' j| ≤ d := fun j ↦ norm_le_pi_norm (y - y') j
    let m := max (y 2) 1 + (5 / 18 : ℝ) * y 1 ^ 2
    let m' := max (y' 2) 1 + (5 / 18 : ℝ) * y' 1 ^ 2
    have hm_le : |m| ≤ 2 * B ^ 2 := by
      rw [abs_of_nonneg (add_nonneg (le_trans zero_le_one (le_max_right _ _)) (by positivity))]
      dsimp [m]; nlinarith only [max_le (abs_le.mp (hyB 2)).2 hB1, abs_le.mp (hyB 1), hB1, hBB]
    have hω_diff : |(5 / 18 : ℝ) * y 1 ^ 2 - (5 / 18 : ℝ) * y' 1 ^ 2| ≤ (10 / 9 : ℝ) * B * d := by
      have ha1 : |y 1 + y' 1| ≤ 2 * B := (abs_add_le _ _).trans (by linarith only [hyB 1, hyB' 1])
      rw [show (5 / 18 : ℝ) * y 1 ^ 2 - (5 / 18 : ℝ) * y' 1 ^ 2 =
          (5 / 18 : ℝ) * (y 1 + y' 1) * (y 1 - y' 1) by ring, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 5 / 18)]
      calc (5 / 18 : ℝ) * |y 1 + y' 1| * |y 1 - y' 1|
          ≤ (5 / 18 : ℝ) * (2 * B) * d :=
            mul_le_mul (mul_le_mul_of_nonneg_left ha1 (by norm_num)) (hd 1) (abs_nonneg _)
              (by positivity)
        _ ≤ (10 / 9 : ℝ) * B * d := by nlinarith only [hd_nn, hB1]
    have hm_diff : |m - m'| ≤ (1 + (10 / 9 : ℝ) * B) * d := by
      have htri : |m - m'| ≤ |max (y 2) 1 - max (y' 2) 1| +
          |(5 / 18 : ℝ) * y 1 ^ 2 - (5 / 18 : ℝ) * y' 1 ^ 2| := by
        simpa [m, m', add_sub_add_comm] using abs_add_le (max (y 2) 1 - max (y' 2) 1) _
      linarith only [htri, (abs_max_sub_max_le (y 2) (y' 2) 1).trans (hd 2), hω_diff]
    have hmy1 : |y 1 * m - y' 1 * m'| ≤ (2 * B ^ 2 + B * (1 + (10 / 9 : ℝ) * B)) * d := by
      have h1 : |y 1 - y' 1| * |m| ≤ d * (2 * B ^ 2) :=
        mul_le_mul (hd 1) hm_le (abs_nonneg _) hd_nn
      have h2 : |y' 1| * |m - m'| ≤ B * ((1 + (10 / 9 : ℝ) * B) * d) :=
        mul_le_mul (hyB' 1) hm_diff (abs_nonneg _) (by positivity)
      exact (abs_mul_sub_mul_le (y 1) m (y' 1) m').trans (by linarith only [h1, h2])
    have hk0 : |obsAdaptivePinnedF y 0 - obsAdaptivePinnedF y' 0| ≤ 40 * B ^ 2 * d := by
      rw [obsAdaptivePinnedF_0, obsAdaptivePinnedF_0]
      have htr : |(y 0 + y 1 - (10 / 27 : ℝ) * m * y 1) -
            (y' 0 + y' 1 - (10 / 27 : ℝ) * m' * y' 1)| ≤
          |y 0 - y' 0| + |y 1 - y' 1| + (10 / 27 : ℝ) * |y 1 * m - y' 1 * m'| := by
        rw [show (y 0 + y 1 - (10 / 27 : ℝ) * m * y 1) -
              (y' 0 + y' 1 - (10 / 27 : ℝ) * m' * y' 1) =
            (y 0 - y' 0) + (y 1 - y' 1) - (10 / 27 : ℝ) * (y 1 * m - y' 1 * m') by ring]
        refine (abs_sub _ _).trans (add_le_add (abs_add_le _ _) ?_)
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10 / 27)]
      nlinarith only [htr, hd 0, hd 1, hmy1, hB1, hBB, hd_nn]
    have hk1 : |obsAdaptivePinnedF y 1 - obsAdaptivePinnedF y' 1| ≤ 40 * B ^ 2 * d := by
      rw [obsAdaptivePinnedF_1, obsAdaptivePinnedF_1]
      have htr : |(y 0 - (80 / 27 : ℝ) * m * y 1) -
            (y' 0 - (80 / 27 : ℝ) * m' * y' 1)| ≤
          |y 0 - y' 0| + (80 / 27 : ℝ) * |y 1 * m - y' 1 * m'| := by
        rw [show (y 0 - (80 / 27 : ℝ) * m * y 1) -
              (y' 0 - (80 / 27 : ℝ) * m' * y' 1) =
            (y 0 - y' 0) - (80 / 27 : ℝ) * (y 1 * m - y' 1 * m') by ring]
        refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 80 / 27)]
      nlinarith only [htr, hd 0, hmy1, hB1, hBB, hd_nn]
    have hk2 : |obsAdaptivePinnedF y 2 - obsAdaptivePinnedF y' 2| ≤ 40 * B ^ 2 * d := by
      rw [obsAdaptivePinnedF_2, obsAdaptivePinnedF_2]; nlinarith only [hω_diff, hB1, hBB, hd_nn]
    fin_cases k
    · exact hk0
    · exact hk1
    · exact hk2
  · intro c y hac hcb hya hy_ode s hs j
    have hy_cont : ContinuousOn y (Set.Icc a c) := fun τ hτ ↦ (hy_ode τ hτ).continuousWithinAt
    have hcoord : ∀ j : Fin 3, ∀ τ ∈ Set.Ioo a c,
        HasDerivAt (fun t ↦ y t j) (obsAdaptivePinnedF (y τ) j) τ := fun j τ hτ ↦
      (hasDerivAt_pi.mp ((hy_ode τ ⟨hτ.1.le, hτ.2.le⟩).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2))) j
    let u : ℝ → ℝ := fun τ ↦ (8 * y τ 0 - y τ 1) ^ 2 + y τ 1 ^ 2
    have hu_cont : ContinuousOn u (Set.Icc a c) :=
      (((continuousOn_const.mul ((continuous_apply 0).comp_continuousOn hy_cont)).sub
        ((continuous_apply 1).comp_continuousOn hy_cont)).pow 2).add
        (((continuous_apply 1).comp_continuousOn hy_cont).pow 2)
    have hu_bnd : ∀ τ ∈ Set.Icc a c, u τ ≤ M₀ := fun τ hτ ↦ by
      have hu_d : ∀ r ∈ Set.Ioo a c, HasDerivAt u
          (2 * (8 * y r 0 - y r 1) * (8 * obsAdaptivePinnedF (y r) 0 - obsAdaptivePinnedF (y r) 1) +
            2 * y r 1 * obsAdaptivePinnedF (y r) 1) r := fun r hr ↦ by
        simpa using ((((hcoord 0 r hr).const_mul 8).sub (hcoord 1 r hr)).fun_pow 2).fun_add
          ((hcoord 1 r hr).fun_pow 2)
      have hu_le : ∀ r ∈ Set.Ioo a c,
          2 * (8 * y r 0 - y r 1) * (8 * obsAdaptivePinnedF (y r) 0 - obsAdaptivePinnedF (y r) 1) +
            2 * y r 1 * obsAdaptivePinnedF (y r) 1 ≤ 11 * u r := fun r _ ↦ by
        rw [obsAdaptivePinnedF_0, obsAdaptivePinnedF_1]
        have hm0 : 0 ≤ max (y r 2) 1 + (5 / 18 : ℝ) * y r 1 ^ 2 :=
          add_nonneg (le_trans zero_le_one (le_max_right _ _)) (by positivity)
        have hdam : 0 ≤ (max (y r 2) 1 + (5 / 18 : ℝ) * y r 1 ^ 2) * y r 1 ^ 2 :=
          mul_nonneg hm0 (sq_nonneg _)
        dsimp only [u]
        nlinarith only [hdam, sq_nonneg ((8 * y r 0 - y r 1) - y r 1)]
      simpa [u, hya, hE₀, hM₀] using energy_bound_of_hasDerivAt_le hac hcb
        (by norm_num : (0 : ℝ) ≤ 11) hu_cont (by dsimp [u]; positivity) hu_d hu_le τ hτ
    have hu_s : (8 * y s 0 - y s 1) ^ 2 + y s 1 ^ 2 ≤ M₀ := hu_bnd s hs
    have hsw : |8 * y s 0 - y s 1| ≤ Real.sqrt M₀ := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg (y s 1),
        hu_s])
    have hs1 : |y s 1| ≤ Real.sqrt M₀ := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg (8 * y s 0 - y s 1), hu_s])
    have hs0 : |y s 0| ≤ Real.sqrt M₀ := by
      have h8 : 8 * |y s 0| ≤ |8 * y s 0 - y s 1| + |y s 1| := by
        rw [show (8 : ℝ) * |y s 0| = |8 * y s 0| by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]]
        simpa [sub_add_cancel] using abs_add_le (8 * y s 0 - y s 1) (y s 1)
      linarith [Real.sqrt_nonneg M₀]
    have hs2 := coord2_abs_le_of_hasDerivAt_bounds hac hcb hM₀_nn hya hy_cont (hcoord 2)
      (fun τ _ ↦ by rw [obsAdaptivePinnedF_2]; positivity)
      (fun τ hτ ↦ by
        have huτ := hu_bnd τ ⟨hτ.1.le, hτ.2.le⟩
        rw [obsAdaptivePinnedF_2]; dsimp only [u] at huτ
        nlinarith only [huτ, sq_nonneg (8 * y τ 0 - y τ 1)]) s hs
    have hle0 : |y s 0| ≤ R₀ := by
      linarith [hs0, hR₀, abs_nonneg (y₀ 2), mul_nonneg hM₀_nn (sub_nonneg.mpr hab.le)]
    have hle1 : |y s 1| ≤ R₀ := by
      linarith [hs1, hR₀, abs_nonneg (y₀ 2), mul_nonneg hM₀_nn (sub_nonneg.mpr hab.le)]
    have hle2 : |y s 2| ≤ R₀ := by
      linarith [hs2, hR₀, Real.sqrt_nonneg M₀]
    fin_cases j
    · exact hle0
    · exact hle1
    · exact hle2

private lemma exists_obsAdaptivePinned_on_Icc {a b : ℝ} (hab : a < b) (y₀ : Fin 3 → ℝ) :
    ∃ y : ℝ → Fin 3 → ℝ, y a = y₀ ∧
      ∀ s ∈ Set.Icc a b, HasDerivWithinAt y (obsAdaptivePinnedF (y s)) (Set.Icc a b) s :=
  obsAdaptivePinned_ode_box hab y₀ _ _ _ _ rfl rfl rfl rfl

/-- For ANY piecewise-constant switching signal on `adaptiveNets2`, there exists a global
`IsSwitchingAdaptiveObserverTrajectory` starting at `xhat i 0 - obsX0 0 = ![1, 0]` and
`γ i 0 = 1`. -/
theorem exists_switchingAdaptiveObserverTrajectory_obs
    [∀ G : DirectedCommNetwork (Fin 2), DecidablePred (isLeaderReachable G)]
    (t : ℕ → ℝ) (σ : ℝ → Bool) (htσ : IsPiecewiseConstantOn t σ) :
    ∃ (xhat : Fin 2 → ℝ → Fin 2 → ℝ) (γ : Fin 2 → ℝ → ℝ),
      IsSwitchingAdaptiveObserverTrajectory obsA obsC obsF ⟨adaptiveNets2, σ⟩
        obsP (observerGainMatrix obsP obsC obsK) t obsX0 xhat γ ∧
      (∀ i : Fin 2, xhat i 0 - obsX0 0 = ![1, 0] ∧ γ i 0 = 1) := by
  have ht : IsSwitchingPartition t := (isPiecewiseConstantOn_def t σ ▸ htσ).1
  have ht0 : t 0 = 0 := (isSwitchingPartition_def t ▸ ht).1
  have hmono : StrictMono t := (isSwitchingPartition_def t ▸ ht).2.1
  let step : Fin 2 → ℕ → (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ) := fun i k y₀ s ↦
    if i = (if σ (t k) then 1 else 0) then
      Classical.choose (exists_obsAdaptivePinned_on_Icc (hmono (Nat.lt_succ_self k)) y₀) s
    else
      let e := obsUnpinnedFlow ![y₀ 0, y₀ 1] (s - t k)
      ![e 0, e 1, y₀ 2]
  have hstep_init : ∀ i k y₀, step i k y₀ (t k) = y₀ := fun i k y₀ ↦ by
    by_cases hp : i = (if σ (t k) then 1 else 0)
    · simp only [step, hp, ↓reduceIte]
      exact (Classical.choose_spec
        (exists_obsAdaptivePinned_on_Icc (hmono (Nat.lt_succ_self k)) y₀)).1
    · simp only [step, hp, ↓reduceIte]
      ext j; fin_cases j <;> simp [obsUnpinnedFlow_zero]
  have hstep_ode : ∀ i k y₀ s, s ∈ Set.Icc (t k) (t (k + 1)) →
      HasDerivWithinAt (step i k y₀)
        (if i = (if σ (t k) then 1 else 0) then obsAdaptivePinnedF (step i k y₀ s)
          else ![step i k y₀ s 0 + step i k y₀ s 1, step i k y₀ s 0, 0])
        (Set.Icc (t k) (t (k + 1))) s := fun i k y₀ s hs ↦ by
    by_cases hp : i = (if σ (t k) then 1 else 0)
    · simp only [step, hp, ↓reduceIte]
      exact (Classical.choose_spec
        (exists_obsAdaptivePinned_on_Icc (hmono (Nat.lt_succ_self k)) y₀)).2 s hs
    · simp only [step, hp, ↓reduceIte]
      have hu := ((hasDerivAt_obsUnpinnedFlow ![y₀ 0, y₀ 1] (s - t k)).scomp s
        ((hasDerivAt_id' s).sub_const (t k))).hasDerivWithinAt (s := Set.Icc (t k) (t (k + 1)))
      rw [hasDerivWithinAt_pi]; intro j; fin_cases j <;> dsimp only
      · simpa using (hasDerivWithinAt_pi.mp hu) 0
      · simpa using (hasDerivWithinAt_pi.mp hu) 1
      · exact hasDerivWithinAt_const s _ (y₀ 2)
  let y : Fin 2 → ℝ → Fin 3 → ℝ := fun i ↦ gluedTraj ht ![1, 0, 1] (step i)
  let xhat : Fin 2 → ℝ → Fin 2 → ℝ := fun i s ↦ ![y i s 0 + obsX0 s 0, y i s 1 + obsX0 s 1]
  let γ : Fin 2 → ℝ → ℝ := fun i s ↦ y i s 2
  have hy_cont : ∀ i : Fin 2, ContinuousOn (y i) (Set.Ici 0) := fun i ↦
    continuousOn_gluedTraj ht ![1, 0, 1] (step i) (hstep_init i)
      (fun k y₀ s hs ↦ (hstep_ode i k y₀ s hs).continuousWithinAt)
  have hseg_ode : ∀ (i : Fin 2) (k : ℕ) (r : ℝ), r ∈ Set.Ioo (t k) (t (k + 1)) →
      HasDerivWithinAt (gluedSeg t ![1, 0, 1] (step i) k)
        (if i = (if σ (t k) then 1 else 0) then
          obsAdaptivePinnedF (gluedSeg t ![1, 0, 1] (step i) k r)
        else ![gluedSeg t ![1, 0, 1] (step i) k r 0 +
          gluedSeg t ![1, 0, 1] (step i) k r 1,
          gluedSeg t ![1, 0, 1] (step i) k r 0, 0])
        (Set.Icc (t k) (t (k + 1))) r := fun i k r hr ↦ by
    have hfun : gluedSeg t ![1, 0, 1] (step i) k =
        step i k (gluedSeg t ![1, 0, 1] (step i) k (t k)) :=
      funext fun s ↦ gluedSeg_eq_step ![1, 0, 1] (step i) (hstep_init i) k s
    rw [hfun]
    exact hstep_ode i k _ r ⟨hr.1.le, hr.2.le⟩
  have hγ_ge_one : ∀ i : Fin 2, ∀ s : ℝ, 0 ≤ s → 1 ≤ γ i s := fun i ↦
    nonneg_ge_one_of_piecewise_hasDerivAt_nonneg ht
      ((continuous_apply 2).comp_continuousOn (hy_cont i))
      (by dsimp only [γ, y]; rw [gluedTraj_zero ht ![1, 0, 1] (step i) (hstep_init i)]; norm_num)
      fun k ↦
      ⟨fun r ↦ if i = (if σ (t k) then 1 else 0) then
        obsAdaptivePinnedF (gluedSeg t ![1, 0, 1] (step i) k r) 2 else 0, fun r hr ↦ by
        have hd := (hasDerivAt_pi.mp (hasDerivAt_gluedTraj_of_Ioo ht ![1, 0, 1] (step i)
          (hstep_init i) hr (hseg_ode i k r hr))) 2
        by_cases hp : i = (if σ (t k) then 1 else 0)
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp h)] at hd
          dsimp only; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp h)]
          refine ⟨hd, ?_⟩
          rw [obsAdaptivePinnedF_2]; positivity
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp)] at hd
          dsimp only; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp)]
          exact ⟨hd, le_rfl⟩⟩
  refine ⟨xhat, γ, ?_, fun i ↦ ?_⟩
  · rw [isSwitchingAdaptiveObserverTrajectory_def]
    refine ⟨htσ, fun τ _ ↦ (hasDerivAt_obsX0 τ).continuousAt.continuousWithinAt, fun i ↦ ?_,
      fun i ↦ (continuous_apply 2).comp_continuousOn (hy_cont i), fun k ↦ ?_⟩
    · have hx0c : ContinuousOn obsX0 (Set.Ici 0) :=
        fun τ _ ↦ (hasDerivAt_obsX0 τ).continuousAt.continuousWithinAt
      rw [continuousOn_pi]; intro j; fin_cases j <;> dsimp only
      · exact ((continuous_apply 0).comp_continuousOn (hy_cont i)).add
          ((continuous_apply 0).comp_continuousOn hx0c)
      · exact ((continuous_apply 1).comp_continuousOn (hy_cont i)).add
          ((continuous_apply 1).comp_continuousOn hx0c)
    · rw [isAdaptiveObserverTrajectoryOn_def]; intro s' hs'
      refine ⟨hasDerivAt_obsX0 s', fun i ↦ ?_⟩
      have hs_nn : 0 ≤ s' := (ht0 ▸ hmono.monotone (Nat.zero_le k)).trans hs'.1.le
      have hder := hasDerivAt_gluedTraj_of_Ioo ht ![1, 0, 1] (step i) (hstep_init i) hs'
        (hseg_ode i k s' hs')
      rw [← gluedTraj_eq_on_Icc ht ![1, 0, 1] (step i) (hstep_init i) k
        ⟨hs'.1.le, hs'.2.le⟩] at hder
      have hd := hasDerivAt_pi.mp hder
      have hx_der := hasDerivAt_pi.mp (hasDerivAt_obsX0 s')
      have hsub : obsX0 s' - xhat i s' = ![-y i s' 0, -y i s' 1] := by
        ext j; fin_cases j <;> simp [xhat, obsX0_apply]
      dsimp only
      rw [SwitchingNetwork.activeGraph_def, observerInnovation_adaptiveNets2, hsub]
      rcases eq_or_ne i (if σ (t k) then 1 else 0) with rfl | hpi
      · have hω : weightedQuadNorm obsP
            (obsC *ᵥ ![-y (if σ (t k) then 1 else 0) s' 0,
              -y (if σ (t k) then 1 else 0) s' 1]) =
            (5 / 18 : ℝ) * y (if σ (t k) then 1 else 0) s' 1 ^ 2 := by
          simp [weightedQuadNorm_def, obsP, obsC, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
        have hmax : max (y (if σ (t k) then 1 else 0) s' 2) 1 =
            γ (if σ (t k) then 1 else 0) s' :=
          max_eq_left (hγ_ge_one (if σ (t k) then 1 else 0) s' hs_nn)
        simp only [↓reduceIte] at hd ⊢
        rw [hω]
        refine ⟨(hd 2).congr_deriv (by rw [obsAdaptivePinnedF_2]), ?_⟩
        rw [hasDerivAt_pi]; intro j; fin_cases j <;> dsimp only
        · refine ((hd 0).add (hx_der 0)).congr_deriv ?_
          rw [obsAdaptivePinnedF_0, observerGainMatrix_obs, hmax]
          simp [xhat, obsA, obsC, obsF_apply, dotProduct, Matrix.vecHead, Matrix.vecTail, γ, y]
          ring
        · refine ((hd 1).add (hx_der 1)).congr_deriv ?_
          rw [obsAdaptivePinnedF_1, observerGainMatrix_obs, hmax]
          simp [xhat, obsA, obsC, obsF_apply, dotProduct, Matrix.vecHead, Matrix.vecTail, γ, y]
          ring
      · simp only [hpi, ↓reduceIte] at hd ⊢
        simp only [weightedQuadNorm_def, zero_dotProduct]
        refine ⟨hd 2, ?_⟩
        rw [hasDerivAt_pi]; intro j; fin_cases j <;> dsimp only
        · refine ((hd 0).add (hx_der 0)).congr_deriv ?_
          simp [xhat, obsA, obsF_apply, Matrix.vecHead, Matrix.vecTail, y]; ring
        · refine ((hd 1).add (hx_der 1)).congr_deriv ?_
          simp [xhat, obsA, obsF_apply, Matrix.vecHead, Matrix.vecTail, y]
  · change xhat i 0 - obsX0 0 = ![1, 0] ∧ y i 0 2 = 1
    have hy0 : y i 0 = ![1, 0, 1] := gluedTraj_zero ht ![1, 0, 1] (step i) (hstep_init i)
    refine ⟨?_, by simp [hy0]⟩
    ext j; fin_cases j <;> simp [xhat, hy0]

/-! ### 4. Main Disproofs of Corollary 2 (`\label{c2}`) -/

/-- Disproof of Corollary 2 (`\label{c2}`) for the **fixed-gain distributed observer**
(`\label{do21}`–`\label{do22}`) under BOTH Assumption 1 (`SatisfiesAssumption1`) and jointly
connected switching topologies (`IsJointlyConnectedWithDirectedPath`), for ANY lower bound
`κ_min : ℝ` on the coupling gains `κ i`. -/
theorem refute_cor2_fixed_observer
    [∀ G : DirectedCommNetwork (Fin 2), DecidablePred (isLeaderReachable G)] :
    ∃ (prob : Measure (ℕ → ℝ)) (nets : Bool → DirectedCommNetwork (Fin 2)) (lam mu : ℝ)
      (σ : (ℕ → ℝ) → ℝ → Bool) (part : (ℕ → ℝ) → ℕ → ℝ)
      (tPer : ℕ → ℝ) (σPer : ℝ → Bool)
      (A C : Matrix (Fin 2) (Fin 2) ℝ) (f : (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (ρ κstar : ℝ) (K P : Matrix (Fin 2) (Fin 2) ℝ) (x₀ : ℝ → Fin 2 → ℝ),
      SatisfiesAssumption1 prob nets lam mu σ part ∧
      IsJointlyConnectedWithDirectedPath nets tPer σPer ∧
      IsElementwiseLipschitz f ρ ∧
      Aᵀ.IsControllable Cᵀ ∧
      IsObserverHurwitzRiccatiPair A C κstar K P ∧
      IsUnboundedOnNonneg x₀ ∧
      (∀ κ : Fin 2 → ℝ, (∀ i, 0 ≤ κ i) →
        (∀ᵐ ω ∂prob, ∃ xhat : Fin 2 → ℝ → Fin 2 → ℝ,
          (∀ i, xhat i 0 - x₀ 0 = ![1, 0]) ∧
          IsSwitchingObserverTrajectory A C f ⟨nets, σ ω⟩ κ
            (observerGainMatrix P C K) (part ω) x₀ xhat ∧
          ¬ IsSynchronized x₀ xhat) ∧
        (∃ xhat : Fin 2 → ℝ → Fin 2 → ℝ,
          (∀ i, xhat i 0 - x₀ 0 = ![1, 0]) ∧
          IsSwitchingObserverTrajectory A C f ⟨nets, σPer⟩ κ
            (observerGainMatrix P C K) tPer x₀ xhat ∧
          ¬ IsSynchronized x₀ xhat) ∧
        (∀ (t : ℕ → ℝ) (σ0 : ℝ → Bool) (xhat : Fin 2 → ℝ → Fin 2 → ℝ),
          IsSwitchingObserverTrajectory A C f ⟨nets, σ0⟩ κ
            (observerGainMatrix P C K) t x₀ xhat →
          (∀ i, xhat i 0 - x₀ 0 = ![1, 0]) →
          ¬ IsSynchronized x₀ xhat)) := by
  refine ⟨adaptiveProb, adaptiveNets2, 1, 1, adaptiveSigma, adaptivePart,
    adaptivePartPeriodic, adaptiveSigmaPeriodic, obsA, obsC, obsF, 2, 1, obsK, obsP, obsX0,
    satisfiesAssumption1_adaptive, isJointlyConnectedWithDirectedPath_adaptivePeriodic,
    isElementwiseLipschitz_obsF, isObservable_obsC_obsA, isObserverHurwitzRiccatiPair_obs,
    isUnboundedOnNonneg_obsX0, ?_⟩
  intro κ hκ
  have huniv : ∀ (t : ℕ → ℝ) (σ0 : ℝ → Bool) (xhat : Fin 2 → ℝ → Fin 2 → ℝ),
      IsSwitchingObserverTrajectory obsA obsC obsF ⟨adaptiveNets2, σ0⟩ κ
        (observerGainMatrix obsP obsC obsK) t obsX0 xhat →
      (∀ i, xhat i 0 - obsX0 0 = ![1, 0]) →
      ¬ IsSynchronized obsX0 xhat := by
    intro t σ0 xhat htraj hinit
    rw [isSwitchingObserverTrajectory_def] at htraj
    obtain ⟨htσ, _, hxhat_c, hode⟩ := htraj
    simp_rw [isDistributedObserverTrajectoryOn_def] at hode
    have hlb := observer_barrier_exp_lower_bound t σ0 xhat (fun i _ ↦ κ i) htσ hxhat_c
      (fun i _ _ _ ↦ hκ i) (fun k s hs i ↦ by
        have hd := (hode k s hs).2 i
        rwa [SwitchingNetwork.activeGraph_def] at hd) hinit
    exact not_isSynchronized_of_observer_barrier ⟨0, fun s hs ↦ (hlb 0 s hs).2⟩
  refine ⟨?_, ?_, huniv⟩
  · have hpc := ((satisfiesAssumption1_def _ _ _ _ _ _).mp satisfiesAssumption1_adaptive).2.2.2.2.1
    filter_upwards [hpc] with ω hω
    obtain ⟨xhat, hinit, htraj⟩ :=
      exists_switchingObserverTrajectory_obs (adaptivePart ω) (adaptiveSigma ω) κ hω
    exact ⟨xhat, hinit, htraj, huniv (adaptivePart ω) (adaptiveSigma ω) xhat htraj hinit⟩
  · obtain ⟨xhat, hinit, htraj⟩ := exists_switchingObserverTrajectory_obs
      adaptivePartPeriodic adaptiveSigmaPeriodic κ isPiecewiseConstantOn_adaptivePeriodic
    exact ⟨xhat, hinit, htraj,
      huniv adaptivePartPeriodic adaptiveSigmaPeriodic xhat htraj hinit⟩

/-- Disproof of Corollary 2 (`\label{c2}`) for the **adaptive distributed observer**
(`\label{do31}`–`\label{do32}`) under BOTH Assumption 1 (`SatisfiesAssumption1`) and jointly
connected switching topologies (`IsJointlyConnectedWithDirectedPath`), including non-vacuous
global trajectory existence. -/
theorem refute_cor2_adaptive_observer
    [∀ G : DirectedCommNetwork (Fin 2), DecidablePred (isLeaderReachable G)] :
    ∃ (prob : Measure (ℕ → ℝ)) (nets : Bool → DirectedCommNetwork (Fin 2)) (lam mu : ℝ)
      (σ : (ℕ → ℝ) → ℝ → Bool) (part : (ℕ → ℝ) → ℕ → ℝ)
      (tPer : ℕ → ℝ) (σPer : ℝ → Bool)
      (A C : Matrix (Fin 2) (Fin 2) ℝ) (f : (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (ρ κstar : ℝ) (K P : Matrix (Fin 2) (Fin 2) ℝ) (x₀ : ℝ → Fin 2 → ℝ),
      SatisfiesAssumption1 prob nets lam mu σ part ∧
      IsJointlyConnectedWithDirectedPath nets tPer σPer ∧
      IsElementwiseLipschitz f ρ ∧
      Aᵀ.IsControllable Cᵀ ∧
      IsObserverHurwitzRiccatiPair A C κstar K P ∧
      IsUnboundedOnNonneg x₀ ∧
      (∀ᵐ ω ∂prob, ∃ (xhat : Fin 2 → ℝ → Fin 2 → ℝ) (γ : Fin 2 → ℝ → ℝ),
        (∀ i, xhat i 0 - x₀ 0 = ![1, 0] ∧ γ i 0 = 1) ∧
        IsSwitchingAdaptiveObserverTrajectory A C f ⟨nets, σ ω⟩ P
          (observerGainMatrix P C K) (part ω) x₀ xhat γ ∧
        ¬ IsSynchronized x₀ xhat) ∧
      (∃ (xhat : Fin 2 → ℝ → Fin 2 → ℝ) (γ : Fin 2 → ℝ → ℝ),
        (∀ i, xhat i 0 - x₀ 0 = ![1, 0] ∧ γ i 0 = 1) ∧
        IsSwitchingAdaptiveObserverTrajectory A C f ⟨nets, σPer⟩ P
          (observerGainMatrix P C K) tPer x₀ xhat γ ∧
        ¬ IsSynchronized x₀ xhat) ∧
      (∀ (t : ℕ → ℝ) (σ0 : ℝ → Bool)
        (xhat : Fin 2 → ℝ → Fin 2 → ℝ) (γ : Fin 2 → ℝ → ℝ),
        IsSwitchingAdaptiveObserverTrajectory A C f ⟨nets, σ0⟩ P
          (observerGainMatrix P C K) t x₀ xhat γ →
        (∀ i, xhat i 0 - x₀ 0 = ![1, 0] ∧ 1 ≤ γ i 0) →
        (∀ i s, 0 ≤ s →
          8 * Real.exp ((7 / 8 : ℝ) * s) ≤ 8 * (xhat i s - x₀ s) 0 - (xhat i s - x₀ s) 1) ∧
        ¬ IsSynchronized x₀ xhat) := by
  refine ⟨adaptiveProb, adaptiveNets2, 1, 1, adaptiveSigma, adaptivePart,
    adaptivePartPeriodic, adaptiveSigmaPeriodic, obsA, obsC, obsF, 2, 1, obsK, obsP, obsX0,
    satisfiesAssumption1_adaptive, isJointlyConnectedWithDirectedPath_adaptivePeriodic,
    isElementwiseLipschitz_obsF, isObservable_obsC_obsA, isObserverHurwitzRiccatiPair_obs,
    isUnboundedOnNonneg_obsX0, ?_⟩
  have huniv : ∀ (t : ℕ → ℝ) (σ0 : ℝ → Bool)
      (xhat : Fin 2 → ℝ → Fin 2 → ℝ) (γ : Fin 2 → ℝ → ℝ),
      IsSwitchingAdaptiveObserverTrajectory obsA obsC obsF ⟨adaptiveNets2, σ0⟩ obsP
        (observerGainMatrix obsP obsC obsK) t obsX0 xhat γ →
      (∀ i, xhat i 0 - obsX0 0 = ![1, 0] ∧ 1 ≤ γ i 0) →
      (∀ i s, 0 ≤ s →
        8 * Real.exp ((7 / 8 : ℝ) * s) ≤ 8 * (xhat i s - obsX0 s) 0 - (xhat i s - obsX0 s) 1) ∧
      ¬ IsSynchronized obsX0 xhat := by
    intro t σ0 xhat γ htraj hinit
    rw [isSwitchingAdaptiveObserverTrajectory_def] at htraj
    obtain ⟨htσ, _, hxhat_c, hγ_c, hode⟩ := htraj
    simp_rw [isAdaptiveObserverTrajectoryOn_def] at hode
    have ht : IsSwitchingPartition t := (isPiecewiseConstantOn_def t σ0 ▸ htσ).1
    have ht0 : t 0 = 0 := (isSwitchingPartition_def t ▸ ht).1
    have hmono : StrictMono t := (isSwitchingPartition_def t ▸ ht).2.1
    have hγ_ge1 : ∀ (i : Fin 2) (s : ℝ), 0 ≤ s → 1 ≤ γ i s := fun i ↦
      nonneg_ge_one_of_piecewise_hasDerivAt_nonneg ht (hγ_c i) (hinit i).2 fun k ↦
        ⟨fun r ↦ weightedQuadNorm obsP (observerInnovation (adaptiveNets2 (σ0 (t k)))
          obsC (obsX0 r) (fun j ↦ xhat j r) i), fun r hr ↦
          ⟨by
            have hg := ((hode k r hr).2 i).1
            rwa [SwitchingNetwork.activeGraph_def] at hg,
            weightedQuadNorm_nonneg obsP_posDef _⟩⟩
    have hlb := observer_barrier_exp_lower_bound t σ0 xhat
      (fun i s ↦ γ i s + weightedQuadNorm obsP (observerInnovation (adaptiveNets2 (σ0 s))
        obsC (obsX0 s) (fun j ↦ xhat j s) i))
      htσ hxhat_c
      (fun i k s hs ↦ by
        have hs0 : 0 ≤ s := (ht0 ▸ hmono.monotone (Nat.zero_le k)).trans hs.1.le
        linarith [hγ_ge1 i s hs0, weightedQuadNorm_nonneg obsP_posDef
          (observerInnovation (adaptiveNets2 (σ0 s)) obsC (obsX0 s) (fun j ↦ xhat j s) i)])
      (fun k s hs i ↦ by
        have hconst := (isPiecewiseConstantOn_def t σ0 ▸ htσ).2 k s ⟨hs.1.le, hs.2⟩
        have hd := ((hode k s hs).2 i).2
        rw [SwitchingNetwork.activeGraph_def] at hd
        rw [hconst]
        exact hd)
      (fun i ↦ (hinit i).1)
    exact ⟨fun i s hs ↦ (hlb i s hs).2,
      not_isSynchronized_of_observer_barrier ⟨0, fun s hs ↦ (hlb 0 s hs).2⟩⟩
  refine ⟨?_, ?_, huniv⟩
  · have hpc := ((satisfiesAssumption1_def _ _ _ _ _ _).mp satisfiesAssumption1_adaptive).2.2.2.2.1
    filter_upwards [hpc] with ω hω
    obtain ⟨xhat, γ, htraj, hinit⟩ :=
      exists_switchingAdaptiveObserverTrajectory_obs (adaptivePart ω) (adaptiveSigma ω) hω
    exact ⟨xhat, γ, hinit, htraj, (huniv (adaptivePart ω) (adaptiveSigma ω) xhat γ htraj
      (fun i ↦ ⟨(hinit i).1, (hinit i).2.ge⟩)).2⟩
  · obtain ⟨xhat, γ, htraj, hinit⟩ := exists_switchingAdaptiveObserverTrajectory_obs
      adaptivePartPeriodic adaptiveSigmaPeriodic isPiecewiseConstantOn_adaptivePeriodic
    exact ⟨xhat, γ, hinit, htraj, (huniv adaptivePartPeriodic adaptiveSigmaPeriodic xhat γ htraj
      (fun i ↦ ⟨(hinit i).1, (hinit i).2.ge⟩)).2⟩

end

end

end Papers.arxiv_2604_23203
