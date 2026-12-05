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
public import Mathlib.Probability.ProductMeasure
import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Disproofs of Fixed-Gain Switching Synchronization (Theorems 1–2)

Formalizes the common counterexample (`n = 2`, `m = 1`, `ρ = 2`, `κ_* = 2`), non-vacuity and
standard-Lean-axioms disproofs of Theorems 1–2 (`\label{thm2}`, `\label{rela}`, `\label{thm3}`),
`not_diagonal_symMat_of_offDiag_ne_zero`, an `IsProbabilityMeasure` witness for Assumption 1
(`\label{assum-n}`), and the sound Step 1 growth bound `unreachable_quad_growth_bound`.
-/

namespace Papers.arxiv_2604_23203
open Filter Matrix MeasureTheory ProbabilityTheory BigOperators
public section
noncomputable section

/-! ### 1. Spectral, Quadratic-Form, and Edgeless-Graph Helpers -/

private lemma dotProduct_symMat_mulVec {n : Type*} [Fintype n] (M : Matrix n n ℝ) (x : n → ℝ) :
    x ⬝ᵥ (symMat M *ᵥ x) = 2 * (x ⬝ᵥ (M *ᵥ x)) := by
  rw [symMat_def, Matrix.add_mulVec, dotProduct_add, two_mul]; congr 1
  rw [Matrix.mulVec_transpose, dotProduct_comm, Matrix.dotProduct_mulVec]

private lemma dotProduct_mulVec_le_maxEigenvalueSym {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (x : ι → ℝ) :
    x ⬝ᵥ (M *ᵥ x) ≤ maxEigenvalueSym hM * (x ⬝ᵥ x) := by
  let U : Matrix ι ι ℝ := hM.eigenvectorUnitary; let y : ι → ℝ := Uᵀ *ᵥ x
  have hU : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hspec : M = U * Matrix.diagonal hM.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hM.spectral_theorem
  have hy : y ⬝ᵥ y = x ⬝ᵥ x := calc
    y ⬝ᵥ y = (x ᵥ* U) ⬝ᵥ (Uᵀ *ᵥ x) := by simp [y, Matrix.mulVec_transpose]
    _ = x ⬝ᵥ ((U * Uᵀ) *ᵥ x) := by rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    _ = x ⬝ᵥ x := by rw [hU, Matrix.one_mulVec]
  have hquad : x ⬝ᵥ (M *ᵥ x) = ∑ i : ι, hM.eigenvalues i * (y i * y i) := calc
    x ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ ((U * Matrix.diagonal hM.eigenvalues * Uᵀ) *ᵥ x) := by
          conv_lhs => rw [hspec]
    _ = x ⬝ᵥ (U *ᵥ (Matrix.diagonal hM.eigenvalues *ᵥ y)) := by
          simp only [y, Matrix.mul_assoc, Matrix.mulVec_mulVec]
    _ = (x ᵥ* U) ⬝ᵥ (Matrix.diagonal hM.eigenvalues *ᵥ y) := Matrix.dotProduct_mulVec x U _
    _ = ∑ i : ι, hM.eigenvalues i * (y i * y i) := by
          simp [y, Matrix.mulVec_transpose, dotProduct, Matrix.mulVec_diagonal, mul_left_comm]
  rw [hquad, ← hy, dotProduct, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (mul_self_nonneg (y i))
  rw [maxEigenvalueSym_def, Matrix.IsHermitian.eigenvalues]
  exact hM.eigenvalues₀_antitone (Fin.zero_le _)

private lemma le_maxEigenvalueSym_of_rayleigh {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {v : ι → ℝ} (hv : 0 < v ⬝ᵥ v)
    {c : ℝ} (hc : c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v)) : c ≤ maxEigenvalueSym hM :=
  le_of_mul_le_mul_right (hc.trans (dotProduct_mulVec_le_maxEigenvalueSym hM v)) hv

private lemma eigenvectorBasis_dotProduct_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (j : ι) :
    (⇑(hM.eigenvectorBasis j) : ι → ℝ) ⬝ᵥ ⇑(hM.eigenvectorBasis j) = 1 := by
  have hin : inner ℝ (hM.eigenvectorBasis j) (hM.eigenvectorBasis j) = 1 := by
    rw [real_inner_self_eq_norm_sq, hM.eigenvectorBasis.orthonormal.1 j, one_pow]
  rw [← hin, EuclideanSpace.inner_eq_star_dotProduct]; simp [star_trivial]

private lemma maxEigenvalueSym_le_of_forall {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {c : ℝ}
    (hc : ∀ x : ι → ℝ, x ⬝ᵥ (M *ᵥ x) ≤ c * (x ⬝ᵥ x)) : maxEigenvalueSym hM ≤ c := by
  let j := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) ⟨0, Fintype.card_pos⟩
  have h1 : hM.eigenvalues j = maxEigenvalueSym hM := by
    rw [maxEigenvalueSym_def, Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply]
  have heig : maxEigenvalueSym hM =
      (⇑(hM.eigenvectorBasis j) : ι → ℝ) ⬝ᵥ (M *ᵥ ⇑(hM.eigenvectorBasis j)) := by
    simpa [star_trivial] using h1.symm.trans (hM.eigenvalues_eq j)
  rw [heig]; simpa [eigenvectorBasis_dotProduct_self hM j] using hc ⇑(hM.eigenvectorBasis j)

private lemma singularValues_eq_one_of_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {M : Matrix ι ι ℝ} (h1 : M = 1) :
    maxSingularValue M = 1 ∧ minSingularValue M = 1 := by
  subst h1; have hH := isHermitian_transpose_mul_self (1 : Matrix ι ι ℝ)
  have heig : ∀ k, hH.eigenvalues₀ k = 1 := fun k ↦ by
    let j := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) k
    have h0 : hH.eigenvalues₀ k = hH.eigenvalues j := by
      rw [Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply]
    refine h0.trans ?_
    calc hH.eigenvalues j
        = (⇑(hH.eigenvectorBasis j) : ι → ℝ) ⬝ᵥ
            (((1 : Matrix ι ι ℝ)ᵀ * 1) *ᵥ ⇑(hH.eigenvectorBasis j)) := by
          simpa [star_trivial] using hH.eigenvalues_eq j
      _ = 1 := by
          simpa [Matrix.transpose_one, Matrix.one_mul, Matrix.one_mulVec] using
            eigenvectorBasis_dotProduct_self hH j
  rw [maxSingularValue_def, maxEigenvalueSym_def, minSingularValue_def, minEigenvalueSym_def,
    heig ⟨0, Fintype.card_pos⟩,
    heig ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos one_pos⟩, Real.sqrt_one]
  exact ⟨rfl, rfl⟩

private lemma augmentedReachableLaplacian_eq_one_of_edgeless {V : Type*} [Fintype V]
    [DecidableEq V] (G : DirectedCommNetwork V) [DecidablePred (isLeaderReachable G)]
    (hadj : ∀ i j : V, G.adj i j = false) : augmentedReachableLaplacian G = 1 := by
  rw [augmentedReachableLaplacian_def, DirectedCommNetwork.augmentedLaplacian_def,
    DirectedCommNetwork.laplacianMatrix_def, DirectedCommNetwork.pinningMatrix_def]
  have hsub : ∀ a b : ReachableNode G, (reachableSubnetwork G).adj a b = false := fun a b ↦ by
    rw [reachableSubnetwork_adj, transformNetwork_adj, hadj]; rfl
  have hdeg : ∀ a : ReachableNode G, (reachableSubnetwork G).inDegree a = 0 := fun a ↦ by
    rw [DirectedCommNetwork.inDegree_def]
    exact Finset.sum_eq_zero fun b _ ↦ by rw [DirectedCommNetwork.adjMatrix_apply, hsub]; rfl
  have hpin : ∀ a : ReachableNode G, G.pinning a.1 = true := fun a ↦ by
    rcases (isLeaderReachable_iff G a.1).mp a.2 with ⟨k, hk, hp⟩
    rw [hasDirectedPath_def] at hp
    rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨_, hb, _⟩
    · exact hk
    · simp [hadj] at hb
  ext u v; by_cases huv : u = v
  · subst huv; simp [hdeg, hpin, DirectedCommNetwork.adjMatrix_apply, hsub]
  · simp [huv, DirectedCommNetwork.adjMatrix_apply, hsub]

/-! ### 2. Common Counterexample System (`n = 2, m = 1, ρ = 2, κ_* = 2`) -/

/-- Counterexample state matrix $A = \begin{bmatrix} 0 & 1 \\ 0 & 0 \end{bmatrix}$. -/
def ceA : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
/-- Counterexample input matrix $B = \begin{bmatrix} 0 \\ 1 \end{bmatrix}$. -/
def ceB : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
/-- Counterexample nonlinearity $f(x) = (2 x_0, 0)^T$. -/
def ceF : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ ![2 * x 0, 0]
/-- Counterexample feedback gain $K = \begin{bmatrix} 1/2 & 1 \end{bmatrix}$. -/
def ceK : Matrix (Fin 1) (Fin 2) ℝ := !![1 / 2, 1]
/-- Counterexample Lyapunov matrix $P = \begin{bmatrix} 3 & 1 \\ 1 & 1 \end{bmatrix}$. -/
def ceP : Matrix (Fin 2) (Fin 2) ℝ := !![3, 1; 1, 1]
/-- Counterexample unbounded leader trajectory $x_0(t) = (e^{2t}, 0)^T$. -/
def ceX0 : ℝ → Fin 2 → ℝ := fun t ↦ ![Real.exp (2 * t), 0]
/-- Coordinate evaluation of `ceF`. -/
@[simp] theorem ceF_apply (x : Fin 2 → ℝ) : ceF x = ![2 * x 0, 0] := by rfl
/-- Coordinate evaluation of `ceX0`. -/
@[simp] theorem ceX0_apply (t : ℝ) : ceX0 t = ![Real.exp (2 * t), 0] := by rfl

/-- `ceF` is elementwise Lipschitz with constant $\rho = 2$. -/
theorem isElementwiseLipschitz_ceF : IsElementwiseLipschitz ceF 2 := by
  rw [isElementwiseLipschitz_def]; refine ⟨by norm_num, fun x y k ↦ ?_⟩; fin_cases k
  · change |ceF x 0 - ceF y 0| ≤ 2 * euclidNorm (x - y)
    rw [show |ceF x 0 - ceF y 0| = 2 * |(x - y) 0| by
      simp only [ceF_apply, Matrix.cons_val_zero, Pi.sub_apply]
      rw [← mul_sub, abs_mul, abs_of_pos (by norm_num)]]
    exact mul_le_mul_of_nonneg_left (abs_apply_le_euclidNorm _ 0) (by norm_num)
  · change |ceF x 1 - ceF y 1| ≤ 2 * euclidNorm (x - y)
    simp only [ceF_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_self, abs_zero]
    exact mul_nonneg (by norm_num) (euclidNorm_nonneg _)

/-- `(ceA, ceB)` is controllable. -/
theorem isControllable_ceA_ceB : ceA.IsControllable ceB := by
  rw [Matrix.isControllable_iff_forall_exists_control_zero]; intro x
  refine ⟨2, fun k ↦ if k = 0 then ![x 0] else ![x 1], ?_⟩; ext i; fin_cases i <;>
    simp [Matrix.controlTrajectory_succ, Matrix.controlTrajectory_zero, ceA, ceB, dotProduct]

/-- `ceP` is symmetric (`IsHermitian`). -/
theorem ceP_isHermitian : ceP.IsHermitian := by
  change cePᵀ = ceP; ext i j; fin_cases i <;> fin_cases j <;> simp [ceP]

/-- `ceP` is positive definite. -/
theorem ceP_posDef : ceP.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨ceP_isHermitian, fun x hx ↦ ?_⟩
  rw [show star x ⬝ᵥ (ceP *ᵥ x) = 2 * x 0 ^ 2 + (x 0 + x 1) ^ 2 by
    simp [star_trivial, dotProduct, Matrix.mulVec, ceP]; ring]
  refine lt_of_le_of_ne (by positivity) fun hzero ↦ hx ?_
  have hx0 : x 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 0 + x 1)])
  have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0)]
  ext i; fin_cases i <;> simp [hx0, hx1]

/-- `(ceA, ceB, 2, ceK, ceP)` is a Hurwitz–Riccati pair. -/
theorem isHurwitzRiccatiPair_ce : IsHurwitzRiccatiPair ceA ceB 2 ceK ceP := by
  rw [isHurwitzRiccatiPair_def]
  have hM : ceA - (2 : ℝ) • (ceB * ceK) = !![0, 1; -1, -2] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [ceA, ceB, ceK, Matrix.mul_apply]
  refine ⟨by norm_num, ?_, ceP_posDef, ?_⟩
  · rw [hM, Matrix.isHurwitzStable_fin_two_iff, Matrix.trace_fin_two, Matrix.det_fin_two]; norm_num
  · rw [hM]; ext i j; fin_cases i <;> fin_cases j <;> norm_num [symMat_apply, ceP, Matrix.mul_apply]

/-- Closed-form evaluation of `feedbackGainMatrix ceB ceK ceP`. -/
theorem feedbackGainMatrix_ce : feedbackGainMatrix ceB ceK ceP = !![5 / 4, 5 / 4] := by
  rw [feedbackGainMatrix_def]; ext i j; fin_cases i; fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.transpose_apply,
      ceB, ceK, ceP, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] <;> norm_num

/-- Derivative of `ceX0`. -/
theorem hasDerivAt_ceX0 (t : ℝ) : HasDerivAt ceX0 (ceA *ᵥ ceX0 t + ceF (ceX0 t)) t := by
  have h0 : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * s)) (2 * Real.exp (2 * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul 2).exp
  have hpi : HasDerivAt (fun s : ℝ ↦ ![Real.exp (2 * s), 0]) ![2 * Real.exp (2 * t), 0] t := by
    rw [hasDerivAt_pi]; intro i; fin_cases i <;> [simpa using h0; simpa using hasDerivAt_const t 0]
  refine hpi.congr_deriv ?_; ext i; fin_cases i <;> simp [ceA, ceF_apply, ceX0_apply]

/-- `ceX0` is unbounded on $[0, \infty)$. -/
theorem isUnboundedOnNonneg_ceX0 : IsUnboundedOnNonneg ceX0 := by
  rw [isUnboundedOnNonneg_def]; intro M; refine ⟨max 0 M, le_max_left _ _, ?_⟩
  rw [euclidNorm_def, show ceX0 (max 0 M) ⬝ᵥ ceX0 (max 0 M) = Real.exp (2 * max 0 M) ^ 2 by
    simp [ceX0_apply, dotProduct, sq], Real.sqrt_sq (Real.exp_pos _).le]
  linarith [Real.add_one_le_exp (2 * max 0 M), le_max_left (0 : ℝ) M, le_max_right (0 : ℝ) M]

/-- Exact maximum eigenvalue $\bar{\lambda}(\mathrm{sym}\{A\}) = 1$. -/
theorem maxEigenvalueSym_symMat_ceA : maxEigenvalueSym (isHermitian_symMat ceA) = 1 := by
  refine le_antisymm (maxEigenvalueSym_le_of_forall _ fun x ↦ ?_)
    (le_maxEigenvalueSym_of_rayleigh _ (v := ![1, 1]) (by norm_num [dotProduct])
      (by norm_num [dotProduct, Matrix.mulVec, symMat_apply, ceA]))
  rw [show x ⬝ᵥ (symMat ceA *ᵥ x) = 2 * x 0 * x 1 by
    simp [dotProduct, Matrix.mulVec, symMat_apply, ceA]; ring,
    show x ⬝ᵥ x = x 0 ^ 2 + x 1 ^ 2 by simp [dotProduct, sq], one_mul]
  nlinarith [sq_nonneg (x 0 - x 1)]

/-- Lower bound $3 \le \bar{\lambda}(P)$. -/
theorem three_le_maxEigenvalueSym_ceP : 3 ≤ maxEigenvalueSym ceP_isHermitian :=
  le_maxEigenvalueSym_of_rayleigh ceP_isHermitian (v := ![1, 0])
    (by norm_num [dotProduct]) (by norm_num [dotProduct, Matrix.mulVec, ceP])

/-! ### 3. Disproof of Theorem 1 (`\label{thm2}`, `\label{rela}`) -/

/-- Disconnected 2-node network where both followers are directly pinned by the leader. -/
def thm1Net : DirectedCommNetwork (Fin 2) where
  adj _ _ := false; pinning _ := true; adj_self _ := rfl
/-- Uniform fixed coupling gains $\kappa_i = 6/5$. -/
def thm1Gain : Fin 2 → ℝ := fun _ ↦ 6 / 5
/-- Divergent closed-loop trajectory for `thm1Net`: $x_i(t) = x_0(t) + e^{(3/2) t} (2, -1)^T$. -/
def ceTraj1 : Fin 2 → ℝ → Fin 2 → ℝ :=
  fun _ t ↦ ceX0 t + Real.exp ((3 / 2 : ℝ) * t) • ![(2 : ℝ), -1]

private lemma neighborSyncSignal_of_edgeless {V : Type*} [Fintype V]
    (G : DirectedCommNetwork V) [DecidablePred (isLeaderReachable G)]
    (hadj : ∀ i j : V, G.adj i j = false) (x₀ : Fin 2 → ℝ) (x : V → Fin 2 → ℝ) (i : V) :
    neighborSyncSignal G x₀ x i = (if G.pinning i then (1 : ℝ) else 0) • (x₀ - x i) := by
  rw [neighborSyncSignal_def, Finset.sum_eq_zero fun j _ ↦ by
    rw [DirectedCommNetwork.adjMatrix_apply, transformNetwork_adj, hadj]; simp, zero_add]

private lemma ce_error_rhs (x₀ xi : Fin 2 → ℝ) (p : Bool) :
    (ceA *ᵥ xi + ceF xi + ceB *ᵥ (thm1Gain 0 • (feedbackGainMatrix ceB ceK ceP *ᵥ
      ((if p then (1 : ℝ) else 0) • (x₀ - xi))))) - (ceA *ᵥ x₀ + ceF x₀) =
    ![2 * (xi - x₀) 0 + (xi - x₀) 1,
      if p then -(3 / 2 : ℝ) * ((xi - x₀) 0 + (xi - x₀) 1) else 0] := by
  rw [feedbackGainMatrix_ce]
  have hB : ∀ c : Fin 1 → ℝ, ceB *ᵥ c = ![0, c 0] := fun c ↦ by
    ext r; fin_cases r <;> simp [ceB, Matrix.mulVec, dotProduct]
  have hA : ∀ y : Fin 2 → ℝ, ceA *ᵥ y = ![y 1, 0] := fun y ↦ by
    ext r; fin_cases r <;> simp [ceA, Matrix.mulVec, dotProduct]
  rw [hA xi, hA x₀, hB _]; ext r; cases p <;> fin_cases r <;>
    simp [thm1Gain, ceF_apply, dotProduct, Fin.sum_univ_two] <;> ring

/-- Every follower in `thm1Net` is leader-reachable. -/
theorem hasLeaderSpanningTree_thm1Net : HasLeaderSpanningTree thm1Net := by
  rw [hasLeaderSpanningTree_def]; intro i
  exact (isLeaderReachable_iff _ _).mpr ⟨i, rfl, by rw [hasDirectedPath_def]⟩

/-- `augmentedReachableLaplacian thm1Net = 1`. -/
theorem augmentedReachableLaplacian_thm1Net [DecidablePred (isLeaderReachable thm1Net)] :
    augmentedReachableLaplacian thm1Net = 1 :=
  augmentedReachableLaplacian_eq_one_of_edgeless thm1Net fun _ _ ↦ rfl

/-- `ceTraj1` satisfies the fixed-gain closed-loop dynamics on all of `ℝ` (`Set.univ`). -/
theorem isFixedGainTrajectoryOn_ceTraj1 [DecidablePred (isLeaderReachable thm1Net)] :
    IsFixedGainTrajectoryOn ceA ceB ceF thm1Net thm1Gain
      (feedbackGainMatrix ceB ceK ceP) Set.univ ceX0 ceTraj1 := by
  rw [isFixedGainTrajectoryOn_def]; intro t _; refine ⟨hasDerivAt_ceX0 t, fun i ↦ ?_⟩
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp ((3 / 2 : ℝ) * s))
      ((3 / 2 : ℝ) * Real.exp ((3 / 2 : ℝ) * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (3 / 2 : ℝ)).exp
  refine ((hasDerivAt_ceX0 t).add (hexp.smul_const ![(2 : ℝ), -1])).congr_deriv ?_
  rw [fixedControlInput_def,
    neighborSyncSignal_of_edgeless thm1Net (fun _ _ ↦ rfl) (ceX0 t) (fun j ↦ ceTraj1 j t) i]
  have hEq := (eq_add_of_sub_eq' (ce_error_rhs (ceX0 t) (ceTraj1 i t) true)).symm
  change ceA *ᵥ ceX0 t + ceF (ceX0 t) + ((3 / 2 : ℝ) * Real.exp ((3 / 2 : ℝ) * t)) •
      ![(2 : ℝ), -1] = ceA *ᵥ ceTraj1 i t + ceF (ceTraj1 i t) + ceB *ᵥ (thm1Gain i •
      (feedbackGainMatrix ceB ceK ceP *ᵥ ((if true then (1 : ℝ) else 0) •
        (ceX0 t - ceTraj1 i t))))
  rw [show thm1Gain i = thm1Gain 0 from rfl, ← hEq]; ext r; fin_cases r <;> simp [ceTraj1] <;> ring

private lemma symMat_rsmul_one {ι : Type*} [DecidableEq ι] (c : ℝ) :
    symMat (c • (1 : Matrix ι ι ℝ)) = Matrix.diagonal (fun _ : ι ↦ 2 * c) := by
  ext u v; by_cases huv : u = v <;> simp [symMat_apply, huv, Ne.symm, two_mul]

private lemma symMat_rsmul_one_sub {ι : Type*} [DecidableEq ι] (c k : ℝ) :
    symMat (c • (1 : Matrix ι ι ℝ)) - k • 1 = Matrix.diagonal (fun _ : ι ↦ 2 * c - k) := by
  rw [symMat_rsmul_one]; ext u v; by_cases huv : u = v <;> simp [huv]

/-- Public non-vacuity witness for all standing and local hypotheses of Theorem 1
(`\label{thm2}`, `\label{rela}`). -/
theorem thm1_counterexample_nonvacuous [DecidablePred (isLeaderReachable thm1Net)] :
    HasLeaderSpanningTree thm1Net ∧ IsElementwiseLipschitz ceF 2 ∧ ceA.IsControllable ceB ∧
    IsHurwitzRiccatiPair ceA ceB 2 ceK ceP ∧ (∀ i : Fin 2, 0 < thm1Gain i) ∧
    (symMat ((2 : ℝ) • augmentedReachableLaplacian thm1Net)).PosDef ∧
    (symMat ((2 : ℝ) • augmentedReachableLaplacian thm1Net) - (2 : ℝ) • 1).PosDef ∧
    (∃ d : ReachableNode thm1Net → ℝ,
      symMat ((2 : ℝ) • augmentedReachableLaplacian thm1Net) = Matrix.diagonal d) ∧
    IsUnboundedOnNonneg ceX0 ∧
    IsFixedGainTrajectoryOn ceA ceB ceF thm1Net thm1Gain
      (feedbackGainMatrix ceB ceK ceP) Set.univ ceX0 ceTraj1 ∧
    ∃ (_ : Nonempty (ReachableNode thm1Net)),
      0 < wpStar 2 2 (6 / 5) (6 / 5) 2 2 (maxEigenvalueSym ceP_isHermitian)
        (maxSingularValue (augmentedReachableLaplacian thm1Net))
        (minSingularValue (augmentedReachableLaplacian thm1Net)) := by
  have hH : augmentedReachableLaplacian thm1Net = 1 := augmentedReachableLaplacian_thm1Net
  let _ : Nonempty (ReachableNode thm1Net) :=
    ⟨⟨0, (hasLeaderSpanningTree_def thm1Net).mp hasLeaderSpanningTree_thm1Net 0⟩⟩
  have hsym : symMat ((2 : ℝ) • augmentedReachableLaplacian thm1Net) =
      Matrix.diagonal (fun _ : ReachableNode thm1Net ↦ 2 * (2 : ℝ)) := hH ▸ symMat_rsmul_one 2
  have hsub : symMat ((2 : ℝ) • augmentedReachableLaplacian thm1Net) - (2 : ℝ) • 1 =
      Matrix.diagonal (fun _ : ReachableNode thm1Net ↦ 2 * (2 : ℝ) - 2) := by
    rw [hH]; exact symMat_rsmul_one_sub 2 2
  refine ⟨hasLeaderSpanningTree_thm1Net, isElementwiseLipschitz_ceF, isControllable_ceA_ceB,
    isHurwitzRiccatiPair_ce, fun _ ↦ by norm_num [thm1Gain],
    hsym ▸ Matrix.posDef_diagonal_iff.mpr fun _ ↦ by norm_num,
    hsub ▸ Matrix.posDef_diagonal_iff.mpr fun _ ↦ by norm_num, ⟨_, hsym⟩,
    isUnboundedOnNonneg_ceX0, isFixedGainTrajectoryOn_ceTraj1, inferInstance, ?_⟩
  obtain ⟨hmax, hmin⟩ := singularValues_eq_one_of_eq_one hH; rw [wpStar_def, hmax, hmin]
  have hP := three_le_maxEigenvalueSym_ceP
  have hs : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  nlinarith

/-- Disproof of Theorem 1 (`\label{thm2}`, `\label{rela}`): there exists a valid controllable,
elementwise-Lipschitz, Hurwitz–Riccati system with unbounded reference trajectory, positive
diagonal $\Theta_\star$ making $\mathrm{sym}\{\Theta_\star \mathcal{H}_\star\}$ positive definite,
diagonal, and $> \kappa_* I$, and $\wp_\star > 0$, whose closed-loop fixed-gain trajectory fails
both synchronization and the claimed exponential convergence rate $\wp_\star$. -/
theorem refute_thm2_fixed_gain_rate
    [∀ G : DirectedCommNetwork (Fin 2), DecidablePred (isLeaderReachable G)] :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (ρ κstar : ℝ)
      (K : Matrix (Fin 1) (Fin 2) ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ)
      (G : DirectedCommNetwork (Fin 2)) (κ : Fin 2 → ℝ) (θ : ReachableNode G → ℝ)
      (x₀ : ℝ → Fin 2 → ℝ) (x : Fin 2 → ℝ → Fin 2 → ℝ),
      ∃ (hG : HasLeaderSpanningTree G) (hP : P.PosDef),
        IsElementwiseLipschitz f ρ ∧ A.IsControllable B ∧
        IsHurwitzRiccatiPair A B κstar K P ∧ (∀ i : Fin 2, 0 < κ i) ∧
        (∀ u : ReachableNode G, 0 < θ u) ∧
        (symMat (Matrix.diagonal θ * augmentedReachableLaplacian G)).PosDef ∧
        (symMat (Matrix.diagonal θ * augmentedReachableLaplacian G) - κstar • 1).PosDef ∧
        (∃ d : ReachableNode G → ℝ,
          symMat (Matrix.diagonal θ * augmentedReachableLaplacian G) = Matrix.diagonal d) ∧
        IsUnboundedOnNonneg x₀ ∧
        IsFixedGainTrajectoryOn A B f G κ (feedbackGainMatrix B K P) Set.univ x₀ x ∧
        let _ : Nonempty (ReachableNode G) :=
          ⟨⟨0, (hasLeaderSpanningTree_def G).mp hG 0⟩⟩
        let κBarStar := Finset.univ.sup' Finset.univ_nonempty (fun u : ReachableNode G ↦ κ u.1)
        let κUnderStar := Finset.univ.inf' Finset.univ_nonempty (fun u : ReachableNode G ↦ κ u.1)
        let θBarStar := Finset.univ.sup' Finset.univ_nonempty θ
        let θUnderStar := Finset.univ.inf' Finset.univ_nonempty θ
        let Hstar := augmentedReachableLaplacian G
        let wp := wpStar 2 ρ κBarStar κUnderStar θBarStar θUnderStar
          (maxEigenvalueSym hP.isHermitian) (maxSingularValue Hstar) (minSingularValue Hstar)
        0 < wp ∧ ¬ IsSynchronized x₀ x ∧
        ∀ C : ℝ, ¬ (∀ t ≥ 0, euclidNorm (x 0 t - x₀ t) ≤ C * Real.exp (-wp * t)) := by
  let θ1 : ReachableNode thm1Net → ℝ := fun _ ↦ 2
  refine ⟨ceA, ceB, ceF, 2, 2, ceK, ceP, thm1Net, thm1Gain, θ1, ceX0, ceTraj1,
    hasLeaderSpanningTree_thm1Net, ceP_posDef, ?_⟩
  obtain ⟨_, hLip, hCtrl, hRic, hκ, hPD1, hPD2, hDiag, hUnb, hTraj, _, hwp_pos⟩ :=
    thm1_counterexample_nonvacuous
  have hdiagMul : Matrix.diagonal θ1 * augmentedReachableLaplacian thm1Net =
      (2 : ℝ) • augmentedReachableLaplacian thm1Net := by
    ext u v; simp [θ1, Matrix.diagonal_mul, Matrix.smul_apply]
  have hnorm : ∀ t : ℝ, euclidNorm (ceTraj1 0 t - ceX0 t) =
      Real.sqrt 5 * Real.exp ((3 / 2 : ℝ) * t) := fun t ↦ by
    rw [euclidNorm_def, show ceTraj1 0 t - ceX0 t = Real.exp ((3 / 2 : ℝ) * t) • ![(2 : ℝ), -1]
      by simp [ceTraj1], show (Real.exp ((3 / 2 : ℝ) * t) • ![(2 : ℝ), -1]) ⬝ᵥ
        (Real.exp ((3 / 2 : ℝ) * t) • ![(2 : ℝ), -1]) = 5 * (Real.exp ((3 / 2 : ℝ) * t)) ^ 2
      by simp [dotProduct]; ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (Real.exp_pos _).le]
  have hs5 : (1 : ℝ) < Real.sqrt 5 :=
    Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  refine ⟨hLip, hCtrl, hRic, hκ, fun _ ↦ by norm_num [θ1], hdiagMul ▸ hPD1, hdiagMul ▸ hPD2,
    hdiagMul ▸ hDiag, hUnb, hTraj, ?_⟩
  dsimp only [thm1Gain, θ1]
  rw [Finset.sup'_const, Finset.inf'_const, Finset.sup'_const, Finset.inf'_const]
  refine ⟨hwp_pos, ?_, fun C hC ↦ ?_⟩
  · rw [isSynchronized_iff_tendsto_euclidNorm]; intro hsync
    rcases (Metric.tendsto_atTop.mp (hsync 0)) 1 zero_lt_one with ⟨N, hN⟩
    have h2 := hN (max N 0) (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (euclidNorm_nonneg _), hnorm] at h2
    have h1 := Real.one_le_exp (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) (le_max_right N 0))
    nlinarith
  · let wp := wpStar 2 2 (6 / 5) (6 / 5) 2 2 (maxEigenvalueSym ceP_posDef.isHermitian)
      (maxSingularValue (augmentedReachableLaplacian thm1Net))
      (minSingularValue (augmentedReachableLaplacian thm1Net))
    have hC0 : 0 < C := by
      have h0 := hC 0 le_rfl; rw [hnorm] at h0; simp only [mul_zero, Real.exp_zero, mul_one] at h0
      linarith
    have hT := hC (max 0 C) (le_max_left _ _); rw [hnorm] at hT
    have hexp_le : Real.exp (-wp * max 0 C) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hwp_pos, le_max_left (0 : ℝ) C])
    have hexp_ge : C + 1 ≤ Real.exp ((3 / 2 : ℝ) * max 0 C) := by
      linarith [Real.add_one_le_exp ((3 / 2 : ℝ) * max 0 C), le_max_left (0 : ℝ) C,
        le_max_right (0 : ℝ) C]
    nlinarith

/-- Literal impossibility of the diagonal condition on $\mathrm{sym}\{\Theta_\star^\sigma
\mathcal{H}_\star^\sigma\}$ (`IEEE_TAC2022-V2.tex:438`): if $H_{ij} + H_{ji} (\theta_j / \theta_i)
\ne 0$ for some $i \ne j$, then $\mathrm{sym}\{\Theta H\}$ cannot be a diagonal matrix. -/
theorem not_diagonal_symMat_of_offDiag_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (θ : ι → ℝ) (hθ : ∀ i, 0 < θ i) (H : Matrix ι ι ℝ) {i j : ι} (hij : i ≠ j)
    (hoff : H i j + H j i * (θ j / θ i) ≠ 0) :
    ¬ ∃ d : ι → ℝ, symMat (Matrix.diagonal θ * H) = Matrix.diagonal d := by
  rintro ⟨d, hd⟩
  have h0 : symMat (Matrix.diagonal θ * H) i j = 0 := by rw [hd, Matrix.diagonal_apply_ne _ hij]
  have h1 : symMat (Matrix.diagonal θ * H) i j = θ i * (H i j + H j i * (θ j / θ i)) := by
    simp only [symMat_apply, Matrix.diagonal_mul]; field_simp [(hθ i).ne']
  rw [h1, mul_eq_zero] at h0; exact hoff (h0.resolve_left (hθ i).ne')

/-! ### 4. Assumption 1 Non-Vacuity Witness (`SatisfiesAssumption1`) -/

/-- Two-mode disconnected switching family on `Fin 2`: `false` pins `0`, `true` pins `1`. -/
def nets2 (p : Bool) : DirectedCommNetwork (Fin 2) where
  adj _ _ := false; pinning i := decide (i = if p then 1 else 0); adj_self _ := rfl

/-- Product probability measure $\bigotimes_{k=0}^\infty \mathrm{Exp}(1)$ on `ℕ → ℝ`. -/
def prob2 : Measure (ℕ → ℝ) :=
  let _ := isProbabilityMeasure_expMeasure zero_lt_one
  Measure.infinitePi (fun _ : ℕ ↦ expMeasure (1 : ℝ))

/-- `prob2` is a probability measure. -/
theorem isProbabilityMeasure_prob2 : IsProbabilityMeasure prob2 :=
  let _ := isProbabilityMeasure_expMeasure zero_lt_one
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ ↦ expMeasure (1 : ℝ)))

/-- Partial-sum switching instants $t_k(\omega) = \sum_{j < k} \omega_j$. -/
def part2 (ω : ℕ → ℝ) (k : ℕ) : ℝ := ∑ j ∈ Finset.range k, ω j

/-- Alternating mode signal $\sigma_2(\omega, s)$ switching parity across $[t_k(\omega),
t_{k+1}(\omega))$. -/
def σ2 (ω : ℕ → ℝ) (s : ℝ) : Bool := by
  classical
  exact decide ((if h : ∃ k : ℕ, s ∈ Set.Ico (part2 ω k) (part2 ω (k + 1)) then
    Classical.choose h else 0) % 2 = 1)

private lemma exists_mem_part_Ico {part : ℕ → ℝ} (hpart : IsSwitchingPartition part)
    {s : ℝ} (hs : 0 ≤ s) : ∃ k : ℕ, s ∈ Set.Ico (part k) (part (k + 1)) := by
  classical
  obtain ⟨h0, _, htend⟩ := (isSwitchingPartition_def part).mp hpart
  obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp htend) (s + 1)
  have hlt : ∃ m : ℕ, s < part m := ⟨N, by linarith [hN N le_rfl]⟩
  let m := Nat.find hlt; have hm_lt : s < part m := Nat.find_spec hlt
  have hm_ne : m ≠ 0 := fun hm ↦ by rw [hm, h0] at hm_lt; linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne; rw [hk] at hm_lt
  exact ⟨k, not_lt.mp fun hlt' ↦ Nat.find_min hlt (by
    change k < m; rw [hk]; exact Nat.lt_succ_self k) hlt', hm_lt⟩

private lemma part_Ico_unique {part : ℕ → ℝ} (hpart : IsSwitchingPartition part)
    {k m : ℕ} {s : ℝ} (hk : s ∈ Set.Ico (part k) (part (k + 1)))
    (hm : s ∈ Set.Ico (part m) (part (m + 1))) : m = k := by
  obtain ⟨_, hmono, _⟩ := (isSwitchingPartition_def part).mp hpart
  by_contra hne; rcases Nat.lt_or_gt_of_ne hne with h | h <;>
    linarith [hmono.monotone h, hk.1, hk.2, hm.1, hm.2]

private lemma σ2_eq_of_mem {ω : ℕ → ℝ} (hpart : IsSwitchingPartition (part2 ω))
    {k : ℕ} {s : ℝ} (hs : s ∈ Set.Ico (part2 ω k) (part2 ω (k + 1))) :
    σ2 ω s = decide (k % 2 = 1) := by
  have hex : ∃ m : ℕ, s ∈ Set.Ico (part2 ω m) (part2 ω (m + 1)) := ⟨k, hs⟩
  have hch : ∀ (h : Decidable (∃ m : ℕ, s ∈ Set.Ico (part2 ω m) (part2 ω (m + 1)))),
      @dite ℕ _ h (fun hm ↦ Classical.choose hm) (fun _ ↦ 0) = k := fun h ↦ by
    rw [@dite_eq_left _ h hex]; exact part_Ico_unique hpart hs (Classical.choose_spec hex)
  dsimp only [σ2]; rw [hch]

private lemma ae_pos_and_tendsto_sum_infinitePi :
    ∀ᵐ ω ∂prob2, (∀ k : ℕ, 0 < ω k) ∧ Tendsto (part2 ω) atTop atTop := by
  let _ := isProbabilityMeasure_expMeasure zero_lt_one
  have hpos_all : ∀ᵐ ω ∂prob2, ∀ k : ℕ, 0 < ω k := ae_all_iff.mpr fun k ↦
    TauCeti.Probability.ae_pos_of_hasLaw_expMeasure
      ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval _ k⟩
  let q : ENNReal := expMeasure (1 : ℝ) (Set.Iic 1)
  have hq_lt : q < 1 := by
    have hIoi : 0 < expMeasure (1 : ℝ) (Set.Ioi 1) := by
      rw [TauCeti.Probability.measure_Ioi_expMeasure zero_lt_one 1,
        ite_eq_left_iff.mpr (fun h ↦ absurd zero_le_one h)]
      exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
    have hq_eq : q = 1 - expMeasure (1 : ℝ) (Set.Ioi 1) := by
      rw [show q = expMeasure (1 : ℝ) (Set.Ioi 1)ᶜ from by dsimp [q]; congr 1; ext x; simp,
        prob_compl_eq_one_sub measurableSet_Ioi]
    exact hq_eq ▸ ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hIoi.ne'
  have hnull : prob2 (⋃ M : ℕ, {ω : ℕ → ℝ | ∀ k ≥ M, ω k ≤ 1}) = 0 :=
    measure_iUnion_null fun M ↦ le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq_lt) fun n ↦ calc
        prob2 {ω : ℕ → ℝ | ∀ k ≥ M, ω k ≤ 1}
          ≤ prob2 (((Finset.Ico M (M + n) : Finset ℕ) : Set ℕ).pi (fun _ ↦ Set.Iic 1)) :=
            measure_mono fun ω hω k hk ↦ hω k (Finset.mem_Ico.mp (Finset.mem_coe.mp hk)).1
        _ = ∏ _ ∈ Finset.Ico M (M + n), q := Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_Iic
        _ = q ^ n := by simp [Finset.prod_const, Nat.card_Ico]) zero_le
  have hgt1 : ∀ᵐ ω ∂prob2, ∀ M : ℕ, ∃ k ≥ M, 1 < ω k := by
    rw [ae_iff]; convert hnull using 2; ext ω; simp [not_forall]
  filter_upwards [hpos_all, hgt1] with ω hpos hinf; refine ⟨hpos, ?_⟩
  have hmono : Monotone (part2 ω) := monotone_nat_of_le_succ fun k ↦ by
    simp [part2, Finset.sum_range_succ, (hpos k).le]
  have hnat : ∀ m : ℕ, ∃ N : ℕ, (m : ℝ) ≤ part2 ω N := fun m ↦ by
    induction m with
    | zero => exact ⟨0, by simp [part2]⟩
    | succ m ih =>
      rcases ih with ⟨N, hN⟩; rcases hinf N with ⟨k, hkN, hk1⟩; have hle := hmono hkN
      exact ⟨k + 1, by
        simp only [part2, Finset.sum_range_succ, Nat.cast_succ] at hN hle ⊢; linarith⟩
  rw [tendsto_atTop_atTop]; intro C; obtain ⟨m, hm⟩ := exists_nat_ge C; obtain ⟨N, hN⟩ := hnat m
  exact ⟨N, fun n hn ↦ hm.trans (hN.trans (hmono hn))⟩

private lemma isSwitchingPartition_part2 {ω : ℕ → ℝ} (hpos : ∀ k : ℕ, 0 < ω k)
    (htend : Tendsto (part2 ω) atTop atTop) : IsSwitchingPartition (part2 ω) :=
  (isSwitchingPartition_def _).mpr ⟨by simp [part2], strictMono_nat_of_lt_succ fun k ↦ by
    simp [part2, Finset.sum_range_succ, hpos k], htend⟩

/-- `nets2`, `prob2`, `σ2`, `part2` satisfy all clauses of Assumption 1 (`\label{assum-n}`). -/
theorem satisfiesAssumption1_nets2 : SatisfiesAssumption1 prob2 nets2 1 1 σ2 part2 := by
  let _ := isProbabilityMeasure_expMeasure zero_lt_one
  rw [satisfiesAssumption1_def]; refine ⟨isProbabilityMeasure_prob2, one_pos, one_pos, ?_, ?_, ?_⟩
  · rw [isRealTimeDisconnectedJointlyConnected_def]; refine ⟨fun p h ↦ ?_, ?_⟩
    · rcases (isLeaderReachable_iff _ _).mp
          ((hasLeaderSpanningTree_def _).mp h (if p then 0 else 1)) with ⟨k, hk, hp⟩
      rw [hasDirectedPath_def] at hp
      rcases Relation.ReflTransGen.cases_head hp with heq | ⟨b, hb, _⟩
      · cases p <;>
          [simp only [nets2, decide_eq_true_eq, Bool.false_eq_true, ite_false] at hk heq;
            simp only [nets2, decide_eq_true_eq, ite_true] at hk heq] <;>
          exact absurd (hk.symm.trans heq) (by decide)
      · cases p <;> simp [nets2] at hb
    · rw [hasLeaderSpanningTree_def]; intro i; rw [isLeaderReachable_iff]
      exact ⟨i, by fin_cases i <;> simp [nets2], by rw [hasDirectedPath_def]⟩
  · filter_upwards [ae_pos_and_tendsto_sum_infinitePi] with ω ⟨hpos, htend⟩
    have hpart := isSwitchingPartition_part2 hpos htend
    exact (isPiecewiseConstantOn_def _ _).mpr ⟨hpart, fun k s hs ↦ by
      rw [σ2_eq_of_mem hpart hs, σ2_eq_of_mem hpart ⟨le_rfl,
        ((isSwitchingPartition_def _).mp hpart).2.1 (Nat.lt_succ_self k)⟩]⟩
  · intro e
    have hlaw : ∀ j : ℕ, HasLaw (fun ω : ℕ → ℝ ↦ ω j) (expMeasure (1 : ℝ)) prob2 :=
      fun j ↦ ⟨(measurable_pi_apply j).aemeasurable, Measure.infinitePi_map_eval _ j⟩
    have hindep : iIndepFun (fun (k : ℕ) (ω : ℕ → ℝ) ↦ ω k) prob2 :=
      iIndepFun_infinitePi fun _ ↦ measurable_id
    rcases e with ⟨⟨i, j⟩, hij⟩ | ⟨i, _⟩
    · exfalso; simp [nets2] at hij
    · rw [hasAlternatingRenewalSchedule_def]
      have hae : ∀ᵐ ω ∂prob2, (∀ k : ℕ, 0 < ω k) ∧ Tendsto (part2 ω) atTop atTop ∧
          ∀ k : ℕ, ∀ s ∈ Set.Ico (part2 ω k) (part2 ω (k + 1)),
            σ2 ω s = decide (k % 2 = 1) := by
        filter_upwards [ae_pos_and_tendsto_sum_infinitePi] with ω ⟨hpos, htend⟩
        exact ⟨hpos, htend, fun k s hs ↦ σ2_eq_of_mem (isSwitchingPartition_part2 hpos htend) hs⟩
      let b : Bool := decide (i = 0)
      let g : ℕ → ℕ := fun k ↦ if b then k else if k % 2 = 0 then k + 1 else k - 1
      have hinv : ∀ n : ℕ, g (g n) = n := fun n ↦ by dsimp [g]; split_ifs <;> omega
      have hg_inj : Function.Injective g := fun a c hac ↦ by rw [← hinv a, hac, hinv c]
      refine ⟨b, fun k ω ↦ ω (2 * k + if b then 0 else 1),
        fun k ω ↦ ω (2 * k + if b then 1 else 0), fun k ↦ hlaw _, fun k ↦ hlaw _, ?_, ?_⟩
      · have hfun : (fun (k : ℕ) (ω : ℕ → ℝ) ↦
            if k % 2 = 0 then ω (2 * (k / 2) + if b then 0 else 1)
            else ω (2 * (k / 2) + if b then 1 else 0)) = (fun k ω ↦ ω (g k)) :=
          funext fun k ↦ funext fun ω ↦ by
            have hdm := Nat.div_add_mod k 2; dsimp [g]
            cases hb : b <;> split_ifs <;> congr 1 <;> omega
        rw [hfun]; exact hindep.precomp hg_inj
      · filter_upwards [hae] with ω ⟨hpos, htend, hsig⟩
        have hdur : ∀ k : ℕ, (if k % 2 = 0 then
              if b then ω (2 * (k / 2) + if b then 0 else 1)
              else ω (2 * (k / 2) + if b then 1 else 0)
            else if b then ω (2 * (k / 2) + if b then 1 else 0)
              else ω (2 * (k / 2) + if b then 0 else 1)) = ω k := fun k ↦ by
          have hdm := Nat.div_add_mod k 2; cases hb : b <;> split_ifs <;> congr 1 <;> omega
        simp only [hdur]; refine ⟨hpos, htend, fun k s hs ↦ ?_⟩
        rw [isUnionLinkActive_inr, hsig k s hs]
        fin_cases i <;> rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> simp [b, hk, nets2]

/-! ### 5. Sound Step 1 and Disproof of Theorem 2 (`\label{thm3}`) -/

/-- For $i \in \mathcal{V}_\diamond^\sigma$, the neighbor synchronization signal $\xi_i$
vanishes identically. -/
theorem neighborSyncSignal_eq_zero_of_not_isLeaderReachable {V : Type*} [Fintype V] {n : ℕ}
    (G : DirectedCommNetwork V) [DecidablePred (isLeaderReachable G)]
    (x₀ : Fin n → ℝ) (x : V → Fin n → ℝ) {i : V} (hi : ¬ isLeaderReachable G i) :
    neighborSyncSignal G x₀ x i = 0 := by
  rw [neighborSyncSignal_def, Finset.sum_eq_zero fun j _ ↦ by
    rw [DirectedCommNetwork.adjMatrix_apply, transformNetwork_adj, transformDelta_def,
      decide_eq_false hi]; simp, zero_add]
  have hpin : G.pinning i = false := by
    cases hp : G.pinning i
    · rfl
    · exact False.elim (hi ((isLeaderReachable_iff G i).mpr ⟨i, hp, by rw [hasDirectedPath_def]⟩))
  rw [hpin]; simp

/-- For $i \in \mathcal{V}_\diamond^\sigma$, the fixed-gain control input $u_i$ vanishes. -/
theorem fixedControlInput_eq_zero_of_not_isLeaderReachable {V : Type*} [Fintype V] {n m : ℕ}
    (G : DirectedCommNetwork V) [DecidablePred (isLeaderReachable G)]
    (κ : V → ℝ) (Kcal : Matrix (Fin m) (Fin n) ℝ) (x₀ : Fin n → ℝ) (x : V → Fin n → ℝ)
    {i : V} (hi : ¬ isLeaderReachable G i) :
    fixedControlInput G κ Kcal x₀ x i = 0 := by
  rw [fixedControlInput_def, neighborSyncSignal_eq_zero_of_not_isLeaderReachable G x₀ x hi,
    Matrix.mulVec_zero, smul_zero]

/-- Sound Step 1 growth bound for unreachable nodes (`IEEE_TAC2022-V2.tex:488-519`): over a
constant-topology interval $[t_0, t_1]$ where $i \notin \mathcal{V}_\star^\sigma$, the control
input vanishes identically and $\|e_i(t)\|_{w I}^2 \le \|e_i(t_0)\|_{w I}^2
\exp((\bar{\lambda}(\mathrm{sym}\{A\}) + 2 \sqrt{n}\rho)(t - t_0))$.
(The source proof at `IEEE_TAC2022-V2.tex:480-482,503-518` omits the state-dimension factor
$\sqrt{n}$ and $\kappa$-ratio scaling from `wpDiamond`.) -/
theorem unreachable_quad_growth_bound {V : Type*} [Fintype V] {n m : ℕ} [NeZero n]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (G : DirectedCommNetwork V)
    [DecidablePred (isLeaderReachable G)] (κ : V → ℝ) (Kcal : Matrix (Fin m) (Fin n) ℝ)
    {ρ w t₀ t₁ : ℝ} {x₀ : ℝ → Fin n → ℝ} {x : V → ℝ → Fin n → ℝ} {i : V}
    (hf : IsElementwiseLipschitz f ρ) (hw : 0 < w) (ht₀₁ : t₀ ≤ t₁)
    (hx₀ : ContinuousOn x₀ (Set.Icc t₀ t₁)) (hx : ContinuousOn (x i) (Set.Icc t₀ t₁))
    (htraj : IsFixedGainTrajectoryOn A B f G κ Kcal (Set.Ioo t₀ t₁) x₀ x)
    (hi : ¬ isLeaderReachable G i) :
    ∀ t ∈ Set.Icc t₀ t₁, weightedQuadNorm (w • 1) (x i t - x₀ t) ≤
      weightedQuadNorm (w • 1) (x i t₀ - x₀ t₀) *
        Real.exp ((maxEigenvalueSym (isHermitian_symMat A) + 2 * Real.sqrt n * ρ) * (t - t₀)) := by
  let c : ℝ := maxEigenvalueSym (isHermitian_symMat A) + 2 * Real.sqrt n * ρ
  let e : ℝ → Fin n → ℝ := fun s ↦ x i s - x₀ s
  have hV_eq : ∀ v : Fin n → ℝ, weightedQuadNorm (w • 1) v = w * (v ⬝ᵥ v) := fun v ↦ by
    rw [weightedQuadNorm_def, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  let g : ℝ → ℝ := fun s ↦ -(Real.exp (-c * s) * (w * (e s ⬝ᵥ e s)))
  have hg_cont : ContinuousOn g (Set.Icc t₀ t₁) := by
    have hc : ∀ k, ContinuousOn (fun s ↦ e s k) (Set.Icc t₀ t₁) :=
      fun k ↦ (continuous_apply k).comp_continuousOn (hx.sub hx₀)
    simp only [g, dotProduct]; fun_prop (disch := intro k _; exact hc k)
  have hg_deriv : ∀ s ∈ Set.Ioo t₀ t₁, ∃ d : ℝ, HasDerivAt g d s ∧ 0 ≤ d := fun s hs ↦ by
    obtain ⟨hx₀', hxi'⟩ := (isFixedGainTrajectoryOn_def A B f G κ Kcal _ x₀ x).mp htraj s hs
    have hu0 := fixedControlInput_eq_zero_of_not_isLeaderReachable G κ Kcal
      (x₀ s) (fun j ↦ x j s) hi
    have he' : HasDerivAt e (A *ᵥ e s + (f (x i s) - f (x₀ s))) s := by
      refine ((hxi' i).fun_sub hx₀').congr_deriv ?_
      rw [hu0, Matrix.mulVec_zero, add_zero, Matrix.mulVec_sub]; abel
    have hdot' : HasDerivAt (fun τ ↦ e τ ⬝ᵥ e τ)
        (2 * (e s ⬝ᵥ (A *ᵥ e s + (f (x i s) - f (x₀ s))))) s := by
      refine (HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
        ((hasDerivAt_pi.mp he' k).fun_mul (hasDerivAt_pi.mp he' k))).congr_deriv ?_
      simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hexp' : HasDerivAt (fun τ ↦ Real.exp (-c * τ)) (-c * Real.exp (-c * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-c)).exp
    have hsym_le := dotProduct_mulVec_le_maxEigenvalueSym (isHermitian_symMat A) (e s)
    have hcs : e s ⬝ᵥ (f (x i s) - f (x₀ s)) ≤ Real.sqrt n * ρ * (e s ⬝ᵥ e s) := by
      have hlip := (isElementwiseLipschitz_def f ρ).mp hf
      have hdot_eq : ∑ k : Fin n, e s k ^ 2 = e s ⬝ᵥ e s := by simp [dotProduct, sq]
      have hsq : (e s ⬝ᵥ (f (x i s) - f (x₀ s))) ^ 2 ≤ (Real.sqrt n * ρ * (e s ⬝ᵥ e s)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), ← hdot_eq]
        calc (e s ⬝ᵥ (f (x i s) - f (x₀ s))) ^ 2
            ≤ (∑ k : Fin n, e s k ^ 2) * ∑ k : Fin n, (f (x i s) k - f (x₀ s) k) ^ 2 :=
              Finset.sum_mul_sq_le_sq_mul_sq _ _ _
          _ ≤ (∑ k : Fin n, e s k ^ 2) * ∑ _ : Fin n, ρ ^ 2 * (e s ⬝ᵥ e s) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ by
                rw [← sq_abs, ← euclidNorm_sq, ← mul_pow]
                exact pow_le_pow_left₀ (abs_nonneg _) (hlip.2 (x i s) (x₀ s) k) 2)
                (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          _ = ↑n * ρ ^ 2 * (∑ k : Fin n, e s k ^ 2) ^ 2 := by
              simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdot_eq]; ring
      exact le_of_sq_le_sq hsq (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hlip.1)
        (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _))
    refine ⟨_, (hexp'.fun_mul (hdot'.const_mul w)).fun_neg, ?_⟩
    have hrew : -(-c * Real.exp (-c * s) * (w * (e s ⬝ᵥ e s)) +
        Real.exp (-c * s) * (w * (2 * (e s ⬝ᵥ (A *ᵥ e s + (f (x i s) - f (x₀ s))))))) =
        Real.exp (-c * s) * w * (c * (e s ⬝ᵥ e s) -
          (e s ⬝ᵥ (symMat A *ᵥ e s) + 2 * (e s ⬝ᵥ (f (x i s) - f (x₀ s))))) := by
      rw [dotProduct_add, mul_add, ← dotProduct_symMat_mulVec]; ring
    rw [hrew]; exact mul_nonneg (mul_nonneg (Real.exp_pos _).le hw.le) (by dsimp [c]; linarith)
  have hmono : MonotoneOn g (Set.Icc t₀ t₁) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc t₀ t₁) hg_cont ?_ ?_
    · intro s hs; rw [interior_Icc] at hs
      exact (hg_deriv s hs).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro s hs; rw [interior_Icc] at hs; obtain ⟨d, hd, hd0⟩ := hg_deriv s hs; rwa [hd.deriv]
  intro t ht; rw [hV_eq, hV_eq]
  have hle : Real.exp (-c * t) * (w * (e t ⬝ᵥ e t)) ≤
      Real.exp (-c * t₀) * (w * (e t₀ ⬝ᵥ e t₀)) := by
    have := hmono ⟨le_rfl, ht₀₁⟩ ht ht.1; dsimp [g] at this; linarith
  calc w * (e t ⬝ᵥ e t) = Real.exp (c * t) * (Real.exp (-c * t) * (w * (e t ⬝ᵥ e t))) := by
        rw [← mul_assoc, ← Real.exp_add, show c * t + -c * t = 0 by ring, Real.exp_zero, one_mul]
    _ ≤ Real.exp (c * t) * (Real.exp (-c * t₀) * (w * (e t₀ ⬝ᵥ e t₀))) :=
        mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    _ = w * (e t₀ ⬝ᵥ e t₀) * Real.exp (c * (t - t₀)) := by
        rw [mul_comm (Real.exp (-c * t₀)), ← mul_assoc, mul_comm (Real.exp (c * t)), mul_assoc,
          ← Real.exp_add, show c * t + -c * t₀ = c * (t - t₀) by ring]

private def ceSegSol (pin : Bool) (v : Fin 2 → ℝ) : ℝ → Fin 2 → ℝ :=
  if pin then fun s ↦
    ((3 * v 0 + v 1) / 5 * Real.exp ((3 / 2 : ℝ) * s)) • ![(2 : ℝ), -1] +
      ((-v 0 - 2 * v 1) / 5 * Real.exp (-s)) • ![(1 : ℝ), -3]
  else fun s ↦ ![Real.exp (2 * s) * v 0 + ((Real.exp (2 * s) - 1) / 2) * v 1, v 1]

private lemma ceSegSol_zero (pin : Bool) (v : Fin 2 → ℝ) : ceSegSol pin v 0 = v := by
  cases pin <;> ext i <;> fin_cases i <;> simp [ceSegSol] <;> ring

private lemma continuous_ceSegSol (pin : Bool) (v : Fin 2 → ℝ) : Continuous (ceSegSol pin v) := by
  cases pin
  · simp only [ceSegSol, Bool.false_eq_true, ↓reduceIte]
    rw [continuous_pi_iff]; intro i; fin_cases i <;> [fun_prop; exact continuous_const]
  · simp only [ceSegSol, ite_true]; fun_prop

private lemma hasDerivAt_ceSegSol (pin : Bool) (v : Fin 2 → ℝ) (t₀ t : ℝ) :
    HasDerivAt (fun s ↦ ceSegSol pin v (s - t₀))
      (![2 * ceSegSol pin v (t - t₀) 0 + ceSegSol pin v (t - t₀) 1,
        if pin then -(3 / 2 : ℝ) * (ceSegSol pin v (t - t₀) 0 + ceSegSol pin v (t - t₀) 1)
        else 0]) t := by
  cases pin
  · simp only [ceSegSol, Bool.false_eq_true, ↓reduceIte]
    have hexp : HasDerivAt (fun s ↦ Real.exp (2 * (s - t₀))) (2 * Real.exp (2 * (t - t₀))) t := by
      simpa [mul_comm] using (((hasDerivAt_id t).sub_const t₀).const_mul 2).exp
    have h0 : HasDerivAt (fun s ↦ Real.exp (2 * (s - t₀)) * v 0 +
        ((Real.exp (2 * (s - t₀)) - 1) / 2) * v 1)
        (2 * (Real.exp (2 * (t - t₀)) * v 0 + ((Real.exp (2 * (t - t₀)) - 1) / 2) * v 1) +
          v 1) t := by
      refine ((hexp.mul_const (v 0)).add
        (((hexp.sub_const 1).div_const 2).mul_const (v 1))).congr_deriv ?_; ring
    rw [hasDerivAt_pi]; intro i
    fin_cases i <;> [simpa using h0; simpa using hasDerivAt_const t (v 1)]
  · simp only [ceSegSol, ite_true]
    have hexp1 : HasDerivAt (fun s ↦ Real.exp ((3 / 2 : ℝ) * (s - t₀)))
        ((3 / 2 : ℝ) * Real.exp ((3 / 2 : ℝ) * (t - t₀))) t := by
      simpa [mul_comm] using (((hasDerivAt_id t).sub_const t₀).const_mul (3 / 2 : ℝ)).exp
    have hexp2 : HasDerivAt (fun s ↦ Real.exp (-(s - t₀))) (-Real.exp (-(t - t₀))) t := by
      simpa using (((hasDerivAt_id t).sub_const t₀).neg).exp
    refine (((hexp1.const_mul ((3 * v 0 + v 1) / 5)).smul_const ![(2 : ℝ), -1]).add
      ((hexp2.const_mul ((-v 0 - 2 * v 1) / 5)).smul_const ![(1 : ℝ), -3])).congr_deriv ?_
    ext i; fin_cases i <;> simp <;> ring

private def segIndex (part : ℕ → ℝ) (t : ℝ) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, t ∈ Set.Ico (part k) (part (k + 1)) then Classical.choose h else 0

private def solStep (part : ℕ → ℝ) (σ : ℝ → Bool) (i : Fin 2) : ℕ → ℝ → Fin 2 → ℝ
  | 0, t => ceSegSol ((nets2 (σ (part 0))).pinning i) ![1, 0] (t - part 0)
  | k + 1, t => ceSegSol ((nets2 (σ (part (k + 1)))).pinning i)
      (solStep part σ i k (part (k + 1))) (t - part (k + 1))

private lemma switching_ce_exists_trajectory
    [∀ G : DirectedCommNetwork (Fin 2), DecidablePred (isLeaderReachable G)]
    (part : ℕ → ℝ) (σ : ℝ → Bool) (hpc : IsPiecewiseConstantOn part σ) :
    ∃ x : Fin 2 → ℝ → Fin 2 → ℝ,
      (∀ i : Fin 2, x i 0 - ceX0 0 = ![1, 0]) ∧
      IsSwitchingFixedGainTrajectory ceA ceB ceF ⟨nets2, σ⟩ thm1Gain
        (feedbackGainMatrix ceB ceK ceP) part ceX0 x := by
  have hpart : IsSwitchingPartition part := ((isPiecewiseConstantOn_def part σ).mp hpc).1
  obtain ⟨hpart0, hmono, _⟩ := (isSwitchingPartition_def part).mp hpart
  let e : Fin 2 → ℝ → Fin 2 → ℝ := fun i t ↦ solStep part σ i (segIndex part t) t
  let x : Fin 2 → ℝ → Fin 2 → ℝ := fun i t ↦ ceX0 t + e i t
  have he_eq : ∀ i k, ∀ s ∈ Set.Ico (part k) (part (k + 1)), e i s = solStep part σ i k s :=
    fun i k s hs ↦ by
      have hex : ∃ m : ℕ, s ∈ Set.Ico (part m) (part (m + 1)) := ⟨k, hs⟩
      have hidx : segIndex part s = k := by
        dsimp only [segIndex]; rw [dite_eq_left hex]
        exact part_Ico_unique hpart hs (Classical.choose_spec hex)
      simp [e, hidx]
  have hcont_step : ∀ i k, Continuous (solStep part σ i k) := fun i k ↦ by
    cases k <;> exact (continuous_ceSegSol _ _).comp (continuous_id.sub continuous_const)
  have he_cont : ∀ i : Fin 2, ContinuousOn (e i) (Set.Ici 0) := fun i t ht ↦ by
    obtain ⟨k, hk⟩ := exists_mem_part_Ico hpart ht
    rcases eq_or_lt_of_le hk.1 with htk | hlt
    · subst htk
      have hright : ContinuousWithinAt (e i) (Set.Ici (part k)) (part k) :=
        (hcont_step i k).continuousWithinAt.congr_of_eventuallyEq
          (Filter.eventually_of_mem (Ico_mem_nhdsGE (hmono (Nat.lt_succ_self k)))
            fun s hs ↦ he_eq i k s hs) (he_eq i k (part k) hk)
      cases k with
      | zero => rw [← hpart0]; exact hright
      | succ m =>
        have hleft : ContinuousWithinAt (e i) (Set.Iic (part (m + 1))) (part (m + 1)) := by
          rw [← continuousWithinAt_Iio_iff_Iic]
          refine (hcont_step i m).continuousWithinAt.congr_of_eventuallyEq
            (Filter.eventually_of_mem (Ioo_mem_nhdsLT (hmono (Nat.lt_succ_self m)))
              fun s hs ↦ he_eq i m s ⟨hs.1.le, hs.2⟩) ?_
          rw [he_eq i (m + 1) (part (m + 1)) hk]; simp only [solStep, sub_self, ceSegSol_zero]
        exact (continuousAt_iff_continuous_left_right.mpr ⟨hleft, hright⟩).continuousWithinAt
    · exact ((hcont_step i k).continuousAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds hlt hk.2)
          fun s hs ↦ he_eq i k s ⟨hs.1.le, hs.2⟩)).continuousWithinAt
  have hceX0 : Continuous ceX0 := continuous_pi_iff.mpr fun i ↦ by
    fin_cases i <;> dsimp only <;> simp only [ceX0_apply] <;> fun_prop
  refine ⟨x, fun i ↦ ?_, ?_⟩
  · calc x i 0 - ceX0 0 = e i 0 := add_sub_cancel_left _ _
      _ = solStep part σ i 0 0 := he_eq i 0 0 ⟨hpart0.le, hpart0 ▸ hmono Nat.zero_lt_one⟩
      _ = ![1, 0] := by simp only [solStep, hpart0, sub_self, ceSegSol_zero]
  · rw [isSwitchingFixedGainTrajectory_def]
    refine ⟨hpc, hceX0.continuousOn, fun i ↦ hceX0.continuousOn.add (he_cont i), fun k ↦ ?_⟩
    rw [isFixedGainTrajectoryOn_def]; intro t ht; refine ⟨hasDerivAt_ceX0 t, fun i ↦ ?_⟩
    have hsol : HasDerivAt (solStep part σ i k)
        (![2 * solStep part σ i k t 0 + solStep part σ i k t 1,
          if (nets2 (σ (part k))).pinning i then
            -(3 / 2 : ℝ) * (solStep part σ i k t 0 + solStep part σ i k t 1) else 0]) t := by
      cases k <;> exact hasDerivAt_ceSegSol _ _ _ t
    have heq_mem : ∀ s ∈ Set.Ioo (part k) (part (k + 1)), e i s = solStep part σ i k s :=
      fun s hs ↦ he_eq i k s ⟨hs.1.le, hs.2⟩
    have he_deriv : HasDerivAt (e i) (![2 * e i t 0 + e i t 1,
        if (nets2 (σ (part k))).pinning i then -(3 / 2 : ℝ) * (e i t 0 + e i t 1) else 0]) t := by
      rw [heq_mem t ht]
      exact hsol.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) heq_mem)
    refine ((hasDerivAt_ceX0 t).add he_deriv).congr_deriv ?_
    rw [fixedControlInput_def, SwitchingNetwork.activeGraph_def,
      neighborSyncSignal_of_edgeless (nets2 (σ (part k))) (fun _ _ ↦ rfl)
        (ceX0 t) (fun j ↦ x j t) i]
    have hrhs := ce_error_rhs (ceX0 t) (x i t) ((nets2 (σ (part k))).pinning i)
    rw [show x i t - ceX0 t = e i t from add_sub_cancel_left _ _] at hrhs
    have hEq := (eq_add_of_sub_eq' hrhs).symm
    change ceA *ᵥ ceX0 t + ceF (ceX0 t) + _ = ceA *ᵥ x i t + ceF (x i t) + ceB *ᵥ
      (thm1Gain i • (feedbackGainMatrix ceB ceK ceP *ᵥ _))
    rwa [show thm1Gain i = thm1Gain 0 from rfl]

private lemma barrier_step {u v : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hu_cont : ContinuousOn u (Set.Icc t₀ t₁)) (hv_cont : ContinuousOn v (Set.Icc t₀ t₁))
    (hu0 : 1 ≤ u t₀) (hv0 : 1 ≤ v t₀)
    (hu_deriv : ∀ t ∈ Set.Ioo t₀ t₁, HasDerivAt u (Real.exp (-(3 / 2 : ℝ) * t) * v t) t)
    (hv_deriv : ∀ t ∈ Set.Ioo t₀ t₁, 0 ≤ u t → 0 ≤ v t → ∃ d : ℝ, HasDerivAt v d t ∧ 0 ≤ d) :
    ∀ t ∈ Set.Icc t₀ t₁, 1 ≤ u t ∧ 1 ≤ v t := by
  by_contra hbad; push Not at hbad; rcases hbad with ⟨tbad, htbad, hlt⟩
  have hmin_lt : min (u tbad) (v tbad) < 1 := min_lt_iff.mpr (by
    by_cases h : 1 ≤ u tbad <;> [exact Or.inr (hlt h); exact Or.inl (not_le.mp h)])
  let c : ℝ := max (1 / 2 : ℝ) ((1 + min (u tbad) (v tbad)) / 2)
  have hc_pos : 0 < c := by positivity
  have hc_lt : c < 1 := max_lt (by norm_num) (by linarith)
  let S : Set ℝ := Set.Icc t₀ t₁ ∩ {t | u t ⊓ v t ≤ c}
  have hS_closed : IsClosed S :=
    (hu_cont.inf hv_cont).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hmin_le : u tbad ⊓ v tbad ≤ c :=
    le_max_of_le_right (by change min (u tbad) (v tbad) ≤ _; linarith)
  have hS_bdd : BddBelow S := ⟨t₀, fun _ h ↦ h.1.1⟩
  let s : ℝ := sInf S
  have hs_mem : s ∈ S := hS_closed.csInf_mem ⟨tbad, htbad, hmin_le⟩ hS_bdd
  have hs_le : min (u s) (v s) ≤ c := hs_mem.2
  have hts_lt : t₀ < s := lt_of_le_of_ne hs_mem.1.1 fun heq ↦ by
    have h1 : 1 ≤ min (u s) (v s) := heq ▸ le_min hu0 hv0; linarith
  have hpos_on : ∀ t ∈ Set.Ioo t₀ s, 0 < u t ∧ 0 < v t := fun t ht ↦ by
    have hc_min : c < min (u t) (v t) := not_le.mp fun h ↦
      absurd (csInf_le hS_bdd ⟨⟨ht.1.le, ht.2.le.trans hs_mem.1.2⟩, h⟩) (not_le.mpr ht.2)
    exact ⟨hc_pos.trans (hc_min.trans_le (min_le_left _ _)),
      hc_pos.trans (hc_min.trans_le (min_le_right _ _))⟩
  have hu_mono : MonotoneOn u (Set.Icc t₀ s) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc t₀ s)
      (hu_cont.mono (Set.Icc_subset_Icc_right hs_mem.1.2)) ?_ ?_
    · intro t ht; rw [interior_Icc] at ht
      exact (hu_deriv t ⟨ht.1, ht.2.trans_le hs_mem.1.2⟩).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Icc] at ht
      rw [(hu_deriv t ⟨ht.1, ht.2.trans_le hs_mem.1.2⟩).deriv]
      exact mul_nonneg (Real.exp_pos _).le (hpos_on t ht).2.le
  have hv_mono : MonotoneOn v (Set.Icc t₀ s) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc t₀ s)
      (hv_cont.mono (Set.Icc_subset_Icc_right hs_mem.1.2)) ?_ ?_
    · intro t ht; rw [interior_Icc] at ht; have hp := hpos_on t ht
      obtain ⟨d, hd, _⟩ := hv_deriv t ⟨ht.1, ht.2.trans_le hs_mem.1.2⟩ hp.1.le hp.2.le
      exact hd.differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Icc] at ht; have hp := hpos_on t ht
      obtain ⟨d, hd, hd0⟩ := hv_deriv t ⟨ht.1, ht.2.trans_le hs_mem.1.2⟩ hp.1.le hp.2.le
      rwa [hd.deriv]
  have hmin_ge : 1 ≤ min (u s) (v s) := le_min
    (hu0.trans (hu_mono ⟨le_rfl, hts_lt.le⟩ ⟨hts_lt.le, le_rfl⟩ hts_lt.le))
    (hv0.trans (hv_mono ⟨le_rfl, hts_lt.le⟩ ⟨hts_lt.le, le_rfl⟩ hts_lt.le))
  linarith

private lemma ce_interval_barrier
    [∀ G : DirectedCommNetwork (Fin 2), DecidablePred (isLeaderReachable G)]
    {part : ℕ → ℝ} {σ : ℝ → Bool} {x₀ : ℝ → Fin 2 → ℝ} {x : Fin 2 → ℝ → Fin 2 → ℝ}
    (hpart : IsSwitchingPartition part) (hx₀c : ContinuousOn x₀ (Set.Ici 0))
    (hxc : ∀ i : Fin 2, ContinuousOn (x i) (Set.Ici 0))
    (hstep : ∀ k : ℕ, IsFixedGainTrajectoryOn ceA ceB ceF
      (({ modeGraph := nets2, signal := σ } : SwitchingNetwork Bool (Fin 2)).activeGraph
        (part k)) thm1Gain (feedbackGainMatrix ceB ceK ceP) (Set.Ioo (part k) (part (k + 1))) x₀ x)
    (i : Fin 2) (k : ℕ)
    (hu0 : 1 ≤ Real.exp (-(part k)) * (x i (part k) - x₀ (part k)) 0)
    (hv0 : 1 ≤ Real.exp (part k / 2) *
      ((x i (part k) - x₀ (part k)) 0 + (x i (part k) - x₀ (part k)) 1)) :
    ∀ t ∈ Set.Icc (part k) (part (k + 1)),
      1 ≤ Real.exp (-t) * (x i t - x₀ t) 0 ∧
      1 ≤ Real.exp (t / 2) * ((x i t - x₀ t) 0 + (x i t - x₀ t) 1) := by
  obtain ⟨h0, hmono, _⟩ := (isSwitchingPartition_def part).mp hpart
  let e : ℝ → Fin 2 → ℝ := fun s ↦ x i s - x₀ s
  let u : ℝ → ℝ := fun s ↦ Real.exp (-s) * e s 0
  let v : ℝ → ℝ := fun s ↦ Real.exp (s / 2) * (e s 0 + e s 1)
  have hk0 : 0 ≤ part k := h0 ▸ hmono.monotone (Nat.zero_le k)
  have he_cont : ContinuousOn e (Set.Icc (part k) (part (k + 1))) :=
    ((hxc i).sub hx₀c).mono fun _ hs ↦ hk0.trans hs.1
  have hu_cont : ContinuousOn u (Set.Icc (part k) (part (k + 1))) :=
    (Real.continuous_exp.comp continuous_neg).continuousOn.mul
      ((continuous_apply 0).comp_continuousOn he_cont)
  have hv_cont : ContinuousOn v (Set.Icc (part k) (part (k + 1))) :=
    (Real.continuous_exp.comp (continuous_id.div_const 2)).continuousOn.mul
      (((continuous_apply 0).comp_continuousOn he_cont).add
        ((continuous_apply 1).comp_continuousOn he_cont))
  have hstep_k := (isFixedGainTrajectoryOn_def ceA ceB ceF _ thm1Gain
    (feedbackGainMatrix ceB ceK ceP) _ x₀ x).mp (hstep k)
  have he_deriv : ∀ s ∈ Set.Ioo (part k) (part (k + 1)),
      HasDerivAt e (![2 * e s 0 + e s 1,
        if (nets2 (σ (part k))).pinning i then -(3 / 2 : ℝ) * (e s 0 + e s 1) else 0]) s := by
    intro s hs; obtain ⟨hx₀', hxi'⟩ := hstep_k s hs
    refine ((hxi' i).fun_sub hx₀').congr_deriv ?_
    rw [fixedControlInput_def, SwitchingNetwork.activeGraph_def,
      neighborSyncSignal_of_edgeless (nets2 (σ (part k))) (fun _ _ ↦ rfl)
        (x₀ s) (fun j ↦ x j s) i]
    exact ce_error_rhs (x₀ s) (x i s) ((nets2 (σ (part k))).pinning i)
  refine barrier_step hu_cont hv_cont hu0 hv0 (fun s hs ↦ ?_) (fun s hs hus hvs ↦ ?_)
  · have hexp' : HasDerivAt (fun τ ↦ Real.exp (-τ)) (-Real.exp (-s)) s := by
      simpa using (hasDerivAt_id s).neg.exp
    refine (hexp'.fun_mul ((hasDerivAt_pi.mp (he_deriv s hs)) 0)).congr_deriv ?_
    have hE : Real.exp (-(3 / 2 : ℝ) * s) * Real.exp (s / 2) = Real.exp (-s) := by
      rw [← Real.exp_add]; congr 1; ring
    dsimp [e, v]; rw [← mul_assoc, hE]; ring
  · have hexp' : HasDerivAt (fun τ ↦ Real.exp (τ / 2)) ((1 / 2 : ℝ) * Real.exp (s / 2)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).div_const 2).exp
    have hv' := hexp'.fun_mul
      (((hasDerivAt_pi.mp (he_deriv s hs)) 0).add ((hasDerivAt_pi.mp (he_deriv s hs)) 1))
    have he0_nn : 0 ≤ e s 0 := by
      have hpos := mul_nonneg (Real.exp_pos s).le hus
      rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hpos
    by_cases hpin : (nets2 (σ (part k))).pinning i = true
    · refine ⟨Real.exp (s / 2) * e s 0, hv'.congr_deriv ?_, mul_nonneg (Real.exp_pos _).le he0_nn⟩
      simp [hpin]; ring
    · refine ⟨Real.exp (s / 2) * e s 0 + (3 / 2 : ℝ) * v s, hv'.congr_deriv ?_,
        add_nonneg (mul_nonneg (Real.exp_pos _).le he0_nn) (mul_nonneg (by norm_num) hvs)⟩
      simp [v, hpin]; ring

private lemma switching_ce_universal_divergence
    [∀ G : DirectedCommNetwork (Fin 2), DecidablePred (isLeaderReachable G)]
    (part : ℕ → ℝ) (σ : ℝ → Bool) (x₀ : ℝ → Fin 2 → ℝ) (x : Fin 2 → ℝ → Fin 2 → ℝ)
    (htraj : IsSwitchingFixedGainTrajectory ceA ceB ceF ⟨nets2, σ⟩ thm1Gain
      (feedbackGainMatrix ceB ceK ceP) part x₀ x)
    (hinit : ∀ i : Fin 2, x i 0 - x₀ 0 = ![1, 0]) :
    (∀ i : Fin 2, ∀ t ≥ 0, Real.exp t ≤ (x i t - x₀ t) 0) ∧ ¬ IsSynchronized x₀ x := by
  rcases (isSwitchingFixedGainTrajectory_def ceA ceB ceF ⟨nets2, σ⟩ thm1Gain
    (feedbackGainMatrix ceB ceK ceP) part x₀ x).mp htraj with ⟨hpc, hx₀c, hxc, hstep⟩
  have hpart : IsSwitchingPartition part := ((isPiecewiseConstantOn_def part σ).mp hpc).1
  obtain ⟨hpart0, hmono, _⟩ := (isSwitchingPartition_def part).mp hpart
  have hbound : ∀ i : Fin 2, ∀ t ≥ 0, Real.exp t ≤ (x i t - x₀ t) 0 := fun i t ht ↦ by
    have hk_uv : ∀ k : ℕ, 1 ≤ Real.exp (-(part k)) * (x i (part k) - x₀ (part k)) 0 ∧
        1 ≤ Real.exp (part k / 2) *
          ((x i (part k) - x₀ (part k)) 0 + (x i (part k) - x₀ (part k)) 1) := fun k ↦ by
      induction k with
      | zero => rw [hpart0, hinit i]; norm_num
      | succ k ih =>
        exact ce_interval_barrier hpart hx₀c hxc hstep i k ih.1 ih.2 (part (k + 1))
          ⟨(hmono (Nat.lt_succ_self k)).le, le_rfl⟩
    obtain ⟨k, hk⟩ := exists_mem_part_Ico hpart ht
    have hmul := mul_le_mul_of_nonneg_left
      (ce_interval_barrier hpart hx₀c hxc hstep i k (hk_uv k).1 (hk_uv k).2 t ⟨hk.1, hk.2.le⟩).1
      (Real.exp_pos t).le
    rwa [mul_one, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
  refine ⟨hbound, ?_⟩
  rw [isSynchronized_iff_tendsto_euclidNorm]; intro hsync
  rcases (Metric.tendsto_atTop.mp (hsync 0)) (1 / 2) (by norm_num) with ⟨N, hN⟩
  have h1 := hbound 0 (max N 0) (le_max_right _ _); have h2 := hN (max N 0) (le_max_left _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (euclidNorm_nonneg _)] at h2
  have hexp : 1 ≤ Real.exp (max N 0) := Real.one_le_exp (le_max_right _ _)
  linarith [(le_abs_self _).trans (abs_apply_le_euclidNorm (x 0 (max N 0) - x₀ (max N 0)) 0)]

private lemma augmentedReachableLaplacian_nets2
    [∀ G : DirectedCommNetwork (Fin 2), DecidablePred (isLeaderReachable G)] (p : Bool) :
    augmentedReachableLaplacian (nets2 p) = 1 ∧ Nonempty (ReachableNode (nets2 p)) ∧
      Nonempty (UnreachableNode (nets2 p)) := by
  refine ⟨augmentedReachableLaplacian_eq_one_of_edgeless (nets2 p) fun _ _ ↦ rfl,
    ⟨⟨if p then 1 else 0, (isLeaderReachable_iff _ _).mpr
      ⟨if p then 1 else 0, by simp [nets2], by rw [hasDirectedPath_def]⟩⟩⟩,
    ⟨⟨if p then 0 else 1, fun h ↦ ?_⟩⟩⟩
  rcases (isLeaderReachable_iff _ _).mp h with ⟨k, hk, hp⟩
  rw [hasDirectedPath_def] at hp
  rcases Relation.ReflTransGen.cases_head hp with heq | ⟨b, hb, _⟩
  · cases p <;> [simp only [nets2, decide_eq_true_eq, Bool.false_eq_true, ite_false] at hk heq;
      simp only [nets2, decide_eq_true_eq, ite_true] at hk heq] <;>
      exact absurd (hk.symm.trans heq) (by decide)
  · cases p <;> simp [nets2] at hb

/-- Disproof of Theorem 2 (`\label{thm3}`): there exist a probability space, disconnected
jointly connected switching family, and Markov renewal switching schedule satisfying Assumption 1,
together with a controllable elementwise-Lipschitz Hurwitz–Riccati system and unbounded reference
trajectory satisfying $\wp_\star > \frac{1 - m_c}{m_c} \wp_\diamond$ in every mode (under both
`κUnderDiam = 6/5` and the literal source formula `κUnderDiam = (6/5)⁻¹`), for which valid global
switching trajectories exist almost surely, fail asymptotic synchronization almost surely, and
every switching trajectory starting from error $(1, 0)^T$ grows at least as $e^t$. -/
theorem refute_thm3_switching_fixed_gain
    [∀ G : DirectedCommNetwork (Fin 2), DecidablePred (isLeaderReachable G)] :
    ∃ (prob : Measure (ℕ → ℝ)) (nets : Bool → DirectedCommNetwork (Fin 2)) (lam mu : ℝ)
      (σ : (ℕ → ℝ) → ℝ → Bool) (part : (ℕ → ℝ) → ℕ → ℝ)
      (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (ρ κstar : ℝ)
      (K : Matrix (Fin 1) (Fin 2) ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ)
      (κ : Fin 2 → ℝ) (x₀ : ℝ → Fin 2 → ℝ),
      SatisfiesAssumption1 prob nets lam mu σ part ∧ IsElementwiseLipschitz f ρ ∧
      A.IsControllable B ∧ IsHurwitzRiccatiPair A B κstar K P ∧ (∀ i : Fin 2, 0 < κ i) ∧
      IsUnboundedOnNonneg x₀ ∧
      (∀ p : Bool, ∃ (_ : Nonempty (ReachableNode (nets p)))
        (_ : Nonempty (UnreachableNode (nets p))) (θStar : ReachableNode (nets p) → ℝ),
        (∀ u, 0 < θStar u) ∧
        (symMat (Matrix.diagonal θStar * augmentedReachableLaplacian (nets p))).PosDef ∧
        (symMat (Matrix.diagonal θStar * augmentedReachableLaplacian (nets p)) -
          κstar • 1).PosDef ∧
        (∃ d, symMat (Matrix.diagonal θStar * augmentedReachableLaplacian (nets p)) =
          Matrix.diagonal d) ∧
        let κBarS := Finset.univ.sup' Finset.univ_nonempty (fun u : ReachableNode (nets p) ↦ κ u.1)
        let κUnderS :=
          Finset.univ.inf' Finset.univ_nonempty (fun u : ReachableNode (nets p) ↦ κ u.1)
        let θBarS := Finset.univ.sup' Finset.univ_nonempty θStar
        let θUnderS := Finset.univ.inf' Finset.univ_nonempty θStar
        let Hp := augmentedReachableLaplacian (nets p)
        let wpS := wpStar 2 ρ κBarS κUnderS θBarS θUnderS
          (maxEigenvalueSym ceP_posDef.isHermitian) (maxSingularValue Hp) (minSingularValue Hp)
        let κBarD :=
          Finset.univ.sup' Finset.univ_nonempty (fun u : UnreachableNode (nets p) ↦ κ u.1)
        let κUnderD :=
          Finset.univ.inf' Finset.univ_nonempty (fun u : UnreachableNode (nets p) ↦ κ u.1)
        let κUnderDInv :=
          Finset.univ.inf' Finset.univ_nonempty (fun u : UnreachableNode (nets p) ↦ (κ u.1)⁻¹)
        let mc := pathOperationalProb lam mu 2
        let wpD := wpDiamond κBarD κUnderD 1 1 (maxEigenvalueSym (isHermitian_symMat A)) ρ
        let wpDInv := wpDiamond κBarD κUnderDInv 1 1 (maxEigenvalueSym (isHermitian_symMat A)) ρ
        0 < wpS ∧ ((1 - mc) / mc) * wpD < wpS ∧ ((1 - mc) / mc) * wpDInv < wpS) ∧
      (∀ᵐ ω ∂prob, ∃ x : Fin 2 → ℝ → Fin 2 → ℝ,
        (∀ i : Fin 2, x i 0 - x₀ 0 = ![1, 0]) ∧
        IsSwitchingFixedGainTrajectory A B f ⟨nets, σ ω⟩ κ (feedbackGainMatrix B K P)
          (part ω) x₀ x ∧ ¬ IsSynchronized x₀ x) ∧
      (∀ (ω : ℕ → ℝ) (x : Fin 2 → ℝ → Fin 2 → ℝ),
        IsSwitchingFixedGainTrajectory A B f ⟨nets, σ ω⟩ κ (feedbackGainMatrix B K P)
          (part ω) x₀ x → (∀ i : Fin 2, x i 0 - x₀ 0 = ![1, 0]) →
        (∀ i : Fin 2, ∀ t ≥ 0, Real.exp t ≤ (x i t - x₀ t) 0) ∧ ¬ IsSynchronized x₀ x) := by
  refine ⟨prob2, nets2, 1, 1, σ2, part2, ceA, ceB, ceF, 2, 2, ceK, ceP, thm1Gain, ceX0,
    satisfiesAssumption1_nets2, isElementwiseLipschitz_ceF, isControllable_ceA_ceB,
    isHurwitzRiccatiPair_ce, fun _ ↦ by norm_num [thm1Gain], isUnboundedOnNonneg_ceX0, ?_, ?_, ?_⟩
  · intro p; obtain ⟨hH, hneR, hneU⟩ := augmentedReachableLaplacian_nets2 p
    have hdiag : Matrix.diagonal (fun _ : ReachableNode (nets2 p) ↦ (2 : ℝ)) *
        augmentedReachableLaplacian (nets2 p) = (2 : ℝ) • 1 := by
      rw [hH]; ext u v; by_cases huv : u = v <;> simp [huv]
    refine ⟨hneR, hneU, fun _ ↦ 2, fun _ ↦ by norm_num,
      by rw [hdiag, symMat_rsmul_one]; exact Matrix.posDef_diagonal_iff.mpr fun _ ↦ by norm_num,
      by rw [hdiag, symMat_rsmul_one_sub]; exact Matrix.posDef_diagonal_iff.mpr fun _ ↦ by norm_num,
      ⟨_, by rw [hdiag, symMat_rsmul_one]⟩, ?_⟩
    dsimp only [thm1Gain]; let _ := hneR
    obtain ⟨hmax, hmin⟩ := singularValues_eq_one_of_eq_one hH
    rw [Finset.sup'_const, Finset.inf'_const, Finset.sup'_const, Finset.inf'_const,
      Finset.sup'_const, Finset.inf'_const, Finset.inf'_const, hmax, hmin,
      wpStar_def, wpDiamond_def, wpDiamond_def, pathOperationalProb_def,
      maxEigenvalueSym_symMat_ceA]
    have hP := three_le_maxEigenvalueSym_ceP
    have hs : (1 : ℝ) < Real.sqrt 2 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    have hwp_lb : 16 < wpStar 2 2 (6 / 5) (6 / 5) 2 2
        (maxEigenvalueSym ceP_posDef.isHermitian) 1 1 := by rw [wpStar_def]; nlinarith
    rw [wpStar_def] at hwp_lb; refine ⟨by linarith, by norm_num; linarith, by norm_num; linarith⟩
  · have hpc_ae : ∀ᵐ ω ∂prob2, IsPiecewiseConstantOn (part2 ω) (σ2 ω) :=
      ((satisfiesAssumption1_def _ _ _ _ _ _).mp satisfiesAssumption1_nets2).2.2.2.2.1
    filter_upwards [hpc_ae] with ω hpc
    obtain ⟨x, hinit, htraj⟩ := switching_ce_exists_trajectory (part2 ω) (σ2 ω) hpc
    exact ⟨x, hinit, htraj, (switching_ce_universal_divergence (part2 ω) (σ2 ω) ceX0 x htraj
      hinit).2⟩
  · exact fun ω x htraj hinit ↦ switching_ce_universal_divergence (part2 ω) (σ2 ω) ceX0 x
      htraj hinit

end
end
end Papers.arxiv_2604_23203
