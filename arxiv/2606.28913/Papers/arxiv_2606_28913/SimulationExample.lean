module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Guo, Ji-Feng Zhang, "Distributed
   recursive binary identification under tampering and non-persistent excitation",
   arXiv:2606.28913, https://arxiv.org/abs/2606.28913. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2606_28913.Defs

import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Concrete 6-Node Simulation Network and Joint Non-Vacuity Witness

This module formalizes the concrete 6-node, 6-parameter simulation setup from Section 4 of
arXiv:2606.28913 under standard Lean axioms:
1. Network dimensions `simNodes = 6`, `simDim = 6`, threshold `simThreshold = 1`, true parameter
   `simTheta = [3, 1, -2.5, -0.5, 2, -1.5]ᵀ`, and compact convex parameter box
   `simOmega = [-4, 4]^6` (`simParamSet : ParameterSet 6` with norm bound `L = 10`).
2. Symmetric doubly stochastic tridiagonal mixing matrix `simAdjMat` on the 6-node path graph
   `simGraph` (`simCommGraph : CommunicationGraph 6` with `graphDiameter simGraph = 5`), together
   with the heterogeneous Byzantine tampering parameters `simTampering`.
3. Deterministic rank-one block-sparse regressors `simPhi` (`‖simPhi k i‖ ≤ 2`) and initial
   conditions `simP0 i = 10 I_6`, `simTheta0 i ∈ simOmega`, proving individual non-excitation at
   every node (`sim_individual_non_exciting`) contrasted with unbounded growth of the cooperative
   minimum eigenvalue `lambdaMinCooperative` (`sim_joint_cooperative_excitation`).
4. A concrete standard Borel product probability space with i.i.d. `𝒩(0, 8^2)` noises and
   independent Bernoulli tampering channels witnessing joint satisfiability of
   `StochasticModelAssumptions` (`exists_sim_joint_assumptions_witness`).
-/

namespace Papers.arxiv_2606_28913

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix NNReal

public section

/-! ### Dimensions, Parameter Vector, and Parameter Constraint Set -/

/-- Number of sensor nodes `n = 6` in the Section 4 simulation network. -/
@[expose] def simNodes : ℕ := 6

/-- Definitional unfolding of `simNodes`. -/
theorem simNodes_def : simNodes = 6 := rfl

/-- Parameter dimension `p = 6` in the Section 4 simulation network. -/
@[expose] def simDim : ℕ := 6

/-- Definitional unfolding of `simDim`. -/
theorem simDim_def : simDim = 6 := rfl

/-- Known binary comparator threshold `C = 1` in the Section 4 simulation network. -/
@[expose] def simThreshold : ℝ := 1

/-- Definitional unfolding of `simThreshold`. -/
theorem simThreshold_def : simThreshold = 1 := rfl

/-- True unknown parameter vector `θ = [3, 1, -2.5, -0.5, 2, -1.5]ᵀ ∈ ℝ^6`. -/
@[expose] noncomputable def simTheta : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![3, 1, -5 / 2, -1 / 2, 2, -3 / 2]

/-- Definitional unfolding of `simTheta`. -/
theorem simTheta_def :
    simTheta = WithLp.toLp 2 ![3, 1, -5 / 2, -1 / 2, 2, -3 / 2] :=
  rfl

/-- Coordinate evaluation of `simTheta`. -/
@[simp]
theorem simTheta_apply (j : Fin 6) :
    simTheta.ofLp j = (![3, 1, -5 / 2, -1 / 2, 2, -3 / 2] : Fin 6 → ℝ) j :=
  rfl

/-- Compact convex parameter constraint hypercube `Ω = [-4, 4]^6 ⊂ ℝ^6`. -/
@[expose] def simOmega : Set (EuclideanSpace ℝ (Fin 6)) :=
  {x | ∀ j : Fin 6, x.ofLp j ∈ Set.Icc (-4 : ℝ) 4}

/-- Definitional unfolding of `simOmega`. -/
theorem simOmega_def :
    simOmega = {x | ∀ j : Fin 6, x.ofLp j ∈ Set.Icc (-4 : ℝ) 4} :=
  rfl

/-- Membership characterization for `simOmega`. -/
@[simp]
theorem mem_simOmega_iff (x : EuclideanSpace ℝ (Fin 6)) :
    x ∈ simOmega ↔ ∀ j : Fin 6, x.ofLp j ∈ Set.Icc (-4 : ℝ) 4 :=
  Iff.rfl

private lemma simOmega_norm_le_ten {η : EuclideanSpace ℝ (Fin 6)} (hη : η ∈ simOmega) :
    ‖η‖ ≤ 10 := by
  have hsq : ‖η‖ ^ 2 ≤ (10 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcoord : ∀ j : Fin 6, ‖η.ofLp j‖ ^ 2 ≤ 16 := by
      intro j
      obtain ⟨hlo, hhi⟩ := hη j
      rw [Real.norm_eq_abs, sq_abs]
      nlinarith
    calc
      ∑ j : Fin 6, ‖η.ofLp j‖ ^ 2 ≤ ∑ _j : Fin 6, (16 : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ hcoord j
      _ = 96 := by norm_num
      _ ≤ (10 : ℝ) ^ 2 := by norm_num
  nlinarith [norm_nonneg η]

private lemma simOmega_isCompact : IsCompact simOmega := by
  refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨?_, ?_⟩
  · have heq :
        simOmega =
          ⋂ j : Fin 6, {x : EuclideanSpace ℝ (Fin 6) | x.ofLp j ∈ Set.Icc (-4 : ℝ) 4} := by
      ext x
      simp
    rw [heq]
    refine isClosed_iInter fun j ↦ isClosed_Icc.preimage ?_
    exact (continuous_apply j).comp
      ((WithLp.linearEquiv 2 ℝ (Fin 6 → ℝ)).toContinuousLinearEquiv.continuous)
  · exact isBounded_iff_forall_norm_le.mpr ⟨10, fun _ hx ↦ simOmega_norm_le_ten hx⟩

/-- Parameter constraint set `simParamSet : ParameterSet 6` on `[-4, 4]^6` with norm bound `L = 10`.
-/
def simParamSet : ParameterSet 6 where
  Ω := simOmega
  hΩ_ne := ⟨0, fun _ ↦ by simp⟩
  hΩ_compact := simOmega_isCompact
  hΩ_conv := by
    intro x hx y hy a b ha hb hab j
    obtain ⟨hx0, hx1⟩ := hx j
    obtain ⟨hy0, hy1⟩ := hy j
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Set.mem_Icc]
    exact ⟨by nlinarith, by nlinarith⟩
  L := 10
  hL_nonneg := by norm_num
  hL_bound _ hη := simOmega_norm_le_ten hη

/-- Set component of `simParamSet`. -/
@[simp]
theorem simParamSet_omega : simParamSet.Ω = simOmega := by
  dsimp [simParamSet]

/-- Norm-bound component of `simParamSet`. -/
@[simp]
theorem simParamSet_L : simParamSet.L = 10 := by
  dsimp [simParamSet]

/-- True simulation parameter `simTheta` belongs to `simOmega`. -/
theorem simTheta_mem_simOmega : simTheta ∈ simOmega := by
  intro j
  fin_cases j <;> norm_num [simTheta_apply]

/-! ### Communication Graph, Mixing Matrix, and Tampering Parameters -/

/-- Undirected 6-node path graph `0 — 1 — 2 — 3 — 4 — 5`. -/
@[expose] def simGraph : SimpleGraph (Fin 6) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun i h ↦ by omega⟩

/-- Adjacency characterization for `simGraph`. -/
@[simp]
theorem simGraph_adj_iff (i j : Fin 6) :
    simGraph.Adj i j ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val :=
  Iff.rfl

/-- Symmetric doubly stochastic tridiagonal mixing matrix `A ∈ ℝ^{6 × 6}` with boundary self-weights
`2/3`, interior self-weights `1/3`, and neighbor weights `1/3`. -/
@[expose] noncomputable def simAdjMat : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j : Fin 6 ↦
    if i = j then
      if i = 0 ∨ i = 5 then 2 / 3 else 1 / 3
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 / 3
    else 0

/-- Entrywise evaluation of `simAdjMat`. -/
@[simp]
theorem simAdjMat_apply (i j : Fin 6) :
    simAdjMat i j =
      if i = j then
        if i = 0 ∨ i = 5 then 2 / 3 else 1 / 3
      else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 / 3
      else 0 :=
  rfl

private lemma simAdjMat_isSymm : simAdjMat.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [simAdjMat]

private lemma simAdjMat_doublyStochastic : simAdjMat ∈ doublyStochastic ℝ (Fin 6) := by
  rw [mem_doublyStochastic]
  refine ⟨fun i j ↦ ?_, ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [simAdjMat]
  · ext i
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
    fin_cases i <;> norm_num [Fin.sum_univ_six, simAdjMat]
  · ext j
    simp only [Matrix.vecMul, dotProduct, Pi.one_apply, one_mul]
    fin_cases j <;> norm_num [Fin.sum_univ_six, simAdjMat]

private lemma simAdjMat_pos_iff (i j : Fin 6) :
    0 < simAdjMat i j ↔ simGraph.Adj i j ∨ i = j := by
  fin_cases i <;> fin_cases j <;> norm_num [simAdjMat, simGraph]

private lemma simGraph_reachable_zero (j : Fin 6) : simGraph.Reachable 0 j := by
  have h01 : simGraph.Adj 0 1 := by simp [simGraph]
  have h12 : simGraph.Adj 1 2 := by simp [simGraph]
  have h23 : simGraph.Adj 2 3 := by simp [simGraph]
  have h34 : simGraph.Adj 3 4 := by simp [simGraph]
  have h45 : simGraph.Adj 4 5 := by simp [simGraph]
  fin_cases j
  · exact SimpleGraph.Reachable.refl 0
  · exact h01.reachable
  · exact h01.reachable.trans h12.reachable
  · exact (h01.reachable.trans h12.reachable).trans h23.reachable
  · exact ((h01.reachable.trans h12.reachable).trans h23.reachable).trans h34.reachable
  · exact (((h01.reachable.trans h12.reachable).trans h23.reachable).trans h34.reachable).trans
      h45.reachable

private lemma simGraph_connected : simGraph.Connected where
  preconnected i j := (simGraph_reachable_zero i).symm.trans (simGraph_reachable_zero j)

/-- Connected communication network `simCommGraph : CommunicationGraph 6` for Section 4. -/
noncomputable def simCommGraph : CommunicationGraph 6 where
  G := simGraph
  A := simAdjMat
  hA_symm := simAdjMat_isSymm
  hA_ds := simAdjMat_doublyStochastic
  hA_adj := simAdjMat_pos_iff
  hG_conn := simGraph_connected

/-- Graph component of `simCommGraph`. -/
@[simp]
theorem simCommGraph_G : simCommGraph.G = simGraph := by
  dsimp [simCommGraph]

/-- Mixing-matrix component of `simCommGraph`. -/
@[simp]
theorem simCommGraph_A : simCommGraph.A = simAdjMat := by
  dsimp [simCommGraph]

private lemma simGraph_walk_val_le {u v : Fin 6} (p : simGraph.Walk u v) :
    v.val ≤ u.val + p.length := by
  induction p with
  | nil => omega
  | @cons u w v hadj p ih =>
    simp only [simGraph_adj_iff] at hadj
    simp only [SimpleGraph.Walk.length_cons]
    omega

private lemma simGraph_exists_walk_of_le {i j : Fin 6} (hij : i.val ≤ j.val) :
    ∃ p : simGraph.Walk i j, p.length = j.val - i.val := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
  induction d generalizing j with
  | zero =>
    have heq : i = j := Fin.ext (by omega)
    subst heq
    exact ⟨SimpleGraph.Walk.nil, by simp⟩
  | succ d ih =>
    let j' : Fin 6 := ⟨i.val + d, by omega⟩
    have hj' : i.val ≤ j'.val := by simp [j']
    have hj'v : j'.val = i.val + d := rfl
    obtain ⟨p, hp⟩ := ih hj' hj'v
    have hadj : simGraph.Adj j' j := by
      rw [simGraph_adj_iff]
      left
      omega
    exact ⟨p.append hadj.toWalk, by simp [hp]; omega⟩

private lemma simGraph_dist_le_of_le {i j : Fin 6} (hij : i.val ≤ j.val) :
    simGraph.dist i j ≤ j.val - i.val := by
  obtain ⟨p, hp⟩ := simGraph_exists_walk_of_le hij
  exact hp ▸ SimpleGraph.dist_le p

/-- Diameter of the 6-node path graph `simGraph` equals `5`. -/
theorem graphDiameter_simGraph : graphDiameter simGraph = 5 := by
  rw [graphDiameter_def]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun p _ ↦ ?_
    rcases le_total p.1.val p.2.val with hle | hge
    · have hd := simGraph_dist_le_of_le hle
      omega
    · rw [simGraph.dist_comm]
      have hd := simGraph_dist_le_of_le hge
      omega
  · obtain ⟨p, hp⟩ := (simGraph_connected.preconnected 0 5).exists_walk_length_eq_dist
    have hval := simGraph_walk_val_le p
    rw [hp] at hval
    have h5 : 5 ≤ simGraph.dist 0 5 := by simpa using hval
    exact h5.trans (Finset.le_sup (f := fun q : Fin 6 × Fin 6 ↦ simGraph.dist q.1 q.2)
      (Finset.mem_univ ((0 : Fin 6), (5 : Fin 6))))

/-- False-negative bit-flip probabilities `(0.15, 0.90, 0.90, 0.10, 0.15, 0.90)` across the 6 nodes.
-/
@[expose] noncomputable def simP : Fin 6 → ℝ :=
  ![3 / 20, 9 / 10, 9 / 10, 1 / 10, 3 / 20, 9 / 10]

/-- False-positive bit-flip probabilities `(0.10, 0.40, 0.80, 0.10, 0.10, 0.40)` across the 6 nodes.
-/
@[expose] noncomputable def simQ : Fin 6 → ℝ :=
  ![1 / 10, 2 / 5, 4 / 5, 1 / 10, 1 / 10, 2 / 5]

/-- Byzantine tampering parameters `simTampering : TamperingParams 6` from Section 4. -/
@[expose] noncomputable def simTampering : TamperingParams 6 where
  p := simP
  q := simQ
  hp i := by fin_cases i <;> norm_num [simP]
  hq i := by fin_cases i <;> norm_num [simQ]
  hident i := by fin_cases i <;> norm_num [simP, simQ]

/-- False-negative probability vector of `simTampering`. -/
@[simp]
theorem simTampering_p : simTampering.p = simP := rfl

/-- False-positive probability vector of `simTampering`. -/
@[simp]
theorem simTampering_q : simTampering.q = simQ := rfl

/-! ### Block-Sparse Regressors, Initial Conditions, and Cooperative Excitation -/

/-- Scalar regressor amplitude `(-1)^i (2 - (i + 2)^{-k})` at step `k` and node `i : Fin 6`. -/
@[expose] noncomputable def simPhiCoeff (k : ℕ) (i : Fin 6) : ℝ :=
  (-1 : ℝ) ^ i.val * (2 - ((i.val + 2 : ℝ)⁻¹) ^ k)

/-- Definitional unfolding of `simPhiCoeff`. -/
theorem simPhiCoeff_def (k : ℕ) (i : Fin 6) :
    simPhiCoeff k i = (-1 : ℝ) ^ i.val * (2 - ((i.val + 2 : ℝ)⁻¹) ^ k) :=
  rfl

private lemma simPhiCoeff_abs_bounds (k : ℕ) (i : Fin 6) :
    1 ≤ |simPhiCoeff k i| ∧ |simPhiCoeff k i| ≤ 2 := by
  rw [simPhiCoeff_def, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hbase_nonneg : 0 ≤ (i.val + 2 : ℝ)⁻¹ := by positivity
  have hbase_le_one : (i.val + 2 : ℝ)⁻¹ ≤ 1 := by
    rw [inv_le_one_iff₀]
    right
    linarith [Nat.cast_nonneg (α := ℝ) i.val]
  have hpow_nonneg : 0 ≤ ((i.val + 2 : ℝ)⁻¹) ^ k := pow_nonneg hbase_nonneg k
  have hpow_le_one : ((i.val + 2 : ℝ)⁻¹) ^ k ≤ 1 := pow_le_one₀ hbase_nonneg hbase_le_one
  rw [abs_of_nonneg (by linarith)]
  exact ⟨by linarith, by linarith⟩

/-- Deterministic block-sparse regressor `φ_{k,i} = (-1)^i (2 - (i + 2)^{-k}) e_i ∈ ℝ^6`. -/
@[expose] noncomputable def simPhi (k : ℕ) (i : Fin 6) : EuclideanSpace ℝ (Fin 6) :=
  simPhiCoeff k i • EuclideanSpace.single i 1

/-- Definitional unfolding of `simPhi`. -/
theorem simPhi_def (k : ℕ) (i : Fin 6) :
    simPhi k i = simPhiCoeff k i • EuclideanSpace.single i 1 :=
  rfl

/-- Coordinate evaluation of `simPhi`. -/
@[simp]
theorem simPhi_apply (k : ℕ) (i r : Fin 6) :
    (simPhi k i).ofLp r = if r = i then simPhiCoeff k i else 0 := by
  rw [simPhi_def, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Uniform Euclidean norm bound `‖simPhi k i‖ ≤ 2` across all steps `k` and nodes `i`. -/
theorem norm_simPhi_le_two (k : ℕ) (i : Fin 6) : ‖simPhi k i‖ ≤ 2 := by
  have hsingle_norm : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
    have hsq : ‖EuclideanSpace.single i (1 : ℝ)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [EuclideanSpace.single, PiLp.single_apply]
    nlinarith [norm_nonneg (EuclideanSpace.single i (1 : ℝ))]
  rw [simPhi_def, norm_smul, Real.norm_eq_abs, hsingle_norm, mul_one]
  exact (simPhiCoeff_abs_bounds k i).2

/-- Initial covariance matrix `P_{0,i} = 10 I_6` at each node `i : Fin 6`. -/
@[expose] def simP0 (_i : Fin 6) : Matrix (Fin 6) (Fin 6) ℝ :=
  (10 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ)

/-- Definitional unfolding of `simP0`. -/
theorem simP0_def (i : Fin 6) :
    simP0 i = (10 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) :=
  rfl

/-- Every initial covariance matrix `simP0 i = 10 I_6` is positive definite. -/
theorem simP0_posDef (i : Fin 6) : (simP0 i).PosDef := by
  rw [simP0_def]
  exact Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 10)

private lemma simP0_inv (i : Fin 6) :
    (simP0 i)⁻¹ = (10⁻¹ : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [simP0_def, smul_mul_smul_comm, mul_one, mul_inv_cancel₀ (by norm_num), one_smul]

/-- Initial parameter estimate `θ_{0,i} = [1, -1, 2, -2, 3, -3]ᵀ ∈ Ω` at each node `i : Fin 6`. -/
@[expose] noncomputable def simTheta0 (_i : Fin 6) : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![1, -1, 2, -2, 3, -3]

/-- Definitional unfolding of `simTheta0`. -/
theorem simTheta0_def (i : Fin 6) :
    simTheta0 i = WithLp.toLp 2 ![1, -1, 2, -2, 3, -3] :=
  rfl

/-- Every initial node estimate `simTheta0 i` lies inside the constraint box `simOmega`. -/
theorem simTheta0_mem_simOmega (i : Fin 6) : simTheta0 i ∈ simOmega := by
  intro j
  fin_cases j <;> norm_num [simTheta0_def]

private lemma isHermitian_eigenvalues₀_congr {p : ℕ}
    {A B : Matrix (Fin p) (Fin p) ℝ} (h : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (k : Fin (Fintype.card (Fin p))) :
    hA.eigenvalues₀ k = hB.eigenvalues₀ k := by
  subst h
  rfl

private lemma realMinEig_mul_norm_sq_le {p : ℕ} [NeZero p]
    {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.IsSymm) (x : EuclideanSpace ℝ (Fin p)) :
    realMinEig M * ‖x‖ ^ 2 ≤ dotProduct x.ofLp (M *ᵥ x.ofLp) := by
  rw [realMinEig_def]
  set hH : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
  let b := hH.eigenvectorBasis
  have hsum_x : x = ∑ r : Fin p, b.repr x r • b r := (b.sum_repr x).symm
  have hMx : WithLp.toLp 2 (M *ᵥ x.ofLp) =
      ∑ r : Fin p, (hH.eigenvalues r * b.repr x r) • b r := by
    conv_lhs => rw [hsum_x]
    have hlin : ∀ r : Fin p,
        WithLp.toLp 2 (M *ᵥ (b.repr x r • b r).ofLp) =
          (hH.eigenvalues r * b.repr x r) • b r := by
      intro r
      ext c
      have hev := congr_fun (hH.mulVec_eigenvectorBasis r) c
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hev ⊢
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hev]
      ring
    simp only [WithLp.ofLp_sum, Matrix.mulVec_sum, WithLp.toLp_sum, hlin]
  have hdot : dotProduct x.ofLp (M *ᵥ x.ofLp) =
      ∑ r : Fin p, hH.eigenvalues r * (b.repr x r) ^ 2 := by
    have hinner : inner ℝ x (WithLp.toLp 2 (M *ᵥ x.ofLp)) = dotProduct x.ofLp (M *ᵥ x.ofLp) := by
      simp [PiLp.inner_apply, dotProduct, mul_comm]
    rw [← hinner, hMx]
    have hsum_inner : ∀ y : EuclideanSpace ℝ (Fin p),
        inner ℝ x y = ∑ r : Fin p, b.repr x r * inner ℝ (b r) y := by
      intro y
      conv_lhs => rw [hsum_x]
      simp only [sum_inner, inner_smul_left, conj_trivial]
    rw [hsum_inner]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [inner_sum, inner_smul_right, b.inner_eq_ite, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  have hnorm : ‖x‖ ^ 2 = ∑ r : Fin p, (b.repr x r) ^ 2 := by
    rw [← b.repr.norm_map x, EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  let idxLast : Fin (Fintype.card (Fin p)) :=
    ⟨p - 1, by simp [Nat.sub_lt (NeZero.pos p) Nat.one_pos]⟩
  have heig_ge : ∀ r : Fin p, hH.eigenvalues₀ idxLast ≤ hH.eigenvalues r := by
    intro r
    change hH.eigenvalues₀ idxLast ≤
      hH.eigenvalues₀ ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm r)
    refine hH.eigenvalues₀_antitone ?_
    exact Nat.le_sub_one_of_lt
      (by simpa using ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm r).isLt)
  rw [isHermitian_eigenvalues₀_congr (symPart_of_isSymm hM) _ hH idxLast,
    hdot, hnorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (heig_ge r) (sq_nonneg _)

private lemma le_realMinEig_of_forall_le {p : ℕ} [NeZero p]
    {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.IsSymm) {c : ℝ}
    (hc : ∀ x : EuclideanSpace ℝ (Fin p), c * ‖x‖ ^ 2 ≤ dotProduct x.ofLp (M *ᵥ x.ofLp)) :
    c ≤ realMinEig M := by
  rw [realMinEig_def]
  set hH : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
  let idx0 : Fin (Fintype.card (Fin p)) :=
    ⟨p - 1, by simp [Nat.sub_lt (NeZero.pos p) Nat.one_pos]⟩
  let r0 : Fin p := Fintype.equivOfCardEq (Fintype.card_fin _) idx0
  let v : EuclideanSpace ℝ (Fin p) := hH.eigenvectorBasis r0
  have hv_norm : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.1 r0
  have hv_dot : dotProduct v.ofLp (M *ᵥ v.ofLp) = hH.eigenvalues r0 := by
    rw [hH.mulVec_eigenvectorBasis r0, dotProduct_smul, smul_eq_mul]
    have hvv : dotProduct v.ofLp v.ofLp = 1 := by
      have hn : ‖v‖ ^ 2 = 1 := by rw [hv_norm, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hn
      simpa [dotProduct, sq] using hn
    rw [hvv, mul_one]
  have hcongr : (isHermitian_symPart M).eigenvalues₀ idx0 = hH.eigenvalues r0 := by
    rw [isHermitian_eigenvalues₀_congr (symPart_of_isSymm hM) _ hH idx0]
    change hH.eigenvalues₀ idx0 =
      hH.eigenvalues₀ ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm r0)
    simp [r0]
  rw [hcongr, ← hv_dot]
  have hcv := hc v
  rw [hv_norm, one_pow, mul_one] at hcv
  exact hcv

private lemma vecMulVec_quad_form {p : ℕ} (u x : EuclideanSpace ℝ (Fin p)) :
    dotProduct x.ofLp (Matrix.vecMulVec u.ofLp u.ofLp *ᵥ x.ofLp) = (inner ℝ u x) ^ 2 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, sq]
  have hpull : ∀ r : Fin p,
      x.ofLp r * ∑ c : Fin p, u.ofLp r * u.ofLp c * x.ofLp c =
        (x.ofLp r * u.ofLp r) * ∑ c : Fin p, x.ofLp c * u.ofLp c := by
    intro r
    have h1 : (∑ c : Fin p, u.ofLp r * u.ofLp c * x.ofLp c) =
        u.ofLp r * ∑ c : Fin p, x.ofLp c * u.ofLp c := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ ↦ by ring
    rw [h1]
    ring
  simp only [hpull, ← Finset.sum_mul]

/-- Individual non-excitation: for every single node `i : Fin 6` and horizon `t : ℕ`, the
single-node cumulative information matrix `∑_{k=0}^t φ_{k,i} φ_{k,i}ᵀ` annihilates the unit
coordinate vector `e_{i+1}` (so it is singular) and has minimum eigenvalue `0`. -/
theorem sim_individual_non_exciting (i : Fin 6) (t : ℕ) :
    let W : Matrix (Fin 6) (Fin 6) ℝ :=
      ∑ k ∈ Finset.range (t + 1), Matrix.vecMulVec (simPhi k i).ofLp (simPhi k i).ofLp
    W *ᵥ Pi.single (i + 1) (1 : ℝ) = 0 ∧ ¬ IsUnit W ∧ realMinEig W = 0 := by
  intro W
  let v : Fin 6 → ℝ := Pi.single (i + 1) (1 : ℝ)
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have h1 := congr_fun h0 (i + 1)
    simp [v] at h1
  have hne_idx : i + 1 ≠ i := by fin_cases i <;> decide
  have hmul : W *ᵥ v = 0 := by
    dsimp [W]
    rw [Matrix.sum_mulVec]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    ext r
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.zero_apply]
    have hdot0 : (∑ c : Fin 6, (simPhi k i).ofLp c * v c) = 0 := by
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      by_cases hc : c = i
      · subst hc; simp [v, hne_idx.symm]
      · simp [hc]
    have hpull : (∑ c : Fin 6, (simPhi k i).ofLp r * (simPhi k i).ofLp c * v c) =
        (simPhi k i).ofLp r * ∑ c : Fin 6, (simPhi k i).ofLp c * v c := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ ↦ by ring
    rw [hpull, hdot0, mul_zero]
  have hnot_unit : ¬ IsUnit W := by
    intro hu
    have hinv : W⁻¹ * W = 1 :=
      Matrix.nonsing_inv_mul W ((Matrix.isUnit_iff_isUnit_det W).mp hu)
    refine hv_ne ?_
    calc
      v = (1 : Matrix (Fin 6) (Fin 6) ℝ) *ᵥ v := (Matrix.one_mulVec v).symm
      _ = (W⁻¹ * W) *ᵥ v := by rw [hinv]
      _ = W⁻¹ *ᵥ (W *ᵥ v) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hmul, Matrix.mulVec_zero]
  have hW_symm : W.IsSymm := by
    ext r c
    simp only [W, Matrix.transpose_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hW_psd : ∀ x : EuclideanSpace ℝ (Fin 6), 0 * ‖x‖ ^ 2 ≤ dotProduct x.ofLp (W *ᵥ x.ofLp) := by
    intro x
    rw [zero_mul]
    dsimp [W]
    rw [Matrix.sum_mulVec, dotProduct_sum]
    exact Finset.sum_nonneg fun k _ ↦ by rw [vecMulVec_quad_form]; exact sq_nonneg _
  have hle0 : realMinEig W ≤ 0 := by
    let vx : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 v
    have hvx_norm : ‖vx‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [vx, v, Pi.single_apply]
    have hbound := realMinEig_mul_norm_sq_le hW_symm vx
    have hvx_dot : dotProduct vx.ofLp (W *ᵥ vx.ofLp) = 0 := by
      change dotProduct v (W *ᵥ v) = 0; rw [hmul, dotProduct_zero]
    rw [hvx_norm, mul_one, hvx_dot] at hbound
    exact hbound
  exact ⟨hmul, hnot_unit, le_antisymm hle0 (le_realMinEig_of_forall_le hW_symm hW_psd)⟩

/-- Joint cooperative excitation: whenever `t ≥ 4` (`t + 1 ≥ graphDiameter simGraph`), the
cooperative excitation minimum eigenvalue satisfies
`λ_min^{n,t} ≥ 1 / 10 + (t - 3)`, and in particular `λ_min^{n,t} → ∞` as `t → ∞`. -/
theorem sim_joint_cooperative_excitation {Ω : Type*}
    (plant : LinearBinaryPlant Ω 6 6)
    (hφ : ∀ (k : ℕ) (i : Fin 6) (ω : Ω), plant.φ k i ω = simPhi k i)
    (ω : Ω) :
    (∀ t : ℕ, 4 ≤ t →
      1 / 10 + ((t : ℝ) - 3) ≤ lambdaMinCooperative simCommGraph plant simP0 ω t) ∧
    Tendsto (fun t : ℕ ↦ lambdaMinCooperative simCommGraph plant simP0 ω t) atTop atTop := by
  have hbound : ∀ t : ℕ, 4 ≤ t →
      1 / 10 + ((t : ℝ) - 3) ≤ lambdaMinCooperative simCommGraph plant simP0 ω t := by
    intro t ht
    rw [lambdaMinCooperative_def]
    set M : Matrix (Fin 6) (Fin 6) ℝ :=
      (∑ j : Fin 6, (simP0 j)⁻¹) +
        ∑ j : Fin 6, ∑ k ∈ Finset.range (t + 1 - (graphDiameter simCommGraph.G - 1)),
          Matrix.vecMulVec (plant.φ k j ω).ofLp (plant.φ k j ω).ofLp
    have hM_symm : M.IsSymm := by
      ext r c
      simp only [M, Matrix.transpose_apply, Matrix.add_apply, Matrix.sum_apply,
        Matrix.vecMulVec_apply, simP0_inv, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      congr 1
      · simp [eq_comm]
      · exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    refine le_realMinEig_of_forall_le hM_symm fun x ↦ ?_
    have hP0_term :
        (1 / 10 : ℝ) * ‖x‖ ^ 2 ≤ dotProduct x.ofLp ((∑ j : Fin 6, (simP0 j)⁻¹) *ᵥ x.ofLp) := by
      have hsumP0 :
          (∑ j : Fin 6, (simP0 j)⁻¹) = (6 / 10 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) := by
        simp only [simP0_inv, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        ext r c
        simp only [Matrix.smul_apply, Matrix.one_apply, nsmul_eq_mul, smul_eq_mul, mul_ite,
          mul_one, mul_zero]
        split_ifs <;> norm_num
      rw [hsumP0, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      have hxx : dotProduct x.ofLp x.ofLp = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
      rw [hxx]
      nlinarith [sq_nonneg ‖x‖]
    have hrange : t + 1 - (graphDiameter simCommGraph.G - 1) = t - 3 := by
      rw [simCommGraph_G, graphDiameter_simGraph]; omega
    have hphi_term :
        ((t : ℝ) - 3) * ‖x‖ ^ 2 ≤
          dotProduct x.ofLp
            ((∑ j : Fin 6, ∑ k ∈ Finset.range (t + 1 - (graphDiameter simCommGraph.G - 1)),
              Matrix.vecMulVec (plant.φ k j ω).ofLp (plant.φ k j ω).ofLp) *ᵥ x.ofLp) := by
      rw [hrange, Matrix.sum_mulVec, dotProduct_sum]
      have hsingle : ∀ (k : ℕ) (j : Fin 6),
          (x.ofLp j) ^ 2 ≤
            dotProduct x.ofLp
              (Matrix.vecMulVec (plant.φ k j ω).ofLp (plant.φ k j ω).ofLp *ᵥ x.ofLp) := by
        intro k j
        rw [hφ k j ω, vecMulVec_quad_form]
        have hinner : inner ℝ (simPhi k j) x = simPhiCoeff k j * x.ofLp j := by
          simp [PiLp.inner_apply, simPhi_apply, Finset.sum_ite_eq', mul_comm]
        rw [hinner, mul_pow]
        have hc1 := (simPhiCoeff_abs_bounds k j).1
        have hcsq : 1 ≤ (simPhiCoeff k j) ^ 2 := by nlinarith [sq_abs (simPhiCoeff k j)]
        nlinarith [sq_nonneg (x.ofLp j)]
      have hsum_ge :
          ∑ j : Fin 6, ∑ _k ∈ Finset.range (t - 3), (x.ofLp j) ^ 2 ≤
            ∑ j : Fin 6,
              dotProduct x.ofLp
                ((∑ k ∈ Finset.range (t - 3),
                  Matrix.vecMulVec (plant.φ k j ω).ofLp (plant.φ k j ω).ofLp) *ᵥ x.ofLp) :=
        Finset.sum_le_sum fun j _ ↦ by
          rw [Matrix.sum_mulVec, dotProduct_sum]; exact Finset.sum_le_sum fun k _ ↦ hsingle k j
      have hleft :
          ∑ j : Fin 6, ∑ _k ∈ Finset.range (t - 3), (x.ofLp j) ^ 2 = ((t : ℝ) - 3) * ‖x‖ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum,
          EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
        rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
      rwa [hleft] at hsum_ge
    dsimp [M]
    rw [Matrix.add_mulVec, dotProduct_add]
    linarith
  refine ⟨hbound, ?_⟩
  have htend : Tendsto (fun t : ℕ ↦ (1 / 10 : ℝ) + ((t : ℝ) - 3)) atTop atTop := by
    have hsub : Tendsto (fun t : ℕ ↦ (t : ℝ) + (-3 : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-3 : ℝ) tendsto_natCast_atTop_atTop
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_left atTop (1 / 10 : ℝ) hsub
  exact tendsto_atTop_mono' atTop (Filter.eventually_atTop.mpr ⟨4, hbound⟩) htend

/-! ### Joint Non-Vacuity Witness on a Standard Borel Probability Space -/

private abbrev SimIndex := ℕ × Fin 6 × Bool

private abbrev SimSpace := SimIndex → ℝ

private noncomputable def simCoordMeasure (idx : SimIndex) : Measure ℝ :=
  if idx.2.2 then gaussianReal 0 64 else volume.restrict (Set.Ioc (0 : ℝ) 1)

private instance instIsProbabilityMeasure_simCoordMeasure (idx : SimIndex) :
    IsProbabilityMeasure (simCoordMeasure idx) := by
  dsimp [simCoordMeasure]
  split_ifs
  · infer_instance
  · constructor
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    norm_num

private noncomputable def simMeasure : Measure SimSpace :=
  Measure.infinitePi simCoordMeasure

private instance instIsProbabilityMeasure_simMeasure : IsProbabilityMeasure simMeasure := by
  dsimp [simMeasure]
  infer_instance

private def simHistoryFinset (k : ℕ) : Finset SimIndex :=
  Finset.range k ×ˢ (Finset.univ ×ˢ Finset.univ)

private def simStepFinset (k : ℕ) : Finset SimIndex :=
  {k} ×ˢ (Finset.univ ×ˢ Finset.univ)

private lemma disjoint_simHistoryFinset_simStepFinset (k : ℕ) :
    Disjoint (simHistoryFinset k) (simStepFinset k) := by
  rw [Finset.disjoint_left]
  intro idx h1 h2
  simp only [simHistoryFinset, simStepFinset, Finset.mem_product, Finset.mem_range,
    Finset.mem_singleton] at h1 h2
  omega

private def simFiltration : Filtration ℕ (inferInstance : MeasurableSpace SimSpace) where
  seq k := MeasurableSpace.comap
    (fun (ω : SimSpace) (x : simHistoryFinset k) ↦ (ω x.1 : ℝ)) inferInstance
  mono' i j hij := by
    intro s ⟨t, ht, hst⟩
    let incl : simHistoryFinset i → simHistoryFinset j := fun x ↦
      ⟨x.1, by
        have hx := x.2
        simp only [simHistoryFinset, Finset.mem_product, Finset.mem_range,
          Finset.mem_univ, and_true] at hx ⊢
        exact lt_of_lt_of_le hx hij⟩
    let restrict : (simHistoryFinset j → ℝ) → (simHistoryFinset i → ℝ) := fun f x ↦ f (incl x)
    refine ⟨restrict ⁻¹' t,
      ht.preimage (measurable_pi_iff.mpr fun x ↦ measurable_pi_apply (incl x)), hst⟩
  le' k := measurable_iff_comap_le.mp
    (measurable_pi_iff.mpr fun x ↦ measurable_pi_apply x.1)

private abbrev simStepMeas (k : ℕ) : MeasurableSpace SimSpace :=
  MeasurableSpace.comap (fun (ω : SimSpace) (y : simStepFinset k) ↦ (ω y.1 : ℝ)) inferInstance

private lemma simStepMeas_le (k : ℕ) :
    simStepMeas k ≤ (inferInstance : MeasurableSpace SimSpace) :=
  measurable_iff_comap_le.mp (measurable_pi_iff.mpr fun y ↦ measurable_pi_apply y.1)

private noncomputable def simNoise (k : ℕ) (i : Fin 6) (ω : SimSpace) : ℝ :=
  ω (k, i, true)

private noncomputable def simUniform (k : ℕ) (i : Fin 6) (ω : SimSpace) : ℝ :=
  ω (k, i, false)

private noncomputable def simUntampered (k : ℕ) (i : Fin 6) (ω : SimSpace) : ℝ :=
  if inner ℝ (simPhi k i) simTheta + simNoise k i ω ≤ simThreshold then 1 else 0

private noncomputable def simTampered (k : ℕ) (i : Fin 6) (ω : SimSpace) : ℝ :=
  if simUntampered k i ω = 1 then
    if simUniform k i ω ≤ 1 - simP i then 1 else 0
  else
    if simUniform k i ω ≤ simQ i then 1 else 0

private noncomputable def simPlant : LinearBinaryPlant SimSpace 6 6 where
  θ := simTheta
  C := simThreshold
  φ k i _ := simPhi k i
  w := simNoise
  s0 := simUntampered
  s := simTampered
  hs0_def _ _ _ := rfl
  hs_bit k i ω := by
    dsimp [simTampered]
    split_ifs <;> simp

private noncomputable def simFMin : ℝ :=
  (√(2 * Real.pi * 64))⁻¹ * Real.exp (-441 / 128)

private lemma simFMin_pos : 0 < simFMin := by
  dsimp [simFMin]
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) (Real.exp_pos _)

private lemma simFMin_le_gaussianPDFReal {x : ℝ}
    (hx : x ∈ Set.Icc (simThreshold - 10 * 2) (simThreshold + 10 * 2)) :
    simFMin ≤ gaussianPDFReal 0 64 x := by
  rw [simFMin, gaussianPDFReal_def]
  simp only [NNReal.coe_ofNat, sub_zero]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  obtain ⟨hlo, hhi⟩ := hx
  rw [simThreshold_def] at hlo hhi
  have hxsq : x ^ 2 ≤ 441 := by nlinarith
  linarith

private lemma simMeasure_iIndepFun :
    iIndepFun (fun (idx : SimIndex) (ω : SimSpace) ↦ ω idx) simMeasure :=
  iIndepFun_infinitePi fun _ ↦ measurable_id

private lemma indep_simFiltration_step (k : ℕ) :
    Indep (simFiltration k) (simStepMeas k) simMeasure := by
  have hfin := simMeasure_iIndepFun.indepFun_finset (simHistoryFinset k) (simStepFinset k)
    (disjoint_simHistoryFinset_simStepFinset k) (fun _ ↦ measurable_pi_apply _)
  exact (IndepFun_iff_Indep _ _ simMeasure).mp hfin

private lemma measurable_step_coord {k : ℕ} (i : Fin 6) (b : Bool) :
    Measurable[simStepMeas k] (fun ω : SimSpace ↦ ω (k, i, b)) := by
  let y : simStepFinset k := ⟨(k, i, b), by simp [simStepFinset]⟩
  exact (measurable_pi_apply (X := fun _ : simStepFinset k ↦ ℝ) y).comp (comap_measurable _)

private lemma measurable_succ_coord {k : ℕ} (i : Fin 6) (b : Bool) :
    Measurable[simFiltration (k + 1)] (fun ω : SimSpace ↦ ω (k, i, b)) := by
  let x : simHistoryFinset (k + 1) := ⟨(k, i, b), by simp [simHistoryFinset]⟩
  exact (measurable_pi_apply (X := fun _ : simHistoryFinset (k + 1) ↦ ℝ) x).comp
    (comap_measurable _)

private lemma simMeasure_map_coord (idx : SimIndex) :
    simMeasure.map (fun ω : SimSpace ↦ ω idx) = simCoordMeasure idx :=
  Measure.infinitePi_map_eval simCoordMeasure idx

private lemma simMeasure_real_uniform_le {k : ℕ} (i : Fin 6) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    simMeasure.real {ω : SimSpace | simUniform k i ω ≤ a} = a := by
  have hset : {ω : SimSpace | simUniform k i ω ≤ a} =
      (fun ω : SimSpace ↦ ω (k, i, false)) ⁻¹' Set.Iic a := rfl
  have hinter : Set.Iic a ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 a := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans ha.2⟩⟩
  rw [hset, measureReal_def, ← Measure.map_apply (measurable_pi_apply _) measurableSet_Iic,
    simMeasure_map_coord, simCoordMeasure]
  simp only [Bool.false_eq_true, ↓reduceIte, Measure.restrict_apply measurableSet_Iic,
    hinter, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal ha.1]

private lemma simUntampered_eq_one_iff (k : ℕ) (i : Fin 6) (ω : SimSpace) :
    simUntampered k i ω = 1 ↔ ω (k, i, true) ≤ simThreshold - inner ℝ (simPhi k i) simTheta := by
  dsimp [simUntampered, simNoise]
  by_cases h : inner ℝ (simPhi k i) simTheta + ω (k, i, true) ≤ simThreshold
  · simp only [h, ↓reduceIte, true_iff]
    linarith
  · simp only [h, ↓reduceIte, zero_ne_one, false_iff, not_le]
    linarith

private lemma simMeasure_real_untampered_eq_one (k : ℕ) (i : Fin 6) :
    simMeasure.real {ω : SimSpace | simUntampered k i ω = 1} =
      cdf (gaussianReal 0 64) (simThreshold - inner ℝ (simPhi k i) simTheta) := by
  let c : ℝ := simThreshold - inner ℝ (simPhi k i) simTheta
  have hset : {ω : SimSpace | simUntampered k i ω = 1} =
      (fun ω : SimSpace ↦ ω (k, i, true)) ⁻¹' Set.Iic c := by
    ext ω
    exact simUntampered_eq_one_iff k i ω
  rw [hset, measureReal_def, ← Measure.map_apply (measurable_pi_apply _) measurableSet_Iic,
    simMeasure_map_coord, simCoordMeasure]
  simp only [↓reduceIte, ← measureReal_def, ← cdf_eq_real, c]

private lemma simMeasure_real_untampered_ne_one (k : ℕ) (i : Fin 6) :
    simMeasure.real {ω : SimSpace | simUntampered k i ω ≠ 1} =
      1 - cdf (gaussianReal 0 64) (simThreshold - inner ℝ (simPhi k i) simTheta) := by
  have hmeas : MeasurableSet {ω : SimSpace | simUntampered k i ω = 1} := by
    refine measurableSet_eq_fun ?_ measurable_const
    refine Measurable.ite (measurableSet_le ?_ measurable_const) measurable_const measurable_const
    exact measurable_const.add (measurable_pi_apply _)
  have hcompl : {ω : SimSpace | simUntampered k i ω ≠ 1} =
      {ω : SimSpace | simUntampered k i ω = 1}ᶜ := rfl
  have hsum := measureReal_add_measureReal_compl (μ := simMeasure) hmeas
  rw [probReal_univ] at hsum
  rw [hcompl, ← simMeasure_real_untampered_eq_one]
  linarith

private lemma simMeasure_real_tampered_eq_one (k : ℕ) (i : Fin 6) :
    simMeasure.real {ω : SimSpace | simTampered k i ω = 1} =
      (1 - (simP i + simQ i)) *
          cdf (gaussianReal 0 64) (simThreshold - inner ℝ (simPhi k i) simTheta) +
        simQ i := by
  let A : Set SimSpace := {ω | simUntampered k i ω = 1}
  let B1 : Set SimSpace := {ω | simUniform k i ω ≤ 1 - simP i}
  let B0 : Set SimSpace := {ω | simUniform k i ω ≤ simQ i}
  have hdecomp : {ω : SimSpace | simTampered k i ω = 1} = (A ∩ B1) ∪ (Aᶜ ∩ B0) := by
    ext ω
    simp only [Set.mem_ofPred_eq, simTampered, A, B1, B0, Set.mem_union, Set.mem_inter_iff,
      Set.mem_compl_iff]
    by_cases hA : simUntampered k i ω = 1 <;>
      by_cases hB1 : simUniform k i ω ≤ 1 - simP i <;>
      by_cases hB0 : simUniform k i ω ≤ simQ i <;>
      simp [hA, hB1, hB0]
  have hA_meas : MeasurableSet A := by
    refine measurableSet_eq_fun ?_ measurable_const
    refine Measurable.ite (measurableSet_le ?_ measurable_const) measurable_const measurable_const
    exact measurable_const.add (measurable_pi_apply _)
  have hB1_meas : MeasurableSet B1 := measurableSet_le (measurable_pi_apply _) measurable_const
  have hB0_meas : MeasurableSet B0 := measurableSet_le (measurable_pi_apply _) measurable_const
  have hdisj : Disjoint (A ∩ B1) (Aᶜ ∩ B0) :=
    Disjoint.mono Set.inter_subset_left Set.inter_subset_left disjoint_compl_right
  have hind_coords : IndepFun (fun ω : SimSpace ↦ ω (k, i, true))
      (fun ω : SimSpace ↦ ω (k, i, false)) simMeasure :=
    simMeasure_iIndepFun.indepFun (by simp)
  have hA_comap :
      MeasurableSet[MeasurableSpace.comap (fun ω : SimSpace ↦ ω (k, i, true)) inferInstance] A := by
    let c : ℝ := simThreshold - inner ℝ (simPhi k i) simTheta
    refine ⟨Set.Iic c, measurableSet_Iic, ?_⟩
    ext ω
    exact (simUntampered_eq_one_iff k i ω).symm
  have hB1_comap :
      MeasurableSet[MeasurableSpace.comap (fun ω : SimSpace ↦ ω (k, i, false)) inferInstance]
        B1 :=
    ⟨Set.Iic (1 - simP i), measurableSet_Iic, rfl⟩
  have hB0_comap :
      MeasurableSet[MeasurableSpace.comap (fun ω : SimSpace ↦ ω (k, i, false)) inferInstance]
        B0 :=
    ⟨Set.Iic (simQ i), measurableSet_Iic, rfl⟩
  have hind_AB1 : IndepSet A B1 simMeasure :=
    ((IndepFun_iff_Indep _ _ simMeasure).mp hind_coords).indepSet_of_measurableSet
      hA_comap hB1_comap
  have hind_AcB0 : IndepSet Aᶜ B0 simMeasure :=
    ((IndepFun_iff_Indep _ _ simMeasure).mp hind_coords).indepSet_of_measurableSet
      hA_comap.compl hB0_comap
  have hp_mem : 1 - simP i ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨hp0, hp1⟩ := simTampering.hp i
    dsimp [simTampering] at hp0 hp1
    exact ⟨by linarith, by linarith⟩
  have hq_mem : simQ i ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨hq0, hq1⟩ := simTampering.hq i
    dsimp [simTampering] at hq0 hq1
    exact ⟨hq0, hq1.le⟩
  have hAB1_real : simMeasure.real (A ∩ B1) = simMeasure.real A * simMeasure.real B1 := by
    rw [measureReal_def, hind_AB1.measure_inter_eq_mul, ENNReal.toReal_mul, ← measureReal_def,
      ← measureReal_def]
  have hAcB0_real : simMeasure.real (Aᶜ ∩ B0) = simMeasure.real Aᶜ * simMeasure.real B0 := by
    rw [measureReal_def, hind_AcB0.measure_inter_eq_mul, ENNReal.toReal_mul, ← measureReal_def,
      ← measureReal_def]
  have hA_real : simMeasure.real A =
      cdf (gaussianReal 0 64) (simThreshold - inner ℝ (simPhi k i) simTheta) :=
    simMeasure_real_untampered_eq_one k i
  have hAc_real : simMeasure.real Aᶜ =
      1 - cdf (gaussianReal 0 64) (simThreshold - inner ℝ (simPhi k i) simTheta) :=
    simMeasure_real_untampered_ne_one k i
  rw [hdecomp, measureReal_union hdisj (hA_meas.compl.inter hB0_meas), hAB1_real, hAcB0_real,
    hA_real, hAc_real, simMeasure_real_uniform_le i hp_mem, simMeasure_real_uniform_le i hq_mem]
  ring

private lemma condExp_step_indicator_eq_real {k : ℕ} {E : Set SimSpace}
    (hE : MeasurableSet[simStepMeas k] E) :
    simMeasure[E.indicator fun _ ↦ (1 : ℝ) | simFiltration k] =ᵐ[simMeasure]
      fun _ ↦ simMeasure.real E := by
  have hsm : StronglyMeasurable[simStepMeas k] (E.indicator fun _ ↦ (1 : ℝ)) :=
    stronglyMeasurable_const.indicator hE
  filter_upwards [condExp_indep_eq (simStepMeas_le k) (simFiltration.le k) hsm
    (indep_simFiltration_step k).symm] with ω hω
  rw [hω, integral_indicator_const (1 : ℝ) (simStepMeas_le k E hE), smul_eq_mul, mul_one,
    measureReal_def]

private lemma simPlant_hs0_condExp (k : ℕ) (i : Fin 6) :
    simMeasure[simPlant.s0 k i | simFiltration k] =ᵐ[simMeasure]
      fun _ ↦ cdf (gaussianReal 0 64) (simThreshold - inner ℝ (simPhi k i) simTheta) := by
  let A : Set SimSpace := {ω | simUntampered k i ω = 1}
  have hs0_ind : simPlant.s0 k i = A.indicator fun _ ↦ (1 : ℝ) := by
    ext ω
    by_cases h : inner ℝ (simPhi k i) simTheta + simNoise k i ω ≤ simThreshold <;>
      simp [simPlant, simUntampered, A, h]
  have hA_step : MeasurableSet[simStepMeas k] A :=
    measurableSet_eq_fun (Measurable.ite (measurableSet_le
      (measurable_const.add (measurable_step_coord i true)) measurable_const)
      measurable_const measurable_const) measurable_const
  rw [hs0_ind, ← simMeasure_real_untampered_eq_one]
  exact condExp_step_indicator_eq_real hA_step

private lemma simPlant_hs_condExp (k : ℕ) (i : Fin 6) :
    simMeasure[simPlant.s k i | simFiltration k] =ᵐ[simMeasure]
      fun _ ↦
        (1 - (simTampering.p i + simTampering.q i)) *
            cdf (gaussianReal 0 64) (simThreshold - inner ℝ (simPhi k i) simTheta) +
          simTampering.q i := by
  let S : Set SimSpace := {ω | simTampered k i ω = 1}
  have hs_ind : simPlant.s k i = S.indicator fun _ ↦ (1 : ℝ) := by
    ext ω
    by_cases h1 : simUntampered k i ω = 1 <;>
      by_cases h2 : simUniform k i ω ≤ 1 - simP i <;>
      by_cases h3 : simUniform k i ω ≤ simQ i <;>
      simp [simPlant, simTampered, S, h1, h2, h3]
  have hS_step : MeasurableSet[simStepMeas k] S := by
    refine measurableSet_eq_fun ?_ measurable_const
    have hcond : Measurable[simStepMeas k] (simUntampered k i) :=
      Measurable.ite (measurableSet_le (measurable_const.add (measurable_step_coord i true))
        measurable_const) measurable_const measurable_const
    refine Measurable.ite (measurableSet_eq_fun hcond measurable_const) ?_ ?_
    · exact Measurable.ite (measurableSet_le (measurable_step_coord i false) measurable_const)
        measurable_const measurable_const
    · exact Measurable.ite (measurableSet_le (measurable_step_coord i false) measurable_const)
        measurable_const measurable_const
  rw [hs_ind, simTampering_p, simTampering_q, ← simMeasure_real_tampered_eq_one]
  exact condExp_step_indicator_eq_real hS_step

private lemma simPlant_hw_condIndep (k : ℕ) :
    ProbabilityTheory.iCondIndepFun (simFiltration k) (simFiltration.le k) (simPlant.w k)
      simMeasure := by
  rw [iCondIndepFun_iff (simFiltration k) (simFiltration.le k)
    (fun _ : Fin 6 ↦ (inferInstance : MeasurableSpace ℝ)) (simPlant.w k)
    (fun i ↦ measurable_pi_apply (k, i, true)) simMeasure]
  intro s g hg
  have hg_step : ∀ i ∈ s, MeasurableSet[simStepMeas k] (g i) := by
    intro i hi
    rcases hg i hi with ⟨B, hB, hBg⟩
    rw [← hBg]
    exact (measurable_step_coord i true) hB
  have hi_w : iIndepFun (fun i : Fin 6 ↦ simPlant.w k i) simMeasure :=
    simMeasure_iIndepFun.precomp (g := fun i : Fin 6 ↦ (k, i, true))
      (fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).1)
  have hprod : simMeasure.real (⋂ i ∈ s, g i) = ∏ i ∈ s, simMeasure.real (g i) := by
    let B : Fin 6 → Set ℝ := fun i ↦ if hi : i ∈ s then (hg i hi).choose else Set.univ
    have hB_meas : ∀ i ∈ s, MeasurableSet (B i) := fun i hi ↦ by
      simp only [B, hi, ↓reduceDIte]; exact (hg i hi).choose_spec.1
    have hB_eq : ∀ i ∈ s, simPlant.w k i ⁻¹' B i = g i := fun i hi ↦ by
      simp only [B, hi, ↓reduceDIte]; exact (hg i hi).choose_spec.2
    have hinter_eq : (⋂ i ∈ s, g i) = ⋂ i ∈ s, simPlant.w k i ⁻¹' B i :=
      Set.iInter₂_congr fun i hi ↦ (hB_eq i hi).symm
    simp only [measureReal_def, hinter_eq]
    rw [(iIndepFun_iff_measure_inter_preimage_eq_mul.mp hi_w) s (sets := B) hB_meas,
      ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun i hi ↦ by rw [hB_eq i hi]
  have hall_terms :
      ∀ᵐ ω ∂simMeasure, ∀ i ∈ s,
        simMeasure[(g i).indicator fun _ ↦ (1 : ℝ) | simFiltration k] ω = simMeasure.real (g i) :=
    (ae_ball_iff s.countable_toSet).mpr fun i hi ↦ condExp_step_indicator_eq_real (hg_step i hi)
  filter_upwards [condExp_step_indicator_eq_real (Finset.measurableSet_biInter s hg_step),
    hall_terms] with ω h1 h2
  simp only [Finset.prod_apply]
  rw [h1, hprod]
  exact Finset.prod_congr rfl fun i hi ↦ (h2 i hi).symm

private noncomputable def simAssumptions :
    StochasticModelAssumptions simMeasure simFiltration simCommGraph simTampering simParamSet
      simPlant where
  hθ_mem := simTheta_mem_simOmega
  M := 2
  hM_pos := by norm_num
  hφ_meas _ _ := stronglyMeasurable_const
  hφ_bound := ae_of_all _ fun _ k i ↦ norm_simPhi_le_two k i
  F _ _ _ x := cdf (gaussianReal 0 64) x
  f _ _ _ x := gaussianPDFReal 0 64 x
  fMin := simFMin
  hfMin_pos := simFMin_pos
  Lθ := 10
  hL_le := le_rfl
  hF_deriv _ _ _ x :=
    TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 (by norm_num : (64 : ℝ≥0) ≠ 0) x
  hF_range _ _ _ x := ⟨cdf_nonneg (gaussianReal 0 64) x, cdf_le_one (gaussianReal 0 64) x⟩
  hf_lower _ _ _ _ hx := simFMin_le_gaussianPDFReal hx
  hw_condIndep := simPlant_hw_condIndep
  hw_meas k i := (measurable_succ_coord i true).stronglyMeasurable
  hs0_meas k i := by
    refine Measurable.stronglyMeasurable ?_
    refine Measurable.ite (measurableSet_le ?_ measurable_const) measurable_const measurable_const
    exact measurable_const.add (measurable_succ_coord i true)
  hs_meas k i := by
    refine Measurable.stronglyMeasurable ?_
    have hcond : Measurable[simFiltration (k + 1)] (simUntampered k i) :=
      Measurable.ite (measurableSet_le (measurable_const.add (measurable_succ_coord i true))
        measurable_const) measurable_const measurable_const
    refine Measurable.ite (measurableSet_eq_fun hcond measurable_const) ?_ ?_
    · exact Measurable.ite (measurableSet_le (measurable_succ_coord i false) measurable_const)
        measurable_const measurable_const
    · exact Measurable.ite (measurableSet_le (measurable_succ_coord i false) measurable_const)
        measurable_const measurable_const
  hF_meas _ _ _ := stronglyMeasurable_const
  hs0_condExp := simPlant_hs0_condExp
  hs_condExp := simPlant_hs_condExp

/-- Intended-domain joint non-vacuity witness for the Section 4 simulation setup: there exist a
standard Borel probability space `(Ω, ℱ, μ)` and a linear-threshold binary sensing plant with
true parameter `simTheta`, threshold `simThreshold`, deterministic block-sparse regressors
`simPhi`, i.i.d. `𝒩(0, 8^2)` additive noises, and Byzantine tampering parameters `simTampering`
satisfying `StochasticModelAssumptions` jointly with `simCommGraph`, `simTampering`, and
`simParamSet` (`Lθ = simParamSet.L = 10`). -/
theorem exists_sim_joint_assumptions_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ ‹MeasurableSpace Ω›)
      (plant : LinearBinaryPlant Ω 6 6)
      (assump : StochasticModelAssumptions μ ℱ simCommGraph simTampering simParamSet plant),
      plant.θ = simTheta ∧
      plant.C = simThreshold ∧
      (∀ (k : ℕ) (i : Fin 6) (ω : Ω), plant.φ k i ω = simPhi k i) ∧
      (∀ (k : ℕ) (i : Fin 6), Measure.map (plant.w k i) μ = gaussianReal 0 64) ∧
      ProbabilityTheory.iIndepFun (fun ki : ℕ × Fin 6 ↦ plant.w ki.1 ki.2) μ ∧
      assump.Lθ = simParamSet.L := by
  refine ⟨SimSpace, inferInstance, inferInstance, simMeasure, inferInstance, simFiltration,
    simPlant, simAssumptions, rfl, rfl, fun _ _ _ ↦ rfl, fun k i ↦ ?_, ?_, rfl⟩
  · exact simMeasure_map_coord (k, i, true)
  · exact simMeasure_iIndepFun.precomp (g := fun ki : ℕ × Fin 6 ↦ (ki.1, ki.2, true))
      (fun _ _ h ↦ Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1)

end

end Papers.arxiv_2606_28913
