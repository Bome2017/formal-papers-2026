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
public import Papers.arxiv_2604_23203.NetworkTransformation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Simulation Models and Communication Topologies

Formalizes the dynamical models, controllability and Lipschitz properties, and communication
network topologies of the two numerical studies in Haotian Xu, Bohui Wang, Shuai Liu, Chao Shen,
Xiangyu Meng, and Guanghui Wen, *A Network Transformation Mapping Approach to Synchronization of
Multi-Agent Systems With Disconnected Switching Topologies* (`arXiv:2604.23203`). Proved under
standard Lean axioms.

## Source correspondence

- **Section 6.1** (`\label{sec5.1}`, `IEEE_TAC2022-V2.tex:809-835`): 30-agent one-link manipulator
  dynamics (`\label{sys-simu}`), controllability of `(sim1A, sim1B)`, elementwise Lipschitz bound
  `IsElementwiseLipschitz sim1F (1 / 4)`, healthy 30-node communication topology (`\label{network}`,
  `network2.pdf` panel a), leader-rooted spanning tree, and nonsingular M-matrix property of the
  augmented Laplacian.
- **Section 6.2** (`\label{sec5.2}`, `IEEE_TAC2022-V2.tex:860-883`): 4-agent multi-motor synchronous
  control system (`sim2A`, `sim2B`, `sim2F`), controllability of `(sim2A, sim2B)`, failure of the
  global elementwise Lipschitz condition for `sim2F`, 6-mode switching topology family
  (`\label{graph}`, `graph.pdf`), real-time disconnectedness with complete union network, and joint
  connectivity with the directed path condition under dwell-1 periodic switching.
-/

namespace Papers.arxiv_2604_23203

open Filter Matrix BigOperators

public section

noncomputable section

/-! ### 1. One-Link Manipulator Multi-Agent Model and 30-Agent Network -/

/-- State matrix $A \in \mathbb{R}^{4 \times 4}$ for the one-link manipulator dynamics. -/
def sim1A : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 1, 0;
     0, 0, 0, 1;
     -113 / 100, 133 / 100, -1 / 10, 0;
     333 / 100, -5, 0, 7 / 25]

/-- Input matrix $B \in \mathbb{R}^{4 \times 2}$ for the one-link manipulator dynamics. -/
def sim1B : Matrix (Fin 4) (Fin 2) ℝ :=
  !![0, 0;
     1, 0;
     0, 0;
     0, 1]

/-- Nonlinear vector field $f(x) = [0, 0, 1/5, \frac{1}{2} \cos(x_2 / 2)]^T$ for the one-link
manipulator dynamics. -/
def sim1F (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![0, 0, 1 / 5, (1 / 2) * Real.cos (x 1 / 2)]

/-- Coordinate evaluation of `sim1F`. -/
@[simp]
theorem sim1F_apply (x : Fin 4 → ℝ) :
    sim1F x = ![0, 0, 1 / 5, (1 / 2) * Real.cos (x 1 / 2)] := by
  rfl

/-- The one-link manipulator matrix pair `(sim1A, sim1B)` is controllable. -/
theorem isControllable_sim1A_sim1B : sim1A.IsControllable sim1B := by
  rw [Matrix.isControllable_iff, eq_top_iff]
  intro v _
  have he1 : (![0, 1, 0, 0] : Fin 4 → ℝ) ∈ sim1A.reachableSubmodule sim1B := by
    convert Matrix.pow_mul_mulVec_mem_reachableSubmodule sim1A sim1B 0 ![1, 0] using 1
    ext i; fin_cases i <;> simp [sim1B, Function.comp_apply]
  have he3 : (![0, 0, 0, 1] : Fin 4 → ℝ) ∈ sim1A.reachableSubmodule sim1B := by
    convert Matrix.pow_mul_mulVec_mem_reachableSubmodule sim1A sim1B 0 ![0, 1] using 1
    ext i; fin_cases i <;> simp [sim1B, Function.comp_apply]
  have hv1 : (sim1A ^ 1 * sim1B) *ᵥ ![1, 0] ∈ sim1A.reachableSubmodule sim1B :=
    Matrix.pow_mul_mulVec_mem_reachableSubmodule sim1A sim1B 1 ![1, 0]
  have he2 : (![0, 0, 1, 0] : Fin 4 → ℝ) ∈ sim1A.reachableSubmodule sim1B := by
    have hcomb := Submodule.smul_mem (sim1A.reachableSubmodule sim1B) (100 / 133 : ℝ)
      (Submodule.add_mem _ hv1 (Submodule.smul_mem _ (5 : ℝ) he3))
    convert hcomb using 1
    ext i; fin_cases i <;> simp [sim1A, sim1B, Matrix.vecHead, Matrix.vecTail]
  have hAe2 : sim1A *ᵥ (![0, 0, 1, 0] : Fin 4 → ℝ) ∈ sim1A.reachableSubmodule sim1B :=
    Matrix.map_mulVecLin_reachableSubmodule_le sim1A sim1B ⟨![0, 0, 1, 0], he2, rfl⟩
  have he0 : (![1, 0, 0, 0] : Fin 4 → ℝ) ∈ sim1A.reachableSubmodule sim1B := by
    have hcomb := Submodule.add_mem (sim1A.reachableSubmodule sim1B) hAe2
      (Submodule.smul_mem _ (1 / 10 : ℝ) he2)
    convert hcomb using 1
    ext i; fin_cases i <;> simp [sim1A, Function.comp_apply]; norm_num
  have hv_eq : v = v 0 • (![1, 0, 0, 0] : Fin 4 → ℝ) + v 1 • (![0, 1, 0, 0] : Fin 4 → ℝ) +
      v 2 • (![0, 0, 1, 0] : Fin 4 → ℝ) + v 3 • (![0, 0, 0, 1] : Fin 4 → ℝ) := by
    ext i; fin_cases i <;> simp
  rw [hv_eq]
  exact Submodule.add_mem _
    (Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.smul_mem _ _ he0) (Submodule.smul_mem _ _ he1))
      (Submodule.smul_mem _ _ he2))
    (Submodule.smul_mem _ _ he3)

private lemma abs_cos_sub_cos_le_abs (a b : ℝ) : |Real.cos a - Real.cos b| ≤ |a - b| := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Real.cos (fun t ↦ -Real.sin t) hab
      Real.continuous_cos.continuousOn (fun t _ ↦ Real.hasDerivAt_cos t)
    have hslope : Real.cos b - Real.cos a = -Real.sin c * (b - a) :=
      (div_eq_iff (sub_ne_zero.mpr hab.ne')).mp hc.symm
    rw [abs_sub_comm, hslope, abs_mul, abs_neg, abs_sub_comm]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one c)
  · simp
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Real.cos (fun t ↦ -Real.sin t) hba
      Real.continuous_cos.continuousOn (fun t _ ↦ Real.hasDerivAt_cos t)
    have hslope : Real.cos a - Real.cos b = -Real.sin c * (a - b) :=
      (div_eq_iff (sub_ne_zero.mpr hba.ne')).mp hc.symm
    rw [hslope, abs_mul, abs_neg]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one c)

/-- The one-link manipulator nonlinearity `sim1F` satisfies the elementwise Lipschitz condition
with constant `1 / 4`. -/
theorem isElementwiseLipschitz_sim1F : IsElementwiseLipschitz sim1F (1 / 4) := by
  have h4 : (0 : ℝ) ≤ 1 / 4 := by norm_num
  refine (isElementwiseLipschitz_def sim1F (1 / 4)).mpr ⟨h4, fun x y k ↦ ?_⟩
  fin_cases k <;> dsimp only
  · suffices 0 ≤ euclidNorm (x - y) by simpa [sim1F_apply]
    exact euclidNorm_nonneg (x - y)
  · suffices 0 ≤ euclidNorm (x - y) by simpa [sim1F_apply]
    exact euclidNorm_nonneg (x - y)
  · suffices 0 ≤ euclidNorm (x - y) by simpa [sim1F_apply]
    exact euclidNorm_nonneg (x - y)
  · have h3 : |sim1F x 3 - sim1F y 3| ≤ (1 / 4) * |(x - y) 1| := by
      suffices |2⁻¹ * Real.cos (x 1 / 2) - 2⁻¹ * Real.cos (y 1 / 2)| ≤ (1 / 4) * |(x - y) 1| by
        simpa [sim1F_apply]
      rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
      calc 2⁻¹ * |Real.cos (x 1 / 2) - Real.cos (y 1 / 2)|
          ≤ 2⁻¹ * |x 1 / 2 - y 1 / 2| :=
            mul_le_mul_of_nonneg_left (abs_cos_sub_cos_le_abs _ _) (by norm_num)
        _ = (1 / 4) * |(x - y) 1| := by
            simp only [Pi.sub_apply]
            rw [show x 1 / 2 - y 1 / 2 = (1 / 2) * (x 1 - y 1) by ring, abs_mul,
              abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
            ring
    exact h3.trans (mul_le_mul_of_nonneg_left (abs_apply_le_euclidNorm (x - y) 1) h4)

/-- Directed follower edge list for `sim1HealthyNet` (`\label{network}`). -/
def sim1Edges : List (Fin 30 × Fin 30) :=
  [(1, 0), (2, 0), (14, 1), (3, 2), (4, 2), (5, 2), (6, 4), (7, 4), (28, 6),
   (13, 14), (11, 14), (11, 13), (8, 11), (9, 11), (10, 9), (12, 9), (16, 15),
   (17, 16), (18, 16), (18, 17), (19, 18), (24, 18), (20, 22), (21, 22), (23, 22),
   (20, 21), (28, 20), (27, 28), (20, 27), (29, 27), (24, 23), (25, 24), (26, 25)]

/-- Healthy 30-agent directed communication network (`\label{network}`): agents `{0, 1, 15, 22}`
(1-indexed `{1, 2, 16, 23}`) are pinned, with 33 directed follower arcs. -/
def sim1HealthyNet : DirectedCommNetwork (Fin 30) where
  adj i j := decide ((i, j) ∈ sim1Edges)
  pinning i := decide (i = 0 ∨ i = 1 ∨ i = 15 ∨ i = 22)
  adj_self i := by revert i; decide

/-- Adjacency evaluation of `sim1HealthyNet`. -/
@[simp]
theorem sim1HealthyNet_adj (i j : Fin 30) :
    sim1HealthyNet.adj i j = decide ((i, j) ∈ sim1Edges) := by
  rfl

/-- Pinning evaluation of `sim1HealthyNet`. -/
@[simp]
theorem sim1HealthyNet_pinning (i : Fin 30) :
    sim1HealthyNet.pinning i = decide (i = 0 ∨ i = 1 ∨ i = 15 ∨ i = 22) := by
  rfl

private lemma isLeaderReachable_of_pinning {V : Type*} (G : DirectedCommNetwork V) {k : V}
    (hk : G.pinning k = true) : isLeaderReachable G k :=
  (isLeaderReachable_iff G k).mpr ⟨k, hk, by rw [hasDirectedPath_def]⟩

/-- The healthy 30-agent communication network `sim1HealthyNet` contains a leader-rooted
spanning tree. -/
theorem hasLeaderSpanningTree_sim1HealthyNet : HasLeaderSpanningTree sim1HealthyNet := by
  rw [hasLeaderSpanningTree_def]
  have r0 : isLeaderReachable sim1HealthyNet 0 := isLeaderReachable_of_pinning _ (by decide)
  have r1 : isLeaderReachable sim1HealthyNet 1 := isLeaderReachable_of_pinning _ (by decide)
  have r15 : isLeaderReachable sim1HealthyNet 15 := isLeaderReachable_of_pinning _ (by decide)
  have r22 : isLeaderReachable sim1HealthyNet 22 := isLeaderReachable_of_pinning _ (by decide)
  have r2 : isLeaderReachable sim1HealthyNet 2 := isLeaderReachable_of_adj _ r0 (by decide)
  have r3 : isLeaderReachable sim1HealthyNet 3 := isLeaderReachable_of_adj _ r2 (by decide)
  have r4 : isLeaderReachable sim1HealthyNet 4 := isLeaderReachable_of_adj _ r2 (by decide)
  have r5 : isLeaderReachable sim1HealthyNet 5 := isLeaderReachable_of_adj _ r2 (by decide)
  have r6 : isLeaderReachable sim1HealthyNet 6 := isLeaderReachable_of_adj _ r4 (by decide)
  have r7 : isLeaderReachable sim1HealthyNet 7 := isLeaderReachable_of_adj _ r4 (by decide)
  have r28 : isLeaderReachable sim1HealthyNet 28 := isLeaderReachable_of_adj _ r6 (by decide)
  have r27 : isLeaderReachable sim1HealthyNet 27 := isLeaderReachable_of_adj _ r28 (by decide)
  have r29 : isLeaderReachable sim1HealthyNet 29 := isLeaderReachable_of_adj _ r27 (by decide)
  have r14 : isLeaderReachable sim1HealthyNet 14 := isLeaderReachable_of_adj _ r1 (by decide)
  have r13 : isLeaderReachable sim1HealthyNet 13 := isLeaderReachable_of_adj _ r14 (by decide)
  have r11 : isLeaderReachable sim1HealthyNet 11 := isLeaderReachable_of_adj _ r14 (by decide)
  have r8 : isLeaderReachable sim1HealthyNet 8 := isLeaderReachable_of_adj _ r11 (by decide)
  have r9 : isLeaderReachable sim1HealthyNet 9 := isLeaderReachable_of_adj _ r11 (by decide)
  have r10 : isLeaderReachable sim1HealthyNet 10 := isLeaderReachable_of_adj _ r9 (by decide)
  have r12 : isLeaderReachable sim1HealthyNet 12 := isLeaderReachable_of_adj _ r9 (by decide)
  have r16 : isLeaderReachable sim1HealthyNet 16 := isLeaderReachable_of_adj _ r15 (by decide)
  have r17 : isLeaderReachable sim1HealthyNet 17 := isLeaderReachable_of_adj _ r16 (by decide)
  have r18 : isLeaderReachable sim1HealthyNet 18 := isLeaderReachable_of_adj _ r16 (by decide)
  have r19 : isLeaderReachable sim1HealthyNet 19 := isLeaderReachable_of_adj _ r18 (by decide)
  have r20 : isLeaderReachable sim1HealthyNet 20 := isLeaderReachable_of_adj _ r22 (by decide)
  have r21 : isLeaderReachable sim1HealthyNet 21 := isLeaderReachable_of_adj _ r22 (by decide)
  have r23 : isLeaderReachable sim1HealthyNet 23 := isLeaderReachable_of_adj _ r22 (by decide)
  have r24 : isLeaderReachable sim1HealthyNet 24 := isLeaderReachable_of_adj _ r23 (by decide)
  have r25 : isLeaderReachable sim1HealthyNet 25 := isLeaderReachable_of_adj _ r24 (by decide)
  have r26 : isLeaderReachable sim1HealthyNet 26 := isLeaderReachable_of_adj _ r25 (by decide)
  intro i
  fin_cases i <;> assumption

/-- The augmented Laplacian of `sim1HealthyNet` is a nonsingular M-matrix. -/
theorem sim1HealthyNet_isNonsingularMMatrix_augmentedLaplacian :
    sim1HealthyNet.augmentedLaplacian.IsNonsingularMMatrix :=
  sim1HealthyNet.isNonsingularMMatrix_augmentedLaplacian hasLeaderSpanningTree_sim1HealthyNet

/-! ### 2. Multi-Motor Synchronous Control System and Jointly Connected Topologies -/

/-- Mechanical input power parameter $P_W = 0.815$ for the multi-motor system. -/
def sim2PW : ℝ := 815 / 1000

/-- Inertia coefficient $M = 0.0147$ for the multi-motor system. -/
def sim2M : ℝ := 147 / 10000

/-- Damping coefficient $D = 4M$ for the multi-motor system. -/
def sim2D : ℝ := 4 * sim2M

/-- Field circuit time constant $\varrho = 6.6$ for the multi-motor system. -/
def sim2Varho : ℝ := 66 / 10

/-- Coupling parameter $\eta_1 = 2$ for the multi-motor system. -/
def sim2Eta1 : ℝ := 2

/-- Coupling parameter $\eta_2 = 2.7$ for the multi-motor system. -/
def sim2Eta2 : ℝ := 27 / 10

/-- Coupling parameter $\eta_3 = 1.7$ for the multi-motor system. -/
def sim2Eta3 : ℝ := 17 / 10

/-- State matrix $A \in \mathbb{R}^{3 \times 3}$ for the multi-motor synchronous control system. -/
def sim2A : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, 0;
     0, sim2D / sim2M, sim2Eta1 / sim2M;
     0, 0, -(sim2Eta2 / sim2Varho)]

/-- Input matrix $B \in \mathbb{R}^{3 \times 1}$ for the multi-motor synchronous control system. -/
def sim2B : Matrix (Fin 3) (Fin 1) ℝ :=
  !![0;
     0;
     1 / sim2Varho]

/-- Nonlinear vector field $f(x)$ for the multi-motor synchronous control system. -/
def sim2F (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![0,
    sim2PW / sim2M - (sim2Eta1 / sim2M) * x 2 - (sim2Eta1 / sim2M) * x 2 * Real.sin (x 0),
    (sim2Eta3 / sim2Varho) * Real.cos (x 0)]

/-- Coordinate evaluation of `sim2F`. -/
@[simp]
theorem sim2F_apply (x : Fin 3 → ℝ) :
    sim2F x =
      ![0,
        sim2PW / sim2M - (sim2Eta1 / sim2M) * x 2 - (sim2Eta1 / sim2M) * x 2 * Real.sin (x 0),
        (sim2Eta3 / sim2Varho) * Real.cos (x 0)] := by
  rfl

/-- The multi-motor matrix pair `(sim2A, sim2B)` is controllable. -/
theorem isControllable_sim2A_sim2B : sim2A.IsControllable sim2B := by
  rw [Matrix.isControllable_iff, eq_top_iff]
  intro v _
  have hB : sim2B *ᵥ ![1] ∈ sim2A.reachableSubmodule sim2B :=
    Matrix.mulVec_mem_reachableSubmodule sim2A sim2B ![1]
  have he2 : (![0, 0, 1] : Fin 3 → ℝ) ∈ sim2A.reachableSubmodule sim2B := by
    convert Submodule.smul_mem (sim2A.reachableSubmodule sim2B) sim2Varho hB using 1
    ext i; fin_cases i <;> simp [sim2B, sim2Varho, Function.comp_apply]
  have hAe2 : sim2A *ᵥ (![0, 0, 1] : Fin 3 → ℝ) ∈ sim2A.reachableSubmodule sim2B :=
    Matrix.map_mulVecLin_reachableSubmodule_le sim2A sim2B ⟨![0, 0, 1], he2, rfl⟩
  have he1 : (![0, 1, 0] : Fin 3 → ℝ) ∈ sim2A.reachableSubmodule sim2B := by
    have hcomb := Submodule.smul_mem (sim2A.reachableSubmodule sim2B) (sim2M / sim2Eta1)
      (Submodule.add_mem _ hAe2 (Submodule.smul_mem _ (sim2Eta2 / sim2Varho) he2))
    convert hcomb using 1
    ext i; fin_cases i <;>
      simp [sim2A, sim2M, sim2Eta1, sim2Eta2, sim2Varho, Matrix.vecHead, Matrix.vecTail]
  have hAe1 : sim2A *ᵥ (![0, 1, 0] : Fin 3 → ℝ) ∈ sim2A.reachableSubmodule sim2B :=
    Matrix.map_mulVecLin_reachableSubmodule_le sim2A sim2B ⟨![0, 1, 0], he1, rfl⟩
  have he0 : (![1, 0, 0] : Fin 3 → ℝ) ∈ sim2A.reachableSubmodule sim2B := by
    have hcomb := Submodule.add_mem (sim2A.reachableSubmodule sim2B) hAe1
      (Submodule.smul_mem _ (-(sim2D / sim2M)) he1)
    convert hcomb using 1
    ext i; fin_cases i <;> simp [sim2A, sim2D, sim2M, Function.comp_apply]
  have hv_eq : v = v 0 • (![1, 0, 0] : Fin 3 → ℝ) + v 1 • (![0, 1, 0] : Fin 3 → ℝ) +
      v 2 • (![0, 0, 1] : Fin 3 → ℝ) := by
    ext i; fin_cases i <;> simp
  rw [hv_eq]
  exact Submodule.add_mem _
    (Submodule.add_mem _ (Submodule.smul_mem _ _ he0) (Submodule.smul_mem _ _ he1))
    (Submodule.smul_mem _ _ he2)

/-- The multi-motor nonlinearity `sim2F` fails the global elementwise Lipschitz condition for
every constant $\rho \in \mathbb{R}$ because of the bilinear $x_3 \sin(x_1)$ term. -/
theorem not_isElementwiseLipschitz_sim2F : ∀ ρ : ℝ, ¬ IsElementwiseLipschitz sim2F ρ := by
  intro ρ hlip
  rw [isElementwiseLipschitz_def] at hlip
  obtain ⟨hρ, hbound⟩ := hlip
  have hsin : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
  have hratio : 0 < sim2Eta1 / sim2M := by norm_num [sim2Eta1, sim2M]
  let c : ℝ := (sim2Eta1 / sim2M) * Real.sin 1
  have hc : 0 < c := mul_pos hratio hsin
  let M : ℝ := (ρ + 1) / c
  have hM : 0 < M := div_pos (by linarith) hc
  let x : Fin 3 → ℝ := ![1, 0, M]
  let y : Fin 3 → ℝ := ![0, 0, M]
  have hnorm : euclidNorm (x - y) = 1 := by
    rw [euclidNorm_def]
    have hdot : (x - y) ⬝ᵥ (x - y) = 1 := by
      simp [x, y, dotProduct, Fin.sum_univ_three]
    rw [hdot, Real.sqrt_one]
  have hdiff : sim2F x 1 - sim2F y 1 = -(c * M) := by
    simp [x, y, c, sim2F_apply]
    ring
  have hcm : c * M = ρ + 1 := mul_div_cancel₀ (ρ + 1) hc.ne'
  have hineq := hbound x y 1
  rw [hdiff, hnorm, mul_one, abs_neg, abs_of_pos (by linarith [hcm] : 0 < c * M), hcm] at hineq
  linarith

/-- Six-mode 4-agent switching topology family (`\label{graph}`): node `0` (agent `1`) is pinned
in every mode, with directed follower edges from modes `(1)` through `(6)`. -/
def figGraphNets (p : Fin 6) : DirectedCommNetwork (Fin 4) where
  adj i j := decide (
    (p = 0 ∧ ((i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 0) ∨ (i = 3 ∧ j = 1) ∨ (i = 3 ∧ j = 2))) ∨
    (p = 1 ∧ ((i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) ∨ (i = 3 ∧ j = 0))) ∨
    (p = 2 ∧ ((i = 2 ∧ j = 0) ∨ (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 1) ∨ (i = 1 ∧ j = 3))) ∨
    (p = 3 ∧ ((i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3))) ∨
    (p = 4 ∧ ((i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 0) ∨ (i = 2 ∧ j = 1) ∨
      (i = 3 ∧ j = 1) ∨ (i = 2 ∧ j = 3))) ∨
    (p = 5 ∧ ((i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 3 ∧ j = 0) ∨ (i = 0 ∧ j = 3))))
  pinning i := decide (i = 0)
  adj_self i := by fin_cases p <;> fin_cases i <;> decide

/-- Adjacency evaluation of `figGraphNets`. -/
@[simp]
theorem figGraphNets_adj (p : Fin 6) (i j : Fin 4) : (figGraphNets p).adj i j = decide (
    (p = 0 ∧ ((i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 0) ∨ (i = 3 ∧ j = 1) ∨ (i = 3 ∧ j = 2))) ∨
    (p = 1 ∧ ((i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) ∨ (i = 3 ∧ j = 0))) ∨
    (p = 2 ∧ ((i = 2 ∧ j = 0) ∨ (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 1) ∨ (i = 1 ∧ j = 3))) ∨
    (p = 3 ∧ ((i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3))) ∨
    (p = 4 ∧ ((i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 0) ∨ (i = 2 ∧ j = 1) ∨
      (i = 3 ∧ j = 1) ∨ (i = 2 ∧ j = 3))) ∨
    (p = 5 ∧ ((i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 3 ∧ j = 0) ∨ (i = 0 ∧ j = 3)))) := by
  rfl

/-- Pinning evaluation of `figGraphNets`. -/
@[simp]
theorem figGraphNets_pinning (p : Fin 6) (i : Fin 4) :
    (figGraphNets p).pinning i = decide (i = 0) := by
  rfl

private lemma invariant_of_isLeaderReachable {V : Type*} (G : DirectedCommNetwork V)
    (P : V → Bool) (hpin : ∀ k, G.pinning k = true → P k = true)
    (hadj : ∀ a b, P a = true → G.adj b a = true → P b = true) {i : V}
    (hi : isLeaderReachable G i) : P i = true := by
  obtain ⟨k, hk, hpath⟩ := (isLeaderReachable_iff G i).mp hi
  clear hi
  rw [hasDirectedPath_def] at hpath
  induction hpath with
  | refl => exact hpin k hk
  | @tail a b _ hab ih => exact hadj a b ih hab

/-- The union network of `figGraphNets` is the complete directed graph on `Fin 4`. -/
theorem figGraphNets_unionNetwork_complete :
    ∀ i j : Fin 4, i ≠ j → (unionNetwork figGraphNets).adj i j = true := by
  intro i j hij
  rw [unionNetwork_adj, @decide_eq_true_iff _ Fintype.decidableExistsFintype]
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨3, by decide⟩
  · exact absurd rfl hij
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨4, by decide⟩
  · exact absurd rfl hij
  · exact ⟨3, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨0, by decide⟩
  · exact absurd rfl hij

/-- The 6-mode switching family `figGraphNets` is real-time disconnected in every individual
mode while its union network contains a leader-rooted spanning tree. -/
theorem isRealTimeDisconnectedJointlyConnected_figGraphNets :
    IsRealTimeDisconnectedJointlyConnected figGraphNets := by
  rw [isRealTimeDisconnectedJointlyConnected_def]
  refine ⟨fun p htree ↦ ?_, ?_⟩
  · rw [hasLeaderSpanningTree_def] at htree
    fin_cases p
    · have h := invariant_of_isLeaderReachable (figGraphNets 0) (fun i ↦ decide (i ≠ 1))
        (by intro k; fin_cases k <;> decide)
        (by intro a b; fin_cases a <;> fin_cases b <;> decide) (htree 1)
      revert h; decide
    · have h := invariant_of_isLeaderReachable (figGraphNets 1) (fun i ↦ decide (i ≠ 2))
        (by intro k; fin_cases k <;> decide)
        (by intro a b; fin_cases a <;> fin_cases b <;> decide) (htree 2)
      revert h; decide
    · have h := invariant_of_isLeaderReachable (figGraphNets 2) (fun i ↦ decide (i = 0 ∨ i = 2))
        (by intro k; fin_cases k <;> decide)
        (by intro a b; fin_cases a <;> fin_cases b <;> decide) (htree 1)
      revert h; decide
    · have h := invariant_of_isLeaderReachable (figGraphNets 3) (fun i ↦ decide (i ≠ 3))
        (by intro k; fin_cases k <;> decide)
        (by intro a b; fin_cases a <;> fin_cases b <;> decide) (htree 3)
      revert h; decide
    · have h := invariant_of_isLeaderReachable (figGraphNets 4) (fun i ↦ decide (i ≠ 1))
        (by intro k; fin_cases k <;> decide)
        (by intro a b; fin_cases a <;> fin_cases b <;> decide) (htree 1)
      revert h; decide
    · have h := invariant_of_isLeaderReachable (figGraphNets 5) (fun i ↦ decide (i ≠ 2))
        (by intro k; fin_cases k <;> decide)
        (by intro a b; fin_cases a <;> fin_cases b <;> decide) (htree 2)
      revert h; decide
  · rw [hasLeaderSpanningTree_def]
    have hpin0 : (unionNetwork figGraphNets).pinning 0 = true := by
      rw [unionNetwork_pinning, @decide_eq_true_iff _ Fintype.decidableExistsFintype]
      exact ⟨0, by decide⟩
    have r0 : isLeaderReachable (unionNetwork figGraphNets) 0 :=
      isLeaderReachable_of_pinning _ hpin0
    intro i
    rcases eq_or_ne i 0 with rfl | hi0
    · exact r0
    · exact isLeaderReachable_of_adj _ r0 (figGraphNets_unionNetwork_complete i 0 hi0)

/-- Dwell-1 switching instant sequence $t_k = k$ for the 6-mode switching schedule. -/
def figGraphPart (k : ℕ) : ℝ := k

/-- Periodic cyclic switching signal $\sigma(s) = \lfloor s \rfloor \bmod 6$ for $s \ge 0$. -/
def figGraphSigma (s : ℝ) : Fin 6 :=
  if 0 ≤ s then ⟨(Int.floor s).natAbs % 6, Nat.mod_lt _ (by norm_num)⟩ else 0

private lemma figGraphSigma_figGraphPart (k : ℕ) :
    figGraphSigma (figGraphPart k) = ⟨k % 6, Nat.mod_lt k (by norm_num)⟩ := by
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  simp only [figGraphSigma, figGraphPart, hk, ↓reduceIte, Int.floor_natCast, Int.natAbs_natCast]

private lemma isLeaderReachable_figGraphNets_zero_of_ne_one {i : Fin 4} (hi : i ≠ 1) :
    isLeaderReachable (figGraphNets 0) i := by
  have r0 : isLeaderReachable (figGraphNets 0) 0 := isLeaderReachable_of_pinning _ (by decide)
  have r2 : isLeaderReachable (figGraphNets 0) 2 := isLeaderReachable_of_adj _ r0 (by decide)
  have r3 : isLeaderReachable (figGraphNets 0) 3 := isLeaderReachable_of_adj _ r2 (by decide)
  fin_cases i
  · exact r0
  · exact absurd rfl hi
  · exact r2
  · exact r3

private lemma isLeaderReachable_figGraphNets_three_one :
    isLeaderReachable (figGraphNets 3) 1 := by
  have r0 : isLeaderReachable (figGraphNets 3) 0 := isLeaderReachable_of_pinning _ (by decide)
  exact isLeaderReachable_of_adj _ r0 (by decide)

/-- The 6-mode switching family `figGraphNets` under `(figGraphPart, figGraphSigma)` is
jointly connected with the directed path condition. -/
theorem isJointlyConnectedWithDirectedPath_figGraphNets :
    IsJointlyConnectedWithDirectedPath figGraphNets figGraphPart figGraphSigma := by
  rw [isJointlyConnectedWithDirectedPath_def]
  have hpc : IsPiecewiseConstantOn figGraphPart figGraphSigma := by
    rw [isPiecewiseConstantOn_def]
    refine ⟨?_, fun k s hs ↦ ?_⟩
    · rw [isSwitchingPartition_def]
      exact ⟨by simp [figGraphPart], fun i j hij ↦ by simpa [figGraphPart] using hij,
        tendsto_natCast_atTop_atTop⟩
    · have hs_nn : 0 ≤ s := (Nat.cast_nonneg k).trans (by simpa [figGraphPart] using hs.1)
      have hfl : Int.floor s = (k : ℤ) := Int.floor_eq_iff.mpr
        ⟨by simpa [figGraphPart] using hs.1, by simpa [figGraphPart] using hs.2⟩
      rw [figGraphSigma_figGraphPart k]
      simp [figGraphSigma, hs_nn, hfl]
  refine ⟨isRealTimeDisconnectedJointlyConnected_figGraphNets, hpc,
    fun m ↦ 6 * m, 6, rfl, fun a b hab ↦ by dsimp only; omega, by norm_num,
    fun m ↦ by simp only [figGraphPart]; push_cast; linarith, fun m ↦ ?_, fun m i ↦ ?_⟩
  · let U := unionNetwork
      fun j : Finset.Ico (6 * m) (6 * (m + 1)) ↦ figGraphNets (figGraphSigma (figGraphPart j.1))
    have hmod0 : figGraphSigma (figGraphPart (6 * m)) = 0 := by
      rw [figGraphSigma_figGraphPart]; ext; simp
    have hmod3 : figGraphSigma (figGraphPart (6 * m + 3)) = 3 := by
      rw [figGraphSigma_figGraphPart]; ext; simp
    have hj0 : 6 * m ∈ Finset.Ico (6 * m) (6 * (m + 1)) :=
      Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    have hj3 : 6 * m + 3 ∈ Finset.Ico (6 * m) (6 * (m + 1)) :=
      Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hpin0 : U.pinning 0 = true := by
      rw [unionNetwork_pinning, @decide_eq_true_iff _ Fintype.decidableExistsFintype]
      exact ⟨⟨6 * m, hj0⟩, by simp [hmod0]⟩
    have hadj10 : U.adj 1 0 = true := by
      rw [unionNetwork_adj, @decide_eq_true_iff _ Fintype.decidableExistsFintype]
      exact ⟨⟨6 * m + 3, hj3⟩, by simp [hmod3]⟩
    have hadj20 : U.adj 2 0 = true := by
      rw [unionNetwork_adj, @decide_eq_true_iff _ Fintype.decidableExistsFintype]
      exact ⟨⟨6 * m, hj0⟩, by simp [hmod0]⟩
    have hadj32 : U.adj 3 2 = true := by
      rw [unionNetwork_adj, @decide_eq_true_iff _ Fintype.decidableExistsFintype]
      exact ⟨⟨6 * m, hj0⟩, by simp [hmod0]⟩
    have r0 : isLeaderReachable U 0 := isLeaderReachable_of_pinning U hpin0
    have r1 : isLeaderReachable U 1 := isLeaderReachable_of_adj U r0 hadj10
    have r2 : isLeaderReachable U 2 := isLeaderReachable_of_adj U r0 hadj20
    have r3 : isLeaderReachable U 3 := isLeaderReachable_of_adj U r2 hadj32
    rw [hasLeaderSpanningTree_def]
    intro i; fin_cases i <;> assumption
  · have hmod0 : figGraphSigma (figGraphPart (6 * m)) = 0 := by
      rw [figGraphSigma_figGraphPart]; ext; simp
    have hmod3 : figGraphSigma (figGraphPart (6 * m + 3)) = 3 := by
      rw [figGraphSigma_figGraphPart]; ext; simp
    fin_cases i
    · exact ⟨6 * m, le_rfl, by dsimp only; omega,
        by rw [hmod0]; exact isLeaderReachable_figGraphNets_zero_of_ne_one (by decide)⟩
    · exact ⟨6 * m + 3, by dsimp only; omega, by dsimp only; omega,
        by rw [hmod3]; exact isLeaderReachable_figGraphNets_three_one⟩
    · exact ⟨6 * m, le_rfl, by dsimp only; omega,
        by rw [hmod0]; exact isLeaderReachable_figGraphNets_zero_of_ne_one (by decide)⟩
    · exact ⟨6 * m, le_rfl, by dsimp only; omega,
        by rw [hmod0]; exact isLeaderReachable_figGraphNets_zero_of_ne_one (by decide)⟩

end

end

end Papers.arxiv_2604_23203
