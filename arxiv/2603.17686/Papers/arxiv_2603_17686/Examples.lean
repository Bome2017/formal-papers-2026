module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Gheorghe, Daniel Ioan, Cristian
   Flutur, Ionela Prodan, Florin Stoican, "On maximal positive invariant set computation for
   rank-deficient linear systems", arXiv:2603.17686 (v1), https://arxiv.org/abs/2603.17686.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_17686.ZonotopeMPI
public import Mathlib.Tactic.NormNum

/-!
# Illustrative Examples and Joint Non-Vacuity for Singular MPI Computation

This module formalizes the concrete systems from Section 2 (`chapters/2_preliminaries.tex:95-121`),
Section 3 (`chapters/3_problem_statement.tex:21-76`), and Section 5
(`chapters/5_illustrative_example.tex:12-93`) of `arXiv:2603.17686v1`, together with a joint
non-vacuity witness for Proposition 1 (`prop_polyhedral_mpi`), Proposition 2 (`prop_cz_mpi`), and
Algorithm 1 (`algorithm1_polyhedral_cz_equivalence`):
- Infinity-norm unit box $\{x : \|x\|_\infty \le 1\}$ represented both as an unconstrained zonotope
  $\langle 0, I_n, [\;], [\;] \rangle$ and as a polyhedral half-space intersection
  $\{x : \begin{bmatrix} I_n \\ -I_n \end{bmatrix} x \le \mathbf{1}_{2n}\}$.
- Section 2 two-dimensional LTI system (`example2A`, `example2B`, `example2KRiccati`,
  `example2KPlacement`).
- Section 3 & Section 5.1 six-dimensional singular closed-loop system (`example6A`, `example6B`,
  `example6K`, `example6A₀`), including an explicit rank-2 Jordan chain at $\lambda = 0$
  (`example6_jordanChain_length_two`) and nonemptiness of its infinite-horizon MPI set
  (`example6_zero_mem_mpi`).
- Section 5.2 Coupled Spring Experiment (CSE) continuous-time and forward-Euler discrete-time
  dynamics (`\eqref{eq:cse1}`, `cseContinuousA`, `cseContinuousB`, `cseDiscreteA`, `cseDiscreteB`).
- Joint non-vacuity (`joint_nonvacuity_prop_p_prop_cz_algorithm1`) on a non-degenerate $4 \times 4$
  rank-deficient closed-loop system ($d_1 = 2, d_2 = 2, p = 2$, $U \ne I_4$, $S_{12} \ne 0$,
  $S_{22} \ne 0$, $S_{22}^2 = 0$), establishing simultaneous satisfiability of every hypothesis
  of Proposition 1, Proposition 2, and Algorithm 1.

## Main declarations

- `Papers.arxiv_2603_17686.infNormBall`: infinity-norm unit hyperrectangle
  $\{x : \|x\|_\infty \le 1\}$.
- `Papers.arxiv_2603_17686.infNormBall_eq_zonotopeSet`,
  `Papers.arxiv_2603_17686.infNormBall_eq_halfspacePolyhedron`: zonotopic and polyhedral forms of
  `infNormBall`.
- `Papers.arxiv_2603_17686.example2A`, `Papers.arxiv_2603_17686.example2B`,
  `Papers.arxiv_2603_17686.example2KRiccati`, `Papers.arxiv_2603_17686.example2KPlacement`,
  `Papers.arxiv_2603_17686.example2_zero_mem_mpi`: Section 2 2D benchmark.
- `Papers.arxiv_2603_17686.example6A`, `Papers.arxiv_2603_17686.example6B`,
  `Papers.arxiv_2603_17686.example6K`, `Papers.arxiv_2603_17686.example6A₀`,
  `Papers.arxiv_2603_17686.example6_hasZeroEigenvalue`,
  `Papers.arxiv_2603_17686.example6_jordanChain_length_two`,
  `Papers.arxiv_2603_17686.example6_zero_mem_mpi`: Section 3 / Section 5.1 6D benchmark.
- `Papers.arxiv_2603_17686.cseStiffnessMatrix`, `Papers.arxiv_2603_17686.cseInputDistMatrix`,
  `Papers.arxiv_2603_17686.cseContinuousA`, `Papers.arxiv_2603_17686.cseContinuousB`,
  `Papers.arxiv_2603_17686.cseDiscreteA`, `Papers.arxiv_2603_17686.cseDiscreteB`,
  `Papers.arxiv_2603_17686.cse_zero_mem_mpi`: Section 5.2 Coupled Spring Experiment dynamics.
- `Papers.arxiv_2603_17686.joint_nonvacuity_prop_p_prop_cz_algorithm1`: joint non-vacuity witness
  for Proposition 1, Proposition 2, and Algorithm 1.

## Source correspondence

- `chapters/2_preliminaries.tex:95-121`: 2D LTI illustrative example and Table 1 feedback gains.
- `chapters/3_problem_statement.tex:21-76`, `chapters/5_illustrative_example.tex:12-47`:
  6D numerical example and Jordan structure at $\lambda = 0$.
- `chapters/5_illustrative_example.tex:61-93`: Coupled Spring Experiment `\eqref{eq:cse1}` and
  forward-Euler discretization.
-/

public section

namespace Papers.arxiv_2603_17686

open Matrix Set

/-! ### Infinity-norm unit hyperrectangle in zonotopic and polyhedral forms -/

section InfNormBox

variable {n m : Type*}

/-- Infinity-norm unit hyperrectangle $\{x \in \mathbb{R}^n : \|x\|_\infty \le 1\}$ used across
Sections 2 and 5 (`chapters/2_preliminaries.tex:98`, `chapters/5_illustrative_example.tex:14,92`).
-/
def infNormBall (n : Type*) : Set (n → ℝ) :=
  {x | inUnitBox x}

lemma infNormBall_def (n : Type*) :
    infNormBall n = {x | inUnitBox x} := by rfl

@[simp]
lemma mem_infNormBall_iff (x : n → ℝ) :
    x ∈ infNormBall n ↔ ∀ i : n, |x i| ≤ 1 := by
  simp [infNormBall, inUnitBox_iff]

lemma zero_mem_infNormBall : (0 : n → ℝ) ∈ infNormBall n := by
  rw [mem_infNormBall_iff]
  intro i
  simp

/-- Unconstrained zonotope presentation of the infinity-norm unit box:
$\{x : \|x\|_\infty \le 1\} = \langle 0, I_n, [\;], [\;] \rangle$. -/
theorem infNormBall_eq_zonotopeSet [Fintype n] [DecidableEq n] :
    infNormBall n = zonotopeSet (0 : n → ℝ) (1 : Matrix n n ℝ) := by
  ext x
  simp only [mem_infNormBall_iff, mem_zonotopeSet_iff, inUnitBox_iff, one_mulVec, zero_add]
  exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, by rintro ⟨lam, hlam, rfl⟩; exact hlam⟩

/-- Polyhedral half-space presentation of the infinity-norm unit box:
$\{x : \|x\|_\infty \le 1\} = \left\{x : \begin{bmatrix} I_n \\ -I_n \end{bmatrix} x \le
\mathbf{1}_{2n}\right\}$. -/
theorem infNormBall_eq_halfspacePolyhedron [Fintype n] [DecidableEq n] :
    infNormBall n =
      (stackRows (1 : Matrix n n ℝ) (-1 : Matrix n n ℝ)).halfspacePolyhedron
        (fun _ : n ⊕ n ↦ (1 : ℝ)) := by
  ext x
  simp only [mem_infNormBall_iff, Matrix.mem_halfspacePolyhedron_iff, stackRows_mulVec,
    one_mulVec, neg_mulVec, Pi.le_def, Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply,
    abs_le]
  exact ⟨fun hx ↦ ⟨fun i ↦ (hx i).2, fun i ↦ by linarith [(hx i).1]⟩,
    fun ⟨h₁, h₂⟩ i ↦ ⟨by linarith [h₂ i], h₁ i⟩⟩

/-- The origin $0 \in \mathbb{R}^n$ always belongs to the infinite-horizon MPI set of any linear
system $x_{k+1} = A_\circ x_k$ under infinity-norm state and input constraints
$\mathcal{X} = \{x : \|x\|_\infty \le 1\}$, $\mathcal{U} = \{u : \|u\|_\infty \le 1\}$. -/
theorem zero_mem_mpi_infNormBall [Fintype n] [DecidableEq n]
    (A₀ : Matrix n n ℝ) (K : Matrix m n ℝ) :
    (0 : n → ℝ) ∈
      maximalPositivelyInvariantSet A₀
        (closedLoopConstraintSet (infNormBall n) (infNormBall m) K) := by
  rw [mem_maximalPositivelyInvariantSet_iff]
  intro k
  simp [mulVec_zero, mem_closedLoopConstraintSet_iff]

end InfNormBox

/-! ### Section 2: Two-dimensional LTI illustrative example -/

section Example2D

/-- State matrix $A = \begin{bmatrix} 1.38 & 0.76 \\ 0.16 & 1.87 \end{bmatrix}$ from Section 2
(`chapters/2_preliminaries.tex:97`). -/
noncomputable def example2A : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![138 / 100, 76 / 100], ![16 / 100, 187 / 100]]

/-- Input matrix $B = \begin{bmatrix} 1 \\ 1 \end{bmatrix}$ from Section 2
(`chapters/2_preliminaries.tex:97`). -/
def example2B : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of ![![1], ![1]]

/-- Riccati feedback gain $K = \begin{bmatrix} 2.73 & -0.80 \end{bmatrix}$ from Table 1
(`chapters/2_preliminaries.tex:114`). -/
noncomputable def example2KRiccati : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of ![![273 / 100, -80 / 100]]

/-- Pole-placement feedback gain $K = \begin{bmatrix} 1.43 & 0.16 \end{bmatrix}$ from Table 1
(`chapters/2_preliminaries.tex:115`). -/
noncomputable def example2KPlacement : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of ![![143 / 100, 16 / 100]]

/-- Nonemptiness of the MPI set for the Section 2 2D LTI system under any static feedback gain
$K \in \mathbb{R}^{1 \times 2}$ and infinity-norm unit constraints. -/
theorem example2_zero_mem_mpi (K : Matrix (Fin 1) (Fin 2) ℝ) :
    (0 : Fin 2 → ℝ) ∈
      maximalPositivelyInvariantSet (closedLoopMatrix example2A example2B K)
        (closedLoopConstraintSet (infNormBall (Fin 2)) (infNormBall (Fin 1)) K) :=
  zero_mem_mpi_infNormBall _ K

end Example2D

/-! ### Section 3 & Section 5.1: Six-dimensional singular numerical example -/

section Example6D

/-- State matrix $A \in \mathbb{R}^{6 \times 6}$ from Section 3 / Section 5.1
(`chapters/3_problem_statement.tex:27-35`). -/
noncomputable def example6A : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of
    ![![-1485 / 100, -520 / 100, -1475 / 100, -1190 / 100, -2010 / 100, -1455 / 100],
      ![ -885 / 100,   10 / 100, -1295 / 100,  -920 / 100, -1020 / 100, -1315 / 100],
      ![  990 / 100,  660 / 100,  1030 / 100,   680 / 100,  1380 / 100,  1010 / 100],
      ![-1495 / 100, -750 / 100, -1385 / 100, -1020 / 100, -2100 / 100, -1365 / 100],
      ![-1840 / 100, -570 / 100, -2640 / 100, -1770 / 100, -2310 / 100, -2640 / 100],
      ![-1235 / 100, -380 / 100, -2185 / 100, -1330 / 100, -1490 / 100, -2185 / 100]]

/-- Input matrix $B \in \mathbb{R}^{6 \times 2}$ from Section 3 / Section 5.1
(`chapters/3_problem_statement.tex:38-46`). -/
def example6B : Matrix (Fin 6) (Fin 2) ℝ :=
  Matrix.of ![![1, 4], ![3, 4], ![0, 0], ![0, 2], ![4, 4], ![4, 2]]

/-- Static feedback gain $K \in \mathbb{R}^{2 \times 6}$ from Section 3 / Section 5.1
(`chapters/3_problem_statement.tex:47-51`). -/
def example6K : Matrix (Fin 2) (Fin 6) ℝ :=
  Matrix.of ![![1, 0, 4, 2, 1, 4], ![3, 1, 2, 2, 4, 2]]

/-- Closed-loop state matrix $A_\circ = A + B K \in \mathbb{R}^{6 \times 6}$ for the Section 3 /
Section 5.1 numerical example. -/
noncomputable def example6A₀ : Matrix (Fin 6) (Fin 6) ℝ :=
  closedLoopMatrix example6A example6B example6K

/-- Exact entries of $A_\circ = A + B K$ for the 6D numerical example. -/
lemma example6A₀_eq :
    example6A₀ =
      Matrix.of
        ![![-185 / 100, -120 / 100, -275 / 100, -190 / 100, -310 / 100, -255 / 100],
          ![ 615 / 100,  410 / 100,  705 / 100,  480 / 100,  880 / 100,  685 / 100],
          ![ 990 / 100,  660 / 100, 1030 / 100,  680 / 100, 1380 / 100, 1010 / 100],
          ![-895 / 100, -550 / 100, -985 / 100, -620 / 100,-1300 / 100, -965 / 100],
          ![-240 / 100, -170 / 100, -240 / 100, -170 / 100, -310 / 100, -240 / 100],
          ![-235 / 100, -180 / 100, -185 / 100, -130 / 100, -290 / 100, -185 / 100]] := by
  rw [example6A₀, closedLoopMatrix_def, example6A, example6B, example6K]
  ext i j
  rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- Explicit Jordan chain of length $2$ at eigenvalue $\lambda = 0$ for the 6D closed-loop matrix
$A_\circ$ (`chapters/3_problem_statement.tex:76`, `chapters/5_illustrative_example.tex:18`):
$v_1 = (2, -4, -2, 4, 0, 0)$ satisfies $A_\circ v_1 = (-1, 1, 0, -1, 0, 1) \ne 0$ and
$A_\circ^2 v_1 = 0$. -/
theorem example6_jordanChain_length_two :
    let v₀ : Fin 6 → ℝ := ![-1, 1, 0, -1, 0, 1]
    let v₁ : Fin 6 → ℝ := ![2, -4, -2, 4, 0, 0]
    v₀ ≠ 0 ∧ example6A₀ *ᵥ v₁ = v₀ ∧ example6A₀ *ᵥ v₀ = 0 ∧
      (example6A₀ ^ 2) *ᵥ v₁ = 0 := by
  dsimp only
  have hv0 : (![-1, 1, 0, -1, 0, 1] : Fin 6 → ℝ) ≠ 0 := by
    intro h
    have h0 := congr_fun h 0
    norm_num at h0
  have h1 : example6A₀ *ᵥ (![2, -4, -2, 4, 0, 0] : Fin 6 → ℝ) = ![-1, 1, 0, -1, 0, 1] := by
    rw [example6A₀_eq]
    ext i
    fin_cases i <;>
      simp [mulVec, dotProduct, Fin.sum_univ_six] <;>
      norm_num
  have h0 : example6A₀ *ᵥ (![-1, 1, 0, -1, 0, 1] : Fin 6 → ℝ) = 0 := by
    rw [example6A₀_eq]
    ext i
    fin_cases i <;>
      simp [mulVec, dotProduct, Fin.sum_univ_six] <;>
      norm_num
  refine ⟨hv0, h1, h0, ?_⟩
  calc
    (example6A₀ ^ 2) *ᵥ (![2, -4, -2, 4, 0, 0] : Fin 6 → ℝ)
      = example6A₀ *ᵥ (example6A₀ *ᵥ ![2, -4, -2, 4, 0, 0]) := by
        rw [sq, mulVec_mulVec]
    _ = example6A₀ *ᵥ ![-1, 1, 0, -1, 0, 1] := by rw [h1]
    _ = 0 := h0

/-- $A_\circ$ in the 6D numerical example is singular ($0 \in \mathrm{eig}(A_\circ)$). -/
theorem example6_hasZeroEigenvalue : HasZeroEigenvalue example6A₀ := by
  rw [hasZeroEigenvalue_iff]
  have hchain := example6_jordanChain_length_two
  exact ⟨_, hchain.1, hchain.2.2.1⟩

/-- Nonemptiness of the infinite-horizon MPI set $\Phi_x$ for the 6D numerical example under
$\mathcal{X} = \{x \in \mathbb{R}^6 : \|x\|_\infty \le 1\}$,
$\mathcal{U} = \{u \in \mathbb{R}^2 : \|u\|_\infty \le 1\}$. -/
theorem example6_zero_mem_mpi :
    (0 : Fin 6 → ℝ) ∈
      maximalPositivelyInvariantSet example6A₀
        (closedLoopConstraintSet (infNormBall (Fin 6)) (infNormBall (Fin 2)) example6K) :=
  zero_mem_mpi_infNormBall example6A₀ example6K

end Example6D

/-! ### Section 5.2: Coupled Spring Experiment (CSE) dynamics -/

section CoupledSpringExperiment

/-- Tridiagonal stiffness matrix $K_c \in \mathbb{R}^{\ell \times \ell}$ for the Coupled Spring
Experiment (`chapters/5_illustrative_example.tex:77-84`). -/
def cseStiffnessMatrix (l : ℕ) (k : ℝ) : Matrix (Fin l) (Fin l) ℝ :=
  Matrix.of fun i j ↦
    if i = j then
      if i.val = 0 ∨ i.val + 1 = l then k else -2 * k
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then
      -k
    else
      0

/-- Symmetry of the CSE stiffness matrix $K_c^\top = K_c$. -/
theorem cseStiffnessMatrix_transpose (l : ℕ) (k : ℝ) :
    (cseStiffnessMatrix l k)ᵀ = cseStiffnessMatrix l k := by
  ext i j
  simp only [Matrix.transpose_apply, cseStiffnessMatrix, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    rfl
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte, or_comm]

/-- Input distribution matrix $D_c \in \mathbb{R}^{\ell \times 2}$ applying external forces at the
two ends of the $\ell$-mass chain (`chapters/5_illustrative_example.tex:84-90`). -/
def cseInputDistMatrix (l : ℕ) : Matrix (Fin l) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i.val = 0 ∧ j.val = 0 then 1
    else if 2 ≤ l ∧ i.val + 1 = l ∧ j.val = 1 then -1
    else 0

/-- Continuous-time state matrix $A_{\mathrm{cse}} =
\begin{bmatrix} 0 & I_\ell \\ -M_c^{-1} K_c & -M_c^{-1} L_c \end{bmatrix} \in
\mathbb{R}^{2\ell \times 2\ell}$ with $M_c = \mu I_\ell$ and $L_c = \delta I_\ell$
(`\eqref{eq:cse1}`, `chapters/5_illustrative_example.tex:66-76`). -/
noncomputable def cseContinuousA (l : ℕ) (μ δ k : ℝ) :
    Matrix (Fin l ⊕ Fin l) (Fin l ⊕ Fin l) ℝ :=
  Matrix.fromBlocks 0 1 (-((μ⁻¹) • cseStiffnessMatrix l k)) (-((δ / μ) • 1))

/-- Continuous-time input matrix $B_{\mathrm{cse}} =
\begin{bmatrix} 0 \\ M_c^{-1} D_c \end{bmatrix} \in \mathbb{R}^{2\ell \times 2}$
(`\eqref{eq:cse1}`, `chapters/5_illustrative_example.tex:70-73`). -/
noncomputable def cseContinuousB (l : ℕ) (μ : ℝ) : Matrix (Fin l ⊕ Fin l) (Fin 2) ℝ :=
  stackRows 0 ((μ⁻¹) • cseInputDistMatrix l)

/-- Forward-Euler discrete-time state matrix $A_{\mathrm{cse}, d} = I_{2\ell} + \tau
A_{\mathrm{cse}}$ (`chapters/5_illustrative_example.tex:92`). -/
noncomputable def cseDiscreteA (l : ℕ) (μ δ k τ : ℝ) :
    Matrix (Fin l ⊕ Fin l) (Fin l ⊕ Fin l) ℝ :=
  1 + τ • cseContinuousA l μ δ k

/-- Forward-Euler discrete-time input matrix $B_{\mathrm{cse}, d} = \tau B_{\mathrm{cse}}$
(`chapters/5_illustrative_example.tex:92`). -/
noncomputable def cseDiscreteB (l : ℕ) (μ τ : ℝ) : Matrix (Fin l ⊕ Fin l) (Fin 2) ℝ :=
  τ • cseContinuousB l μ

/-- Forward-Euler state-transition action $A_{\mathrm{cse}, d} x = x + \tau (A_{\mathrm{cse}} x)$.
-/
theorem cseDiscreteA_mulVec (l : ℕ) (μ δ k τ : ℝ) (x : Fin l ⊕ Fin l → ℝ) :
    cseDiscreteA l μ δ k τ *ᵥ x = x + τ • (cseContinuousA l μ δ k *ᵥ x) := by
  simp [cseDiscreteA, add_mulVec, smul_mulVec]

/-- Nonemptiness of the infinite-horizon MPI set for the discretized Coupled Spring Experiment
with $\mu = 4, \delta = 1, k = 1, \tau = 1$ and infinity-norm unit constraints
(`chapters/5_illustrative_example.tex:92`). -/
theorem cse_zero_mem_mpi (l : ℕ) (K : Matrix (Fin 2) (Fin l ⊕ Fin l) ℝ) :
    (0 : Fin l ⊕ Fin l → ℝ) ∈
      maximalPositivelyInvariantSet
        (closedLoopMatrix (cseDiscreteA l 4 1 1 1) (cseDiscreteB l 4 1) K)
        (closedLoopConstraintSet (infNormBall (Fin l ⊕ Fin l)) (infNormBall (Fin 2)) K) :=
  zero_mem_mpi_infNormBall _ K

end CoupledSpringExperiment

/-! ### Joint non-vacuity of Proposition 1, Proposition 2, and Algorithm 1 -/

section JointNonVacuity

/-- Orthogonal block-swap matrix $U = \begin{bmatrix} 0 & I_2 \\ I_2 & 0 \end{bmatrix} \in
\mathbb{R}^{4 \times 4}$ ($U \ne I_4$, $U^\top U = U U^\top = I_4$). -/
def witnessU : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks 0 1 1 0

lemma witnessU_transpose_mul_self : witnessUᵀ * witnessU = 1 := by
  ext (i | i) (j | j)
  · fin_cases i <;> fin_cases j <;>
      simp [witnessU, Matrix.mul_apply, Fintype.sum_sum_type]
  · fin_cases i <;> fin_cases j <;>
      simp [witnessU, Matrix.mul_apply, Fintype.sum_sum_type]
  · fin_cases i <;> fin_cases j <;>
      simp [witnessU, Matrix.mul_apply, Fintype.sum_sum_type]
  · fin_cases i <;> fin_cases j <;>
      simp [witnessU, Matrix.mul_apply, Fintype.sum_sum_type]

lemma witnessU_mul_transpose_self : witnessU * witnessUᵀ = 1 := by
  ext (i | i) (j | j)
  · fin_cases i <;> fin_cases j <;>
      simp [witnessU, Matrix.mul_apply, Fintype.sum_sum_type]
  · fin_cases i <;> fin_cases j <;>
      simp [witnessU, Matrix.mul_apply, Fintype.sum_sum_type]
  · fin_cases i <;> fin_cases j <;>
      simp [witnessU, Matrix.mul_apply, Fintype.sum_sum_type]
  · fin_cases i <;> fin_cases j <;>
      simp [witnessU, Matrix.mul_apply, Fintype.sum_sum_type]

/-- Joint non-vacuity witness on a non-degenerate $4 \times 4$ singular closed-loop system
($d_1 = 2, d_2 = 2, p = 2, \bar k = 1$, $p + 1 = 3 < 4 = n$) with non-identity orthogonal
$U \ne I_4$, invertible $S_{11} = \mathrm{diag}(1/2, 1/4)$, non-zero coupling $S_{12} = I_2 \ne 0$,
nilpotent $S_{22} = J_2 \ne 0$ ($S_{22}^2 = 0$), and $\overline{\mathcal{X}} = \{x : \|x\|_\infty
\le 1\}$ expressed in both half-space and constrained-zonotope form: all hypotheses of Proposition 1
(`prop_polyhedral_mpi`), Proposition 2 (`prop_cz_mpi`), and Algorithm 1
(`algorithm1_polyhedral_cz_equivalence`) are jointly satisfied (including polyhedral and
constrained-zonotope presentations of $\Phi_z$ and $\Phi_x^{[1]}$) and the resulting MPI set
$\Phi_x$ is nonempty ($0 \in \Phi_x$). -/
theorem joint_nonvacuity_prop_p_prop_cz_algorithm1 :
    let S₁₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 2, 0], ![0, 1 / 4]]
    let S₁₁_inv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 4]]
    let S₁₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let S₂₂ : Matrix (Fin 2) (Fin 2) ℝ := errataJordan2
    let U := witnessU
    let A₀ := U * schurBlockMatrix S₁₁ S₁₂ S₂₂ * Uᵀ
    let F_poly := stackRows (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) (-1)
    let θ_poly : (Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2) → ℝ := fun _ ↦ 1
    let c : Fin 2 ⊕ Fin 2 → ℝ := 0
    let G : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := 1
    let F_cz : Matrix Empty (Fin 2 ⊕ Fin 2) ℝ := 0
    let θ_cz : Empty → ℝ := Empty.elim
    U ≠ 1 ∧ S₁₂ ≠ 0 ∧ S₂₂ ≠ 0 ∧
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ S₁₁ * S₁₁_inv = 1 ∧ S₂₂ ^ 2 = 0 ∧
      F_poly.halfspacePolyhedron θ_poly = constrainedZonotope c G F_cz θ_cz ∧
      (∃ (qZ : Type) (_ : Fintype qZ) (F_z : Matrix qZ (Fin 2) ℝ) (θ_z : qZ → ℝ),
        mpiFiniteSet S₁₁ (reducedPolyhedralConstraintSet F_poly U θ_poly) 1 =
          F_z.halfspacePolyhedron θ_z) ∧
      (∃ (D₁ p₁ : Type) (_ : Fintype D₁) (c₁ : Fin 2 ⊕ Fin 2 → ℝ)
          (G₁ : Matrix (Fin 2 ⊕ Fin 2) D₁ ℝ) (F₁ : Matrix p₁ D₁ ℝ) (θ₁ : p₁ → ℝ),
        phiX1 A₀ (constrainedZonotope c G F_cz θ_cz) 2 =
          constrainedZonotope c₁ G₁ F₁ θ₁) ∧
      (∃ (D₂ p₂ : Type) (_ : Fintype D₂) (c₂ : Fin 2 → ℝ)
          (G₂ : Matrix (Fin 2) D₂ ℝ) (F₂ : Matrix p₂ D₂ ℝ) (θ₂ : p₂ → ℝ),
        mpiFiniteSet S₁₁ (reducedCZConstraintSet U c G F_cz θ_cz) 1 =
          constrainedZonotope c₂ G₂ F₂ θ₂) ∧
      (0 : Fin 2 ⊕ Fin 2 → ℝ) ∈ mpiFiniteSet A₀ (F_poly.halfspacePolyhedron θ_poly) (1 + 2) := by
  dsimp only
  have hU_ne : witnessU ≠ 1 := by
    intro h
    have h00 := congr_fun (congr_fun h (Sum.inl 0)) (Sum.inl 0)
    simp [witnessU] at h00
  have hS12_ne : (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0 := by
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp at h00
  have hS22_ne : errataJordan2 ≠ 0 := by
    intro h
    have h01 := congr_fun (congr_fun h 0) 1
    simp at h01
  have hR : (Matrix.of ![![1 / 2, 0], ![0, 1 / 4]] : Matrix (Fin 2) (Fin 2) ℝ) *
      Matrix.of ![![2, 0], ![0, 4]] = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp
  have hXbar :
      (stackRows (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
          (-1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)).halfspacePolyhedron
          (fun _ ↦ 1) =
        constrainedZonotope (0 : Fin 2 ⊕ Fin 2 → ℝ) 1 (0 : Matrix Empty (Fin 2 ⊕ Fin 2) ℝ)
          Empty.elim := by
    rw [← infNormBall_eq_halfspacePolyhedron, infNormBall_eq_zonotopeSet, zonotopeSet_def]
  let A₀ := witnessU * schurBlockMatrix (Matrix.of ![![1 / 2, 0], ![0, 1 / 4]]) 1 errataJordan2 *
    witnessUᵀ
  let XbarCZ :=
    constrainedZonotope (0 : Fin 2 ⊕ Fin 2 → ℝ) 1 (0 : Matrix Empty (Fin 2 ⊕ Fin 2) ℝ) Empty.elim
  have hPhiX1_eq :
      phiX1 A₀ XbarCZ 2 =
        {x | A₀ *ᵥ x ∈ XbarCZ} ∩ XbarCZ := by
    ext x
    simp only [mem_phiX1_iff, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · simpa using h 1 (by decide)
      · simpa using h 0 (by decide)
    · rintro ⟨h1, h0⟩ k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk0 | rfl
      · have hk0' : k = 0 := Nat.lt_one_iff.mp hk0
        subst hk0'
        simpa using h0
      · simpa using h1
  have hPhiZ_cz_eq :
      mpiFiniteSet (Matrix.of ![![1 / 2, 0], ![0, 1 / 4]])
          (reducedCZConstraintSet witnessU 0 1 (0 : Matrix Empty (Fin 2 ⊕ Fin 2) ℝ) Empty.elim) 1 =
        {z | (Matrix.of ![![1 / 2, 0], ![0, 1 / 4]] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ z ∈
          reducedCZConstraintSet witnessU 0 1 (0 : Matrix Empty (Fin 2 ⊕ Fin 2) ℝ) Empty.elim} ∩
          reducedCZConstraintSet witnessU 0 1 (0 : Matrix Empty (Fin 2 ⊕ Fin 2) ℝ) Empty.elim := by
    rw [← mpiSeq_eq_mpiFiniteSet, mpiSeq_succ, mpiSeq_zero]
  refine ⟨hU_ne, hS12_ne, hS22_ne, witnessU_transpose_mul_self, witnessU_mul_transpose_self,
    hR, errataJordan2_sq, hXbar, ?_, ?_, ?_, ?_⟩
  · have hstep0 := mpiFiniteSet_halfspacePolyhedron_eq
        (Matrix.of ![![1 / 2, 0], ![0, 1 / 4]])
        ((stackRows (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
          (-1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)) * firstCols witnessU)
        (fun _ : (Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2) ↦ (1 : ℝ)) 1
    rw [← reducedPolyhedralConstraintSet_def] at hstep0
    exact ⟨_, inferInstance, _, _, hstep0⟩
  · have hstep1 := mpiStep_constrainedZonotope_of_singular A₀ 0 1
        (0 : Matrix Empty (Fin 2 ⊕ Fin 2) ℝ) Empty.elim 0 1
        (0 : Matrix Empty (Fin 2 ⊕ Fin 2) ℝ) Empty.elim
    rw [← hPhiX1_eq] at hstep1
    exact ⟨_, _, inferInstance, _, _, _, _, hstep1⟩
  · have hstep2 := mpiStep_constrainedZonotope_of_singular
        (Matrix.of ![![1 / 2, 0], ![0, 1 / 4]])
        ((firstCols witnessU)ᵀ *ᵥ (0 : Fin 2 ⊕ Fin 2 → ℝ))
        ((firstCols witnessU)ᵀ * (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ))
        (stackRows (0 : Matrix Empty (Fin 2 ⊕ Fin 2) ℝ)
          ((secondCols witnessU)ᵀ * (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)))
        (stackVec Empty.elim (-((secondCols witnessU)ᵀ *ᵥ 0)))
        ((firstCols witnessU)ᵀ *ᵥ (0 : Fin 2 ⊕ Fin 2 → ℝ))
        ((firstCols witnessU)ᵀ * (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ))
        (stackRows (0 : Matrix Empty (Fin 2 ⊕ Fin 2) ℝ)
          ((secondCols witnessU)ᵀ * (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)))
        (stackVec Empty.elim (-((secondCols witnessU)ᵀ *ᵥ 0)))
    rw [← reducedCZConstraintSet_def, ← hPhiZ_cz_eq] at hstep2
    exact ⟨_, _, inferInstance, _, _, _, _, hstep2⟩
  · rw [← infNormBall_eq_halfspacePolyhedron, mem_mpiFiniteSet_iff]
    intro k _
    simp [mulVec_zero]

end JointNonVacuity

end Papers.arxiv_2603_17686
