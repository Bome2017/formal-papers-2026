module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youqi Wu, Farzan Farnia, "The Maximum von
   Neumann Entropy Principle: Theory and Applications in Machine Learning", arXiv:2602.02117
   (v1), https://arxiv.org/abs/2602.02117. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Bipartite
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.Optimization.GameTheory.ZeroSum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import TauCeti.Analysis.Matrix.Entropy

/-!
# Preliminaries and Game-Theoretic Setup for the Maximum von Neumann Entropy Principle

This module formalizes Section 3 (`3-preliminaries.tex`) and Section 4.1 (`4-MAXVNE-Principle.tex`,
) of Wu and Farnia (`arXiv:2602.02117v1`):

1. **Classical Shannon entropy and maximum entropy principle**: `probSimplex`, `shannonEntropy`,
   `IsMaxClassicalEntropy`, nonnegativity, the uniform upper bound $\log|\mathcal{X}|$, and
   attainment at the uniform distribution.
2. **Density matrices and matrix entropies**: the density matrix cone $\mathcal{D}_n$, the
$\varepsilon$-strictly positive
   density matrix slice $\mathcal{D}_{n,\varepsilon}$, the von Neumann entropy
   $S(\rho) = -\mathrm{Tr}(\rho \log \rho)$ (`Matrix.vonNeumannEntropy`), the order-$\alpha$
   quantum Rényi entropy $S_\alpha(\rho) = (1 - \alpha)^{-1} \log \mathrm{Tr}(\rho^\alpha)$
   (`quantumRenyiEntropy`), and the quadratic (order-$2$) Rényi entropy
   $S_2(\rho) = -\log \mathrm{Tr}(\rho^2)$ (`quadraticRenyiEntropy`).
3. **Kernel-induced density matrices and kernel covariance operators**: positive semidefinite
and normalized kernels, kernel
   normalization $\widetilde{k}(x, y) = k(x, y) / \sqrt{k(x, x) k(y, y)}$, empirical Gram matrices
   $K_{ij} = k(x_i, x_j)$, trace-normalized kernel density matrices $\rho_K = K / \mathrm{Tr}(K)$,
   empirical kernel covariance matrices $\mathcal{C}$, and the trace-power identity linking the
   operator and Gram-matrix representations.
4. **Game-theoretic setup and generalized entropy** (,
   , , ,
   Definition 1 ): expected-loss models
   $L(\rho, q) = \langle \rho, \ell(q) \rangle + c(q)$, the generalized entropy (Bayes risk)
   $H(\rho) = \inf_{q \in \mathcal{Q}} L(\rho, q)$, the minimax value
   $V_\Gamma = \inf_{q \in \mathcal{Q}} \sup_{\rho \in \Gamma} L(\rho, q)$, and the Maximum Entropy
   Principle (`IsMaxGeneralizedEntropy`).
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Matrix Real

namespace Papers.arxiv_2602_02117

/-! ### Section 3.1: Classical Shannon Entropy and Maximum Entropy Principle -/

section ClassicalEntropy

/-- The classical probability simplex
$\Delta(\mathcal{X}) := \{P \in \mathbb{R}_+^{\mathcal{X}} : \sum_{x \in \mathcal{X}} P(x) = 1\}$
(`3-preliminaries.tex:3-5`, `5-theory.tex:39`). -/
def probSimplex (X : Type*) [Fintype X] : Set (X → ℝ) :=
  {P : X → ℝ | (∀ x, 0 ≤ P x) ∧ ∑ x : X, P x = 1}

theorem probSimplex_def (X : Type*) [Fintype X] :
    probSimplex X = {P : X → ℝ | (∀ x, 0 ≤ P x) ∧ ∑ x : X, P x = 1} := by rfl

@[simp]
theorem mem_probSimplex_iff {X : Type*} [Fintype X] {P : X → ℝ} :
    P ∈ probSimplex X ↔ (∀ x, 0 ≤ P x) ∧ ∑ x : X, P x = 1 := by rfl

theorem mem_Icc_of_mem_probSimplex {X : Type*} [Fintype X] {P : X → ℝ}
    (hP : P ∈ probSimplex X) (x : X) :
    P x ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨hP.1 x, ?_⟩
  rw [← hP.2]
  exact Finset.single_le_sum (fun y _ ↦ hP.1 y) (Finset.mem_univ x)

theorem convex_probSimplex (X : Type*) [Fintype X] : Convex ℝ (probSimplex X) := by
  intro P hP Q hQ a b ha hb hab
  refine ⟨fun x ↦ add_nonneg (mul_nonneg ha (hP.1 x)) (mul_nonneg hb (hQ.1 x)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hP.2, hQ.2, mul_one, hab]

theorem isCompact_probSimplex (X : Type*) [Fintype X] : IsCompact (probSimplex X) := by
  have hsub : probSimplex X ⊆ Set.pi Set.univ (fun _ : X ↦ Set.Icc (0 : ℝ) 1) :=
    fun P hP x _ ↦ mem_Icc_of_mem_probSimplex hP x
  have hclosed : IsClosed (probSimplex X) := by
    have h1 : IsClosed {P : X → ℝ | ∀ x, 0 ≤ P x} := by
      simpa only [Set.ofPred_forall] using
        isClosed_iInter fun x ↦ isClosed_le continuous_const (continuous_apply x)
    have h2 : IsClosed {P : X → ℝ | ∑ x : X, P x = 1} :=
      isClosed_eq (by fun_prop) continuous_const
    exact h1.inter h2
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hclosed hsub

variable {X : Type*} [Fintype X]

/-- Classical Shannon entropy $H(P) := -\sum_{x \in \mathcal{X}} P(x) \log P(x)$
(`3-preliminaries.tex`, ), written using `Real.negMulLog`. -/
def shannonEntropy (P : X → ℝ) : ℝ :=
  ∑ x : X, Real.negMulLog (P x)

theorem shannonEntropy_def (P : X → ℝ) :
    shannonEntropy P = ∑ x : X, Real.negMulLog (P x) := by rfl

@[simp]
theorem shannonEntropy_apply (P : X → ℝ) :
    shannonEntropy P = ∑ x : X, -(P x * Real.log (P x)) := by
  simp [shannonEntropy_def, Real.negMulLog]

theorem shannonEntropy_zero : shannonEntropy (0 : X → ℝ) = 0 := by
  simp

/-- A distribution $P^\star$ satisfies the classical maximum entropy principle over a feasible
family $\mathcal{P} \subseteq \Delta(\mathcal{X})$ (`3-preliminaries.tex`,
) if $P^\star \in \mathcal{P}$ maximizes `shannonEntropy` on
$\mathcal{P}$. -/
def IsMaxClassicalEntropy (Pset : Set (X → ℝ)) (PStar : X → ℝ) : Prop :=
  PStar ∈ Pset ∧ ∀ P ∈ Pset, shannonEntropy P ≤ shannonEntropy PStar

theorem isMaxClassicalEntropy_def (Pset : Set (X → ℝ)) (PStar : X → ℝ) :
    IsMaxClassicalEntropy Pset PStar =
      (PStar ∈ Pset ∧ ∀ P ∈ Pset, shannonEntropy P ≤ shannonEntropy PStar) := by rfl

@[simp]
theorem isMaxClassicalEntropy_iff {Pset : Set (X → ℝ)} {PStar : X → ℝ} :
    IsMaxClassicalEntropy Pset PStar ↔
      PStar ∈ Pset ∧ ∀ P ∈ Pset, shannonEntropy P ≤ shannonEntropy PStar := by rfl

/-- For any probability distribution $P \in \Delta(\mathcal{X})$, the Shannon entropy $H(P)$ is
nonnegative. -/
theorem shannonEntropy_nonneg {P : X → ℝ} (hP : P ∈ probSimplex X) :
    0 ≤ shannonEntropy P := by
  rw [shannonEntropy_def]
  refine Finset.sum_nonneg fun x _ ↦ ?_
  have hx := mem_Icc_of_mem_probSimplex hP x
  exact Real.negMulLog_nonneg hx.1 hx.2

/-- At any deterministic vertex distribution $\delta_x \in \Delta(\mathcal{X})$, the Shannon entropy
vanishes. -/
theorem shannonEntropy_single [DecidableEq X] (x : X) :
    shannonEntropy (Pi.single x (1 : ℝ)) = 0 := by
  rw [shannonEntropy_def]
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  by_cases hyx : y = x
  · subst hyx; simp
  · simp [Pi.single_eq_of_ne hyx]

/-- The uniform distribution `(Fintype.card X : ℝ)⁻¹` lies in the probability simplex when
`X` is nonempty. -/
theorem uniform_mem_probSimplex [Nonempty X] :
    (fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) ∈ probSimplex X := by
  have hcard : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _), ?_⟩
  simp [Finset.sum_const, nsmul_eq_mul, hcard]

/-- The uniform distribution `(Fintype.card X : ℝ)⁻¹` on a nonempty finite alphabet $\mathcal{X}$
has Shannon entropy $\log |\mathcal{X}|$. -/
theorem shannonEntropy_uniform [Nonempty X] :
    shannonEntropy (fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) = Real.log (Fintype.card X) := by
  have hcard : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [shannonEntropy_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.negMulLog,
    Real.log_inv]
  field_simp [hcard]

/-- On a nonempty finite alphabet $\mathcal{X}$, the Shannon entropy of any $P \in \Delta(X)$ is at
most $\log |\mathcal{X}|$. -/
theorem shannonEntropy_le_log_card [Nonempty X] {P : X → ℝ} (hP : P ∈ probSimplex X) :
    shannonEntropy P ≤ Real.log (Fintype.card X) := by
  have hcard_pos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ne : (Fintype.card X : ℝ) ≠ 0 := hcard_pos.ne'
  have hjensen := Real.concaveOn_negMulLog.le_map_sum
    (t := Finset.univ) (w := fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) (p := P)
    (fun _ _ ↦ inv_nonneg.mpr hcard_pos.le)
    (by simp [Finset.sum_const, nsmul_eq_mul, hcard_ne])
    (fun x _ ↦ hP.1 x)
  simp only [smul_eq_mul, ← Finset.mul_sum, hP.2, mul_one] at hjensen
  rw [← shannonEntropy_def] at hjensen
  have hmul := mul_le_mul_of_nonneg_left hjensen hcard_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hcard_ne, one_mul] at hmul
  refine hmul.trans_eq ?_
  rw [Real.negMulLog, Real.log_inv]
  field_simp [hcard_ne]

/-- The uniform distribution maximizes Shannon entropy over the full probability simplex
$\Delta(\mathcal{X})$. -/
theorem isMaxClassicalEntropy_probSimplex_uniform [Nonempty X] :
    IsMaxClassicalEntropy (probSimplex X) (fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) := by
  refine ⟨uniform_mem_probSimplex, fun P hP ↦ ?_⟩
  rw [shannonEntropy_uniform]
  exact shannonEntropy_le_log_card hP

end ClassicalEntropy

/-! ### Section 3.2: Density Matrices, $\mathcal{D}_{n,\varepsilon}$, and Matrix Entropies -/

section MatrixEntropies

/-- The set $\mathcal{D}_n := \{\rho \succeq 0 : \mathrm{Tr}(\rho) = 1\}$ of $n \times n$ density
matrices (`3-preliminaries.tex`, , `4-MAXVNE-Principle.tex:112`). -/
def densityMatrixSet (n 𝕜 : Type*) [RCLike 𝕜] [Fintype n] : Set (Matrix n n 𝕜) :=
  {ρ : Matrix n n 𝕜 | ρ.IsDensityMatrix}

theorem densityMatrixSet_def (n 𝕜 : Type*) [RCLike 𝕜] [Fintype n] :
    densityMatrixSet n 𝕜 = {ρ : Matrix n n 𝕜 | ρ.IsDensityMatrix} := by rfl

/-- The compact slice $\mathcal{D}_{n,\varepsilon} := \{\rho \in \mathcal{D}_n :
\rho \succeq \varepsilon I\}$ of density matrices bounded below by $\varepsilon I$ in the Löwner
order (`4-MAXVNE-Principle.tex`, ). -/
def epsDensityMatrixSet (n 𝕜 : Type*) [RCLike 𝕜] [Fintype n] [DecidableEq n] (ε : ℝ) :
    Set (Matrix n n 𝕜) :=
  {ρ : Matrix n n 𝕜 | ρ.IsDensityMatrix ∧ (ρ - (ε : 𝕜) • (1 : Matrix n n 𝕜)).PosSemidef}

theorem epsDensityMatrixSet_def (n 𝕜 : Type*) [RCLike 𝕜] [Fintype n] [DecidableEq n] (ε : ℝ) :
    epsDensityMatrixSet n 𝕜 ε =
      {ρ : Matrix n n 𝕜 | ρ.IsDensityMatrix ∧ (ρ - (ε : 𝕜) • (1 : Matrix n n 𝕜)).PosSemidef} := by
  rfl

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]

@[simp]
theorem mem_densityMatrixSet_iff {ρ : Matrix n n 𝕜} :
    ρ ∈ densityMatrixSet n 𝕜 ↔ ρ.IsDensityMatrix := by rfl

@[simp]
theorem mem_epsDensityMatrixSet_iff [DecidableEq n] {ε : ℝ} {ρ : Matrix n n 𝕜} :
    ρ ∈ epsDensityMatrixSet n 𝕜 ε ↔
      ρ.IsDensityMatrix ∧ (ρ - (ε : 𝕜) • (1 : Matrix n n 𝕜)).PosSemidef := by rfl

theorem epsDensityMatrixSet_subset_densityMatrixSet [DecidableEq n] (ε : ℝ) :
    epsDensityMatrixSet n 𝕜 ε ⊆ densityMatrixSet n 𝕜 :=
  fun _ h ↦ h.1

/-- For a diagonal probability distribution $P \in \Delta_n$, the diagonal matrix
$\mathrm{diag}(P)$ is a density matrix (`3-preliminaries.tex`, ). -/
theorem isDensityMatrix_diagonal_of_mem_probSimplex [DecidableEq n] {P : n → ℝ}
    (hP : P ∈ probSimplex n) :
    (Matrix.diagonal fun i ↦ (P i : 𝕜)).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨Matrix.PosSemidef.diagonal fun i ↦ by simpa using hP.1 i, ?_⟩
  simp only [Matrix.trace_diagonal, ← RCLike.ofReal_sum, hP.2, RCLike.ofReal_one]

/-- The order-$\alpha$ quantum Rényi entropy
$S_\alpha(\rho) := \frac{1}{1 - \alpha} \log \mathrm{Tr}(\rho^\alpha)$ (`3-preliminaries.tex`,
, `9-proofs.tex`, ). -/
def quantumRenyiEntropy [DecidableEq n] (α : ℝ) (ρ : Matrix n n 𝕜) : ℝ :=
  (1 - α)⁻¹ * Real.log (RCLike.re (cfc (fun t : ℝ ↦ t ^ α) ρ).trace)

theorem quantumRenyiEntropy_def [DecidableEq n] (α : ℝ) (ρ : Matrix n n 𝕜) :
    quantumRenyiEntropy α ρ =
      (1 - α)⁻¹ * Real.log (RCLike.re (cfc (fun t : ℝ ↦ t ^ α) ρ).trace) := by rfl

@[simp]
theorem quantumRenyiEntropy_apply [DecidableEq n] (α : ℝ) (ρ : Matrix n n 𝕜) :
    quantumRenyiEntropy α ρ =
      (1 - α)⁻¹ * Real.log (RCLike.re (cfc (fun t : ℝ ↦ t ^ α) ρ).trace) := by rfl

/-- For a Hermitian matrix $\rho$, the order-$\alpha$ quantum Rényi entropy equals
$\frac{1}{1-\alpha} \log \sum_{i=1}^n \lambda_i(\rho)^\alpha$ (`3-preliminaries.tex`,
). -/
theorem IsHermitian.quantumRenyiEntropy_eq_sum_eigenvalues [DecidableEq n] {ρ : Matrix n n 𝕜}
    (hρ : ρ.IsHermitian) (α : ℝ) :
    quantumRenyiEntropy α ρ = (1 - α)⁻¹ * Real.log (∑ i : n, hρ.eigenvalues i ^ α) := by
  rw [quantumRenyiEntropy_def, hρ.trace_cfc, map_sum]
  simp only [RCLike.ofReal_re]

/-- The quadratic (order-$2$) quantum Rényi entropy $S_2(\rho) := -\log \mathrm{Tr}(\rho^2)$
(`3-preliminaries.tex`, ). -/
def quadraticRenyiEntropy (ρ : Matrix n n 𝕜) : ℝ :=
  -Real.log (RCLike.re (ρ * ρ).trace)

theorem quadraticRenyiEntropy_def (ρ : Matrix n n 𝕜) :
    quadraticRenyiEntropy ρ = -Real.log (RCLike.re (ρ * ρ).trace) := by rfl

@[simp]
theorem quadraticRenyiEntropy_apply (ρ : Matrix n n 𝕜) :
    quadraticRenyiEntropy ρ = -Real.log (RCLike.re (ρ * ρ).trace) := by rfl

/-- For any Hermitian matrix $\rho$, the quadratic Rényi entropy
$S_2(\rho) = -\log \mathrm{Tr}(\rho^2)$ agrees with the order-$2$ specialization of
`quantumRenyiEntropy` (`3-preliminaries.tex`, ). -/
theorem IsHermitian.quadraticRenyiEntropy_eq_quantumRenyiEntropy_two [DecidableEq n]
    {ρ : Matrix n n 𝕜} (hρ : ρ.IsHermitian) :
    quadraticRenyiEntropy ρ = quantumRenyiEntropy 2 ρ := by
  rw [quadraticRenyiEntropy_def, quantumRenyiEntropy_def]
  have hcfc : cfc (fun t : ℝ ↦ t ^ (2 : ℝ)) ρ = ρ * ρ := by
    have hpow : (fun t : ℝ ↦ t ^ (2 : ℝ)) = fun t : ℝ ↦ t ^ (2 : ℕ) := by
      ext t; exact Real.rpow_two t
    rw [hpow, cfc_pow_id (R := ℝ) ρ 2 hρ.isSelfAdjoint, sq]
  rw [hcfc]
  ring

/-- For any density matrix $\rho \in \mathcal{D}_n$, $\mathrm{Tr}(\rho^2) = \sum_i \lambda_i(\rho)^2
\in (0, 1]$, so the quadratic Rényi entropy $S_2(\rho)$ is nonnegative. -/
theorem IsDensityMatrix.quadraticRenyiEntropy_nonneg {ρ : Matrix n n 𝕜}
    (hρ : ρ.IsDensityMatrix) :
    0 ≤ quadraticRenyiEntropy ρ := by
  classical
  have : Nonempty n := hρ.nonempty
  have hsq : RCLike.re (ρ * ρ).trace = ∑ i : n, hρ.isHermitian.eigenvalues i ^ 2 := by
    have hcfc : cfc (fun t : ℝ ↦ t ^ (2 : ℕ)) ρ = ρ * ρ := by
      rw [cfc_pow_id (R := ℝ) ρ 2 hρ.isHermitian.isSelfAdjoint, sq]
    rw [← hcfc, hρ.isHermitian.trace_cfc, map_sum]
    simp only [RCLike.ofReal_re]
  have hsum_eig : ∑ i : n, hρ.isHermitian.eigenvalues i = 1 := by
    simpa [hρ.isHermitian.trace_eq_sum_eigenvalues] using hρ.re_trace
  have hpos : 0 < RCLike.re (ρ * ρ).trace := by
    have hsq_pos : (ρ * ρ).PosSemidef := by
      simpa [hρ.isHermitian.eq] using Matrix.posSemidef_conjTranspose_mul_self ρ
    have hsq_ne : ρ * ρ ≠ 0 := by
      intro h0
      have htr0 : RCLike.re (ρ * ρ).trace = 0 := by simp [h0]
      rw [hsq] at htr0
      have hall : ∀ i : n, hρ.isHermitian.eigenvalues i = 0 := fun i ↦ by
        have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp htr0 i
          (Finset.mem_univ i)
        exact sq_eq_zero_iff.mp hi
      have : (1 : ℝ) = 0 := by
        rw [← hsum_eig]
        exact Finset.sum_eq_zero fun i _ ↦ hall i
      norm_num at this
    exact hsq_pos.re_trace_pos_of_ne_zero hsq_ne
  have hle : RCLike.re (ρ * ρ).trace ≤ 1 := by
    rw [hsq, ← hsum_eig]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi0 : 0 ≤ hρ.isHermitian.eigenvalues i := hρ.posSemidef.eigenvalues_nonneg i
    have hi1 : hρ.isHermitian.eigenvalues i ≤ 1 := by
      rw [← hsum_eig]
      exact Finset.single_le_sum (fun j _ ↦ hρ.posSemidef.eigenvalues_nonneg j) (Finset.mem_univ i)
    nlinarith
  rw [quadraticRenyiEntropy_def, neg_nonneg]
  exact Real.log_nonpos hpos.le hle

end MatrixEntropies

/-! ### Section 3.3: Kernel-Induced Density Matrices and Kernel Covariance Operators -/

section KernelDensityMatrices

variable {X : Type*}

/-- The empirical kernel (Gram) matrix $K \in \mathbb{R}^{n \times n}$ with entries
$K_{ij} := k(x_i, x_j)$ (`3-preliminaries.tex`, ). -/
def kernelGramMatrix {n : Type*} (k : X → X → ℝ) (x : n → X) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ k (x i) (x j)

theorem kernelGramMatrix_def {n : Type*} (k : X → X → ℝ) (x : n → X) :
    kernelGramMatrix k x = Matrix.of fun i j ↦ k (x i) (x j) := by rfl

@[simp]
theorem kernelGramMatrix_apply {n : Type*} (k : X → X → ℝ) (x : n → X) (i j : n) :
    kernelGramMatrix k x i j = k (x i) (x j) := by rfl

/-- A kernel $k : \mathcal{X} \times \mathcal{X} \to \mathbb{R}$ is positive semidefinite if every
finite empirical Gram matrix $K_{ij} = k(x_i, x_j)$ is positive semidefinite
(`3-preliminaries.tex:59-67`). -/
def IsPosSemidefKernel (k : X → X → ℝ) : Prop :=
  ∀ (m : ℕ) (x : Fin m → X), (kernelGramMatrix k x).PosSemidef

theorem isPosSemidefKernel_def (k : X → X → ℝ) :
    IsPosSemidefKernel k = ∀ (m : ℕ) (x : Fin m → X), (kernelGramMatrix k x).PosSemidef := by rfl

@[simp]
theorem isPosSemidefKernel_iff {k : X → X → ℝ} :
    IsPosSemidefKernel k ↔ ∀ (m : ℕ) (x : Fin m → X), (kernelGramMatrix k x).PosSemidef := by rfl

/-- Any positive semidefinite kernel produces a positive semidefinite Gram matrix on any finite
index type `n`. -/
theorem IsPosSemidefKernel.posSemidef_kernelGramMatrix {n : Type*} [Finite n]
    {k : X → X → ℝ} (hk : IsPosSemidefKernel k) (x : n → X) :
    (kernelGramMatrix k x).PosSemidef := by
  have : Fintype n := Fintype.ofFinite n
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  have hsub : kernelGramMatrix k x = (kernelGramMatrix k (x ∘ e.symm)).submatrix e e := by
    ext i j; simp [kernelGramMatrix]
  rw [hsub]
  exact (hk (Fintype.card n) (x ∘ e.symm)).submatrix e

/-- A kernel function $k : \mathcal{X} \times \mathcal{X} \to \mathbb{R}$ is *normalized* if
$k(x, x) = 1$ for every $x \in \mathcal{X}$ (`3-preliminaries.tex:67`). -/
def IsNormalizedKernel (k : X → X → ℝ) : Prop :=
  ∀ x : X, k x x = 1

theorem isNormalizedKernel_def (k : X → X → ℝ) :
    IsNormalizedKernel k = ∀ x : X, k x x = 1 := by rfl

@[simp]
theorem isNormalizedKernel_iff {k : X → X → ℝ} :
    IsNormalizedKernel k ↔ ∀ x : X, k x x = 1 := by rfl

/-- The cosine/diagonal normalization $\widetilde{k}(x, y) := k(x, y) / \sqrt{k(x, x) k(y, y)}$ of
a kernel $k$ (`3-preliminaries.tex:67`). -/
def normalizeKernel (k : X → X → ℝ) (x y : X) : ℝ :=
  k x y / Real.sqrt (k x x * k y y)

theorem normalizeKernel_def (k : X → X → ℝ) (x y : X) :
    normalizeKernel k x y = k x y / Real.sqrt (k x x * k y y) := by rfl

@[simp]
theorem normalizeKernel_apply (k : X → X → ℝ) (x y : X) :
    normalizeKernel k x y = k x y / Real.sqrt (k x x * k y y) := by rfl

/-- If $k(x, x) > 0$ for all $x \in \mathcal{X}$, then $\widetilde{k}(x, y) =
k(x, y) / \sqrt{k(x, x) k(y, y)}$ is a normalized kernel (`3-preliminaries.tex:67`). -/
theorem isNormalizedKernel_normalizeKernel {k : X → X → ℝ} (hk_pos : ∀ x : X, 0 < k x x) :
    IsNormalizedKernel (normalizeKernel k) := by
  intro x
  have hx : 0 < k x x := hk_pos x
  rw [normalizeKernel_apply, ← sq, Real.sqrt_sq hx.le, div_self hx.ne']

/-- If $k$ is a positive semidefinite kernel with $k(x, x) > 0$ for all $x \in \mathcal{X}$, then
$\widetilde{k}(x, y) = k(x, y) / \sqrt{k(x, x) k(y, y)}$ is both positive semidefinite and
normalized (`3-preliminaries.tex:67`). -/
theorem isPosSemidefKernel_normalizeKernel {k : X → X → ℝ} (hk : IsPosSemidefKernel k)
    (hk_pos : ∀ x : X, 0 < k x x) :
    IsPosSemidefKernel (normalizeKernel k) := by
  intro m x
  let d : Fin m → ℝ := fun i ↦ (Real.sqrt (k (x i) (x i)))⁻¹
  have hgram : kernelGramMatrix (normalizeKernel k) x =
      Matrix.diagonal d * kernelGramMatrix k x * (Matrix.diagonal d)ᵀ := by
    ext i j
    rw [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [kernelGramMatrix_apply, normalizeKernel_apply, d]
    rw [Real.sqrt_mul (hk_pos (x i)).le]
    ring
  rw [hgram, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (hk m x).mul_mul_conjTranspose_same (Matrix.diagonal d)

/-- For a normalized kernel $k$, the trace of the $n \times n$ Gram matrix $K_{ij} = k(x_i, x_j)$ is
$n$ (`3-preliminaries.tex:72`). -/
theorem IsNormalizedKernel.trace_kernelGramMatrix {n : Type*} [Fintype n]
    {k : X → X → ℝ} (hk : IsNormalizedKernel k) (x : n → X) :
    (kernelGramMatrix k x).trace = Fintype.card n := by
  have hk' : ∀ z, k z z = 1 := isNormalizedKernel_iff.mp hk
  simp [Matrix.trace, kernelGramMatrix_apply, hk']

/-- The trace-normalized kernel-induced density matrix $\rho_K := K / \mathrm{Tr}(K)$
(`3-preliminaries.tex`, ). -/
def traceNormalizedMatrix {n : Type*} [Fintype n] (K : Matrix n n ℝ) : Matrix n n ℝ :=
  K.trace⁻¹ • K

theorem traceNormalizedMatrix_def {n : Type*} [Fintype n] (K : Matrix n n ℝ) :
    traceNormalizedMatrix K = K.trace⁻¹ • K := by rfl

@[simp]
theorem traceNormalizedMatrix_apply {n : Type*} [Fintype n] (K : Matrix n n ℝ) (i j : n) :
    traceNormalizedMatrix K i j = K.trace⁻¹ * K i j := by rfl

/-- Any positive semidefinite matrix $K \succeq 0$ with positive trace $\mathrm{Tr}(K) > 0$ induces
a valid density matrix $\rho_K = K / \mathrm{Tr}(K)$ (`3-preliminaries.tex:69-74`). -/
theorem isDensityMatrix_traceNormalizedMatrix {n : Type*} [Fintype n] {K : Matrix n n ℝ}
    (hK : K.PosSemidef) (htr : 0 < K.trace) :
    (traceNormalizedMatrix K).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨hK.smul (inv_nonneg.mpr htr.le), ?_⟩
  rw [traceNormalizedMatrix_def, Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ htr.ne']

/-- The kernel-induced density matrix $\rho_K := K / \mathrm{Tr}(K)$ associated to kernel $k$ and
samples $x_1, \dots, x_n$ (`3-preliminaries.tex`, ). -/
def kernelDensityMatrix {n : Type*} [Fintype n] (k : X → X → ℝ) (x : n → X) : Matrix n n ℝ :=
  traceNormalizedMatrix (kernelGramMatrix k x)

theorem kernelDensityMatrix_def {n : Type*} [Fintype n] (k : X → X → ℝ) (x : n → X) :
    kernelDensityMatrix k x = traceNormalizedMatrix (kernelGramMatrix k x) := by rfl

/-- When $k$ is a normalized kernel, $\mathrm{Tr}(K) = n$ and
$\rho_K = \frac{1}{n} K$ (`3-preliminaries.tex:69-72`). -/
theorem IsNormalizedKernel.kernelDensityMatrix_eq_inv_card_smul {n : Type*} [Fintype n]
    {k : X → X → ℝ} (hk : IsNormalizedKernel k) (x : n → X) :
    kernelDensityMatrix k x = (Fintype.card n : ℝ)⁻¹ • kernelGramMatrix k x := by
  rw [kernelDensityMatrix_def, traceNormalizedMatrix_def, hk.trace_kernelGramMatrix]

/-- For a normalized positive semidefinite kernel $k$ on a nonempty sample $x_1, \dots, x_n$, the
kernel-induced matrix $\rho_K = K / \mathrm{Tr}(K)$ is a density matrix
(`3-preliminaries.tex:72-74`). -/
theorem isDensityMatrix_kernelDensityMatrix {n : Type*} [Fintype n] [Nonempty n]
    {k : X → X → ℝ} (hk_psd : IsPosSemidefKernel k) (hk_norm : IsNormalizedKernel k)
    (x : n → X) :
    (kernelDensityMatrix k x).IsDensityMatrix := by
  refine isDensityMatrix_traceNormalizedMatrix (hk_psd.posSemidef_kernelGramMatrix x) ?_
  rw [hk_norm.trace_kernelGramMatrix]
  exact Nat.cast_pos.mpr Fintype.card_pos

/-- Feature-map kernel $k_\phi(x, y) := \langle \phi(x), \phi(y) \rangle$ associated with an
embedding $\phi : \mathcal{X} \to \mathbb{R}^d$ (`3-preliminaries.tex:60-66`,
`5-theory.tex`, ). -/
def featureKernel {d : Type*} [Fintype d] (φ : X → EuclideanSpace ℝ d) (x y : X) : ℝ :=
  ⟪φ x, φ y⟫_ℝ

theorem featureKernel_def {d : Type*} [Fintype d] (φ : X → EuclideanSpace ℝ d) (x y : X) :
    featureKernel φ x y = ⟪φ x, φ y⟫_ℝ := by rfl

@[simp]
theorem featureKernel_apply {d : Type*} [Fintype d] (φ : X → EuclideanSpace ℝ d) (x y : X) :
    featureKernel φ x y = ⟪φ x, φ y⟫_ℝ := by rfl

/-- Every feature-map kernel $k_\phi(x, y) = \langle \phi(x), \phi(y) \rangle$ is positive
semidefinite (`3-preliminaries.tex:67`). -/
theorem isPosSemidefKernel_featureKernel {d : Type*} [Fintype d] (φ : X → EuclideanSpace ℝ d) :
    IsPosSemidefKernel (featureKernel φ) := by
  intro m x
  let Φ : Matrix d (Fin m) ℝ := Matrix.of fun a i ↦ (φ (x i)).ofLp a
  have hgram : kernelGramMatrix (featureKernel φ) x = Φᵀ * Φ := by
    ext i j
    simp [kernelGramMatrix, featureKernel, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Matrix.mul_apply, Φ, mul_comm]
  rw [hgram, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_conjTranspose_mul_self Φ

/-- A feature-map kernel $k_\phi$ is normalized if and only if $\|\phi(x)\|_2 = 1$ for every
$x \in \mathcal{X}$ (`5-theory.tex`, ). -/
theorem isNormalizedKernel_featureKernel_iff {d : Type*} [Fintype d]
    (φ : X → EuclideanSpace ℝ d) :
    IsNormalizedKernel (featureKernel φ) ↔ ∀ x : X, ‖φ x‖ = 1 := by
  simp only [isNormalizedKernel_iff, featureKernel_apply, real_inner_self_eq_norm_sq]
  refine ⟨fun h x ↦ ?_, fun h x ↦ by rw [h x, one_pow]⟩
  have hx := h x
  nlinarith [norm_nonneg (φ x)]

/-- The scaled feature-synthesis matrix $\Phi \in \mathbb{R}^{d \times n}$ with columns
$\frac{1}{\sqrt{n}} \phi(x_i)$, so that the empirical covariance matrix is
$\mathcal{C} = \Phi \Phi^\top = \frac{1}{n} \sum_{i=1}^n \phi(x_i) \phi(x_i)^\top$ and the
normalized Gram matrix is $\frac{1}{n} K = \Phi^\top \Phi$ (`3-preliminaries.tex`,
). -/
def scaledFeatureMatrix {n d : Type*} [Fintype n] (φ : X → d → ℝ) (x : n → X) :
    Matrix d n ℝ :=
  Matrix.of fun a i ↦ (Real.sqrt (Fintype.card n))⁻¹ * φ (x i) a

theorem scaledFeatureMatrix_def {n d : Type*} [Fintype n] (φ : X → d → ℝ) (x : n → X) :
    scaledFeatureMatrix φ x =
      Matrix.of fun a i ↦ (Real.sqrt (Fintype.card n))⁻¹ * φ (x i) a := by rfl

@[simp]
theorem scaledFeatureMatrix_apply {n d : Type*} [Fintype n] (φ : X → d → ℝ) (x : n → X)
    (a : d) (i : n) :
    scaledFeatureMatrix φ x a i = (Real.sqrt (Fintype.card n))⁻¹ * φ (x i) a := by rfl

/-- The empirical kernel covariance matrix
$\mathcal{C} := \frac{1}{n} \sum_{i=1}^n \phi(x_i) \otimes \phi(x_i)$ (`3-preliminaries.tex`,
). -/
def kernelCovarianceMatrix {n d : Type*} [Fintype n] (φ : X → d → ℝ) (x : n → X) :
    Matrix d d ℝ :=
  (Fintype.card n : ℝ)⁻¹ • ∑ i : n, Matrix.vecMulVec (φ (x i)) (φ (x i))

theorem kernelCovarianceMatrix_def {n d : Type*} [Fintype n] (φ : X → d → ℝ) (x : n → X) :
    kernelCovarianceMatrix φ x =
      (Fintype.card n : ℝ)⁻¹ • ∑ i : n, Matrix.vecMulVec (φ (x i)) (φ (x i)) := by rfl

/-- Factorization $\mathcal{C} = \Phi \Phi^\top$ of the empirical kernel covariance matrix in terms
of `scaledFeatureMatrix`. -/
theorem kernelCovarianceMatrix_eq_mul_transpose {n d : Type*} [Fintype n]
    (φ : X → d → ℝ) (x : n → X) :
    kernelCovarianceMatrix φ x =
      scaledFeatureMatrix φ x * (scaledFeatureMatrix φ x)ᵀ := by
  ext a b
  simp only [kernelCovarianceMatrix_def, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, Finset.mul_sum, Matrix.mul_apply,
    Matrix.transpose_apply, scaledFeatureMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsq : Real.sqrt (Fintype.card n) * Real.sqrt (Fintype.card n) = Fintype.card n :=
    Real.mul_self_sqrt (Nat.cast_nonneg _)
  calc (Fintype.card n : ℝ)⁻¹ * (φ (x i) a * φ (x i) b)
      = (Real.sqrt (Fintype.card n) * Real.sqrt (Fintype.card n))⁻¹ *
          (φ (x i) a * φ (x i) b) := by rw [hsq]
    _ = (Real.sqrt (Fintype.card n))⁻¹ * φ (x i) a *
          ((Real.sqrt (Fintype.card n))⁻¹ * φ (x i) b) := by rw [mul_inv]; ring

/-- Factorization $\frac{1}{n} K = \Phi^\top \Phi$ of the normalized empirical Gram matrix in terms
of `scaledFeatureMatrix`. -/
theorem inv_card_smul_kernelGramMatrix_eq_transpose_mul {n d : Type*} [Fintype n] [Fintype d]
    (φ : X → EuclideanSpace ℝ d) (x : n → X) :
    (Fintype.card n : ℝ)⁻¹ • kernelGramMatrix (featureKernel φ) x =
      (scaledFeatureMatrix (fun z a ↦ (φ z).ofLp a) x)ᵀ *
        scaledFeatureMatrix (fun z a ↦ (φ z).ofLp a) x := by
  ext i j
  simp only [Matrix.smul_apply, kernelGramMatrix_apply, featureKernel_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, smul_eq_mul,
     Finset.mul_sum, Matrix.mul_apply, Matrix.transpose_apply, scaledFeatureMatrix_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hsq : Real.sqrt (Fintype.card n) * Real.sqrt (Fintype.card n) = Fintype.card n :=
    Real.mul_self_sqrt (Nat.cast_nonneg _)
  calc (Fintype.card n : ℝ)⁻¹ * ((φ (x j)).ofLp a * (φ (x i)).ofLp a)
      = (Real.sqrt (Fintype.card n) * Real.sqrt (Fintype.card n))⁻¹ *
          ((φ (x j)).ofLp a * (φ (x i)).ofLp a) := by rw [hsq]
    _ = (Real.sqrt (Fintype.card n))⁻¹ * (φ (x i)).ofLp a *
          ((Real.sqrt (Fintype.card n))⁻¹ * (φ (x j)).ofLp a) := by rw [mul_inv]; ring

/-- **Operator vs. Gram-matrix spectral equivalence** (`3-preliminaries.tex:92-94`): for all powers
$k \ge 1$, the trace of $\mathcal{C}^k$ coincides with the trace of
$\bigl(\frac{1}{n} K\bigr)^k$ (and in particular with $\mathrm{Tr}(\rho_K^k)$ for normalized
kernels), so the Rényi and polynomial spectral functionals of the kernel covariance operator and
the kernel-induced density matrix coincide. -/
theorem trace_kernelCovarianceMatrix_pow_eq {n d : Type*} [Fintype n] [DecidableEq n]
    [Fintype d] [DecidableEq d] (φ : X → EuclideanSpace ℝ d) (x : n → X) {k : ℕ} (hk : 1 ≤ k) :
    (kernelCovarianceMatrix (fun z a ↦ (φ z).ofLp a) x ^ k).trace =
      (((Fintype.card n : ℝ)⁻¹ • kernelGramMatrix (featureKernel φ) x) ^ k).trace := by
  rw [kernelCovarianceMatrix_eq_mul_transpose, inv_card_smul_kernelGramMatrix_eq_transpose_mul]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.trace_mul_conjTranspose_pow_eq
      (scaledFeatureMatrix (fun z a ↦ (φ z).ofLp a) x) k hk

end KernelDensityMatrices

/-! ### Section 4.1: Game-Theoretic Setup and Generalized Entropy -/

section GameSetup

/-- Expected-loss model $L(\rho, q) := \langle \rho, \ell(q) \rangle + c(q)$ on a real inner
product space $\mathsf{E}$ (`4-MAXVNE-Principle.tex`, ). -/
def expectedLoss {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ℓ : F → E) (c : F → ℝ) (ρ : E) (q : F) : ℝ :=
  ⟪ρ, ℓ q⟫_ℝ + c q

theorem expectedLoss_def {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ℓ : F → E) (c : F → ℝ) (ρ : E) (q : F) :
    expectedLoss ℓ c ρ q = ⟪ρ, ℓ q⟫_ℝ + c q := by rfl

@[simp]
theorem expectedLoss_apply {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ℓ : F → E) (c : F → ℝ) (ρ : E) (q : F) :
    expectedLoss ℓ c ρ q = ⟪ρ, ℓ q⟫_ℝ + c q := by rfl

/-- The generalized entropy (Bayes risk) $H(\rho) := \inf_{q \in \mathcal{Q}} L(\rho, q)$ induced
by a loss $L : \mathsf{E} \to \mathsf{F} \to \mathbb{R}$ over an action set $\mathcal{Q}$
(`4-MAXVNE-Principle.tex`, ). -/
def generalizedEntropy {E F : Type*} (Q : Set F) (L : E → F → ℝ) (ρ : E) : ℝ :=
  sInf ((fun q ↦ L ρ q) '' Q)

theorem generalizedEntropy_def {E F : Type*} (Q : Set F) (L : E → F → ℝ) (ρ : E) :
    generalizedEntropy Q L ρ = sInf ((fun q ↦ L ρ q) '' Q) := by rfl

@[simp]
theorem generalizedEntropy_apply {E F : Type*} (Q : Set F) (L : E → F → ℝ) (ρ : E) :
    generalizedEntropy Q L ρ = sInf ((fun q ↦ L ρ q) '' Q) := by rfl

/-- The minimax value $V_\Gamma := \inf_{q \in \mathcal{Q}} \sup_{\rho \in \Gamma} L(\rho, q)$ of
the statistical game between Nature ($\rho \in \Gamma$) and the decision maker ($q \in \mathcal{Q}$)
(`4-MAXVNE-Principle.tex`, ). -/
def gameMinimaxValue {E F : Type*} (Γ : Set E) (Q : Set F) (L : E → F → ℝ) : ℝ :=
  GameTheory.minimaxValue Q Γ (fun q ρ ↦ L ρ q)

theorem gameMinimaxValue_def {E F : Type*} (Γ : Set E) (Q : Set F) (L : E → F → ℝ) :
    gameMinimaxValue Γ Q L = sInf ((fun q ↦ sSup ((fun ρ ↦ L ρ q) '' Γ)) '' Q) := by rfl

/-- The maximin value $\sup_{\rho \in \Gamma} \inf_{q \in \mathcal{Q}} L(\rho, q) =
\sup_{\rho \in \Gamma} H(\rho)$ of the game (`4-MAXVNE-Principle.tex`,
). -/
def gameMaximinValue {E F : Type*} (Γ : Set E) (Q : Set F) (L : E → F → ℝ) : ℝ :=
  GameTheory.maximinValue Q Γ (fun q ρ ↦ L ρ q)

theorem gameMaximinValue_def {E F : Type*} (Γ : Set E) (Q : Set F) (L : E → F → ℝ) :
    gameMaximinValue Γ Q L = sSup ((fun ρ ↦ sInf ((fun q ↦ L ρ q) '' Q)) '' Γ) := by rfl

@[simp]
theorem gameMaximinValue_eq_sSup_generalizedEntropy {E F : Type*}
    (Γ : Set E) (Q : Set F) (L : E → F → ℝ) :
    gameMaximinValue Γ Q L = sSup (generalizedEntropy Q L '' Γ) := by rfl

/-- **Definition 1 (Maximum Entropy Principle)** (`4-MAXVNE-Principle.tex`,
): given a feasible set $\Gamma$, a state $\rho^\star$ is selected by the
maximum generalized entropy principle if $\rho^\star \in \arg\max_{\rho \in \Gamma} H(\rho)$. -/
def IsMaxGeneralizedEntropy {E F : Type*} (Γ : Set E) (Q : Set F) (L : E → F → ℝ)
    (ρStar : E) : Prop :=
  ρStar ∈ Γ ∧ ∀ ρ ∈ Γ, generalizedEntropy Q L ρ ≤ generalizedEntropy Q L ρStar

theorem isMaxGeneralizedEntropy_def {E F : Type*} (Γ : Set E) (Q : Set F) (L : E → F → ℝ)
    (ρStar : E) :
    IsMaxGeneralizedEntropy Γ Q L ρStar =
      (ρStar ∈ Γ ∧ ∀ ρ ∈ Γ, generalizedEntropy Q L ρ ≤ generalizedEntropy Q L ρStar) := by rfl

@[simp]
theorem isMaxGeneralizedEntropy_iff {E F : Type*} {Γ : Set E} {Q : Set F} {L : E → F → ℝ}
    {ρStar : E} :
    IsMaxGeneralizedEntropy Γ Q L ρStar ↔
      ρStar ∈ Γ ∧ ∀ ρ ∈ Γ, generalizedEntropy Q L ρ ≤ generalizedEntropy Q L ρStar := by rfl

/-- An action $q^\star \in \mathcal{Q}$ is *minimax-robust* if its worst-case loss over $\Gamma$
attains the minimax value $V_\Gamma = \inf_{q \in \mathcal{Q}} \sup_{\rho \in \Gamma} L(\rho, q)$
(`4-MAXVNE-Principle.tex:90-100`). -/
def IsMinimaxRobustAction {E F : Type*} (Γ : Set E) (Q : Set F) (L : E → F → ℝ)
    (qStar : F) : Prop :=
  qStar ∈ Q ∧ sSup ((fun ρ ↦ L ρ qStar) '' Γ) = gameMinimaxValue Γ Q L

theorem isMinimaxRobustAction_def {E F : Type*} (Γ : Set E) (Q : Set F) (L : E → F → ℝ)
    (qStar : F) :
    IsMinimaxRobustAction Γ Q L qStar =
      (qStar ∈ Q ∧ sSup ((fun ρ ↦ L ρ qStar) '' Γ) = gameMinimaxValue Γ Q L) := by rfl

@[simp]
theorem isMinimaxRobustAction_iff {E F : Type*} {Γ : Set E} {Q : Set F} {L : E → F → ℝ}
    {qStar : F} :
    IsMinimaxRobustAction Γ Q L qStar ↔
      qStar ∈ Q ∧ sSup ((fun ρ ↦ L ρ qStar) '' Γ) = gameMinimaxValue Γ Q L := by rfl

end GameSetup

end Papers.arxiv_2602_02117
