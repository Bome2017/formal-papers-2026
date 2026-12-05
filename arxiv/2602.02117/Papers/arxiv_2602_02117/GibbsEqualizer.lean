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

public import Papers.arxiv_2602_02117.Defs
public import Papers.arxiv_2602_02117.VonNeumannMinimax
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import TauCeti.Analysis.Matrix.Exponential.Log

/-!
# Linear Constraints and Gibbs Equalizer Solutions

This module formalizes Appendix D (`9-proofs.tex:298-389`, ,
Theorem 2 , and ) of Wu and Farnia
(`arXiv:2602.02117v1`) under standard Lean axioms:

1. **Affine constraint sets** (`affineConstraintSet`): the set
   $\Gamma_\tau = \{\rho \in \mathcal{D}_n : \mathrm{Re}\,\mathrm{Tr}(\rho A_j) = \tau_j\}$
   of density matrices subject to linear expectation constraints, together with convexity
   (`convex_affineConstraintSet`) and compactness (`isCompact_affineConstraintSet`).
2. **Gibbs log-form condition** (`HasGibbsLogForm`, ): the log-linear
   representation $\log \rho_\tau = c I + \sum_{j=1}^m \beta_j A_j$ and its verification for
   single-observable Gibbs density matrices `Matrix.gibbsDensity H ε`
   (`hasGibbsLogForm_gibbsDensity`).
3. **Gibbs Equalizer Theorem** (`gibbs_equalizer`, Theorem 2 ):
   - Equalizer property (`gibbsEqualizer_constant_logLoss`): $L_{\log}(\rho, \rho_\tau) =
     -(c + \sum_j \beta_j \tau_j) = S(\rho_\tau)$ is constant on $\Gamma_\tau$.
   - Maximum von Neumann entropy optimality and uniqueness
     (`gibbsEqualizer_isMaxVonNeumannEntropy`): $\rho_\tau \in \arg\max_{\rho \in \Gamma_\tau}
     S(\rho)$ with strict uniqueness.
   - Extended `EReal` saddle point and minimax optimality over all of $\mathcal{D}_n$
     (`gibbsEqualizer_extended_saddlePoint`) and real-valued saddle point / minimax robustness
     over full-rank density matrices and $\mathcal{D}_{n,\varepsilon}$
     (`gibbsEqualizer_posDef_saddlePoint`, `gibbsEqualizer_eps_saddlePoint`).
4. **Non-vacuity witness** (`exists_nontrivial_gibbs_equalizer`): concrete non-diagonal,
   non-uniform Pauli-X Gibbs state witness on $\mathbb{R}^{2\times 2}$ with $m = 1$ and
   $\beta \neq 0$.
-/

public section

noncomputable section

open scoped ComplexOrder Matrix Real

namespace Papers.arxiv_2602_02117

/-! ### Section 1: Affine Constraint Set $\Gamma_\tau$ -/

section AffineConstraints

variable {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n]

/-- The affine constraint set
$\Gamma_\tau := \{\rho \in \mathcal{D}_n :
\mathrm{Re}\,\mathrm{Tr}(\rho A_j) = \tau_j,\ j = 1, \dots, m\}$
of density matrices satisfying linear expectation constraints (`9-proofs.tex:305-311`). -/
def affineConstraintSet (A : m → Matrix n n 𝕜) (τ : m → ℝ) : Set (Matrix n n 𝕜) :=
  {ρ ∈ densityMatrixSet n 𝕜 | ∀ j : m, RCLike.re (ρ * A j).trace = τ j}

/-- Definitional unfolding of `affineConstraintSet`. -/
theorem affineConstraintSet_def (A : m → Matrix n n 𝕜) (τ : m → ℝ) :
    affineConstraintSet A τ =
      {ρ ∈ densityMatrixSet n 𝕜 | ∀ j : m, RCLike.re (ρ * A j).trace = τ j} := by rfl

/-- Membership characterization for `affineConstraintSet`. -/
@[simp]
theorem mem_affineConstraintSet_iff {A : m → Matrix n n 𝕜} {τ : m → ℝ} {ρ : Matrix n n 𝕜} :
    ρ ∈ affineConstraintSet A τ ↔
      ρ ∈ densityMatrixSet n 𝕜 ∧ ∀ j : m, RCLike.re (ρ * A j).trace = τ j := by rfl

/-- Every affine constraint set $\Gamma_\tau$ is contained in $\mathcal{D}_n$. -/
theorem affineConstraintSet_subset_densityMatrixSet (A : m → Matrix n n 𝕜) (τ : m → ℝ) :
    affineConstraintSet A τ ⊆ densityMatrixSet n 𝕜 :=
  fun _ h ↦ h.1

/-- The affine constraint set $\Gamma_\tau$ is convex over $\mathbb{R}$. -/
theorem convex_affineConstraintSet (A : m → Matrix n n 𝕜) (τ : m → ℝ) :
    Convex ℝ (affineConstraintSet A τ) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ a b ha hb hab
  rw [mem_affineConstraintSet_iff] at hρ₁ hρ₂ ⊢
  refine ⟨convex_densityMatrixSet hρ₁.1 hρ₂.1 ha hb hab, fun j ↦ ?_⟩
  simp only [add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, map_add,
    RCLike.smul_re, hρ₁.2 j, hρ₂.2 j]
  calc a * τ j + b * τ j = (a + b) * τ j := by ring
    _ = τ j := by rw [hab, one_mul]

/-- The affine constraint set $\Gamma_\tau$ is compact as a closed subset of $\mathcal{D}_n$. -/
theorem isCompact_affineConstraintSet (A : m → Matrix n n 𝕜) (τ : m → ℝ) :
    IsCompact (affineConstraintSet A τ) := by
  have heq : affineConstraintSet A τ =
      densityMatrixSet n 𝕜 ∩
        ⋂ j : m, {ρ : Matrix n n 𝕜 | RCLike.re (ρ * A j).trace = τ j} := by
    ext ρ
    simp only [mem_affineConstraintSet_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq]
  have hclosed : IsClosed (affineConstraintSet A τ) := by
    rw [heq]
    refine isCompact_densityMatrixSet.isClosed.inter (isClosed_iInter fun j ↦ ?_)
    exact isClosed_eq
      (RCLike.continuous_re.comp (continuous_id.mul continuous_const).matrix_trace)
      continuous_const
  exact isCompact_densityMatrixSet.of_isClosed_subset hclosed
    (affineConstraintSet_subset_densityMatrixSet A τ)

end AffineConstraints

/-! ### Section 2: Gibbs Log-Form Condition (`eq:gibbs-form`) -/

section GibbsLogForm

variable {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The Gibbs log-form condition
$\log \rho_\tau = c I + \sum_{j=1}^m \beta_j A_j$ (`9-proofs.tex`, ). -/
def HasGibbsLogForm [Fintype m] (A : m → Matrix n n 𝕜) (ρτ : Matrix n n 𝕜) (c : ℝ)
    (β : m → ℝ) : Prop :=
  cfc Real.log ρτ = (c : 𝕜) • (1 : Matrix n n 𝕜) + ∑ j : m, (β j : 𝕜) • A j

/-- Definitional unfolding of `HasGibbsLogForm`. -/
theorem hasGibbsLogForm_def [Fintype m] (A : m → Matrix n n 𝕜) (ρτ : Matrix n n 𝕜) (c : ℝ)
    (β : m → ℝ) :
    HasGibbsLogForm A ρτ c β =
      (cfc Real.log ρτ = (c : 𝕜) • (1 : Matrix n n 𝕜) + ∑ j : m, (β j : 𝕜) • A j) := by
  rfl

/-- Characterization of `HasGibbsLogForm`. -/
@[simp]
theorem hasGibbsLogForm_iff [Fintype m] {A : m → Matrix n n 𝕜} {ρτ : Matrix n n 𝕜} {c : ℝ}
    {β : m → ℝ} :
    HasGibbsLogForm A ρτ c β ↔
      cfc Real.log ρτ = (c : 𝕜) • (1 : Matrix n n 𝕜) + ∑ j : m, (β j : 𝕜) • A j := by
  rfl

/-- Every single-observable Gibbs density matrix `Matrix.gibbsDensity H ε` satisfies
`HasGibbsLogForm` with $c = -\log \mathrm{Re}\,\mathrm{Tr}(\exp(-\varepsilon^{-1} H))$ and
$\beta = -\varepsilon^{-1}$ via `Matrix.IsHermitian.cfc_log_gibbsDensity`. -/
theorem hasGibbsLogForm_gibbsDensity [Nonempty n] [Fintype m] [Unique m] {H : Matrix n n 𝕜}
    (hH : H.IsHermitian) (ε : ℝ) :
    HasGibbsLogForm (fun _ : m ↦ H) (Matrix.gibbsDensity H ε)
      (-Real.log (RCLike.re (NormedSpace.exp (-(ε⁻¹ • H))).trace)) (fun _ : m ↦ -ε⁻¹) := by
  rw [hasGibbsLogForm_iff, Fintype.sum_unique, hH.cfc_log_gibbsDensity ε]
  simp only [RCLike.ofReal_neg, neg_smul, ← RCLike.real_smul_eq_coe_smul]
  abel

/-- A single-observable Gibbs density matrix `Matrix.gibbsDensity H ε` belongs to its own
expectation-constraint set $\Gamma_\tau$. -/
theorem gibbsDensity_mem_affineConstraintSet [Nonempty n] {H : Matrix n n 𝕜}
    (hH : H.IsHermitian) (ε : ℝ) :
    Matrix.gibbsDensity H ε ∈
      affineConstraintSet (fun _ : m ↦ H)
        (fun _ : m ↦ RCLike.re (Matrix.gibbsDensity H ε * H).trace) := by
  rw [mem_affineConstraintSet_iff]
  exact ⟨mem_densityMatrixSet_iff.mpr (hH.isDensityMatrix_gibbsDensity ε), fun _ ↦ rfl⟩

end GibbsLogForm

/-! ### Section 3: Theorem 2 — Gibbs Equalizer Theorem (`thm:gibbs-equalizer`) -/

section GibbsEqualizerTheorem

variable {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Fintype m]

private theorem quantumLogLoss_eq_of_hasGibbsLogForm
    {A : m → Matrix n n 𝕜} {τ : m → ℝ} {ρτ ρ : Matrix n n 𝕜}
    (hρ : ρ ∈ affineConstraintSet A τ) {c : ℝ} {β : m → ℝ}
    (hgibbs : HasGibbsLogForm A ρτ c β) :
    quantumLogLoss ρ ρτ = -(c + ∑ j : m, β j * τ j) := by
  rw [mem_affineConstraintSet_iff] at hρ
  have hρ_dm : ρ.IsDensityMatrix := mem_densityMatrixSet_iff.mp hρ.1
  rw [hasGibbsLogForm_iff] at hgibbs
  rw [quantumLogLoss_def, hgibbs, mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_sum,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sum, map_add,
    ← RCLike.real_smul_eq_coe_smul, RCLike.smul_re, hρ_dm.re_trace, mul_one, map_sum]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, ← RCLike.real_smul_eq_coe_smul, RCLike.smul_re, hρ.2 j]

/-- **Theorem 2, Item 1 (Equalizer Property)** (`9-proofs.tex:325-326, 334-346`):
for every full-rank $\rho_\tau \in \Gamma_\tau$ satisfying the Gibbs log-form condition
$\log \rho_\tau = c I + \sum_j \beta_j A_j$, the quantum log loss $L_{\log}(\rho, \rho_\tau)$ is
constant over all $\rho \in \Gamma_\tau$ and equals
$-(c + \sum_j \beta_j \tau_j) = S(\rho_\tau)$. -/
theorem gibbsEqualizer_constant_logLoss
    {A : m → Matrix n n 𝕜} {τ : m → ℝ} {ρτ : Matrix n n 𝕜}
    (hρτ : ρτ ∈ affineConstraintSet A τ) (hρτ_pos : ρτ.PosDef)
    {c : ℝ} {β : m → ℝ} (hgibbs : HasGibbsLogForm A ρτ c β) :
    (∀ ρ ∈ affineConstraintSet A τ, quantumLogLoss ρ ρτ = -(c + ∑ j : m, β j * τ j)) ∧
      (∀ ρ ∈ affineConstraintSet A τ, quantumLogLoss ρ ρτ = ρτ.vonNeumannEntropy) := by
  have h1 : ∀ ρ ∈ affineConstraintSet A τ,
      quantumLogLoss ρ ρτ = -(c + ∑ j : m, β j * τ j) :=
    fun ρ hρ ↦ quantumLogLoss_eq_of_hasGibbsLogForm hρ hgibbs
  have hself : ρτ.vonNeumannEntropy = -(c + ∑ j : m, β j * τ j) := by
    rw [← quantumLogLoss_self hρτ_pos.isHermitian]
    exact h1 ρτ hρτ
  exact ⟨h1, fun ρ hρ ↦ (h1 ρ hρ).trans hself.symm⟩

/-- **Theorem 2, Item 2 (Maximum von Neumann Entropy Optimality and Uniqueness)**
(`9-proofs.tex:327, 348-368`): every full-rank Gibbs state $\rho_\tau \in \Gamma_\tau$ maximizes
von Neumann entropy over $\Gamma_\tau$ and is the unique maximizer in $\Gamma_\tau$. -/
theorem gibbsEqualizer_isMaxVonNeumannEntropy
    {A : m → Matrix n n 𝕜} {τ : m → ℝ} {ρτ : Matrix n n 𝕜}
    (hρτ : ρτ ∈ affineConstraintSet A τ) (hρτ_pos : ρτ.PosDef)
    {c : ℝ} {β : m → ℝ} (hgibbs : HasGibbsLogForm A ρτ c β) :
    IsMaxVonNeumannEntropy (affineConstraintSet A τ) ρτ ∧
      ∀ ρ ∈ affineConstraintSet A τ, ρ.vonNeumannEntropy = ρτ.vonNeumannEntropy → ρ = ρτ := by
  have hconst := (gibbsEqualizer_constant_logLoss hρτ hρτ_pos hgibbs).2
  have hρτ_dm : ρτ.IsDensityMatrix := mem_densityMatrixSet_iff.mp hρτ.1
  refine ⟨?_, fun ρ hρ hS ↦ ?_⟩
  · rw [isMaxVonNeumannEntropy_iff]
    refine ⟨hρτ, fun ρ hρ ↦ ?_⟩
    rw [← hconst ρ hρ]
    exact vonNeumannEntropy_le_quantumLogLoss (mem_densityMatrixSet_iff.mp hρ.1) hρτ_dm hρτ_pos
  · have hlog : quantumLogLoss ρ ρτ = ρ.vonNeumannEntropy := (hconst ρ hρ).trans hS.symm
    exact (quantumLogLoss_eq_vonNeumannEntropy_iff
      (mem_densityMatrixSet_iff.mp hρ.1) hρτ_dm hρτ_pos).mp hlog

/-- **Theorem 2, Item 3a (Extended `EReal` Saddle Point over All of $\mathcal{D}_n$)**
(`9-proofs.tex:328-330, 369-389`): $(\rho_\tau, \rho_\tau)$ is a saddle point of the extended
quantum log loss $\widetilde{L}_{\log}(\rho, \sigma) = S(\rho) + D(\rho \Vert \sigma)$ on
$\Gamma_\tau \times \mathcal{D}_n$ (including rank-deficient $\sigma \in \mathcal{D}_n$), and
$\rho_\tau$ attains the minimax value $S(\rho_\tau)$ over all of $\mathcal{D}_n$. -/
theorem gibbsEqualizer_extended_saddlePoint
    {A : m → Matrix n n 𝕜} {τ : m → ℝ} {ρτ : Matrix n n 𝕜}
    (hρτ : ρτ ∈ affineConstraintSet A τ) (hρτ_pos : ρτ.PosDef)
    {c : ℝ} {β : m → ℝ} (hgibbs : HasGibbsLogForm A ρτ c β) :
    IsSaddlePointOn (densityMatrixSet n 𝕜) (affineConstraintSet A τ)
        (fun σ ρ ↦ extendedQuantumLogLoss ρ σ) ρτ ρτ ∧
      sSup ((fun ρ ↦ extendedQuantumLogLoss ρ ρτ) '' affineConstraintSet A τ) =
        (ρτ.vonNeumannEntropy : EReal) ∧
      sInf ((fun σ ↦
          sSup ((fun ρ ↦ extendedQuantumLogLoss ρ σ) '' affineConstraintSet A τ)) ''
        densityMatrixSet n 𝕜) = (ρτ.vonNeumannEntropy : EReal) := by
  have hconst := (gibbsEqualizer_constant_logLoss hρτ hρτ_pos hgibbs).2
  have hρτ_dm : ρτ.IsDensityMatrix := mem_densityMatrixSet_iff.mp hρτ.1
  have hext : ∀ ρ ∈ affineConstraintSet A τ,
      extendedQuantumLogLoss ρ ρτ = (ρτ.vonNeumannEntropy : EReal) := by
    intro ρ hρ
    rw [extendedQuantumLogLoss_eq_quantumLogLoss_of_posDef
      (mem_densityMatrixSet_iff.mp hρ.1).isHermitian hρτ_pos, hconst ρ hρ]
  have hsaddle : IsSaddlePointOn (densityMatrixSet n 𝕜) (affineConstraintSet A τ)
      (fun σ ρ ↦ extendedQuantumLogLoss ρ σ) ρτ ρτ := by
    intro σ hσ ρ hρ
    dsimp only
    rw [hext ρ hρ]
    exact vonNeumannEntropy_le_extendedQuantumLogLoss hρτ_dm (mem_densityMatrixSet_iff.mp hσ)
  have hsup : sSup ((fun ρ ↦ extendedQuantumLogLoss ρ ρτ) '' affineConstraintSet A τ) =
      (ρτ.vonNeumannEntropy : EReal) := by
    refine le_antisymm ?_ (le_sSup ⟨ρτ, hρτ, hext ρτ hρτ⟩)
    refine sSup_le ?_
    rintro _ ⟨ρ, hρ, rfl⟩
    dsimp only
    rw [hext ρ hρ]
  have hinf : sInf ((fun σ ↦
      sSup ((fun ρ ↦ extendedQuantumLogLoss ρ σ) '' affineConstraintSet A τ)) ''
      densityMatrixSet n 𝕜) = (ρτ.vonNeumannEntropy : EReal) := by
    refine le_antisymm ?_ (le_sInf ?_)
    · calc sInf ((fun σ ↦
          sSup ((fun ρ ↦ extendedQuantumLogLoss ρ σ) '' affineConstraintSet A τ)) ''
          densityMatrixSet n 𝕜)
          ≤ sSup ((fun ρ ↦ extendedQuantumLogLoss ρ ρτ) '' affineConstraintSet A τ) :=
            sInf_le ⟨ρτ, hρτ.1, rfl⟩
        _ = (ρτ.vonNeumannEntropy : EReal) := hsup
    · rintro _ ⟨σ, hσ, rfl⟩
      calc (ρτ.vonNeumannEntropy : EReal)
          ≤ extendedQuantumLogLoss ρτ σ :=
            vonNeumannEntropy_le_extendedQuantumLogLoss hρτ_dm (mem_densityMatrixSet_iff.mp hσ)
        _ ≤ sSup ((fun ρ ↦ extendedQuantumLogLoss ρ σ) '' affineConstraintSet A τ) :=
            le_sSup ⟨ρτ, hρτ, rfl⟩
  exact ⟨hsaddle, hsup, hinf⟩

private theorem gibbsEqualizer_real_saddlePoint_of_subset
    {A : m → Matrix n n 𝕜} {τ : m → ℝ} {ρτ : Matrix n n 𝕜}
    (hρτ : ρτ ∈ affineConstraintSet A τ) {c : ℝ} {β : m → ℝ}
    (hgibbs : HasGibbsLogForm A ρτ c β)
    {Q : Set (Matrix n n 𝕜)} (hQ_sub : Q ⊆ {σ ∈ densityMatrixSet n 𝕜 | σ.PosDef})
    (hρτ_Q : ρτ ∈ Q) :
    IsSaddlePointOn Q (affineConstraintSet A τ) (fun σ ρ ↦ quantumLogLoss ρ σ) ρτ ρτ ∧
      IsMinimaxRobustAction (affineConstraintSet A τ) Q quantumLogLoss ρτ ∧
      gameMinimaxValue (affineConstraintSet A τ) Q quantumLogLoss = ρτ.vonNeumannEntropy := by
  have hconst := (gibbsEqualizer_constant_logLoss hρτ (hQ_sub hρτ_Q).2 hgibbs).2
  have hρτ_dm : ρτ.IsDensityMatrix := mem_densityMatrixSet_iff.mp hρτ.1
  have hsaddle : IsSaddlePointOn Q (affineConstraintSet A τ)
      (fun σ ρ ↦ quantumLogLoss ρ σ) ρτ ρτ := by
    intro σ hσ ρ hρ
    dsimp only
    rw [hconst ρ hρ]
    exact vonNeumannEntropy_le_quantumLogLoss hρτ_dm
      (mem_densityMatrixSet_iff.mp (hQ_sub hσ).1) (hQ_sub hσ).2
  have hbdd_above : ∀ σ ∈ Q,
      BddAbove ((fun ρ ↦ quantumLogLoss ρ σ) '' affineConstraintSet A τ) := by
    intro σ _
    have hcont : Continuous (fun ρ : Matrix n n 𝕜 ↦ quantumLogLoss ρ σ) := by
      have heq : (fun ρ : Matrix n n 𝕜 ↦ quantumLogLoss ρ σ) =
          fun ρ ↦ -RCLike.re (ρ * cfc Real.log σ).trace := by
        ext ρ
        exact quantumLogLoss_def ρ σ
      rw [heq]
      exact (RCLike.continuous_re.comp (continuous_id.mul continuous_const).matrix_trace).neg
    exact ((isCompact_affineConstraintSet A τ).image hcont).bddAbove
  have hminimax : gameMinimaxValue (affineConstraintSet A τ) Q quantumLogLoss =
      ρτ.vonNeumannEntropy := by
    rw [gameMinimaxValue_def, ← GameTheory.minimaxValue_def,
      GameTheory.minimaxValue_eq_of_isSaddlePointOn hρτ_Q hρτ hsaddle hbdd_above]
    exact hconst ρτ hρτ
  have hsup : sSup ((fun ρ ↦ quantumLogLoss ρ ρτ) '' affineConstraintSet A τ) =
      ρτ.vonNeumannEntropy := by
    refine le_antisymm ?_ (le_csSup (hbdd_above ρτ hρτ_Q) ⟨ρτ, hρτ, hconst ρτ hρτ⟩)
    refine csSup_le ⟨ρτ.vonNeumannEntropy, ρτ, hρτ, hconst ρτ hρτ⟩ ?_
    rintro _ ⟨ρ, hρ, rfl⟩
    exact (hconst ρ hρ).le
  have hrobust : IsMinimaxRobustAction (affineConstraintSet A τ) Q quantumLogLoss ρτ := by
    rw [isMinimaxRobustAction_iff]
    exact ⟨hρτ_Q, hsup.trans hminimax.symm⟩
  exact ⟨hsaddle, hrobust, hminimax⟩

/-- **Theorem 2, Item 3b (Real-Valued Saddle Point over Full-Rank Density Matrices)**
(`9-proofs.tex:328-330, 369-389`): $(\rho_\tau, \rho_\tau)$ is a saddle point of the real-valued
quantum log loss $L_{\log}$ over $\{\sigma \in \mathcal{D}_n : \sigma \succ 0\} \times \Gamma_\tau$,
$\rho_\tau$ is minimax-robust, and the minimax value equals $S(\rho_\tau)$. -/
theorem gibbsEqualizer_posDef_saddlePoint
    {A : m → Matrix n n 𝕜} {τ : m → ℝ} {ρτ : Matrix n n 𝕜}
    (hρτ : ρτ ∈ affineConstraintSet A τ) (hρτ_pos : ρτ.PosDef)
    {c : ℝ} {β : m → ℝ} (hgibbs : HasGibbsLogForm A ρτ c β) :
    IsSaddlePointOn {σ ∈ densityMatrixSet n 𝕜 | σ.PosDef} (affineConstraintSet A τ)
        (fun σ ρ ↦ quantumLogLoss ρ σ) ρτ ρτ ∧
      IsMinimaxRobustAction (affineConstraintSet A τ)
        {σ ∈ densityMatrixSet n 𝕜 | σ.PosDef} quantumLogLoss ρτ ∧
      gameMinimaxValue (affineConstraintSet A τ)
        {σ ∈ densityMatrixSet n 𝕜 | σ.PosDef} quantumLogLoss = ρτ.vonNeumannEntropy :=
  gibbsEqualizer_real_saddlePoint_of_subset hρτ hgibbs Set.Subset.rfl ⟨hρτ.1, hρτ_pos⟩

/-- **Theorem 2, Item 3b (Real-Valued Saddle Point over $\mathcal{D}_{n,\varepsilon}$)**
(`9-proofs.tex:328-330, 369-389`): whenever $\varepsilon > 0$ and $\rho_\tau \in
\mathcal{D}_{n,\varepsilon}$, $(\rho_\tau, \rho_\tau)$ is a saddle point of $L_{\log}$ on
$\mathcal{D}_{n,\varepsilon} \times \Gamma_\tau$, $\rho_\tau$ is minimax-robust, and the minimax
value equals $S(\rho_\tau)$. -/
theorem gibbsEqualizer_eps_saddlePoint
    {A : m → Matrix n n 𝕜} {τ : m → ℝ} {ρτ : Matrix n n 𝕜}
    (hρτ : ρτ ∈ affineConstraintSet A τ) {ε : ℝ} (hε : 0 < ε)
    (hρτ_eps : ρτ ∈ epsDensityMatrixSet n 𝕜 ε) {c : ℝ} {β : m → ℝ}
    (hgibbs : HasGibbsLogForm A ρτ c β) :
    IsSaddlePointOn (epsDensityMatrixSet n 𝕜 ε) (affineConstraintSet A τ)
        (fun σ ρ ↦ quantumLogLoss ρ σ) ρτ ρτ ∧
      IsMinimaxRobustAction (affineConstraintSet A τ)
        (epsDensityMatrixSet n 𝕜 ε) quantumLogLoss ρτ ∧
      gameMinimaxValue (affineConstraintSet A τ)
        (epsDensityMatrixSet n 𝕜 ε) quantumLogLoss = ρτ.vonNeumannEntropy :=
  gibbsEqualizer_real_saddlePoint_of_subset hρτ hgibbs
    (fun _ hσ ↦ ⟨epsDensityMatrixSet_subset_densityMatrixSet ε hσ,
      posDef_of_mem_epsDensityMatrixSet hε hσ⟩)
    hρτ_eps

/-- **Theorem 2 (Gibbs Equalizer Theorem)** (`9-proofs.tex:313-389`, ):
if $\rho_\tau \in \Gamma_\tau$ is a full-rank density matrix satisfying the Gibbs log-form
$\log \rho_\tau = c I + \sum_{j=1}^m \beta_j A_j$, then:
1. $L_{\log}(\rho, \rho_\tau) = -(c + \sum_j \beta_j \tau_j) = S(\rho_\tau)$ is constant on
   $\Gamma_\tau$;
2. $\rho_\tau$ is the unique maximizer of von Neumann entropy $S(\rho)$ over $\Gamma_\tau$;
3. $(\rho_\tau, \rho_\tau)$ is a saddle point and $\rho_\tau$ is minimax-optimal both in the
   extended `EReal` game over all of $\mathcal{D}_n$ and in the real-valued game over positive
   definite density matrices and over $\mathcal{D}_{n,\varepsilon}$. -/
theorem gibbs_equalizer
    {A : m → Matrix n n 𝕜} {τ : m → ℝ} {ρτ : Matrix n n 𝕜}
    (hρτ : ρτ ∈ affineConstraintSet A τ) (hρτ_pos : ρτ.PosDef)
    {c : ℝ} {β : m → ℝ} (hgibbs : HasGibbsLogForm A ρτ c β) :
    (∀ ρ ∈ affineConstraintSet A τ, quantumLogLoss ρ ρτ = -(c + ∑ j : m, β j * τ j)) ∧
      (∀ ρ ∈ affineConstraintSet A τ, quantumLogLoss ρ ρτ = ρτ.vonNeumannEntropy) ∧
      IsMaxVonNeumannEntropy (affineConstraintSet A τ) ρτ ∧
      (∀ ρ ∈ affineConstraintSet A τ, ρ.vonNeumannEntropy = ρτ.vonNeumannEntropy → ρ = ρτ) ∧
      IsSaddlePointOn (densityMatrixSet n 𝕜) (affineConstraintSet A τ)
        (fun σ ρ ↦ extendedQuantumLogLoss ρ σ) ρτ ρτ ∧
      sSup ((fun ρ ↦ extendedQuantumLogLoss ρ ρτ) '' affineConstraintSet A τ) =
        (ρτ.vonNeumannEntropy : EReal) ∧
      sInf ((fun σ ↦
          sSup ((fun ρ ↦ extendedQuantumLogLoss ρ σ) '' affineConstraintSet A τ)) ''
        densityMatrixSet n 𝕜) = (ρτ.vonNeumannEntropy : EReal) ∧
      IsSaddlePointOn {σ ∈ densityMatrixSet n 𝕜 | σ.PosDef} (affineConstraintSet A τ)
        (fun σ ρ ↦ quantumLogLoss ρ σ) ρτ ρτ ∧
      IsMinimaxRobustAction (affineConstraintSet A τ)
        {σ ∈ densityMatrixSet n 𝕜 | σ.PosDef} quantumLogLoss ρτ ∧
      gameMinimaxValue (affineConstraintSet A τ)
        {σ ∈ densityMatrixSet n 𝕜 | σ.PosDef} quantumLogLoss = ρτ.vonNeumannEntropy ∧
      (∀ {ε : ℝ}, 0 < ε → ρτ ∈ epsDensityMatrixSet n 𝕜 ε →
        IsSaddlePointOn (epsDensityMatrixSet n 𝕜 ε) (affineConstraintSet A τ)
          (fun σ ρ ↦ quantumLogLoss ρ σ) ρτ ρτ ∧
        IsMinimaxRobustAction (affineConstraintSet A τ)
          (epsDensityMatrixSet n 𝕜 ε) quantumLogLoss ρτ ∧
        gameMinimaxValue (affineConstraintSet A τ)
          (epsDensityMatrixSet n 𝕜 ε) quantumLogLoss = ρτ.vonNeumannEntropy) := by
  obtain ⟨h1, h2⟩ := gibbsEqualizer_constant_logLoss hρτ hρτ_pos hgibbs
  obtain ⟨hmax, huniq⟩ := gibbsEqualizer_isMaxVonNeumannEntropy hρτ hρτ_pos hgibbs
  obtain ⟨hext_sad, hext_sup, hext_inf⟩ :=
    gibbsEqualizer_extended_saddlePoint hρτ hρτ_pos hgibbs
  obtain ⟨hpos_sad, hpos_rob, hpos_val⟩ :=
    gibbsEqualizer_posDef_saddlePoint hρτ hρτ_pos hgibbs
  exact ⟨h1, h2, hmax, huniq, hext_sad, hext_sup, hext_inf, hpos_sad, hpos_rob, hpos_val,
    fun hε hρτ_eps ↦ gibbsEqualizer_eps_saddlePoint hρτ hε hρτ_eps hgibbs⟩

end GibbsEqualizerTheorem

/-! ### Section 4: Non-Vacuity Witness -/

section Witness

private theorem exists_pos_mem_epsDensityMatrixSet_of_posDef
    {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {ρ : Matrix n n 𝕜} (hρ_dm : ρ.IsDensityMatrix) (hρ_pos : ρ.PosDef) :
    ∃ ε : ℝ, 0 < ε ∧ ρ ∈ epsDensityMatrixSet n 𝕜 ε := by
  have : Nonempty n := hρ_dm.nonempty
  let ε : ℝ := Finset.univ.inf' Finset.univ_nonempty hρ_pos.1.eigenvalues
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hρ_pos.1.eigenvalues
  have hε : 0 < ε := by
    change 0 < Finset.univ.inf' Finset.univ_nonempty hρ_pos.1.eigenvalues
    rw [hi₀]
    exact hρ_pos.eigenvalues_pos i₀
  refine ⟨ε, hε, ?_⟩
  rw [mem_epsDensityMatrixSet_iff]
  refine ⟨hρ_dm, ?_⟩
  let U : Matrix n n 𝕜 := (hρ_pos.1.eigenvectorUnitary : Matrix n n 𝕜)
  have hUU : U * Uᴴ = 1 := by
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hρ_pos.1.eigenvectorUnitary
  have hspec : ρ = U * Matrix.diagonal (RCLike.ofReal ∘ hρ_pos.1.eigenvalues) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hρ_pos.1.spectral_theorem
  have h1 : (ε : 𝕜) • (1 : Matrix n n 𝕜) = U * Matrix.diagonal (fun _ : n ↦ (ε : 𝕜)) * Uᴴ := by
    have hdiag : Matrix.diagonal (fun _ : n ↦ (ε : 𝕜)) = (ε : 𝕜) • (1 : Matrix n n 𝕜) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
  have hsub : ρ - (ε : 𝕜) • (1 : Matrix n n 𝕜) =
      U * Matrix.diagonal (fun i : n ↦ ((hρ_pos.1.eigenvalues i - ε : ℝ) : 𝕜)) * Uᴴ := by
    conv_lhs => rw [hspec, h1]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hsub]
  refine (Matrix.PosSemidef.diagonal fun i ↦ ?_).mul_mul_conjTranspose_same U
  have hle : ε ≤ hρ_pos.1.eigenvalues i := Finset.inf'_le _ (Finset.mem_univ i)
  simpa using sub_nonneg.mpr hle

/-- **Non-vacuity witness for Theorem 2 (`gibbs_equalizer`)**: on $\mathbb{R}^{2\times 2}$ with
$m = 1$ and the non-diagonal Pauli-X observable $H = \bigl(\begin{smallmatrix} 0 & 1 \\ 1 & 0
\end{smallmatrix}\bigr)$, the Gibbs state $\rho_\tau = \mathrm{gibbsDensity}(H, 1)$ is
non-diagonal ($\rho_{\tau,01} \neq 0$), distinct from the maximally mixed state $\frac{1}{2} I$,
has $\beta = -1 \neq 0$, satisfies all hypotheses of `gibbs_equalizer`, lies in
$\mathcal{D}_{2,\varepsilon}$ for $\varepsilon > 0$, and attains every conclusion of Theorem 2. -/
theorem exists_nontrivial_gibbs_equalizer :
    let H : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 1], ![1, 0]]
    let A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ H
    let ρτ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.gibbsDensity H 1
    let τ : Fin 1 → ℝ := fun _ ↦ (ρτ * H).trace
    let c : ℝ := -Real.log (NormedSpace.exp (-H)).trace
    let β : Fin 1 → ℝ := fun _ ↦ -1
    H.IsHermitian ∧
      H 0 1 ≠ 0 ∧
      β 0 ≠ 0 ∧
      ρτ 0 1 ≠ 0 ∧
      ρτ ≠ (2 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      ρτ ∈ affineConstraintSet A τ ∧
      ρτ.PosDef ∧
      HasGibbsLogForm A ρτ c β ∧
      (∃ ε : ℝ, 0 < ε ∧ ρτ ∈ epsDensityMatrixSet (Fin 2) ℝ ε) ∧
      (∀ ρ ∈ affineConstraintSet A τ, quantumLogLoss ρ ρτ = -(c + ∑ j : Fin 1, β j * τ j)) ∧
      (∀ ρ ∈ affineConstraintSet A τ, quantumLogLoss ρ ρτ = ρτ.vonNeumannEntropy) ∧
      IsMaxVonNeumannEntropy (affineConstraintSet A τ) ρτ ∧
      (∀ ρ ∈ affineConstraintSet A τ, ρ.vonNeumannEntropy = ρτ.vonNeumannEntropy → ρ = ρτ) ∧
      IsSaddlePointOn (densityMatrixSet (Fin 2) ℝ) (affineConstraintSet A τ)
        (fun σ ρ ↦ extendedQuantumLogLoss ρ σ) ρτ ρτ ∧
      IsSaddlePointOn {σ ∈ densityMatrixSet (Fin 2) ℝ | σ.PosDef} (affineConstraintSet A τ)
        (fun σ ρ ↦ quantumLogLoss ρ σ) ρτ ρτ ∧
      IsMinimaxRobustAction (affineConstraintSet A τ)
        {σ ∈ densityMatrixSet (Fin 2) ℝ | σ.PosDef} quantumLogLoss ρτ ∧
      gameMinimaxValue (affineConstraintSet A τ)
        {σ ∈ densityMatrixSet (Fin 2) ℝ | σ.PosDef} quantumLogLoss = ρτ.vonNeumannEntropy := by
  intro H A ρτ τ c β
  have hH : H.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hH01 : H 0 1 ≠ 0 := by norm_num [H]
  have hβ0 : β 0 ≠ 0 := by norm_num [β]
  have hgibbs : HasGibbsLogForm A ρτ c β := by
    simpa [A, ρτ, c, β] using hasGibbsLogForm_gibbsDensity (m := Fin 1) hH 1
  have hρτ_mem : ρτ ∈ affineConstraintSet A τ := by
    rw [mem_affineConstraintSet_iff]
    exact ⟨mem_densityMatrixSet_iff.mpr (hH.isDensityMatrix_gibbsDensity 1),
      fun j ↦ by fin_cases j; rfl⟩
  have hρτ_pos : ρτ.PosDef := hH.posDef_gibbsDensity 1
  have hρτ_01 : ρτ 0 1 ≠ 0 := by
    intro h01
    have h10 : ρτ 1 0 = 0 := by
      simpa [h01] using (hρτ_pos.isHermitian.apply 1 0).symm
    let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    have hcomm : ρτ * E = E * ρτ := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [E, Matrix.mul_apply, Fin.sum_univ_two, h01, h10]
    have hcfc := congrFun
      (congrFun (hρτ_pos.isHermitian.cfc_mul_eq_mul_cfc hρτ_pos.isHermitian hcomm Real.log) 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, E, Matrix.diagonal_apply] at hcfc
    norm_num at hcfc
    have hlog01 : cfc Real.log ρτ 0 1 = -1 := by
      rw [hasGibbsLogForm_iff.mp hgibbs]
      simp only [RCLike.ofReal_real_eq_id, id_eq, Finset.univ_unique, Fin.default_eq_zero,
        Fin.isValue, Finset.sum_singleton, Matrix.add_apply, Matrix.smul_apply, ne_eq, zero_ne_one,
        not_false_eq_true, Matrix.one_apply_ne, smul_eq_mul, mul_zero, zero_add]
      norm_num [A, H, β]
    linarith
  have hρτ_ne : ρτ ≠ (2 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    intro heq
    have h01 : ρτ 0 1 = 0 := by
      simpa using congrFun (congrFun heq 0) 1
    exact hρτ_01 h01
  have hε_ex : ∃ ε : ℝ, 0 < ε ∧ ρτ ∈ epsDensityMatrixSet (Fin 2) ℝ ε :=
    exists_pos_mem_epsDensityMatrixSet_of_posDef (mem_densityMatrixSet_iff.mp hρτ_mem.1) hρτ_pos
  obtain ⟨h1, h2, hmax, huniq, hext_sad, _, _, hpos_sad, hpos_rob, hpos_val, _⟩ :=
    gibbs_equalizer hρτ_mem hρτ_pos hgibbs
  exact ⟨hH, hH01, hβ0, hρτ_01, hρτ_ne, hρτ_mem, hρτ_pos, hgibbs, hε_ex,
    h1, h2, hmax, huniq, hext_sad, hpos_sad, hpos_rob, hpos_val⟩

end Witness

end Papers.arxiv_2602_02117
