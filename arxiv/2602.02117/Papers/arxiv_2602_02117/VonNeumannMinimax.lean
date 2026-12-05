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
public import Papers.arxiv_2602_02117.Minimax
public import PaperLib.Analysis.Matrix.LiebConcavity
public import TauCeti.Analysis.Matrix.Exponential.Log
public import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Maximum von Neumann Entropy Principle as a Minimax Equilibrium

This module formalizes Section 4.3 (`4-MAXVNE-Principle.tex:108-157`, Corollary 1
) and Appendix B (`9-proofs.tex:127-191`, ) of Wu and Farnia
(`arXiv:2602.02117v1`) under standard Lean axioms.
-/

public section

noncomputable section

open scoped ComplexOrder Matrix Real

namespace Papers.arxiv_2602_02117

section Geometry

variable {𝕜 n : Type*} [RCLike 𝕜]

/-- Every matrix $\rho \in \mathcal{D}_{n,\varepsilon}$ with $\varepsilon > 0$ is positive
definite, since $\rho = (\rho - \varepsilon I) + \varepsilon I$ with $\rho - \varepsilon I \succeq
0$ and $\varepsilon I \succ 0$. -/
theorem posDef_of_mem_epsDensityMatrixSet [Fintype n] [DecidableEq n] {ε : ℝ} (hε : 0 < ε)
    {ρ : Matrix n n 𝕜} (hρ : ρ ∈ epsDensityMatrixSet n 𝕜 ε) :
    ρ.PosDef := by
  rw [mem_epsDensityMatrixSet_iff] at hρ
  have hε1 : ((ε : 𝕜) • (1 : Matrix n n 𝕜)).PosDef := by
    rw [← RCLike.real_smul_eq_coe_smul]
    exact Matrix.PosDef.one.smul hε
  have hsum : ρ = (ρ - (ε : 𝕜) • (1 : Matrix n n 𝕜)) + (ε : 𝕜) • (1 : Matrix n n 𝕜) := by
    abel
  rw [hsum]
  exact Matrix.PosDef.posSemidef_add hρ.2 hε1

/-- The density matrix set $\mathcal{D}_n$ is convex over $\mathbb{R}$. -/
theorem convex_densityMatrixSet [Fintype n] : Convex ℝ (densityMatrixSet n 𝕜) := by
  simpa only [densityMatrixSet_def] using
    (Matrix.convex_setOf_isDensityMatrix (m := n) (𝕜 := 𝕜))

/-- The $\varepsilon$-strictly positive density matrix slice $\mathcal{D}_{n,\varepsilon}$ is
convex over $\mathbb{R}$. -/
theorem convex_epsDensityMatrixSet [Fintype n] [DecidableEq n] (ε : ℝ) :
    Convex ℝ (epsDensityMatrixSet n 𝕜 ε) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ a b ha hb hab
  rw [mem_epsDensityMatrixSet_iff] at hρ₁ hρ₂ ⊢
  refine ⟨mem_densityMatrixSet_iff.mp
    (convex_densityMatrixSet (mem_densityMatrixSet_iff.mpr hρ₁.1)
      (mem_densityMatrixSet_iff.mpr hρ₂.1) ha hb hab), ?_⟩
  have hsplit : (a • ρ₁ + b • ρ₂) - (ε : 𝕜) • (1 : Matrix n n 𝕜) =
      a • (ρ₁ - (ε : 𝕜) • (1 : Matrix n n 𝕜)) + b • (ρ₂ - (ε : 𝕜) • (1 : Matrix n n 𝕜)) := by
    have h1 : (ε : 𝕜) • (1 : Matrix n n 𝕜) =
        a • ((ε : 𝕜) • (1 : Matrix n n 𝕜)) + b • ((ε : 𝕜) • (1 : Matrix n n 𝕜)) := by
      rw [← add_smul, hab, one_smul]
    conv_lhs => rw [h1]
    simp only [smul_sub]
    abel
  rw [hsplit]
  exact (hρ₁.2.smul ha).add (hρ₂.2.smul hb)

/-- The cone of positive semidefinite matrices $\{A : A \succeq 0\}$ is closed in the matrix
topology. -/
theorem isClosed_posSemidef [Finite n] : IsClosed {A : Matrix n n 𝕜 | A.PosSemidef} := by
  have _ : Fintype n := Fintype.ofFinite n
  have h1 : IsClosed {A : Matrix n n 𝕜 | A = Aᴴ} :=
    isClosed_eq continuous_id continuous_id.matrix_conjTranspose
  have h2 : IsClosed {A : Matrix n n 𝕜 | ∀ x : n → 𝕜, 0 ≤ RCLike.re (star x ⬝ᵥ A *ᵥ x)} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun x ↦ isClosed_le continuous_const ?_
    exact RCLike.continuous_re.comp
      (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const))
  have heq : {A : Matrix n n 𝕜 | A.PosSemidef} =
      {A : Matrix n n 𝕜 | A = Aᴴ} ∩
        {A : Matrix n n 𝕜 | ∀ x : n → 𝕜, 0 ≤ RCLike.re (star x ⬝ᵥ A *ᵥ x)} := by
    ext A
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Matrix.posSemidef_iff_dotProduct_mulVec,
      Matrix.IsHermitian, eq_comm (a := Aᴴ)]
    refine and_congr_right fun hA ↦ ⟨fun h x ↦ (RCLike.nonneg_iff.mp (h x)).1, fun h x ↦ ?_⟩
    rw [RCLike.nonneg_iff]
    refine ⟨h x, ?_⟩
    have hconj : star (star x ⬝ᵥ A *ᵥ x) = star x ⬝ᵥ A *ᵥ x :=
      (show A.IsHermitian from hA.symm).star_dotProduct_mulVec_comm x x
    rw [RCLike.star_def, RCLike.conj_eq_iff_im] at hconj
    exact hconj
  rw [heq]
  exact h1.inter h2

private theorem re_diag_nonneg_of_posSemidef {A : Matrix n n 𝕜} (hA : A.PosSemidef) (i : n) :
    0 ≤ RCLike.re (A i i) :=
  (RCLike.nonneg_iff.mp hA.diag_nonneg).1

private theorem norm_apply_le_one_of_isDensityMatrix [Fintype n] {ρ : Matrix n n 𝕜}
    (hρ : ρ.IsDensityMatrix) (i j : n) :
    ‖ρ i j‖ ≤ 1 := by
  have hdiag_le (k : n) : RCLike.re (ρ k k) ≤ 1 := by
    have hsum : ∑ l : n, RCLike.re (ρ l l) = 1 := by
      rw [← map_sum]
      simpa only [Matrix.trace, Matrix.diag_apply] using hρ.re_trace
    rw [← hsum]
    exact Finset.single_le_sum (fun l _ ↦ re_diag_nonneg_of_posSemidef hρ.posSemidef l)
      (Finset.mem_univ k)
  have hdet := RCLike.re_le_re (hρ.posSemidef.submatrix ![i, j]).det_nonneg
  rw [map_zero, Matrix.det_fin_two, Matrix.submatrix_apply, Matrix.submatrix_apply,
    Matrix.submatrix_apply, Matrix.submatrix_apply] at hdet
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hdet
  have hii : (RCLike.re (ρ i i) : 𝕜) = ρ i i := by
    rw [← RCLike.conj_eq_iff_re, ← RCLike.star_def]
    exact hρ.isHermitian.apply i i
  have hjj : (RCLike.re (ρ j j) : 𝕜) = ρ j j := by
    rw [← RCLike.conj_eq_iff_re, ← RCLike.star_def]
    exact hρ.isHermitian.apply j j
  have hij : ρ j i = (starRingEnd 𝕜) (ρ i j) := by
    rw [← RCLike.star_def]
    exact (hρ.isHermitian.apply j i).symm
  have hprod : RCLike.re (ρ i i * ρ j j - ρ i j * ρ j i) =
      RCLike.re (ρ i i) * RCLike.re (ρ j j) - ‖ρ i j‖ ^ 2 := by
    conv_lhs => rw [← hii, ← hjj, hij, RCLike.mul_conj, ← RCLike.ofReal_mul, ← RCLike.ofReal_pow,
      ← RCLike.ofReal_sub, RCLike.ofReal_re]
  rw [hprod, sub_nonneg] at hdet
  have hsq : ‖ρ i j‖ ^ 2 ≤ 1 ^ 2 := by
    calc ‖ρ i j‖ ^ 2 ≤ RCLike.re (ρ i i) * RCLike.re (ρ j j) := hdet
      _ ≤ 1 * 1 := mul_le_mul (hdiag_le i) (hdiag_le j)
          (re_diag_nonneg_of_posSemidef hρ.posSemidef j) zero_le_one
      _ = 1 ^ 2 := by norm_num
  exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- The density matrix set $\mathcal{D}_n$ is compact. -/
theorem isCompact_densityMatrixSet [Fintype n] : IsCompact (densityMatrixSet n 𝕜) := by
  have hclosed : IsClosed (densityMatrixSet n 𝕜) := by
    have heq : densityMatrixSet n 𝕜 =
        {ρ : Matrix n n 𝕜 | ρ.PosSemidef} ∩ {ρ : Matrix n n 𝕜 | ρ.trace = 1} := by
      ext ρ
      simp only [mem_densityMatrixSet_iff, Matrix.isDensityMatrix_iff, Set.mem_inter_iff,
        Set.mem_ofPred_eq]
    rw [heq]
    exact isClosed_posSemidef.inter (isClosed_eq continuous_id.matrix_trace continuous_const)
  have hsub : densityMatrixSet n 𝕜 ⊆ (Metric.closedBall (0 : 𝕜) 1).matrix := by
    intro ρ hρ
    rw [Set.mem_matrix]
    intro i j
    rw [mem_closedBall_zero_iff]
    exact norm_apply_le_one_of_isDensityMatrix (mem_densityMatrixSet_iff.mp hρ) i j
  exact (isCompact_closedBall (0 : 𝕜) 1).matrix.of_isClosed_subset hclosed hsub

/-- The $\varepsilon$-strictly positive density matrix slice $\mathcal{D}_{n,\varepsilon}$ is
compact for every $\varepsilon \in \mathbb{R}$. -/
theorem isCompact_epsDensityMatrixSet [Fintype n] [DecidableEq n] (ε : ℝ) :
    IsCompact (epsDensityMatrixSet n 𝕜 ε) := by
  have hclosed : IsClosed (epsDensityMatrixSet n 𝕜 ε) := by
    have heq : epsDensityMatrixSet n 𝕜 ε =
        densityMatrixSet n 𝕜 ∩
          {ρ : Matrix n n 𝕜 | (ρ - (ε : 𝕜) • (1 : Matrix n n 𝕜)).PosSemidef} := by
      ext ρ
      simp only [mem_epsDensityMatrixSet_iff, Set.mem_inter_iff, mem_densityMatrixSet_iff,
        Set.mem_ofPred_eq]
    rw [heq]
    exact isCompact_densityMatrixSet.isClosed.inter
      (isClosed_posSemidef.preimage (continuous_id.sub continuous_const))
  exact isCompact_densityMatrixSet.of_isClosed_subset hclosed
    (epsDensityMatrixSet_subset_densityMatrixSet ε)

/-- For $\varepsilon \le 1/n$ on a nonempty index type $n$, the maximally mixed state
$\frac{1}{n} I$ belongs to $\mathcal{D}_{n,\varepsilon}$. -/
theorem inv_card_smul_one_mem_epsDensityMatrixSet [Fintype n] [Nonempty n] [DecidableEq n] {ε : ℝ}
    (hε : ε ≤ (Fintype.card n : ℝ)⁻¹) :
    ((Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n 𝕜)) ∈ epsDensityMatrixSet n 𝕜 ε := by
  rw [mem_epsDensityMatrixSet_iff]
  refine ⟨Matrix.isDensityMatrix_inv_card_smul_one, ?_⟩
  have hsub : (Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n 𝕜) - (ε : 𝕜) • (1 : Matrix n n 𝕜) =
      ((Fintype.card n : ℝ)⁻¹ - ε) • (1 : Matrix n n 𝕜) := by
    rw [← RCLike.real_smul_eq_coe_smul, sub_smul]
  rw [hsub]
  exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hε)

/-- For $\varepsilon \le 1/n$ on a nonempty index type $n$, $\mathcal{D}_{n,\varepsilon}$ is
nonempty. -/
theorem nonempty_epsDensityMatrixSet [Fintype n] [Nonempty n] [DecidableEq n] {ε : ℝ}
    (hε : ε ≤ (Fintype.card n : ℝ)⁻¹) :
    (epsDensityMatrixSet n 𝕜 ε).Nonempty :=
  ⟨_, inv_card_smul_one_mem_epsDensityMatrixSet hε⟩

/-- The von Neumann entropy $S(\rho) = \mathrm{Re}\,\mathrm{Tr}(\eta(\rho))$ is continuous on
the set of Hermitian matrices. -/
theorem continuousOn_vonNeumannEntropy [Fintype n] [DecidableEq n] :
    ContinuousOn (Matrix.vonNeumannEntropy : Matrix n n 𝕜 → ℝ) {ρ | ρ.IsHermitian} := by
  have heq : (Matrix.vonNeumannEntropy : Matrix n n 𝕜 → ℝ) =
      fun ρ ↦ RCLike.re (cfc Real.negMulLog ρ).trace := by
    ext ρ
    exact Matrix.vonNeumannEntropy_def ρ
  rw [heq]
  exact RCLike.continuous_re.comp_continuousOn
    (continuous_id.matrix_trace.comp_continuousOn
      (TauCeti.continuousOn_matrix_cfc Real.continuous_negMulLog))

end Geometry

section QuantumLogLoss

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The quantum log loss $L_{\log}(\rho, \sigma) := -\mathrm{Re}\,\mathrm{Tr}(\rho \log \sigma)$
(`4-MAXVNE-Principle.tex`, ). -/
def quantumLogLoss (ρ σ : Matrix n n 𝕜) : ℝ :=
  -RCLike.re (ρ * cfc Real.log σ).trace

/-- Definitional unfolding of `quantumLogLoss`. -/
theorem quantumLogLoss_def (ρ σ : Matrix n n 𝕜) :
    quantumLogLoss ρ σ = -RCLike.re (ρ * cfc Real.log σ).trace := by rfl

/-- Evaluation lemma for `quantumLogLoss`. -/
@[simp]
theorem quantumLogLoss_apply (ρ σ : Matrix n n 𝕜) :
    quantumLogLoss ρ σ = -RCLike.re (ρ * cfc Real.log σ).trace := by rfl

/-- The extended-real quantum log loss
$\widetilde{L}_{\log}(\rho, \sigma) := S(\rho) + D(\rho \Vert \sigma) \in [-\infty, +\infty]$
(`9-proofs.tex:160-173`). -/
def extendedQuantumLogLoss (ρ σ : Matrix n n 𝕜) : EReal :=
  (ρ.vonNeumannEntropy : EReal) + Matrix.relativeEntropy ρ σ

/-- Definitional unfolding of `extendedQuantumLogLoss`. -/
theorem extendedQuantumLogLoss_def (ρ σ : Matrix n n 𝕜) :
    extendedQuantumLogLoss ρ σ = (ρ.vonNeumannEntropy : EReal) + Matrix.relativeEntropy ρ σ := by
  rfl

/-- Evaluation lemma for `extendedQuantumLogLoss`. -/
@[simp]
theorem extendedQuantumLogLoss_apply (ρ σ : Matrix n n 𝕜) :
    extendedQuantumLogLoss ρ σ = (ρ.vonNeumannEntropy : EReal) + Matrix.relativeEntropy ρ σ := by
  rfl

/-- Under the support condition $\ker \sigma \subseteq \ker \rho$, the extended quantum log loss
agrees with `quantumLogLoss`. -/
theorem extendedQuantumLogLoss_eq_quantumLogLoss_of_ker_le {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.IsHermitian) (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    extendedQuantumLogLoss ρ σ = (quantumLogLoss ρ σ : EReal) := by
  rw [extendedQuantumLogLoss_def, hρ.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker,
    ← EReal.coe_add, quantumLogLoss_def]
  congr 1
  ring

/-- When $\sigma \succ 0$, `extendedQuantumLogLoss` agrees with `quantumLogLoss`. -/
theorem extendedQuantumLogLoss_eq_quantumLogLoss_of_posDef {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.IsHermitian) (hσ : σ.PosDef) :
    extendedQuantumLogLoss ρ σ = (quantumLogLoss ρ σ : EReal) := by
  refine extendedQuantumLogLoss_eq_quantumLogLoss_of_ker_le hρ ?_
  rw [LinearMap.ker_eq_bot.mpr (by exact hσ.mulVec_injective)]
  exact bot_le

/-- Entropy--divergence decomposition (`4-MAXVNE-Principle.tex`, ,
`9-proofs.tex:168-171`): for Hermitian $\rho$ and positive definite $\sigma$,
$L_{\log}(\rho, \sigma) = S(\rho) + D(\rho \Vert \sigma)$. -/
theorem quantumLogLoss_eq_vonNeumannEntropy_add_relativeEntropy {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.IsHermitian) (hσ : σ.PosDef) :
    (quantumLogLoss ρ σ : EReal) = (ρ.vonNeumannEntropy : EReal) + Matrix.relativeEntropy ρ σ :=
  (extendedQuantumLogLoss_eq_quantumLogLoss_of_posDef hρ hσ).symm

/-- On the diagonal $\sigma = \rho$, the quantum log loss equals the von Neumann entropy
$L_{\log}(\rho, \rho) = S(\rho)$ for every Hermitian $\rho$. -/
theorem quantumLogLoss_self {ρ : Matrix n n 𝕜} (hρ : ρ.IsHermitian) :
    quantumLogLoss ρ ρ = ρ.vonNeumannEntropy :=
  hρ.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log.symm

/-- Klein's lower bound for `quantumLogLoss`: for density matrices $\rho, \sigma \in \mathcal{D}_n$
with $\sigma \succ 0$, $S(\rho) \le L_{\log}(\rho, \sigma)$. -/
theorem vonNeumannEntropy_le_quantumLogLoss {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) (hσ_pd : σ.PosDef) :
    ρ.vonNeumannEntropy ≤ quantumLogLoss ρ σ := by
  have hnonneg := hρ.relativeEntropy_nonneg hσ
  rw [← EReal.coe_le_coe_iff, quantumLogLoss_eq_vonNeumannEntropy_add_relativeEntropy
    hρ.isHermitian hσ_pd]
  exact le_add_of_nonneg_right hnonneg

/-- Equality characterization in Klein's inequality for `quantumLogLoss`: for density matrices
$\rho, \sigma \in \mathcal{D}_n$ with $\sigma \succ 0$, $L_{\log}(\rho, \sigma) = S(\rho)$ if
and only if $\rho = \sigma$. -/
theorem quantumLogLoss_eq_vonNeumannEntropy_iff {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) (hσ_pd : σ.PosDef) :
    quantumLogLoss ρ σ = ρ.vonNeumannEntropy ↔ ρ = σ := by
  rw [← EReal.coe_eq_coe_iff, quantumLogLoss_eq_vonNeumannEntropy_add_relativeEntropy
    hρ.isHermitian hσ_pd, ← hρ.relativeEntropy_eq_zero_iff hσ]
  have hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
    rw [LinearMap.ker_eq_bot.mpr (by exact hσ_pd.mulVec_injective)]
    exact bot_le
  rw [Matrix.relativeEntropy_of_ker_le hker, ← EReal.coe_add, EReal.coe_eq_coe_iff,
    ← EReal.coe_zero, EReal.coe_eq_coe_iff]
  constructor <;> intro h <;> linarith

/-- Klein's lower bound for `extendedQuantumLogLoss`: for all density matrices
$\rho, \sigma \in \mathcal{D}_n$, $S(\rho) \le \widetilde{L}_{\log}(\rho, \sigma)$ in `EReal`. -/
theorem vonNeumannEntropy_le_extendedQuantumLogLoss {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    (ρ.vonNeumannEntropy : EReal) ≤ extendedQuantumLogLoss ρ σ := by
  rw [extendedQuantumLogLoss_def]
  exact le_add_of_nonneg_right (hρ.relativeEntropy_nonneg hσ)

/-- Equality characterization for `extendedQuantumLogLoss`: for all density matrices
$\rho, \sigma \in \mathcal{D}_n$, $\widetilde{L}_{\log}(\rho, \sigma) = S(\rho)$ if and only
if $\rho = \sigma$. -/
theorem extendedQuantumLogLoss_eq_vonNeumannEntropy_iff {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    extendedQuantumLogLoss ρ σ = (ρ.vonNeumannEntropy : EReal) ↔ ρ = σ := by
  rw [extendedQuantumLogLoss_def, ← hρ.relativeEntropy_eq_zero_iff hσ]
  constructor
  · intro h
    have h0 := hρ.relativeEntropy_nonneg hσ
    by_contra hne
    have hpos : (0 : EReal) < Matrix.relativeEntropy ρ σ := lt_of_le_of_ne h0 (Ne.symm hne)
    cases hrel : Matrix.relativeEntropy ρ σ with
    | bot => rw [hrel] at h0; exact absurd h0 (by decide)
    | top =>
      rw [hrel] at h
      have htop : (ρ.vonNeumannEntropy : EReal) + ⊤ = ⊤ := by simp
      rw [htop] at h
      exact EReal.coe_ne_top _ h.symm
    | coe r =>
      rw [hrel] at h hpos
      rw [← EReal.coe_zero, EReal.coe_lt_coe_iff] at hpos
      rw [← EReal.coe_add, EReal.coe_eq_coe_iff] at h
      linarith
  · intro h
    rw [h, add_zero]

end QuantumLogLoss

section ConvexityAndContinuity

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- For each fixed $\sigma$, the map $\rho \mapsto L_{\log}(\rho, \sigma)$ is affine on every
subset $\Gamma$ (`9-proofs.tex:147-148`). -/
theorem isAffineOn_quantumLogLoss_left (Γ : Set (Matrix n n 𝕜)) (σ : Matrix n n 𝕜) :
    IsAffineOn Γ (fun ρ ↦ quantumLogLoss ρ σ) := by
  rw [isAffineOn_iff]
  intro ρ₁ _ ρ₂ _ a b _ _ _
  simp only [quantumLogLoss_def, add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
    map_add, RCLike.smul_re]
  ring

omit [Fintype n] [DecidableEq n] in
private theorem posDef_convex_comb {σ₁ σ₂ : Matrix n n 𝕜} (hσ₁ : σ₁.PosDef) (hσ₂ : σ₂.PosDef)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a • σ₁ + b • σ₂).PosDef := by
  rcases ha.eq_or_lt with rfl | ha'
  · obtain rfl : b = 1 := by linarith
    simpa using hσ₂
  · rcases hb.eq_or_lt with rfl | hb'
    · obtain rfl : a = 1 := by linarith
      simpa using hσ₁
    · exact (hσ₁.smul ha').add (hσ₂.smul hb')

/-- For positive definite $\rho \succ 0$, the map $\sigma \mapsto L_{\log}(\rho, \sigma)$ is
convex on $\{\sigma : \sigma \succ 0\}$ via joint convexity of relative entropy
(`Matrix.jointConvex_re_relativeEntropy_posDef`). -/
theorem convexOn_quantumLogLoss_right_of_posDef {ρ : Matrix n n 𝕜} (hρ : ρ.PosDef) :
    ConvexOn ℝ {σ : Matrix n n 𝕜 | σ.PosDef} (quantumLogLoss ρ) := by
  refine ⟨fun σ₁ hσ₁ σ₂ hσ₂ a b ha hb hab ↦ posDef_convex_comb hσ₁ hσ₂ ha hb hab, ?_⟩
  intro σ₁ hσ₁ σ₂ hσ₂ a b ha hb hab
  have hconv := Matrix.jointConvex_re_relativeEntropy_posDef hρ hρ hσ₁ hσ₂ ha hb hab
  have hρab : a • ρ + b • ρ = ρ := by rw [← add_smul, hab, one_smul]
  rw [hρab] at hconv
  have hsimp (τ : Matrix n n 𝕜) :
      RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log τ)).trace =
        -ρ.vonNeumannEntropy + quantumLogLoss ρ τ := by
    rw [mul_sub, Matrix.trace_sub, map_sub,
      hρ.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log, quantumLogLoss_def]
    ring
  rw [hsimp (a • σ₁ + b • σ₂), hsimp σ₁, hsimp σ₂] at hconv
  have hS : ρ.vonNeumannEntropy = a * ρ.vonNeumannEntropy + b * ρ.vonNeumannEntropy := by
    rw [← add_mul, hab, one_mul]
  change quantumLogLoss ρ (a • σ₁ + b • σ₂) ≤
    a * quantumLogLoss ρ σ₁ + b * quantumLogLoss ρ σ₂
  linarith

/-- For positive semidefinite $\rho \succeq 0$, the map $\sigma \mapsto L_{\log}(\rho, \sigma)$
is convex on $\{\sigma : \sigma \succ 0\}$, obtained from `convexOn_quantumLogLoss_right_of_posDef`
applied to $\rho + \delta I$ as $\delta \to 0^+$ (`9-proofs.tex:148-151`). -/
theorem convexOn_quantumLogLoss_right_of_posSemidef {ρ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) :
    ConvexOn ℝ {σ : Matrix n n 𝕜 | σ.PosDef} (quantumLogLoss ρ) := by
  refine ⟨fun σ₁ hσ₁ σ₂ hσ₂ a b ha hb hab ↦ posDef_convex_comb hσ₁ hσ₂ ha hb hab, ?_⟩
  intro σ₁ hσ₁ σ₂ hσ₂ a b ha hb hab
  have hkey (δ : ℝ) (hδ : 0 < δ) :
      quantumLogLoss (ρ + δ • (1 : Matrix n n 𝕜)) (a • σ₁ + b • σ₂) ≤
        a * quantumLogLoss (ρ + δ • (1 : Matrix n n 𝕜)) σ₁ +
          b * quantumLogLoss (ρ + δ • (1 : Matrix n n 𝕜)) σ₂ := by
    have hP : (ρ + δ • (1 : Matrix n n 𝕜)).PosDef :=
      Matrix.PosDef.posSemidef_add hρ (Matrix.PosDef.one.smul hδ)
    exact (convexOn_quantumLogLoss_right_of_posDef hP).2 hσ₁ hσ₂ ha hb hab
  let c : ℝ := a * quantumLogLoss (1 : Matrix n n 𝕜) σ₁ +
    b * quantumLogLoss (1 : Matrix n n 𝕜) σ₂ -
    quantumLogLoss (1 : Matrix n n 𝕜) (a • σ₁ + b • σ₂)
  let d : ℝ := a * quantumLogLoss ρ σ₁ + b * quantumLogLoss ρ σ₂ -
    quantumLogLoss ρ (a • σ₁ + b • σ₂)
  have hexp (δ : ℝ) (τ : Matrix n n 𝕜) :
      quantumLogLoss (ρ + δ • (1 : Matrix n n 𝕜)) τ =
        quantumLogLoss ρ τ + δ * quantumLogLoss (1 : Matrix n n 𝕜) τ := by
    simp only [quantumLogLoss_def, add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
      map_add, RCLike.smul_re]
    ring
  have hlin : ∀ δ : ℝ, 0 < δ → 0 ≤ δ * c + d := by
    intro δ hδ
    have hk := hkey δ hδ
    rw [hexp δ (a • σ₁ + b • σ₂), hexp δ σ₁, hexp δ σ₂] at hk
    dsimp only [c, d]
    linarith
  have hd_nonneg : 0 ≤ d := by
    by_contra! hd
    have hden : (0 : ℝ) < 2 * (|c| + 1) := by positivity
    have h1 : 0 < (-d) / (2 * (|c| + 1)) := div_pos (neg_pos.mpr hd) hden
    have h2 := hlin _ h1
    have h3 : (-d) / (2 * (|c| + 1)) * c ≤ (-d) / 2 := by
      have hc : c ≤ |c| := le_abs_self c
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hden (by norm_num)]
      nlinarith [abs_nonneg c]
    linarith
  change quantumLogLoss ρ (a • σ₁ + b • σ₂) ≤
    a * quantumLogLoss ρ σ₁ + b * quantumLogLoss ρ σ₂
  dsimp only [d] at hd_nonneg
  linarith

/-- For $\varepsilon > 0$ and $\rho \succeq 0$, the map $\sigma \mapsto L_{\log}(\rho, \sigma)$
is convex on $\mathcal{D}_{n,\varepsilon}$ (`9-proofs.tex:148-151`). -/
theorem convexOn_quantumLogLoss_right_epsDensityMatrixSet {ε : ℝ} (hε : 0 < ε)
    {ρ : Matrix n n 𝕜} (hρ : ρ.PosSemidef) :
    ConvexOn ℝ (epsDensityMatrixSet n 𝕜 ε) (quantumLogLoss ρ) :=
  (convexOn_quantumLogLoss_right_of_posSemidef hρ).subset
    (fun _ hσ ↦ posDef_of_mem_epsDensityMatrixSet hε hσ) (convex_epsDensityMatrixSet ε)

/-- The quantum log loss $(\rho, \sigma) \mapsto L_{\log}(\rho, \sigma)$ is jointly continuous
on $\mathsf{M}_n \times \{\sigma : \sigma \succ 0\}$ (`Matrix.contDiffOn_cfc_log`). -/
theorem continuousOn_quantumLogLoss :
    ContinuousOn (Function.uncurry (quantumLogLoss (n := n) (𝕜 := 𝕜)))
      (Set.univ ×ˢ {σ : Matrix n n 𝕜 | σ.PosDef}) := by
  let _ := Matrix.instL2OpMetricSpace (m := n) (n := n) (𝕜 := 𝕜)
  let _ := Matrix.instL2OpNormedAddCommGroup (m := n) (n := n) (𝕜 := 𝕜)
  let _ := Matrix.instL2OpNormedSpace (m := n) (n := n) (𝕜 := 𝕜)
  have hlog : ContinuousOn (fun p : Matrix n n 𝕜 × Matrix n n 𝕜 ↦ cfc Real.log p.2)
      (Set.univ ×ˢ {σ : Matrix n n 𝕜 | σ.PosDef}) :=
    (Matrix.contDiffOn_cfc_log (k := 0)).continuousOn.comp continuous_snd.continuousOn
      (fun _ hp ↦ hp.2)
  have hmul : ContinuousOn (fun p : Matrix n n 𝕜 × Matrix n n 𝕜 ↦ p.1 * cfc Real.log p.2)
      (Set.univ ×ˢ {σ : Matrix n n 𝕜 | σ.PosDef}) :=
    continuous_fst.continuousOn.mul hlog
  exact (RCLike.continuous_re.comp_continuousOn
    (continuous_id.matrix_trace.comp_continuousOn hmul)).neg

/-- For $\varepsilon > 0$ and any $\Gamma$, the quantum log loss $(\rho, \sigma) \mapsto
L_{\log}(\rho, \sigma)$ is jointly continuous on $\Gamma \times \mathcal{D}_{n,\varepsilon}$
(`4-MAXVNE-Principle.tex:133`, `9-proofs.tex:151-153`). -/
theorem continuousOn_quantumLogLoss_epsDensityMatrixSet {ε : ℝ} (hε : 0 < ε)
    (Γ : Set (Matrix n n 𝕜)) :
    ContinuousOn (Function.uncurry (quantumLogLoss (n := n) (𝕜 := 𝕜)))
      (Γ ×ˢ epsDensityMatrixSet n 𝕜 ε) :=
  continuousOn_quantumLogLoss.mono
    (Set.prod_mono (Set.subset_univ _) fun _ hσ ↦ posDef_of_mem_epsDensityMatrixSet hε hσ)

end ConvexityAndContinuity

section BayesRisk

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Bayes-risk identity for quantum log loss** (`4-MAXVNE-Principle.tex`, ):
for $\varepsilon > 0$ and every $\rho \in \mathcal{D}_{n,\varepsilon}$,
$\inf_{\sigma \in \mathcal{D}_{n,\varepsilon}} L_{\log}(\rho, \sigma) = S(\rho)$,
attained at $\sigma = \rho$. -/
theorem generalizedEntropy_quantumLogLoss_eq_vonNeumannEntropy {ε : ℝ} (hε : 0 < ε)
    {ρ : Matrix n n 𝕜} (hρ : ρ ∈ epsDensityMatrixSet n 𝕜 ε) :
    generalizedEntropy (epsDensityMatrixSet n 𝕜 ε) quantumLogLoss ρ = ρ.vonNeumannEntropy := by
  have hρ_dm : ρ.IsDensityMatrix := (mem_epsDensityMatrixSet_iff.mp hρ).1
  have hself : quantumLogLoss ρ ρ = ρ.vonNeumannEntropy := quantumLogLoss_self hρ_dm.isHermitian
  rw [generalizedEntropy_def]
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨ρ.vonNeumannEntropy, ?_⟩ ⟨ρ, hρ, hself⟩
    rintro _ ⟨σ, hσ, rfl⟩
    exact vonNeumannEntropy_le_quantumLogLoss hρ_dm (mem_epsDensityMatrixSet_iff.mp hσ).1
      (posDef_of_mem_epsDensityMatrixSet hε hσ)
  · refine le_csInf ⟨ρ.vonNeumannEntropy, ρ, hρ, hself⟩ ?_
    rintro _ ⟨σ, hσ, rfl⟩
    exact vonNeumannEntropy_le_quantumLogLoss hρ_dm (mem_epsDensityMatrixSet_iff.mp hσ).1
      (posDef_of_mem_epsDensityMatrixSet hε hσ)

/-- **Extended Bayes-risk identity over $\mathcal{D}_n$** (`9-proofs.tex:175-182`): for every
density matrix $\rho \in \mathcal{D}_n$,
$\inf_{\sigma \in \mathcal{D}_n} \widetilde{L}_{\log}(\rho, \sigma) = S(\rho)$,
attained at $\sigma = \rho$. -/
theorem sInf_extendedQuantumLogLoss_eq_vonNeumannEntropy {ρ : Matrix n n 𝕜}
    (hρ : ρ.IsDensityMatrix) :
    sInf ((fun σ ↦ extendedQuantumLogLoss ρ σ) '' densityMatrixSet n 𝕜) =
      (ρ.vonNeumannEntropy : EReal) := by
  have hρ_mem : ρ ∈ densityMatrixSet n 𝕜 := mem_densityMatrixSet_iff.mpr hρ
  have hself : extendedQuantumLogLoss ρ ρ = (ρ.vonNeumannEntropy : EReal) := by
    simp [Matrix.relativeEntropy_self]
  refine le_antisymm (sInf_le ⟨ρ, hρ_mem, hself⟩) (le_sInf ?_)
  rintro _ ⟨σ, hσ, rfl⟩
  exact vonNeumannEntropy_le_extendedQuantumLogLoss hρ (mem_densityMatrixSet_iff.mp hσ)

end BayesRisk

section Corollary1

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- A density matrix $\rho^\star \in \Gamma$ satisfies the Maximum von Neumann Entropy (Max-VNE)
principle on $\Gamma$ (`4-MAXVNE-Principle.tex`, ) if $\rho^\star \in \Gamma$
maximizes $S(\rho)$ over $\Gamma$. -/
def IsMaxVonNeumannEntropy (Γ : Set (Matrix n n 𝕜)) (ρStar : Matrix n n 𝕜) : Prop :=
  ρStar ∈ Γ ∧ ∀ ρ ∈ Γ, ρ.vonNeumannEntropy ≤ ρStar.vonNeumannEntropy

/-- Definitional unfolding of `IsMaxVonNeumannEntropy`. -/
theorem isMaxVonNeumannEntropy_def (Γ : Set (Matrix n n 𝕜)) (ρStar : Matrix n n 𝕜) :
    IsMaxVonNeumannEntropy Γ ρStar =
      (ρStar ∈ Γ ∧ ∀ ρ ∈ Γ, ρ.vonNeumannEntropy ≤ ρStar.vonNeumannEntropy) := by rfl

/-- Characterization of `IsMaxVonNeumannEntropy`. -/
@[simp]
theorem isMaxVonNeumannEntropy_iff {Γ : Set (Matrix n n 𝕜)} {ρStar : Matrix n n 𝕜} :
    IsMaxVonNeumannEntropy Γ ρStar ↔
      ρStar ∈ Γ ∧ ∀ ρ ∈ Γ, ρ.vonNeumannEntropy ≤ ρStar.vonNeumannEntropy := by rfl

/-- **Corollary 1 (Max-VNE as a Minimax Equilibrium)** (`4-MAXVNE-Principle.tex`,
, `9-proofs.tex:183-191`): for $\varepsilon > 0$ and a nonempty, convex,
compact subset $\Gamma \subseteq \mathcal{D}_{n,\varepsilon}$, the zero-sum quantum log-loss game
between Nature ($\rho \in \Gamma$) and the decision maker ($\sigma \in \mathcal{D}_{n,\varepsilon}$)
satisfies minimax equality and admits a saddle point $(\rho^\star, \sigma^\star) \in \Gamma \times
\mathcal{D}_{n,\varepsilon}$ where $\rho^\star$ maximizes von Neumann entropy over $\Gamma$,
$\sigma^\star$ is a minimax-robust Bayes decision rule, and
$S(\rho^\star) = \sup_{\rho \in \Gamma} S(\rho) = V_\Gamma = L_{\log}(\rho^\star, \sigma^\star)$.
-/
theorem maxVNE_minimax_equilibrium {ε : ℝ} (hε : 0 < ε) {Γ : Set (Matrix n n 𝕜)}
    (hΓ_sub : Γ ⊆ epsDensityMatrixSet n 𝕜 ε) (hΓ_ne : Γ.Nonempty)
    (hΓ_conv : Convex ℝ Γ) (hΓ_comp : IsCompact Γ) :
    gameMinimaxValue Γ (epsDensityMatrixSet n 𝕜 ε) quantumLogLoss =
        gameMaximinValue Γ (epsDensityMatrixSet n 𝕜 ε) quantumLogLoss ∧
      ∃ ρStar ∈ Γ, ∃ σStar ∈ epsDensityMatrixSet n 𝕜 ε,
        IsSaddlePointOn (epsDensityMatrixSet n 𝕜 ε) Γ
          (fun σ ρ ↦ quantumLogLoss ρ σ) σStar ρStar ∧
        IsMaxVonNeumannEntropy Γ ρStar ∧
        IsMinimaxRobustAction Γ (epsDensityMatrixSet n 𝕜 ε) quantumLogLoss σStar ∧
        ρStar.vonNeumannEntropy = sSup (Matrix.vonNeumannEntropy '' Γ) ∧
        sSup (Matrix.vonNeumannEntropy '' Γ) =
          gameMinimaxValue Γ (epsDensityMatrixSet n 𝕜 ε) quantumLogLoss ∧
        gameMinimaxValue Γ (epsDensityMatrixSet n 𝕜 ε) quantumLogLoss =
          quantumLogLoss ρStar σStar := by
  let _ := Matrix.normedAddCommGroup (m := n) (n := n) (α := 𝕜)
  let _ := Matrix.normedSpace (R := ℝ) (m := n) (n := n) (α := 𝕜)
  let Q : Set (Matrix n n 𝕜) := epsDensityMatrixSet n 𝕜 ε
  have hQ_ne : Q.Nonempty := hΓ_ne.mono hΓ_sub
  have hQ_conv : Convex ℝ Q := convex_epsDensityMatrixSet ε
  have hQ_comp : IsCompact Q := isCompact_epsDensityMatrixSet ε
  have hcont : ContinuousOn (Function.uncurry (quantumLogLoss (n := n) (𝕜 := 𝕜))) (Γ ×ˢ Q) :=
    continuousOn_quantumLogLoss_epsDensityMatrixSet hε Γ
  have haff : ∀ σ ∈ Q, IsAffineOn Γ (fun ρ ↦ quantumLogLoss ρ σ) :=
    fun σ _ ↦ isAffineOn_quantumLogLoss_left Γ σ
  have hconv : ∀ ρ ∈ Γ, ConvexOn ℝ Q (quantumLogLoss ρ) := fun ρ hρ ↦
    convexOn_quantumLogLoss_right_epsDensityMatrixSet hε
      (mem_epsDensityMatrixSet_iff.mp (hΓ_sub hρ)).1.posSemidef
  obtain ⟨heq, ρStar, hρStar, σStar, hσStar, hsaddle_ineq, hmax_gen, hrobust, hH_eq, hsSup_eq,
      hV_eq⟩ :=
    linearInState_minimax hΓ_ne hΓ_conv hΓ_comp hQ_ne hQ_conv hQ_comp hcont haff hconv
  have hsaddle : IsSaddlePointOn Q Γ (fun σ ρ ↦ quantumLogLoss ρ σ) σStar ρStar := by
    intro σ hσ ρ hρ
    exact (hsaddle_ineq ρ hρ σ hσ).1.trans (hsaddle_ineq ρStar hρStar σ hσ).2
  have himg : generalizedEntropy Q quantumLogLoss '' Γ = Matrix.vonNeumannEntropy '' Γ := by
    ext y
    simp only [Set.mem_image]
    constructor
    · rintro ⟨ρ, hρ, rfl⟩
      exact ⟨ρ, hρ, (generalizedEntropy_quantumLogLoss_eq_vonNeumannEntropy hε (hΓ_sub hρ)).symm⟩
    · rintro ⟨ρ, hρ, rfl⟩
      exact ⟨ρ, hρ, generalizedEntropy_quantumLogLoss_eq_vonNeumannEntropy hε (hΓ_sub hρ)⟩
  have hH_star : generalizedEntropy Q quantumLogLoss ρStar = ρStar.vonNeumannEntropy :=
    generalizedEntropy_quantumLogLoss_eq_vonNeumannEntropy hε (hΓ_sub hρStar)
  have hmax_vne : IsMaxVonNeumannEntropy Γ ρStar := by
    rw [isMaxVonNeumannEntropy_iff]
    refine ⟨hρStar, fun ρ hρ ↦ ?_⟩
    rw [← generalizedEntropy_quantumLogLoss_eq_vonNeumannEntropy hε (hΓ_sub hρ), ← hH_star]
    exact (isMaxGeneralizedEntropy_iff.mp hmax_gen).2 ρ hρ
  have hH_eq' : ρStar.vonNeumannEntropy = sSup (Matrix.vonNeumannEntropy '' Γ) := by
    simpa only [himg, hH_star] using hH_eq
  have hsSup_eq' : sSup (Matrix.vonNeumannEntropy '' Γ) = gameMinimaxValue Γ Q quantumLogLoss := by
    simpa only [himg] using hsSup_eq
  exact ⟨heq, ρStar, hρStar, σStar, hσStar, hsaddle, hmax_vne, hrobust, hH_eq', hsSup_eq', hV_eq⟩

end Corollary1

section Witness

/-- **Non-vacuity witness for Corollary 1** (`maxVNE_minimax_equilibrium`): on $\mathbb{R}^{2\times
2}$ with $\varepsilon = 1/4$ and $\Gamma = \mathcal{D}_{2, 1/4}$, $\Gamma$ contains two
non-commuting density matrices, satisfies all hypotheses of `maxVNE_minimax_equilibrium`, and
attains the minimax equilibrium at $(\frac{1}{2} I, \frac{1}{2} I)$ with minimax value
$\log 2$. -/
theorem exists_nontrivial_maxVNE_minimax_equilibrium :
    let ε : ℝ := 1 / 4
    let Γ : Set (Matrix (Fin 2) (Fin 2) ℝ) := epsDensityMatrixSet (Fin 2) ℝ ε
    let ρStar : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    (∃ ρ₁ ∈ Γ, ∃ ρ₂ ∈ Γ, ρ₁ * ρ₂ ≠ ρ₂ * ρ₁) ∧
      Γ ⊆ epsDensityMatrixSet (Fin 2) ℝ ε ∧
      Γ.Nonempty ∧
      Convex ℝ Γ ∧
      IsCompact Γ ∧
      IsSaddlePointOn (epsDensityMatrixSet (Fin 2) ℝ ε) Γ
        (fun σ ρ ↦ quantumLogLoss ρ σ) ρStar ρStar ∧
      IsMaxVonNeumannEntropy Γ ρStar ∧
      IsMinimaxRobustAction Γ (epsDensityMatrixSet (Fin 2) ℝ ε) quantumLogLoss ρStar ∧
      ρStar.vonNeumannEntropy = Real.log 2 ∧
      sSup (Matrix.vonNeumannEntropy '' Γ) = Real.log 2 ∧
      gameMinimaxValue Γ (epsDensityMatrixSet (Fin 2) ℝ ε) quantumLogLoss = Real.log 2 ∧
      gameMaximinValue Γ (epsDensityMatrixSet (Fin 2) ℝ ε) quantumLogLoss = Real.log 2 ∧
      quantumLogLoss ρStar ρStar = Real.log 2 := by
  intro ε Γ ρStar
  have hε : (0 : ℝ) < ε := by norm_num [ε]
  let ρ₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(3 / 4 : ℝ), 1 / 4]
  let ρ₂ : Matrix (Fin 2) (Fin 2) ℝ := ![![(1 / 2 : ℝ), 1 / 4], ![1 / 4, 1 / 2]]
  let M : Matrix (Fin 2) (Fin 2) ℝ := ![![(1 / 4 : ℝ), 1 / 4], ![1 / 4, 1 / 4]]
  have hρ₁_mem : ρ₁ ∈ Γ := by
    rw [mem_epsDensityMatrixSet_iff, Matrix.isDensityMatrix_iff]
    refine ⟨⟨Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num, ?_⟩, ?_⟩
    · simp [ρ₁, Matrix.trace_diagonal]; norm_num
    · have hsub : ρ₁ - ((1 / 4 : ℝ) : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
          Matrix.diagonal ![(1 / 2 : ℝ), 0] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [ρ₁]; norm_num
      simp only [RCLike.ofReal_real_eq_id, id_eq] at hsub ⊢
      rw [hsub]
      exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hM_psd : M.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> rfl
    · simp only [star_trivial, Fin.sum_univ_two, dotProduct, Matrix.mulVec]
      dsimp [M]
      nlinarith [sq_nonneg (x 0 + x 1)]
  have hρ₂_sub : ρ₂ - (ε : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = M := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ε] <;> dsimp [ρ₂, M] <;> norm_num
  have hρ₂_mem : ρ₂ ∈ Γ := by
    rw [mem_epsDensityMatrixSet_iff, Matrix.isDensityMatrix_iff]
    have hρ₂_eq : ρ₂ = (ε : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + M := by
      rw [← hρ₂_sub]; abel
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hρ₂_eq]
      exact (Matrix.PosSemidef.one.smul (by norm_num [ε])).add hM_psd
    · rw [Matrix.trace_fin_two]; norm_num [ρ₂]
    · exact hρ₂_sub ▸ hM_psd
  have hcomm : ρ₁ * ρ₂ ≠ ρ₂ * ρ₁ := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h01
    simp [ρ₁, ρ₂] at h01
    norm_num at h01
  have hΓ_ne : Γ.Nonempty := ⟨ρ₁, hρ₁_mem⟩
  have hΓ_conv : Convex ℝ Γ := convex_epsDensityMatrixSet ε
  have hΓ_comp : IsCompact Γ := isCompact_epsDensityMatrixSet ε
  have hρStar_mem : ρStar ∈ Γ := by
    have h := inv_card_smul_one_mem_epsDensityMatrixSet (n := Fin 2) (𝕜 := ℝ) (ε := ε)
      (by norm_num [ε])
    simpa only [Fintype.card_fin, Nat.cast_ofNat] using h
  have hS_star : ρStar.vonNeumannEntropy = Real.log 2 := by
    have h := Matrix.vonNeumannEntropy_inv_card_smul_one (m := Fin 2) (𝕜 := ℝ)
    simpa [ρStar] using h
  have hL_star : quantumLogLoss ρStar ρStar = Real.log 2 :=
    (quantumLogLoss_self (mem_epsDensityMatrixSet_iff.mp hρStar_mem).1.isHermitian).trans hS_star
  have hL_left (ρ : Matrix (Fin 2) (Fin 2) ℝ) (hρ : ρ ∈ Γ) :
      quantumLogLoss ρ ρStar = Real.log 2 := by
    have hρ_dm := (mem_epsDensityMatrixSet_iff.mp hρ).1
    have hcfc : cfc Real.log ρStar = (-Real.log 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [show ρStar = algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) (2 : ℝ)⁻¹ by
        simp [ρStar, Algebra.algebraMap_eq_smul_one]]
      rw [cfc_algebraMap, Real.log_inv, Algebra.algebraMap_eq_smul_one]
    rw [quantumLogLoss_def, hcfc, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, hρ_dm.trace,
      RCLike.smul_re, RCLike.one_re]
    ring
  have hsaddle : IsSaddlePointOn Γ Γ (fun σ ρ ↦ quantumLogLoss ρ σ) ρStar ρStar := by
    intro σ hσ ρ hρ
    calc quantumLogLoss ρ ρStar
        = Real.log 2 := hL_left ρ hρ
      _ = ρStar.vonNeumannEntropy := hS_star.symm
      _ ≤ quantumLogLoss ρStar σ :=
          vonNeumannEntropy_le_quantumLogLoss (mem_epsDensityMatrixSet_iff.mp hρStar_mem).1
            (mem_epsDensityMatrixSet_iff.mp hσ).1 (posDef_of_mem_epsDensityMatrixSet hε hσ)
  have hcont : ContinuousOn (Function.uncurry (quantumLogLoss (n := Fin 2) (𝕜 := ℝ))) (Γ ×ˢ Γ) :=
    continuousOn_quantumLogLoss_epsDensityMatrixSet hε Γ
  obtain ⟨heq, _, hrobust, _, _, hV_eq⟩ :=
    linearInState_minimax_of_saddle hΓ_comp hΓ_comp hcont hρStar_mem hρStar_mem hsaddle
  have hmax_vne : IsMaxVonNeumannEntropy Γ ρStar := by
    rw [isMaxVonNeumannEntropy_iff]
    refine ⟨hρStar_mem, fun ρ hρ ↦ ?_⟩
    rw [hS_star]
    simpa using (mem_epsDensityMatrixSet_iff.mp hρ).1.vonNeumannEntropy_le_log_card
  have hle_log (ρ : Matrix (Fin 2) (Fin 2) ℝ) (hρ : ρ ∈ Γ) :
      ρ.vonNeumannEntropy ≤ Real.log 2 := by
    have h := hmax_vne.2 ρ hρ
    rwa [hS_star] at h
  have hV_log : gameMinimaxValue Γ Γ quantumLogLoss = Real.log 2 := hV_eq.trans hL_star
  have hM_log : gameMaximinValue Γ Γ quantumLogLoss = Real.log 2 := heq.symm.trans hV_log
  have hsSup_log : sSup (Matrix.vonNeumannEntropy '' Γ) = Real.log 2 := by
    refine le_antisymm ?_ (le_csSup ⟨Real.log 2, by rintro _ ⟨ρ, hρ, rfl⟩; exact hle_log ρ hρ⟩
      ⟨ρStar, hρStar_mem, hS_star⟩)
    refine csSup_le ⟨Real.log 2, ρStar, hρStar_mem, hS_star⟩ ?_
    rintro _ ⟨ρ, hρ, rfl⟩
    exact hle_log ρ hρ
  exact ⟨⟨ρ₁, hρ₁_mem, ρ₂, hρ₂_mem, hcomm⟩, Set.Subset.rfl, hΓ_ne, hΓ_conv, hΓ_comp, hsaddle,
    hmax_vne, hrobust, hS_star, hsSup_log, hV_log, hM_log, hL_star⟩

end Witness

end Papers.arxiv_2602_02117
