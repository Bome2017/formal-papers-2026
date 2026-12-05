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
public import Papers.arxiv_2602_02117.VonNeumannMinimax

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Conditional Maximum von Neumann Entropy and Quadratic Loss (Appendix E)

Formalizes Appendix E (`9-proofs.tex:391-504`, ) of Wu and
Farnia (`arXiv:2602.02117v1`) under standard Lean axioms, together with a real-carrier
counterexample and sharp repairs for Remark 1 (`9-proofs.tex:501-503`).
-/

public section

noncomputable section

open scoped ComplexOrder Matrix Real

namespace Papers.arxiv_2602_02117

section ConditionalEntropy

/-- The conditional action set $\mathcal{Q} := (\mathcal{D}_{n,\varepsilon})^{|\mathcal{X}|}$
(`9-proofs.tex:411-413`). -/
def cqActionSet (X n 𝕜 : Type*) [RCLike 𝕜] [Fintype n] [DecidableEq n] (ε : ℝ) :
    Set (X → Matrix n n 𝕜) :=
  Set.pi Set.univ fun _ : X ↦ epsDensityMatrixSet n 𝕜 ε

theorem cqActionSet_def (X n 𝕜 : Type*) [RCLike 𝕜] [Fintype n] [DecidableEq n] (ε : ℝ) :
    cqActionSet X n 𝕜 ε = Set.pi Set.univ fun _ : X ↦ epsDensityMatrixSet n 𝕜 ε := by rfl

@[simp]
theorem mem_cqActionSet_iff {X n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {ε : ℝ}
    {ρ : X → Matrix n n 𝕜} :
    ρ ∈ cqActionSet X n 𝕜 ε ↔ ∀ x : X, ρ x ∈ epsDensityMatrixSet n 𝕜 ε := by
  simp [cqActionSet_def]

/-- The conditional action set $\mathcal{Q}$ is convex over $\mathbb{R}$
(`9-proofs.tex:466-467`). -/
theorem convex_cqActionSet (X n 𝕜 : Type*) [RCLike 𝕜] [Fintype n] [DecidableEq n] (ε : ℝ) :
    Convex ℝ (cqActionSet X n 𝕜 ε) :=
  convex_pi fun _ _ ↦ convex_epsDensityMatrixSet ε

/-- The conditional action set $\mathcal{Q}$ is compact (`9-proofs.tex:466-467`). -/
theorem isCompact_cqActionSet (X n 𝕜 : Type*) [RCLike 𝕜] [Fintype n] [DecidableEq n] (ε : ℝ) :
    IsCompact (cqActionSet X n 𝕜 ε) :=
  isCompact_univ_pi fun _ ↦ isCompact_epsDensityMatrixSet ε

/-- For $\varepsilon \le 1/n$ and nonempty $n$, $\mathcal{Q}$ is nonempty. -/
theorem nonempty_cqActionSet (X n 𝕜 : Type*) [RCLike 𝕜] [Fintype n] [Nonempty n] [DecidableEq n]
    {ε : ℝ} (hε : ε ≤ (Fintype.card n : ℝ)⁻¹) :
    (cqActionSet X n 𝕜 ε).Nonempty :=
  ⟨fun _ ↦ (Fintype.card n : ℝ)⁻¹ • (1 : Matrix n n 𝕜),
    mem_cqActionSet_iff.mpr fun _ ↦ inv_card_smul_one_mem_epsDensityMatrixSet hε⟩

/-- The joint cq state
$\rho_{XQ} := \sum_{x \in \mathcal{X}} p(x) \, |x\rangle\langle x| \otimes \rho_x$
(`9-proofs.tex:404-409`). -/
def cqStateMatrix {𝕜 X n : Type*} [RCLike 𝕜] [DecidableEq X]
    (p : X → ℝ) (ρ : X → Matrix n n 𝕜) : Matrix (X × n) (X × n) 𝕜 :=
  Matrix.of fun a b ↦ if a.1 = b.1 then (p a.1 : 𝕜) * ρ a.1 a.2 b.2 else 0

theorem cqStateMatrix_def {𝕜 X n : Type*} [RCLike 𝕜] [DecidableEq X]
    (p : X → ℝ) (ρ : X → Matrix n n 𝕜) :
    cqStateMatrix p ρ =
      Matrix.of fun a b ↦ if a.1 = b.1 then (p a.1 : 𝕜) * ρ a.1 a.2 b.2 else 0 := by rfl

@[simp]
theorem cqStateMatrix_apply {𝕜 X n : Type*} [RCLike 𝕜] [DecidableEq X]
    (p : X → ℝ) (ρ : X → Matrix n n 𝕜) (a b : X × n) :
    cqStateMatrix p ρ a b = if a.1 = b.1 then (p a.1 : 𝕜) * ρ a.1 a.2 b.2 else 0 := by rfl

/-- The conditional quantum log loss
$L_{\log}(\rho, \sigma) := \sum_{x \in \mathcal{X}} p(x) \bigl[-\mathrm{Tr}(\rho_x \log
\sigma_x)\bigr]$ (`9-proofs.tex`, ). -/
def condQuantumLogLoss {𝕜 X n : Type*} [RCLike 𝕜] [Fintype X] [Fintype n] [DecidableEq n]
    (p : X → ℝ) (ρ σ : X → Matrix n n 𝕜) : ℝ :=
  ∑ x : X, p x * quantumLogLoss (ρ x) (σ x)

theorem condQuantumLogLoss_def {𝕜 X n : Type*} [RCLike 𝕜] [Fintype X] [Fintype n] [DecidableEq n]
    (p : X → ℝ) (ρ σ : X → Matrix n n 𝕜) :
    condQuantumLogLoss p ρ σ = ∑ x : X, p x * quantumLogLoss (ρ x) (σ x) := by rfl

@[simp]
theorem condQuantumLogLoss_apply {𝕜 X n : Type*} [RCLike 𝕜] [Fintype X] [Fintype n] [DecidableEq n]
    (p : X → ℝ) (ρ σ : X → Matrix n n 𝕜) :
    condQuantumLogLoss p ρ σ = ∑ x : X, p x * quantumLogLoss (ρ x) (σ x) := by rfl

/-- The conditional von Neumann entropy
$S(Q|X)_\rho := \sum_{x \in \mathcal{X}} p(x) \, S(\rho_x)$
(`9-proofs.tex`, ). -/
def condVonNeumannEntropy {𝕜 X n : Type*} [RCLike 𝕜] [Fintype X] [Fintype n] [DecidableEq n]
    (p : X → ℝ) (ρ : X → Matrix n n 𝕜) : ℝ :=
  ∑ x : X, p x * (ρ x).vonNeumannEntropy

theorem condVonNeumannEntropy_def {𝕜 X n : Type*} [RCLike 𝕜] [Fintype X] [Fintype n]
    [DecidableEq n] (p : X → ℝ) (ρ : X → Matrix n n 𝕜) :
    condVonNeumannEntropy p ρ = ∑ x : X, p x * (ρ x).vonNeumannEntropy := by rfl

@[simp]
theorem condVonNeumannEntropy_apply {𝕜 X n : Type*} [RCLike 𝕜] [Fintype X] [Fintype n]
    [DecidableEq n] (p : X → ℝ) (ρ : X → Matrix n n 𝕜) :
    condVonNeumannEntropy p ρ = ∑ x : X, p x * (ρ x).vonNeumannEntropy := by rfl

/-- A cq state $\rho^\star \in \Gamma$ maximizes conditional von Neumann entropy over $\Gamma$
(`9-proofs.tex:471-475`). -/
def IsMaxCondVonNeumannEntropy {𝕜 X n : Type*} [RCLike 𝕜] [Fintype X] [Fintype n] [DecidableEq n]
    (p : X → ℝ) (Γ : Set (X → Matrix n n 𝕜)) (ρStar : X → Matrix n n 𝕜) : Prop :=
  ρStar ∈ Γ ∧ ∀ ρ ∈ Γ, condVonNeumannEntropy p ρ ≤ condVonNeumannEntropy p ρStar

theorem isMaxCondVonNeumannEntropy_def {𝕜 X n : Type*} [RCLike 𝕜] [Fintype X] [Fintype n]
    [DecidableEq n] (p : X → ℝ) (Γ : Set (X → Matrix n n 𝕜)) (ρStar : X → Matrix n n 𝕜) :
    IsMaxCondVonNeumannEntropy p Γ ρStar =
      (ρStar ∈ Γ ∧ ∀ ρ ∈ Γ, condVonNeumannEntropy p ρ ≤ condVonNeumannEntropy p ρStar) := by rfl

@[simp]
theorem isMaxCondVonNeumannEntropy_iff {𝕜 X n : Type*} [RCLike 𝕜] [Fintype X] [Fintype n]
    [DecidableEq n] {p : X → ℝ} {Γ : Set (X → Matrix n n 𝕜)} {ρStar : X → Matrix n n 𝕜} :
    IsMaxCondVonNeumannEntropy p Γ ρStar ↔
      ρStar ∈ Γ ∧ ∀ ρ ∈ Γ, condVonNeumannEntropy p ρ ≤ condVonNeumannEntropy p ρStar := by rfl

private def blockDiag {𝕜 X n : Type*} [DecidableEq X] [Zero 𝕜]
    (A : X → Matrix n n 𝕜) : Matrix (X × n) (X × n) 𝕜 :=
  Matrix.of fun a b ↦ if a.1 = b.1 then A a.1 a.2 b.2 else 0

@[simp]
private lemma blockDiag_apply {𝕜 X n : Type*} [DecidableEq X] [Zero 𝕜]
    (A : X → Matrix n n 𝕜) (a b : X × n) :
    blockDiag A a b = if a.1 = b.1 then A a.1 a.2 b.2 else 0 := by rfl

private lemma blockDiag_conjTranspose {𝕜 X n : Type*} [RCLike 𝕜] [DecidableEq X]
    (A : X → Matrix n n 𝕜) : (blockDiag A)ᴴ = blockDiag fun x ↦ (A x)ᴴ := by
  ext ⟨x₁, i₁⟩ ⟨x₂, i₂⟩
  by_cases hx : x₁ = x₂
  · subst hx; simp
  · simp [hx, Ne.symm hx]

private lemma blockDiag_mul {𝕜 X n : Type*} [NonUnitalNonAssocSemiring 𝕜] [Fintype X]
    [DecidableEq X] [Fintype n] (A B : X → Matrix n n 𝕜) :
    blockDiag A * blockDiag B = blockDiag fun x ↦ A x * B x := by
  ext ⟨x₁, i₁⟩ ⟨x₂, i₂⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, blockDiag_apply]
  by_cases hx : x₁ = x₂
  · subst hx
    rw [Finset.sum_eq_single x₁ _ fun h ↦ (h (Finset.mem_univ x₁)).elim]
    · simp
    · intro x' _ hx'; exact Finset.sum_eq_zero fun k _ ↦ by simp [hx'.symm]
  · simp only [hx, ↓reduceIte]
    refine Finset.sum_eq_zero fun x' _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases h1 : x₁ = x' <;> [subst h1; skip] <;> simp_all

/-- For $p \in \Delta(\mathcal{X})$ and density matrices $\rho_x \in \mathcal{D}_n$,
`cqStateMatrix p ρ` is a density matrix (`9-proofs.tex:403-409`). -/
theorem isDensityMatrix_cqStateMatrix {𝕜 X n : Type*} [RCLike 𝕜] [Fintype X] [DecidableEq X]
    [Fintype n] {p : X → ℝ} (hp : p ∈ probSimplex X) {ρ : X → Matrix n n 𝕜}
    (hρ : ∀ x, (ρ x).IsDensityMatrix) :
    (cqStateMatrix p ρ).IsDensityMatrix := by
  rw [mem_probSimplex_iff] at hp
  rw [Matrix.isDensityMatrix_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨⟨?_, fun v ↦ ?_⟩, ?_⟩
  · ext ⟨x₁, i₁⟩ ⟨x₂, i₂⟩
    by_cases hx : x₁ = x₂
    · subst hx
      simp only [Matrix.conjTranspose_apply, cqStateMatrix_apply, ↓reduceIte, star_mul',
        RCLike.star_def, RCLike.conj_ofReal]
      congr 1; simpa only [RCLike.star_def] using (hρ x₁).isHermitian.apply i₁ i₂
    · simp [hx, Ne.symm hx]
  · have hsum : star v ⬝ᵥ (cqStateMatrix p ρ).mulVec v =
        ∑ x : X, (p x : 𝕜) *
          (star (fun i : n ↦ v (x, i)) ⬝ᵥ (ρ x).mulVec (fun i : n ↦ v (x, i))) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, cqStateMatrix_apply,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single x _ fun hx ↦ (hx (Finset.mem_univ x)).elim]
      · simp only [↓reduceIte, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      · intro x' _ hx'; exact Finset.sum_eq_zero fun j _ ↦ by simp [Ne.symm hx']
    rw [hsum]
    exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (RCLike.ofReal_nonneg.mpr (hp.1 x))
      ((hρ x).posSemidef.dotProduct_mulVec_nonneg _)
  · simp only [Matrix.trace, Matrix.diag_apply, cqStateMatrix_apply, ↓reduceIte,
      Fintype.sum_prod_type]
    have htr : ∀ x : X, (∑ i : n, (p x : 𝕜) * ρ x i i) = (p x : 𝕜) := fun x ↦ by
      rw [← Finset.mul_sum]; change (p x : 𝕜) * (ρ x).trace = (p x : 𝕜); rw [(hρ x).trace, mul_one]
    simp_rw [htr, ← RCLike.ofReal_sum, hp.2, RCLike.ofReal_one]

private lemma cfc_diagonal_ofReal' {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    (d : m → ℝ) (f : ℝ → ℝ) :
    cfc f (Matrix.diagonal fun i ↦ (d i : 𝕜)) = Matrix.diagonal fun i ↦ (f (d i) : 𝕜) := by
  have hdiag : (Matrix.diagonal fun i ↦ (d i : 𝕜)).IsHermitian := by
    ext i j; by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  refine Matrix.toEuclideanLin.injective ((EuclideanSpace.basisFun m 𝕜).toBasis.ext fun k ↦ ?_)
  have heig :
      Matrix.toEuclideanLin (Matrix.diagonal fun i ↦ (d i : 𝕜))
          (EuclideanSpace.basisFun m 𝕜 k) =
        (d k : 𝕜) • EuclideanSpace.basisFun m 𝕜 k := by
    ext j
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
      PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply, PiLp.ofLp_single,
      Pi.single_apply, mul_ite, mul_one, mul_zero]
    by_cases hjk : j = k <;> simp [hjk]
  simp only [OrthonormalBasis.coe_toBasis]
  rw [hdiag.toEuclideanLin_cfc_apply_of_apply_eq_smul f heig]
  ext j
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
    PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply, PiLp.ofLp_single,
    Pi.single_apply, mul_ite, mul_one, mul_zero]
  by_cases hjk : j = k <;> simp [hjk]

/-- **Joint cq entropy identity**: for a probability distribution $p \in \Delta(\mathcal{X})$
and density matrices $\{\rho_x\}_{x \in \mathcal{X}}$,
$S(\rho_{XQ}) = H(p) + S(Q|X)_\rho$ (`9-proofs.tex:400-409`). -/
theorem vonNeumannEntropy_cqStateMatrix {𝕜 X n : Type*} [RCLike 𝕜] [Fintype X] [DecidableEq X]
    [Fintype n] [DecidableEq n] {p : X → ℝ} (hp : p ∈ probSimplex X) {ρ : X → Matrix n n 𝕜}
    (hρ : ∀ x, (ρ x).IsDensityMatrix) :
    (cqStateMatrix p ρ).vonNeumannEntropy = shannonEntropy p + condVonNeumannEntropy p ρ := by
  rw [mem_probSimplex_iff] at hp
  let B : X → Matrix n n 𝕜 := fun x ↦ p x • ρ x
  have hB_psd : ∀ x, (B x).PosSemidef := fun x ↦ (hρ x).posSemidef.smul (hp.1 x)
  have hB : ∀ x, (B x).IsHermitian := fun x ↦ (hB_psd x).isHermitian
  let U : X → Matrix n n 𝕜 := fun x ↦ ((hB x).eigenvectorUnitary : Matrix n n 𝕜)
  have hU : ∀ x, (U x)ᴴ * U x = 1 := fun x ↦ Unitary.coe_star_mul_self (hB x).eigenvectorUnitary
  have hB_eq : ∀ x,
      B x = U x * Matrix.diagonal (RCLike.ofReal ∘ (hB x).eigenvalues) * (U x)ᴴ := fun x ↦ by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      (hB x).spectral_theorem
  have hW : (blockDiag U)ᴴ * blockDiag U = 1 := by
    rw [blockDiag_conjTranspose, blockDiag_mul]; simp_rw [hU]
    ext ⟨x₁, i₁⟩ ⟨x₂, i₂⟩; by_cases hx : x₁ =
      x₂ <;> [subst hx; skip] <;> simp_all [Matrix.one_apply]
  let lam : X × n → ℝ := fun q ↦ (hB q.1).eigenvalues q.2
  have hcq_eq :
      cqStateMatrix p ρ =
        blockDiag U * (Matrix.diagonal fun q : X × n ↦ (lam q : 𝕜)) * (blockDiag U)ᴴ := by
    have h1 : cqStateMatrix p ρ = blockDiag B := by
      ext ⟨x₁, i₁⟩ ⟨x₂, i₂⟩
      by_cases hx : x₁ = x₂
      · subst hx; simp [B, RCLike.real_smul_eq_coe_mul]
      · simp [hx]
    have h2 : blockDiag (fun x ↦ Matrix.diagonal fun i ↦ (lam (x, i) : 𝕜)) =
        Matrix.diagonal fun q : X × n ↦ (lam q : 𝕜) := by
      ext ⟨x₁, i₁⟩ ⟨x₂, i₂⟩
      by_cases hx : x₁ = x₂ <;> [subst hx; skip] <;> simp_all [Matrix.diagonal_apply]
    rw [h1, ← h2, blockDiag_conjTranspose, blockDiag_mul, blockDiag_mul]
    exact congrArg blockDiag (funext hB_eq)
  rw [hcq_eq, Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self hW,
    Matrix.vonNeumannEntropy_def, cfc_diagonal_ofReal', Matrix.trace_diagonal,
    ← RCLike.ofReal_sum, RCLike.ofReal_re, Fintype.sum_prod_type]
  have hblock_ent : ∀ x : X,
      (∑ i : n, Real.negMulLog (lam (x, i))) =
        p x * (ρ x).vonNeumannEntropy + Real.negMulLog (p x) := fun x ↦ by
    have h1 : (∑ i : n, Real.negMulLog (lam (x, i))) = (B x).vonNeumannEntropy := by
      simpa [lam] using (hB x).vonNeumannEntropy_eq_sum_negMulLog.symm
    have hsmul := (hρ x).isHermitian.vonNeumannEntropy_smul (p x)
    rw [(hρ x).re_trace, mul_one] at hsmul
    exact h1.trans hsmul
  simp_rw [hblock_ent, Finset.sum_add_distrib, shannonEntropy_def, condVonNeumannEntropy_def,
    add_comm]

end ConditionalEntropy

section ConditionalMinimax

variable {𝕜 X n : Type*} [RCLike 𝕜] [Fintype X] [Fintype n] [DecidableEq n]

private lemma generalizedEntropy_eq_of_self_and_le {α : Type*} (Q : Set α) (L : α → α → ℝ)
    {ρ : α} {e : ℝ} (hρ : ρ ∈ Q) (hself : L ρ ρ = e) (hlb : ∀ σ ∈ Q, e ≤ L ρ σ) :
    generalizedEntropy Q L ρ = e := by
  rw [generalizedEntropy_def]
  exact le_antisymm
    (csInf_le ⟨e, by rintro _ ⟨σ, hσ, rfl⟩; exact hlb σ hσ⟩ ⟨ρ, hρ, hself⟩)
    (le_csInf ⟨e, ρ, hρ, hself⟩ (by rintro _ ⟨σ, hσ, rfl⟩; exact hlb σ hσ))

private lemma continuousOn_sum_univ {α Y : Type*} [Fintype α] [TopologicalSpace Y]
    {S : Set Y} {f : α → Y → ℝ} (hf : ∀ a : α, ContinuousOn (f a) S) :
    ContinuousOn (fun y ↦ ∑ a : α, f a y) S := by
  classical
  have h : ∀ s : Finset α, ContinuousOn (fun y ↦ ∑ a ∈ s, f a y) S := by
    intro s; induction s using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hf a).add ih
  exact h Finset.univ

private lemma condMinimax_bridge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Q Γ : Set E} (hΓ_sub : Γ ⊆ Q) (hΓ_ne : Γ.Nonempty)
    (hΓ_conv : Convex ℝ Γ) (hΓ_comp : IsCompact Γ) (hQ_conv : Convex ℝ Q)
    (hQ_comp : IsCompact Q) (L : E → E → ℝ) (H : E → ℝ)
    (hcont : ContinuousOn (Function.uncurry L) (Γ ×ˢ Q))
    (haff : ∀ σ ∈ Q, IsAffineOn Γ (fun ρ ↦ L ρ σ))
    (hconv : ∀ ρ ∈ Γ, ConvexOn ℝ Q (L ρ))
    (hgen : ∀ ρ ∈ Q, generalizedEntropy Q L ρ = H ρ) :
    gameMinimaxValue Γ Q L = gameMaximinValue Γ Q L ∧
      ∃ ρStar ∈ Γ, ∃ σStar ∈ Q,
        IsSaddlePointOn Q Γ (fun σ ρ ↦ L ρ σ) σStar ρStar ∧
        (ρStar ∈ Γ ∧ ∀ ρ ∈ Γ, H ρ ≤ H ρStar) ∧
        IsMinimaxRobustAction Γ Q L σStar ∧
        H ρStar = sSup (H '' Γ) ∧
        sSup (H '' Γ) = gameMinimaxValue Γ Q L ∧
        gameMinimaxValue Γ Q L = L ρStar σStar := by
  obtain ⟨heq, ρStar, hρStar, σStar, hσStar, hsaddle_ineq, hmax_gen, hrobust, hH_eq, hsSup_eq,
      hV_eq⟩ := linearInState_minimax hΓ_ne hΓ_conv hΓ_comp (hΓ_ne.mono hΓ_sub)
    hQ_conv hQ_comp hcont haff hconv
  have hsaddle : IsSaddlePointOn Q Γ (fun σ ρ ↦ L ρ σ) σStar ρStar :=
    fun σ hσ ρ hρ ↦ (hsaddle_ineq ρ hρ σ hσ).1.trans (hsaddle_ineq ρStar hρStar σ hσ).2
  have himg : generalizedEntropy Q L '' Γ = H '' Γ := by
    ext y; simp only [Set.mem_image]
    exact ⟨by rintro ⟨ρ, hρ, rfl⟩; exact ⟨ρ, hρ, (hgen ρ (hΓ_sub hρ)).symm⟩,
      by rintro ⟨ρ, hρ, rfl⟩; exact ⟨ρ, hρ, hgen ρ (hΓ_sub hρ)⟩⟩
  have hH_star : generalizedEntropy Q L ρStar = H ρStar := hgen ρStar (hΓ_sub hρStar)
  refine ⟨heq, ρStar, hρStar, σStar, hσStar, hsaddle, ⟨hρStar, fun ρ hρ ↦ ?_⟩, hrobust,
    ?_, ?_, hV_eq⟩
  · rw [← hgen ρ (hΓ_sub hρ), ← hH_star]; exact (isMaxGeneralizedEntropy_iff.mp hmax_gen).2 ρ hρ
  · rw [← hH_star, ← himg]; exact hH_eq
  · rw [← himg]; exact hsSup_eq

/-- On the diagonal $\sigma = \rho$, $L_{\log}(\rho, \rho) = S(Q|X)_\rho$
(`9-proofs.tex:441-453`). -/
theorem condQuantumLogLoss_self {p : X → ℝ} {ρ : X → Matrix n n 𝕜}
    (hρ : ∀ x, (ρ x).IsHermitian) :
    condQuantumLogLoss p ρ ρ = condVonNeumannEntropy p ρ := by
  simp only [condQuantumLogLoss_apply, condVonNeumannEntropy_apply]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [quantumLogLoss_self (hρ x)]

/-- Klein's lower bound $S(Q|X)_\rho \le L_{\log}(\rho, \sigma)$ (`9-proofs.tex:441-453`). -/
theorem condVonNeumannEntropy_le_condQuantumLogLoss {p : X → ℝ} (hp : p ∈ probSimplex X)
    {ρ σ : X → Matrix n n 𝕜} (hρ : ∀ x, (ρ x).IsDensityMatrix)
    (hσ : ∀ x, (σ x).IsDensityMatrix) (hσ_pd : ∀ x, (σ x).PosDef) :
    condVonNeumannEntropy p ρ ≤ condQuantumLogLoss p ρ σ := by
  rw [mem_probSimplex_iff] at hp
  simp only [condVonNeumannEntropy_apply, condQuantumLogLoss_apply]
  exact Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
    (vonNeumannEntropy_le_quantumLogLoss (hρ x) (hσ x) (hσ_pd x)) (hp.1 x)

/-- **Conditional Bayes-risk identity** (`9-proofs.tex`, ):
$\inf_{\sigma \in \mathcal{Q}} L_{\log}(\rho, \sigma) = S(Q|X)_\rho$, attained at $\sigma =
  \rho$. -/
theorem generalizedEntropy_condQuantumLogLoss_eq_condVonNeumannEntropy {p : X → ℝ}
    (hp : p ∈ probSimplex X) {ε : ℝ} (hε : 0 < ε) {ρ : X → Matrix n n 𝕜}
    (hρ : ρ ∈ cqActionSet X n 𝕜 ε) :
    generalizedEntropy (cqActionSet X n 𝕜 ε) (condQuantumLogLoss p) ρ =
      condVonNeumannEntropy p ρ := by
  have hρ_dm : ∀ x, (ρ x).IsDensityMatrix := fun x ↦
    (mem_epsDensityMatrixSet_iff.mp (mem_cqActionSet_iff.mp hρ x)).1
  exact generalizedEntropy_eq_of_self_and_le (cqActionSet X n 𝕜 ε) (condQuantumLogLoss p) hρ
    (condQuantumLogLoss_self fun x ↦ (hρ_dm x).isHermitian) fun σ hσ ↦
      condVonNeumannEntropy_le_condQuantumLogLoss hp hρ_dm
        (fun x ↦ (mem_epsDensityMatrixSet_iff.mp (mem_cqActionSet_iff.mp hσ x)).1)
        (fun x ↦ posDef_of_mem_epsDensityMatrixSet hε (mem_cqActionSet_iff.mp hσ x))

/-- $\rho \mapsto L_{\log}(\rho, \sigma)$ is affine on every subset $\Gamma$
(`9-proofs.tex:467`). -/
theorem isAffineOn_condQuantumLogLoss_left (p : X → ℝ)
    (Γ : Set (X → Matrix n n 𝕜)) (σ : X → Matrix n n 𝕜) :
    IsAffineOn Γ (fun ρ ↦ condQuantumLogLoss p ρ σ) := by
  rw [isAffineOn_iff]
  intro ρ₁ _ ρ₂ _ a b ha hb hab
  simp only [condQuantumLogLoss_apply, Pi.add_apply, Pi.smul_apply]
  have hterm : ∀ x : X,
      p x * quantumLogLoss (a • ρ₁ x + b • ρ₂ x) (σ x) =
        a * (p x * quantumLogLoss (ρ₁ x) (σ x)) +
          b * (p x * quantumLogLoss (ρ₂ x) (σ x)) := fun x ↦ by
    rw [(isAffineOn_iff.mp (isAffineOn_quantumLogLoss_left Set.univ (σ x)))
      (Set.mem_univ (ρ₁ x)) (Set.mem_univ (ρ₂ x)) ha hb hab]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- $\sigma \mapsto L_{\log}(\rho, \sigma)$ is convex on $\mathcal{Q}$ (`9-proofs.tex:467`). -/
theorem convexOn_condQuantumLogLoss_right {p : X → ℝ} (hp : ∀ x, 0 ≤ p x)
    {ε : ℝ} (hε : 0 < ε) {ρ : X → Matrix n n 𝕜} (hρ : ∀ x, (ρ x).PosSemidef) :
    ConvexOn ℝ (cqActionSet X n 𝕜 ε) (condQuantumLogLoss p ρ) := by
  refine ⟨convex_cqActionSet X n 𝕜 ε, fun σ₁ hσ₁ σ₂ hσ₂ a b ha hb hab ↦ ?_⟩
  simp only [condQuantumLogLoss_apply, Pi.add_apply, Pi.smul_apply]
  have hterm : ∀ x : X,
      p x * quantumLogLoss (ρ x) (a • σ₁ x + b • σ₂ x) ≤
        a * (p x * quantumLogLoss (ρ x) (σ₁ x)) +
          b * (p x * quantumLogLoss (ρ x) (σ₂ x)) := fun x ↦ by
    have hconv :
        quantumLogLoss (ρ x) (a • σ₁ x + b • σ₂ x) ≤
          a * quantumLogLoss (ρ x) (σ₁ x) + b * quantumLogLoss (ρ x) (σ₂ x) := by
      simpa only [smul_eq_mul] using
        (convexOn_quantumLogLoss_right_epsDensityMatrixSet hε (hρ x)).2
          (mem_cqActionSet_iff.mp hσ₁ x) (mem_cqActionSet_iff.mp hσ₂ x) ha hb hab
    linarith [mul_le_mul_of_nonneg_left hconv (hp x)]
  calc ∑ x : X, p x * quantumLogLoss (ρ x) (a • σ₁ x + b • σ₂ x)
      ≤ ∑ x : X, (a * (p x * quantumLogLoss (ρ x) (σ₁ x)) +
          b * (p x * quantumLogLoss (ρ x) (σ₂ x))) := Finset.sum_le_sum fun x _ ↦ hterm x
    _ = a * ∑ x : X, p x * quantumLogLoss (ρ x) (σ₁ x) +
          b * ∑ x : X, p x * quantumLogLoss (ρ x) (σ₂ x) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

/-- $(\rho, \sigma) \mapsto L_{\log}(\rho, \sigma)$ is jointly continuous on
$\Gamma \times \mathcal{Q}$ (`9-proofs.tex:421-422`). -/
theorem continuousOn_condQuantumLogLoss (p : X → ℝ) {ε : ℝ} (hε : 0 < ε)
    (Γ : Set (X → Matrix n n 𝕜)) :
    ContinuousOn (Function.uncurry (condQuantumLogLoss p (n := n) (𝕜 := 𝕜)))
      (Γ ×ˢ cqActionSet X n 𝕜 ε) := by
  change ContinuousOn
    (fun q : (X → Matrix n n 𝕜) × (X → Matrix n n 𝕜) ↦
      ∑ x : X, p x * quantumLogLoss (q.1 x) (q.2 x))
    (Γ ×ˢ cqActionSet X n 𝕜 ε)
  refine continuousOn_sum_univ fun x ↦ continuousOn_const.mul ?_
  have hproj :
      ContinuousOn (fun q : (X → Matrix n n 𝕜) × (X → Matrix n n 𝕜) ↦ (q.1 x, q.2 x))
        (Γ ×ˢ cqActionSet X n 𝕜 ε) :=
    ((continuous_apply x).comp continuous_fst).continuousOn.prodMk
      ((continuous_apply x).comp continuous_snd).continuousOn
  exact (continuousOn_quantumLogLoss_epsDensityMatrixSet hε Set.univ).comp hproj
    fun ⟨_, _⟩ ⟨_, hσ⟩ ↦ ⟨Set.mem_univ _, mem_cqActionSet_iff.mp hσ x⟩

/-- **Conditional Max-VNE Minimax Theorem** (`9-proofs.tex:457-478`): minimax equality,
saddle-point existence, conditional Max-VNE optimality of $\rho^\star$, and minimax-robustness
of $\sigma^\star$. -/
theorem condMaxVNE_minimax_equilibrium {p : X → ℝ} (hp : p ∈ probSimplex X)
    {ε : ℝ} (hε : 0 < ε) {Γ : Set (X → Matrix n n 𝕜)}
    (hΓ_sub : Γ ⊆ cqActionSet X n 𝕜 ε) (hΓ_ne : Γ.Nonempty)
    (hΓ_conv : Convex ℝ Γ) (hΓ_comp : IsCompact Γ) :
    gameMinimaxValue Γ (cqActionSet X n 𝕜 ε) (condQuantumLogLoss p) =
        gameMaximinValue Γ (cqActionSet X n 𝕜 ε) (condQuantumLogLoss p) ∧
      ∃ ρStar ∈ Γ, ∃ σStar ∈ cqActionSet X n 𝕜 ε,
        IsSaddlePointOn (cqActionSet X n 𝕜 ε) Γ
          (fun σ ρ ↦ condQuantumLogLoss p ρ σ) σStar ρStar ∧
        IsMaxCondVonNeumannEntropy p Γ ρStar ∧
        IsMinimaxRobustAction Γ (cqActionSet X n 𝕜 ε) (condQuantumLogLoss p) σStar ∧
        condVonNeumannEntropy p ρStar = sSup (condVonNeumannEntropy p '' Γ) ∧
        sSup (condVonNeumannEntropy p '' Γ) =
          gameMinimaxValue Γ (cqActionSet X n 𝕜 ε) (condQuantumLogLoss p) ∧
        gameMinimaxValue Γ (cqActionSet X n 𝕜 ε) (condQuantumLogLoss p) =
          condQuantumLogLoss p ρStar σStar := by
  let _ := Matrix.normedAddCommGroup (m := n) (n := n) (α := 𝕜)
  let _ := Matrix.normedSpace (R := ℝ) (m := n) (n := n) (α := 𝕜)
  simpa only [isMaxCondVonNeumannEntropy_iff] using
    condMinimax_bridge hΓ_sub hΓ_ne hΓ_conv hΓ_comp (convex_cqActionSet X n 𝕜 ε)
      (isCompact_cqActionSet X n 𝕜 ε) (condQuantumLogLoss p) (condVonNeumannEntropy p)
      (continuousOn_condQuantumLogLoss p hε Γ)
      (fun σ _ ↦ isAffineOn_condQuantumLogLoss_left p Γ σ)
      (fun ρ hρ ↦ convexOn_condQuantumLogLoss_right (mem_probSimplex_iff.mp hp).1 hε fun x ↦
        (mem_epsDensityMatrixSet_iff.mp (mem_cqActionSet_iff.mp (hΓ_sub hρ) x)).1.posSemidef)
      fun _ hρ ↦ generalizedEntropy_condQuantumLogLoss_eq_condVonNeumannEntropy hp hε hρ

end ConditionalMinimax

section QuadraticConditionalLoss

/-- The quadratic conditional loss
$L_2(\rho, \sigma) := \sum_{x \in \mathcal{X}} p(x)
\bigl[\mathrm{Tr}(\sigma_x^2) - 2\,\mathrm{Tr}(\rho_x \sigma_x)\bigr]$
(`9-proofs.tex:481-487`). -/
def condQuadraticLoss {𝕜 X n : Type*} [RCLike 𝕜] [Fintype X] [Fintype n]
    (p : X → ℝ) (ρ σ : X → Matrix n n 𝕜) : ℝ :=
  ∑ x : X, p x * (RCLike.re (σ x * σ x).trace - 2 * RCLike.re (ρ x * σ x).trace)

theorem condQuadraticLoss_def {𝕜 X n : Type*} [RCLike 𝕜] [Fintype X] [Fintype n]
    (p : X → ℝ) (ρ σ : X → Matrix n n 𝕜) :
    condQuadraticLoss p ρ σ =
      ∑ x : X, p x * (RCLike.re (σ x * σ x).trace - 2 * RCLike.re (ρ x * σ x).trace) := by rfl

@[simp]
theorem condQuadraticLoss_apply {𝕜 X n : Type*} [RCLike 𝕜] [Fintype X] [Fintype n]
    (p : X → ℝ) (ρ σ : X → Matrix n n 𝕜) :
    condQuadraticLoss p ρ σ =
      ∑ x : X, p x * (RCLike.re (σ x * σ x).trace - 2 * RCLike.re (ρ x * σ x).trace) := by rfl

/-- The generalized quadratic conditional entropy
$H_2(\rho) := -\sum_{x \in \mathcal{X}} p(x) \, \mathrm{Tr}(\rho_x^2)$
(`9-proofs.tex:494-499`). -/
def condQuadraticEntropy {𝕜 X n : Type*} [RCLike 𝕜] [Fintype X] [Fintype n]
    (p : X → ℝ) (ρ : X → Matrix n n 𝕜) : ℝ :=
  -∑ x : X, p x * RCLike.re (ρ x * ρ x).trace

theorem condQuadraticEntropy_def {𝕜 X n : Type*} [RCLike 𝕜] [Fintype X] [Fintype n]
    (p : X → ℝ) (ρ : X → Matrix n n 𝕜) :
    condQuadraticEntropy p ρ = -∑ x : X, p x * RCLike.re (ρ x * ρ x).trace := by rfl

@[simp]
theorem condQuadraticEntropy_apply {𝕜 X n : Type*} [RCLike 𝕜] [Fintype X] [Fintype n]
    (p : X → ℝ) (ρ : X → Matrix n n 𝕜) :
    condQuadraticEntropy p ρ = -∑ x : X, p x * RCLike.re (ρ x * ρ x).trace := by rfl

/-- A cq state $\rho^\star \in \Gamma$ maximizes `condQuadraticEntropy` on $\Gamma$. -/
def IsMaxCondQuadraticEntropy {𝕜 X n : Type*} [RCLike 𝕜] [Fintype X] [Fintype n]
    (p : X → ℝ) (Γ : Set (X → Matrix n n 𝕜)) (ρStar : X → Matrix n n 𝕜) : Prop :=
  ρStar ∈ Γ ∧ ∀ ρ ∈ Γ, condQuadraticEntropy p ρ ≤ condQuadraticEntropy p ρStar

theorem isMaxCondQuadraticEntropy_def {𝕜 X n : Type*} [RCLike 𝕜] [Fintype X] [Fintype n]
    (p : X → ℝ) (Γ : Set (X → Matrix n n 𝕜)) (ρStar : X → Matrix n n 𝕜) :
    IsMaxCondQuadraticEntropy p Γ ρStar =
      (ρStar ∈ Γ ∧ ∀ ρ ∈ Γ, condQuadraticEntropy p ρ ≤ condQuadraticEntropy p ρStar) := by rfl

@[simp]
theorem isMaxCondQuadraticEntropy_iff {𝕜 X n : Type*} [RCLike 𝕜] [Fintype X] [Fintype n]
    {p : X → ℝ} {Γ : Set (X → Matrix n n 𝕜)} {ρStar : X → Matrix n n 𝕜} :
    IsMaxCondQuadraticEntropy p Γ ρStar ↔
      ρStar ∈ Γ ∧ ∀ ρ ∈ Γ, condQuadraticEntropy p ρ ≤ condQuadraticEntropy p ρStar := by rfl

/-- **Completing the square for quadratic matrix loss** (`9-proofs.tex:488-493`):
$\mathrm{Tr}(\sigma_x^2) - 2\,\mathrm{Tr}(\rho_x\sigma_x) =
\mathrm{Tr}((\sigma_x - \rho_x)^2) - \mathrm{Tr}(\rho_x^2)$. -/
theorem quadratic_complete_square {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    (ρx σx : Matrix n n 𝕜) :
    RCLike.re (σx * σx).trace - 2 * RCLike.re (ρx * σx).trace =
      RCLike.re ((σx - ρx) * (σx - ρx)).trace - RCLike.re (ρx * ρx).trace := by
  have hmul : (σx - ρx) * (σx - ρx) = σx * σx - σx * ρx - ρx * σx + ρx * ρx := by noncomm_ring
  rw [hmul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm σx ρx,
    map_add, map_sub, map_sub]
  ring

private lemma re_trace_mul_self_nonneg_of_isHermitian {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    0 ≤ RCLike.re (A * A).trace := by
  have hpsd : (A * A).PosSemidef := by
    simpa only [hA.eq] using Matrix.posSemidef_conjTranspose_mul_self A
  exact (RCLike.nonneg_iff.mp hpsd.trace_nonneg).1

/-- On the diagonal $\sigma = \rho$, $L_2(\rho, \rho) = H_2(\rho)$. -/
theorem condQuadraticLoss_self {𝕜 X n : Type*} [RCLike 𝕜] [Fintype X] [Fintype n]
    (p : X → ℝ) (ρ : X → Matrix n n 𝕜) :
    condQuadraticLoss p ρ ρ = condQuadraticEntropy p ρ := by
  simp only [condQuadraticLoss_apply, condQuadraticEntropy_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

/-- Lower bound $H_2(\rho) \le L_2(\rho, \sigma)$ (`9-proofs.tex:488-499`). -/
theorem condQuadraticEntropy_le_condQuadraticLoss {𝕜 X n : Type*} [RCLike 𝕜] [Fintype X]
    [Fintype n] {p : X → ℝ} (hp : p ∈ probSimplex X) {ρ σ : X → Matrix n n 𝕜}
    (hρ : ∀ x, (ρ x).IsHermitian) (hσ : ∀ x, (σ x).IsHermitian) :
    condQuadraticEntropy p ρ ≤ condQuadraticLoss p ρ σ := by
  rw [mem_probSimplex_iff] at hp
  simp only [condQuadraticEntropy_apply, condQuadraticLoss_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  have hsq := quadratic_complete_square (ρ x) (σ x)
  have hnn : 0 ≤ RCLike.re ((σ x - ρ x) * (σ x - ρ x)).trace :=
    re_trace_mul_self_nonneg_of_isHermitian ((hσ x).sub (hρ x))
  linarith [mul_le_mul_of_nonneg_left (show -RCLike.re (ρ x * ρ x).trace ≤
    RCLike.re (σ x * σ x).trace - 2 * RCLike.re (ρ x * σ x).trace by linarith) (hp.1 x)]

/-- **Quadratic conditional Bayes-risk identity** (`9-proofs.tex:494-500`):
$\inf_{\sigma \in \mathcal{Q}} L_2(\rho, \sigma) = H_2(\rho)$, attained at $\sigma = \rho$. -/
theorem generalizedEntropy_condQuadraticLoss_eq_condQuadraticEntropy
    {𝕜 X n : Type*} [RCLike 𝕜] [Fintype X] [Fintype n] [DecidableEq n]
    {p : X → ℝ} (hp : p ∈ probSimplex X) {ε : ℝ}
    {ρ : X → Matrix n n 𝕜} (hρ : ρ ∈ cqActionSet X n 𝕜 ε) :
    generalizedEntropy (cqActionSet X n 𝕜 ε) (condQuadraticLoss p) ρ =
      condQuadraticEntropy p ρ :=
  generalizedEntropy_eq_of_self_and_le (cqActionSet X n 𝕜 ε) (condQuadraticLoss p) hρ
    (condQuadraticLoss_self p ρ) fun _ hσ ↦
      condQuadraticEntropy_le_condQuadraticLoss hp
        (fun x ↦ (mem_epsDensityMatrixSet_iff.mp (mem_cqActionSet_iff.mp hρ x)).1.isHermitian)
        (fun x ↦ (mem_epsDensityMatrixSet_iff.mp (mem_cqActionSet_iff.mp hσ x)).1.isHermitian)

/-- $\rho \mapsto L_2(\rho, \sigma)$ is affine on every subset $\Gamma$. -/
theorem isAffineOn_condQuadraticLoss_left {𝕜 X n : Type*} [RCLike 𝕜] [Fintype X] [Fintype n]
    (p : X → ℝ) (Γ : Set (X → Matrix n n 𝕜)) (σ : X → Matrix n n 𝕜) :
    IsAffineOn Γ (fun ρ ↦ condQuadraticLoss p ρ σ) := by
  rw [isAffineOn_iff]
  intro ρ₁ _ ρ₂ _ a b _ _ hab
  simp only [condQuadraticLoss_apply, Pi.add_apply, Pi.smul_apply]
  have hterm : ∀ x : X,
      p x * (RCLike.re (σ x * σ x).trace -
          2 * RCLike.re ((a • ρ₁ x + b • ρ₂ x) * σ x).trace) =
        a * (p x * (RCLike.re (σ x * σ x).trace - 2 * RCLike.re (ρ₁ x * σ x).trace)) +
          b * (p x * (RCLike.re (σ x * σ x).trace - 2 * RCLike.re (ρ₂ x * σ x).trace)) :=
    fun x ↦ by
      rw [add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
        Matrix.trace_smul, map_add, RCLike.smul_re, RCLike.smul_re]
      calc p x * (RCLike.re (σ x * σ x).trace -
              2 * (a * RCLike.re (ρ₁ x * σ x).trace + b * RCLike.re (ρ₂ x * σ x).trace))
          = p x * ((a + b) * RCLike.re (σ x * σ x).trace -
              2 * (a * RCLike.re (ρ₁ x * σ x).trace + b * RCLike.re (ρ₂ x * σ x).trace)) := by
            rw [hab, one_mul]
        _ = a * (p x * (RCLike.re (σ x * σ x).trace - 2 * RCLike.re (ρ₁ x * σ x).trace)) +
              b * (p x * (RCLike.re (σ x * σ x).trace - 2 * RCLike.re (ρ₂ x * σ x).trace)) := by
            ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- $\sigma \mapsto L_2(\rho, \sigma)$ is convex on $\mathcal{Q}$. -/
theorem convexOn_condQuadraticLoss_right {𝕜 X n : Type*} [RCLike 𝕜] [Fintype X] [Fintype n]
    [DecidableEq n] {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) (ε : ℝ) (ρ : X → Matrix n n 𝕜) :
    ConvexOn ℝ (cqActionSet X n 𝕜 ε) (condQuadraticLoss p ρ) := by
  refine ⟨convex_cqActionSet X n 𝕜 ε, fun σ₁ hσ₁ σ₂ hσ₂ a b ha hb hab ↦ ?_⟩
  simp only [condQuadraticLoss_apply, Pi.add_apply, Pi.smul_apply]
  have hterm : ∀ x : X,
      p x * (RCLike.re ((a • σ₁ x + b • σ₂ x) * (a • σ₁ x + b • σ₂ x)).trace -
          2 * RCLike.re (ρ x * (a • σ₁ x + b • σ₂ x)).trace) ≤
        a * (p x * (RCLike.re (σ₁ x * σ₁ x).trace - 2 * RCLike.re (ρ x * σ₁ x).trace)) +
          b * (p x * (RCLike.re (σ₂ x * σ₂ x).trace - 2 * RCLike.re (ρ x * σ₂ x).trace)) :=
    fun x ↦ by
      have h1 := (mem_epsDensityMatrixSet_iff.mp (mem_cqActionSet_iff.mp hσ₁ x)).1.isHermitian
      have h2 := (mem_epsDensityMatrixSet_iff.mp (mem_cqActionSet_iff.mp hσ₂ x)).1.isHermitian
      have hdiff : 0 ≤ RCLike.re ((σ₁ x - σ₂ x) * (σ₁ x - σ₂ x)).trace :=
        re_trace_mul_self_nonneg_of_isHermitian (h1.sub h2)
      have hsub : (σ₁ x - σ₂ x) * (σ₁ x - σ₂ x) =
          σ₁ x * σ₁ x - σ₁ x * σ₂ x - σ₂ x * σ₁ x + σ₂ x * σ₂ x := by noncomm_ring
      have hdiff_exp : RCLike.re ((σ₁ x - σ₂ x) * (σ₁ x - σ₂ x)).trace =
          RCLike.re (σ₁ x * σ₁ x).trace - 2 * RCLike.re (σ₁ x * σ₂ x).trace +
            RCLike.re (σ₂ x * σ₂ x).trace := by
        rw [hsub, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
          Matrix.trace_mul_comm (σ₁ x) (σ₂ x), map_add, map_sub, map_sub]; ring
      have hcomb : RCLike.re ((a • σ₁ x + b • σ₂ x) * (a • σ₁ x + b • σ₂ x)).trace =
          a ^ 2 * RCLike.re (σ₁ x * σ₁ x).trace + 2 * a * b * RCLike.re (σ₁ x * σ₂ x).trace +
            b ^ 2 * RCLike.re (σ₂ x * σ₂ x).trace := by
        simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_add,
          Matrix.trace_smul, map_add, RCLike.smul_re, Matrix.trace_mul_comm (σ₂ x) (σ₁ x)]; ring
      have hab_nn : 0 ≤ a * b * RCLike.re ((σ₁ x - σ₂ x) * (σ₁ x - σ₂ x)).trace :=
        mul_nonneg (mul_nonneg ha hb) hdiff
      rw [hdiff_exp] at hab_nn
      have hsq_le : RCLike.re ((a • σ₁ x + b • σ₂ x) * (a • σ₁ x + b • σ₂ x)).trace ≤
          a * RCLike.re (σ₁ x * σ₁ x).trace + b * RCLike.re (σ₂ x * σ₂ x).trace := by
        have hid : a ^ 2 * RCLike.re (σ₁ x * σ₁ x).trace +
              2 * a * b * RCLike.re (σ₁ x * σ₂ x).trace + b ^ 2 * RCLike.re (σ₂ x * σ₂ x).trace =
            (a + b) * (a * RCLike.re (σ₁ x * σ₁ x).trace + b * RCLike.re (σ₂ x * σ₂ x).trace) -
              a * b * (RCLike.re (σ₁ x * σ₁ x).trace - 2 * RCLike.re (σ₁ x * σ₂ x).trace +
                RCLike.re (σ₂ x * σ₂ x).trace) := by ring
        rw [hcomb, hid, hab, one_mul]; linarith
      have hlin : RCLike.re (ρ x * (a • σ₁ x + b • σ₂ x)).trace =
          a * RCLike.re (ρ x * σ₁ x).trace + b * RCLike.re (ρ x * σ₂ x).trace := by
        rw [mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
          Matrix.trace_smul, map_add, RCLike.smul_re, RCLike.smul_re]
      linarith [mul_le_mul_of_nonneg_left (show
        RCLike.re ((a • σ₁ x + b • σ₂ x) * (a • σ₁ x + b • σ₂ x)).trace -
            2 * RCLike.re (ρ x * (a • σ₁ x + b • σ₂ x)).trace ≤
          a * (RCLike.re (σ₁ x * σ₁ x).trace - 2 * RCLike.re (ρ x * σ₁ x).trace) +
            b * (RCLike.re (σ₂ x * σ₂ x).trace - 2 * RCLike.re (ρ x * σ₂ x).trace) by linarith)
        (hp x)]
  calc ∑ x : X, p x * (RCLike.re ((a • σ₁ x + b • σ₂ x) * (a • σ₁ x + b • σ₂ x)).trace -
          2 * RCLike.re (ρ x * (a • σ₁ x + b • σ₂ x)).trace)
      ≤ ∑ x : X,
          (a * (p x * (RCLike.re (σ₁ x * σ₁ x).trace - 2 * RCLike.re (ρ x * σ₁ x).trace)) +
            b * (p x * (RCLike.re (σ₂ x * σ₂ x).trace - 2 * RCLike.re (ρ x * σ₂ x).trace))) :=
        Finset.sum_le_sum fun x _ ↦ hterm x
    _ = a * ∑ x : X, p x * (RCLike.re (σ₁ x * σ₁ x).trace - 2 * RCLike.re (ρ x * σ₁ x).trace) +
          b * ∑ x : X, p x * (RCLike.re (σ₂ x * σ₂ x).trace -
            2 * RCLike.re (ρ x * σ₂ x).trace) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

/-- $(\rho, \sigma) \mapsto L_2(\rho, \sigma)$ is jointly continuous. -/
theorem continuousOn_condQuadraticLoss {𝕜 X n : Type*} [RCLike 𝕜] [Fintype X] [Fintype n]
    (p : X → ℝ) (S : Set ((X → Matrix n n 𝕜) × (X → Matrix n n 𝕜))) :
    ContinuousOn (Function.uncurry (condQuadraticLoss p (n := n) (𝕜 := 𝕜))) S := by
  change ContinuousOn
    (fun q : (X → Matrix n n 𝕜) × (X → Matrix n n 𝕜) ↦
      ∑ x : X, p x * (RCLike.re (q.2 x * q.2 x).trace - 2 * RCLike.re (q.1 x * q.2 x).trace)) S
  refine continuousOn_sum_univ fun x ↦ ?_
  have h1 : Continuous (fun q : (X → Matrix n n 𝕜) × (X → Matrix n n 𝕜) ↦ q.1 x) :=
    (continuous_apply x).comp continuous_fst
  have h2 : Continuous (fun q : (X → Matrix n n 𝕜) × (X → Matrix n n 𝕜) ↦ q.2 x) :=
    (continuous_apply x).comp continuous_snd
  exact (continuous_const.mul
    ((RCLike.continuous_re.comp (h2.mul h2).matrix_trace).sub
      (continuous_const.mul (RCLike.continuous_re.comp (h1.mul h2).matrix_trace)))).continuousOn

/-- **Quadratic Conditional Minimax Theorem** (`9-proofs.tex:501-503`): minimax equality,
saddle point $(\rho^\star, \sigma^\star)$, $\rho^\star \in \arg\max_{\rho \in \Gamma} H_2(\rho)$,
and minimax-robustness of $\sigma^\star$. -/
theorem condQuadratic_minimax_equilibrium {𝕜 X n : Type*} [RCLike 𝕜] [Fintype X] [Fintype n]
    [DecidableEq n] {p : X → ℝ} (hp : p ∈ probSimplex X) {ε : ℝ}
    {Γ : Set (X → Matrix n n 𝕜)} (hΓ_sub : Γ ⊆ cqActionSet X n 𝕜 ε)
    (hΓ_ne : Γ.Nonempty) (hΓ_conv : Convex ℝ Γ) (hΓ_comp : IsCompact Γ) :
    gameMinimaxValue Γ (cqActionSet X n 𝕜 ε) (condQuadraticLoss p) =
        gameMaximinValue Γ (cqActionSet X n 𝕜 ε) (condQuadraticLoss p) ∧
      ∃ ρStar ∈ Γ, ∃ σStar ∈ cqActionSet X n 𝕜 ε,
        IsSaddlePointOn (cqActionSet X n 𝕜 ε) Γ
          (fun σ ρ ↦ condQuadraticLoss p ρ σ) σStar ρStar ∧
        IsMaxCondQuadraticEntropy p Γ ρStar ∧
        IsMinimaxRobustAction Γ (cqActionSet X n 𝕜 ε) (condQuadraticLoss p) σStar ∧
        condQuadraticEntropy p ρStar = sSup (condQuadraticEntropy p '' Γ) ∧
        sSup (condQuadraticEntropy p '' Γ) =
          gameMinimaxValue Γ (cqActionSet X n 𝕜 ε) (condQuadraticLoss p) ∧
        gameMinimaxValue Γ (cqActionSet X n 𝕜 ε) (condQuadraticLoss p) =
          condQuadraticLoss p ρStar σStar := by
  let _ := Matrix.normedAddCommGroup (m := n) (n := n) (α := 𝕜)
  let _ := Matrix.normedSpace (R := ℝ) (m := n) (n := n) (α := 𝕜)
  simpa only [isMaxCondQuadraticEntropy_iff] using
    condMinimax_bridge hΓ_sub hΓ_ne hΓ_conv hΓ_comp (convex_cqActionSet X n 𝕜 ε)
      (isCompact_cqActionSet X n 𝕜 ε) (condQuadraticLoss p) (condQuadraticEntropy p)
      (continuousOn_condQuadraticLoss p (Γ ×ˢ cqActionSet X n 𝕜 ε))
      (fun σ _ ↦ isAffineOn_condQuadraticLoss_left p Γ σ)
      (fun ρ _ ↦ convexOn_condQuadraticLoss_right (mem_probSimplex_iff.mp hp).1 ε ρ)
      fun _ hρ ↦ generalizedEntropy_condQuadraticLoss_eq_condQuadraticEntropy hp hρ

end QuadraticConditionalLoss

section QuadraticRenyiComparison

private def diagTwoByTwo (u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1 / 2 + u, 1 / 2 - u]

private lemma diagTwoByTwo_mem_epsDensityMatrixSet {u : ℝ} (hu0 : -(2 / 5 : ℝ) ≤ u)
    (hu1 : u ≤ (2 / 5 : ℝ)) :
    diagTwoByTwo u ∈ epsDensityMatrixSet (Fin 2) ℝ (1 / 10) := by
  rw [mem_epsDensityMatrixSet_iff, Matrix.isDensityMatrix_iff]
  refine ⟨⟨Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> dsimp <;> linarith,
      by simp [diagTwoByTwo, Matrix.trace_diagonal]; norm_num⟩, ?_⟩
  have hsub : diagTwoByTwo u - ((1 / 10 : ℝ) : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.diagonal ![2 / 5 + u, 2 / 5 - u] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [diagTwoByTwo] <;> ring
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hsub ⊢; rw [hsub]
  exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> dsimp <;> linarith

private lemma re_trace_diagTwoByTwo_mul_self (u : ℝ) :
    RCLike.re (diagTwoByTwo u * diagTwoByTwo u).trace = 1 / 2 + 2 * u ^ 2 := by
  rw [RCLike.re_to_real, Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [diagTwoByTwo, Matrix.diagonal_apply, Fin.isValue]; norm_num; ring

private def counterexampleFamily (u : ℝ) : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![diagTwoByTwo u, diagTwoByTwo ((3 / 5 - u) / 2)]

/-- **Real-carrier counterexample to Remark 1** (`9-proofs.tex:501-503`): for $|\mathcal{X}| = 2$
and $p = (1/2, 1/2)$, there exists a nonempty, convex, compact $\Gamma \subseteq
(\mathcal{D}_{2, 1/10})^2$ on which `condQuadraticEntropy` has a unique maximizer $\rho^\star$,
yet another state $\rho' \in \Gamma$ achieves strictly larger $\sum_x p(x) S_2(\rho_x)$. -/
theorem not_equiv_condQuadraticEntropy_weighted_renyi2 :
    let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
    ∃ (Γ : Set (Fin 2 → Matrix (Fin 2) (Fin 2) ℝ))
      (ρStar : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      p ∈ probSimplex (Fin 2) ∧
      Γ ⊆ cqActionSet (Fin 2) (Fin 2) ℝ (1 / 10) ∧
      Γ.Nonempty ∧
      Convex ℝ Γ ∧
      IsCompact Γ ∧
      IsMaxCondQuadraticEntropy p Γ ρStar ∧
      (∀ ρ ∈ Γ, condQuadraticEntropy p ρ = condQuadraticEntropy p ρStar → ρ = ρStar) ∧
      ∃ ρ' ∈ Γ,
        ∑ x : Fin 2, p x * quadraticRenyiEntropy (ρStar x) <
          ∑ x : Fin 2, p x * quadraticRenyiEntropy (ρ' x) := by
  intro p
  let I : Set ℝ := Set.Icc (0 : ℝ) (3 / 10)
  let Γ : Set (Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) := counterexampleFamily '' I
  let uStar : ℝ := 3 / 25
  let ρStar : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := counterexampleFamily uStar
  have hp_mem : p ∈ probSimplex (Fin 2) :=
    mem_probSimplex_iff.mpr ⟨fun _ ↦ by norm_num [p], by rw [Fin.sum_univ_two]; norm_num [p]⟩
  have hΓ_sub : Γ ⊆ cqActionSet (Fin 2) (Fin 2) ℝ (1 / 10) := by
    rintro _ ⟨u, ⟨hu0, hu1⟩, rfl⟩
    rw [mem_cqActionSet_iff]; intro x; fin_cases x <;>
      exact diagTwoByTwo_mem_epsDensityMatrixSet (by linarith) (by linarith)
  have hρStar_mem : ρStar ∈ Γ := ⟨uStar, ⟨by norm_num [uStar], by norm_num [uStar]⟩, rfl⟩
  have hΓ_conv : Convex ℝ Γ := by
    rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ a b ha hb hab
    refine ⟨a * u₁ + b * u₂, convex_Icc (0 : ℝ) (3 / 10) hu₁ hu₂ ha hb hab, ?_⟩
    ext x i j; fin_cases x <;> fin_cases i <;> fin_cases j <;>
      simp [counterexampleFamily, diagTwoByTwo] <;> nlinarith [hab]
  have hcont : Continuous counterexampleFamily := by
    refine continuous_pi fun x ↦ continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    fin_cases x <;> fin_cases i <;> fin_cases j <;>
      dsimp [counterexampleFamily, diagTwoByTwo] <;> fun_prop
  have hquad_val (u : ℝ) :
      condQuadraticEntropy p (counterexampleFamily u) =
        -(1 / 2 + u ^ 2 + ((3 / 5 - u) / 2) ^ 2) := by
    rw [condQuadraticEntropy_apply, Fin.sum_univ_two]
    simp only [p, counterexampleFamily, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      re_trace_diagTwoByTwo_mul_self]; ring
  have hquad_diff (u : ℝ) :
      condQuadraticEntropy p ρStar - condQuadraticEntropy p (counterexampleFamily u) =
        (5 / 4 : ℝ) * (u - uStar) ^ 2 := by
    dsimp [ρStar]; rw [hquad_val uStar, hquad_val u]; dsimp [uStar]; ring
  have hmax_quad : IsMaxCondQuadraticEntropy p Γ ρStar := by
    rw [isMaxCondQuadraticEntropy_iff]
    refine ⟨hρStar_mem, ?_⟩
    rintro _ ⟨u, _, rfl⟩
    linarith [hquad_diff u, show 0 ≤ (5 / 4 : ℝ) * (u - uStar) ^ 2 by positivity]
  have huniq :
      ∀ ρ ∈ Γ, condQuadraticEntropy p ρ = condQuadraticEntropy p ρStar → ρ = ρStar := by
    rintro _ ⟨u, _, rfl⟩ heq
    have hdiff := hquad_diff u; rw [heq, sub_self] at hdiff
    have hsq0 : (u - uStar) ^ 2 = 0 := (mul_eq_zero.mp hdiff.symm).resolve_left (by norm_num)
    rw [sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)]
  let u' : ℝ := 1 / 10
  have hrenyi_val (u : ℝ) :
      ∑ x : Fin 2, p x * quadraticRenyiEntropy (counterexampleFamily u x) =
        -(1 / 2 : ℝ) *
          Real.log ((1 / 2 + 2 * u ^ 2) * (1 / 2 + 2 * ((3 / 5 - u) / 2) ^ 2)) := by
    rw [Fin.sum_univ_two]
    simp only [p, quadraticRenyiEntropy_apply, counterexampleFamily, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, re_trace_diagTwoByTwo_mul_self]
    have ha_pos : (0 : ℝ) < 1 / 2 + 2 * u ^ 2 := by positivity
    have hb_pos : (0 : ℝ) < 1 / 2 + 2 * ((3 / 5 - u) / 2) ^ 2 := by positivity
    rw [Real.log_mul ha_pos.ne' hb_pos.ne']; ring
  have hstrict :
      ∑ x : Fin 2, p x * quadraticRenyiEntropy (ρStar x) <
        ∑ x : Fin 2, p x * quadraticRenyiEntropy (counterexampleFamily u' x) := by
    dsimp [ρStar]; rw [hrenyi_val uStar, hrenyi_val u']
    have hP'_pos : (0 : ℝ) < (1 / 2 + 2 * u' ^ 2) * (1 / 2 + 2 * ((3 / 5 - u') / 2) ^ 2) := by
      positivity
    have hP_lt :
        (1 / 2 + 2 * u' ^ 2) * (1 / 2 + 2 * ((3 / 5 - u') / 2) ^ 2) <
          (1 / 2 + 2 * uStar ^ 2) * (1 / 2 + 2 * ((3 / 5 - uStar) / 2) ^ 2) := by
      norm_num [u', uStar]
    linarith [Real.log_lt_log hP'_pos hP_lt]
  exact ⟨Γ, ρStar, hp_mem, hΓ_sub, ⟨ρStar, hρStar_mem⟩, hΓ_conv, isCompact_Icc.image hcont,
    hmax_quad, huniq, counterexampleFamily u', ⟨u', ⟨by norm_num [u'], by norm_num [u']⟩, rfl⟩,
    hstrict⟩

private lemma re_trace_mul_self_pos_of_isDensityMatrix {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    {ρ : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix) :
    0 < RCLike.re (ρ * ρ).trace := by
  classical
  have : Nonempty n := hρ.nonempty
  have hsq : RCLike.re (ρ * ρ).trace = ∑ i : n, hρ.isHermitian.eigenvalues i ^ 2 := by
    have hcfc : cfc (fun t : ℝ ↦ t ^ (2 : ℕ)) ρ = ρ * ρ := by
      rw [cfc_pow_id (R := ℝ) ρ 2 hρ.isHermitian.isSelfAdjoint, sq]
    rw [← hcfc, hρ.isHermitian.trace_cfc, map_sum]; simp only [RCLike.ofReal_re]
  have hsum_eig : ∑ i : n, hρ.isHermitian.eigenvalues i = 1 := by
    simpa [hρ.isHermitian.trace_eq_sum_eigenvalues] using hρ.re_trace
  obtain ⟨i₀, hi₀⟩ : ∃ i : n, hρ.isHermitian.eigenvalues i ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : ∑ i : n, hρ.isHermitian.eigenvalues i = 0 := Finset.sum_eq_zero fun i _ ↦ hall i
    linarith
  rw [hsq]
  exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩

private lemma sum_mul_re_trace_mul_self_pos {𝕜 X n : Type*} [RCLike 𝕜] [Fintype X] [Fintype n]
    {p : X → ℝ} (hp : p ∈ probSimplex X) {ρ : X → Matrix n n 𝕜}
    (hρ : ∀ x, (ρ x).IsDensityMatrix) :
    0 < ∑ x : X, p x * RCLike.re (ρ x * ρ x).trace := by
  rw [mem_probSimplex_iff] at hp
  obtain ⟨x₀, hx₀⟩ : ∃ x : X, p x ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : ∑ x : X, p x = 0 := Finset.sum_eq_zero fun x _ ↦ hall x
    linarith [hp.2]
  exact Finset.sum_pos'
    (fun x _ ↦ mul_nonneg (hp.1 x) (re_trace_mul_self_pos_of_isDensityMatrix (hρ x)).le)
    ⟨x₀, Finset.mem_univ x₀, mul_pos (lt_of_le_of_ne (hp.1 x₀) (Ne.symm hx₀))
      (re_trace_mul_self_pos_of_isDensityMatrix (hρ x₀))⟩

/-- **Sharp repair 1a for Remark 1**: comparing $H_2(\rho) = -\sum_x p(x) \mathrm{Tr}(\rho_x^2)$
is equivalent to comparing $-\log \sum_x p(x) \mathrm{Tr}(\rho_x^2)$. -/
theorem condQuadraticEntropy_le_iff_neg_log_avg_purity {𝕜 X n : Type*} [RCLike 𝕜]
    [Fintype X] [Fintype n] {p : X → ℝ} (hp : p ∈ probSimplex X)
    {ρ σ : X → Matrix n n 𝕜}
    (hρ : ∀ x, (ρ x).IsDensityMatrix) (hσ : ∀ x, (σ x).IsDensityMatrix) :
    condQuadraticEntropy p ρ ≤ condQuadraticEntropy p σ ↔
      -Real.log (∑ x : X, p x * RCLike.re (ρ x * ρ x).trace) ≤
        -Real.log (∑ x : X, p x * RCLike.re (σ x * σ x).trace) := by
  rw [condQuadraticEntropy_apply, condQuadraticEntropy_apply, neg_le_neg_iff, neg_le_neg_iff,
    Real.log_le_log_iff (sum_mul_re_trace_mul_self_pos hp hσ)
      (sum_mul_re_trace_mul_self_pos hp hρ)]

/-- **Sharp repair 1b for Remark 1 (Jensen lower bound)**:
$-\log \sum_x p(x) \mathrm{Tr}(\rho_x^2) \le \sum_x p(x) S_2(\rho_x)$. -/
theorem neg_log_avg_purity_le_weighted_renyi2 {𝕜 X n : Type*} [RCLike 𝕜]
    [Fintype X] [Fintype n] {p : X → ℝ} (hp : p ∈ probSimplex X)
    (ρ : X → Matrix n n 𝕜) (hρ : ∀ x, (ρ x).IsDensityMatrix) :
    -Real.log (∑ x : X, p x * RCLike.re (ρ x * ρ x).trace) ≤
      ∑ x : X, p x * quadraticRenyiEntropy (ρ x) := by
  rw [mem_probSimplex_iff] at hp
  have hjensen := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (t := Finset.univ) (w := p) (p := fun x : X ↦ RCLike.re (ρ x * ρ x).trace)
    (fun x _ ↦ hp.1 x) hp.2 (fun x _ ↦ re_trace_mul_self_pos_of_isDensityMatrix (hρ x))
  simp only [smul_eq_mul] at hjensen
  simpa only [quadraticRenyiEntropy_apply, mul_neg, Finset.sum_neg_distrib] using neg_le_neg hjensen

/-- **Sharp repair 2a for Remark 1 (point-mass $p = \delta_{x_0}$)**: when $p = \delta_{x_0}$,
comparing $H_2(\rho)$ is equivalent to comparing $\sum_x p(x) S_2(\rho_x)$. -/
theorem condQuadraticEntropy_le_iff_weighted_renyi2_of_single {𝕜 X n : Type*} [RCLike 𝕜]
    [Fintype X] [DecidableEq X] [Fintype n] {p : X → ℝ} {x₀ : X}
    (hp : p = Pi.single x₀ (1 : ℝ)) {ρ σ : X → Matrix n n 𝕜}
    (hρ : (ρ x₀).IsDensityMatrix) (hσ : (σ x₀).IsDensityMatrix) :
    condQuadraticEntropy p ρ ≤ condQuadraticEntropy p σ ↔
      ∑ x : X, p x * quadraticRenyiEntropy (ρ x) ≤
        ∑ x : X, p x * quadraticRenyiEntropy (σ x) := by
  subst hp
  have hsum (f : X → ℝ) :
      (∑ x : X, (Pi.single x₀ (1 : ℝ) : X → ℝ) x * f x) = f x₀ := by
    rw [Finset.sum_eq_single x₀ _ fun hx ↦ (hx (Finset.mem_univ x₀)).elim]
    · simp
    · intro x _ hx; simp [Pi.single_eq_of_ne hx]
  simp only [condQuadraticEntropy_apply, quadraticRenyiEntropy_apply]
  rw [hsum (fun x ↦ RCLike.re (ρ x * ρ x).trace), hsum (fun x ↦ RCLike.re (σ x * σ x).trace),
    hsum (fun x ↦ -Real.log (RCLike.re (ρ x * ρ x).trace)),
    hsum (fun x ↦ -Real.log (RCLike.re (σ x * σ x).trace)),
    neg_le_neg_iff, neg_le_neg_iff, Real.log_le_log_iff
      (re_trace_mul_self_pos_of_isDensityMatrix hσ) (re_trace_mul_self_pos_of_isDensityMatrix hρ)]

/-- **Sharp repair 2b for Remark 1 ($|\mathcal{X}| = 1$)**: whenever `Subsingleton X`,
comparing $H_2(\rho)$ is equivalent to comparing $\sum_{x \in \mathcal{X}} p(x) S_2(\rho_x)$. -/
theorem condQuadraticEntropy_le_iff_weighted_renyi2_of_subsingleton {𝕜 X n : Type*} [RCLike 𝕜]
    [Fintype X] [Subsingleton X] [Fintype n] {p : X → ℝ} (hp : p ∈ probSimplex X)
    {ρ σ : X → Matrix n n 𝕜}
    (hρ : ∀ x, (ρ x).IsDensityMatrix) (hσ : ∀ x, (σ x).IsDensityMatrix) :
    condQuadraticEntropy p ρ ≤ condQuadraticEntropy p σ ↔
      ∑ x : X, p x * quadraticRenyiEntropy (ρ x) ≤
        ∑ x : X, p x * quadraticRenyiEntropy (σ x) := by
  classical
  rw [mem_probSimplex_iff] at hp
  have hne : Nonempty X := by
    by_contra hempty; rw [not_nonempty_iff] at hempty
    have h0 : ∑ x : X, p x = 0 := by simp
    linarith [hp.2]
  obtain ⟨x₀⟩ := hne
  have hp_single : p = Pi.single x₀ (1 : ℝ) := by
    ext x; obtain rfl : x = x₀ := Subsingleton.elim x x₀
    have hsum : ∑ y : X, p y = p x := by
      rw [Finset.sum_eq_single x _ fun h ↦ (h (Finset.mem_univ x)).elim]
      intro y _ hy; exact (hy (Subsingleton.elim y x)).elim
    simp [← hsum, hp.2]
  exact condQuadraticEntropy_le_iff_weighted_renyi2_of_single hp_single (hρ x₀) (hσ x₀)

end QuadraticRenyiComparison

section Witness

/-- **Non-vacuity witness for conditional Max-VNE** (`condMaxVNE_minimax_equilibrium`). -/
theorem exists_nontrivial_condMaxVNE_minimax_equilibrium :
    let ε : ℝ := 1 / 4
    let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let Γ : Set (Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) := cqActionSet (Fin 2) (Fin 2) ℝ ε
    let ρStar : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun _ ↦ (2 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    (0 : ℝ) < ε ∧
      p ∈ probSimplex (Fin 2) ∧
      (∃ ρ₁ ∈ Γ, ∃ ρ₂ ∈ Γ, ρ₁ 0 ≠ ρ₁ 1 ∧ ρ₁ 0 * ρ₂ 0 ≠ ρ₂ 0 * ρ₁ 0) ∧
      Γ ⊆ cqActionSet (Fin 2) (Fin 2) ℝ ε ∧
      Γ.Nonempty ∧
      Convex ℝ Γ ∧
      IsCompact Γ ∧
      IsSaddlePointOn (cqActionSet (Fin 2) (Fin 2) ℝ ε) Γ
        (fun σ ρ ↦ condQuantumLogLoss p ρ σ) ρStar ρStar ∧
      IsMaxCondVonNeumannEntropy p Γ ρStar ∧
      IsMinimaxRobustAction Γ (cqActionSet (Fin 2) (Fin 2) ℝ ε)
        (condQuantumLogLoss p) ρStar ∧
      condVonNeumannEntropy p ρStar = Real.log 2 ∧
      sSup (condVonNeumannEntropy p '' Γ) = Real.log 2 ∧
      gameMinimaxValue Γ (cqActionSet (Fin 2) (Fin 2) ℝ ε)
        (condQuantumLogLoss p) = Real.log 2 ∧
      gameMaximinValue Γ (cqActionSet (Fin 2) (Fin 2) ℝ ε)
        (condQuantumLogLoss p) = Real.log 2 ∧
      condQuantumLogLoss p ρStar ρStar = Real.log 2 ∧
      (cqStateMatrix p ρStar).vonNeumannEntropy = 2 * Real.log 2 := by
  intro ε p Γ ρStar
  have hε : (0 : ℝ) < ε := by norm_num [ε]
  have hp_mem : p ∈ probSimplex (Fin 2) :=
    mem_probSimplex_iff.mpr ⟨fun _ ↦ by norm_num [p], by rw [Fin.sum_univ_two]; norm_num [p]⟩
  let M₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(3 / 4 : ℝ), 1 / 4]
  let M₂ : Matrix (Fin 2) (Fin 2) ℝ := ![![(1 / 2 : ℝ), 1 / 4], ![1 / 4, 1 / 2]]
  let N : Matrix (Fin 2) (Fin 2) ℝ := ![![(1 / 4 : ℝ), 1 / 4], ![1 / 4, 1 / 4]]
  have hM₁_mem : M₁ ∈ epsDensityMatrixSet (Fin 2) ℝ ε := by
    rw [mem_epsDensityMatrixSet_iff, Matrix.isDensityMatrix_iff]
    refine ⟨⟨Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num,
        by simp [M₁, Matrix.trace_diagonal]; norm_num⟩, ?_⟩
    have hsub : M₁ - (ε : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.diagonal ![(1 / 2 : ℝ), 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M₁, ε]; norm_num
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hsub ⊢; rw [hsub]
    exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hN_psd : N.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (by ext i j; fin_cases i <;> fin_cases j <;> rfl) fun x ↦ ?_
    simp only [star_trivial, Fin.sum_univ_two, dotProduct, Matrix.mulVec]; dsimp [N]
    nlinarith [sq_nonneg (x 0 + x 1)]
  have hM₂_sub : M₂ - (ε : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = N := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ε] <;> dsimp [M₂, N] <;> norm_num
  have hM₂_mem : M₂ ∈ epsDensityMatrixSet (Fin 2) ℝ ε := by
    rw [mem_epsDensityMatrixSet_iff, Matrix.isDensityMatrix_iff]
    refine ⟨⟨(show M₂ = (ε : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + N by rw [← hM₂_sub]; abel) ▸
      (Matrix.PosSemidef.one.smul (by norm_num [ε])).add hN_psd,
      by rw [Matrix.trace_fin_two]; norm_num [M₂]⟩, hM₂_sub ▸ hN_psd⟩
  let ρ₁ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![M₁, M₂]
  let ρ₂ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![M₂, M₁]
  have hρ₁_mem : ρ₁ ∈ Γ :=
    mem_cqActionSet_iff.mpr fun x ↦ by fin_cases x <;> [exact hM₁_mem; exact hM₂_mem]
  have hρ₂_mem : ρ₂ ∈ Γ :=
    mem_cqActionSet_iff.mpr fun x ↦ by fin_cases x <;> [exact hM₂_mem; exact hM₁_mem]
  have hne_x : ρ₁ 0 ≠ ρ₁ 1 := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1; simp [ρ₁, M₁, M₂] at h01
  have hcomm : ρ₁ 0 * ρ₂ 0 ≠ ρ₂ 0 * ρ₁ 0 := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h01
    simp [ρ₁, ρ₂, M₁, M₂] at h01; norm_num at h01
  have hρStar_mem : ρStar ∈ Γ := mem_cqActionSet_iff.mpr fun _ ↦ by
    simpa only [Fintype.card_fin, Nat.cast_ofNat] using
      inv_card_smul_one_mem_epsDensityMatrixSet (n := Fin 2) (𝕜 := ℝ) (ε := ε) (by norm_num [ε])
  have hS_star : condVonNeumannEntropy p ρStar = Real.log 2 := by
    rw [condVonNeumannEntropy_apply, Fin.sum_univ_two]
    have hblk : ((2 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).vonNeumannEntropy = Real.log 2 := by
      simpa using (Matrix.vonNeumannEntropy_inv_card_smul_one (m := Fin 2) (𝕜 := ℝ))
    change (1 / 2 : ℝ) * ((2 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).vonNeumannEntropy +
        (1 / 2 : ℝ) * ((2 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).vonNeumannEntropy = Real.log 2
    rw [hblk]; ring
  have hL_star : condQuantumLogLoss p ρStar ρStar = Real.log 2 :=
    (condQuantumLogLoss_self fun x ↦
      (mem_epsDensityMatrixSet_iff.mp (mem_cqActionSet_iff.mp hρStar_mem x)).1.isHermitian).trans
      hS_star
  have hL_block (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M ∈ epsDensityMatrixSet (Fin 2) ℝ ε) :
      quantumLogLoss M ((2 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = Real.log 2 := by
    have hcfc : cfc Real.log ((2 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
        (-Real.log 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [show (2 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) (2 : ℝ)⁻¹ by simp [Algebra.algebraMap_eq_smul_one],
        cfc_algebraMap, Real.log_inv, Algebra.algebraMap_eq_smul_one]
    rw [quantumLogLoss_def, hcfc, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
      (mem_epsDensityMatrixSet_iff.mp hM).1.trace, RCLike.smul_re, RCLike.one_re]; ring
  have hsaddle : IsSaddlePointOn Γ Γ (fun σ ρ ↦ condQuantumLogLoss p ρ σ) ρStar ρStar := by
    intro σ hσ ρ hρ
    have hL_left : condQuantumLogLoss p ρ ρStar = Real.log 2 := by
      rw [condQuantumLogLoss_apply, Fin.sum_univ_two]
      simp only [p, ρStar, hL_block (ρ 0) (mem_cqActionSet_iff.mp hρ 0),
        hL_block (ρ 1) (mem_cqActionSet_iff.mp hρ 1)]; ring
    calc condQuantumLogLoss p ρ ρStar
        = Real.log 2 := hL_left
      _ = condVonNeumannEntropy p ρStar := hS_star.symm
      _ ≤ condQuantumLogLoss p ρStar σ := condVonNeumannEntropy_le_condQuantumLogLoss hp_mem
          (fun x ↦ (mem_epsDensityMatrixSet_iff.mp (mem_cqActionSet_iff.mp hρStar_mem x)).1)
          (fun x ↦ (mem_epsDensityMatrixSet_iff.mp (mem_cqActionSet_iff.mp hσ x)).1)
          (fun x ↦ posDef_of_mem_epsDensityMatrixSet hε (mem_cqActionSet_iff.mp hσ x))
  obtain ⟨heq, _, hrobust, _, _, hV_eq⟩ := linearInState_minimax_of_saddle
    (isCompact_cqActionSet (Fin 2) (Fin 2) ℝ ε) (isCompact_cqActionSet (Fin 2) (Fin 2) ℝ ε)
    (continuousOn_condQuantumLogLoss p hε Γ) hρStar_mem hρStar_mem hsaddle
  have hle_log (ρ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (hρ : ρ ∈ Γ) :
      condVonNeumannEntropy p ρ ≤ Real.log 2 := by
    rw [condVonNeumannEntropy_apply, Fin.sum_univ_two]
    have h0 : (ρ 0).vonNeumannEntropy ≤ Real.log 2 := by
      simpa using (mem_epsDensityMatrixSet_iff.mp
        (mem_cqActionSet_iff.mp hρ 0)).1.vonNeumannEntropy_le_log_card
    have h1 : (ρ 1).vonNeumannEntropy ≤ Real.log 2 := by
      simpa using (mem_epsDensityMatrixSet_iff.mp
        (mem_cqActionSet_iff.mp hρ 1)).1.vonNeumannEntropy_le_log_card
    dsimp [p]; linarith
  have hV_log : gameMinimaxValue Γ Γ (condQuantumLogLoss p) = Real.log 2 := hV_eq.trans hL_star
  have hsSup_log : sSup (condVonNeumannEntropy p '' Γ) = Real.log 2 := le_antisymm
    (csSup_le ⟨Real.log 2, ρStar, hρStar_mem, hS_star⟩
      (by rintro _ ⟨ρ, hρ, rfl⟩; exact hle_log ρ hρ))
    (le_csSup ⟨Real.log 2, by rintro _ ⟨ρ, hρ, rfl⟩; exact hle_log ρ hρ⟩
      ⟨ρStar, hρStar_mem, hS_star⟩)
  have hcq_ent : (cqStateMatrix p ρStar).vonNeumannEntropy = 2 * Real.log 2 := by
    rw [vonNeumannEntropy_cqStateMatrix hp_mem fun x ↦
      (mem_epsDensityMatrixSet_iff.mp (mem_cqActionSet_iff.mp hρStar_mem x)).1]
    have hsh : shannonEntropy p = Real.log 2 := by
      rw [shannonEntropy_apply, Fin.sum_univ_two]; simp only [p, one_div, Real.log_inv]; ring
    rw [hsh, hS_star]; ring
  refine ⟨hε, hp_mem, ⟨ρ₁, hρ₁_mem, ρ₂, hρ₂_mem, hne_x, hcomm⟩, Set.Subset.rfl, ⟨ρ₁, hρ₁_mem⟩,
    convex_cqActionSet (Fin 2) (Fin 2) ℝ ε, isCompact_cqActionSet (Fin 2) (Fin 2) ℝ ε, hsaddle,
    isMaxCondVonNeumannEntropy_iff.mpr ⟨hρStar_mem,
      fun ρ hρ ↦ (hle_log ρ hρ).trans hS_star.symm.le⟩,
    hrobust, hS_star, hsSup_log, hV_log, heq.symm.trans hV_log, hL_star, hcq_ent⟩

end Witness

end Papers.arxiv_2602_02117
