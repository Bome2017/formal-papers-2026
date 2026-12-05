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

/-!
# Kernel Mixture Selection and Kernel Matrix Completion via Max-VNE

Formalization of Section 5 (`5-theory.tex:1-136`) of Wu and Farnia (`arXiv:2602.02117v1`):

1. **Selecting a Kernel Mixture via Max-VNE** (`5-theory.tex:12-90`, ):
   weighted concatenated embedding `concatEmbedding`, induced
   mixture kernel `inner_concatEmbedding`, norm preservation
   `norm_concatEmbedding_eq_one`, mixture Gram/density matrices `mixtureGramMatrix` /
   `mixtureDensityMatrix`, ambiguity set
   `kernelMixtureSet` ($\Gamma_{\mathrm{mix}}$, ), Max-VNE existence
   (`exists_maxVNE_kernelMixture`, ), and minimax equilibrium
   (`maxVNE_kernelMixture_minimax`).
2. **Kernel Matrix and Covariance Completion via Max-VNE** (`5-theory.tex:93-136`,
   ): observation-consistent set `kernelCompletionSet` ($\Gamma_\Omega$,
   ), convexity, compactness, symmetric trace-constraint equivalence
   `entry_eq_trace_symmBasis`, Max-VNE existence (`exists_maxVNE_kernelCompletion`,
   ), and minimax equilibrium (`maxVNE_kernelCompletion_minimax`).
3. **Non-vacuity witnesses** (`exists_nontrivial_kernelMixture_minimax`,
   `exists_nontrivial_kernelCompletion_minimax`).
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Matrix Real

namespace Papers.arxiv_2602_02117

/-! ### Section 5.1: Selecting a Kernel Mixture via Max-VNE -/

section KernelMixture

/-- Weighted concatenated feature embedding
$\phi_\alpha(x) := [\sqrt{\alpha_1}\phi_1(x), \dots, \sqrt{\alpha_M}\phi_M(x)]$
(`5-theory.tex`, ). -/
def concatEmbedding {X M : Type*} {d : M → Type*}
    (α : M → ℝ) (φ : ∀ i : M, X → EuclideanSpace ℝ (d i)) (x : X) :
    EuclideanSpace ℝ (Σ i : M, d i) :=
  WithLp.toLp 2 (fun p : Σ i : M, d i ↦ Real.sqrt (α p.1) * (φ p.1 x).ofLp p.2)

theorem concatEmbedding_def {X M : Type*} {d : M → Type*}
    (α : M → ℝ) (φ : ∀ i : M, X → EuclideanSpace ℝ (d i)) (x : X) :
    concatEmbedding α φ x =
      WithLp.toLp 2 (fun p : Σ i : M, d i ↦ Real.sqrt (α p.1) * (φ p.1 x).ofLp p.2) := by rfl

@[simp]
theorem concatEmbedding_apply {X M : Type*} {d : M → Type*}
    (α : M → ℝ) (φ : ∀ i : M, X → EuclideanSpace ℝ (d i)) (x : X) (p : Σ i : M, d i) :
    (concatEmbedding α φ x).ofLp p = Real.sqrt (α p.1) * (φ p.1 x).ofLp p.2 := by rfl

/-- For $\alpha_i \ge 0$, the concatenated embedding induces the convex combination kernel
$k_\alpha(x, x') = \sum_{i=1}^M \alpha_i k_i(x, x')$ (`5-theory.tex`, ).
-/
theorem inner_concatEmbedding {X M : Type*} [Fintype M] {d : M → Type*} [∀ i, Fintype (d i)]
    {α : M → ℝ} (hα : ∀ i, 0 ≤ α i) (φ : ∀ i : M, X → EuclideanSpace ℝ (d i)) (x x' : X) :
    featureKernel (concatEmbedding α φ) x x' = ∑ i : M, α i * featureKernel (φ i) x x' := by
  simp only [featureKernel_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, concatEmbedding_apply]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc (Real.sqrt (α i) * (φ i x').ofLp j) * (Real.sqrt (α i) * (φ i x).ofLp j)
      = (Real.sqrt (α i) * Real.sqrt (α i)) * ((φ i x').ofLp j * (φ i x).ofLp j) := by ring
    _ = α i * ((φ i x').ofLp j * (φ i x).ofLp j) := by rw [Real.mul_self_sqrt (hα i)]

/-- For $\alpha \in \Delta_M$ and normalized base embeddings $\|\phi_i(x)\|_2 = 1$,
$\|\phi_\alpha(x)\|_2 = 1$ (`5-theory.tex:46`). -/
theorem norm_concatEmbedding_eq_one {X M : Type*} [Fintype M] {d : M → Type*} [∀ i, Fintype (d i)]
    {α : M → ℝ} (hα : α ∈ probSimplex M) {φ : ∀ i : M, X → EuclideanSpace ℝ (d i)}
    (hφ : ∀ i x, ‖φ i x‖ = 1) (x : X) :
    ‖concatEmbedding α φ x‖ = 1 := by
  have hα' := mem_probSimplex_iff.mp hα
  have hsq : ‖concatEmbedding α φ x‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, ← featureKernel_apply, inner_concatEmbedding hα'.1 φ x x]
    simp only [featureKernel_apply, real_inner_self_eq_norm_sq, hφ, one_pow, mul_one, hα'.2]
  nlinarith [norm_nonneg (concatEmbedding α φ x)]

/-- For $\alpha \in \Delta_M$ and normalized base embeddings, $k_\alpha$ is normalized
(`5-theory.tex:46-54`). -/
theorem isNormalizedKernel_concatEmbedding {X M : Type*} [Fintype M] {d : M → Type*}
    [∀ i, Fintype (d i)] {α : M → ℝ} (hα : α ∈ probSimplex M)
    {φ : ∀ i : M, X → EuclideanSpace ℝ (d i)} (hφ : ∀ i x, ‖φ i x‖ = 1) :
    IsNormalizedKernel (featureKernel (concatEmbedding α φ)) :=
  (isNormalizedKernel_featureKernel_iff (concatEmbedding α φ)).mpr
    (norm_concatEmbedding_eq_one hα hφ)

/-- Empirical mixture Gram matrix $K(\alpha) := \sum_{i=1}^M \alpha_i K_i$
(`5-theory.tex`, ). -/
def mixtureGramMatrix {M n : Type*} [Fintype M] (K : M → Matrix n n ℝ) (α : M → ℝ) :
    Matrix n n ℝ :=
  ∑ i : M, α i • K i

theorem mixtureGramMatrix_def {M n : Type*} [Fintype M] (K : M → Matrix n n ℝ) (α : M → ℝ) :
    mixtureGramMatrix K α = ∑ i : M, α i • K i := by rfl

@[simp]
theorem mixtureGramMatrix_apply {M n : Type*} [Fintype M] (K : M → Matrix n n ℝ) (α : M → ℝ)
    (j k : n) :
    mixtureGramMatrix K α j k = ∑ i : M, α i * K i j k := by
  simp only [mixtureGramMatrix_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- Trace-normalized mixture density matrix $\rho(\alpha) := \frac{1}{n} K(\alpha)$
(`5-theory.tex`, ). -/
def mixtureDensityMatrix {M n : Type*} [Fintype M] [Fintype n] (K : M → Matrix n n ℝ)
    (α : M → ℝ) : Matrix n n ℝ :=
  (Fintype.card n : ℝ)⁻¹ • mixtureGramMatrix K α

theorem mixtureDensityMatrix_def {M n : Type*} [Fintype M] [Fintype n] (K : M → Matrix n n ℝ)
    (α : M → ℝ) :
    mixtureDensityMatrix K α = (Fintype.card n : ℝ)⁻¹ • mixtureGramMatrix K α := by rfl

@[simp]
theorem mixtureDensityMatrix_apply {M n : Type*} [Fintype M] [Fintype n] (K : M → Matrix n n ℝ)
    (α : M → ℝ) (j k : n) :
    mixtureDensityMatrix K α j k = (Fintype.card n : ℝ)⁻¹ * ∑ i : M, α i * K i j k := by
  simp [mixtureDensityMatrix_def]

/-- Mixture ambiguity set $\Gamma_{\mathrm{mix}} := \{\rho(\alpha) : \alpha \in \mathcal{A}\}$
(`5-theory.tex`, ). -/
def kernelMixtureSet {M n : Type*} [Fintype M] [Fintype n] (K : M → Matrix n n ℝ)
    (A : Set (M → ℝ)) : Set (Matrix n n ℝ) :=
  mixtureDensityMatrix K '' A

theorem kernelMixtureSet_def {M n : Type*} [Fintype M] [Fintype n] (K : M → Matrix n n ℝ)
    (A : Set (M → ℝ)) :
    kernelMixtureSet K A = mixtureDensityMatrix K '' A := by rfl

@[simp]
theorem mem_kernelMixtureSet_iff {M n : Type*} [Fintype M] [Fintype n] {K : M → Matrix n n ℝ}
    {A : Set (M → ℝ)} {ρ : Matrix n n ℝ} :
    ρ ∈ kernelMixtureSet K A ↔ ∃ α ∈ A, mixtureDensityMatrix K α = ρ := by rfl

/-- The empirical Gram matrix of `concatEmbedding α φ` equals the mixture of base Gram matrices.
-/
theorem mixtureGramMatrix_featureKernel_eq {X M n : Type*} [Fintype M] {d : M → Type*}
    [∀ i, Fintype (d i)] {α : M → ℝ} (hα : ∀ i, 0 ≤ α i)
    (φ : ∀ i : M, X → EuclideanSpace ℝ (d i)) (x : n → X) :
    kernelGramMatrix (featureKernel (concatEmbedding α φ)) x =
      mixtureGramMatrix (fun i ↦ kernelGramMatrix (featureKernel (φ i)) x) α := by
  ext j k
  simp only [kernelGramMatrix_apply, mixtureGramMatrix_apply]
  exact inner_concatEmbedding hα φ (x j) (x k)

/-- If each $K_i$ has trace $n$ and $\alpha \in \Delta_M$, then $\mathrm{Tr}(K(\alpha)) = n$
(`5-theory.tex:66`). -/
theorem trace_mixtureGramMatrix {M n : Type*} [Fintype M] [Fintype n] {K : M → Matrix n n ℝ}
    (hK_tr : ∀ i, (K i).trace = Fintype.card n) {α : M → ℝ} (hα : α ∈ probSimplex M) :
    (mixtureGramMatrix K α).trace = Fintype.card n := by
  have hα' := mem_probSimplex_iff.mp hα
  rw [mixtureGramMatrix_def, Matrix.trace_sum]
  simp only [Matrix.trace_smul, smul_eq_mul, hK_tr, ← Finset.sum_mul, hα'.2, one_mul]

/-- If each $K_i \succeq 0$ and $\alpha_i \ge 0$, then $K(\alpha) \succeq 0$. -/
theorem posSemidef_mixtureGramMatrix {M n : Type*} [Fintype M] {K : M → Matrix n n ℝ}
    (hK_psd : ∀ i, (K i).PosSemidef) {α : M → ℝ} (hα : ∀ i, 0 ≤ α i) :
    (mixtureGramMatrix K α).PosSemidef := by
  rw [mixtureGramMatrix_def]
  exact Finset.sum_induction (fun i ↦ α i • K i) (fun A ↦ A.PosSemidef)
    (fun _ _ hA hB ↦ hA.add hB) Matrix.PosSemidef.zero fun i _ ↦ (hK_psd i).smul (hα i)

/-- For $\alpha \in \Delta_M$ and $K_i \succeq 0$ with $\mathrm{Tr}(K_i) = n$,
$\rho(\alpha) = \frac{1}{n} K(\alpha)$ is a density matrix (`5-theory.tex:66-73`). -/
theorem isDensityMatrix_mixtureDensityMatrix {M n : Type*} [Fintype M] [Fintype n] [Nonempty n]
    {K : M → Matrix n n ℝ} (hK_psd : ∀ i, (K i).PosSemidef)
    (hK_tr : ∀ i, (K i).trace = Fintype.card n) {α : M → ℝ} (hα : α ∈ probSimplex M) :
    (mixtureDensityMatrix K α).IsDensityMatrix := by
  have hα' := mem_probSimplex_iff.mp hα
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨(posSemidef_mixtureGramMatrix hK_psd hα'.1).smul
    (inv_nonneg.mpr (Nat.cast_nonneg _)), ?_⟩
  rw [mixtureDensityMatrix_def, Matrix.trace_smul, smul_eq_mul, trace_mixtureGramMatrix hK_tr hα,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- When $\mathcal{A} \subseteq \Delta_M$ and each $K_i \succeq 0$ has trace $n$,
$\Gamma_{\mathrm{mix}} \subseteq \mathcal{D}_n$ (`5-theory.tex:73-79`). -/
theorem kernelMixtureSet_subset_densityMatrixSet {M n : Type*} [Fintype M] [Fintype n] [Nonempty n]
    {K : M → Matrix n n ℝ} (hK_psd : ∀ i, (K i).PosSemidef)
    (hK_tr : ∀ i, (K i).trace = Fintype.card n) {A : Set (M → ℝ)} (hA_sub : A ⊆ probSimplex M) :
    kernelMixtureSet K A ⊆ densityMatrixSet n ℝ := by
  rintro _ ⟨α, hα, rfl⟩
  exact mem_densityMatrixSet_iff.mpr
    (isDensityMatrix_mixtureDensityMatrix hK_psd hK_tr (hA_sub hα))

/-- The map $\alpha \mapsto \rho(\alpha)$ is continuous. -/
theorem continuous_mixtureDensityMatrix {M n : Type*} [Fintype M] [Fintype n]
    (K : M → Matrix n n ℝ) :
    Continuous (mixtureDensityMatrix K) := by
  refine continuous_pi fun j ↦ continuous_pi fun k ↦ ?_
  simp only [mixtureDensityMatrix_apply]
  fun_prop

/-- If $\mathcal{A}$ is convex, then $\Gamma_{\mathrm{mix}}$ is convex (`5-theory.tex:65, 74-79`).
-/
theorem convex_kernelMixtureSet {M n : Type*} [Fintype M] [Fintype n] (K : M → Matrix n n ℝ)
    {A : Set (M → ℝ)} (hA : Convex ℝ A) :
    Convex ℝ (kernelMixtureSet K A) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ a b ha hb hab
  rcases hρ₁ with ⟨α₁, hα₁, rfl⟩
  rcases hρ₂ with ⟨α₂, hα₂, rfl⟩
  refine ⟨a • α₁ + b • α₂, hA hα₁ hα₂ ha hb hab, ?_⟩
  simp only [mixtureDensityMatrix_def, mixtureGramMatrix_def, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, smul_add]
  rw [smul_comm a, smul_comm b]

/-- If $\mathcal{A}$ is compact, then $\Gamma_{\mathrm{mix}}$ is compact. -/
theorem isCompact_kernelMixtureSet {M n : Type*} [Fintype M] [Fintype n] (K : M → Matrix n n ℝ)
    {A : Set (M → ℝ)} (hA : IsCompact A) :
    IsCompact (kernelMixtureSet K A) :=
  hA.image (continuous_mixtureDensityMatrix K)

/-- If $\mathcal{A} \subseteq \Delta_M$ and $\frac{1}{n} K_i \in \mathcal{D}_{n,\varepsilon}$ for
all $i$, then $\Gamma_{\mathrm{mix}} \subseteq \mathcal{D}_{n,\varepsilon}$. -/
theorem kernelMixtureSet_subset_epsDensityMatrixSet {M n : Type*} [Fintype M] [Fintype n]
    [DecidableEq n] {K : M → Matrix n n ℝ} {ε : ℝ}
    (hK_eps : ∀ i, (Fintype.card n : ℝ)⁻¹ • K i ∈ epsDensityMatrixSet n ℝ ε)
    {A : Set (M → ℝ)} (hA_sub : A ⊆ probSimplex M) :
    kernelMixtureSet K A ⊆ epsDensityMatrixSet n ℝ ε := by
  rintro _ ⟨α, hα, rfl⟩
  have hα' := mem_probSimplex_iff.mp (hA_sub hα)
  have hsplit : mixtureDensityMatrix K α =
      ∑ i : M, α i • ((Fintype.card n : ℝ)⁻¹ • K i) := by
    rw [mixtureDensityMatrix_def, mixtureGramMatrix_def, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _
  rw [hsplit]
  exact (convex_epsDensityMatrixSet ε).sum_mem (fun i _ ↦ hα'.1 i) hα'.2 (fun i _ ↦ hK_eps i)

/-- **Existence of a Max-VNE kernel mixture** (`5-theory.tex`, ):
for nonempty compact $\mathcal{A} \subseteq \Delta_M$ and $K_i \succeq 0$ with
$\mathrm{Tr}(K_i) = n$, there exists $\alpha^\star \in \mathcal{A}$ maximizing
$\alpha \mapsto S(\rho(\alpha))$ over $\mathcal{A}$. -/
theorem exists_maxVNE_kernelMixture {M n : Type*} [Fintype M] [Fintype n] [Nonempty n]
    [DecidableEq n] {K : M → Matrix n n ℝ} (hK_psd : ∀ i, (K i).PosSemidef)
    (hK_tr : ∀ i, (K i).trace = Fintype.card n) {A : Set (M → ℝ)} (hA_sub : A ⊆ probSimplex M)
    (hA_ne : A.Nonempty) (hA_comp : IsCompact A) :
    ∃ αStar ∈ A,
      (∀ α ∈ A, (mixtureDensityMatrix K α).vonNeumannEntropy ≤
        (mixtureDensityMatrix K αStar).vonNeumannEntropy) ∧
      IsMaxVonNeumannEntropy (kernelMixtureSet K A) (mixtureDensityMatrix K αStar) := by
  have hcont : ContinuousOn (fun α ↦ (mixtureDensityMatrix K α).vonNeumannEntropy) A :=
    continuousOn_vonNeumannEntropy.comp (continuous_mixtureDensityMatrix K).continuousOn
      fun α hα ↦ (isDensityMatrix_mixtureDensityMatrix hK_psd hK_tr (hA_sub hα)).isHermitian
  obtain ⟨αStar, hαStar, hmax⟩ := hA_comp.exists_isMaxOn hA_ne hcont
  refine ⟨αStar, hαStar, fun α hα ↦ hmax hα, isMaxVonNeumannEntropy_iff.mpr ⟨⟨αStar, hαStar, rfl⟩,
    ?_⟩⟩
  rintro _ ⟨α, hα, rfl⟩
  exact hmax hα

/-- **Minimax equilibrium for Max-VNE kernel mixture selection** (`5-theory.tex:80-90`,
Corollary 1 ): for $\varepsilon > 0$ and nonempty, convex, compact
$\mathcal{A} \subseteq \Delta_M$ with $\Gamma_{\mathrm{mix}} \subseteq \mathcal{D}_{n,\varepsilon}$,
there exist $\alpha^\star \in \mathcal{A}$ and $\sigma^\star \in \mathcal{D}_{n,\varepsilon}$
forming a saddle point of $L_{\log}$ on $\Gamma_{\mathrm{mix}} \times \mathcal{D}_{n,\varepsilon}$
where $\alpha^\star$ maximizes $S(\rho(\alpha))$ and $\sigma^\star$ is minimax-robust. -/
theorem maxVNE_kernelMixture_minimax {M n : Type*} [Fintype M] [Fintype n] [DecidableEq n]
    {ε : ℝ} (hε : 0 < ε) {K : M → Matrix n n ℝ} {A : Set (M → ℝ)}
    (hA_ne : A.Nonempty) (hA_conv : Convex ℝ A)
    (hA_comp : IsCompact A) (hΓ_sub : kernelMixtureSet K A ⊆ epsDensityMatrixSet n ℝ ε) :
    gameMinimaxValue (kernelMixtureSet K A) (epsDensityMatrixSet n ℝ ε) quantumLogLoss =
        gameMaximinValue (kernelMixtureSet K A) (epsDensityMatrixSet n ℝ ε) quantumLogLoss ∧
      ∃ αStar ∈ A, ∃ σStar ∈ epsDensityMatrixSet n ℝ ε,
        IsSaddlePointOn (epsDensityMatrixSet n ℝ ε) (kernelMixtureSet K A)
          (fun σ ρ ↦ quantumLogLoss ρ σ) σStar (mixtureDensityMatrix K αStar) ∧
        (∀ α ∈ A, (mixtureDensityMatrix K α).vonNeumannEntropy ≤
          (mixtureDensityMatrix K αStar).vonNeumannEntropy) ∧
        IsMaxVonNeumannEntropy (kernelMixtureSet K A) (mixtureDensityMatrix K αStar) ∧
        IsMinimaxRobustAction (kernelMixtureSet K A) (epsDensityMatrixSet n ℝ ε)
          quantumLogLoss σStar ∧
        (mixtureDensityMatrix K αStar).vonNeumannEntropy =
          sSup (Matrix.vonNeumannEntropy '' kernelMixtureSet K A) ∧
        sSup (Matrix.vonNeumannEntropy '' kernelMixtureSet K A) =
          gameMinimaxValue (kernelMixtureSet K A) (epsDensityMatrixSet n ℝ ε) quantumLogLoss ∧
        gameMinimaxValue (kernelMixtureSet K A) (epsDensityMatrixSet n ℝ ε) quantumLogLoss =
          quantumLogLoss (mixtureDensityMatrix K αStar) σStar := by
  obtain ⟨heq, _, ⟨αStar, hαStar, rfl⟩, σStar, hσStar, hsaddle, hmax_vne, hrobust, hS_eq,
      hsSup_eq, hV_eq⟩ :=
    maxVNE_minimax_equilibrium hε hΓ_sub (hA_ne.image _)
      (convex_kernelMixtureSet K hA_conv) (isCompact_kernelMixtureSet K hA_comp)
  exact ⟨heq, αStar, hαStar, σStar, hσStar, hsaddle,
    fun α hα ↦ (isMaxVonNeumannEntropy_iff.mp hmax_vne).2 _ ⟨α, hα, rfl⟩,
    hmax_vne, hrobust, hS_eq, hsSup_eq, hV_eq⟩

end KernelMixture

/-! ### Section 5.2: Kernel Matrix and Covariance Completion via Max-VNE -/

section KernelCompletion

/-- Observation-consistent density matrix ambiguity set
$\Gamma_\Omega := \{\rho \in \mathcal{D}_n : \rho_{ij} = \frac{1}{n} K_{ij} \text{ for all }
(i,j) \in \Omega\}$ (`5-theory.tex`, ). -/
def kernelCompletionSet {n : Type*} [Fintype n] (K : Matrix n n ℝ) (Ω : Set (n × n)) :
    Set (Matrix n n ℝ) :=
  {ρ ∈ densityMatrixSet n ℝ | ∀ p ∈ Ω, ρ p.1 p.2 = (Fintype.card n : ℝ)⁻¹ * K p.1 p.2}

theorem kernelCompletionSet_def {n : Type*} [Fintype n] (K : Matrix n n ℝ) (Ω : Set (n × n)) :
    kernelCompletionSet K Ω =
      {ρ ∈ densityMatrixSet n ℝ | ∀ p ∈ Ω, ρ p.1 p.2 = (Fintype.card n : ℝ)⁻¹ * K p.1 p.2} := by
  rfl

@[simp]
theorem mem_kernelCompletionSet_iff {n : Type*} [Fintype n] {K : Matrix n n ℝ} {Ω : Set (n × n)}
    {ρ : Matrix n n ℝ} :
    ρ ∈ kernelCompletionSet K Ω ↔
      ρ.IsDensityMatrix ∧ ∀ p ∈ Ω, ρ p.1 p.2 = (Fintype.card n : ℝ)⁻¹ * K p.1 p.2 := by
  rw [kernelCompletionSet_def, Set.mem_sep_iff, mem_densityMatrixSet_iff]

theorem kernelCompletionSet_subset_densityMatrixSet {n : Type*} [Fintype n] (K : Matrix n n ℝ)
    (Ω : Set (n × n)) :
    kernelCompletionSet K Ω ⊆ densityMatrixSet n ℝ :=
  fun _ h ↦ mem_densityMatrixSet_iff.mpr (mem_kernelCompletionSet_iff.mp h).1

/-- For $K \succeq 0$ with $\mathrm{Tr}(K) = n$ on nonempty $n$, $\frac{1}{n} K \in \Gamma_\Omega$
(`5-theory.tex:102-123`). -/
theorem inv_card_smul_mem_kernelCompletionSet {n : Type*} [Fintype n] [Nonempty n]
    {K : Matrix n n ℝ} (hK_psd : K.PosSemidef) (hK_tr : K.trace = Fintype.card n)
    (Ω : Set (n × n)) :
    (Fintype.card n : ℝ)⁻¹ • K ∈ kernelCompletionSet K Ω := by
  rw [mem_kernelCompletionSet_iff, Matrix.isDensityMatrix_iff]
  refine ⟨⟨hK_psd.smul (inv_nonneg.mpr (Nat.cast_nonneg _)), ?_⟩, fun p _ ↦ by simp [smul_eq_mul]⟩
  rw [Matrix.trace_smul, smul_eq_mul, hK_tr,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

theorem nonempty_kernelCompletionSet {n : Type*} [Fintype n] [Nonempty n]
    {K : Matrix n n ℝ} (hK_psd : K.PosSemidef) (hK_tr : K.trace = Fintype.card n)
    (Ω : Set (n × n)) :
    (kernelCompletionSet K Ω).Nonempty :=
  ⟨_, inv_card_smul_mem_kernelCompletionSet hK_psd hK_tr Ω⟩

/-- The observation-consistent set $\Gamma_\Omega$ is convex (`5-theory.tex:124`). -/
theorem convex_kernelCompletionSet {n : Type*} [Fintype n] (K : Matrix n n ℝ)
    (Ω : Set (n × n)) :
    Convex ℝ (kernelCompletionSet K Ω) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ a b ha hb hab
  rw [mem_kernelCompletionSet_iff] at hρ₁ hρ₂ ⊢
  refine ⟨mem_densityMatrixSet_iff.mp
    (convex_densityMatrixSet (mem_densityMatrixSet_iff.mpr hρ₁.1)
      (mem_densityMatrixSet_iff.mpr hρ₂.1) ha hb hab), fun p hp ↦ ?_⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hρ₁.2 p hp, hρ₂.2 p hp]
  calc a * ((Fintype.card n : ℝ)⁻¹ * K p.1 p.2) + b * ((Fintype.card n : ℝ)⁻¹ * K p.1 p.2)
      = (a + b) * ((Fintype.card n : ℝ)⁻¹ * K p.1 p.2) := by ring
    _ = (Fintype.card n : ℝ)⁻¹ * K p.1 p.2 := by rw [hab, one_mul]

/-- The observation-consistent set $\Gamma_\Omega$ is compact (`5-theory.tex:124`). -/
theorem isCompact_kernelCompletionSet {n : Type*} [Fintype n] (K : Matrix n n ℝ)
    (Ω : Set (n × n)) :
    IsCompact (kernelCompletionSet K Ω) := by
  have hclosed : IsClosed (kernelCompletionSet K Ω) := by
    have heq : kernelCompletionSet K Ω = densityMatrixSet n ℝ ∩
        ⋂ p ∈ Ω, {ρ : Matrix n n ℝ | ρ p.1 p.2 = (Fintype.card n : ℝ)⁻¹ * K p.1 p.2} := by
      ext ρ
      simp only [mem_kernelCompletionSet_iff, Set.mem_inter_iff, mem_densityMatrixSet_iff,
        Set.mem_iInter, Set.mem_ofPred_eq]
    rw [heq]
    exact isCompact_densityMatrixSet.isClosed.inter (isClosed_biInter fun p _ ↦
      isClosed_eq ((continuous_apply p.2).comp (continuous_apply p.1)) continuous_const)
  exact isCompact_densityMatrixSet.of_isClosed_subset hclosed
    (kernelCompletionSet_subset_densityMatrixSet K Ω)

/-- Symmetric elementary matrix $E_{ij} := \frac{1}{2}(e_i e_j^\top + e_j e_i^\top)$
representing the entrywise constraint $\rho_{ij} = \mathrm{Tr}(\rho E_{ij})$ (`5-theory.tex:112`).
-/
def symmBasisMatrix {n : Type*} [DecidableEq n] (i j : n) : Matrix n n ℝ :=
  (1 / 2 : ℝ) • (Matrix.single i j 1 + Matrix.single j i 1)

theorem symmBasisMatrix_def {n : Type*} [DecidableEq n] (i j : n) :
    symmBasisMatrix i j = (1 / 2 : ℝ) • (Matrix.single i j 1 + Matrix.single j i 1) := by rfl

@[simp]
theorem symmBasisMatrix_apply {n : Type*} [DecidableEq n] (i j a b : n) :
    symmBasisMatrix i j a b =
      (1 / 2 : ℝ) * (Matrix.single i j (1 : ℝ) a b + Matrix.single j i (1 : ℝ) a b) := by rfl

theorem isSymm_symmBasisMatrix {n : Type*} [DecidableEq n] (i j : n) :
    (symmBasisMatrix i j).IsSymm := by
  rw [symmBasisMatrix_def, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_add,
    Matrix.transpose_single, Matrix.transpose_single, add_comm]

private theorem trace_mul_single_one {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℝ) (a b : n) :
    (ρ * Matrix.single a b (1 : ℝ)).trace = ρ b a := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single a]
    · simp
    · intro k _ hka; simp [hka.symm]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · intro l _ hlb
    exact Finset.sum_eq_zero fun k _ ↦ by simp [hlb.symm]
  · intro hb; exact absurd (Finset.mem_univ b) hb

/-- For symmetric $\rho$, $\mathrm{Tr}(\rho E_{ij}) = \rho_{ij}$. -/
theorem trace_mul_symmBasisMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℝ} (hρ : ρ.IsSymm) (i j : n) :
    (ρ * symmBasisMatrix i j).trace = ρ i j := by
  rw [symmBasisMatrix_def, Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul,
    Matrix.trace_add, trace_mul_single_one, trace_mul_single_one, smul_eq_mul, hρ.apply i j]
  ring

/-- **Linear-constraint formulation** (`5-theory.tex:112`): for symmetric $\rho$,
$\rho_{ij} = c \iff \mathrm{Tr}(\rho E_{ij}) = c$. -/
theorem entry_eq_trace_symmBasis {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℝ} (hρ : ρ.IsSymm) (i j : n) (c : ℝ) :
    ρ i j = c ↔ (ρ * symmBasisMatrix i j).trace = c := by
  rw [trace_mul_symmBasisMatrix hρ]

/-- **Existence of a Max-VNE kernel completion** (`5-theory.tex`, ):
whenever $\Gamma_\Omega$ is nonempty, there exists $\rho^\star$ maximizing $S(\rho)$ over
$\Gamma_\Omega$. -/
theorem exists_maxVNE_kernelCompletion {n : Type*} [Fintype n] [DecidableEq n]
    {K : Matrix n n ℝ} {Ω : Set (n × n)} (hne : (kernelCompletionSet K Ω).Nonempty) :
    ∃ ρStar, IsMaxVonNeumannEntropy (kernelCompletionSet K Ω) ρStar := by
  have hcont : ContinuousOn Matrix.vonNeumannEntropy (kernelCompletionSet K Ω) :=
    continuousOn_vonNeumannEntropy.mono fun ρ hρ ↦ (mem_kernelCompletionSet_iff.mp hρ).1.isHermitian
  obtain ⟨ρStar, hρStar, hmax⟩ := (isCompact_kernelCompletionSet K Ω).exists_isMaxOn hne hcont
  exact ⟨ρStar, isMaxVonNeumannEntropy_iff.mpr ⟨hρStar, fun ρ hρ ↦ hmax hρ⟩⟩

/-- If $\frac{1}{n} K \in \mathcal{D}_{n,\varepsilon}$, then
$\Gamma_\Omega \cap \mathcal{D}_{n,\varepsilon}$ is nonempty. -/
theorem nonempty_kernelCompletionSet_inter_eps {n : Type*} [Fintype n] [DecidableEq n]
    {ε : ℝ} {K : Matrix n n ℝ}
    (hK_eps : (Fintype.card n : ℝ)⁻¹ • K ∈ epsDensityMatrixSet n ℝ ε) (Ω : Set (n × n)) :
    (kernelCompletionSet K Ω ∩ epsDensityMatrixSet n ℝ ε).Nonempty :=
  ⟨(Fintype.card n : ℝ)⁻¹ • K,
    ⟨mem_kernelCompletionSet_iff.mpr
      ⟨(mem_epsDensityMatrixSet_iff.mp hK_eps).1, fun p _ ↦ by simp [smul_eq_mul]⟩, hK_eps⟩⟩

/-- **Minimax equilibrium for Max-VNE kernel completion** (`5-theory.tex:124-135`, Corollary 1
): for $\varepsilon > 0$, on $\Gamma := \Gamma_\Omega \cap
\mathcal{D}_{n,\varepsilon}$ (whenever nonempty), there exist a Max-VNE completion
$\rho^\star \in \Gamma$ and minimax-robust $\sigma^\star \in \mathcal{D}_{n,\varepsilon}$ forming
a saddle point of $L_{\log}$ on $\Gamma \times \mathcal{D}_{n,\varepsilon}$. -/
theorem maxVNE_kernelCompletion_minimax {n : Type*} [Fintype n] [DecidableEq n]
    {ε : ℝ} (hε : 0 < ε) (K : Matrix n n ℝ) (Ω : Set (n × n))
    (hΓ_ne : (kernelCompletionSet K Ω ∩ epsDensityMatrixSet n ℝ ε).Nonempty) :
    let Γ := kernelCompletionSet K Ω ∩ epsDensityMatrixSet n ℝ ε
    gameMinimaxValue Γ (epsDensityMatrixSet n ℝ ε) quantumLogLoss =
        gameMaximinValue Γ (epsDensityMatrixSet n ℝ ε) quantumLogLoss ∧
      ∃ ρStar ∈ Γ, ∃ σStar ∈ epsDensityMatrixSet n ℝ ε,
        IsSaddlePointOn (epsDensityMatrixSet n ℝ ε) Γ
          (fun σ ρ ↦ quantumLogLoss ρ σ) σStar ρStar ∧
        IsMaxVonNeumannEntropy Γ ρStar ∧
        IsMinimaxRobustAction Γ (epsDensityMatrixSet n ℝ ε) quantumLogLoss σStar ∧
        ρStar.vonNeumannEntropy = sSup (Matrix.vonNeumannEntropy '' Γ) ∧
        sSup (Matrix.vonNeumannEntropy '' Γ) =
          gameMinimaxValue Γ (epsDensityMatrixSet n ℝ ε) quantumLogLoss ∧
        gameMinimaxValue Γ (epsDensityMatrixSet n ℝ ε) quantumLogLoss =
          quantumLogLoss ρStar σStar :=
  maxVNE_minimax_equilibrium hε Set.inter_subset_right hΓ_ne
    ((convex_kernelCompletionSet K Ω).inter (convex_epsDensityMatrixSet ε))
    ((isCompact_kernelCompletionSet K Ω).inter (isCompact_epsDensityMatrixSet ε))

end KernelCompletion

/-! ### Non-Vacuity Witnesses -/

section Witness

private theorem posSemidef_symm_fin_two (a b : ℝ) (h1 : 0 ≤ a - b) (h2 : 0 ≤ a + b) :
    Matrix.PosSemidef (![![a, b], ![b, a]] : Matrix (Fin 2) (Fin 2) ℝ) := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl) fun v ↦ ?_
  simp only [star_trivial, Fin.sum_univ_two, dotProduct, Matrix.mulVec,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 0 + v 1)]

private theorem inner_toLp_fin_two (a b c d : ℝ) :
    ⟪WithLp.toLp 2 ![a, b], WithLp.toLp 2 ![c, d]⟫_ℝ = a * c + b * d := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

/-- **Non-vacuity witness for Section 5.1** (`maxVNE_kernelMixture_minimax`): two distinct
normalized embeddings $\phi_0, \phi_1 : \mathrm{Fin}\,2 \to \mathbb{R}^2$ with $\mathcal{A} =
\Delta_2$ and $\varepsilon = 1/8$ satisfy $K_0 \neq K_1$,
$\Gamma_{\mathrm{mix}} \subseteq \mathcal{D}_{2, 1/8}$, and all hypotheses and conclusions of
`maxVNE_kernelMixture_minimax`. -/
theorem exists_nontrivial_kernelMixture_minimax :
    ∃ (φ : ∀ _ : Fin 2, Fin 2 → EuclideanSpace ℝ (Fin 2))
      (A : Set (Fin 2 → ℝ)),
      (∀ i x, ‖φ i x‖ = 1) ∧
      let K : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
        fun i ↦ kernelGramMatrix (featureKernel (φ i)) id
      let ε : ℝ := 1 / 8
      K 0 ≠ K 1 ∧ (0 : ℝ) < ε ∧ A ⊆ probSimplex (Fin 2) ∧ A.Nonempty ∧ Convex ℝ A ∧
      IsCompact A ∧ kernelMixtureSet K A ⊆ epsDensityMatrixSet (Fin 2) ℝ ε ∧
      ∃ αStar ∈ A, ∃ σStar ∈ epsDensityMatrixSet (Fin 2) ℝ ε,
        IsSaddlePointOn (epsDensityMatrixSet (Fin 2) ℝ ε) (kernelMixtureSet K A)
          (fun σ ρ ↦ quantumLogLoss ρ σ) σStar (mixtureDensityMatrix K αStar) ∧
        (∀ α ∈ A, (mixtureDensityMatrix K α).vonNeumannEntropy ≤
          (mixtureDensityMatrix K αStar).vonNeumannEntropy) ∧
        IsMaxVonNeumannEntropy (kernelMixtureSet K A) (mixtureDensityMatrix K αStar) ∧
        IsMinimaxRobustAction (kernelMixtureSet K A) (epsDensityMatrixSet (Fin 2) ℝ ε)
          quantumLogLoss σStar := by
  let φ : ∀ _ : Fin 2, Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i x ↦
    if i = 0 then (if x = 0 then WithLp.toLp 2 ![1, 0] else WithLp.toLp 2 ![0, 1])
    else (if x = 0 then WithLp.toLp 2 ![1, 0] else WithLp.toLp 2 ![3 / 5, 4 / 5])
  have hφ : ∀ i x, ‖φ i x‖ = 1 := by
    intro i x
    have hsq : ‖φ i x‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      fin_cases i <;> fin_cases x <;> dsimp [φ] <;> rw [inner_toLp_fin_two] <;> norm_num
    nlinarith [norm_nonneg (φ i x)]
  let K : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun i ↦ kernelGramMatrix (featureKernel (φ i)) id
  have hK0 : K 0 = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp only [K, kernelGramMatrix_apply, featureKernel_apply, id_eq] <;>
      dsimp [φ] <;> rw [inner_toLp_fin_two] <;> simp
  have hK1 : K 1 = ![![(1 : ℝ), 3 / 5], ![3 / 5, 1]] := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp only [K, kernelGramMatrix_apply, featureKernel_apply, id_eq] <;>
      dsimp [φ] <;> rw [inner_toLp_fin_two] <;> norm_num
  have hK_ne : K 0 ≠ K 1 := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    rw [hK0, hK1] at h01
    norm_num at h01
  let ε : ℝ := 1 / 8
  have hε : (0 : ℝ) < ε := by norm_num [ε]
  have hK_eps : ∀ i, (Fintype.card (Fin 2) : ℝ)⁻¹ • K i ∈ epsDensityMatrixSet (Fin 2) ℝ ε := by
    intro i
    rw [mem_epsDensityMatrixSet_iff]
    have hdm : ((Fintype.card (Fin 2) : ℝ)⁻¹ • K i).IsDensityMatrix := by
      have hk_psd := isPosSemidefKernel_featureKernel (φ i)
      have hk_norm := (isNormalizedKernel_featureKernel_iff (φ i)).mpr (hφ i)
      rw [← hk_norm.kernelDensityMatrix_eq_inv_card_smul id]
      exact isDensityMatrix_kernelDensityMatrix hk_psd hk_norm id
    refine ⟨hdm, ?_⟩
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    fin_cases i
    · change ((Fintype.card (Fin 2) : ℝ)⁻¹ • K 0 -
        ε • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef
      have hsub : (Fintype.card (Fin 2) : ℝ)⁻¹ • K 0 -
          ε • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
          (3 / 8 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        ext a b
        rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, hK0, Fintype.card_fin]
        fin_cases a <;> fin_cases b <;> simp [ε] <;> norm_num
      rw [hsub]
      exact Matrix.PosSemidef.one.smul (by norm_num)
    · change ((Fintype.card (Fin 2) : ℝ)⁻¹ • K 1 -
        ε • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef
      have hsub : (Fintype.card (Fin 2) : ℝ)⁻¹ • K 1 -
          ε • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
          ![![(3 / 8 : ℝ), 3 / 10], ![3 / 10, 3 / 8]] := by
        ext a b
        rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, hK1, Fintype.card_fin]
        fin_cases a <;> fin_cases b <;> simp [ε] <;> norm_num
      rw [hsub]
      exact posSemidef_symm_fin_two (3 / 8) (3 / 10) (by norm_num) (by norm_num)
  let A : Set (Fin 2 → ℝ) := probSimplex (Fin 2)
  have hA_sub : A ⊆ probSimplex (Fin 2) := Set.Subset.rfl
  have hA_ne : A.Nonempty := ⟨_, uniform_mem_probSimplex⟩
  have hA_conv : Convex ℝ A := convex_probSimplex (Fin 2)
  have hA_comp : IsCompact A := isCompact_probSimplex (Fin 2)
  have hΓ_sub : kernelMixtureSet K A ⊆ epsDensityMatrixSet (Fin 2) ℝ ε :=
    kernelMixtureSet_subset_epsDensityMatrixSet hK_eps hA_sub
  obtain ⟨_, αStar, hαStar, σStar, hσStar, hsaddle, hmax_α, hmax_vne, hrobust, _⟩ :=
    maxVNE_kernelMixture_minimax hε hA_ne hA_conv hA_comp hΓ_sub
  exact ⟨φ, A, hφ, hK_ne, hε, hA_sub, hA_ne, hA_conv, hA_comp, hΓ_sub,
    αStar, hαStar, σStar, hσStar, hsaddle, hmax_α, hmax_vne, hrobust⟩

/-- **Non-vacuity witness for Section 5.2** (`maxVNE_kernelCompletion_minimax`): on $n = 2$ with
$K = I_2$, $\Omega = \{(0, 0), (1, 1)\}$, and $\varepsilon = 1/4$,
$\Gamma_\Omega \cap \mathcal{D}_{2, 1/4}$ contains $\frac{1}{2} I_2$ and
$\begin{pmatrix} 1/2 & 1/4 \\ 1/4 & 1/2 \end{pmatrix}$, and satisfies
`maxVNE_kernelCompletion_minimax`. -/
theorem exists_nontrivial_kernelCompletion_minimax :
    let K : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Ω : Set (Fin 2 × Fin 2) := {(0, 0), (1, 1)}
    let ε : ℝ := 1 / 4
    let Γ : Set (Matrix (Fin 2) (Fin 2) ℝ) :=
      kernelCompletionSet K Ω ∩ epsDensityMatrixSet (Fin 2) ℝ ε
    (0 : ℝ) < ε ∧ (∃ ρ₁ ∈ Γ, ∃ ρ₂ ∈ Γ, ρ₁ ≠ ρ₂ ∧ ρ₂ 0 1 ≠ 0) ∧ Γ.Nonempty ∧
      ∃ ρStar ∈ Γ, ∃ σStar ∈ epsDensityMatrixSet (Fin 2) ℝ ε,
        IsSaddlePointOn (epsDensityMatrixSet (Fin 2) ℝ ε) Γ
          (fun σ ρ ↦ quantumLogLoss ρ σ) σStar ρStar ∧
        IsMaxVonNeumannEntropy Γ ρStar ∧
        IsMinimaxRobustAction Γ (epsDensityMatrixSet (Fin 2) ℝ ε) quantumLogLoss σStar := by
  intro K Ω ε Γ
  have hε : (0 : ℝ) < ε := by norm_num [ε]
  let ρ₁ : Matrix (Fin 2) (Fin 2) ℝ := (Fintype.card (Fin 2) : ℝ)⁻¹ • K
  have hρ₁_eps : ρ₁ ∈ epsDensityMatrixSet (Fin 2) ℝ ε := by
    simpa only [K] using
      inv_card_smul_one_mem_epsDensityMatrixSet (n := Fin 2) (𝕜 := ℝ) (ε := ε) (by norm_num [ε])
  have hρ₁_mem : ρ₁ ∈ Γ :=
    ⟨mem_kernelCompletionSet_iff.mpr
      ⟨(mem_epsDensityMatrixSet_iff.mp hρ₁_eps).1, fun p _ ↦ by simp [ρ₁, smul_eq_mul]⟩, hρ₁_eps⟩
  let ρ₂ : Matrix (Fin 2) (Fin 2) ℝ := ![![(1 / 2 : ℝ), 1 / 4], ![1 / 4, 1 / 2]]
  let M : Matrix (Fin 2) (Fin 2) ℝ := ![![(1 / 4 : ℝ), 1 / 4], ![1 / 4, 1 / 4]]
  have hM_psd : M.PosSemidef := posSemidef_symm_fin_two (1 / 4) (1 / 4) (by norm_num) (by norm_num)
  have hρ₂_sub : ρ₂ - (ε : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = M := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ε] <;> dsimp [ρ₂, M] <;> norm_num
  have hρ₂_eps : ρ₂ ∈ epsDensityMatrixSet (Fin 2) ℝ ε := by
    rw [mem_epsDensityMatrixSet_iff, Matrix.isDensityMatrix_iff]
    refine ⟨⟨?_, by rw [Matrix.trace_fin_two]; norm_num [ρ₂]⟩, hρ₂_sub ▸ hM_psd⟩
    rw [show ρ₂ = (ε : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + M by rw [← hρ₂_sub]; abel]
    exact (Matrix.PosSemidef.one.smul (by norm_num [ε])).add hM_psd
  have hρ₂_mem : ρ₂ ∈ Γ := by
    refine ⟨mem_kernelCompletionSet_iff.mpr ⟨(mem_epsDensityMatrixSet_iff.mp hρ₂_eps).1, ?_⟩,
      hρ₂_eps⟩
    rintro p (rfl | rfl) <;> norm_num [ρ₂, K]
  have hne_12 : ρ₁ ≠ ρ₂ := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [ρ₁, ρ₂, K] at h01
  have hΓ_ne : Γ.Nonempty := ⟨ρ₁, hρ₁_mem⟩
  obtain ⟨_, ρStar, hρStar, σStar, hσStar, hsaddle, hmax_vne, hrobust, _⟩ :=
    maxVNE_kernelCompletion_minimax hε K Ω hΓ_ne
  exact ⟨hε, ⟨ρ₁, hρ₁_mem, ρ₂, hρ₂_mem, hne_12, by norm_num [ρ₂]⟩, hΓ_ne,
    ρStar, hρStar, σStar, hσStar, hsaddle, hmax_vne, hrobust⟩

end Witness

end Papers.arxiv_2602_02117
