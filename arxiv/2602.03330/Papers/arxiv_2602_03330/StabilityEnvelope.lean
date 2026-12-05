module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Kennerberg, "An Extremal
   Reconstruction Principle under Covariance Domination", arXiv:2602.03330v2,
   https://arxiv.org/abs/2602.03330. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_03330.Defs
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.PDE.DirichletProblem

/-!
# Topological, Gram-Matrix, and PDE Lifting Properties of Stability Envelopes

This module formalizes the structural characterizations of covariance-domination stability sets
$C_{\mathcal{A}}(A)$ from Section 2 and Sections 4.1–4.2 of `arXiv:2602.03330v2`:

1. **Dense-subset and closedness properties** (`stabilitySet_eq_dense`,
   `stabilitySet_eq_dense_pi`, `isClosed_stabilitySet`): establishes that testing quadratic-form
   domination on any dense subset of $\mathbb{H}_o^d$ (or coordinatewise dense subset of
   $\mathbb{H}_o$) suffices, and that $C_{\mathcal{A}}(A)$ is closed in $\mathcal{V}$ whenever
   $\mathcal{A}$ is closed in $\mathcal{V}$.
2. **Finite orthonormal span Gram characterization** (`spanSource`, `spanSourceSet`,
   `mem_spanSourceSet_iff_ae`, `coeffGramMatrix`, `mem_stabilitySet_span_iff`,
   `mem_stabilitySet_span_iff_le`): characterizes $C_{\mathcal{A}}(A)$ on finite orthonormal
   spans via Loewner matrix inequalities on the second-moment Gram matrix in
   $\mathbb{R}^{(d \times n) \times (d \times n)}$.
3. **One-way operator domination transfer and elliptic Dirichlet Green lifting**
   (`covOp_lifting_le`, `mem_stabilitySet_lifting_of_le`, `dirichletGreenOp`,
   `energyFormH1_dirichletGreenOp_eq`, `dirichletGreenSpatialOp`, `timeLiftedOp`,
   `dirichletGreenLiftingOp`, `dirichletGreen_covOp_lifting_le`,
   `dirichletGreen_mem_stabilitySet`): proves covariance domination transfer under bounded linear
   operators and instantiates it on coercive divergence-form elliptic Dirichlet Green operators
   $G : H^{-1}(U) \to_L H^1_0(U)$ under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2602.03330».stabilitySet_eq_dense`,
  `Papers.«arxiv-2602.03330».stabilitySet_eq_dense_pi`
* `Papers.«arxiv-2602.03330».isClosed_stabilitySet`
* `Papers.«arxiv-2602.03330».spanSource`, `Papers.«arxiv-2602.03330».spanSourceSet`,
  `Papers.«arxiv-2602.03330».coeffGramMatrix`,
  `Papers.«arxiv-2602.03330».mem_stabilitySet_span_iff`,
  `Papers.«arxiv-2602.03330».mem_stabilitySet_span_iff_le`
* `Papers.«arxiv-2602.03330».covOp_lifting_le`,
  `Papers.«arxiv-2602.03330».dirichletGreenOp`,
  `Papers.«arxiv-2602.03330».dirichletGreenLiftingOp`,
  `Papers.«arxiv-2602.03330».dirichletGreen_covOp_lifting_le`

## Source correspondence

* `SIMA__11_.tex` (`arXiv:2602.03330v2`): Section 2 (Propositions 2.3 `Gprop` and 2.4 `closed`,
  Example 2.5 finite-span characterization) and Sections 4.1–4.2, together with bounded linear
  covariance lifting for elliptic Dirichlet Green operators.
-/

public section

noncomputable section

open Filter MeasureTheory Topology TopologicalSpace
open scoped ENNReal InnerProduct InnerProductSpace Matrix MatrixOrder lp

namespace Papers.arxiv_2602_03330

private lemma integral_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ ω, ∑ i ∈ s, f i ω ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hs_int : ∀ i ∈ s, Integrable (f i) μ :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_int : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
      clear ih ha ha_int hf
      induction s using Finset.induction_on with
      | empty => simp
      | insert b t hb iht =>
        simp_rw [Finset.sum_insert hb]
        exact (hs_int b (Finset.mem_insert_self b t)).add
          (iht fun i hi ↦ hs_int i (Finset.mem_insert_of_mem hi))
    simp_rw [Finset.sum_insert ha]
    rw [integral_add ha_int hsum_int, ih hs_int]

private lemma piLp_sum_apply {Ho : Type*} [NormedAddCommGroup Ho]
    {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → WithLp 2 (Fin d → Ho)) (j : Fin d) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, PiLp.add_apply, ih, Finset.sum_insert ha]

/-! ### Part 1: Dense-subset reduction and closedness of stability sets -/

section TopologicalProperties

variable {Ω Ho : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup Ho] [InnerProductSpace ℝ Ho] {d : ℕ}

/-- Dense-subset characterization of `stabilitySet μ A 𝒜`: testing quadratic-form domination
on any dense subset `𝒢` of `WithLp 2 (Fin d → Ho)` suffices. -/
theorem stabilitySet_eq_dense (A : SourceSpace Ω Ho μ d) (𝒜 : Set (SourceSpace Ω Ho μ d))
    {𝒢 : Set (WithLp 2 (Fin d → Ho))} (h𝒢 : Dense 𝒢) :
    stabilitySet μ A 𝒜 =
      {A' ∈ 𝒜 | ∀ g ∈ 𝒢,
        ⟪g, MeasureTheory.covOp μ A' g⟫_ℝ ≤ ⟪g, MeasureTheory.covOp μ A g⟫_ℝ} := by
  ext A'
  simp only [mem_stabilitySet_iff, Set.mem_ofPred_eq, and_congr_right_iff]
  intro _
  refine ⟨fun h g _ ↦ h g, fun h g ↦ ?_⟩
  let S : Set (WithLp 2 (Fin d → Ho)) :=
    {x | ⟪x, MeasureTheory.covOp μ A' x⟫_ℝ ≤ ⟪x, MeasureTheory.covOp μ A x⟫_ℝ}
  have hclosed : IsClosed S :=
    isClosed_le (continuous_id.inner (MeasureTheory.covOp μ A').continuous)
      (continuous_id.inner (MeasureTheory.covOp μ A).continuous)
  have hsub : 𝒢 ⊆ S := h
  have huniv : Set.univ ⊆ S := h𝒢.closure_eq ▸ closure_minimal hsub hclosed
  exact huniv (Set.mem_univ g)

/-- Coordinatewise dense-subset characterization of `stabilitySet μ A 𝒜`: testing quadratic-form
domination on vectors whose coordinates lie in a dense subset `𝒢₀` of `Ho` suffices. -/
theorem stabilitySet_eq_dense_pi (A : SourceSpace Ω Ho μ d) (𝒜 : Set (SourceSpace Ω Ho μ d))
    {𝒢₀ : Set Ho} (h𝒢₀ : Dense 𝒢₀) :
    stabilitySet μ A 𝒜 =
      {A' ∈ 𝒜 | ∀ g : WithLp 2 (Fin d → Ho), (∀ i, g i ∈ 𝒢₀) →
        ⟪g, MeasureTheory.covOp μ A' g⟫_ℝ ≤ ⟪g, MeasureTheory.covOp μ A g⟫_ℝ} := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ Ho)).toHomeomorph
  have hpi : Dense (Set.pi Set.univ (fun _ : Fin d ↦ 𝒢₀)) :=
    dense_pi Set.univ fun _ _ ↦ h𝒢₀
  have hpre : Dense (e ⁻¹' Set.pi Set.univ (fun _ : Fin d ↦ 𝒢₀)) :=
    hpi.preimage e.isOpenMap
  have heq : (e ⁻¹' Set.pi Set.univ (fun _ : Fin d ↦ 𝒢₀)) =
      {g : WithLp 2 (Fin d → Ho) | ∀ i, g i ∈ 𝒢₀} := by
    ext g
    simp [e]
  rw [heq] at hpre
  simpa only [Set.mem_ofPred_eq] using stabilitySet_eq_dense μ A 𝒜 hpre

/-- If `𝒜` is closed in `SourceSpace Ω Ho μ d`, then `stabilitySet μ A 𝒜` is closed in
`SourceSpace Ω Ho μ d`. -/
theorem isClosed_stabilitySet [CompleteSpace Ho]
    {A : SourceSpace Ω Ho μ d} {𝒜 : Set (SourceSpace Ω Ho μ d)} (h𝒜 : IsClosed 𝒜) :
    IsClosed (stabilitySet μ A 𝒜) := by
  have heq : stabilitySet μ A 𝒜 =
      𝒜 ∩ ⋂ g : WithLp 2 (Fin d → Ho),
        {A' : SourceSpace Ω Ho μ d |
          ⟪g, MeasureTheory.covOp μ A' g⟫_ℝ ≤ ⟪g, MeasureTheory.covOp μ A g⟫_ℝ} := by
    ext A'
    simp only [mem_stabilitySet_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  refine h𝒜.inter (isClosed_iInter fun g ↦ ?_)
  have hcont : Continuous (fun A' : SourceSpace Ω Ho μ d ↦ ⟪g, MeasureTheory.covOp μ A' g⟫_ℝ) :=
    continuous_const.inner
      ((ContinuousLinearMap.apply ℝ (WithLp 2 (Fin d → Ho)) g).continuous.comp
        (MeasureTheory.continuous_covOp μ))
  exact isClosed_le hcont continuous_const

end TopologicalProperties

/-! ### Part 2: Finite orthonormal span Gram characterization -/

section SpanExample

private lemma coeFn_finset_sum_lp {Ω E ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] (s : Finset ι) (f : ι → Lp E 2 μ) :
    (∑ i ∈ s, f i : Lp E 2 μ) =ᵐ[μ] fun ω ↦ ∑ i ∈ s, f i ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero E 2 μ] with ω hω
    simpa using hω
  | insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with ω hadd hsum
    rw [Finset.sum_insert ha, hadd, Pi.add_apply, hsum, Finset.sum_insert ha]

variable {Ω Ho : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup Ho] [InnerProductSpace ℝ Ho] {d n : ℕ}

/-- Source element in $L^2(\Omega; \mathbb{H}_o^d)$ with coordinate expansion
$A(i) = \sum_{k=1}^n a_{i,k} \phi_k$ relative to $\phi : \mathrm{Fin}\,n \to \mathbb{H}_o$. -/
def spanSource (φ : Fin n → Ho) (a : Fin d → Fin n → Lp ℝ 2 μ) :
    SourceSpace Ω Ho μ d :=
  ∑ i : Fin d, ∑ k : Fin n,
    (ContinuousLinearMap.toSpanSingleton ℝ (coordEmbed Ho d i (φ k))).compLp (a i k)

/-- Definitional formula for `spanSource`. -/
theorem spanSource_def (φ : Fin n → Ho) (a : Fin d → Fin n → Lp ℝ 2 μ) :
    spanSource φ a =
      ∑ i : Fin d, ∑ k : Fin n,
        (ContinuousLinearMap.toSpanSingleton ℝ (coordEmbed Ho d i (φ k))).compLp (a i k) := by
  rfl

/-- Almost-everywhere coordinate evaluation of `spanSource φ a`. -/
theorem spanSource_ae (φ : Fin n → Ho) (a : Fin d → Fin n → Lp ℝ 2 μ) :
    ∀ᵐ ω ∂μ, ∀ j : Fin d, (spanSource φ a) ω j = ∑ k : Fin n, a j k ω • φ k := by
  have hae_each : ∀ i : Fin d, ∀ k : Fin n, ∀ᵐ ω ∂μ,
      ((ContinuousLinearMap.toSpanSingleton ℝ (coordEmbed Ho d i (φ k))).compLp (a i k)) ω =
        a i k ω • coordEmbed Ho d i (φ k) :=
    fun i k ↦ (ContinuousLinearMap.toSpanSingleton ℝ (coordEmbed Ho d i (φ k))).coeFn_compLp _
  have hae_inner : ∀ i : Fin d, ∀ᵐ ω ∂μ,
      (∑ k : Fin n,
        (ContinuousLinearMap.toSpanSingleton ℝ (coordEmbed Ho d i (φ k))).compLp (a i k)) ω =
        ∑ k : Fin n, a i k ω • coordEmbed Ho d i (φ k) := by
    intro i
    filter_upwards [coeFn_finset_sum_lp Finset.univ (fun k : Fin n ↦
      (ContinuousLinearMap.toSpanSingleton ℝ (coordEmbed Ho d i (φ k))).compLp (a i k)),
      ae_all_iff.2 (hae_each i)] with ω hsum hterm
    rw [hsum]
    exact Finset.sum_congr rfl fun k _ ↦ hterm k
  filter_upwards [coeFn_finset_sum_lp Finset.univ (fun i : Fin d ↦ ∑ k : Fin n,
    (ContinuousLinearMap.toSpanSingleton ℝ (coordEmbed Ho d i (φ k))).compLp (a i k)),
    ae_all_iff.2 hae_inner] with ω houter hinner j
  change (spanSource φ a) ω j = ∑ k : Fin n, a j k ω • φ k
  rw [spanSource_def, houter]
  have hcoord : (∑ i : Fin d, (∑ k : Fin n,
      (ContinuousLinearMap.toSpanSingleton ℝ (coordEmbed Ho d i (φ k))).compLp (a i k)) ω) j =
      ∑ i : Fin d, ∑ k : Fin n, a i k ω • coordEmbed Ho d i (φ k) j := by
    rw [piLp_sum_apply Finset.univ _ j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hinner i, piLp_sum_apply Finset.univ _ j]
    simp only [PiLp.smul_apply]
  rw [hcoord]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coordEmbed_apply_self]
  · intro i _ hij
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [coordEmbed_apply_ne Ho d hij.symm, smul_zero]

variable (μ) in
/-- Admissible source subspace $\mathcal{A} = \mathrm{span}\{\phi_1, \ldots, \phi_n\} \subseteq
L^2(\Omega; \mathbb{H}_o^d)$ consisting of sources with coordinates in
$\mathrm{span}\{\phi_1, \ldots, \phi_n\}$. -/
def spanSourceSet (φ : Fin n → Ho) (d : ℕ) : Set (SourceSpace Ω Ho μ d) :=
  Set.range (spanSource φ)

/-- Definitional formula for `spanSourceSet`. -/
theorem spanSourceSet_def (φ : Fin n → Ho) (d : ℕ) :
    spanSourceSet μ φ d = Set.range (spanSource φ) := by
  rfl

/-- Membership in `spanSourceSet μ φ d` for an orthonormal family `φ` is equivalent to
coordinatewise membership in `Submodule.span ℝ (Set.range φ)` almost everywhere. -/
theorem mem_spanSourceSet_iff_ae {φ : Fin n → Ho} (hφ : Orthonormal ℝ φ)
    (U : SourceSpace Ω Ho μ d) :
    U ∈ spanSourceSet μ φ d ↔
      ∀ᵐ ω ∂μ, ∀ i : Fin d, U ω i ∈ Submodule.span ℝ (Set.range φ) := by
  rw [spanSourceSet_def]
  refine ⟨?_, fun hU ↦ ?_⟩
  · rintro ⟨a, rfl⟩
    filter_upwards [spanSource_ae φ a] with ω hω i
    rw [hω i]
    exact Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · let a : Fin d → Fin n → Lp ℝ 2 μ :=
      fun i k ↦ (innerSL ℝ (φ k)).compLp ((coordProj Ho d i).compLp U)
    refine ⟨a, Lp.ext ?_⟩
    have ha_ae : ∀ i : Fin d, ∀ k : Fin n, ∀ᵐ ω ∂μ, a i k ω = ⟪φ k, U ω i⟫_ℝ := by
      intro i k
      filter_upwards [(innerSL ℝ (φ k)).coeFn_compLp ((coordProj Ho d i).compLp U),
        (coordProj Ho d i).coeFn_compLp U] with ω h1 h2
      rw [h1, innerSL_apply_apply, h2, coordProj_apply]
    filter_upwards [spanSource_ae φ a, hU,
      ae_all_iff.2 fun i ↦ ae_all_iff.2 (ha_ae i)] with ω hspan hmem haω
    ext i
    rw [hspan i]
    rcases (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hmem i) with ⟨c, hc⟩
    rw [← hc]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcoeff : a i k ω = c k := by
      rw [haω i k, ← hc, inner_sum, Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
      · rw [inner_smul_right, orthonormal_iff_ite.1 hφ k k,
          ite_eq_left_iff.2 (fun h ↦ False.elim (h rfl)), mul_one]
      · intro j _ hjk
        rw [inner_smul_right, orthonormal_iff_ite.1 hφ k j,
          ite_eq_right_iff.2 (fun h ↦ False.elim (hjk h.symm)), mul_zero]
    rw [hcoeff]

variable (μ d n) in
/-- Gram second-moment matrix $\int_\Omega \mathbf{a}^T \mathbf{a}\,d\mu \in
\mathbb{R}^{(d \times n) \times (d \times n)}$ of a coefficient array
`a : Fin d → Fin n → Lp ℝ 2 μ`, with `((i, k), (j, l))`-entry
$\int_\Omega a_{i,k}(\omega) a_{j,l}(\omega)\,d\mu(\omega)$. -/
def coeffGramMatrix (a : Fin d → Fin n → Lp ℝ 2 μ) :
    Matrix (Fin d × Fin n) (Fin d × Fin n) ℝ :=
  Matrix.of fun p q : Fin d × Fin n ↦ ∫ ω, a p.1 p.2 ω * a q.1 q.2 ω ∂μ

/-- Definitional formula for `coeffGramMatrix`. -/
theorem coeffGramMatrix_def (a : Fin d → Fin n → Lp ℝ 2 μ) :
    coeffGramMatrix μ d n a =
      Matrix.of fun p q : Fin d × Fin n ↦ ∫ ω, a p.1 p.2 ω * a q.1 q.2 ω ∂μ := by
  rfl

@[simp]
theorem coeffGramMatrix_apply (a : Fin d → Fin n → Lp ℝ 2 μ) (p q : Fin d × Fin n) :
    coeffGramMatrix μ d n a p q = ∫ ω, a p.1 p.2 ω * a q.1 q.2 ω ∂μ := by
  rfl

/-- Symmetry (`IsHermitian`) of `coeffGramMatrix`. -/
theorem coeffGramMatrix_isHermitian (a : Fin d → Fin n → Lp ℝ 2 μ) :
    (coeffGramMatrix μ d n a).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, star_trivial, coeffGramMatrix_apply, mul_comm]

/-- Quadratic-form evaluation of `MeasureTheory.covOp μ (spanSource φ a)` via
`coeffGramMatrix μ d n a`. -/
theorem inner_covOp_spanSource_eq [CompleteSpace Ho]
    (φ : Fin n → Ho) (a : Fin d → Fin n → Lp ℝ 2 μ) (g : WithLp 2 (Fin d → Ho)) :
    ⟪g, MeasureTheory.covOp μ (spanSource φ a) g⟫_ℝ =
      (fun p : Fin d × Fin n ↦ ⟪g p.1, φ p.2⟫_ℝ) ⬝ᵥ
        (coeffGramMatrix μ d n a *ᵥ fun p : Fin d × Fin n ↦ ⟪g p.1, φ p.2⟫_ℝ) := by
  let v : Fin d × Fin n → ℝ := fun p ↦ ⟪g p.1, φ p.2⟫_ℝ
  have hae : ∀ᵐ ω ∂μ, ⟪g, (spanSource φ a) ω⟫_ℝ ^ 2 =
      ∑ p : Fin d × Fin n, ∑ q : Fin d × Fin n, v p * (a p.1 p.2 ω * a q.1 q.2 ω) * v q := by
    filter_upwards [spanSource_ae φ a] with ω hω
    have hg : ⟪g, (spanSource φ a) ω⟫_ℝ = ∑ p : Fin d × Fin n, v p * a p.1 p.2 ω := by
      rw [PiLp.inner_apply]
      have h1 : (∑ i : Fin d, ⟪g i, (spanSource φ a) ω i⟫_ℝ) =
          ∑ i : Fin d, ∑ k : Fin n, v (i, k) * a i k ω := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hω i, inner_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [inner_smul_right, mul_comm]
      rw [h1, ← Fintype.sum_prod_type']
    rw [hg, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    ring
  have hint : ∀ p q : Fin d × Fin n,
      Integrable (fun ω ↦ v p * (a p.1 p.2 ω * a q.1 q.2 ω) * v q) μ := fun p q ↦
    (((Lp.memLp (a p.1 p.2)).integrable_mul (Lp.memLp (a q.1 q.2))).const_mul (v p)).mul_const
      (v q)
  have hint_outer : ∀ p : Fin d × Fin n,
      Integrable (fun ω ↦ ∑ q : Fin d × Fin n, v p * (a p.1 p.2 ω * a q.1 q.2 ω) * v q) μ := by
    intro p
    let U : Finset (Fin d × Fin n) := Finset.univ
    change Integrable (fun ω ↦ ∑ q ∈ U, v p * (a p.1 p.2 ω * a q.1 q.2 ω) * v q) μ
    induction U using Finset.induction_on with
    | empty => simp
    | insert q s hq ih =>
      simp_rw [Finset.sum_insert hq]
      exact (hint p q).add ih
  rw [MeasureTheory.inner_covOp_self, integral_congr_ae hae,
    integral_finset_sum_real Finset.univ fun p _ ↦ hint_outer p]
  simp only [dotProduct, Matrix.mulVec, coeffGramMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [integral_finset_sum_real Finset.univ fun q _ ↦ hint p q]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hmul : (∫ ω, v p * (a p.1 p.2 ω * a q.1 q.2 ω) * v q ∂μ) =
      v p * (∫ ω, a p.1 p.2 ω * a q.1 q.2 ω ∂μ) * v q := by
    rw [integral_mul_const, integral_const_mul]
  rw [hmul]
  dsimp only [v]
  ring

/-- Finite orthonormal span characterization of the stability set: for an orthonormal family
`φ : Fin n → Ho` and coefficient families `a, a' : Fin d → Fin n → Lp ℝ 2 μ`,
`spanSource φ a' ∈ stabilitySet μ (spanSource φ a) (spanSourceSet μ φ d)` if and only if
`coeffGramMatrix μ d n a - coeffGramMatrix μ d n a'` is positive semidefinite. -/
theorem mem_stabilitySet_span_iff [CompleteSpace Ho]
    {φ : Fin n → Ho} (hφ : Orthonormal ℝ φ)
    (a a' : Fin d → Fin n → Lp ℝ 2 μ) :
    spanSource φ a' ∈ stabilitySet μ (spanSource φ a) (spanSourceSet μ φ d) ↔
      (coeffGramMatrix μ d n a - coeffGramMatrix μ d n a').PosSemidef := by
  let M : Matrix (Fin d × Fin n) (Fin d × Fin n) ℝ :=
    coeffGramMatrix μ d n a - coeffGramMatrix μ d n a'
  have hM_herm : M.IsHermitian :=
    (coeffGramMatrix_isHermitian a).sub (coeffGramMatrix_isHermitian a')
  have hmem : spanSource φ a' ∈ spanSourceSet μ φ d := by
    rw [spanSourceSet_def]
    exact ⟨a', rfl⟩
  rw [mem_stabilitySet_iff, and_iff_right hmem, Matrix.posSemidef_iff_dotProduct_mulVec,
    and_iff_right hM_herm]
  have hdiff (g : WithLp 2 (Fin d → Ho)) :
      ⟪g, MeasureTheory.covOp μ (spanSource φ a) g⟫_ℝ -
        ⟪g, MeasureTheory.covOp μ (spanSource φ a') g⟫_ℝ =
      (fun p : Fin d × Fin n ↦ ⟪g p.1, φ p.2⟫_ℝ) ⬝ᵥ
        (M *ᵥ fun p : Fin d × Fin n ↦ ⟪g p.1, φ p.2⟫_ℝ) := by
    rw [inner_covOp_spanSource_eq φ a g, inner_covOp_spanSource_eq φ a' g]
    simp only [M, Matrix.sub_mulVec, dotProduct_sub]
  refine ⟨fun h v ↦ ?_, fun h g ↦ ?_⟩
  · let g : WithLp 2 (Fin d → Ho) := WithLp.toLp 2 (fun i : Fin d ↦ ∑ k : Fin n, v (i, k) • φ k)
    have hv : (fun p : Fin d × Fin n ↦ ⟪g p.1, φ p.2⟫_ℝ) = v := by
      ext ⟨i, k⟩
      change ⟪∑ k' : Fin n, v (i, k') • φ k', φ k⟫_ℝ = v (i, k)
      rw [sum_inner, Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
      · rw [inner_smul_left, conj_trivial, orthonormal_iff_ite.1 hφ k k,
          ite_eq_left_iff.2 (fun h0 ↦ False.elim (h0 rfl)), mul_one]
      · intro k' _ hk'
        rw [inner_smul_left, conj_trivial, orthonormal_iff_ite.1 hφ k' k,
          ite_eq_right_iff.2 (fun h0 ↦ False.elim (hk' h0)), mul_zero]
    have hg := sub_nonneg.2 (h g)
    rw [hdiff g, hv] at hg
    simpa only [star_trivial] using hg
  · rw [← sub_nonneg, hdiff g]
    simpa only [star_trivial] using h (fun p : Fin d × Fin n ↦ ⟪g p.1, φ p.2⟫_ℝ)

/-- Loewner matrix-order version of `mem_stabilitySet_span_iff`:
`spanSource φ a' ∈ stabilitySet μ (spanSource φ a) (spanSourceSet μ φ d)` if and only if
`coeffGramMatrix μ d n a' ≤ coeffGramMatrix μ d n a`. -/
theorem mem_stabilitySet_span_iff_le [CompleteSpace Ho]
    {φ : Fin n → Ho} (hφ : Orthonormal ℝ φ)
    (a a' : Fin d → Fin n → Lp ℝ 2 μ) :
    spanSource φ a' ∈ stabilitySet μ (spanSource φ a) (spanSourceSet μ φ d) ↔
      coeffGramMatrix μ d n a' ≤ coeffGramMatrix μ d n a :=
  (mem_stabilitySet_span_iff hφ a a').trans Matrix.le_iff.symm

end SpanExample

/-! ### Part 3: One-way domination transfer and elliptic Dirichlet Green-operator lifting -/

section Lifting

/-- One-way covariance domination transfer through a bounded linear map
`L : E →L[ℝ] WithLp 2 (Fin d → Ho)`: if `covOp μ f' ≤ covOp μ f`, then
`covOp μ (L.compLp f') ≤ covOp μ (L.compLp f)`. -/
theorem covOp_lifting_le {Ω E Ho : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Ho] [InnerProductSpace ℝ Ho] [CompleteSpace Ho] {d : ℕ}
    (L : E →L[ℝ] WithLp 2 (Fin d → Ho)) {f' f : Lp E 2 μ}
    (h : MeasureTheory.covOp μ f' ≤ MeasureTheory.covOp μ f) :
    MeasureTheory.covOp μ (L.compLp f') ≤ MeasureTheory.covOp μ (L.compLp f) :=
  MeasureTheory.covOp_compLp_le_of_le μ L h

/-- Stability-set membership under bounded linear lifting: if `covOp μ f' ≤ covOp μ f` and
`L.compLp f' ∈ 𝒜`, then `L.compLp f' ∈ stabilitySet μ (L.compLp f) 𝒜`. -/
theorem mem_stabilitySet_lifting_of_le {Ω E Ho : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Ho] [InnerProductSpace ℝ Ho] [CompleteSpace Ho] {d : ℕ}
    (L : E →L[ℝ] WithLp 2 (Fin d → Ho)) {f' f : Lp E 2 μ}
    {𝒜 : Set (SourceSpace Ω Ho μ d)}
    (h : MeasureTheory.covOp μ f' ≤ MeasureTheory.covOp μ f)
    (hmem : L.compLp f' ∈ 𝒜) :
    L.compLp f' ∈ stabilitySet μ (L.compLp f) 𝒜 := by
  rw [stabilitySet_eq_covOp_le]
  exact ⟨hmem, covOp_lifting_le μ L h⟩

section EllipticDirichletLifting

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace
attribute [local instance] TauCeti.PDE.instSeminormedAddCommGroupW1p TauCeti.PDE.instNormedSpaceW1p

private def lpObsOp {α : Type*} [MeasurableSpace α] {ν : Measure α} {d : ℕ}
    (ψ : Fin d → Lp ℝ 2 ν) : Lp ℝ 2 ν →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin d ↦ innerSL ℝ (ψ i))

private lemma lpObsOp_apply {α : Type*} [MeasurableSpace α] {ν : Measure α} {d : ℕ}
    (ψ : Fin d → Lp ℝ 2 ν) (u : Lp ℝ 2 ν) (i : Fin d) :
    lpObsOp ψ u i = ⟪u, ψ i⟫_ℝ := by
  simp only [lpObsOp, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    PiLp.continuousLinearEquiv_symm_apply, ContinuousLinearMap.pi_apply, innerSL_apply_apply,
    PiLp.toLp_apply]
  exact real_inner_comm _ _

section Spatial

variable {ι : Type*} [Fintype ι] {μU : Measure (EuclideanSpace ℝ ι)} [μU.IsAddHaarMeasure]
  {U : Opens (EuclideanSpace ℝ ι)}
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
  {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {c : EuclideanSpace ℝ ι → ℝ}

/-- Weak Dirichlet Green operator $G : H^{-1}(U) \to_L H^1_0(U)$ solving the coercive
divergence-form Dirichlet problem on $U$. -/
def dirichletGreenOp
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x) (b x) (c x)) ⊤
      (μU.restrict (U : Set (EuclideanSpace ℝ ι))))
    (hcoercive : IsCoercive (TauCeti.PDE.energyFormH1L0 (mu := μU) (Omega := U) hcoeff)) :
    StrongDual ℝ (TauCeti.W1p0 μU U 2) →L[ℝ] TauCeti.W1p0 μU U 2 :=
  IsCoercive.solutionOfFunctional (V := TauCeti.W1p0 μU U 2) hcoercive

/-- Definitional formula for `dirichletGreenOp`. -/
theorem dirichletGreenOp_def
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x) (b x) (c x)) ⊤
      (μU.restrict (U : Set (EuclideanSpace ℝ ι))))
    (hcoercive : IsCoercive (TauCeti.PDE.energyFormH1L0 (mu := μU) (Omega := U) hcoeff)) :
    dirichletGreenOp hcoeff hcoercive =
      IsCoercive.solutionOfFunctional (V := TauCeti.W1p0 μU U 2) hcoercive := by
  rfl

/-- Variational characterization of `dirichletGreenOp`: for all $\ell \in H^{-1}(U)$ and
$v \in H^1_0(U)$, $a(G\ell, v) = \ell(v)$. -/
theorem energyFormH1_dirichletGreenOp_eq
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x) (b x) (c x)) ⊤
      (μU.restrict (U : Set (EuclideanSpace ℝ ι))))
    (hcoercive : IsCoercive (TauCeti.PDE.energyFormH1L0 (mu := μU) (Omega := U) hcoeff))
    (ℓ : StrongDual ℝ (TauCeti.W1p0 μU U 2)) (v : TauCeti.W1p0 μU U 2) :
    TauCeti.PDE.energyFormH1 (mu := μU) (Omega := U) a b c
      (dirichletGreenOp hcoeff hcoercive ℓ : TauCeti.W1p μU U 2)
      (v : TauCeti.W1p μU U 2) = ℓ v := by
  have hsol : dirichletGreenOp hcoeff hcoercive ℓ =
      IsCoercive.solutionOfFunctional (V := TauCeti.W1p0 μU U 2) hcoercive ℓ :=
    DFunLike.congr_fun (dirichletGreenOp_def hcoeff hcoercive) ℓ
  exact (congrArg (fun u : TauCeti.W1p0 μU U 2 ↦
    TauCeti.PDE.energyFormH1 (mu := μU) (Omega := U) a b c (u : TauCeti.W1p μU U 2)
      (v : TauCeti.W1p μU U 2)) hsol).trans
    ((TauCeti.PDE.energyFormH1L0_apply (mu := μU) (Omega := U) (a := a) (b := b) (c := c)
      hcoeff (IsCoercive.solutionOfFunctional (V := TauCeti.W1p0 μU U 2) hcoercive ℓ) v).symm.trans
      (IsCoercive.apply_solutionOfFunctional_eq (V := TauCeti.W1p0 μU U 2)
        (B := TauCeti.PDE.energyFormH1L0 (mu := μU) (Omega := U) hcoeff) hcoercive ℓ v))

/-- Spatial Dirichlet Green-observation map $L_0 = C \circ G : H^{-1}(U) \to_L \mathbb{R}^d$
sending $\ell \in H^{-1}(U)$ to $i \mapsto \langle G\ell, \psi_i \rangle_{L^2(U)}$. -/
def dirichletGreenSpatialOp {d : ℕ}
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x) (b x) (c x)) ⊤
      (μU.restrict (U : Set (EuclideanSpace ℝ ι))))
    (hcoercive : IsCoercive (TauCeti.PDE.energyFormH1L0 (mu := μU) (Omega := U) hcoeff))
    (ψ : Fin d → Lp ℝ 2 (μU.restrict (U : Set (EuclideanSpace ℝ ι)))) :
    StrongDual ℝ (TauCeti.W1p0 μU U 2) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ContinuousLinearMap.comp (R₁ := ℝ) (R₂ := ℝ) (R₃ := ℝ)
    (σ₁₂ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ) (σ₁₃ := RingHom.id ℝ)
    (M₁ := StrongDual ℝ (TauCeti.W1p0 μU U 2))
    (M₂ := TauCeti.W1p0 μU U 2)
    (M₃ := EuclideanSpace ℝ (Fin d))
    (ContinuousLinearMap.comp (R₁ := ℝ) (R₂ := ℝ) (R₃ := ℝ)
      (σ₁₂ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ) (σ₁₃ := RingHom.id ℝ)
      (M₁ := TauCeti.W1p0 μU U 2)
      (M₂ := Lp ℝ 2 (μU.restrict (U : Set (EuclideanSpace ℝ ι))))
      (M₃ := EuclideanSpace ℝ (Fin d))
      (lpObsOp ψ) (TauCeti.W1p0.valueL (mu := μU) (Omega := U) (p := 2)))
    (dirichletGreenOp hcoeff hcoercive)

@[simp]
theorem dirichletGreenSpatialOp_apply {d : ℕ}
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x) (b x) (c x)) ⊤
      (μU.restrict (U : Set (EuclideanSpace ℝ ι))))
    (hcoercive : IsCoercive (TauCeti.PDE.energyFormH1L0 (mu := μU) (Omega := U) hcoeff))
    (ψ : Fin d → Lp ℝ 2 (μU.restrict (U : Set (EuclideanSpace ℝ ι))))
    (ℓ : StrongDual ℝ (TauCeti.W1p0 μU U 2)) (i : Fin d) :
    dirichletGreenSpatialOp hcoeff hcoercive ψ ℓ i =
      ⟪TauCeti.W1p0.valueL (mu := μU) (Omega := U) (p := 2)
        (dirichletGreenOp hcoeff hcoercive ℓ), ψ i⟫_ℝ := by
  exact lpObsOp_apply ψ _ i

end Spatial

/-- Pointwise-in-time lifting of a bounded operator $M : E_0 \to_L \mathbb{R}^d$ to a bounded
linear operator $L^2([t_1, t_2]; E_0) \to_L \mathbb{H}_o^d$ with
$\mathbb{H}_o = L^2([t_1, t_2]; \mathbb{R})$. -/
def timeLiftedOp {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    (t₁ t₂ : ℝ) (d : ℕ) (M : E₀ →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    Lp E₀ 2 (volume.restrict (Set.Icc t₁ t₂)) →L[ℝ]
      WithLp 2 (Fin d → Lp ℝ 2 (volume.restrict (Set.Icc t₁ t₂))) :=
  (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Set.Icc t₁ t₂)))).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin d ↦
      ((PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i).comp M).compLpL 2
        (volume.restrict (Set.Icc t₁ t₂)))

@[simp]
theorem timeLiftedOp_apply_coord {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    (t₁ t₂ : ℝ) (d : ℕ) (M : E₀ →L[ℝ] EuclideanSpace ℝ (Fin d))
    (g : Lp E₀ 2 (volume.restrict (Set.Icc t₁ t₂))) (i : Fin d) :
    timeLiftedOp t₁ t₂ d M g i =
      ((PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i).comp M).compLp g := by
  simp only [timeLiftedOp, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    PiLp.continuousLinearEquiv_symm_apply, ContinuousLinearMap.pi_apply, PiLp.toLp_apply]
  rfl

section TimeLiftedDirichlet

variable {ι : Type*} [Fintype ι] (μU : Measure (EuclideanSpace ℝ ι)) [μU.IsAddHaarMeasure]
  (U : Opens (EuclideanSpace ℝ ι))
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
  {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {c : EuclideanSpace ℝ ι → ℝ}

/-- Elliptic Dirichlet Green-operator lifting
$L : L^2([t_1, t_2]; H^{-1}(U)) \to_L \mathbb{H}_o^d$ induced by
$u \mapsto (\langle G u(t), \psi_i \rangle_{L^2(U)})_{i=1}^d$. -/
def dirichletGreenLiftingOp {d : ℕ}
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x) (b x) (c x)) ⊤
      (μU.restrict (U : Set (EuclideanSpace ℝ ι))))
    (hcoercive : IsCoercive (TauCeti.PDE.energyFormH1L0 (mu := μU) (Omega := U) hcoeff))
    (ψ : Fin d → Lp ℝ 2 (μU.restrict (U : Set (EuclideanSpace ℝ ι))))
    (t₁ t₂ : ℝ) :
    Lp (StrongDual ℝ (TauCeti.W1p0 μU U 2)) 2 (volume.restrict (Set.Icc t₁ t₂)) →L[ℝ]
      WithLp 2 (Fin d → Lp ℝ 2 (volume.restrict (Set.Icc t₁ t₂))) :=
  timeLiftedOp (E₀ := StrongDual ℝ (TauCeti.W1p0 μU U 2)) t₁ t₂ d
    (dirichletGreenSpatialOp hcoeff hcoercive ψ)

/-- Definitional formula for `dirichletGreenLiftingOp`. -/
theorem dirichletGreenLiftingOp_def {d : ℕ}
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x) (b x) (c x)) ⊤
      (μU.restrict (U : Set (EuclideanSpace ℝ ι))))
    (hcoercive : IsCoercive (TauCeti.PDE.energyFormH1L0 (mu := μU) (Omega := U) hcoeff))
    (ψ : Fin d → Lp ℝ 2 (μU.restrict (U : Set (EuclideanSpace ℝ ι))))
    (t₁ t₂ : ℝ) :
    dirichletGreenLiftingOp μU U hcoeff hcoercive ψ t₁ t₂ =
      timeLiftedOp (E₀ := StrongDual ℝ (TauCeti.W1p0 μU U 2)) t₁ t₂ d
        (dirichletGreenSpatialOp hcoeff hcoercive ψ) := by
  rfl

end TimeLiftedDirichlet

section CovOpLifting

open scoped InnerProductSpace.StrongDual

/-- Elliptic Dirichlet Green-operator lifting transfers covariance domination from
$L^2(\Omega; L^2([t_1, t_2]; H^{-1}(U)))$ to $L^2(\Omega; L^2([t_1, t_2]; \mathbb{R})^d)$. -/
theorem dirichletGreen_covOp_lifting_le (ι : Type*) [Fintype ι]
    (μU : Measure (EuclideanSpace ℝ ι)) [μU.IsAddHaarMeasure]
    (U : Opens (EuclideanSpace ℝ ι))
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {d : ℕ}
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x) (b x) (c x)) ⊤
      (μU.restrict (U : Set (EuclideanSpace ℝ ι))))
    (hcoercive : IsCoercive (TauCeti.PDE.energyFormH1L0 (mu := μU) (Omega := U) hcoeff))
    (ψ : Fin d → Lp ℝ 2 (μU.restrict (U : Set (EuclideanSpace ℝ ι))))
    (t₁ t₂ : ℝ)
    {f' f : Lp (Lp (StrongDual ℝ (TauCeti.W1p0 μU U 2)) 2
      (volume.restrict (Set.Icc t₁ t₂))) 2 μ}
    (h : MeasureTheory.covOp (E := Lp (StrongDual ℝ (TauCeti.W1p0 μU U 2)) 2
        (volume.restrict (Set.Icc t₁ t₂))) μ f' ≤
      MeasureTheory.covOp (E := Lp (StrongDual ℝ (TauCeti.W1p0 μU U 2)) 2
        (volume.restrict (Set.Icc t₁ t₂))) μ f) :
    MeasureTheory.covOp (E := WithLp 2 (Fin d → Lp ℝ 2 (volume.restrict (Set.Icc t₁ t₂)))) μ
        ((dirichletGreenLiftingOp μU U hcoeff hcoercive ψ t₁ t₂).compLp f') ≤
      MeasureTheory.covOp (E := WithLp 2 (Fin d → Lp ℝ 2 (volume.restrict (Set.Icc t₁ t₂)))) μ
        ((dirichletGreenLiftingOp μU U hcoeff hcoercive ψ t₁ t₂).compLp f) := by
  exact covOp_lifting_le (E := Lp (StrongDual ℝ (TauCeti.W1p0 μU U 2)) 2
    (volume.restrict (Set.Icc t₁ t₂))) μ (dirichletGreenLiftingOp μU U hcoeff hcoercive ψ t₁ t₂) h

/-- Stability-set membership for elliptic Dirichlet Green-operator lifted processes. -/
theorem dirichletGreen_mem_stabilitySet (ι : Type*) [Fintype ι]
    (μU : Measure (EuclideanSpace ℝ ι)) [μU.IsAddHaarMeasure]
    (U : Opens (EuclideanSpace ℝ ι))
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {d : ℕ}
    (hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (a x) (b x) (c x)) ⊤
      (μU.restrict (U : Set (EuclideanSpace ℝ ι))))
    (hcoercive : IsCoercive (TauCeti.PDE.energyFormH1L0 (mu := μU) (Omega := U) hcoeff))
    (ψ : Fin d → Lp ℝ 2 (μU.restrict (U : Set (EuclideanSpace ℝ ι))))
    (t₁ t₂ : ℝ)
    {f' f : Lp (Lp (StrongDual ℝ (TauCeti.W1p0 μU U 2)) 2
      (volume.restrict (Set.Icc t₁ t₂))) 2 μ}
    (h : MeasureTheory.covOp (E := Lp (StrongDual ℝ (TauCeti.W1p0 μU U 2)) 2
        (volume.restrict (Set.Icc t₁ t₂))) μ f' ≤
      MeasureTheory.covOp (E := Lp (StrongDual ℝ (TauCeti.W1p0 μU U 2)) 2
        (volume.restrict (Set.Icc t₁ t₂))) μ f) :
    (dirichletGreenLiftingOp μU U hcoeff hcoercive ψ t₁ t₂).compLp f' ∈
      stabilitySet μ ((dirichletGreenLiftingOp μU U hcoeff hcoercive ψ t₁ t₂).compLp f)
        Set.univ := by
  exact mem_stabilitySet_lifting_of_le (E := Lp (StrongDual ℝ (TauCeti.W1p0 μU U 2)) 2
    (volume.restrict (Set.Icc t₁ t₂))) μ (dirichletGreenLiftingOp μU U hcoeff hcoercive ψ t₁ t₂) h
    (Set.mem_univ _)

end CovOpLifting

section LaplacianWitness

/-- Concrete non-vacuity witness on any bounded open domain $U \subset \mathbb{R}^{n+1}$:
Lebesgue `volume` is an additive Haar measure and the Dirichlet Laplacian (`a = 1`, `b = 0`,
`c = 0`) satisfies both the essential-boundedness (`hcoeff`) and coercivity (`hcoercive`)
hypotheses required by `dirichletGreenOp`, `dirichletGreenSpatialOp`, `dirichletGreenLiftingOp`,
`dirichletGreen_covOp_lifting_le`, and `dirichletGreen_mem_stabilitySet`. -/
theorem exists_laplacian_dirichletGreenLiftingOp {n : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hU : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).IsAddHaarMeasure ∧
      ∃ hcoeff : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand
          ((fun _ ↦ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) x)
          ((0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) x)
          ((0 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x)) ⊤
          (volume.restrict (U : Set (EuclideanSpace ℝ (Fin (n + 1))))),
        IsCoercive (TauCeti.PDE.energyFormH1L0 (mu := volume) (Omega := U) hcoeff) := by
  exact ⟨inferInstance,
    TauCeti.PDE.exists_isCoercive_laplacian_of_isBounded (n := n) (Omega := U) hU⟩

end LaplacianWitness

end EllipticDirichletLifting

end Lifting

end Papers.arxiv_2602_03330

end
