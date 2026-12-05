module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Devran Kara, "Reinforcement Learning
   with Function Approximation for Non-Markov Processes", arXiv:2601.00151 (v1),
   https://arxiv.org/abs/2601.00151. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00151.QLearning
public import Mathlib.Probability.Kernel.Composition.MeasureComp

import TauCeti.MeasureTheory.Integral.Bind

/-!
# Greedy-Policy Covariance Dominance and Full-$L^2$ Counterexample (Proposition 5)

Formalizes Section 3.1 (Assumption 6 `IsGreedyCovDominated`, uniform dominance upgrade on finite
spaces, and a genuine-carrier counterexample showing non-contraction of $\Pi T$ on full
$L^2(\pi_{SU})$) of `arXiv:2601.00151v1`, under standard Lean axioms.

## Source correspondence

- `linear_pomdp_arxiv.tex` (`arXiv:2601.00151v1`), Section 3.1
  (`\label{near_opt_exp}`, `\label{sigma_gamma}`, `\label{sigma_star}`, `\label{rest_assmp}`).

## Formalization notes

Proposition 5 states that $\Pi T$ is a contraction on all of $L^2(\pi_{SU})$, which is false
outside $\mathrm{span}(\Phi)$; see `not_contracting_projectedOptQBellman_full_L2` and
`Papers/arxiv-2601.00151/README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2601_00151

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace Matrix

/-! ### Section 3.1: Greedy-Policy Covariance Dominance, Counterexample, and Subspace Contraction -/

section GreedyCovarianceDominance

variable {S U : Type*} [MeasurableSpace S] [MeasurableSpace U] {d : ℕ}

omit [MeasurableSpace U] in
/-- Greedy-policy feature Gram matrix
$\Sigma_\theta := \int_S \Phi(s, \gamma_\theta(s))\Phi(s, \gamma_\theta(s))^\intercal\,
\pi_S(ds)$. -/
noncomputable def greedyFeatureGramMatrix (π_S : Measure S) (φ : Fin d → S × U → ℝ)
    (γSel : EuclideanSpace ℝ (Fin d) → S → U) (θ : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  featureGramMatrix π_S fun i s ↦ φ i (s, γSel θ s)

omit [MeasurableSpace U] in
theorem greedyFeatureGramMatrix_def (π_S : Measure S) (φ : Fin d → S × U → ℝ)
    (γSel : EuclideanSpace ℝ (Fin d) → S → U) (θ : EuclideanSpace ℝ (Fin d)) :
    greedyFeatureGramMatrix π_S φ γSel θ =
      featureGramMatrix π_S fun i s ↦ φ i (s, γSel θ s) := by rfl

omit [MeasurableSpace U] in
@[simp]
theorem greedyFeatureGramMatrix_apply (π_S : Measure S) (φ : Fin d → S × U → ℝ)
    (γSel : EuclideanSpace ℝ (Fin d) → S → U) (θ : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    greedyFeatureGramMatrix π_S φ γSel θ i j =
      ∫ s, φ i (s, γSel θ s) * φ j (s, γSel θ s) ∂π_S := by
  simp [greedyFeatureGramMatrix_def]

/-- Pointwise greedy-policy covariance dominance $\beta^2 \Sigma_\theta < \Sigma_\gamma$ for all
$\theta \in \mathbb{R}^d$ (Assumption 6). -/
def IsGreedyCovDominated (π_SU : Measure (S × U)) (π_S : Measure S) (φ : Fin d → S × U → ℝ)
    (γSel : EuclideanSpace ℝ (Fin d) → S → U) (β : ℝ) : Prop :=
  ∀ θ : EuclideanSpace ℝ (Fin d),
    (featureGramMatrix π_SU φ - (β ^ 2) • greedyFeatureGramMatrix π_S φ γSel θ).PosDef

theorem isGreedyCovDominated_def (π_SU : Measure (S × U)) (π_S : Measure S)
    (φ : Fin d → S × U → ℝ) (γSel : EuclideanSpace ℝ (Fin d) → S → U) (β : ℝ) :
    IsGreedyCovDominated π_SU π_S φ γSel β = ∀ θ : EuclideanSpace ℝ (Fin d),
      (featureGramMatrix π_SU φ - (β ^ 2) • greedyFeatureGramMatrix π_S φ γSel θ).PosDef := by rfl

@[simp]
theorem isGreedyCovDominated_iff {π_SU : Measure (S × U)} {π_S : Measure S}
    {φ : Fin d → S × U → ℝ} {γSel : EuclideanSpace ℝ (Fin d) → S → U} {β : ℝ} :
    IsGreedyCovDominated π_SU π_S φ γSel β ↔ ∀ θ : EuclideanSpace ℝ (Fin d),
      (featureGramMatrix π_SU φ - (β ^ 2) • greedyFeatureGramMatrix π_S φ γSel θ).PosDef := by rfl

/-- Uniform greedy-policy covariance dominance $\beta^2 \Sigma_\theta \le \kappa^2 \Sigma_\gamma$
with contraction factor $\kappa \in [0, 1)$. -/
def IsUniformGreedyCovDominated (π_SU : Measure (S × U)) (π_S : Measure S)
    (φ : Fin d → S × U → ℝ) (γSel : EuclideanSpace ℝ (Fin d) → S → U) (β κ : ℝ) : Prop :=
  0 ≤ κ ∧ κ < 1 ∧ ∀ θ : EuclideanSpace ℝ (Fin d),
    ((κ ^ 2) • featureGramMatrix π_SU φ -
      (β ^ 2) • greedyFeatureGramMatrix π_S φ γSel θ).PosSemidef

theorem isUniformGreedyCovDominated_def (π_SU : Measure (S × U)) (π_S : Measure S)
    (φ : Fin d → S × U → ℝ) (γSel : EuclideanSpace ℝ (Fin d) → S → U) (β κ : ℝ) :
    IsUniformGreedyCovDominated π_SU π_S φ γSel β κ = (0 ≤ κ ∧ κ < 1 ∧
      ∀ θ : EuclideanSpace ℝ (Fin d), ((κ ^ 2) • featureGramMatrix π_SU φ -
        (β ^ 2) • greedyFeatureGramMatrix π_S φ γSel θ).PosSemidef) := by rfl

@[simp]
theorem isUniformGreedyCovDominated_iff {π_SU : Measure (S × U)} {π_S : Measure S}
    {φ : Fin d → S × U → ℝ} {γSel : EuclideanSpace ℝ (Fin d) → S → U} {β κ : ℝ} :
    IsUniformGreedyCovDominated π_SU π_S φ γSel β κ ↔ 0 ≤ κ ∧ κ < 1 ∧
      ∀ θ : EuclideanSpace ℝ (Fin d), ((κ ^ 2) • featureGramMatrix π_SU φ -
        (β ^ 2) • greedyFeatureGramMatrix π_S φ γSel θ).PosSemidef := by rfl

theorem norm_sq_toLp {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hf : MemLp f 2 μ) : ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun x hx ↦ by simp [hx, sq])

theorem integrable_finset_sum_fun {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset ι) {g : ι → X → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, g i x) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

theorem integral_finset_sum_fun {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset ι) {g : ι → X → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    ∫ x, ∑ i ∈ s, g i x ∂μ = ∑ i ∈ s, ∫ x, g i x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hg a (Finset.mem_insert_self a s))
      (integrable_finset_sum_fun s fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

private lemma integrable_bdd_of_measurable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {g : X → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hC x)

private lemma isHermitian_featureGramMatrix {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (ψ : Fin d → X → ℝ) : (featureGramMatrix μ ψ).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, featureGramMatrix_apply, mul_comm]

theorem dotProduct_featureGramMatrix {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {ψ : Fin d → X → ℝ} (hψ : IsUnitBoundedBasis ψ) (x : Fin d → ℝ) :
    star x ⬝ᵥ (featureGramMatrix μ ψ *ᵥ x) =
      ∫ z, (linearApprox ψ (WithLp.toLp 2 x) z) ^ 2 ∂μ := by
  have hint : ∀ i j : Fin d, Integrable (fun z ↦ (x i * x j) * (ψ i z * ψ j z)) μ := fun i j ↦
    integrable_bdd_of_measurable
      (measurable_const.mul
        (((isUnitBoundedBasis_iff.mp hψ).1 i).mul ((isUnitBoundedBasis_iff.mp hψ).1 j)))
      fun z ↦ by
        rw [abs_mul, abs_mul, abs_mul]
        have h1 := mul_le_mul ((isUnitBoundedBasis_iff.mp hψ).2 i z)
          ((isUnitBoundedBasis_iff.mp hψ).2 j z) (abs_nonneg _) zero_le_one
        exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          (h1.trans_eq (one_mul 1))
  have hrow : ∀ i : Fin d, x i * (∑ j : Fin d, featureGramMatrix μ ψ i j * x j) =
      ∫ z, ∑ j : Fin d, (x i * x j) * (ψ i z * ψ j z) ∂μ := fun i ↦ by
    have hsum : x i * (∑ j : Fin d, featureGramMatrix μ ψ i j * x j) =
        ∑ j : Fin d, ∫ z, (x i * x j) * (ψ i z * ψ j z) ∂μ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [featureGramMatrix_apply]
      calc x i * ((∫ z, ψ i z * ψ j z ∂μ) * x j)
        _ = (x i * x j) * ∫ z, ψ i z * ψ j z ∂μ := by ring
        _ = ∫ z, (x i * x j) * (ψ i z * ψ j z) ∂μ := (integral_const_mul _ _).symm
    rw [hsum, ← integral_finset_sum_fun _ fun j _ ↦ hint i j]
  simp only [dotProduct, Matrix.mulVec, star_trivial, hrow]
  rw [← integral_finset_sum_fun _ fun i _ ↦ integrable_finset_sum_fun _ fun j _ ↦ hint i j]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [linearApprox_eq_sum, sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma posSemidef_featureGramMatrix {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {ψ : Fin d → X → ℝ} (hψ : IsUnitBoundedBasis ψ) :
    (featureGramMatrix μ ψ).PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_featureGramMatrix μ ψ) fun x ↦ by
    rw [dotProduct_featureGramMatrix μ hψ x]
    exact integral_nonneg fun _ ↦ sq_nonneg _

private lemma isHermitian_smul_sub {M₁ M₂ : Matrix (Fin d) (Fin d) ℝ}
    (h₁ : M₁.IsHermitian) (h₂ : M₂.IsHermitian) (a b : ℝ) : (a • M₁ - b • M₂).IsHermitian := by
  ext i j
  have e₁ : M₁ j i = M₁ i j := by simpa using h₁.apply i j
  have e₂ : M₂ j i = M₂ i j := by simpa using h₂.apply i j
  simp [Matrix.conjTranspose_apply, e₁, e₂]

theorem isUnitBoundedBasis_greedy {φ : Fin d → S × U → ℝ} (hφ : IsUnitBoundedBasis φ)
    {g : S → U} (hg : Measurable g) :
    IsUnitBoundedBasis (fun i s ↦ φ i (s, g s)) :=
  isUnitBoundedBasis_iff.mpr
    ⟨fun i ↦ ((isUnitBoundedBasis_iff.mp hφ).1 i).comp (measurable_id.prodMk hg),
      fun i s ↦ (isUnitBoundedBasis_iff.mp hφ).2 i (s, g s)⟩

/-- On finite state-action spaces $S, U$, pointwise `IsGreedyCovDominated` automatically implies
`IsUniformGreedyCovDominated` for some uniform contraction factor $\kappa \in [0, 1)$, since the
greedy policy $\gamma_\theta : S \to U$ ranges over finitely many deterministic policies. -/
theorem IsGreedyCovDominated.exists_isUniformGreedyCovDominated [Finite S] [Finite U]
    {π_SU : Measure (S × U)} [IsFiniteMeasure π_SU] {π_S : Measure S} [IsFiniteMeasure π_S]
    {φ : Fin d → S × U → ℝ} (hφ : IsUnitBoundedBasis φ)
    {γSel : EuclideanSpace ℝ (Fin d) → S → U} (hγ : IsGreedySelector φ γSel)
    {β : ℝ} (hDom : IsGreedyCovDominated π_SU π_S φ γSel β) :
    ∃ κ ∈ Set.Ico (0 : ℝ) 1, IsUniformGreedyCovDominated π_SU π_S φ γSel β κ := by
  classical
  let _ := Fintype.ofFinite S
  let _ := Fintype.ofFinite U
  have hDom' := isGreedyCovDominated_iff.mp hDom
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨0, ⟨le_rfl, zero_lt_one⟩, isUniformGreedyCovDominated_iff.mpr ⟨le_rfl, zero_lt_one,
      fun θ ↦ Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
        (isHermitian_smul_sub (isHermitian_featureGramMatrix π_SU φ)
          (isHermitian_featureGramMatrix π_S _) _ _)
        fun x ↦ by simp [Subsingleton.elim x 0]⟩⟩
  · let i₀ : Fin d := ⟨0, hd⟩
    let S₁ : Set (EuclideanSpace ℝ (Fin d)) := Metric.sphere 0 1
    have hS₁_comp : IsCompact S₁ := isCompact_sphere 0 1
    have hS₁_ne : S₁.Nonempty := ⟨WithLp.toLp 2 (Pi.single i₀ 1), by
      simp only [S₁, Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro h; exact False.elim (h (Finset.mem_univ i₀))⟩
    let Mγ := featureGramMatrix π_SU φ
    have hM₀_nn : ∀ y : Fin d → ℝ,
        0 ≤ star y ⬝ᵥ (((β ^ 2) • greedyFeatureGramMatrix π_S φ γSel 0) *ᵥ y) := fun y ↦ by
      simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      have hgy := posSemidef_featureGramMatrix π_S
        (isUnitBoundedBasis_greedy hφ ((isGreedySelector_iff.mp hγ).1 0))
      exact mul_nonneg (sq_nonneg β) (hgy.dotProduct_mulVec_nonneg y)
    have hMγ_pos : ∀ v : EuclideanSpace ℝ (Fin d), v ≠ 0 → 0 < star v.ofLp ⬝ᵥ (Mγ *ᵥ v.ofLp) := by
      intro v hv
      have hv' : v.ofLp ≠ 0 := fun h0 ↦ hv ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).injective h0)
      have h1 := (hDom' 0).dotProduct_mulVec_pos hv'
      have h2 := hM₀_nn v.ofLp
      have hadd : star v.ofLp ⬝ᵥ ((Mγ - (β ^ 2) • greedyFeatureGramMatrix π_S φ γSel 0) *ᵥ v.ofLp) +
          star v.ofLp ⬝ᵥ (((β ^ 2) • greedyFeatureGramMatrix π_S φ γSel 0) *ᵥ v.ofLp) =
          star v.ofLp ⬝ᵥ (Mγ *ᵥ v.ofLp) := by simp [Matrix.sub_mulVec, dotProduct_sub]
      linarith
    have hquad_cont : ∀ M : Matrix (Fin d) (Fin d) ℝ,
        Continuous fun v : EuclideanSpace ℝ (Fin d) ↦ star v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := fun M ↦ by
      simp only [dotProduct, Matrix.mulVec, star_trivial]
      fun_prop
    let Gset : Finset (S → U) := Finset.univ.filter fun g ↦ ∃ θ, γSel θ = g
    have hG_ne : Gset.Nonempty := ⟨γSel 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, rfl⟩⟩
    have hex_g : ∀ g ∈ Gset, ∃ m_g : ℝ, m_g < 1 ∧ ∀ θ : EuclideanSpace ℝ (Fin d), γSel θ = g →
        ∀ v ∈ S₁, star v.ofLp ⬝ᵥ (((β ^ 2) • greedyFeatureGramMatrix π_S φ γSel θ) *ᵥ v.ofLp) ≤
          m_g * (star v.ofLp ⬝ᵥ (Mγ *ᵥ v.ofLp)) := by
      intro g hg
      obtain ⟨_, θ_g, rfl⟩ := Finset.mem_filter.mp hg
      let Mθ := (β ^ 2) • greedyFeatureGramMatrix π_S φ γSel θ_g
      let q : EuclideanSpace ℝ (Fin d) → ℝ :=
        fun v ↦ (star v.ofLp ⬝ᵥ (Mθ *ᵥ v.ofLp)) / (star v.ofLp ⬝ᵥ (Mγ *ᵥ v.ofLp))
      have hq_cont : ContinuousOn q S₁ := (hquad_cont Mθ).continuousOn.div
        (hquad_cont Mγ).continuousOn fun v hv ↦
          (hMγ_pos v (by intro h0; simp [S₁, h0] at hv)).ne'
      obtain ⟨v_max, hv_in, hv_max⟩ := hS₁_comp.exists_isMaxOn hS₁_ne hq_cont
      refine ⟨q v_max, ?_, fun θ hθ v hv ↦ ?_⟩
      · have hv_ne : v_max ≠ 0 := by intro h0; simp [S₁, h0] at hv_in
        have hv' : v_max.ofLp ≠ 0 :=
          fun h0 ↦ hv_ne ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).injective h0)
        have hpos_den := hMγ_pos v_max hv_ne
        have hpos_diff := (hDom' θ_g).dotProduct_mulVec_pos hv'
        have hsub : star v_max.ofLp ⬝ᵥ ((Mγ - Mθ) *ᵥ v_max.ofLp) =
            star v_max.ofLp ⬝ᵥ (Mγ *ᵥ v_max.ofLp) - star v_max.ofLp ⬝ᵥ (Mθ *ᵥ v_max.ofLp) := by
          simp [Matrix.sub_mulVec, dotProduct_sub]
        exact (div_lt_one hpos_den).mpr (by linarith)
      · have hsame : greedyFeatureGramMatrix π_S φ γSel θ =
            greedyFeatureGramMatrix π_S φ γSel θ_g := by simp [greedyFeatureGramMatrix_def, hθ]
        rw [hsame]
        exact (div_le_iff₀ (hMγ_pos v (by intro h0; simp [S₁, h0] at hv))).mp (hv_max hv)
    choose m_fn hm_lt hm_le using fun (g : Gset) ↦ hex_g g.1 g.2
    have hGsub_ne : (Finset.univ : Finset Gset).Nonempty :=
      let ⟨g₀, hg₀⟩ := hG_ne; ⟨⟨g₀, hg₀⟩, Finset.mem_univ _⟩
    let M_max : ℝ := Finset.univ.sup' hGsub_ne m_fn
    let c : ℝ := max 0 M_max
    have hc₀ : 0 ≤ c := le_max_left 0 M_max
    have hc₁ : c < 1 := max_lt zero_lt_one ((Finset.sup'_lt_iff hGsub_ne).mpr fun g _ ↦ hm_lt g)
    have hsqrt_lt : √c < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hc₀ hc₁
    refine ⟨√c, ⟨Real.sqrt_nonneg c, hsqrt_lt⟩,
      isUniformGreedyCovDominated_iff.mpr ⟨Real.sqrt_nonneg c, hsqrt_lt, fun θ ↦ ?_⟩⟩
    rw [Real.sq_sqrt hc₀]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_smul_sub (isHermitian_featureGramMatrix π_SU φ)
        (isHermitian_featureGramMatrix π_S _) c (β ^ 2)) fun x ↦ ?_
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
      have hn_pos : 0 < ‖v‖ := norm_pos_iff.mpr fun h0 ↦ hx (congrArg WithLp.ofLp h0)
      let u : EuclideanSpace ℝ (Fin d) := ‖v‖⁻¹ • v
      have hu_in : u ∈ S₁ := by simp [S₁, u, norm_smul, inv_mul_cancel₀ hn_pos.ne']
      let gθ : Gset := ⟨γSel θ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, θ, rfl⟩⟩
      have hm_c : m_fn gθ ≤ c :=
        (Finset.le_sup' m_fn (Finset.mem_univ gθ)).trans (le_max_right 0 M_max)
      have h_u' : star u.ofLp ⬝ᵥ (((β ^ 2) • greedyFeatureGramMatrix π_S φ γSel θ) *ᵥ u.ofLp) ≤
          c * (star u.ofLp ⬝ᵥ (Mγ *ᵥ u.ofLp)) :=
        (hm_le gθ θ rfl u hu_in).trans (mul_le_mul_of_nonneg_right hm_c
          ((posSemidef_featureGramMatrix π_SU hφ).dotProduct_mulVec_nonneg u.ofLp))
      have hv_eq : x = ‖v‖ • u.ofLp := by
        ext i; change x i = ‖v‖ * (‖v‖⁻¹ * x i)
        rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
      rw [hv_eq]
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul, dotProduct_sub,
        dotProduct_smul, star_trivial, smul_dotProduct, smul_eq_mul]
      simp only [Mγ, Matrix.smul_mulVec, dotProduct_smul, star_trivial, smul_eq_mul] at h_u'
      nlinarith [sq_nonneg ‖v‖]

/-- Proposition 5 Counterexample on full $L^2(\pi_{SU})$: on genuine Borel carriers $S =
\mathrm{Fin}\,1$, $U = \mathrm{Bool}$, $d = 1$, there exist probability measures $\pi_{SU},
\pi_S$, Markov kernel $\eta$, discount $\beta = 1/2 \in (0, 1)$, unit-bounded $L^2$-independent
basis $\phi \equiv 1$, greedy selector $\gamma_\theta$, and functions $f, g \in L^2(\pi_{SU})$
satisfying all standing and Assumption 6 hypotheses while $\|\Pi T f - \Pi T g\|_2 = 2\|f - g\|_2
> \|f - g\|_2$. -/
theorem not_contracting_projectedOptQBellman_full_L2 :
    ∃ (π_SU : Measure (Fin 1 × Bool)) (π_S : Measure (Fin 1)) (c : Fin 1 → Bool → ℝ)
      (η : Kernel (Fin 1 × Bool) (Fin 1)) (φ : Fin 1 → Fin 1 × Bool → ℝ)
      (hφ : IsUnitBoundedBasis φ) (γSel : EuclideanSpace ℝ (Fin 1) → Fin 1 → Bool) (β : ℝ)
      (_ : IsProbabilityMeasure π_SU) (_ : IsProbabilityMeasure π_S) (_ : IsMarkovKernel η)
      (T_L2 : Lp ℝ 2 π_SU → Lp ℝ 2 π_SU) (f g : Lp ℝ 2 π_SU),
      π_SU.map Prod.fst = π_S ∧ η ∘ₘ π_SU = π_S ∧ 0 < β ∧ β < 1 ∧
      IsBasisL2Independent π_SU φ ∧ IsGreedySelector φ γSel ∧
      IsGreedyCovDominated π_SU π_S φ γSel β ∧
      (∀ h : Lp ℝ 2 π_SU, ∀ᵐ su ∂π_SU, T_L2 h su = optQBellmanFun c η β h su) ∧
      f ≠ g ∧
      ‖featureProj π_SU hφ (T_L2 f) - featureProj π_SU hφ (T_L2 g)‖ = 2 * ‖f - g‖ ∧
      ¬ ∃ K : ℝ≥0, K < 1 ∧ ContractingWith K (fun h ↦ featureProj π_SU hφ (T_L2 h)) := by
  let w₀ : ℝ≥0 := 15 / 16
  let w₁ : ℝ≥0 := 1 / 16
  let π_SU : Measure (Fin 1 × Bool) :=
    w₀ • Measure.dirac ((0 : Fin 1), false) + w₁ • Measure.dirac ((0 : Fin 1), true)
  let π_S : Measure (Fin 1) := Measure.dirac 0
  let c : Fin 1 → Bool → ℝ := fun _ _ ↦ 0
  let η : Kernel (Fin 1 × Bool) (Fin 1) := Kernel.const (Fin 1 × Bool) π_S
  let φ : Fin 1 → Fin 1 × Bool → ℝ := fun _ _ ↦ 1
  have hφ : IsUnitBoundedBasis φ :=
    isUnitBoundedBasis_iff.mpr ⟨fun _ ↦ measurable_const, fun _ _ ↦ by simp [φ]⟩
  let γSel : EuclideanSpace ℝ (Fin 1) → Fin 1 → Bool := fun _ _ ↦ false
  let β : ℝ := 1 / 2
  have hw_sum : w₀ + w₁ = 1 := by ext; push_cast [w₀, w₁]; norm_num
  have hprob_SU : IsProbabilityMeasure π_SU := by
    refine ⟨?_⟩
    simp only [π_SU, add_apply, Measure.coe_nnreal_smul_apply, Measure.dirac_apply' _ .univ,
      Set.indicator_univ, Pi.one_apply, mul_one, ← ENNReal.coe_add, hw_sum, ENNReal.coe_one]
  have hprob_S : IsProbabilityMeasure π_S := Measure.dirac.isProbabilityMeasure
  have hint_SU : ∀ q : Fin 1 × Bool → ℝ,
      ∫ su, q su ∂π_SU = (15 / 16 : ℝ) * q (0, false) + (1 / 16 : ℝ) * q (0, true) := by
    intro q
    rw [integral_add_measure Integrable.of_finite Integrable.of_finite]
    simp [integral_smul_nnreal_measure, NNReal.smul_def, w₀, w₁]
  have hae_eq : ∀ q₁ q₂ : Fin 1 × Bool → ℝ, (q₁ =ᵐ[π_SU] q₂) → ∀ su, q₁ su = q₂ su := by
    intro q₁ q₂ h su
    by_contra hne
    have hle := (measure_mono (Set.singleton_subset_iff.mpr hne)).trans_eq (ae_iff.mp h)
    rw [nonpos_iff_eq_zero] at hle
    rcases su with ⟨i, b⟩; fin_cases i; cases b <;> simp [π_SU, w₀, w₁] at hle
  have hmem : ∀ q : Fin 1 × Bool → ℝ, MemLp q 2 π_SU := fun q ↦
    MemLp.of_bound (Measurable.of_discrete (f := q)).aestronglyMeasurable
      (|q (0, false)| + |q (0, true)|) (Filter.Eventually.of_forall fun ⟨i, b⟩ ↦ by
        fin_cases i; cases b <;> simp [Real.norm_eq_abs])
  let T_L2 : Lp ℝ 2 π_SU → Lp ℝ 2 π_SU :=
    fun h ↦ (hmem (optQBellmanFun c η β h)).toLp (optQBellmanFun c η β h)
  let f_raw : Fin 1 × Bool → ℝ := fun su ↦ if su.2 then -1 else 0
  let f : Lp ℝ 2 π_SU := (hmem f_raw).toLp f_raw
  let g : Lp ℝ 2 π_SU := 0
  have hf_val : ∀ su, f su = f_raw su := hae_eq _ _ (hmem f_raw).coeFn_toLp
  have hg_val : ∀ su, g su = 0 := hae_eq _ _ (Lp.coeFn_zero ℝ 2 π_SU)
  have hfg_norm : ‖f - g‖ = 1 / 4 := by
    have hsq : ‖f - g‖ ^ 2 = (1 / 4 : ℝ) ^ 2 := by
      rw [sub_zero, show f = (hmem f_raw).toLp f_raw from rfl, norm_sq_toLp, hint_SU]
      simp [f_raw]; norm_num
    nlinarith [norm_nonneg (f - g)]
  let θf : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (-1 / 2 : ℝ)
  have hP_norm : ‖featureProj π_SU hφ (T_L2 f) - featureProj π_SU hφ (T_L2 g)‖ = 1 / 2 := by
    have hTf_fun : optQBellmanFun c η β f = linearApprox φ θf := by
      ext su; rw [optQBellmanFun_apply, linearApprox_eq_sum]
      simp [c, η, π_S, β, hf_val, f_raw, θf, φ]; norm_num
    have hTg_fun : optQBellmanFun c η β g = linearApprox φ 0 := by
      ext su; rw [optQBellmanFun_apply, linearApprox_eq_sum]
      simp [c, η, π_S, β, hg_val, φ]
    have hTf : T_L2 f = featureToLp π_SU hφ θf := by
      rw [featureToLp_apply]
      exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall (congr_fun hTf_fun))
    have hTg : T_L2 g = featureToLp π_SU hφ 0 := by
      rw [featureToLp_apply]
      exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall (congr_fun hTg_fun))
    have hPf : featureProj π_SU hφ (T_L2 f) = featureToLp π_SU hφ θf := by
      rw [hTf, featureProj_def, Submodule.starProjection_eq_self_iff, featureSubspace_def]
      exact ⟨θf, rfl⟩
    have hPg : featureProj π_SU hφ (T_L2 g) = 0 := by rw [hTg, map_zero, map_zero]
    rw [hPf, hPg, sub_zero]
    have hP_sq : ‖featureToLp π_SU hφ θf‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [featureToLp_apply, norm_sq_toLp, hint_SU]
      simp_rw [linearApprox_eq_sum]; simp [θf, φ]; norm_num
    nlinarith [norm_nonneg (featureToLp π_SU hφ θf)]
  refine ⟨π_SU, π_S, c, η, φ, hφ, γSel, β, hprob_SU, hprob_S, inferInstance, T_L2, f, g,
    ?_, ?_, by norm_num [β], by norm_num [β], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext s hs
    by_cases h0 : (0 : Fin 1) ∈ s <;>
      simp [π_SU, π_S, Measure.map_apply measurable_fst hs, h0, ← ENNReal.coe_add, hw_sum]
  · simp [η, π_S, measure_univ]
  · rw [isBasisL2Independent_iff]
    have hG : featureGramMatrix π_SU φ = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [featureGramMatrix_apply, φ, hint_SU]; norm_num
    rw [hG]; exact isUnit_one
  · refine isGreedySelector_iff.mpr ⟨fun _ ↦ measurable_const, fun θ s ↦ ?_⟩
    simp_rw [linearApprox_eq_sum]
    simp [φ]
  · refine isGreedyCovDominated_iff.mpr fun θ ↦ ?_
    have hM : featureGramMatrix π_SU φ - (β ^ 2) • greedyFeatureGramMatrix π_S φ γSel θ =
        Matrix.diagonal (fun _ : Fin 1 ↦ (3 / 4 : ℝ)) := by
      ext i j; fin_cases i; fin_cases j
      simp [featureGramMatrix_apply, greedyFeatureGramMatrix_apply, φ, π_S, β, hint_SU]; norm_num
    rw [hM]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (by ext i j; simp [Matrix.diagonal_apply, eq_comm]) fun x hx ↦ ?_
    have hx0 : 0 < x 0 * x 0 :=
      mul_self_pos.mpr fun h0 ↦ hx (funext fun i ↦ by fin_cases i; exact h0)
    simp only [dotProduct, Matrix.mulVec_diagonal, star_trivial, Fin.sum_univ_one]
    linarith
  · intro h; exact (hmem (optQBellmanFun c η β h)).coeFn_toLp
  · intro h_eq; rw [h_eq, sub_self, norm_zero] at hfg_norm; norm_num at hfg_norm
  · rw [hP_norm, hfg_norm]; norm_num
  · rintro ⟨K, hK₁, hContr⟩
    have hlip := hContr.2.dist_le_mul f g
    rw [dist_eq_norm, dist_eq_norm, hP_norm, hfg_norm] at hlip
    have hK_lt : (K : ℝ) < 1 := NNReal.coe_lt_coe.mpr hK₁
    linarith


end GreedyCovarianceDominance

end Papers.arxiv_2601_00151
