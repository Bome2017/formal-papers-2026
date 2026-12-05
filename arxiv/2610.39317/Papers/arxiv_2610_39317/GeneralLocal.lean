module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Yue, "Linear hereditary
   quasirandomness", arXiv:2610.39317, https://arxiv.org/abs/2610.39317. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_39317.EdgeSubstitution

/-!
# Marginal Inversion, Composed Correction, and the General Local Estimate

Explicit inversion of the single-edge marginal operator (`lem:marginalinverse`), multi-edge
selected-edge expansion of the averaged two-root density (`eq:general-two-root`), cut-norm bound
for the composed correction operator `\mathcal{A}_U^2 U` via edge substitution
(`lem:squaredcorrection`), and the general local kernel estimate (`prop:general-local`) from
Jun Yue's *"Linear hereditary quasirandomness"* (`arXiv:2610.39317`).

## Main declarations

* `Papers.«arxiv-2610.39317».marginalL`, `Papers.«arxiv-2610.39317».marginalP`,
  `Papers.«arxiv-2610.39317».marginalP_marginalL`,
  `Papers.«arxiv-2610.39317».kernelCutNorm_marginalP_le`,
  `Papers.«arxiv-2610.39317».lemma_marginalinverse`: Single-edge marginal combination
  `\mathcal{L}_r`, explicit left inverse `\mathcal{P}_r`, identity
  `\mathcal{P}_r \mathcal{L}_r = I`, and uniform cut-norm bound `‖\mathcal{P}_r K‖_□ ≤ 4 ‖K‖_□`.
* `Papers.«arxiv-2610.39317».multiEdgeFinsets`, `Papers.«arxiv-2610.39317».selectedOrientedEdge`,
  `Papers.«arxiv-2610.39317».singleEdgeGamma`, `Papers.«arxiv-2610.39317».multiEdgeMap`,
  `Papers.«arxiv-2610.39317».avgRootedTwoDensity_eq_marginalL_add_multiEdgeMap`: Canonical oriented
  edge selection on multi-edge subsets, multi-edge linear map `\mathcal{B}_U`, and exact two-root
  expansion `M_H = γ \mathcal{L}_r U + \mathcal{B}_U U`.
* `Papers.«arxiv-2610.39317».correctionMap`, `Papers.«arxiv-2610.39317».correctionOpConst`,
  `Papers.«arxiv-2610.39317».kernelCutNorm_correctionMap_le`,
  `Papers.«arxiv-2610.39317».squaredCorrectionConst`,
  `Papers.«arxiv-2610.39317».kernelCutNorm_correctionMap_self_le`,
  `Papers.«arxiv-2610.39317».lemma_squaredcorrection`: Correction operator
  `\mathcal{A}_U = γ⁻¹ \mathcal{P}_r \mathcal{B}_U`, operator cut-norm bound, and composed
  correction bound for `\mathcal{A}_U^2 U`.
* `Papers.«arxiv-2610.39317».generalLocalConst`,
  `Papers.«arxiv-2610.39317».proposition_general_local`: Explicit constant `c_H ≥ 1` and general
  local cut-norm bound `‖W - p‖_□ ≤ L(H, p) (def_{H,p}(W) + ‖W - p‖_□^{5/4})`.

## Source correspondence

Proposition `prop:general-local` (Section 3) and Lemmas `lem:marginalinverse`,
`eq:general-two-root`, and `lem:squaredcorrection` (Section 3.3) of
`linear_quasirandomness_clean.tex`.
-/

public section

namespace Papers.arxiv_2610_39317

open MeasureTheory ProbabilityTheory TauCeti.DenseGraphLimits

section MarginalInversion

/-- Single-edge marginal combination `\mathcal{L}_r X` on real kernels. -/
noncomputable def marginalL {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (r : ℕ)
    (X : Ω → Ω → ℝ) (x y : Ω) : ℝ :=
  X x y + ((r : ℝ) - 2) * (marginX μ X x y + marginY μ X x y) +
    ((r : ℝ) - 2) * ((r : ℝ) - 3) / 2 * avgKernel μ X x y

theorem marginalL_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (r : ℕ)
    (X : Ω → Ω → ℝ) (x y : Ω) :
    marginalL μ r X x y =
      X x y + ((r : ℝ) - 2) * (marginX μ X x y + marginY μ X x y) +
        ((r : ℝ) - 2) * ((r : ℝ) - 3) / 2 * avgKernel μ X x y := by rfl

@[simp]
theorem marginalL_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (r : ℕ)
    (X : Ω → Ω → ℝ) (x y : Ω) :
    marginalL μ r X x y =
      X x y + ((r : ℝ) - 2) * (marginX μ X x y + marginY μ X x y) +
        ((r : ℝ) - 2) * ((r : ℝ) - 3) / 2 * avgKernel μ X x y := by rfl

/-- Marginal-removal inverse operator `\mathcal{P}_r K` on real kernels. -/
noncomputable def marginalP {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (r : ℕ)
    (K : Ω → Ω → ℝ) (x y : Ω) : ℝ :=
  K x y - ((r : ℝ) - 2) / ((r : ℝ) - 1) * (marginX μ K x y + marginY μ K x y) +
    ((r : ℝ) - 2) / (r : ℝ) * avgKernel μ K x y

theorem marginalP_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (r : ℕ)
    (K : Ω → Ω → ℝ) (x y : Ω) :
    marginalP μ r K x y =
      K x y - ((r : ℝ) - 2) / ((r : ℝ) - 1) * (marginX μ K x y + marginY μ K x y) +
        ((r : ℝ) - 2) / (r : ℝ) * avgKernel μ K x y := by rfl

@[simp]
theorem marginalP_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (r : ℕ)
    (K : Ω → Ω → ℝ) (x y : Ω) :
    marginalP μ r K x y =
      K x y - ((r : ℝ) - 2) / ((r : ℝ) - 1) * (marginX μ K x y + marginY μ K x y) +
        ((r : ℝ) - 2) / (r : ℝ) * avgKernel μ K x y := by rfl

/-- Scalar homogeneity of `marginalP`. -/
theorem marginalP_smul {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (r : ℕ) (α : ℝ) (K : Ω → Ω → ℝ) (x y : Ω) :
    marginalP μ r (fun u v ↦ α * K u v) x y = α * marginalP μ r K x y := by
  simp only [marginalP_apply, marginX_apply, marginY_apply, avgKernel_apply, integral_const_mul]
  ring

/-- `marginalP` vanishes on the identically zero kernel. -/
theorem marginalP_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (r : ℕ) (x y : Ω) :
    marginalP μ r (fun _ _ ↦ 0) x y = 0 := by
  simp [marginalP_apply]

variable {Ω : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  (μ : Measure Ω) [IsProbabilityMeasure μ]

private lemma marginX_add (K L : Ω → Ω → ℝ) (x y : Ω) :
    marginX μ (fun u v ↦ K u v + L u v) x y = marginX μ K x y + marginX μ L x y := by
  simp only [marginX_apply]; exact integral_add Integrable.of_finite Integrable.of_finite

private lemma marginY_add (K L : Ω → Ω → ℝ) (x y : Ω) :
    marginY μ (fun u v ↦ K u v + L u v) x y = marginY μ K x y + marginY μ L x y := by
  simp only [marginY_apply]; exact integral_add Integrable.of_finite Integrable.of_finite

private lemma avgKernel_add (K L : Ω → Ω → ℝ) (x y : Ω) :
    avgKernel μ (fun u v ↦ K u v + L u v) x y = avgKernel μ K x y + avgKernel μ L x y := by
  simp only [avgKernel_apply]; exact integral_add Integrable.of_finite Integrable.of_finite

/-- Additivity of `marginalP`. -/
theorem marginalP_add (r : ℕ) (K L : Ω → Ω → ℝ) (x y : Ω) :
    marginalP μ r (fun u v ↦ K u v + L u v) x y =
      marginalP μ r K x y + marginalP μ r L x y := by
  simp only [marginalP_apply, marginX_add μ, marginY_add μ, avgKernel_add μ]
  ring

/-- For every `r ≥ 2`, `marginalP μ r` is a left inverse to `marginalL μ r` on real kernels. -/
theorem marginalP_marginalL {r : ℕ} (hr : 2 ≤ r) (X : Ω → Ω → ℝ) :
    marginalP μ r (marginalL μ r X) = X := by
  let _ : Fintype Ω := Fintype.ofFinite Ω
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := Nat.ofNat_le_cast.mpr hr
  have hr0 : (r : ℝ) ≠ 0 := by linarith
  have hr1 : (r : ℝ) - 1 ≠ 0 := by linarith
  ext x y
  have hprod_eq : ∀ G : Ω → Ω → ℝ,
      (∫ p : Ω × Ω, G p.1 p.2 ∂(μ.prod μ)) = ∫ u, ∫ v, G u v ∂μ ∂μ := fun G ↦
    integral_prod (fun p : Ω × Ω ↦ G p.1 p.2) Integrable.of_finite
  have hprod_symm : ∀ G : Ω → Ω → ℝ,
      (∫ p : Ω × Ω, G p.1 p.2 ∂(μ.prod μ)) = ∫ v, ∫ u, G u v ∂μ ∂μ := fun G ↦
    integral_prod_symm (fun p : Ω × Ω ↦ G p.1 p.2) Integrable.of_finite
  have hL : marginalL μ r X = fun u v ↦
      (X u v + ((r : ℝ) - 2) * (marginX μ X u v + marginY μ X u v)) +
        (((r : ℝ) - 2) * ((r : ℝ) - 3) / 2) * avgKernel μ X u v := by
    ext u v; exact marginalL_def μ r X u v
  have hRx_smul : ∀ α (K : Ω → Ω → ℝ) u v,
      marginX μ (fun a b ↦ α * K a b) u v = α * marginX μ K u v :=
    fun _ _ _ _ ↦ by simp [marginX_apply, integral_const_mul]
  have hRy_smul : ∀ α (K : Ω → Ω → ℝ) u v,
      marginY μ (fun a b ↦ α * K a b) u v = α * marginY μ K u v :=
    fun _ _ _ _ ↦ by simp [marginY_apply, integral_const_mul]
  have hJ_smul : ∀ α (K : Ω → Ω → ℝ) u v,
      avgKernel μ (fun a b ↦ α * K a b) u v = α * avgKernel μ K u v :=
    fun _ _ _ _ ↦ by simp [avgKernel_apply, integral_const_mul]
  have hRx : marginX μ (marginalL μ r X) x y =
      marginX μ X x y + ((r : ℝ) - 2) * (marginX μ X x y + avgKernel μ X x y) +
        (((r : ℝ) - 2) * ((r : ℝ) - 3) / 2) * avgKernel μ X x y := by
    rw [hL, marginX_add μ, marginX_add μ, hRx_smul, marginX_add μ, hRx_smul]
    simp [marginX_apply, marginY_apply, avgKernel_apply, hprod_symm X, probReal_univ]
  have hRy : marginY μ (marginalL μ r X) x y =
      marginY μ X x y + ((r : ℝ) - 2) * (avgKernel μ X x y + marginY μ X x y) +
        (((r : ℝ) - 2) * ((r : ℝ) - 3) / 2) * avgKernel μ X x y := by
    rw [hL, marginY_add μ, marginY_add μ, hRy_smul, marginY_add μ, hRy_smul]
    simp [marginX_apply, marginY_apply, avgKernel_apply, hprod_eq X, probReal_univ]
  have hJ : avgKernel μ (marginalL μ r X) x y =
      avgKernel μ X x y + ((r : ℝ) - 2) * (avgKernel μ X x y + avgKernel μ X x y) +
        (((r : ℝ) - 2) * ((r : ℝ) - 3) / 2) * avgKernel μ X x y := by
    rw [hL, avgKernel_add μ, avgKernel_add μ, hJ_smul, avgKernel_add μ, hJ_smul]
    have h1 : avgKernel μ (marginX μ X) x y = avgKernel μ X x y := by
      rw [avgKernel_apply, hprod_eq (marginX μ X), avgKernel_apply, hprod_eq X]
      simp [marginX_apply, probReal_univ]
    have h2 : avgKernel μ (marginY μ X) x y = avgKernel μ X x y := by
      rw [avgKernel_apply, hprod_symm (marginY μ X), avgKernel_apply, hprod_symm X]
      simp [marginY_apply, probReal_univ]
    rw [h1, h2]
    simp [avgKernel_apply, probReal_univ]
  rw [marginalP_apply, hRx, hRy, hJ, marginalL_apply]
  field_simp
  ring

private lemma kernelCutNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → Ω → Ω → ℝ) :
    kernelCutNorm μ (fun x y ↦ ∑ i ∈ s, f i x y) ≤ ∑ i ∈ s, kernelCutNorm μ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : kernelCutNorm μ (fun _ _ : Ω ↦ (0 : ℝ)) = 0 :=
      le_antisymm (kernelCutNorm_le_of_abs_le μ (C := 0) fun _ _ ↦ by simp)
        (kernelCutNorm_nonneg μ _)
    simpa using h0.le
  | insert i s hi ih =>
    have hrew : (fun x y ↦ ∑ j ∈ insert i s, f j x y) =
        fun x y ↦ f i x y + ∑ j ∈ s, f j x y := by
      ext x y; exact Finset.sum_insert hi
    rw [hrew, Finset.sum_insert hi]
    exact (kernelCutNorm_add_le μ _ _).trans (add_le_add le_rfl ih)

private lemma kernelCutNorm_four_combo_le {r : ℕ} (hr : 2 ≤ r) {B : ℝ} (hB0 : 0 ≤ B)
    (K₁ K₂ K₃ K₄ : Ω → Ω → ℝ) (h1 : kernelCutNorm μ K₁ ≤ B) (h2 : kernelCutNorm μ K₂ ≤ B)
    (h3 : kernelCutNorm μ K₃ ≤ B) (h4 : kernelCutNorm μ K₄ ≤ B) :
    kernelCutNorm μ (fun x y ↦
      ((K₁ x y + (-(((r : ℝ) - 2) / ((r : ℝ) - 1))) * K₂ x y) +
        (-(((r : ℝ) - 2) / ((r : ℝ) - 1))) * K₃ x y) +
        (((r : ℝ) - 2) / (r : ℝ)) * K₄ x y) ≤ 4 * B := by
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := Nat.ofNat_le_cast.mpr hr
  set η₁ := ((r : ℝ) - 2) / ((r : ℝ) - 1)
  set η₂ := ((r : ℝ) - 2) / (r : ℝ)
  have hη1_0 : 0 ≤ η₁ := div_nonneg (by linarith) (by linarith)
  have hη1_1 : η₁ ≤ 1 := (div_le_one (by linarith : (0 : ℝ) < (r : ℝ) - 1)).mpr (by linarith)
  have hη2_0 : 0 ≤ η₂ := div_nonneg (by linarith) (by linarith)
  have hη2_1 : η₂ ≤ 1 := (div_le_one (by linarith : (0 : ℝ) < (r : ℝ))).mpr (by linarith)
  have htri : kernelCutNorm μ (fun x y ↦
        ((K₁ x y + (-η₁) * K₂ x y) + (-η₁) * K₃ x y) + η₂ * K₄ x y) ≤
      kernelCutNorm μ K₁ + η₁ * kernelCutNorm μ K₂ +
        η₁ * kernelCutNorm μ K₃ + η₂ * kernelCutNorm μ K₄ := by
    refine (kernelCutNorm_add_le μ _ _).trans ?_
    rw [kernelCutNorm_smul μ η₂, abs_of_nonneg hη2_0]
    refine add_le_add ?_ le_rfl
    refine (kernelCutNorm_add_le μ _ _).trans ?_
    rw [kernelCutNorm_smul μ (-η₁), abs_neg, abs_of_nonneg hη1_0]
    refine add_le_add ?_ le_rfl
    refine (kernelCutNorm_add_le μ _ _).trans ?_
    rw [kernelCutNorm_smul μ (-η₁), abs_neg, abs_of_nonneg hη1_0]
  have m2 := mul_le_mul_of_nonneg_left h2 hη1_0
  have m3 := mul_le_mul_of_nonneg_left h3 hη1_0
  have m4 := mul_le_mul_of_nonneg_left h4 hη2_0
  exact htri.trans (by nlinarith)

/-- Uniform cut-norm bound `‖\mathcal{P}_r K‖_□ ≤ 4 ‖K‖_□` for every `r ≥ 2`. -/
theorem kernelCutNorm_marginalP_le {r : ℕ} (hr : 2 ≤ r) (K : Ω → Ω → ℝ) :
    kernelCutNorm μ (marginalP μ r K) ≤ 4 * kernelCutNorm μ K := by
  have hrew : marginalP μ r K = fun x y ↦
      ((K x y + (-(((r : ℝ) - 2) / ((r : ℝ) - 1))) * marginX μ K x y) +
        (-(((r : ℝ) - 2) / ((r : ℝ) - 1))) * marginY μ K x y) +
        (((r : ℝ) - 2) / (r : ℝ)) * avgKernel μ K x y := by
    ext x y; simp only [marginalP_apply]; ring
  rw [hrew]
  exact kernelCutNorm_four_combo_le μ hr (kernelCutNorm_nonneg μ K) _ _ _ _ le_rfl
    (kernelCutNorm_marginX_le μ K) (kernelCutNorm_marginY_le μ K) (kernelCutNorm_avgKernel_le μ K)

/-- Combined marginal-inversion statement: `marginalP μ r` left-inverts `marginalL μ r` and has
cut-norm operator bound `4` for every integer `r ≥ 2`. -/
theorem lemma_marginalinverse {r : ℕ} (hr : 2 ≤ r) :
    (∀ X : Ω → Ω → ℝ, marginalP μ r (marginalL μ r X) = X) ∧
      (∀ K : Ω → Ω → ℝ, kernelCutNorm μ (marginalP μ r K) ≤ 4 * kernelCutNorm μ K) :=
  ⟨marginalP_marginalL μ hr, kernelCutNorm_marginalP_le μ hr⟩

end MarginalInversion

section MultiEdgeAndCorrection

/-- Collection of edge subsets `J ⊆ H.edgeFinset` containing at least two edges. -/
def multiEdgeFinsets {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] : Finset (Finset (Sym2 V)) :=
  H.edgeFinset.powerset.filter (fun J ↦ 2 ≤ J.card)

theorem multiEdgeFinsets_def {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    multiEdgeFinsets H = H.edgeFinset.powerset.filter (fun J ↦ 2 ≤ J.card) := by rfl

private lemma exists_orientedEdge_of_mem_multiEdgeFinsets {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (J : {J // J ∈ multiEdgeFinsets H}) :
    ∃ q : V × V, s(q.1, q.2) ∈ J.1 ∧ q.1 ≠ q.2 := by
  have hmem := Finset.mem_filter.mp J.2
  have hsub : J.1 ⊆ H.edgeFinset := Finset.mem_powerset.mp hmem.1
  have hne : J.1.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨⟨u, v⟩, he⟩ := hne
  have hadj : H.Adj u v := SimpleGraph.mem_edgeFinset.mp (hsub he)
  exact ⟨(u, v), he, H.ne_of_adj hadj⟩

/-- Canonical oriented edge `(i, j)` chosen from `J ∈ multiEdgeFinsets H`, depending solely on
`(H, J)` and independent of the probability space or kernels. -/
noncomputable def selectedOrientedEdge {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (J : {J // J ∈ multiEdgeFinsets H}) : V × V :=
  Classical.choose (exists_orientedEdge_of_mem_multiEdgeFinsets H J)

/-- The canonically selected pair `selectedOrientedEdge H J` forms an edge of
`spanningSubgraph J.1`. -/
theorem adj_selectedOrientedEdge {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (J : {J // J ∈ multiEdgeFinsets H}) :
    (spanningSubgraph J.1).Adj (selectedOrientedEdge H J).1 (selectedOrientedEdge H J).2 := by
  rw [spanningSubgraph_adj]
  exact Classical.choose_spec (exists_orientedEdge_of_mem_multiEdgeFinsets H J)

/-- Single-edge normalization scalar `γ = 2 m p^{m - 1} / (r (r - 1))`. -/
noncomputable def singleEdgeGamma {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (p : ℝ) : ℝ :=
  2 * (H.edgeFinset.card : ℝ) * p ^ (H.edgeFinset.card - 1) /
    ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ)

theorem singleEdgeGamma_def {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (p : ℝ) :
    singleEdgeGamma H p =
      2 * (H.edgeFinset.card : ℝ) * p ^ (H.edgeFinset.card - 1) /
        ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) := by rfl

private noncomputable def spanningSelectedEdgeTerm {Ω V : Type*} [MeasurableSpace Ω]
    [Fintype V] [DecidableEq V] (μ : Measure Ω) (H : SimpleGraph V) [DecidableRel H.Adj]
    (J : {J // J ∈ multiEdgeFinsets H}) (v w : V) (U X : Ω → Ω → ℝ) (x y : Ω) : ℝ :=
  @selectedEdgeMap Ω V _ _ _ μ (spanningSubgraph J.1) (Classical.decRel _)
    v w (selectedOrientedEdge H J).1 (selectedOrientedEdge H J).2 U X x y

/-- Multi-edge linear map `\mathcal{B}_U X` collecting all subsets `J ⊆ E(H)` with `|J| ≥ 2`. -/
noncomputable def multiEdgeMap {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] [DecidableEq V]
    (μ : Measure Ω) (H : SimpleGraph V) [DecidableRel H.Adj] (p : ℝ)
    (U X : Ω → Ω → ℝ) (x y : Ω) : ℝ :=
  ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ)⁻¹ *
    ∑ J : {J // J ∈ multiEdgeFinsets H},
      p ^ (H.edgeFinset.card - J.1.card) *
        ∑ v : V, ∑ w : V,
          if v = w then 0 else spanningSelectedEdgeTerm μ H J v w U X x y

theorem multiEdgeMap_def {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] [DecidableEq V]
    (μ : Measure Ω) (H : SimpleGraph V) [DecidableRel H.Adj] (p : ℝ)
    (U X : Ω → Ω → ℝ) (x y : Ω) :
    multiEdgeMap μ H p U X x y =
      ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ)⁻¹ *
        ∑ J : {J // J ∈ multiEdgeFinsets H},
          p ^ (H.edgeFinset.card - J.1.card) *
            ∑ v : V, ∑ w : V,
              if v = w then 0
              else @selectedEdgeMap Ω V _ _ _ μ (spanningSubgraph J.1) (Classical.decRel _)
                v w (selectedOrientedEdge H J).1 (selectedOrientedEdge H J).2 U X x y := by rfl

/-- Correction operator `\mathcal{A}_U X = γ⁻¹ \mathcal{P}_r (\mathcal{B}_U X)`. -/
noncomputable def correctionMap {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] [DecidableEq V]
    (μ : Measure Ω) (H : SimpleGraph V) [DecidableRel H.Adj] (p : ℝ)
    (U X : Ω → Ω → ℝ) (x y : Ω) : ℝ :=
  (singleEdgeGamma H p)⁻¹ * marginalP μ (Fintype.card V) (multiEdgeMap μ H p U X) x y

theorem correctionMap_def {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] [DecidableEq V]
    (μ : Measure Ω) (H : SimpleGraph V) [DecidableRel H.Adj] (p : ℝ)
    (U X : Ω → Ω → ℝ) (x y : Ω) :
    correctionMap μ H p U X x y =
      (singleEdgeGamma H p)⁻¹ * marginalP μ (Fintype.card V) (multiEdgeMap μ H p U X) x y := by rfl

section ExpansionHelpers

variable {Ω : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  (μ : Measure Ω) [IsProbabilityMeasure μ]

private lemma integral_pi_eval {ι : Type*} [Fintype ι] (i₀ : ι) (g : Ω → ℝ) :
    ∫ z : ι → Ω, g (z i₀) ∂(Measure.pi fun _ : ι ↦ μ) = ∫ t : Ω, g t ∂μ := by
  classical
  have h1 : ∀ z : ι → Ω, g (z i₀) = ∏ i : ι, (if i = i₀ then g (z i) else 1) := fun z ↦ by
    simp [Finset.prod_ite_eq']
  simp_rw [h1, integral_pi_prod_eq_prod_integral μ (fun i t ↦ if i = i₀ then g t else 1)]
  have h2 : ∀ i : ι, (∫ t : Ω, (if i = i₀ then g t else 1) ∂μ) =
      if i = i₀ then ∫ t : Ω, g t ∂μ else 1 := fun i ↦ by
    by_cases hi : i = i₀ <;> simp [hi, probReal_univ]
  simp_rw [h2]
  simp [Finset.prod_ite_eq']

private lemma integral_pi_eval₂ {ι : Type*} [Fintype ι] {i₀ j₀ : ι} (hij : i₀ ≠ j₀)
    (K : Ω → Ω → ℝ) :
    ∫ z : ι → Ω, K (z i₀) (z j₀) ∂(Measure.pi fun _ : ι ↦ μ) =
      ∫ q : Ω × Ω, K q.1 q.2 ∂(μ.prod μ) := by
  classical
  rw [TauCeti.integral_pi_eq_integral_integral_update (fun _ : ι ↦ μ) hij Integrable.of_finite]
  have hinner : ∀ z : ι → Ω,
      (∫ q : Ω × Ω, K (Function.update (Function.update z i₀ q.1) j₀ q.2 i₀)
        (Function.update (Function.update z i₀ q.1) j₀ q.2 j₀) ∂(μ.prod μ)) =
      ∫ q : Ω × Ω, K q.1 q.2 ∂(μ.prod μ) := fun z ↦ by
    refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
    dsimp only
    rw [Function.update_of_ne hij, Function.update_self, Function.update_self]
  simp_rw [hinner, integral_const, probReal_univ, smul_eq_mul, one_mul]

private lemma rootedTwoDensity_add_const_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (W U : Ω → Ω → ℝ) (p : ℝ)
    (hWU : ∀ x y, W x y = p + U x y) (v w : V)
    [∀ J : Finset (Sym2 V), DecidableRel (spanningSubgraph J).Adj] (x₀ y₀ : Ω) :
    rootedTwoDensity μ H W v w x₀ y₀ = ∑ J ∈ H.edgeFinset.powerset,
      p ^ (H.edgeFinset.card - J.card) *
        rootedTwoDensity μ (spanningSubgraph J) U v w x₀ y₀ := by
  rw [rootedTwoDensity_def]
  have hpoint : ∀ z : {u : V // u ≠ v ∧ u ≠ w} → Ω,
      (∏ e ∈ H.edgeFinset,
        kernelEdgeFactor W (fun u ↦ if hv : u = v then x₀ else if hw : u = w then y₀ else
          z ⟨u, hv, hw⟩) e) =
      ∑ J ∈ H.edgeFinset.powerset, p ^ (H.edgeFinset.card - J.card) *
        ∏ e ∈ J, kernelEdgeFactor U
          (fun u ↦ if hv : u = v then x₀ else if hw : u = w then y₀ else z ⟨u, hv, hw⟩) e :=
    fun z ↦ by
      have hcongr : (∏ e ∈ H.edgeFinset,
          kernelEdgeFactor W (fun u ↦ if hv : u = v then x₀ else if hw : u = w then y₀ else
            z ⟨u, hv, hw⟩) e) =
          ∏ e ∈ H.edgeFinset, (kernelEdgeFactor U
            (fun u ↦ if hv : u = v then x₀ else if hw : u = w then y₀ else
              z ⟨u, hv, hw⟩) e + p) :=
        Finset.prod_congr rfl fun e _ ↦ by
          rcases e with ⟨a, d⟩; simp only [kernelEdgeFactor_mk, hWU]; ring
      rw [hcongr, Finset.prod_add]
      exact Finset.sum_congr rfl fun J hJ ↦ by
        rw [Finset.prod_const, Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hJ), mul_comm]
  simp_rw [hpoint]; rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  refine Finset.sum_congr rfl fun J hJ ↦ ?_
  rw [integral_const_mul, rootedTwoDensity_def]; congr 1
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by
    dsimp only; rw [edgeFinset_spanningSubgraph (Finset.mem_powerset.mp hJ)])

private lemma rootedTwoDensity_singleton_eq {V : Type*} [Fintype V] [DecidableEq V]
    {a d : V} (had_ne : a ≠ d)
    [DecidableRel (spanningSubgraph ({s(a, d)} : Finset (Sym2 V))).Adj]
    {U : Ω → Ω → ℝ} (hUsymm : ∀ x y, U x y = U y x) {v w : V} (hvw : v ≠ w) (x y : Ω) :
    rootedTwoDensity μ (spanningSubgraph ({s(a, d)} : Finset (Sym2 V))) U v w x y =
      if (v = a ∧ w = d) ∨ (v = d ∧ w = a) then U x y
      else if v = a ∨ v = d then marginX μ U x y
      else if w = a ∨ w = d then marginY μ U x y
      else avgKernel μ U x y := by
  have hndiag : ∀ e ∈ ({s(a, d)} : Finset (Sym2 V)), ¬ e.IsDiag := by
    intro e he; rw [Finset.mem_singleton] at he; subst he; simpa [Sym2.mk_isDiag_iff] using had_ne
  rw [rootedTwoDensity_def, edgeFinset_spanningSubgraph_of_not_isDiag hndiag]
  simp only [Finset.prod_singleton, kernelEdgeFactor_mk_of_symm hUsymm]
  let R := {u : V // u ≠ v ∧ u ≠ w}
  by_cases hboth : (v = a ∧ w = d) ∨ (v = d ∧ w = a)
  · simp only [hboth, ↓reduceIte]
    rcases hboth with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [had_ne.symm, probReal_univ]
    · simp [had_ne, hUsymm y x, probReal_univ]
  · simp only [hboth, ↓reduceIte]
    by_cases hv : v = a ∨ v = d
    · simp only [hv, ↓reduceIte]
      rcases hv with rfl | rfl
      · have hwd : w ≠ d := fun h ↦ hboth (Or.inl ⟨rfl, h⟩)
        let rd : R := ⟨d, had_ne.symm, hwd.symm⟩
        have hcongr : (fun z : R → Ω ↦ U
            (if hv' : v = v then x else if hw' : v = w then y else z ⟨v, hv', hw'⟩)
            (if hv' : d = v then x else if hw' : d = w then y else z ⟨d, hv', hw'⟩)) =
            fun z : R → Ω ↦ U x (z rd) := by
          ext z; simp [had_ne.symm, hwd.symm, rd]
        rw [hcongr, integral_pi_eval μ rd (fun t ↦ U x t), marginX_apply]
      · have hwa : w ≠ a := fun h ↦ hboth (Or.inr ⟨rfl, h⟩)
        let ra : R := ⟨a, had_ne, hwa.symm⟩
        have hcongr : (fun z : R → Ω ↦ U
            (if hv' : a = v then x else if hw' : a = w then y else z ⟨a, hv', hw'⟩)
            (if hv' : v = v then x else if hw' : v = w then y else z ⟨v, hv', hw'⟩)) =
            fun z : R → Ω ↦ U x (z ra) := by
          ext z; simp [had_ne, hwa.symm, ra, hUsymm _ x]
        rw [hcongr, integral_pi_eval μ ra (fun t ↦ U x t), marginX_apply]
    · simp only [hv, ↓reduceIte]
      have hva : v ≠ a := fun h ↦ hv (Or.inl h)
      have hvd : v ≠ d := fun h ↦ hv (Or.inr h)
      by_cases hw : w = a ∨ w = d
      · simp only [hw, ↓reduceIte]
        rcases hw with rfl | rfl
        · let rd : R := ⟨d, hvd.symm, had_ne.symm⟩
          have hcongr : (fun z : R → Ω ↦ U
              (if hv' : w = v then x else if hw' : w = w then y else z ⟨w, hv', hw'⟩)
              (if hv' : d = v then x else if hw' : d = w then y else z ⟨d, hv', hw'⟩)) =
              fun z : R → Ω ↦ U (z rd) y := by
            ext z; simp [hvw.symm, hvd.symm, had_ne.symm, rd, hUsymm y _]
          rw [hcongr, integral_pi_eval μ rd (fun t ↦ U t y), marginY_apply]
        · let ra : R := ⟨a, hva.symm, had_ne⟩
          have hcongr : (fun z : R → Ω ↦ U
              (if hv' : a = v then x else if hw' : a = w then y else z ⟨a, hv', hw'⟩)
              (if hv' : w = v then x else if hw' : w = w then y else z ⟨w, hv', hw'⟩)) =
              fun z : R → Ω ↦ U (z ra) y := by
            ext z; simp [hvw.symm, hva.symm, had_ne, ra]
          rw [hcongr, integral_pi_eval μ ra (fun t ↦ U t y), marginY_apply]
      · simp only [hw, ↓reduceIte]
        have hwa : w ≠ a := fun h ↦ hw (Or.inl h)
        have hwd : w ≠ d := fun h ↦ hw (Or.inr h)
        let ra : R := ⟨a, hva.symm, hwa.symm⟩
        let rd : R := ⟨d, hvd.symm, hwd.symm⟩
        have hrad : ra ≠ rd := fun h ↦ had_ne (congrArg Subtype.val h)
        have hcongr : (fun z : R → Ω ↦ U
            (if hv' : a = v then x else if hw' : a = w then y else z ⟨a, hv', hw'⟩)
            (if hv' : d = v then x else if hw' : d = w then y else z ⟨d, hv', hw'⟩)) =
            fun z : R → Ω ↦ U (z ra) (z rd) := by
          ext z; simp [hva.symm, hwa.symm, hvd.symm, hwd.symm, ra, rd]
        rw [hcongr, integral_pi_eval₂ μ hrad U, avgKernel_apply]

private lemma sum_ordered_pairs_singleton_eq {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {e : Sym2 V} (he : e ∈ H.edgeFinset)
    [∀ J : Finset (Sym2 V), DecidableRel (spanningSubgraph J).Adj]
    {U : Ω → Ω → ℝ} (hUsymm : ∀ x y, U x y = U y x) (x y : Ω) :
    (∑ v : V, ∑ w : V,
      if v = w then 0
      else rootedTwoDensity μ (spanningSubgraph ({e} : Finset (Sym2 V))) U v w x y) =
      2 * marginalL μ (Fintype.card V) U x y := by
  rcases e with ⟨a, d⟩
  have had : H.Adj a d := SimpleGraph.mem_edgeFinset.mp he
  have had_ne : a ≠ d := H.ne_of_adj had
  let S : Finset V := (Finset.univ.erase a).erase d
  have huniv : (Finset.univ : Finset V) = insert a (insert d S) := by
    have hd_mem : d ∈ (Finset.univ : Finset V).erase a :=
      Finset.mem_erase.mpr ⟨had_ne.symm, Finset.mem_univ d⟩
    rw [Finset.insert_erase hd_mem, Finset.insert_erase (Finset.mem_univ a)]
  have ha_not : a ∉ insert d S := by simp [S, had_ne]
  have hd_not : d ∉ S := Finset.notMem_erase d _
  have hr2 : 2 ≤ Fintype.card V := by
    have hcard : ({a, d} : Finset V).card = 2 := Finset.card_pair had_ne
    exact hcard ▸ Finset.card_le_univ _
  have hS_card : (S.card : ℝ) = (Fintype.card V : ℝ) - 2 := by
    have hd_mem : d ∈ (Finset.univ : Finset V).erase a :=
      Finset.mem_erase.mpr ⟨had_ne.symm, Finset.mem_univ d⟩
    have hc : S.card = Fintype.card V - 2 := by
      rw [Finset.card_erase_of_mem hd_mem, Finset.card_erase_of_mem (Finset.mem_univ a),
        Finset.card_univ]
      omega
    rw [hc, Nat.cast_sub hr2, Nat.cast_two]
  let term (v w : V) : ℝ :=
    if v = w then 0
    else if (v = a ∧ w = d) ∨ (v = d ∧ w = a) then U x y
    else if v = a ∨ v = d then marginX μ U x y
    else if w = a ∨ w = d then marginY μ U x y
    else avgKernel μ U x y
  have hcongr_all : (∑ v : V, ∑ w : V,
        if v = w then 0
        else rootedTwoDensity μ (spanningSubgraph ({s(a, d)} : Finset (Sym2 V))) U v w x y) =
      ∑ v ∈ Finset.univ, ∑ w ∈ Finset.univ, term v w :=
    Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ by
      by_cases hvw : v = w
      · simp [hvw, term]
      · simp only [hvw, ↓reduceIte, term, rootedTwoDensity_singleton_eq μ had_ne hUsymm hvw x y]
  rw [hcongr_all, huniv, Finset.sum_insert ha_not, Finset.sum_insert hd_not]
  have hrow_a : (∑ w ∈ insert a (insert d S), term a w) =
      U x y + ((Fintype.card V : ℝ) - 2) * marginX μ U x y := by
    rw [Finset.sum_insert ha_not, Finset.sum_insert hd_not]
    have h1 : term a a = 0 := by simp [term]
    have h2 : term a d = U x y := by simp [term, had_ne]
    have h3 : (∑ w ∈ S, term a w) = ((Fintype.card V : ℝ) - 2) * marginX μ U x y := by
      have hc : ∀ w ∈ S, term a w = marginX μ U x y := fun w hw ↦ by
        have hwd : w ≠ d := Finset.ne_of_mem_erase hw
        have hwa : w ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw)
        dsimp only [term]; split_ifs <;> first | rfl | exfalso; tauto
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, hS_card]
    rw [h1, h2, h3]; ring
  have hrow_d : (∑ w ∈ insert a (insert d S), term d w) =
      U x y + ((Fintype.card V : ℝ) - 2) * marginX μ U x y := by
    rw [Finset.sum_insert ha_not, Finset.sum_insert hd_not]
    have h1 : term d a = U x y := by simp [term, had_ne.symm]
    have h2 : term d d = 0 := by simp [term]
    have h3 : (∑ w ∈ S, term d w) = ((Fintype.card V : ℝ) - 2) * marginX μ U x y := by
      have hc : ∀ w ∈ S, term d w = marginX μ U x y := fun w hw ↦ by
        have hwd : w ≠ d := Finset.ne_of_mem_erase hw
        have hwa : w ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw)
        dsimp only [term]; split_ifs <;> first | rfl | exfalso; tauto
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, hS_card]
    rw [h1, h2, h3]; ring
  have hrow_S : ∀ v ∈ S, (∑ w ∈ insert a (insert d S), term v w) =
      2 * marginY μ U x y + ((Fintype.card V : ℝ) - 3) * avgKernel μ U x y := fun v hv ↦ by
    have hvd : v ≠ d := Finset.ne_of_mem_erase hv
    have hva : v ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hv)
    rw [Finset.sum_insert ha_not, Finset.sum_insert hd_not]
    have h1 : term v a = marginY μ U x y := by simp [term, hva, hvd]
    have h2 : term v d = marginY μ U x y := by simp [term, hva, hvd]
    have h3 : (∑ w ∈ S, term v w) = ((Fintype.card V : ℝ) - 3) * avgKernel μ U x y := by
      rw [← Finset.add_sum_erase S _ hv]
      have htvv : term v v = 0 := by simp [term]
      have hc : ∀ w ∈ S.erase v, term v w = avgKernel μ U x y := fun w hw ↦ by
        have hwv : w ≠ v := Finset.ne_of_mem_erase hw
        have hwS : w ∈ S := Finset.mem_of_mem_erase hw
        have hwd : w ≠ d := Finset.ne_of_mem_erase hwS
        have hwa : w ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hwS)
        simp [term, hwv.symm, hva, hvd, hwa, hwd]
      have hScard_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨v, hv⟩
      have hSe_card : ((S.erase v).card : ℝ) = (Fintype.card V : ℝ) - 3 := by
        rw [Finset.card_erase_of_mem hv, Nat.cast_sub hScard_pos, hS_card]; ring
      rw [htvv, zero_add, Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, hSe_card]
    rw [h1, h2, h3]; ring
  rw [hrow_a, hrow_d, Finset.sum_congr rfl hrow_S, Finset.sum_const, nsmul_eq_mul, hS_card,
    marginalL_apply]
  ring

private lemma ordered_distinct_pairs_card {V : Type*} [Fintype V] [DecidableEq V] :
    (∑ v : V, ∑ w : V, if v = w then (0 : ℝ) else 1) =
      ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) := by
  have hinner : ∀ v : V, (∑ w : V, if v = w then (0 : ℝ) else 1) =
      ((Fintype.card V - 1 : ℕ) : ℝ) := fun v ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v)]
    simp only [↓reduceIte, zero_add]
    have hc : ∀ w ∈ (Finset.univ : Finset V).erase v, (if v = w then (0 : ℝ) else 1) = 1 :=
      fun w hw ↦ by simp [(Finset.ne_of_mem_erase hw).symm]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.cast_mul]

end ExpansionHelpers

/-- Exact two-root expansion: for `U = W - p` symmetric,
`avgRootedTwoDensity μ H W p = γ \mathcal{L}_r U + \mathcal{B}_U U`. -/
theorem avgRootedTwoDensity_eq_marginalL_add_multiEdgeMap {Ω V : Type*} [Finite Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (hH : H.edgeFinset.Nonempty) (W : Ω → Ω → ℝ) (hWsymm : ∀ x y, W x y = W y x)
    (p : ℝ) :
    avgRootedTwoDensity μ H W p = fun x y ↦
      singleEdgeGamma H p * marginalL μ (Fintype.card V) (fun u v ↦ W u v - p) x y +
        multiEdgeMap μ H p (fun u v ↦ W u v - p) (fun u v ↦ W u v - p) x y := by
  let _ : ∀ J : Finset (Sym2 V), DecidableRel (spanningSubgraph J).Adj := fun _ ↦ Classical.decRel _
  let U : Ω → Ω → ℝ := fun u v ↦ W u v - p
  have hUsymm : ∀ x y, U x y = U y x := fun x y ↦ by dsimp only [U]; rw [hWsymm x y]
  have hWU : ∀ x y, W x y = p + U x y := fun x y ↦ by dsimp only [U]; ring
  let r := Fintype.card V
  let m := H.edgeFinset.card
  let denom : ℝ := ((r * (r - 1) : ℕ) : ℝ)
  have hr2 : 2 ≤ r := two_le_card_of_edgeFinset_nonempty hH
  have hdenom_ne : denom ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_pos (by omega) (by omega)).ne'
  ext x y
  rw [avgRootedTwoDensity_def]
  have hsum_vw : (∑ v : V, ∑ w : V, if v = w then 0 else rootedTwoDensity μ H W v w x y) =
      ∑ J ∈ H.edgeFinset.powerset, p ^ (m - J.card) *
        ∑ v : V, ∑ w : V,
          if v = w then 0 else rootedTwoDensity μ (spanningSubgraph J) U v w x y := by
    have hpt : ∀ v w : V,
        (if v = w then 0 else rootedTwoDensity μ H W v w x y) =
          ∑ J ∈ H.edgeFinset.powerset, p ^ (m - J.card) *
            (if v = w then 0 else rootedTwoDensity μ (spanningSubgraph J) U v w x y) :=
      fun v w ↦ by
        by_cases hvw : v = w
        · simp [hvw]
        · simp only [hvw, ↓reduceIte, rootedTwoDensity_add_const_eq_sum μ H W U p hWU v w x y]
          rfl
    simp_rw [hpt]
    calc (∑ v : V, ∑ w : V, ∑ J ∈ H.edgeFinset.powerset,
            p ^ (m - J.card) *
              (if v = w then 0 else rootedTwoDensity μ (spanningSubgraph J) U v w x y))
        = ∑ v : V, ∑ J ∈ H.edgeFinset.powerset, ∑ w : V,
            p ^ (m - J.card) *
              (if v = w then 0 else rootedTwoDensity μ (spanningSubgraph J) U v w x y) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ J ∈ H.edgeFinset.powerset, ∑ v : V, ∑ w : V,
            p ^ (m - J.card) *
              (if v = w then 0 else rootedTwoDensity μ (spanningSubgraph J) U v w x y) :=
          Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ ↦ by simp_rw [← Finset.mul_sum]
  rw [hsum_vw]
  let P0 := H.edgeFinset.powerset.filter (fun J ↦ J.card = 0)
  let P1 := H.edgeFinset.powerset.filter (fun J ↦ J.card = 1)
  let P2 := multiEdgeFinsets H
  have hpart : (∑ J ∈ H.edgeFinset.powerset, p ^ (m - J.card) *
        ∑ v : V, ∑ w : V,
          if v = w then 0 else rootedTwoDensity μ (spanningSubgraph J) U v w x y) =
      (∑ J ∈ P0, p ^ (m - J.card) *
        ∑ v : V, ∑ w : V,
          if v = w then 0 else rootedTwoDensity μ (spanningSubgraph J) U v w x y) +
      (∑ J ∈ P1, p ^ (m - J.card) *
        ∑ v : V, ∑ w : V,
          if v = w then 0 else rootedTwoDensity μ (spanningSubgraph J) U v w x y) +
      (∑ J ∈ P2, p ^ (m - J.card) *
        ∑ v : V, ∑ w : V,
          if v = w then 0 else rootedTwoDensity μ (spanningSubgraph J) U v w x y) := by
    classical
    rw [← Finset.sum_filter_add_sum_filter_not H.edgeFinset.powerset (fun J ↦ 2 ≤ J.card)]
    have hnot2 : (H.edgeFinset.powerset.filter (fun J ↦ ¬ 2 ≤ J.card)) = P0 ∪ P1 := by
      ext J
      simp only [Finset.mem_filter, Finset.mem_union, P0, P1]
      exact ⟨fun ⟨hJ, hc⟩ ↦ by
          have hc01 : J.card = 0 ∨ J.card = 1 := by omega
          rcases hc01 with h0 | h1
          · exact Or.inl ⟨hJ, h0⟩
          · exact Or.inr ⟨hJ, h1⟩,
        fun h ↦ by
          rcases h with ⟨hJ, h0⟩ | ⟨hJ, h1⟩ <;> refine ⟨hJ, ?_⟩ <;> omega⟩
    have hdisj01 : Disjoint P0 P1 := by
      rw [Finset.disjoint_left]; intro J h0 h1
      have c0 := (Finset.mem_filter.mp h0).2
      have c1 := (Finset.mem_filter.mp h1).2
      omega
    rw [hnot2, Finset.sum_union hdisj01]
    dsimp only [P2, multiEdgeFinsets]
    ring
  have hterm0 : denom⁻¹ * (∑ J ∈ P0, p ^ (m - J.card) *
        ∑ v : V, ∑ w : V,
          if v = w then 0 else rootedTwoDensity μ (spanningSubgraph J) U v w x y) = p ^ m := by
    have hP0_eq : P0 = {∅} := by
      ext J; simp +contextual [P0]
    have h0_val : ∀ v w : V,
        rootedTwoDensity μ (spanningSubgraph (∅ : Finset (Sym2 V))) U v w x y = 1 := fun v w ↦ by
      rw [rootedTwoDensity_def, edgeFinset_spanningSubgraph_of_not_isDiag fun _ h ↦
        False.elim (Finset.notMem_empty _ h)]
      simp [probReal_univ]
    rw [hP0_eq, Finset.sum_singleton, Finset.card_empty, Nat.sub_zero]
    simp_rw [h0_val, ordered_distinct_pairs_card]
    change denom⁻¹ * (p ^ m * denom) = p ^ m
    field_simp
  have hterm1 : denom⁻¹ * (∑ J ∈ P1, p ^ (m - J.card) *
        ∑ v : V, ∑ w : V,
          if v = w then 0 else rootedTwoDensity μ (spanningSubgraph J) U v w x y) =
      singleEdgeGamma H p * marginalL μ r U x y := by
    have hP1_img : P1 = H.edgeFinset.image (fun e ↦ ({e} : Finset (Sym2 V))) := by
      ext J
      simp only [P1, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image,
        Finset.card_eq_one]
      constructor
      · rintro ⟨hsub, e, rfl⟩
        exact ⟨e, hsub (Finset.mem_singleton_self e), rfl⟩
      · rintro ⟨e, he, rfl⟩
        exact ⟨Finset.singleton_subset_iff.mpr he, e, rfl⟩
    have hinj1 : Set.InjOn (fun e : Sym2 V ↦ ({e} : Finset (Sym2 V))) H.edgeFinset :=
      fun _ _ _ _ h ↦ Finset.singleton_injective h
    rw [hP1_img, Finset.sum_image fun a ha b hb h ↦ hinj1 ha hb h]
    have hcongr1 : ∀ e ∈ H.edgeFinset,
        p ^ (m - ({e} : Finset (Sym2 V)).card) *
          (∑ v : V, ∑ w : V,
            if v = w then 0
            else rootedTwoDensity μ (spanningSubgraph ({e} : Finset (Sym2 V))) U v w x y) =
          p ^ (m - 1) * (2 * marginalL μ r U x y) := fun e he ↦ by
      rw [Finset.card_singleton, sum_ordered_pairs_singleton_eq μ he hUsymm x y]
    rw [Finset.sum_congr rfl hcongr1, Finset.sum_const, nsmul_eq_mul, singleEdgeGamma_def]
    change denom⁻¹ * ((m : ℝ) * (p ^ (m - 1) * (2 * marginalL μ r U x y))) =
      (2 * (m : ℝ) * p ^ (m - 1) / denom) * marginalL μ r U x y
    ring
  have hterm2 : denom⁻¹ * (∑ J ∈ P2, p ^ (m - J.card) *
        ∑ v : V, ∑ w : V,
          if v = w then 0 else rootedTwoDensity μ (spanningSubgraph J) U v w x y) =
      multiEdgeMap μ H p U U x y := by
    rw [multiEdgeMap_def, ← Finset.sum_attach P2]
    congr 1
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hvw : v = w
    · simp [hvw]
    · simp only [hvw, ↓reduceIte]
      exact (selectedEdgeMap_self_eq_rootedTwoDensity μ (spanningSubgraph J.1) v w
        (selectedOrientedEdge H J).1 (selectedOrientedEdge H J).2
        (adj_selectedOrientedEdge H J) hUsymm x y).symm
  change denom⁻¹ * _ - p ^ m = _
  rw [hpart, mul_add, mul_add, hterm0, hterm1, hterm2]
  ring

section SquaredCorrectionProof

/-- Scalar homogeneity of `multiEdgeMap` in its selected-edge argument `X`. -/
theorem multiEdgeMap_smul {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] [DecidableEq V]
    (μ : Measure Ω) (H : SimpleGraph V) [DecidableRel H.Adj] (p : ℝ) (U : Ω → Ω → ℝ)
    (α : ℝ) (X : Ω → Ω → ℝ) (x y : Ω) :
    multiEdgeMap μ H p U (fun u v ↦ α * X u v) x y = α * multiEdgeMap μ H p U X x y := by
  rw [multiEdgeMap_def, multiEdgeMap_def, ← mul_left_comm _ α]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [← mul_left_comm _ α]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hvw : v = w
  · simp [hvw]
  · simp only [hvw, ↓reduceIte]
    exact @selectedEdgeMap_smul Ω V _ _ _ μ (spanningSubgraph J.1) (Classical.decRel _)
      v w (selectedOrientedEdge H J).1 (selectedOrientedEdge H J).2 U α X x y

/-- Scalar homogeneity of `correctionMap` in its argument `X`. -/
theorem correctionMap_smul {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] [DecidableEq V]
    (μ : Measure Ω) (H : SimpleGraph V) [DecidableRel H.Adj] (p : ℝ) (U : Ω → Ω → ℝ)
    (α : ℝ) (X : Ω → Ω → ℝ) (x y : Ω) :
    correctionMap μ H p U (fun u v ↦ α * X u v) x y = α * correctionMap μ H p U X x y := by
  have hm : multiEdgeMap μ H p U (fun u v ↦ α * X u v) =
      fun u v ↦ α * multiEdgeMap μ H p U X u v := by
    ext u v; exact multiEdgeMap_smul μ H p U α X u v
  rw [correctionMap_def, hm, marginalP_smul, correctionMap_def]
  ring

variable {Ω : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Additivity of `multiEdgeMap` in its selected-edge argument `X`. -/
theorem multiEdgeMap_add {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (p : ℝ) (U X Y : Ω → Ω → ℝ) (x y : Ω) :
    multiEdgeMap μ H p U (fun u v ↦ X u v + Y u v) x y =
      multiEdgeMap μ H p U X x y + multiEdgeMap μ H p U Y x y := by
  rw [multiEdgeMap_def, multiEdgeMap_def, multiEdgeMap_def, ← mul_add]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [← mul_add]; congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hvw : v = w
  · simp [hvw]
  · simp only [hvw, ↓reduceIte]
    exact @selectedEdgeMap_add Ω _ _ _ μ _ V _ _ (spanningSubgraph J.1) (Classical.decRel _)
      v w (selectedOrientedEdge H J).1 (selectedOrientedEdge H J).2 U X Y x y

/-- Additivity of `correctionMap` in its argument `X`. -/
theorem correctionMap_add {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (p : ℝ) (U X Y : Ω → Ω → ℝ) (x y : Ω) :
    correctionMap μ H p U (fun u v ↦ X u v + Y u v) x y =
      correctionMap μ H p U X x y + correctionMap μ H p U Y x y := by
  have hm : multiEdgeMap μ H p U (fun u v ↦ X u v + Y u v) =
      fun u v ↦ multiEdgeMap μ H p U X u v + multiEdgeMap μ H p U Y u v := by
    ext u v; exact multiEdgeMap_add μ H p U X Y u v
  rw [correctionMap_def, hm, marginalP_add μ, correctionMap_def, correctionMap_def]
  ring

/-- Explicit constant `C_H > 0` for the single-step operator bound of `correctionMap`. -/
noncomputable def correctionOpConst {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] : ℝ :=
  16 * (2 : ℝ) ^ H.edgeFinset.card *
    (((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) / (2 * (H.edgeFinset.card : ℝ)) + 1)

theorem correctionOpConst_def {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    correctionOpConst H =
      16 * (2 : ℝ) ^ H.edgeFinset.card *
        (((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) /
          (2 * (H.edgeFinset.card : ℝ)) + 1) := by rfl

/-- `correctionOpConst H` is strictly positive. -/
theorem correctionOpConst_pos {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] : 0 < correctionOpConst H := by
  rw [correctionOpConst_def]; positivity

private lemma multiEdgeFinsets_card_le {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    ((multiEdgeFinsets H).card : ℝ) ≤ (2 : ℝ) ^ H.edgeFinset.card := by
  have hle : (multiEdgeFinsets H).card ≤ 2 ^ H.edgeFinset.card :=
    (Finset.card_filter_le _ _).trans_eq (Finset.card_powerset _)
  exact_mod_cast hle

private lemma gamma_inv_eq {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (hH : H.edgeFinset.Nonempty) {p : ℝ} (hp0 : 0 < p) :
    (singleEdgeGamma H p)⁻¹ =
      (((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) / (2 * (H.edgeFinset.card : ℝ))) *
        p ^ (-((H.edgeFinset.card : ℤ) - 1)) := by
  have hm1 : 1 ≤ H.edgeFinset.card := Finset.card_pos.mpr hH
  have hm_ne : (H.edgeFinset.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp_ne : p ^ (H.edgeFinset.card - 1) ≠ 0 := (pow_pos hp0 _).ne'
  have hzpow : p ^ (-((H.edgeFinset.card : ℤ) - 1)) = (p ^ (H.edgeFinset.card - 1))⁻¹ := by
    rw [show -((H.edgeFinset.card : ℤ) - 1) = -((H.edgeFinset.card - 1 : ℕ) : ℤ) by omega,
      zpow_neg, zpow_natCast]
  rw [singleEdgeGamma_def, hzpow]
  field_simp

private lemma kernelCutNorm_weighted_multiEdge_sum_le {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hH : H.edgeFinset.Nonempty)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (g : {J // J ∈ multiEdgeFinsets H} → V → V → Ω → Ω → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hterm : ∀ (J : {J // J ∈ multiEdgeFinsets H}) (v w : V), v ≠ w →
      kernelCutNorm μ (g J v w) ≤ B) :
    kernelCutNorm μ (fun x y ↦ ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ)⁻¹ *
      ∑ J : {J // J ∈ multiEdgeFinsets H}, p ^ (H.edgeFinset.card - J.1.card) *
        ∑ v : V, ∑ w : V, if v = w then 0 else g J v w x y) ≤
      (2 : ℝ) ^ H.edgeFinset.card * B := by
  let r := Fintype.card V
  have hr2 : 2 ≤ r := two_le_card_of_edgeFinset_nonempty hH
  let denom : ℝ := ((r * (r - 1) : ℕ) : ℝ)
  have hdenom_pos : 0 < denom := Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
  rw [kernelCutNorm_smul, abs_of_pos (inv_pos.mpr hdenom_pos)]
  have hsum_J : kernelCutNorm μ (fun x y ↦ ∑ J : {J // J ∈ multiEdgeFinsets H},
        p ^ (H.edgeFinset.card - J.1.card) *
          ∑ v : V, ∑ w : V, if v = w then 0 else g J v w x y) ≤
      ∑ _J : {J // J ∈ multiEdgeFinsets H}, denom * B := by
    refine (kernelCutNorm_sum_le μ _ _).trans (Finset.sum_le_sum fun J _ ↦ ?_)
    have hp_pow0 : 0 ≤ p ^ (H.edgeFinset.card - J.1.card) := pow_nonneg hp.1.le _
    have hp_pow1 : p ^ (H.edgeFinset.card - J.1.card) ≤ 1 := pow_le_one₀ hp.1.le hp.2.le
    rw [kernelCutNorm_smul, abs_of_nonneg hp_pow0]
    have hsum_vw : kernelCutNorm μ (fun x y ↦ ∑ v : V, ∑ w : V,
          if v = w then 0 else g J v w x y) ≤ denom * B := by
      calc kernelCutNorm μ _
          ≤ ∑ v : V, kernelCutNorm μ (fun x y ↦ ∑ w : V,
              if v = w then 0 else g J v w x y) := kernelCutNorm_sum_le μ _ _
        _ ≤ ∑ v : V, ∑ w : V, if v = w then (0 : ℝ) else B :=
            Finset.sum_le_sum fun v _ ↦ (kernelCutNorm_sum_le μ _ _).trans
              (Finset.sum_le_sum fun w _ ↦ by
                by_cases hvw : v = w
                · simp only [hvw, ↓reduceIte]
                  exact kernelCutNorm_le_of_abs_le μ (C := 0) fun _ _ ↦ by simp
                · simp only [hvw, ↓reduceIte]; exact hterm J v w hvw)
        _ = denom * B := by
            have h1 : ∀ v w : V, (if v = w then (0 : ℝ) else B) =
                B * (if v = w then (0 : ℝ) else 1) := fun v w ↦ by split_ifs <;> ring
            simp_rw [h1, ← Finset.mul_sum, ordered_distinct_pairs_card]
            dsimp only [denom, r]; ring
    exact (mul_le_mul hp_pow1 hsum_vw (kernelCutNorm_nonneg μ _) zero_le_one).trans_eq (one_mul _)
  refine (mul_le_mul_of_nonneg_left hsum_J (inv_nonneg.mpr hdenom_pos.le)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, ← mul_assoc,
    ← mul_assoc, mul_comm denom⁻¹ _, mul_assoc _ denom⁻¹ denom,
    inv_mul_cancel₀ hdenom_pos.ne', mul_one]
  exact mul_le_mul_of_nonneg_right (multiEdgeFinsets_card_le H) hB0

private lemma kernelCutNorm_multiEdgeMap_le_of_term_le {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hH : H.edgeFinset.Nonempty)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (U X : Ω → Ω → ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hterm : ∀ (J : {J // J ∈ multiEdgeFinsets H}) (v w : V), v ≠ w →
      kernelCutNorm μ (@selectedEdgeMap Ω V _ _ _ μ (spanningSubgraph J.1) (Classical.decRel _)
        v w (selectedOrientedEdge H J).1 (selectedOrientedEdge H J).2 U X) ≤ B) :
    kernelCutNorm μ (multiEdgeMap μ H p U X) ≤ (2 : ℝ) ^ H.edgeFinset.card * B := by
  have hrew : multiEdgeMap μ H p U X = fun x y ↦
      ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ)⁻¹ *
        ∑ J : {J // J ∈ multiEdgeFinsets H}, p ^ (H.edgeFinset.card - J.1.card) *
          ∑ v : V, ∑ w : V, if v = w then 0
            else @selectedEdgeMap Ω V _ _ _ μ (spanningSubgraph J.1) (Classical.decRel _)
              v w (selectedOrientedEdge H J).1 (selectedOrientedEdge H J).2 U X x y := by
    ext x y; exact multiEdgeMap_def μ H p U X x y
  rw [hrew]
  exact kernelCutNorm_weighted_multiEdge_sum_le μ H hH hp _ hB0 hterm

/-- Cut-norm operator bound for `correctionMap`:
`‖\mathcal{A}_U X‖_□ ≤ correctionOpConst H * p^{-(m - 1)} * ‖X‖_□`. -/
theorem kernelCutNorm_correctionMap_le {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hH : H.edgeFinset.Nonempty)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {U : Ω → Ω → ℝ} (hUbdd : ∀ x y, |U x y| ≤ 1)
    (X : Ω → Ω → ℝ) :
    kernelCutNorm μ (correctionMap μ H p U X) ≤
      correctionOpConst H * p ^ (-((H.edgeFinset.card : ℤ) - 1)) * kernelCutNorm μ X := by
  have hr2 : 2 ≤ Fintype.card V := two_le_card_of_edgeFinset_nonempty hH
  have hθ0 : 0 ≤ p ^ (-((H.edgeFinset.card : ℤ) - 1)) := zpow_nonneg hp.1.le _
  have hγ_inv := gamma_inv_eq H hH hp.1
  have hγ0 : 0 ≤ (singleEdgeGamma H p)⁻¹ := by rw [hγ_inv]; positivity
  have hB : kernelCutNorm μ (multiEdgeMap μ H p U X) ≤
      (2 : ℝ) ^ H.edgeFinset.card * (4 * kernelCutNorm μ X) :=
    kernelCutNorm_multiEdgeMap_le_of_term_le μ H hH hp U X
      (mul_nonneg (by norm_num) (kernelCutNorm_nonneg μ X))
      fun J v w hvw ↦ @kernelCutNorm_selectedEdgeMap_le Ω _ _ _ μ _ V _ _
        (spanningSubgraph J.1) (Classical.decRel _) v w
        (selectedOrientedEdge H J).1 (selectedOrientedEdge H J).2 hvw
        (adj_selectedOrientedEdge H J) U hUbdd X
  have hP := kernelCutNorm_marginalP_le μ hr2 (multiEdgeMap μ H p U X)
  have hrew : correctionMap μ H p U X = fun x y ↦
      (singleEdgeGamma H p)⁻¹ * marginalP μ (Fintype.card V) (multiEdgeMap μ H p U X) x y := by
    ext x y; exact correctionMap_def μ H p U X x y
  rw [hrew, kernelCutNorm_smul, abs_of_nonneg hγ0]
  refine (mul_le_mul_of_nonneg_left (hP.trans (mul_le_mul_of_nonneg_left hB (by norm_num)))
    hγ0).trans ?_
  rw [hγ_inv, correctionOpConst_def]
  set R_fac := ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) / (2 * (H.edgeFinset.card : ℝ))
  have hle_R : R_fac ≤ R_fac + 1 := le_add_of_nonneg_right zero_le_one
  have hfac_0 : 0 ≤ 16 * (2 : ℝ) ^ H.edgeFinset.card *
      p ^ (-((H.edgeFinset.card : ℤ) - 1)) * kernelCutNorm μ X := by
    have := kernelCutNorm_nonneg μ X; positivity
  calc R_fac * p ^ (-((H.edgeFinset.card : ℤ) - 1)) *
        (4 * ((2 : ℝ) ^ H.edgeFinset.card * (4 * kernelCutNorm μ X)))
      = R_fac * (16 * (2 : ℝ) ^ H.edgeFinset.card *
          p ^ (-((H.edgeFinset.card : ℤ) - 1)) * kernelCutNorm μ X) := by ring
    _ ≤ (R_fac + 1) * (16 * (2 : ℝ) ^ H.edgeFinset.card *
          p ^ (-((H.edgeFinset.card : ℤ) - 1)) * kernelCutNorm μ X) :=
        mul_le_mul_of_nonneg_right hle_R hfac_0
    _ = _ := by ring

private lemma card_edgeFinset_map_eq {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ι : V ↪ W) [DecidableRel (G.map ι).Adj] :
    (G.map ι).edgeFinset.card = G.edgeFinset.card := by
  have h : (G.map ι).edgeFinset = G.edgeFinset.map ι.sym2Map := by
    ext e; simp [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_map]
  rw [h, Finset.card_map]

private lemma kernelCutNorm_selectedEdgeMap_marginalP_rootedTwoDensity_le
    {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (F₁ : SimpleGraph V₁) [DecidableRel F₁.Adj] (hF₁ : 2 ≤ F₁.edgeFinset.card)
    (F₂ : SimpleGraph V₂) [DecidableRel F₂.Adj] (hF₂ : 2 ≤ F₂.edgeFinset.card)
    {b₁ c₁ i₁ j₁ : V₁} (hb₁c₁ : b₁ ≠ c₁) (hij₁ : F₁.Adj i₁ j₁)
    {b₂ c₂ : V₂} (hb₂c₂ : b₂ ≠ c₂) {r : ℕ} (hr : 2 ≤ r)
    {U : Ω → Ω → ℝ} (hUsymm : ∀ x y, U x y = U y x) (hUbdd : ∀ x y, |U x y| ≤ 1) :
    kernelCutNorm μ (selectedEdgeMap μ F₁ b₁ c₁ i₁ j₁ U
      (marginalP μ r (rootedTwoDensity μ F₂ U b₂ c₂))) ≤
      4 * substConst * ((kernelCutNorm μ U) ^ (5 / 4 : ℝ) + degreeVariance μ U +
        Real.sqrt (degreeVariance μ U * kernelCutNorm μ U)) := by
  let _ : DecidableRel (F₂.map Function.Embedding.some).Adj := Classical.decRel _
  let _ : DecidableRel (F₂.map (Function.Embedding.inl : V₂ ↪ V₂ ⊕ Bool)).Adj := Classical.decRel _
  set K := rootedTwoDensity μ F₂ U b₂ c₂
  set E := (kernelCutNorm μ U) ^ (5 / 4 : ℝ) + degreeVariance μ U +
    Real.sqrt (degreeVariance μ U * kernelCutNorm μ U)
  set η₁ := ((r : ℝ) - 2) / ((r : ℝ) - 1)
  set η₂ := ((r : ℝ) - 2) / (r : ℝ)
  have hPK : marginalP μ r K = fun u v ↦
      ((K u v + (-η₁) * marginX μ K u v) + (-η₁) * marginY μ K u v) +
        η₂ * avgKernel μ K u v := by
    ext u v; simp only [marginalP_apply, η₁, η₂]; ring
  have hexp : selectedEdgeMap μ F₁ b₁ c₁ i₁ j₁ U (marginalP μ r K) = fun x y ↦
      ((selectedEdgeMap μ F₁ b₁ c₁ i₁ j₁ U K x y +
          (-η₁) * selectedEdgeMap μ F₁ b₁ c₁ i₁ j₁ U (marginX μ K) x y) +
        (-η₁) * selectedEdgeMap μ F₁ b₁ c₁ i₁ j₁ U (marginY μ K) x y) +
        η₂ * selectedEdgeMap μ F₁ b₁ c₁ i₁ j₁ U (avgKernel μ K) x y := by
    ext x y
    rw [hPK, selectedEdgeMap_add μ, selectedEdgeMap_add μ, selectedEdgeMap_add μ,
      selectedEdgeMap_smul, selectedEdgeMap_smul, selectedEdgeMap_smul]
  have hF₂_some : 2 ≤ (F₂.map Function.Embedding.some).edgeFinset.card := by
    rwa [card_edgeFinset_map_eq]
  have hF₂_inl : 2 ≤ (F₂.map (Function.Embedding.inl : V₂ ↪ V₂ ⊕ Bool)).edgeFinset.card := by
    rwa [card_edgeFinset_map_eq]
  have hb_Rx : kernelCutNorm μ (selectedEdgeMap μ F₁ b₁ c₁ i₁ j₁ U (marginX μ K)) ≤
      substConst * E := by
    rw [marginX_rootedTwoDensity μ F₂ U hb₂c₂]
    exact lemma_substitution μ F₁ hF₁ (F₂.map Function.Embedding.some) hF₂_some hb₁c₁ hij₁
      (by simp) hUsymm hUbdd
  have hb_Ry : kernelCutNorm μ (selectedEdgeMap μ F₁ b₁ c₁ i₁ j₁ U (marginY μ K)) ≤
      substConst * E := by
    rw [marginY_rootedTwoDensity μ F₂ U hb₂c₂]
    exact lemma_substitution μ F₁ hF₁ (F₂.map Function.Embedding.some) hF₂_some hb₁c₁ hij₁
      (by simp) hUsymm hUbdd
  have hb_J : kernelCutNorm μ (selectedEdgeMap μ F₁ b₁ c₁ i₁ j₁ U (avgKernel μ K)) ≤
      substConst * E := by
    rw [avgKernel_rootedTwoDensity μ F₂ U hb₂c₂]
    exact lemma_substitution μ F₁ hF₁ (F₂.map (Function.Embedding.inl : V₂ ↪ V₂ ⊕ Bool))
      hF₂_inl hb₁c₁ hij₁ (by simp) hUsymm hUbdd
  have hSE0 : 0 ≤ substConst * E :=
    mul_nonneg substConst_pos.le (add_nonneg (add_nonneg
      (Real.rpow_nonneg (kernelCutNorm_nonneg μ U) _) (degreeVariance_nonneg μ U))
      (Real.sqrt_nonneg _))
  rw [hexp, mul_assoc]
  exact kernelCutNorm_four_combo_le μ hr hSE0 _ _ _ _
    (lemma_substitution μ F₁ hF₁ F₂ hF₂ hb₁c₁ hij₁ hb₂c₂ hUsymm hUbdd) hb_Rx hb_Ry hb_J

private lemma linear_sum_apply {α ι : Type*} (s : Finset ι) (f : ι → α → α → ℝ)
    (T : (α → α → ℝ) → α → α → ℝ)
    (h0 : ∀ x y, T (fun _ _ ↦ 0) x y = 0)
    (hadd : ∀ K L x y, T (fun u v ↦ K u v + L u v) x y = T K x y + T L x y) (x y : α) :
    T (fun u v ↦ ∑ i ∈ s, f i u v) x y = ∑ i ∈ s, T (f i) x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact h0 x y
  | insert i s hi ih =>
    have hrew : (fun u v ↦ ∑ j ∈ insert i s, f j u v) =
        fun u v ↦ f i u v + ∑ j ∈ s, f j u v := by
      ext u v; exact Finset.sum_insert hi
    rw [hrew, hadd, ih, Finset.sum_insert hi]

/-- Explicit constant `C_H > 0` in the composed correction bound. -/
noncomputable def squaredCorrectionConst {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] : ℝ :=
  16 * substConst * ((2 : ℝ) ^ H.edgeFinset.card) ^ 2 *
    (((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) / (2 * (H.edgeFinset.card : ℝ)) + 1) ^ 2

theorem squaredCorrectionConst_def {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    squaredCorrectionConst H =
      16 * substConst * ((2 : ℝ) ^ H.edgeFinset.card) ^ 2 *
        (((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) /
          (2 * (H.edgeFinset.card : ℝ)) + 1) ^ 2 := by rfl

/-- `squaredCorrectionConst H` is strictly positive. -/
theorem squaredCorrectionConst_pos {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] : 0 < squaredCorrectionConst H := by
  rw [squaredCorrectionConst_def]; have := substConst_pos; positivity

/-- Explicit composed correction bound:
`‖\mathcal{A}_U (\mathcal{A}_U U)‖_□ ≤ squaredCorrectionConst H * (p^{-(m - 1)})^2 * (...)`. -/
theorem kernelCutNorm_correctionMap_self_le {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hH : H.edgeFinset.Nonempty)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    {U : Ω → Ω → ℝ} (hUsymm : ∀ x y, U x y = U y x) (hUbdd : ∀ x y, |U x y| ≤ 1) :
    kernelCutNorm μ (correctionMap μ H p U (correctionMap μ H p U U)) ≤
      squaredCorrectionConst H * (p ^ (-((H.edgeFinset.card : ℤ) - 1))) ^ 2 *
        ((kernelCutNorm μ U) ^ (5 / 4 : ℝ) + degreeVariance μ U +
          Real.sqrt (degreeVariance μ U * kernelCutNorm μ U)) := by
  let _ : ∀ J : Finset (Sym2 V), DecidableRel (spanningSubgraph J).Adj := fun _ ↦ Classical.decRel _
  let r := Fintype.card V
  let m := H.edgeFinset.card
  have hr2 : 2 ≤ r := two_le_card_of_edgeFinset_nonempty hH
  set E := (kernelCutNorm μ U) ^ (5 / 4 : ℝ) + degreeVariance μ U +
    Real.sqrt (degreeVariance μ U * kernelCutNorm μ U)
  have hE0 : 0 ≤ E := add_nonneg (add_nonneg
    (Real.rpow_nonneg (kernelCutNorm_nonneg μ U) _) (degreeVariance_nonneg μ U))
    (Real.sqrt_nonneg _)
  have hγ_inv := gamma_inv_eq H hH hp.1
  let Y := marginalP μ r (multiEdgeMap μ H p U U)
  have hcomp : correctionMap μ H p U (correctionMap μ H p U U) = fun x y ↦
      ((singleEdgeGamma H p)⁻¹) ^ 2 * marginalP μ r (multiEdgeMap μ H p U Y) x y := by
    ext x y
    have hY_eq : correctionMap μ H p U U = fun u v ↦ (singleEdgeGamma H p)⁻¹ * Y u v := by
      ext u v; exact correctionMap_def μ H p U U u v
    rw [hY_eq, correctionMap_smul μ, correctionMap_def]
    ring
  rw [hcomp, kernelCutNorm_smul, abs_of_nonneg (sq_nonneg _)]
  let denom : ℝ := ((r * (r - 1) : ℕ) : ℝ)
  have hinner_term : ∀ (J₁ : {J // J ∈ multiEdgeFinsets H}) (v₁ w₁ : V), v₁ ≠ w₁ →
      kernelCutNorm μ (selectedEdgeMap μ (spanningSubgraph J₁.1) v₁ w₁
        (selectedOrientedEdge H J₁).1 (selectedOrientedEdge H J₁).2 U Y) ≤
      (2 : ℝ) ^ m * (4 * substConst * E) := fun J₁ v₁ w₁ hv₁w₁ ↦ by
    let F₁ := spanningSubgraph J₁.1
    let i₁ := (selectedOrientedEdge H J₁).1
    let j₁ := (selectedOrientedEdge H J₁).2
    have hij₁ : F₁.Adj i₁ j₁ := adj_selectedOrientedEdge H J₁
    have hF₁_card : 2 ≤ F₁.edgeFinset.card := by
      have hm_filt := Finset.mem_filter.mp J₁.2
      rw [edgeFinset_spanningSubgraph (Finset.mem_powerset.mp hm_filt.1)]
      exact hm_filt.2
    let T : (Ω → Ω → ℝ) → Ω → Ω → ℝ := fun K ↦ selectedEdgeMap μ F₁ v₁ w₁ i₁ j₁ U (marginalP μ r K)
    have hT0 : ∀ x y, T (fun _ _ ↦ 0) x y = 0 := fun x y ↦ by
      dsimp only [T]
      have hp0 : marginalP μ r (fun _ _ : Ω ↦ (0 : ℝ)) = 0 := by
        ext u v; exact marginalP_zero μ r u v
      rw [hp0, selectedEdgeMap_zero]
    have hTadd : ∀ K L x y, T (fun u v ↦ K u v + L u v) x y = T K x y + T L x y :=
      fun K L x y ↦ by
        dsimp only [T]
        have hpadd : marginalP μ r (fun u v ↦ K u v + L u v) =
            fun u v ↦ marginalP μ r K u v + marginalP μ r L u v := by
          ext u v; exact marginalP_add μ r K L u v
        rw [hpadd, selectedEdgeMap_add μ]
    have hTsmul : ∀ α K x y, T (fun u v ↦ α * K u v) x y = α * T K x y := fun α K x y ↦ by
      dsimp only [T]
      have hpsmul : marginalP μ r (fun u v ↦ α * K u v) =
          fun u v ↦ α * marginalP μ r K u v := by
        ext u v; exact marginalP_smul μ r α K u v
      rw [hpsmul, selectedEdgeMap_smul]
    have hTY_eq : selectedEdgeMap μ F₁ v₁ w₁ i₁ j₁ U Y = fun x y ↦
        denom⁻¹ * ∑ J₂ : {J // J ∈ multiEdgeFinsets H},
          p ^ (m - J₂.1.card) * ∑ v₂ : V, ∑ w₂ : V,
            if v₂ = w₂ then 0
            else T (rootedTwoDensity μ (spanningSubgraph J₂.1) U v₂ w₂) x y := by
      ext x y
      change T (multiEdgeMap μ H p U U) x y = _
      have hBU : multiEdgeMap μ H p U U = fun u v ↦
          denom⁻¹ * ∑ J₂ : {J // J ∈ multiEdgeFinsets H},
            p ^ (m - J₂.1.card) * ∑ v₂ : V, ∑ w₂ : V,
              if v₂ = w₂ then 0
              else rootedTwoDensity μ (spanningSubgraph J₂.1) U v₂ w₂ u v := by
        ext u v; rw [multiEdgeMap_def]
        congr 1; refine Finset.sum_congr rfl fun J₂ _ ↦ ?_; congr 1
        refine Finset.sum_congr rfl fun v₂ _ ↦ Finset.sum_congr rfl fun w₂ _ ↦ ?_
        by_cases hvw₂ : v₂ = w₂
        · simp [hvw₂]
        · simp only [hvw₂, ↓reduceIte, selectedEdgeMap_self_eq_rootedTwoDensity μ
            (spanningSubgraph J₂.1) v₂ w₂ (selectedOrientedEdge H J₂).1
            (selectedOrientedEdge H J₂).2 (adj_selectedOrientedEdge H J₂) hUsymm]
      rw [hBU, hTsmul, linear_sum_apply _ _ T hT0 hTadd]
      congr 1; refine Finset.sum_congr rfl fun J₂ _ ↦ ?_
      rw [hTsmul, linear_sum_apply _ _ T hT0 hTadd]
      congr 1; refine Finset.sum_congr rfl fun v₂ _ ↦ ?_
      rw [linear_sum_apply _ _ T hT0 hTadd]
      refine Finset.sum_congr rfl fun w₂ _ ↦ ?_
      by_cases hvw₂ : v₂ = w₂
      · simp only [hvw₂, ↓reduceIte]; exact hT0 x y
      · simp only [hvw₂, ↓reduceIte]
    rw [hTY_eq]
    refine kernelCutNorm_weighted_multiEdge_sum_le μ H hH hp
      (fun J₂ v₂ w₂ ↦ T (rootedTwoDensity μ (spanningSubgraph J₂.1) U v₂ w₂))
      (mul_nonneg (mul_nonneg (by norm_num) substConst_pos.le) hE0) fun J₂ v₂ w₂ hvw₂ ↦ ?_
    have hF₂_card : 2 ≤ (spanningSubgraph J₂.1).edgeFinset.card := by
      have hm_filt := Finset.mem_filter.mp J₂.2
      rw [edgeFinset_spanningSubgraph (Finset.mem_powerset.mp hm_filt.1)]
      exact hm_filt.2
    exact kernelCutNorm_selectedEdgeMap_marginalP_rootedTwoDensity_le μ
      F₁ hF₁_card (spanningSubgraph J₂.1) hF₂_card hv₁w₁ hij₁ hvw₂ hr2 hUsymm hUbdd
  have h2m_0 : 0 ≤ (2 : ℝ) ^ m := pow_nonneg (by norm_num) m
  have hBY := kernelCutNorm_multiEdgeMap_le_of_term_le μ H hH hp U Y
    (mul_nonneg h2m_0 (mul_nonneg (mul_nonneg (by norm_num) substConst_pos.le) hE0)) hinner_term
  have hP_outer := (kernelCutNorm_marginalP_le μ hr2 (multiEdgeMap μ H p U Y)).trans
    (mul_le_mul_of_nonneg_left hBY (by norm_num))
  refine (mul_le_mul_of_nonneg_left hP_outer (sq_nonneg _)).trans ?_
  rw [hγ_inv, squaredCorrectionConst_def]
  set R_fac := ((r * (r - 1) : ℕ) : ℝ) / (2 * (m : ℝ))
  have hR0 : 0 ≤ R_fac := by dsimp only [R_fac]; positivity
  have hR_le : R_fac ^ 2 ≤ (R_fac + 1) ^ 2 := by nlinarith
  have hθ2_0 : 0 ≤ (p ^ (-((m : ℤ) - 1))) ^ 2 := sq_nonneg _
  have h16_0 : 0 ≤ 16 * substConst * ((2 : ℝ) ^ m) ^ 2 := by
    have := substConst_pos; positivity
  calc (R_fac * p ^ (-((m : ℤ) - 1))) ^ 2 *
        (4 * ((2 : ℝ) ^ m * ((2 : ℝ) ^ m * (4 * substConst * E))))
      = (16 * substConst * ((2 : ℝ) ^ m) ^ 2) * R_fac ^ 2 *
          (p ^ (-((m : ℤ) - 1))) ^ 2 * E := by ring
    _ ≤ (16 * substConst * ((2 : ℝ) ^ m) ^ 2) * (R_fac + 1) ^ 2 *
          (p ^ (-((m : ℤ) - 1))) ^ 2 * E := by
        have h1 : (16 * substConst * ((2 : ℝ) ^ m) ^ 2) * R_fac ^ 2 ≤
            (16 * substConst * ((2 : ℝ) ^ m) ^ 2) * (R_fac + 1) ^ 2 :=
          mul_le_mul_of_nonneg_left hR_le h16_0
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hθ2_0) hE0

end SquaredCorrectionProof

/-- Composed correction estimate: there exists `C_H > 0` depending only on `H` such that
`‖\mathcal{A}_U^2 U‖_□ ≤ C_H p^{-2(m-1)} (d^{5/4} + A_2 + √(A_2 d))`. -/
theorem lemma_squaredcorrection {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hH : H.edgeFinset.Nonempty) :
    ∃ C > (0 : ℝ), ∀ {p : ℝ}, p ∈ Set.Ioo (0 : ℝ) 1 →
      ∀ {Ω : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
        (μ : Measure Ω) [IsProbabilityMeasure μ]
        {U : Ω → Ω → ℝ}, (∀ x y, U x y = U y x) → (∀ x y, |U x y| ≤ 1) →
        kernelCutNorm μ (correctionMap μ H p U (correctionMap μ H p U U)) ≤
          C * (p ^ (-((H.edgeFinset.card : ℤ) - 1))) ^ 2 *
            ((kernelCutNorm μ U) ^ (5 / 4 : ℝ) + degreeVariance μ U +
              Real.sqrt (degreeVariance μ U * kernelCutNorm μ U)) := by
  refine ⟨squaredCorrectionConst H, squaredCorrectionConst_pos H, ?_⟩
  intro _ hp _ _ _ _ μ _ _ hUsymm hUbdd
  exact kernelCutNorm_correctionMap_self_le μ H hH hp hUsymm hUbdd

end MultiEdgeAndCorrection

section GeneralLocalEstimate

private lemma rpow_le_rpow_of_le_one' {x a b : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (ha0 : 0 < a) (hab : a ≤ b) : x ^ b ≤ x ^ a := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · rw [Real.zero_rpow (lt_of_lt_of_le ha0 hab).ne', Real.zero_rpow ha0.ne']
  · exact Real.rpow_le_rpow_of_exponent_ge hx_pos hx1 hab

/-- Explicit constant `c_H ≥ 1` depending only on `H` in the general local estimate. -/
noncomputable def generalLocalConst {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] : ℝ :=
  let C_h : ℝ := 4 * polarizationB (Fintype.card V) *
    (((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) / (2 * (H.edgeFinset.card : ℝ)) + 1)
  let K₁ : ℝ := C_h + correctionOpConst H * C_h + squaredCorrectionConst H
  let C_deg : ℝ := generalDegreeConst H
  let M : ℝ := K₁ * Real.sqrt C_deg
  max 1 (2 * (K₁ + K₁ * C_deg + M + M ^ 2 / 2))

theorem generalLocalConst_def {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    generalLocalConst H =
      let C_h : ℝ := 4 * polarizationB (Fintype.card V) *
        (((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) / (2 * (H.edgeFinset.card : ℝ)) + 1)
      let K₁ : ℝ := C_h + correctionOpConst H * C_h + squaredCorrectionConst H
      let C_deg : ℝ := generalDegreeConst H
      let M : ℝ := K₁ * Real.sqrt C_deg
      max 1 (2 * (K₁ + K₁ * C_deg + M + M ^ 2 / 2)) := by rfl

/-- `generalLocalConst H` is at least `1`. -/
theorem one_le_generalLocalConst {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] : 1 ≤ generalLocalConst H :=
  le_max_left _ _

/-- General local cut-norm discrepancy estimate: for every finite graph `H` with `m ≥ 1` edges,
there exists `c_H ≥ 1` depending only on `H` such that for every `p ∈ (0, 1)` there exists
`L` with `1 ≤ L ≤ c_H p^{-6m}` bounding `‖W - p‖_□ ≤ L (def_{H,p}(W) + ‖W - p‖_□^{5/4})` across
all finite probability spaces `(Ω, μ)` and symmetric `[0, 1]`-valued kernels `W`. -/
theorem proposition_general_local {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hH : H.edgeFinset.Nonempty) :
    ∃ c_H : ℝ, 1 ≤ c_H ∧ ∀ {p : ℝ}, p ∈ Set.Ioo (0 : ℝ) 1 →
      ∃ L : ℝ, 1 ≤ L ∧ L ≤ c_H * p ^ (-(6 * (H.edgeFinset.card : ℤ))) ∧
        ∀ {Ω : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
          (μ : Measure Ω) [IsProbabilityMeasure μ]
          (W : Ω → Ω → ℝ), (∀ x y, W x y = W y x) → (∀ x y, W x y ∈ Set.Icc (0 : ℝ) 1) →
          kernelCutNorm μ (fun x y ↦ W x y - p) ≤
            L * (hereditaryDefect μ H W p +
              (kernelCutNorm μ (fun x y ↦ W x y - p)) ^ (5 / 4 : ℝ)) := by
  classical
  let m := H.edgeFinset.card
  let r := Fintype.card V
  have hm1 : 1 ≤ m := Finset.card_pos.mpr hH
  have hr2 : 2 ≤ r := two_le_card_of_edgeFinset_nonempty hH
  refine ⟨generalLocalConst H, one_le_generalLocalConst H, fun {p} hp ↦ ?_⟩
  have hp0 : 0 < p := hp.1
  have hp1 : p < 1 := hp.2
  let L : ℝ := generalLocalConst H * p ^ (-(6 * (m : ℤ)))
  have h1_le_p6m : 1 ≤ p ^ (-(6 * (m : ℤ))) := by
    rw [show -(6 * (m : ℤ)) = -((6 * m : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
    exact one_le_inv₀ (pow_pos hp0 _) |>.mpr (pow_le_one₀ hp0.le hp1.le)
  have h1_le_L : 1 ≤ L := by
    change 1 ≤ generalLocalConst H * p ^ (-(6 * (m : ℤ)))
    exact one_le_mul_of_one_le_of_one_le (one_le_generalLocalConst H) h1_le_p6m
  refine ⟨L, h1_le_L, le_rfl, fun {Ω} _ _ _ μ _ W hWsymm hWbdd ↦ ?_⟩
  let U : Ω → Ω → ℝ := fun x y ↦ W x y - p
  let d : ℝ := kernelCutNorm μ U
  let ξ : ℝ := hereditaryDefect μ H W p
  let A₂ : ℝ := degreeVariance μ U
  let θ : ℝ := p ^ (-((m : ℤ) - 1))
  have hUsymm : ∀ x y, U x y = U y x := fun x y ↦ by dsimp only [U]; rw [hWsymm x y]
  have hUbdd : ∀ x y, |U x y| ≤ 1 := fun x y ↦
    abs_le.mpr ⟨by linarith [(hWbdd x y).1, hp1], by linarith [(hWbdd x y).2, hp0]⟩
  have hd0 : 0 ≤ d := kernelCutNorm_nonneg μ U
  have hd1 : d ≤ 1 := kernelCutNorm_le_of_abs_le μ hUbdd
  have hA2_0 : 0 ≤ A₂ := degreeVariance_nonneg μ U
  have hξ0 : 0 ≤ ξ := by
    nlinarith [(corollary_rooted μ H hH W p ξ le_rfl).2,
      kernelCutNorm_nonneg μ (avgRootedTwoDensity μ H W p),
      polarizationB_pos (by omega : 0 < r)]
  have hθ_eq : θ = (p ^ (m - 1))⁻¹ := by
    change p ^ (-((m : ℤ) - 1)) = (p ^ (m - 1))⁻¹
    rw [show -((m : ℤ) - 1) = -((m - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
  have h1_le_θ : 1 ≤ θ := by
    rw [hθ_eq]
    exact one_le_inv₀ (pow_pos hp0 _) |>.mpr (pow_le_one₀ hp0.le hp1.le)
  have hθ0 : 0 ≤ θ := zero_le_one.trans h1_le_θ
  have hθ6_le : θ ^ 6 ≤ p ^ (-(6 * (m : ℤ))) := by
    rw [hθ_eq, inv_pow, ← pow_mul,
      show -(6 * (m : ℤ)) = -((6 * m : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
    exact inv_anti₀ (pow_pos hp0 _) (pow_le_pow_of_le_one hp0.le hp1.le (by omega))
  let h : Ω → Ω → ℝ := fun x y ↦
    (singleEdgeGamma H p)⁻¹ * marginalP μ r (avgRootedTwoDensity μ H W p) x y
  have hγ_pos : 0 < singleEdgeGamma H p := by
    rw [singleEdgeGamma_def]
    exact div_pos (mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr (by omega))) (pow_pos hp0 _))
      (Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega)))
  have hh_eq : h = fun x y ↦ U x y + correctionMap μ H p U U x y := by
    ext x y
    dsimp only [h]
    rw [avgRootedTwoDensity_eq_marginalL_add_multiEdgeMap μ H hH W hWsymm p,
      marginalP_add μ, marginalP_smul, marginalP_marginalL μ hr2, mul_add, ← mul_assoc,
      inv_mul_cancel₀ hγ_pos.ne', one_mul, correctionMap_def]
  have hcancel : U = fun x y ↦
      (h x y + (-1 : ℝ) * correctionMap μ H p U h x y) +
        correctionMap μ H p U (correctionMap μ H p U U) x y := by
    ext x y
    have hAh : correctionMap μ H p U h x y =
        correctionMap μ H p U U x y +
          correctionMap μ H p U (correctionMap μ H p U U) x y := by
      rw [hh_eq, correctionMap_add μ]
    have hhx : h x y = U x y + correctionMap μ H p U U x y := congrFun (congrFun hh_eq x) y
    linarith
  have hd_tri : d ≤ kernelCutNorm μ h + kernelCutNorm μ (correctionMap μ H p U h) +
      kernelCutNorm μ (correctionMap μ H p U (correctionMap μ H p U U)) := by
    change kernelCutNorm μ U ≤ _
    conv_lhs => rw [hcancel]
    refine (kernelCutNorm_add_le μ _ _).trans (add_le_add ?_ le_rfl)
    refine (kernelCutNorm_add_le μ _ _).trans ?_
    rw [kernelCutNorm_smul μ (-1), abs_neg, abs_one, one_mul]
  let R_fac : ℝ := ((r * (r - 1) : ℕ) : ℝ) / (2 * (m : ℝ))
  have hR0 : 0 ≤ R_fac :=
    div_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
  let C_h : ℝ := 4 * polarizationB r * (R_fac + 1)
  have hCh0 : 0 ≤ C_h :=
    mul_nonneg (mul_nonneg (by norm_num) (polarizationB_nonneg r))
      (add_nonneg hR0 zero_le_one)
  have hh_cut : kernelCutNorm μ h ≤ C_h * θ * ξ := by
    dsimp only [h]
    rw [kernelCutNorm_smul, abs_of_pos (inv_pos.mpr hγ_pos), gamma_inv_eq H hH hp0]
    have hPM := (kernelCutNorm_marginalP_le μ hr2 (avgRootedTwoDensity μ H W p)).trans
      (mul_le_mul_of_nonneg_left (corollary_rooted μ H hH W p ξ le_rfl).2 (by norm_num))
    refine (mul_le_mul_of_nonneg_left hPM (mul_nonneg hR0 hθ0)).trans ?_
    have hle_R : R_fac ≤ R_fac + 1 := le_add_of_nonneg_right zero_le_one
    have hfac : 0 ≤ 4 * polarizationB r * θ * ξ :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (polarizationB_nonneg r)) hθ0) hξ0
    calc R_fac * θ * (4 * (polarizationB r * ξ))
        = R_fac * (4 * polarizationB r * θ * ξ) := by ring
      _ ≤ (R_fac + 1) * (4 * polarizationB r * θ * ξ) := mul_le_mul_of_nonneg_right hle_R hfac
      _ = C_h * θ * ξ := by dsimp only [C_h]; ring
  have hAh_cut : kernelCutNorm μ (correctionMap μ H p U h) ≤
      correctionOpConst H * C_h * θ ^ 2 * ξ := by
    refine (kernelCutNorm_correctionMap_le μ H hH hp hUbdd h).trans ?_
    have hop0 : 0 ≤ correctionOpConst H := (correctionOpConst_pos H).le
    exact (mul_le_mul_of_nonneg_left hh_cut (mul_nonneg hop0 hθ0)).trans_eq (by
      change correctionOpConst H * θ * (C_h * θ * ξ) = _; ring)
  have hA2U_cut : kernelCutNorm μ (correctionMap μ H p U (correctionMap μ H p U U)) ≤
      squaredCorrectionConst H * θ ^ 2 * (d ^ (5 / 4 : ℝ) + A₂ + Real.sqrt (A₂ * d)) :=
    kernelCutNorm_correctionMap_self_le μ H hH hp hUsymm hUbdd
  let K₁ : ℝ := C_h + correctionOpConst H * C_h + squaredCorrectionConst H
  have hK₁_pos : 0 < K₁ := by
    dsimp only [K₁]
    have := correctionOpConst_pos H
    have := squaredCorrectionConst_pos H
    positivity
  have hd54_0 : 0 ≤ d ^ (5 / 4 : ℝ) := Real.rpow_nonneg hd0 _
  have hd_step1 : d ≤ K₁ * θ ^ 2 * ξ + K₁ * θ ^ 2 * d ^ (5 / 4 : ℝ) +
      K₁ * θ ^ 2 * A₂ + K₁ * θ ^ 2 * Real.sqrt (A₂ * d) := by
    have hθ_le_θ2 : θ ≤ θ ^ 2 := by nlinarith
    have hh_cut2 : kernelCutNorm μ h ≤ C_h * θ ^ 2 * ξ :=
      hh_cut.trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hθ_le_θ2 hCh0) hξ0))
    have hsq0 : 0 ≤ Real.sqrt (A₂ * d) := Real.sqrt_nonneg _
    have hop0 : 0 ≤ correctionOpConst H * C_h :=
      mul_nonneg (correctionOpConst_pos H).le hCh0
    have hsc0 : 0 ≤ squaredCorrectionConst H := (squaredCorrectionConst_pos H).le
    have hθ2_0 : 0 ≤ θ ^ 2 := sq_nonneg θ
    have e1 : (C_h + correctionOpConst H * C_h) * θ ^ 2 * ξ ≤ K₁ * θ ^ 2 * ξ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hsc0) hθ2_0) hξ0
    have e2 : squaredCorrectionConst H * θ ^ 2 * (d ^ (5 / 4 : ℝ) + A₂ + Real.sqrt (A₂ * d)) ≤
        K₁ * θ ^ 2 * (d ^ (5 / 4 : ℝ) + A₂ + Real.sqrt (A₂ * d)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (add_nonneg hCh0 hop0)) hθ2_0)
        (add_nonneg (add_nonneg hd54_0 hA2_0) hsq0)
    linarith [hd_tri, hh_cut2, hAh_cut, hA2U_cut, e1, e2]
  let C_deg : ℝ := generalDegreeConst H
  have hCdeg_pos : 0 < C_deg := generalDegreeConst_pos H
  have hdeg : A₂ ≤ C_deg * θ ^ 2 * (ξ + d ^ 2) := by
    have h := degreeVariance_le_generalDegreeConst μ H hH W hWsymm hWbdd p hp
    have hexp : p ^ (-(2 * ((H.edgeFinset.card : ℤ) - 1))) = θ ^ 2 := by
      rw [hθ_eq, inv_pow, ← pow_mul,
        show -(2 * ((H.edgeFinset.card : ℤ) - 1)) = -(((m - 1) * 2 : ℕ) : ℤ) by
          change -(2 * ((m : ℤ) - 1)) = _; omega,
        zpow_neg, zpow_natCast]
    rw [hexp] at h
    exact h
  have hd2_le : d ^ 2 ≤ d ^ (5 / 4 : ℝ) := by
    rw [← Real.rpow_natCast d 2]
    exact rpow_le_rpow_of_le_one' hd0 hd1 (by norm_num) (by norm_num)
  have hd32_le : d * Real.sqrt d ≤ d ^ (5 / 4 : ℝ) := by
    have heq : d * Real.sqrt d = d ^ (3 / 2 : ℝ) := by
      rcases eq_or_lt_of_le hd0 with hd_eq | hd_pos
      · rw [← hd_eq]; simp [Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
      · rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hd_pos.le (by norm_num)]
        norm_num
    rw [heq]
    exact rpow_le_rpow_of_le_one' hd0 hd1 (by norm_num) (by norm_num)
  have hA2_term : K₁ * θ ^ 2 * A₂ ≤ K₁ * C_deg * θ ^ 4 * (ξ + d ^ (5 / 4 : ℝ)) := by
    have h1 : A₂ ≤ C_deg * θ ^ 2 * (ξ + d ^ (5 / 4 : ℝ)) :=
      hdeg.trans (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hCdeg_pos.le (sq_nonneg θ)))
    exact (mul_le_mul_of_nonneg_left h1 (mul_nonneg hK₁_pos.le (sq_nonneg θ))).trans_eq (by ring)
  let M : ℝ := K₁ * Real.sqrt C_deg
  have hM0 : 0 ≤ M := mul_nonneg hK₁_pos.le (Real.sqrt_nonneg _)
  have hsqrt_A2d : Real.sqrt (A₂ * d) ≤
      Real.sqrt C_deg * θ * (Real.sqrt (ξ * d) + d * Real.sqrt d) := by
    have hrhs0 : 0 ≤ Real.sqrt C_deg * θ * (Real.sqrt (ξ * d) + d * Real.sqrt d) :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hθ0)
        (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hd0 (Real.sqrt_nonneg _)))
    rw [← Real.sqrt_sq hrhs0]
    refine Real.sqrt_le_sqrt ?_
    have h1 : A₂ * d ≤ C_deg * θ ^ 2 * (ξ * d + d ^ 3) :=
      (mul_le_mul_of_nonneg_right hdeg hd0).trans_eq (by ring)
    refine h1.trans ?_
    have hsq_C : (Real.sqrt C_deg) ^ 2 = C_deg := Real.sq_sqrt hCdeg_pos.le
    have hsq_ξd : (Real.sqrt (ξ * d)) ^ 2 = ξ * d := Real.sq_sqrt (mul_nonneg hξ0 hd0)
    have hsq_d : (Real.sqrt d) ^ 2 = d := Real.sq_sqrt hd0
    have hcross : 0 ≤ 2 * Real.sqrt (ξ * d) * (d * Real.sqrt d) := by positivity
    calc C_deg * θ ^ 2 * (ξ * d + d ^ 3)
        ≤ C_deg * θ ^ 2 * ((Real.sqrt (ξ * d)) ^ 2 +
            2 * Real.sqrt (ξ * d) * (d * Real.sqrt d) + d ^ 2 * (Real.sqrt d) ^ 2) := by
          rw [hsq_ξd, hsq_d]
          exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hCdeg_pos.le (sq_nonneg θ))
      _ = (Real.sqrt C_deg * θ * (Real.sqrt (ξ * d) + d * Real.sqrt d)) ^ 2 := by
          rw [mul_pow, mul_pow, hsq_C]; ring
  have hyoung : M * θ ^ 3 * Real.sqrt (ξ * d) ≤ d / 2 + (M ^ 2 / 2) * θ ^ 6 * ξ := by
    rw [Real.sqrt_mul hξ0 d]
    have hsq_ξ : (Real.sqrt ξ) ^ 2 = ξ := Real.sq_sqrt hξ0
    have hsq_d : (Real.sqrt d) ^ 2 = d := Real.sq_sqrt hd0
    have hnonneg := sq_nonneg (Real.sqrt d - M * θ ^ 3 * Real.sqrt ξ)
    have hexp_sq : (Real.sqrt d - M * θ ^ 3 * Real.sqrt ξ) ^ 2 =
        d - 2 * (M * θ ^ 3 * (Real.sqrt ξ * Real.sqrt d)) + M ^ 2 * θ ^ 6 * ξ := by
      calc (Real.sqrt d - M * θ ^ 3 * Real.sqrt ξ) ^ 2
          = (Real.sqrt d) ^ 2 - 2 * (M * θ ^ 3 * (Real.sqrt ξ * Real.sqrt d)) +
              M ^ 2 * θ ^ 6 * (Real.sqrt ξ) ^ 2 := by ring
        _ = _ := by rw [hsq_d, hsq_ξ]
    linarith
  have hsqrt_term : K₁ * θ ^ 2 * Real.sqrt (A₂ * d) ≤
      d / 2 + (M ^ 2 / 2) * θ ^ 6 * ξ + M * θ ^ 3 * d ^ (5 / 4 : ℝ) := by
    have h1 := (mul_le_mul_of_nonneg_left hsqrt_A2d (mul_nonneg hK₁_pos.le (sq_nonneg θ))).trans_eq
      (show K₁ * θ ^ 2 * (Real.sqrt C_deg * θ * (Real.sqrt (ξ * d) + d * Real.sqrt d)) =
        M * θ ^ 3 * Real.sqrt (ξ * d) + M * θ ^ 3 * (d * Real.sqrt d) by
        dsimp only [M]; ring)
    have h2 : M * θ ^ 3 * (d * Real.sqrt d) ≤ M * θ ^ 3 * d ^ (5 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_left hd32_le (mul_nonneg hM0 (pow_nonneg hθ0 3))
    linarith [h1, hyoung, h2]
  have hθ2_6 : θ ^ 2 ≤ θ ^ 6 := pow_le_pow_right₀ h1_le_θ (by omega)
  have hθ3_6 : θ ^ 3 ≤ θ ^ 6 := pow_le_pow_right₀ h1_le_θ (by omega)
  have hθ4_6 : θ ^ 4 ≤ θ ^ 6 := pow_le_pow_right₀ h1_le_θ (by omega)
  have hd_half : d / 2 ≤
      (K₁ + K₁ * C_deg + M + M ^ 2 / 2) * θ ^ 6 * (ξ + d ^ (5 / 4 : ℝ)) := by
    have b1 : K₁ * θ ^ 2 * ξ ≤ K₁ * θ ^ 6 * ξ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ2_6 hK₁_pos.le) hξ0
    have b2 : K₁ * θ ^ 2 * d ^ (5 / 4 : ℝ) ≤ K₁ * θ ^ 6 * d ^ (5 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ2_6 hK₁_pos.le) hd54_0
    have b3 : K₁ * C_deg * θ ^ 4 * (ξ + d ^ (5 / 4 : ℝ)) ≤
        K₁ * C_deg * θ ^ 6 * (ξ + d ^ (5 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hθ4_6 (mul_nonneg hK₁_pos.le hCdeg_pos.le))
        (add_nonneg hξ0 hd54_0)
    have b4 : M * θ ^ 3 * d ^ (5 / 4 : ℝ) ≤ M * θ ^ 6 * d ^ (5 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ3_6 hM0) hd54_0
    have b5 : 0 ≤ M * θ ^ 6 * ξ := mul_nonneg (mul_nonneg hM0 (pow_nonneg hθ0 6)) hξ0
    have b6 : 0 ≤ (M ^ 2 / 2) * θ ^ 6 * d ^ (5 / 4 : ℝ) := by positivity
    linarith [hd_step1, hA2_term, hsqrt_term, b1, b2, b3, b4, b5, b6]
  have hd_θ6 : d ≤ generalLocalConst H * θ ^ 6 * (ξ + d ^ (5 / 4 : ℝ)) := by
    have hcH : 2 * (K₁ + K₁ * C_deg + M + M ^ 2 / 2) ≤ generalLocalConst H := by
      rw [generalLocalConst_def]
      exact le_max_right _ _
    have hfac : 0 ≤ θ ^ 6 * (ξ + d ^ (5 / 4 : ℝ)) :=
      mul_nonneg (pow_nonneg hθ0 6) (add_nonneg hξ0 hd54_0)
    have hmul := mul_le_mul_of_nonneg_right hcH hfac
    linarith [hd_half, hmul]
  exact hd_θ6.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hθ6_le (zero_le_one.trans (one_le_generalLocalConst H)))
    (add_nonneg hξ0 hd54_0))

end GeneralLocalEstimate

end Papers.arxiv_2610_39317

end
