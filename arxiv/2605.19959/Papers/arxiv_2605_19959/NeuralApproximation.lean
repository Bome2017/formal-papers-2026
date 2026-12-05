module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamidreza Kamkari, Mohammad Sina Nabizadeh,
   Justin Solomon, "Learning Orthonormal Bases for Function Spaces", arXiv:2605.19959 (v1),
   https://arxiv.org/abs/2605.19959. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.NonPolynomialUniversal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2605_19959.UniversalApproximation

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Neural-Network Universal Approximation & Low-Rank Generator Parameterizations

Formalizes the rank-2 neural-network parameterization Eq. 6 (`\label{eq:rank-2-def}`), the
universal approximation corollary (`neurips_sections/theory1.tex` lines 26–28;
`appendix/existence_proof.tex` line 105), and the continuous rank-`r` generator parameterization
`K_θ(t) = U_θ(t)† (M_θ(t) - M_θ(t)ᵀ) U_θ(t)` (`neurips_sections/implementation.tex` Eq. 13,
`\label{eq:generator-parametrization}`) of Kamkari, Nabizadeh, and Solomon (`arXiv:2605.19959v1`).

## Main declarations

- `Papers.«arxiv-2605.19959».spacetimeVec`,
  `Papers.«arxiv-2605.19959».continuous_spacetimeVec`,
  `Papers.«arxiv-2605.19959».annSpacetimeContMap`
- `Papers.«arxiv-2605.19959».dense_ann_rankTwoFlow_in_soHS_l2`
- `Papers.«arxiv-2605.19959».continuous_real_sigmoid`,
  `Papers.«arxiv-2605.19959».dense_sigmoid_ann_rankTwoFlow_in_soHS_l2`
- `Papers.«arxiv-2605.19959».exists_sigmoid_ann_rankTwoFlow_witness_unitInterval`
- `Papers.«arxiv-2605.19959».rowsToEuclideanOp`,
  `Papers.«arxiv-2605.19959».lowRankSkewOp`,
  `Papers.«arxiv-2605.19959».isSkewAdjoint_lowRankSkewOp`,
  `Papers.«arxiv-2605.19959».finrank_range_lowRankSkewOp_le`,
  `Papers.«arxiv-2605.19959».isHilbertSchmidt_lowRankSkewOp`,
  `Papers.«arxiv-2605.19959».lowRankSkewOp_rankTwo_eq_rankTwoSkewOp`,
  `Papers.«arxiv-2605.19959».continuous_rowsToEuclideanOp`,
  `Papers.«arxiv-2605.19959».continuous_lowRankSkewOp`

## Source correspondence

- `neurips_sections/theory1.tex` (`\label{eq:rank-2-def}`, lines 26–28) and
  `appendix/existence_proof.tex` (line 105): `annSpacetimeContMap`,
  `dense_ann_rankTwoFlow_in_soHS_l2`, `dense_sigmoid_ann_rankTwoFlow_in_soHS_l2`.
- `neurips_sections/implementation.tex` (`\label{eq:generator-parametrization}`, lines 35–40):
  `rowsToEuclideanOp`, `lowRankSkewOp`, `isSkewAdjoint_lowRankSkewOp`,
  `finrank_range_lowRankSkewOp_le`, `isHilbertSchmidt_lowRankSkewOp`,
  `lowRankSkewOp_rankTwo_eq_rankTwoSkewOp`, `continuous_rowsToEuclideanOp`,
  `continuous_lowRankSkewOp`.
-/

public section

open Filter Matrix MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2605_19959

section NeuralRankTwoApproximation

/-- Spacetime embedding `(t, x) ↦ (t, x₀, ..., x_{d-1}) ∈ EuclideanSpace ℝ (Fin (d + 1))`. -/
noncomputable def spacetimeVec {d : ℕ} (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.cons t x.ofLp)

/-- Definitional expansion of `spacetimeVec`. -/
theorem spacetimeVec_def {d : ℕ} (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    spacetimeVec t x = WithLp.toLp 2 (Fin.cons t x.ofLp) := by
  unfold spacetimeVec; rfl

/-- Time coordinate evaluation `spacetimeVec t x 0 = t`. -/
@[simp]
theorem spacetimeVec_apply_zero {d : ℕ} (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    spacetimeVec t x 0 = t := by
  rw [spacetimeVec_def]; rfl

/-- Spatial coordinate evaluation `spacetimeVec t x i.succ = x i`. -/
@[simp]
theorem spacetimeVec_apply_succ {d : ℕ} (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    spacetimeVec t x i.succ = x i := by
  rw [spacetimeVec_def]; rfl

/-- Continuity of the spacetime embedding `spacetimeVec` in `(t, x)`. -/
theorem continuous_spacetimeVec {d : ℕ} :
    Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ spacetimeVec p.1 p.2 := by
  simp_rw [spacetimeVec_def]
  refine (PiLp.continuous_toLp 2 fun _ : Fin (d + 1) ↦ ℝ).comp ?_
  refine continuous_pi fun i ↦ Fin.cases continuous_fst ?_ i
  intro j
  exact (continuous_apply j).comp ((PiLp.continuous_ofLp 2 fun _ : Fin d ↦ ℝ).comp continuous_snd)

/-- Spatial continuous map `x ↦ Φ(t, x)` induced on `Ω ⊆ EuclideanSpace ℝ (Fin d)` at time `t`
by a scalar neural network `Φ : NeuralNetwork.ANN` of input dimension `d + 1`. -/
noncomputable def annSpacetimeContMap {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = d + 1) (hout : Φ.outDim = 1)
    (σ : ℝ → ℝ) (hσ : Continuous σ) (t : ℝ) : C(Ω, ℝ) where
  toFun x := Φ.realizeEuclidScalar σ hin hout (spacetimeVec t x.1)
  continuous_toFun :=
    (Φ.continuous_realizeEuclidScalar hσ hin hout).comp
      (continuous_spacetimeVec.comp (continuous_const.prodMk continuous_subtype_val))

/-- Definitional evaluation of `annSpacetimeContMap`. -/
@[simp]
theorem annSpacetimeContMap_apply {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = d + 1) (hout : Φ.outDim = 1)
    (σ : ℝ → ℝ) (hσ : Continuous σ) (t : ℝ) (x : Ω) :
    annSpacetimeContMap Φ hin hout σ hσ t x =
      Φ.realizeEuclidScalar σ hin hout (spacetimeVec t x.1) := by
  unfold annSpacetimeContMap; rfl

/-- Continuity of the logistic sigmoid activation `Real.sigmoid`. -/
theorem continuous_real_sigmoid : Continuous Real.sigmoid :=
  (NeuralNetwork.contDiff_sigmoid' (k := 0)).continuous

private noncomputable def unspacetimeVec {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + 1))) :
    ℝ × EuclideanSpace ℝ (Fin d) :=
  (z 0, WithLp.toLp 2 (Fin.tail z.ofLp))

private lemma continuous_unspacetimeVec {d : ℕ} :
    Continuous (unspacetimeVec (d := d)) := by
  refine Continuous.prodMk
    ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 fun _ : Fin (d + 1) ↦ ℝ)) ?_
  refine (PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ).comp ?_
  exact continuous_pi fun i ↦
    (continuous_apply i.succ).comp (PiLp.continuous_ofLp 2 fun _ : Fin (d + 1) ↦ ℝ)

private lemma unspacetimeVec_spacetimeVec {d : ℕ} (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    unspacetimeVec (spacetimeVec t x) = (t, x) := by
  ext1
  · simp [unspacetimeVec]
  · ext i; simp [unspacetimeVec, Fin.tail]

private lemma exists_continuousOn_extend_of_spacetime {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ}
    (emb : ℝ × Ω → EuclideanSpace ℝ (Fin (d + 1)))
    (hemb_eq : ∀ p : ℝ × Ω, emb p = spacetimeVec p.1 p.2.1)
    (γ : C(ℝ × Ω, ℝ)) :
    let S_dom : Set (ℝ × Ω) := Set.Icc 0 T ×ˢ Set.univ
    let K : Set (EuclideanSpace ℝ (Fin (d + 1))) := emb '' S_dom
    ∃ γ_ext : EuclideanSpace ℝ (Fin (d + 1)) → ℝ,
      ContinuousOn γ_ext K ∧ ∀ p ∈ S_dom, γ_ext (emb p) = γ p := by
  classical
  intro S_dom K
  let γ_ext : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun z ↦
    if h : (unspacetimeVec z).2 ∈ Ω then γ ((unspacetimeVec z).1, ⟨(unspacetimeVec z).2, h⟩)
    else 0
  have hmem_Ω : ∀ z ∈ K, (unspacetimeVec z).2 ∈ Ω := by
    rintro z ⟨p, _, rfl⟩
    rw [hemb_eq p, unspacetimeVec_spacetimeVec]; exact p.2.2
  have hcont : ContinuousOn γ_ext K := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hrestrict : K.domRestrict γ_ext = fun z : K ↦
        γ ((unspacetimeVec z.1).1, ⟨(unspacetimeVec z.1).2, hmem_Ω z.1 z.2⟩) := by
      ext z; simp only [Set.domRestrict_apply, γ_ext]; split_ifs with h
      · rfl
      · exact absurd (hmem_Ω z.1 z.2) h
    rw [hrestrict]
    exact γ.continuous.comp
      ((continuous_fst.comp (continuous_unspacetimeVec.comp continuous_subtype_val)).prodMk
        (Continuous.subtype_mk
          (continuous_snd.comp (continuous_unspacetimeVec.comp continuous_subtype_val)) _))
  refine ⟨γ_ext, hcont, fun p _ ↦ ?_⟩
  dsimp only [γ_ext]
  have h1 : (unspacetimeVec (emb p)).2 ∈ Ω := by
    rw [hemb_eq p, unspacetimeVec_spacetimeVec]; exact p.2.2
  split_ifs
  congr 1; ext1
  · simp [hemb_eq p, unspacetimeVec_spacetimeVec]
  · ext i; simp [hemb_eq p, unspacetimeVec_spacetimeVec]

private lemma norm_toLp_sub_le_of_sup_bound {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [T2Space Ω] [MeasurableSpace Ω] [BorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (f g : C(Ω, ℝ)) {δ : ℝ} (hδ : 0 ≤ δ) (hfg : ∀ x : Ω, |f x - g x| ≤ δ) :
    ‖ContinuousMap.toLp 2 μ ℝ f - ContinuousMap.toLp 2 μ ℝ g‖ ≤
      Real.sqrt (μ.real Set.univ) * δ := by
  have hsq : ‖ContinuousMap.toLp 2 μ ℝ f - ContinuousMap.toLp 2 μ ℝ g‖ ^ 2 ≤
      (Real.sqrt (μ.real Set.univ) * δ) ^ 2 := by
    rw [← map_sub, ← real_inner_self_eq_norm_sq, L2.inner_def]
    have hcongr : (fun x : Ω ↦ ⟪(ContinuousMap.toLp 2 μ ℝ (f - g)) x,
        (ContinuousMap.toLp 2 μ ℝ (f - g)) x⟫_ℝ) =ᵐ[μ] fun x : Ω ↦ (f x - g x) ^ 2 := by
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (f - g)] with x hx
      rw [RCLike.inner_apply, conj_trivial, hx, ContinuousMap.coe_sub, Pi.sub_apply, sq]
    rw [integral_congr_ae hcongr]
    have hint : Integrable (fun x : Ω ↦ (f x - g x) ^ 2) μ :=
      integrableOn_univ.mp
        ((by fun_prop : Continuous fun x : Ω ↦ (f x - g x) ^ 2).continuousOn.integrableOn_compact
          isCompact_univ)
    calc ∫ x : Ω, (f x - g x) ^ 2 ∂μ
        ≤ ∫ _ : Ω, δ ^ 2 ∂μ := integral_mono hint (integrable_const _) fun x ↦ by
            simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hfg x) 2
      _ = μ.real Set.univ * δ ^ 2 := by simp [smul_eq_mul]
      _ = (Real.sqrt (μ.real Set.univ) * δ) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt measureReal_nonneg]
  nlinarith [norm_nonneg (ContinuousMap.toLp 2 μ ℝ f - ContinuousMap.toLp 2 μ ℝ g),
    mul_nonneg (Real.sqrt_nonneg (μ.real Set.univ)) hδ]

private lemma norm_toLp_le_of_sup_bound {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [T2Space Ω] [MeasurableSpace Ω] [BorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (f : C(Ω, ℝ)) {M : ℝ} (hM : 0 ≤ M) (hf : ∀ x : Ω, |f x| ≤ M) :
    ‖ContinuousMap.toLp 2 μ ℝ f‖ ≤ Real.sqrt (μ.real Set.univ) * M := by
  simpa using norm_toLp_sub_le_of_sup_bound f 0 hM fun x ↦ by simpa using hf x

private lemma dense_ann_rankTwoFlow_of_approx {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {σ : ℝ → ℝ} (hσ : Continuous σ)
    (happrox : ∀ {K : Set (EuclideanSpace ℝ (Fin (d + 1)))}
      {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {η : ℝ},
      IsCompact K → ContinuousOn f K → 0 < η →
      ∃ (N : ℕ) (W₁ : Matrix (Fin N) (Fin (d + 1)) ℝ) (b₁ w₂ : Fin N → ℝ) (b₂ : ℝ),
        ∀ z ∈ K,
          |(NeuralNetwork.ANN.singleHiddenLayer W₁ b₁ w₂ b₂).realizeEuclidScalar
              σ rfl rfl z - f z| < η)
    {T : ℝ} (hT : 0 < T) {Q : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hQ : Q ∈ soHS (Lp ℝ 2 μ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N₁ N₂ : ℕ) (W₁₁ : Matrix (Fin N₁) (Fin (d + 1)) ℝ) (b₁₁ w₂₁ : Fin N₁ → ℝ) (b₂₁ : ℝ)
      (W₁₂ : Matrix (Fin N₂) (Fin (d + 1)) ℝ) (b₁₂ w₂₂ : Fin N₂ → ℝ) (b₂₂ : ℝ),
      let Φ₁ := NeuralNetwork.ANN.singleHiddenLayer W₁₁ b₁₁ w₂₁ b₂₁
      let Φ₂ := NeuralNetwork.ANN.singleHiddenLayer W₁₂ b₁₂ w₂₂ b₂₂
      let K_ann : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := fun t ↦
        rankTwoSkewOp
          (ContinuousMap.toLp 2 μ ℝ (annSpacetimeContMap Φ₁ rfl rfl σ hσ t))
          (ContinuousMap.toLp 2 μ ℝ (annSpacetimeContMap Φ₂ rfl rfl σ hσ t))
      let Q_T := lieOdeFlow K_ann T
      (Q_T - Q).IsHilbertSchmidt ∧ (Q_T - Q).hilbertSchmidtNorm < ε := by
  let ι : C(Ω, ℝ) →L[ℝ] Lp ℝ 2 μ := ContinuousMap.toLp 2 μ ℝ
  by_cases hΩ_ne : Nonempty Ω
  · obtain ⟨x₀⟩ := hΩ_ne
    obtain ⟨α, β, hQ₀_hs, hQ₀_lt⟩ :=
      dense_continuous_spacetime_rankTwoFlow_in_soHS_l2 hT hQ (half_pos hε)
    let Q₀ := lieOdeFlow (fun t ↦ rankTwoSkewOp (ι (α.curry t)) (ι (β.curry t))) T
    let S_dom : Set (ℝ × Ω) := Set.Icc 0 T ×ˢ Set.univ
    have hS_comp : IsCompact S_dom := isCompact_Icc.prod CompactSpace.isCompact_univ
    let emb : ℝ × Ω → EuclideanSpace ℝ (Fin (d + 1)) := fun p ↦ spacetimeVec p.1 p.2.1
    have hemb_cont : Continuous emb := continuous_spacetimeVec.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    let K : Set (EuclideanSpace ℝ (Fin (d + 1))) := emb '' S_dom
    have hK_comp : IsCompact K := hS_comp.image hemb_cont
    let sα := (fun p : ℝ × Ω ↦ |α p|) '' S_dom
    let sβ := (fun p : ℝ × Ω ↦ |β p|) '' S_dom
    have hα_bdd : BddAbove sα := (hS_comp.image (continuous_abs.comp α.continuous)).bddAbove
    have hβ_bdd : BddAbove sβ := (hS_comp.image (continuous_abs.comp β.continuous)).bddAbove
    let M₀ : ℝ := max 1 (max (sSup sα) (sSup sβ))
    have hM₀_ge_one : 1 ≤ M₀ := le_max_left _ _
    have hM₀_pos : 0 < M₀ := zero_lt_one.trans_le hM₀_ge_one
    have hα_bound : ∀ t ∈ Set.Icc 0 T, ∀ x : Ω, |α (t, x)| ≤ M₀ := fun t ht x ↦
      (le_csSup hα_bdd ⟨(t, x), ⟨ht, trivial⟩, rfl⟩).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    have hβ_bound : ∀ t ∈ Set.Icc 0 T, ∀ x : Ω, |β (t, x)| ≤ M₀ := fun t ht x ↦
      (le_csSup hβ_bdd ⟨(t, x), ⟨ht, trivial⟩, rfl⟩).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    let R : ℝ := Real.sqrt (μ.real Set.univ)
    have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
    let denom : ℝ := 4 * R ^ 2 * (2 * M₀ + 1) + 1
    have hdenom_pos : 0 < denom := by positivity
    let δ : ℝ := min 1 (ε / (4 * T * denom))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
    have hδ_le_one : δ ≤ 1 := min_le_left _ _
    have hδ_le_ratio : δ ≤ ε / (4 * T * denom) := min_le_right _ _
    obtain ⟨α_ext, hα_contOn, hα_ext_eq⟩ :=
      exists_continuousOn_extend_of_spacetime emb (fun _ ↦ rfl) α
    obtain ⟨β_ext, hβ_contOn, hβ_ext_eq⟩ :=
      exists_continuousOn_extend_of_spacetime emb (fun _ ↦ rfl) β
    obtain ⟨N₁, W₁₁, b₁₁, w₂₁, b₂₁, hΦ₁⟩ := happrox hK_comp hα_contOn hδ_pos
    obtain ⟨N₂, W₁₂, b₁₂, w₂₂, b₂₂, hΦ₂⟩ := happrox hK_comp hβ_contOn hδ_pos
    refine ⟨N₁, N₂, W₁₁, b₁₁, w₂₁, b₂₁, W₁₂, b₁₂, w₂₂, b₂₂, ?_⟩
    dsimp only
    let Φ₁ := NeuralNetwork.ANN.singleHiddenLayer W₁₁ b₁₁ w₂₁ b₂₁
    let Φ₂ := NeuralNetwork.ANN.singleHiddenLayer W₁₂ b₁₂ w₂₂ b₂₂
    let u₁ : ℝ → Lp ℝ 2 μ := fun t ↦ ι (annSpacetimeContMap Φ₁ rfl rfl σ hσ t)
    let v₁ : ℝ → Lp ℝ 2 μ := fun t ↦ ι (annSpacetimeContMap Φ₂ rfl rfl σ hσ t)
    let u₀ : ℝ → Lp ℝ 2 μ := fun t ↦ ι (α.curry t)
    let v₀ : ℝ → Lp ℝ 2 μ := fun t ↦ ι (β.curry t)
    let K₁ : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := fun t ↦ rankTwoSkewOp (u₁ t) (v₁ t)
    let K₀ : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := fun t ↦ rankTwoSkewOp (u₀ t) (v₀ t)
    have hcont_ann (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = d + 1) (hout : Φ.outDim = 1) :
        Continuous fun t ↦ ι (annSpacetimeContMap Φ hin hout σ hσ t) := by
      have hmap : Continuous fun t : ℝ ↦ annSpacetimeContMap Φ hin hout σ hσ t :=
        ContinuousMap.continuous_of_continuous_uncurry _ <| by
          change Continuous fun p : ℝ × Ω ↦
            Φ.realizeEuclidScalar σ hin hout (spacetimeVec p.1 p.2.1)
          exact (Φ.continuous_realizeEuclidScalar hσ hin hout).comp
            (continuous_spacetimeVec.comp
              (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
      exact ι.continuous.comp hmap
    have hK₁_cont : Continuous K₁ := continuous_rankTwoSkewOp_pair.comp
      ((hcont_ann Φ₁ rfl rfl).prodMk (hcont_ann Φ₂ rfl rfl))
    have hK₀_cont : Continuous K₀ := continuous_rankTwoSkewOp_pair.comp
      ((ι.continuous.comp α.curry.continuous).prodMk (ι.continuous.comp β.curry.continuous))
    have hsup₁ : ∀ t ∈ Set.Icc 0 T, ∀ x : Ω,
        |annSpacetimeContMap Φ₁ rfl rfl σ hσ t x - α.curry t x| ≤ δ := fun t ht x ↦ by
      have hzK : spacetimeVec t x.1 ∈ K := ⟨(t, x), ⟨ht, trivial⟩, rfl⟩
      have h1 := (hΦ₁ (spacetimeVec t x.1) hzK).le
      rwa [hα_ext_eq (t, x) ⟨ht, trivial⟩] at h1
    have hsup₂ : ∀ t ∈ Set.Icc 0 T, ∀ x : Ω,
        |annSpacetimeContMap Φ₂ rfl rfl σ hσ t x - β.curry t x| ≤ δ := fun t ht x ↦ by
      have hzK : spacetimeVec t x.1 ∈ K := ⟨(t, x), ⟨ht, trivial⟩, rfl⟩
      have h1 := (hΦ₂ (spacetimeVec t x.1) hzK).le
      rwa [hβ_ext_eq (t, x) ⟨ht, trivial⟩] at h1
    have hsup_v₁ : ∀ t ∈ Set.Icc 0 T, ∀ x : Ω,
        |annSpacetimeContMap Φ₂ rfl rfl σ hσ t x| ≤ M₀ + 1 := fun t ht x ↦ by
      have hdiff : |annSpacetimeContMap Φ₂ rfl rfl σ hσ t x - β (t, x)| ≤ δ := hsup₂ t ht x
      have hbd : |β (t, x)| ≤ M₀ := hβ_bound t ht x
      have htri := abs_sub_abs_le_abs_sub (annSpacetimeContMap Φ₂ rfl rfl σ hσ t x) (β (t, x))
      linarith
    let C : ℝ := 4 * R ^ 2 * (2 * M₀ + 1) * δ
    have hC_nonneg : 0 ≤ C := by positivity
    have hK_diff : ∀ t ∈ Set.Icc 0 T,
        (K₁ t - K₀ t).IsHilbertSchmidt ∧ (K₁ t - K₀ t).hilbertSchmidtNorm ≤ C := fun t ht ↦ by
      have hs1 := isHilbertSchmidt_rankTwoSkewOp (u₁ t - u₀ t) (v₁ t)
      have hs2 := isHilbertSchmidt_rankTwoSkewOp (u₀ t) (v₁ t - v₀ t)
      dsimp [K₁, K₀]; rw [rankTwoSkewOp_sub_rankTwoSkewOp]; refine ⟨hs1.add hs2, ?_⟩
      let b₀ := (exists_hilbertBasis ℝ (Lp ℝ 2 μ)).choose_spec.choose
      have hadd := ContinuousLinearMap.hilbertSchmidtNorm_add_le
        (rankTwoSkewOp (u₁ t - u₀ t) (v₁ t)) (rankTwoSkewOp (u₀ t) (v₁ t - v₀ t)) b₀ hs1
      have hu_diff : ‖u₁ t - u₀ t‖ ≤ R * δ :=
        norm_toLp_sub_le_of_sup_bound _ _ hδ_pos.le (hsup₁ t ht)
      have hv_diff : ‖v₁ t - v₀ t‖ ≤ R * δ :=
        norm_toLp_sub_le_of_sup_bound _ _ hδ_pos.le (hsup₂ t ht)
      have hu₀_le : ‖u₀ t‖ ≤ R * M₀ :=
        norm_toLp_le_of_sup_bound _ hM₀_pos.le (hα_bound t ht)
      have hv₁_le : ‖v₁ t‖ ≤ R * (M₀ + 1) :=
        norm_toLp_le_of_sup_bound _ (by positivity) (hsup_v₁ t ht)
      have hb1 : (rankTwoSkewOp (u₁ t - u₀ t) (v₁ t)).hilbertSchmidtNorm ≤
          2 * (R * δ) * (R * (M₀ + 1)) :=
        (hilbertSchmidtNorm_rankTwoSkewOp_le _ _).trans
          (mul_le_mul (mul_le_mul_of_nonneg_left hu_diff zero_le_two) hv₁_le
            (norm_nonneg _) (by positivity))
      have hb2 : (rankTwoSkewOp (u₀ t) (v₁ t - v₀ t)).hilbertSchmidtNorm ≤
          2 * (R * M₀) * (R * δ) :=
        (hilbertSchmidtNorm_rankTwoSkewOp_le _ _).trans
          (mul_le_mul (mul_le_mul_of_nonneg_left hu₀_le zero_le_two) hv_diff
            (norm_nonneg _) (by positivity))
      have hsum_le : 2 * (R * δ) * (R * (M₀ + 1)) + 2 * (R * M₀) * (R * δ) ≤ C := by
        dsimp [C]; nlinarith [sq_nonneg R, hδ_pos.le, hM₀_pos.le]
      linarith
    obtain ⟨hduhamel_hs, hduhamel_le⟩ := hilbertSchmidtNorm_lieOdeFlow_sub_le hK₁_cont
      (fun _ ↦ isSkewAdjoint_rankTwoSkewOp _ _) hK₀_cont
      (fun _ ↦ isSkewAdjoint_rankTwoSkewOp _ _) hT.le hC_nonneg hK_diff
    have hTC_lt : T * C < ε / 2 := by
      have hC_le : C ≤ denom * δ := by
        dsimp [C, denom]; nlinarith [hδ_pos.le]
      have hle : T * C ≤ T * denom * δ :=
        (mul_le_mul_of_nonneg_left hC_le hT.le).trans_eq (mul_assoc _ _ _).symm
      have hratio : T * denom * δ ≤ ε / 4 := by
        have h1 : T * denom * δ ≤ T * denom * (ε / (4 * T * denom)) :=
          mul_le_mul_of_nonneg_left hδ_le_ratio (mul_nonneg hT.le hdenom_pos.le)
        have h2 : T * denom * (ε / (4 * T * denom)) = ε / 4 := by
          field_simp [hT.ne', hdenom_pos.ne']
        exact h1.trans_eq h2
      linarith
    let Q_T := lieOdeFlow K₁ T
    rw [show Q_T - Q = (Q_T - Q₀) + (Q₀ - Q) by abel]
    refine ⟨hduhamel_hs.add hQ₀_hs, ?_⟩
    have hadd := ContinuousLinearMap.hilbertSchmidtNorm_add_le
      (Q_T - Q₀) (Q₀ - Q) (exists_hilbertBasis ℝ (Lp ℝ 2 μ)).choose_spec.choose hduhamel_hs
    linarith
  · have hemp : IsEmpty Ω := not_nonempty_iff.mp hΩ_ne
    let W₀ : Matrix (Fin 0) (Fin (d + 1)) ℝ := 0
    let b₀ : Fin 0 → ℝ := 0
    let Φ₀ := NeuralNetwork.ANN.singleHiddenLayer W₀ b₀ b₀ 0
    refine ⟨0, 0, W₀, b₀, b₀, 0, W₀, b₀, b₀, 0, ?_⟩
    dsimp only
    have hzero : lieOdeFlow (fun t ↦ rankTwoSkewOp
        (ι (annSpacetimeContMap Φ₀ rfl rfl σ hσ t))
        (ι (annSpacetimeContMap Φ₀ rfl rfl σ hσ t))) T - Q = 0 := by
      ext f
      have hf0 : f = 0 := Lp.ext (Filter.Eventually.of_forall fun x ↦ False.elim (hemp.false x))
      simp [hf0]
    change (lieOdeFlow (fun t ↦ rankTwoSkewOp
        (ι (annSpacetimeContMap Φ₀ rfl rfl σ hσ t))
        (ι (annSpacetimeContMap Φ₀ rfl rfl σ hσ t))) T - Q).IsHilbertSchmidt ∧ _
    rw [hzero]
    exact ⟨ContinuousLinearMap.isHilbertSchmidt_zero, by
      simpa [ContinuousLinearMap.hilbertSchmidtNorm_zero] using hε⟩

/-- **Neural-network universal approximation for rank-2 orthogonal flows
(`neurips_sections/theory1.tex` Eq. 6 & lines 26–28; `appendix/existence_proof.tex` line 105)**:
for any continuous non-polynomial activation `σ : ℝ → ℝ`, compact domain
`Ω ⊆ EuclideanSpace ℝ (Fin d)`, finite Borel measure `μ : Measure Ω`, horizon `T > 0`,
target `Q ∈ soHS (Lp ℝ 2 μ)`, and tolerance `ε > 0`, two single-hidden-layer neural networks
`Φ₁, Φ₂ : NeuralNetwork.ANN` generate a rank-2 Lie ODE flow approximating `Q` within `ε` in
Hilbert–Schmidt norm. -/
theorem dense_ann_rankTwoFlow_in_soHS_l2 {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {σ : ℝ → ℝ} (hσ : Continuous σ) (hnotpoly : ¬ NeuralNetwork.IsPolynomialFun σ)
    {T : ℝ} (hT : 0 < T) {Q : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hQ : Q ∈ soHS (Lp ℝ 2 μ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N₁ N₂ : ℕ) (W₁₁ : Matrix (Fin N₁) (Fin (d + 1)) ℝ) (b₁₁ w₂₁ : Fin N₁ → ℝ) (b₂₁ : ℝ)
      (W₁₂ : Matrix (Fin N₂) (Fin (d + 1)) ℝ) (b₁₂ w₂₂ : Fin N₂ → ℝ) (b₂₂ : ℝ),
      let Φ₁ := NeuralNetwork.ANN.singleHiddenLayer W₁₁ b₁₁ w₂₁ b₂₁
      let Φ₂ := NeuralNetwork.ANN.singleHiddenLayer W₁₂ b₁₂ w₂₂ b₂₂
      let K_ann : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := fun t ↦
        rankTwoSkewOp
          (ContinuousMap.toLp 2 μ ℝ (annSpacetimeContMap Φ₁ rfl rfl σ hσ t))
          (ContinuousMap.toLp 2 μ ℝ (annSpacetimeContMap Φ₂ rfl rfl σ hσ t))
      let Q_T := lieOdeFlow K_ann T
      (Q_T - Q).IsHilbertSchmidt ∧ (Q_T - Q).hilbertSchmidtNorm < ε :=
  dense_ann_rankTwoFlow_of_approx hσ
    (fun hK hf hη ↦ NeuralNetwork.exists_singleHiddenLayer_approx_compact_of_not_polynomial
      hσ hnotpoly hK hf hη)
    hT hQ hε

/-- **Sigmoid neural-network universal approximation for rank-2 orthogonal flows**:
specialization of `dense_ann_rankTwoFlow_in_soHS_l2` to `Real.sigmoid` using Cybenko's theorem
(`NeuralNetwork.exists_singleHiddenLayer_sigmoid_approx_compact`). -/
theorem dense_sigmoid_ann_rankTwoFlow_in_soHS_l2 {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {T : ℝ} (hT : 0 < T) {Q : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hQ : Q ∈ soHS (Lp ℝ 2 μ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N₁ N₂ : ℕ) (W₁₁ : Matrix (Fin N₁) (Fin (d + 1)) ℝ) (b₁₁ w₂₁ : Fin N₁ → ℝ) (b₂₁ : ℝ)
      (W₁₂ : Matrix (Fin N₂) (Fin (d + 1)) ℝ) (b₁₂ w₂₂ : Fin N₂ → ℝ) (b₂₂ : ℝ),
      let Φ₁ := NeuralNetwork.ANN.singleHiddenLayer W₁₁ b₁₁ w₂₁ b₂₁
      let Φ₂ := NeuralNetwork.ANN.singleHiddenLayer W₁₂ b₁₂ w₂₂ b₂₂
      let K_ann : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := fun t ↦
        rankTwoSkewOp
          (ContinuousMap.toLp 2 μ ℝ (annSpacetimeContMap Φ₁ rfl rfl Real.sigmoid
            continuous_real_sigmoid t))
          (ContinuousMap.toLp 2 μ ℝ (annSpacetimeContMap Φ₂ rfl rfl Real.sigmoid
            continuous_real_sigmoid t))
      let Q_T := lieOdeFlow K_ann T
      (Q_T - Q).IsHilbertSchmidt ∧ (Q_T - Q).hilbertSchmidtNorm < ε :=
  dense_ann_rankTwoFlow_of_approx continuous_real_sigmoid
    (fun hK hf hη ↦ NeuralNetwork.exists_singleHiddenLayer_sigmoid_approx_compact hK hf hη)
    hT hQ hε

/-- **Non-vacuous intended-domain witness**: on the compact unit interval `[0, 1]` embedded along
coordinate `0` in `EuclideanSpace ℝ (Fin d)` (`d ≠ 0`) with Lebesgue probability measure, there
exists a non-identity `Q ∈ soHS (Lp ℝ 2 μ)` approximated within `1 / 2` in Hilbert–Schmidt norm
by a nontrivial `Real.sigmoid` single-hidden-layer rank-2 flow (`Q_T ≠ 1`). -/
theorem exists_sigmoid_ann_rankTwoFlow_witness_unitInterval {d : ℕ} [NeZero d]
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))] [BorelSpace (EuclideanSpace ℝ (Fin d))] :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin d))) (_ : CompactSpace Ω)
      (μ : Measure Ω) (_ : IsFiniteMeasure μ)
      (Q : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (N₁ N₂ : ℕ)
      (W₁₁ : Matrix (Fin N₁) (Fin (d + 1)) ℝ) (b₁₁ w₂₁ : Fin N₁ → ℝ) (b₂₁ : ℝ)
      (W₁₂ : Matrix (Fin N₂) (Fin (d + 1)) ℝ) (b₁₂ w₂₂ : Fin N₂ → ℝ) (b₂₂ : ℝ),
      let Φ₁ := NeuralNetwork.ANN.singleHiddenLayer W₁₁ b₁₁ w₂₁ b₂₁
      let Φ₂ := NeuralNetwork.ANN.singleHiddenLayer W₁₂ b₁₂ w₂₂ b₂₂
      let K_ann : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := fun t ↦
        rankTwoSkewOp
          (ContinuousMap.toLp 2 μ ℝ (annSpacetimeContMap Φ₁ rfl rfl Real.sigmoid
            continuous_real_sigmoid t))
          (ContinuousMap.toLp 2 μ ℝ (annSpacetimeContMap Φ₂ rfl rfl Real.sigmoid
            continuous_real_sigmoid t))
      let Q_T := lieOdeFlow K_ann 1
      Q ∈ soHS (Lp ℝ 2 μ) ∧ Q ≠ 1 ∧ Q_T ≠ 1 ∧
        (Q_T - Q).IsHilbertSchmidt ∧ (Q_T - Q).hilbertSchmidtNorm < 1 / 2 := by
  let embedI : ℝ → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ WithLp.toLp 2 (fun i : Fin d ↦ if i = 0 then x else 0)
  let Ω : Set (EuclideanSpace ℝ (Fin d)) := embedI '' Set.Icc (0 : ℝ) 1
  have hembed_cont : Continuous embedI := by
    refine (PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ).comp (continuous_pi fun i ↦ ?_)
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte]; exact continuous_id
    · simp only [hi, ↓reduceIte]; exact continuous_const
  have hΩ_comp : IsCompact Ω := isCompact_Icc.image hembed_cont
  have : CompactSpace Ω := isCompact_iff_compactSpace.mp hΩ_comp
  let φ : Set.Icc (0 : ℝ) 1 → Ω := fun x ↦ ⟨embedI x.1, ⟨x.1, x.2, rfl⟩⟩
  have hφ_cont : Continuous φ :=
    (hembed_cont.comp continuous_subtype_val).subtype_mk _
  let μ : Measure Ω := Measure.map φ volume
  have : IsProbabilityMeasure μ := ⟨by
    dsimp [μ]
    rw [Measure.map_apply hφ_cont.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let c₀ : C(Ω, ℝ) := ContinuousMap.const Ω (1 : ℝ)
  let c₁ : C(Ω, ℝ) :=
    ⟨fun x ↦ Real.sqrt 12 * (x.1 0 - 1 / 2),
      continuous_const.mul
        (((continuous_apply 0).comp
          ((PiLp.continuous_ofLp 2 fun _ : Fin d ↦ ℝ).comp continuous_subtype_val)).sub
            continuous_const)⟩
  let ι : C(Ω, ℝ) →L[ℝ] Lp ℝ 2 μ := ContinuousMap.toLp 2 μ ℝ
  let e₀ : Lp ℝ 2 μ := ι c₀; let e₁ : Lp ℝ 2 μ := ι c₁
  have hinner_eval : ∀ f g : C(Ω, ℝ), ⟪ι f, ι g⟫_ℝ =
      ∫ x : Set.Icc (0 : ℝ) 1, f (φ x) * g (φ x) ∂volume := fun f g ↦ by
    dsimp only [ι]
    rw [L2.inner_def]
    have hcongr : (fun y : Ω ↦ ⟪(ContinuousMap.toLp 2 μ ℝ f) y,
        (ContinuousMap.toLp 2 μ ℝ g) y⟫_ℝ) =ᵐ[μ] fun y : Ω ↦ f y * g y := by
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ f,
        ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ g] with y hyf hyg
      rw [RCLike.inner_apply, conj_trivial, hyf, hyg, mul_comm]
    rw [integral_congr_ae hcongr]
    dsimp only [μ]
    exact MeasureTheory.integral_map hφ_cont.aemeasurable
      ((f.continuous.mul g.continuous).aestronglyMeasurable)
  have hint_unit : ∀ h : ℝ → ℝ, Continuous h →
      (∫ x : Set.Icc (0 : ℝ) 1, h x.1 ∂volume) = ∫ t in (0 : ℝ)..1, h t := fun h _ ↦ by
    rw [MeasureTheory.integral_subtype measurableSet_Icc,
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hc₀_eval : ∀ x : Set.Icc (0 : ℝ) 1, c₀ (φ x) = 1 := fun _ ↦ rfl
  have hc₁_eval : ∀ x : Set.Icc (0 : ℝ) 1, c₁ (φ x) = Real.sqrt 12 * (x.1 - 1 / 2) := fun x ↦ by
    simp [c₁, φ, embedI]
  have he₀_sq : ⟪e₀, e₀⟫_ℝ = 1 := by
    rw [hinner_eval c₀ c₀]
    simp_rw [hc₀_eval]
    rw [hint_unit (fun _ ↦ 1 * 1) continuous_const]
    norm_num
  have he₀₁ : ⟪e₀, e₁⟫_ℝ = 0 := by
    rw [hinner_eval c₀ c₁]
    simp_rw [hc₀_eval, hc₁_eval]
    rw [hint_unit (fun t ↦ 1 * (Real.sqrt 12 * (t - 1 / 2))) (by fun_prop)]
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ Real.sqrt 12 * (s ^ 2 / 2 - s / 2))
          (1 * (Real.sqrt 12 * (t - 1 / 2))) t := fun t _ ↦ by
      have h := (((hasDerivAt_pow 2 t).div_const 2).sub ((hasDerivAt_id' t).div_const 2)).const_mul
        (Real.sqrt 12)
      convert h using 1; norm_num
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun t : ℝ ↦ 1 * (Real.sqrt 12 * (t - 1 / 2))).intervalIntegrable
        0 1)]
    norm_num
  have he₁_sq : ⟪e₁, e₁⟫_ℝ = 1 := by
    rw [hinner_eval c₁ c₁]
    simp_rw [hc₁_eval]
    rw [hint_unit (fun t ↦ (Real.sqrt 12 * (t - 1 / 2)) * (Real.sqrt 12 * (t - 1 / 2)))
      (by fun_prop)]
    have hsq : (fun t : ℝ ↦ (Real.sqrt 12 * (t - 1 / 2)) * (Real.sqrt 12 * (t - 1 / 2))) =
        fun t : ℝ ↦ 12 * (t - 1 / 2) ^ 2 := by
      ext t; calc (Real.sqrt 12 * (t - 1 / 2)) * (Real.sqrt 12 * (t - 1 / 2))
          = (Real.sqrt 12 ^ 2) * (t - 1 / 2) ^ 2 := by ring
        _ = 12 * (t - 1 / 2) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
    rw [hsq]
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ 4 * (s - 1 / 2) ^ 3) (12 * (t - 1 / 2) ^ 2) t := fun t _ ↦ by
      have h := (((hasDerivAt_id' t).sub_const (1 / 2 : ℝ)).pow 3).const_mul 4
      convert h using 1; norm_num; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun t : ℝ ↦ 12 * (t - 1 / 2) ^ 2).intervalIntegrable 0 1)]
    norm_num
  let K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := rankTwoSkewOp ((Real.pi / 2) • e₀) e₁
  let Q : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := NormedSpace.exp K
  have hQ_soHS : Q ∈ soHS (Lp ℝ 2 μ) :=
    mem_soHS_iff.mpr ⟨K, isSkewAdjoint_rankTwoSkewOp _ _, isHilbertSchmidt_rankTwoSkewOp _ _, rfl⟩
  have hKe₀ : K e₀ = -(Real.pi / 2) • e₁ := by
    dsimp [K]; rw [rankTwoSkewOp_apply, inner_smul_left, RCLike.conj_to_real, he₀_sq,
      real_inner_comm e₀ e₁, he₀₁]; simp [neg_smul]
  have hKe₁ : K e₁ = (Real.pi / 2) • e₀ := by
    dsimp [K]; rw [rankTwoSkewOp_apply, inner_smul_left, RCLike.conj_to_real, he₁_sq, he₀₁]; simp
  let y : ℝ → Lp ℝ 2 μ :=
    fun t ↦ Real.sin ((Real.pi / 2) * t) • e₀ + Real.cos ((Real.pi / 2) * t) • e₁
  let z : ℝ → Lp ℝ 2 μ := fun t ↦ lieOdeFlow (fun _ ↦ K) t e₁
  have hy_deriv (t : ℝ) : HasDerivAt y (K (y t)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ (Real.pi / 2) * s) (Real.pi / 2) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.pi / 2)
    have hsin : HasDerivAt (fun s ↦ Real.sin ((Real.pi / 2) * s) • e₀)
        ((Real.cos ((Real.pi / 2) * t) * (Real.pi / 2)) • e₀) t := by
      simpa [Function.comp_def] using ((Real.hasDerivAt_sin _).comp t hlin).smul_const e₀
    have hcos : HasDerivAt (fun s ↦ Real.cos ((Real.pi / 2) * s) • e₁)
        ((-(Real.sin ((Real.pi / 2) * t) * (Real.pi / 2))) • e₁) t := by
      simpa [Function.comp_def, neg_mul] using ((Real.hasDerivAt_cos _).comp t hlin).smul_const e₁
    convert hsin.add hcos using 1; dsimp [y]
    rw [map_add, map_smul, map_smul, hKe₀, hKe₁, smul_smul, smul_smul,
      show Real.sin (Real.pi / 2 * t) * -(Real.pi / 2) =
        -(Real.sin (Real.pi / 2 * t) * (Real.pi / 2)) by ring, add_comm]
  have hz_deriv (t : ℝ) : HasDerivAt z (K (z t)) t :=
    (ContinuousLinearMap.apply ℝ (Lp ℝ 2 μ) e₁).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_lieOdeFlow continuous_const t)
  let E : ℝ → ℝ := fun t ↦ ⟪z t - y t, z t - y t⟫_ℝ
  have hE_deriv (t : ℝ) : HasDerivAt E 0 t := by
    have h1 := ((hz_deriv t).sub (hy_deriv t)).inner ℝ ((hz_deriv t).sub (hy_deriv t))
    dsimp only [Pi.sub_apply] at h1; convert h1 using 1
    rw [(map_sub K (z t) (y t)).symm, real_inner_comm (K (z t - y t)),
      (isSkewAdjoint_rankTwoSkewOp _ _).inner_self_eq_zero _, zero_add]
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hE_deriv t)
    (a := 0) (b := 1) intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hint
  have hz1 : z 1 = y 1 := sub_eq_zero.mp (inner_self_eq_zero.mp
    ((show E 1 = E 0 by linarith).trans (by simp [E, z, y])))
  have hQe₁ : Q e₁ = e₀ := by
    rw [show Q e₁ = z 1 by dsimp [z, Q]; rw [lieOdeFlow_const, one_smul], hz1]; simp [y]
  have he_norm_diff : ‖e₀ - e₁‖ ^ 2 = 2 := by
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq e₀, ← real_inner_self_eq_norm_sq e₁,
      he₀_sq, he₁_sq, he₀₁]
    norm_num
  have hQ_ne : Q ≠ 1 := fun h1 ↦ by
    have heq : e₀ - e₁ = 0 := by rw [← hQe₁, h1]; simp
    rw [heq, norm_zero, zero_pow two_ne_zero] at he_norm_diff
    norm_num at he_norm_diff
  obtain ⟨N₁, N₂, W₁₁, b₁₁, w₂₁, b₂₁, W₁₂, b₁₂, w₂₂, b₂₂, hQT_hs, hQT_lt⟩ :=
    dense_sigmoid_ann_rankTwoFlow_in_soHS_l2 zero_lt_one hQ_soHS (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨Ω, inferInstance, μ, inferInstance, Q,
    N₁, N₂, W₁₁, b₁₁, w₂₁, b₂₁, W₁₂, b₁₂, w₂₂, b₂₂, hQ_soHS, hQ_ne, ?_, hQT_hs, hQT_lt⟩
  intro hQT_one
  let Φ₁ := NeuralNetwork.ANN.singleHiddenLayer W₁₁ b₁₁ w₂₁ b₂₁
  let Φ₂ := NeuralNetwork.ANN.singleHiddenLayer W₁₂ b₁₂ w₂₂ b₂₂
  let K_ann : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := fun t ↦
    rankTwoSkewOp
      (ContinuousMap.toLp 2 μ ℝ (annSpacetimeContMap Φ₁ rfl rfl Real.sigmoid
        continuous_real_sigmoid t))
      (ContinuousMap.toLp 2 μ ℝ (annSpacetimeContMap Φ₂ rfl rfl Real.sigmoid
        continuous_real_sigmoid t))
  let Q_T := lieOdeFlow K_ann 1
  have he₁_norm : ‖e₁‖ = 1 := by
    have h1 := real_inner_self_eq_norm_sq e₁; rw [he₁_sq] at h1
    nlinarith [norm_nonneg e₁]
  let b₀ := (exists_hilbertBasis ℝ (Lp ℝ 2 μ)).choose_spec.choose
  have hop_le : ‖Q_T - Q‖ ≤ (Q_T - Q).hilbertSchmidtNorm :=
    ContinuousLinearMap.norm_le_hilbertSchmidtNorm _ b₀ hQT_hs
  have hdiff_e₁ : ‖(Q_T - Q) e₁‖ < 1 / 2 :=
    ((Q_T - Q).le_opNorm e₁).trans_lt (by rw [he₁_norm, mul_one]; exact hop_le.trans_lt hQT_lt)
  have hdiff_eq : (Q_T - Q) e₁ = e₁ - e₀ := by
    have hQT_eq : Q_T = 1 := hQT_one
    change Q_T e₁ - Q e₁ = e₁ - e₀
    rw [hQT_eq, one_apply_eq_self, hQe₁]
  have he_norm_diff' : ‖e₁ - e₀‖ ^ 2 = 2 := by
    rw [← norm_neg (e₁ - e₀), neg_sub]; exact he_norm_diff
  rw [hdiff_eq] at hdiff_e₁
  have : ‖e₁ - e₀‖ ^ 2 < (1 / 2) ^ 2 := by nlinarith [norm_nonneg (e₁ - e₀)]
  linarith

end NeuralRankTwoApproximation

section LowRankParameterization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Row-inner-product operator `U : H →L[ℝ] EuclideanSpace ℝ (Fin r)` induced by `r` row
elements `u : Fin r → H` (`neurips_sections/implementation.tex`, lines 38–39):
`(rowsToEuclideanOp u z) i = ⟪u i, z⟫_ℝ`. -/
noncomputable def rowsToEuclideanOp {r : ℕ} (u : Fin r → H) :
    H →L[ℝ] EuclideanSpace ℝ (Fin r) :=
  ∑ i : Fin r, (innerSL ℝ (u i)).smulRight (EuclideanSpace.single i (1 : ℝ))

/-- Definitional expansion of `rowsToEuclideanOp`. -/
theorem rowsToEuclideanOp_def {r : ℕ} (u : Fin r → H) :
    rowsToEuclideanOp u =
      ∑ i : Fin r, (innerSL ℝ (u i)).smulRight (EuclideanSpace.single i (1 : ℝ)) := by
  unfold rowsToEuclideanOp; rfl

/-- Coordinate evaluation `(rowsToEuclideanOp u z) j = ⟪u j, z⟫_ℝ`. -/
@[simp]
theorem rowsToEuclideanOp_apply_coord {r : ℕ} (u : Fin r → H) (z : H) (j : Fin r) :
    rowsToEuclideanOp u z j = ⟪u j, z⟫_ℝ := by
  rw [rowsToEuclideanOp_def]
  simp only [sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single j]
  · simp [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, EuclideanSpace.single]
  · intro i _ hij
    simp [ContinuousLinearMap.smulRight_apply, EuclideanSpace.single, hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma continuous_sum_univ_local {ι X E : Type*} [Fintype ι] [TopologicalSpace X]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E] (f : ι → X → E)
    (hf : ∀ i : ι, Continuous (f i)) : Continuous fun x ↦ ∑ i : ι, f i x := by
  classical
  have hind (s : Finset ι) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hf a).add ih
  exact hind Finset.univ

/-- Continuity of `rowsToEuclideanOp` with respect to its `r` row vectors. -/
theorem continuous_rowsToEuclideanOp {r : ℕ} {X : Type*} [TopologicalSpace X]
    (u : X → Fin r → H) (hu : ∀ i : Fin r, Continuous fun x ↦ u x i) :
    Continuous fun x ↦ rowsToEuclideanOp (u x) := by
  rw [show (fun x ↦ rowsToEuclideanOp (u x)) =
      fun x ↦ ∑ i : Fin r, (innerSL ℝ (u x i)).smulRight (EuclideanSpace.single i (1 : ℝ)) by
    funext x; rw [rowsToEuclideanOp_def]]
  refine continuous_sum_univ_local _ fun i ↦ ?_
  let c : EuclideanSpace ℝ (Fin r) := EuclideanSpace.single i (1 : ℝ)
  let L : H →ₗ[ℝ] (H →L[ℝ] EuclideanSpace ℝ (Fin r)) :=
    { toFun := fun v ↦ (innerSL ℝ v).smulRight c
      map_add' := fun v w ↦ by ext z; simp [add_smul]
      map_smul' := fun a v ↦ by ext z; simp [smul_smul] }
  let Lc : H →L[ℝ] (H →L[ℝ] EuclideanSpace ℝ (Fin r)) :=
    L.mkContinuous ‖c‖ fun v ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ by
      change ‖((innerSL ℝ v).smulRight c) z‖ ≤ ‖c‖ * ‖v‖ * ‖z‖
      rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, norm_smul, Real.norm_eq_abs]
      calc |⟪v, z⟫_ℝ| * ‖c‖ ≤ (‖v‖ * ‖z‖) * ‖c‖ :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm v z) (norm_nonneg c)
        _ = ‖c‖ * ‖v‖ * ‖z‖ := by ring
  exact Lc.continuous.comp (hu i)

variable [CompleteSpace H]

/-- Adjoint of `rowsToEuclideanOp u` sends `y : EuclideanSpace ℝ (Fin r)` to `∑ i, y i • u i`. -/
theorem adjoint_rowsToEuclideanOp_apply {r : ℕ} (u : Fin r → H)
    (y : EuclideanSpace ℝ (Fin r)) :
    ContinuousLinearMap.adjoint (rowsToEuclideanOp u) y = ∑ i : Fin r, y i • u i := by
  apply ext_inner_right ℝ; intro z
  rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [rowsToEuclideanOp_apply_coord, inner_smul_left, RCLike.inner_apply, conj_trivial, mul_comm]

/-- **Rank-`r` skew-adjoint generator (`neurips_sections/implementation.tex`,
`\label{eq:generator-parametrization}`, lines 37–40)**:
`lowRankSkewOp U M = U† ∘L (M - Mᵀ) ∘L U`. -/
noncomputable def lowRankSkewOp {r : ℕ} (U : H →L[ℝ] EuclideanSpace ℝ (Fin r))
    (M : Matrix (Fin r) (Fin r) ℝ) : H →L[ℝ] H :=
  (ContinuousLinearMap.adjoint U).comp
    ((Matrix.toEuclideanLin (M - Mᵀ)).toContinuousLinearMap.comp U)

/-- Definitional expansion of `lowRankSkewOp`. -/
theorem lowRankSkewOp_def {r : ℕ} (U : H →L[ℝ] EuclideanSpace ℝ (Fin r))
    (M : Matrix (Fin r) (Fin r) ℝ) :
    lowRankSkewOp U M = (ContinuousLinearMap.adjoint U).comp
      ((Matrix.toEuclideanLin (M - Mᵀ)).toContinuousLinearMap.comp U) := by
  unfold lowRankSkewOp; rfl

/-- Pointwise evaluation of `lowRankSkewOp`. -/
@[simp]
theorem lowRankSkewOp_apply {r : ℕ} (U : H →L[ℝ] EuclideanSpace ℝ (Fin r))
    (M : Matrix (Fin r) (Fin r) ℝ) (z : H) :
    lowRankSkewOp U M z =
      ContinuousLinearMap.adjoint U (Matrix.toEuclideanLin (M - Mᵀ) (U z)) := by
  rw [lowRankSkewOp_def]; rfl

/-- `lowRankSkewOp U M` is skew-adjoint by construction (`neurips_sections/implementation.tex`,
line 40). -/
theorem isSkewAdjoint_lowRankSkewOp {r : ℕ} (U : H →L[ℝ] EuclideanSpace ℝ (Fin r))
    (M : Matrix (Fin r) (Fin r) ℝ) : IsSkewAdjoint (lowRankSkewOp U M) := by
  rw [isSkewAdjoint_iff_inner]; intro x y
  rw [lowRankSkewOp_apply, lowRankSkewOp_apply, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_right]
  change ⟪Matrix.toEuclideanLin (M - Mᵀ) (U x), U y⟫_ℝ =
    -⟪U x, Matrix.toEuclideanLin (M - Mᵀ) (U y)⟫_ℝ
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.transpose_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- The range of `lowRankSkewOp U M` has dimension at most `r`
(`neurips_sections/implementation.tex`, line 40). -/
theorem finrank_range_lowRankSkewOp_le {r : ℕ} (U : H →L[ℝ] EuclideanSpace ℝ (Fin r))
    (M : Matrix (Fin r) (Fin r) ℝ) :
    Module.finrank ℝ (LinearMap.range (lowRankSkewOp U M : H →ₗ[ℝ] H)) ≤ r := by
  let f : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] H :=
    (ContinuousLinearMap.adjoint U).toLinearMap ∘ₗ Matrix.toEuclideanLin (M - Mᵀ)
  have hcomp : (lowRankSkewOp U M : H →ₗ[ℝ] H) = f ∘ₗ U.toLinearMap := by
    ext z; simp [lowRankSkewOp_apply, f]
  have hle : LinearMap.range (lowRankSkewOp U M : H →ₗ[ℝ] H) ≤ LinearMap.range f := by
    rw [hcomp]; exact LinearMap.range_comp_le_range U.toLinearMap f
  exact (Submodule.finrank_mono hle).trans
    ((LinearMap.finrank_range_le f).trans_eq (finrank_euclideanSpace_fin))

/-- Explicit rank-1 expansion of `lowRankSkewOp U M` in terms of row vectors
`u i = U† (EuclideanSpace.single i 1)`. -/
theorem lowRankSkewOp_eq_sum_rankOne {r : ℕ} (U : H →L[ℝ] EuclideanSpace ℝ (Fin r))
    (M : Matrix (Fin r) (Fin r) ℝ) :
    let u : Fin r → H := fun i ↦ ContinuousLinearMap.adjoint U (EuclideanSpace.single i (1 : ℝ))
    lowRankSkewOp U M = ∑ i : Fin r, ∑ j : Fin r,
      (M i j - M j i) • InnerProductSpace.rankOne ℝ (u i) (u j) := by
  intro u; ext z
  have hcoord (k : Fin r) : ⟪u k, z⟫_ℝ = U z k := by
    dsimp [u]; rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, Finset.sum_eq_single k]
    · simp [RCLike.inner_apply, EuclideanSpace.single]
    · intro j _ hjk; simp [EuclideanSpace.single, hjk]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hUz : U z = ∑ j : Fin r, ⟪u j, z⟫_ℝ • EuclideanSpace.single j (1 : ℝ) := by
    ext k; rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single k]
    · simp [EuclideanSpace.single, hcoord k]
    · intro j _ hjk; simp [EuclideanSpace.single, hjk]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hMe (j : Fin r) :
      Matrix.toEuclideanLin (M - Mᵀ) (EuclideanSpace.single j (1 : ℝ)) =
        ∑ i : Fin r, (M i j - M j i) • EuclideanSpace.single i (1 : ℝ) := by
    ext i
    rw [Matrix.toLpLin_apply,
      show (EuclideanSpace.single j (1 : ℝ)).ofLp = Pi.single j (1 : ℝ) from rfl,
      Matrix.mulVec_single_one, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single i]
    · simp [EuclideanSpace.single, Matrix.sub_apply, Matrix.transpose_apply]
    · intro k _ hki; simp [EuclideanSpace.single, hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [lowRankSkewOp_apply, hUz, map_sum]
  simp_rw [map_smul, hMe, Finset.smul_sum, smul_smul, map_sum, map_smul]
  rw [Finset.sum_comm]
  simp only [sum_apply, smul_apply, InnerProductSpace.rankOne_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm, smul_smul]

private lemma isHilbertSchmidt_rankOne_local (a b : H) :
    (InnerProductSpace.rankOne ℝ a b).IsHilbertSchmidt := by
  rw [isHilbertSchmidt_iff_adjoint_comp_mem_traceClass]
  have hcomp : ContinuousLinearMap.adjoint (InnerProductSpace.rankOne ℝ a b) ∘L
      InnerProductSpace.rankOne ℝ a b = (‖a‖ ^ 2) • InnerProductSpace.rankOne ℝ b b := by
    apply ContinuousLinearMap.ext; intro z; apply ext_inner_left ℝ; intro w
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, smul_apply]
    simp only [InnerProductSpace.rankOne_apply, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, real_inner_comm w b]
    ring
  rw [hcomp]
  exact Submodule.smul_mem _ _ (ContinuousLinearMap.rankOne_mem_traceClass b b)

private lemma isHilbertSchmidt_finset_sum_local {ι : Type*} (s : Finset ι) (T : ι → H →L[ℝ] H)
    (hT : ∀ i ∈ s, (T i).IsHilbertSchmidt) : (∑ i ∈ s, T i).IsHilbertSchmidt := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ContinuousLinearMap.isHilbertSchmidt_zero]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hT a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hT i (Finset.mem_insert_of_mem hi))

/-- Every `lowRankSkewOp U M` is Hilbert–Schmidt. -/
theorem isHilbertSchmidt_lowRankSkewOp {r : ℕ} (U : H →L[ℝ] EuclideanSpace ℝ (Fin r))
    (M : Matrix (Fin r) (Fin r) ℝ) : (lowRankSkewOp U M).IsHilbertSchmidt := by
  rw [lowRankSkewOp_eq_sum_rankOne]
  exact isHilbertSchmidt_finset_sum_local Finset.univ _ fun i _ ↦
    isHilbertSchmidt_finset_sum_local Finset.univ _ fun j _ ↦
      (isHilbertSchmidt_rankOne_local _ _).smul _

/-- Rank-`r` generator `lowRankSkewOp (rowsToEuclideanOp u) M` expressed directly in terms of row
vectors `u : Fin r → H`. -/
theorem lowRankSkewOp_rowsToEuclideanOp {r : ℕ} (u : Fin r → H)
    (M : Matrix (Fin r) (Fin r) ℝ) :
    lowRankSkewOp (rowsToEuclideanOp u) M =
      ∑ i : Fin r, ∑ j : Fin r, (M i j - M j i) • InnerProductSpace.rankOne ℝ (u i) (u j) := by
  have hrow (i : Fin r) :
      ContinuousLinearMap.adjoint (rowsToEuclideanOp u) (EuclideanSpace.single i (1 : ℝ)) =
        u i := by
    rw [adjoint_rowsToEuclideanOp_apply, Finset.sum_eq_single i]
    · simp [EuclideanSpace.single]
    · intro k _ hki; simp [EuclideanSpace.single, hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simpa only [hrow] using lowRankSkewOp_eq_sum_rankOne (rowsToEuclideanOp u) M

/-- Specialization of `lowRankSkewOp` to `r = 2` recovers `rankTwoSkewOp` (Eq. 6 vs Eq. 13). -/
theorem lowRankSkewOp_rankTwo_eq_rankTwoSkewOp (u₀ u₁ : H) :
    lowRankSkewOp (rowsToEuclideanOp ![u₀, u₁]) (Matrix.of ![![0, 1], ![0, 0]]) =
      rankTwoSkewOp u₀ u₁ := by
  rw [lowRankSkewOp_rowsToEuclideanOp, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    sub_self, zero_smul, sub_zero, zero_sub, zero_add, add_zero, one_smul, neg_one_smul]
  rw [← sub_eq_add_neg, ← rankTwoSkewOp_def]

private lemma continuous_clm_comp_local (E F G : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] :
    Continuous fun p : (F →L[ℝ] G) × (E →L[ℝ] F) ↦ p.1.comp p.2 := by
  have h : IsBoundedBilinearMap ℝ (fun p : (F →L[ℝ] G) × (E →L[ℝ] F) ↦ p.1.comp p.2) :=
    { add_left := fun _ _ _ ↦ by ext; simp
      smul_left := fun _ _ _ ↦ by ext; simp
      add_right := fun _ _ _ ↦ by ext; simp
      smul_right := fun _ _ _ ↦ by ext; simp
      bound := ⟨1, zero_lt_one, fun f g ↦ by
        rw [one_mul]; exact ContinuousLinearMap.opNorm_comp_le f g⟩ }
  exact h.continuous

/-- Continuity of `lowRankSkewOp U M` with respect to continuous `(U, M)`. -/
theorem continuous_lowRankSkewOp {r : ℕ} {X : Type*} [TopologicalSpace X]
    {U : X → H →L[ℝ] EuclideanSpace ℝ (Fin r)} {M : X → Matrix (Fin r) (Fin r) ℝ}
    (hU : Continuous U) (hM : Continuous M) :
    Continuous fun x ↦ lowRankSkewOp (U x) (M x) := by
  simp_rw [lowRankSkewOp_def]
  let skewMap :
      Matrix (Fin r) (Fin r) ℝ →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r)) :=
    { toFun := fun A ↦ (Matrix.toEuclideanLin (A - Aᵀ)).toContinuousLinearMap
      map_add' := fun A B ↦ by ext z; simp [transpose_add, add_sub_add_comm]
      map_smul' := fun c A ↦ by ext z; simp [transpose_smul, smul_sub] }
  have hskew_cont : Continuous fun x ↦ skewMap (M x) :=
    skewMap.toContinuousLinearMap.continuous.comp hM
  have hadj_cont : Continuous fun x ↦ ContinuousLinearMap.adjoint (U x) :=
    ContinuousLinearMap.adjoint.toLinearIsometry.continuous.comp hU
  have hright_cont : Continuous fun x ↦ (skewMap (M x)).comp (U x) :=
    (continuous_clm_comp_local H (EuclideanSpace ℝ (Fin r))
      (EuclideanSpace ℝ (Fin r))).comp (hskew_cont.prodMk hU)
  exact (continuous_clm_comp_local H (EuclideanSpace ℝ (Fin r)) H).comp
    (hadj_cont.prodMk hright_cont)

end LowRankParameterization

end Papers.arxiv_2605_19959
