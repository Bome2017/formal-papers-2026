module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Antoine Song and Michel Talagrand,
"A very short proof of the subgaussian convex-order comparison theorem", arXiv:2610.07876 (v1),
https://arxiv.org/abs/2610.07876. Original paper copyright (c) 2026 Antoine Song and Michel
Talagrand, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Probability.ConvexOrder.Basic
public import Papers.arxiv_2610_07876.ConvexSetLemma

import Mathlib.Analysis.Convex.Approximation
import Mathlib.Analysis.Convex.Continuous
import Papers.arxiv_2610_07876.SubgaussianVector
import TauCeti.Probability.Distributions.Gaussian.L2
import TauCeti.Probability.Moments.Pi

/-!
# The Subgaussian Convex-Order Comparison Theorem

This module formalizes under standard Lean axioms the main convex-order comparison theorem of
Antoine Song and Michel Talagrand, *A very short proof of the subgaussian convex-order comparison
theorem* (`arXiv:2610.07876v1`).

Given a centered $1$-subgaussian random vector $X$ and a standard Gaussian random vector $G$ in a
finite-dimensional real inner product space $E$:

1. **Tensor-power law-of-large-numbers comparison for finite affine suprema**: when
   $\varphi(x) = \max_{k \in s} (u_k + \ell_k(x))$ is a nonempty finite maximum of continuous
   affine functionals on $\mathbb{R}^N$, assembling $M$ independent identically distributed copies
   $\bar X = (X_1, \ldots, X_M)$ and $\bar G = (G_1, \ldots, G_M)$ on $\mathbb{R}^{M \times N}$
   and applying Chebyshev's weak law of large numbers together with the convex-set dilation lemma
   `Papers.arxiv_2610_07876.prob_mem_smul_convex_ge_half` to the empirical sublevel set
   $C = \{\bar x \mid \bar\varphi(\bar x) \le \mathbb{E}[\varphi(G)] + \varepsilon\}$ yields
   $\mathbb{E}[\varphi(L_0^{-1} X)] \le \mathbb{E}[\varphi(G)]$ for
   $L_0 = \mathrm{subgaussianComparisonConst}$.
2. **Monotone affine-minorant approximation for arbitrary convex functions**: representing any
   globally convex function $\varphi : E \to \mathbb{R}$ with $\mathbb{E}[\varphi(G)] < \infty$ as
   the pointwise limit of an increasing sequence of finite suprema of continuous affine minorants
   and applying monotone convergence to the nonnegative differences establishes both Bochner
   integrability of $\varphi(L_0^{-1} X)$ and the expectation comparison
   $\mathbb{E}[\varphi(L_0^{-1} X)] \le \mathbb{E}[\varphi(G)]$.
3. **Convex stochastic order dominance and sharpness**: the rescaled law of $L_0^{-1} X$ is
   dominated by `stdGaussian E` in both `ProbabilityTheory.IsConvexOrderLe` and
   `ProbabilityTheory.ConvexOrder`, witnessed concretely by Rademacher vectors in $\mathbb{R}^2$,
   while centering is essential as shown by deterministic nonzero vectors against linear
   functionals.

## Main declarations

- `Papers.arxiv_2610_07876.integral_convex_inv_smul_le_stdGaussian`: explicit-constant
  convex-expectation comparison and integrability on any finite-dimensional Borel real inner
  product space.
- `Papers.arxiv_2610_07876.subgaussian_convex_order_comparison`,
  `Papers.arxiv_2610_07876.subgaussian_convex_order_comparison_same_space`: universal-constant
  subgaussian convex-order comparison theorem on `EuclideanSpace ℝ (Fin N)` across general or
  shared probability spaces.
- `Papers.arxiv_2610_07876.isConvexOrderLe_map_inv_smul_stdGaussian`,
  `Papers.arxiv_2610_07876.convexOrder_map_inv_smul_stdGaussian`: domination of the rescaled law of
  a $1$-subgaussian vector by `stdGaussian E` in unrestricted and continuous convex stochastic
  order.
- `Papers.arxiv_2610_07876.exists_rademacher_subgaussian_comparison_witness`: joint non-vacuity
  witness for Rademacher sign vectors in `EuclideanSpace ℝ (Fin 2)` with $\varphi(x) = \|x\|^2$
  and $C = \overline{B}(0, 4)$.
- `Papers.arxiv_2610_07876.exists_not_integral_convex_inv_smul_le_stdGaussian_of_uncentered`:
  centering-sharpness counterexample showing failure of rescaled convex comparison for nonzero
  deterministic vectors at every $L > 0$.

## Source correspondence

Corresponds to `subgaussian_comparison.tex`:
- Abstract (`line 111`): `Papers.arxiv_2610_07876.isConvexOrderLe_map_inv_smul_stdGaussian`,
  `Papers.arxiv_2610_07876.convexOrder_map_inv_smul_stdGaussian`.
- Main comparison theorem (Theorem 0.1, `lines 121–124`) and tensor-power proof (`lines 155–161`):
  `Papers.arxiv_2610_07876.integral_convex_inv_smul_le_stdGaussian`,
  `Papers.arxiv_2610_07876.subgaussian_convex_order_comparison`,
  `Papers.arxiv_2610_07876.subgaussian_convex_order_comparison_same_space`.
-/

open MeasureTheory Filter Real Set ProbabilityTheory
open scoped BigOperators ENNReal NNReal Pointwise ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2610_07876

public section

/-! ### 1. Tensor-Power Comparison for Finite Maxima of Affine Functions -/

section TensorPowerStep

private lemma isProbabilityMeasure_of_hasLaw
    {α Ω' : Type*} [MeasurableSpace α] [MeasurableSpace Ω']
    {κ : Measure α} [IsProbabilityMeasure κ] {ν : Measure Ω'} {G : Ω' → α}
    (hG : HasLaw G κ ν) :
    IsProbabilityMeasure ν :=
  ⟨by
    rw [← Set.preimage_univ (f := G),
      ← Measure.map_apply_of_aemeasurable hG.aemeasurable MeasurableSet.univ, hG.map_eq]
    exact IsProbabilityMeasure.measure_univ⟩

private lemma memLp_two_comp_of_lipschitzWith
    {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {Z : Ω → E} (hZ : MemLp Z 2 P) {K : ℝ≥0} {φ : E → ℝ} (hlip : LipschitzWith K φ) :
    MemLp (fun ω ↦ φ (Z ω)) 2 P := by
  have hdom : MemLp (fun ω ↦ ‖φ 0‖ + (K : ℝ) * ‖Z ω‖) 2 P :=
    (memLp_const ‖φ 0‖).add (hZ.norm.const_mul (K : ℝ))
  refine hdom.mono' (hlip.continuous.comp_aestronglyMeasurable hZ.aestronglyMeasurable)
    (.of_forall fun ω ↦ ?_)
  have hd : ‖φ (Z ω) - φ 0‖ ≤ (K : ℝ) * ‖Z ω‖ := by
    simpa only [dist_eq_norm, sub_zero] using hlip.dist_le_mul (Z ω) 0
  calc ‖φ (Z ω)‖ = ‖φ 0 + (φ (Z ω) - φ 0)‖ := by rw [add_sub_cancel]
    _ ≤ ‖φ 0‖ + ‖φ (Z ω) - φ 0‖ := norm_add_le _ _
    _ ≤ ‖φ 0‖ + (K : ℝ) * ‖Z ω‖ := add_le_add_right hd _

private lemma measureReal_abs_empiricalMean_sub_integral_ge_le
    {α : Type*} [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P]
    {ψ : α → ℝ} (hψ : MemLp ψ 2 P) {M : ℕ} (hM : 1 ≤ M) {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi fun _ : Fin M ↦ P).real
        {ω : Fin M → α | ε ≤ |(M : ℝ)⁻¹ * (∑ i : Fin M, ψ (ω i)) - ∫ z, ψ z ∂P|} ≤
      Var[ψ; P] / ((M : ℝ) * ε ^ 2) := by
  have hne : Nonempty (Fin M) := ⟨⟨0, Nat.pos_of_ne_zero (by omega)⟩⟩
  have hset : {ω : Fin M → α | ε ≤ |(M : ℝ)⁻¹ * (∑ i : Fin M, ψ (ω i)) - ∫ z, ψ z ∂P|} =
      {ω : Fin M → α | ε ≤ |(∑ i : Fin M, ψ (ω i)) / (M : ℝ) - ∫ z, ψ z ∂P|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, div_eq_inv_mul]
  rw [hset]
  have hmeas := TauCeti.meas_ge_le_variance_div_card_mul_sq_pi (ι := Fin M) hψ hε
  rw [Fintype.card_fin] at hmeas
  exact ENNReal.toReal_le_of_le_ofReal
    (div_nonneg (variance_nonneg _ _) (by positivity)) hmeas

private lemma integral_finset_sup'_affine_inv_smul_le_stdGaussian_euclidean
    {N : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Ω'}
    {X : Ω → EuclideanSpace ℝ (Fin N)} {G : Ω' → EuclideanSpace ℝ (Fin N)}
    (hX : IsSubgaussianVec X 1 μ)
    (hG : HasLaw G (stdGaussian (EuclideanSpace ℝ (Fin N))) ν)
    {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (u : ι → ℝ) (l : ι → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) :
    ∫ ω, (s.sup' hs fun k ↦ u k + l k (subgaussianComparisonConst⁻¹ • X ω)) ∂μ ≤
      ∫ ω', (s.sup' hs fun k ↦ u k + l k (G ω')) ∂ν := by
  have : IsProbabilityMeasure ν := isProbabilityMeasure_of_hasLaw hG
  let L₀ : ℝ := subgaussianComparisonConst
  have hL₀ : 0 < L₀ := subgaussianComparisonConst_pos
  let φ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ s.sup' hs fun k ↦ u k + l k x
  have hφ_conv : ConvexOn ℝ Set.univ φ := convexOn_finset_sup'_affine s hs u l
  have hφ_lip := lipschitzWith_finset_sup'_affine s hs u l
  have hφX_L2 : MemLp (fun z ↦ φ (L₀⁻¹ • X z)) 2 μ :=
    memLp_two_comp_of_lipschitzWith
      (IsSubgaussianVec.memLp_two_of_finiteDimensional (hX.const_smul L₀⁻¹)) hφ_lip
  have hφG_L2 : MemLp (fun z ↦ φ (G z)) 2 ν :=
    memLp_two_comp_of_lipschitzWith
      (IsSubgaussianVec.memLp_two_of_finiteDimensional (HasLaw.isSubgaussianVec_stdGaussian hG))
      hφ_lip
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let ε : ℝ := δ / 2
  have hε : 0 < ε := half_pos hδ
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  let V₁ : ℝ := Var[fun z ↦ φ (G z); ν]
  let V₂ : ℝ := Var[fun z ↦ φ (L₀⁻¹ • X z); μ]
  have hV₁_nn : 0 ≤ V₁ := variance_nonneg _ _
  have hV₂_nn : 0 ≤ V₂ := variance_nonneg _ _
  obtain ⟨M, hM_gt⟩ := exists_nat_gt ((8 * V₁ + 2 * V₂ + 1) / ε ^ 2)
  have hB_pos : 0 < (8 * V₁ + 2 * V₂ + 1) / ε ^ 2 := by positivity
  have hM_pos_real : 0 < (M : ℝ) := hB_pos.trans hM_gt
  have hM_ge_one : 1 ≤ M := by
    have : 0 < M := Nat.cast_pos.mp hM_pos_real
    omega
  have hMε2_pos : 0 < (M : ℝ) * ε ^ 2 := mul_pos hM_pos_real hε2
  have hM_mul : 8 * V₁ + 2 * V₂ + 1 < (M : ℝ) * ε ^ 2 := by
    have := (div_lt_iff₀ hε2).mp hM_gt
    linarith
  have htail₁_bound : V₁ / ((M : ℝ) * ε ^ 2) ≤ 1 / 8 := by
    rw [div_le_iff₀ hMε2_pos]
    linarith
  have htail₂_bound : V₂ / ((M : ℝ) * ε ^ 2) < 1 / 2 := by
    rw [div_lt_iff₀ hMε2_pos]
    linarith
  let barφ : EuclideanSpace ℝ (Fin M × Fin N) → ℝ :=
    fun x ↦ (M : ℝ)⁻¹ * ∑ i : Fin M, φ (iidEuclideanSlice i x)
  have hbarφ_conv : ConvexOn ℝ Set.univ barφ := by
    have hsum_conv : ConvexOn ℝ Set.univ
        (fun x : EuclideanSpace ℝ (Fin M × Fin N) ↦ ∑ i : Fin M, φ (iidEuclideanSlice i x)) := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi := hφ_conv.2 (Set.mem_univ (iidEuclideanSlice i x))
        (Set.mem_univ (iidEuclideanSlice i y)) ha hb hab
      rw [← map_smul, ← map_smul, ← map_add] at hi
      simpa only [smul_eq_mul] using hi
    exact hsum_conv.smul (inv_nonneg.mpr hM_pos_real.le)
  let C : Set (EuclideanSpace ℝ (Fin M × Fin N)) :=
    {x | barφ x ≤ (∫ z, φ (G z) ∂ν) + ε}
  have hC_conv : Convex ℝ C := by
    simpa only [C, Set.mem_univ, true_and] using hbarφ_conv.convex_le ((∫ z, φ (G z) ∂ν) + ε)
  let μM : Measure (Fin M → Ω) := Measure.pi fun _ : Fin M ↦ μ
  let νM : Measure (Fin M → Ω') := Measure.pi fun _ : Fin M ↦ ν
  let Xbar : (Fin M → Ω) → EuclideanSpace ℝ (Fin M × Fin N) := iidEuclideanVec M X
  let Gbar : (Fin M → Ω') → EuclideanSpace ℝ (Fin M × Fin N) := iidEuclideanVec M G
  have hbarG_eq : ∀ ω' : Fin M → Ω',
      barφ (Gbar ω') = (M : ℝ)⁻¹ * ∑ i : Fin M, φ (G (ω' i)) := fun ω' ↦ by
    simp [barφ, Gbar]
  have hbarX_eq : ∀ ω : Fin M → Ω,
      barφ (L₀⁻¹ • Xbar ω) = (M : ℝ)⁻¹ * ∑ i : Fin M, φ (L₀⁻¹ • X (ω i)) := fun ω ↦ by
    simp [barφ, Xbar, map_smul]
  have hG_upper : νM.real {ω' | (∫ z, φ (G z) ∂ν) + ε < barφ (Gbar ω')} ≤ 1 / 8 := by
    have hsub : {ω' : Fin M → Ω' | (∫ z, φ (G z) ∂ν) + ε < barφ (Gbar ω')} ⊆
        {ω' : Fin M → Ω' |
          ε ≤ |(M : ℝ)⁻¹ * (∑ i : Fin M, φ (G (ω' i))) - ∫ z, φ (G z) ∂ν|} := by
      intro ω' hω'
      rw [Set.mem_ofPred_eq, hbarG_eq] at hω'
      rw [Set.mem_ofPred_eq]
      exact (by linarith : ε ≤ (M : ℝ)⁻¹ * (∑ i : Fin M, φ (G (ω' i))) - ∫ z, φ (G z) ∂ν).trans
        (le_abs_self _)
    exact (measureReal_mono hsub).trans
      ((measureReal_abs_empiricalMean_sub_integral_ge_le hφG_L2 hM_ge_one hε).trans htail₁_bound)
  have hG_in_C : 7 / 8 ≤ νM.real {ω' | Gbar ω' ∈ C} := by
    have havgG_meas : AEMeasurable (fun ω' : Fin M → Ω' ↦ barφ (Gbar ω')) νM := by
      simp_rw [hbarG_eq]
      exact ((Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
        (hφG_L2.comp_measurePreserving (measurePreserving_eval _ i)).aemeasurable).const_mul _)
    have hnm : NullMeasurableSet {ω' : Fin M → Ω' | (∫ z, φ (G z) ∂ν) + ε < barφ (Gbar ω')} νM :=
      havgG_meas.nullMeasurable measurableSet_Ioi
    have hcompl : {ω' : Fin M → Ω' | Gbar ω' ∈ C} =
        {ω' : Fin M → Ω' | (∫ z, φ (G z) ∂ν) + ε < barφ (Gbar ω')}ᶜ := by
      ext ω'
      simp [C, not_lt]
    rw [hcompl, probReal_compl_eq_one_sub₀ hnm]
    linarith
  have hX_in_smulC : 1 / 2 ≤ μM.real {ω | Xbar ω ∈ L₀ • C} :=
    prob_mem_smul_convex_ge_half (IsSubgaussianVec.iidEuclideanVec hX M)
      (HasLaw.iidEuclideanVec_stdGaussian hG M) hC_conv hG_in_C
  have hX_lower : μM.real
      {ω | barφ (L₀⁻¹ • Xbar ω) < (∫ z, φ (L₀⁻¹ • X z) ∂μ) - ε} < 1 / 2 := by
    have hsub : {ω : Fin M → Ω | barφ (L₀⁻¹ • Xbar ω) < (∫ z, φ (L₀⁻¹ • X z) ∂μ) - ε} ⊆
        {ω : Fin M → Ω |
          ε ≤ |(M : ℝ)⁻¹ * (∑ i : Fin M, φ (L₀⁻¹ • X (ω i))) - ∫ z, φ (L₀⁻¹ • X z) ∂μ|} := by
      intro ω hω
      rw [Set.mem_ofPred_eq, hbarX_eq] at hω
      rw [Set.mem_ofPred_eq]
      linarith [neg_le_abs
        ((M : ℝ)⁻¹ * (∑ i : Fin M, φ (L₀⁻¹ • X (ω i))) - ∫ z, φ (L₀⁻¹ • X z) ∂μ)]
    exact ((measureReal_mono hsub).trans
      (measureReal_abs_empiricalMean_sub_integral_ge_le hφX_L2 hM_ge_one hε)).trans_lt htail₂_bound
  have hexists : ∃ ω₀ : Fin M → Ω,
      Xbar ω₀ ∈ L₀ • C ∧ (∫ z, φ (L₀⁻¹ • X z) ∂μ) - ε ≤ barφ (L₀⁻¹ • Xbar ω₀) := by
    by_contra hnone
    push Not at hnone
    have hsub : {ω : Fin M → Ω | Xbar ω ∈ L₀ • C} ⊆
        {ω : Fin M → Ω | barφ (L₀⁻¹ • Xbar ω) < (∫ z, φ (L₀⁻¹ • X z) ∂μ) - ε} :=
      fun ω hω ↦ hnone ω hω
    have hle : μM.real {ω | Xbar ω ∈ L₀ • C} ≤
        μM.real {ω | barφ (L₀⁻¹ • Xbar ω) < (∫ z, φ (L₀⁻¹ • X z) ∂μ) - ε} :=
      measureReal_mono hsub
    linarith
  obtain ⟨ω₀, ⟨y, hyC, hy_eq⟩, hω₀_ge⟩ := hexists
  have hmemC : L₀⁻¹ • Xbar ω₀ ∈ C := by
    rw [← hy_eq, inv_smul_smul₀ hL₀.ne' y]
    exact hyC
  have hω₀_le : barφ (L₀⁻¹ • Xbar ω₀) ≤ (∫ z, φ (G z) ∂ν) + ε := hmemC
  dsimp only [φ, L₀, ε] at hω₀_ge hω₀_le ⊢
  linarith

end TensorPowerStep

/-! ### 2. Monotone Affine Approximation and Main Convex-Order Comparison Theorems -/

section MainComparison

private lemma tendsto_finset_range_sup'_atTop {u : ℕ → ℝ} {b : ℝ}
    (hle : ∀ i, u i ≤ b) (hsup : (⨆ i, u i) = b) :
    Tendsto (fun n ↦ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one u)
      atTop (𝓝 b) := by
  let S : ℕ → ℝ := fun n ↦ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one u
  have hmono : Monotone S := fun m n hmn ↦
    Finset.sup'_mono u (Finset.range_mono (Nat.add_le_add_right hmn 1))
      Finset.nonempty_range_add_one
  refine tendsto_atTop_isLUB hmono ⟨?_, fun c hc ↦ ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact (Finset.sup'_le_iff Finset.nonempty_range_add_one u).mpr fun i _ ↦ hle i
  · rw [← hsup]
    exact ciSup_le fun i ↦
      (Finset.le_sup' u (Finset.mem_range.mpr (Nat.lt_succ_self i))).trans
        (hc (Set.mem_range_self i))

private lemma integral_convex_inv_smul_le_stdGaussian_euclidean
    {N : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Ω'}
    {X : Ω → EuclideanSpace ℝ (Fin N)} {G : Ω' → EuclideanSpace ℝ (Fin N)}
    {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hX : IsSubgaussianVec X 1 μ)
    (hG : HasLaw G (stdGaussian (EuclideanSpace ℝ (Fin N))) ν)
    (hφ : ConvexOn ℝ Set.univ φ)
    (hφG : Integrable (fun ω' ↦ φ (G ω')) ν) :
    Integrable (fun ω ↦ φ (subgaussianComparisonConst⁻¹ • X ω)) μ ∧
      ∫ ω, φ (subgaussianComparisonConst⁻¹ • X ω) ∂μ ≤ ∫ ω', φ (G ω') ∂ν := by
  have : IsProbabilityMeasure ν := isProbabilityMeasure_of_hasLaw hG
  let L₀ : ℝ := subgaussianComparisonConst
  let Y : Ω → EuclideanSpace ℝ (Fin N) := fun ω ↦ L₀⁻¹ • X ω
  have hY_sub := hX.const_smul L₀⁻¹
  have hY_meas : AEMeasurable Y μ := IsSubgaussianVec.aemeasurable_of_finiteDimensional hY_sub
  have hY_L2 : MemLp Y 2 μ := IsSubgaussianVec.memLp_two_of_finiteDimensional hY_sub
  have hG_L2 : MemLp G 2 ν :=
    IsSubgaussianVec.memLp_two_of_finiteDimensional (HasLaw.isSubgaussianVec_stdGaussian hG)
  have hφ_cont : Continuous φ := continuousOn_univ.mp (hφ.continuousOn isOpen_univ)
  obtain ⟨l, u, hle, hsup⟩ := hφ.real_univ_sSup_of_nat_affine_eq hφ_cont.lowerSemicontinuous
  let g : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun n x ↦
    (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun k ↦ u k + l k x)
  have hg_lip : ∀ n, LipschitzWith
      ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun k ↦ ‖l k‖₊) (g n) :=
    fun n ↦ lipschitzWith_finset_sup'_affine _ _ u l
  have hg_cont : ∀ n, Continuous (g n) := fun n ↦ (hg_lip n).continuous
  have hg_mono : ∀ ⦃m n : ℕ⦄, m ≤ n → ∀ x, g m x ≤ g n x := fun m n hmn x ↦
    Finset.sup'_mono (fun k ↦ u k + l k x) (Finset.range_mono (Nat.add_le_add_right hmn 1))
      Finset.nonempty_range_add_one
  have hg0_le : ∀ n x, g 0 x ≤ g n x := fun n x ↦ hg_mono (Nat.zero_le n) x
  have hg_le_φ : ∀ n x, g n x ≤ φ x := fun n x ↦
    (Finset.sup'_le_iff Finset.nonempty_range_add_one (fun k ↦ u k + l k x)).mpr fun k _ ↦ by
      have hk : l k x + u k ≤ φ x := hle k x
      linarith
  have hg_tendsto : ∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (φ x)) := fun x ↦ by
    have hle_x : ∀ k, u k + l k x ≤ φ x := fun k ↦ by
      have hk : l k x + u k ≤ φ x := hle k x
      linarith
    have hsup_x : (⨆ k, u k + l k x) = φ x := by
      have hx := congrFun hsup x
      simpa only [iSup_apply, Pi.add_apply, Function.const_apply, add_comm (u _)] using hx
    exact tendsto_finset_range_sup'_atTop hle_x hsup_x
  have hgY_int : ∀ n, Integrable (fun ω ↦ g n (Y ω)) μ := fun n ↦
    (memLp_two_comp_of_lipschitzWith hY_L2 (hg_lip n)).integrable one_le_two
  have hgG_int : ∀ n, Integrable (fun ω' ↦ g n (G ω')) ν := fun n ↦
    (memLp_two_comp_of_lipschitzWith hG_L2 (hg_lip n)).integrable one_le_two
  have hg_int_le : ∀ n, ∫ ω, g n (Y ω) ∂μ ≤ ∫ ω', φ (G ω') ∂ν := fun n ↦
    (integral_finset_sup'_affine_inv_smul_le_stdGaussian_euclidean hX hG
      (Finset.range (n + 1)) Finset.nonempty_range_add_one u l).trans
      (integral_mono (hgG_int n) hφG fun ω' ↦ hg_le_φ n (G ω'))
  let B : ℝ := (∫ ω', φ (G ω') ∂ν) - ∫ ω, g 0 (Y ω) ∂μ
  have hB_nn : 0 ≤ B := sub_nonneg.mpr (hg_int_le 0)
  have hdiff_le : ∀ n, ∫ ω, (g n (Y ω) - g 0 (Y ω)) ∂μ ≤ B := fun n ↦ by
    rw [integral_sub (hgY_int n) (hgY_int 0)]
    exact sub_le_sub_right (hg_int_le n) _
  have hiSup_pt : ∀ x,
      (⨆ n : ℕ, ENNReal.ofReal (g n x - g 0 x)) = ENNReal.ofReal (φ x - g 0 x) := fun x ↦ by
    have hmono_x : Monotone (fun n ↦ ENNReal.ofReal (g n x - g 0 x)) := fun m n hmn ↦
      ENNReal.ofReal_le_ofReal (sub_le_sub_right (hg_mono hmn x) _)
    have htend_x : Tendsto (fun n ↦ ENNReal.ofReal (g n x - g 0 x))
        atTop (𝓝 (ENNReal.ofReal (φ x - g 0 x))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hg_tendsto x).sub_const (g 0 x))
    exact tendsto_nhds_unique (tendsto_atTop_iSup hmono_x) htend_x
  have hlint : ∫⁻ ω, ENNReal.ofReal (φ (Y ω) - g 0 (Y ω)) ∂μ ≤ ENNReal.ofReal B := by
    simp_rw [← hiSup_pt]
    have hm : ∀ n, AEMeasurable (fun ω ↦ ENNReal.ofReal (g n (Y ω) - g 0 (Y ω))) μ := fun n ↦
      (ENNReal.measurable_ofReal.comp ((hg_cont n).sub (hg_cont 0)).measurable).comp_aemeasurable
        hY_meas
    rw [lintegral_iSup' hm (.of_forall fun ω m n hmn ↦
      ENNReal.ofReal_le_ofReal (sub_le_sub_right (hg_mono hmn (Y ω)) _))]
    refine iSup_le fun n ↦ ?_
    have hsub_int : Integrable (fun ω ↦ g n (Y ω) - g 0 (Y ω)) μ :=
      (hgY_int n).sub (hgY_int 0)
    rw [← ofReal_integral_eq_lintegral_ofReal hsub_int
      (.of_forall fun ω ↦ sub_nonneg.mpr (hg0_le n (Y ω)))]
    exact ENNReal.ofReal_le_ofReal (hdiff_le n)
  have hD_meas : AEStronglyMeasurable (fun ω ↦ φ (Y ω) - g 0 (Y ω)) μ :=
    (hφ_cont.sub (hg_cont 0)).comp_aestronglyMeasurable hY_meas.aestronglyMeasurable
  have hD_nn : ∀ ω, 0 ≤ φ (Y ω) - g 0 (Y ω) :=
    fun ω ↦ sub_nonneg.mpr ((hg0_le 0 (Y ω)).trans (hg_le_φ 0 (Y ω)))
  have hD_int : Integrable (fun ω ↦ φ (Y ω) - g 0 (Y ω)) μ :=
    ⟨hD_meas, (hasFiniteIntegral_iff_ofReal (.of_forall hD_nn)).mpr
      (hlint.trans_lt ENNReal.ofReal_lt_top)⟩
  have hφY_int : Integrable (fun ω ↦ φ (Y ω)) μ :=
    (hD_int.add (hgY_int 0)).congr (.of_forall fun ω ↦ sub_add_cancel _ _)
  refine ⟨hφY_int, ?_⟩
  have hD_le_B : ∫ ω, (φ (Y ω) - g 0 (Y ω)) ∂μ ≤ B := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hD_nn) hD_meas]
    exact ENNReal.toReal_le_of_le_ofReal hB_nn hlint
  rw [integral_sub hφY_int (hgY_int 0)] at hD_le_B
  dsimp only [B, Y, L₀] at hD_le_B ⊢
  linarith

/-- **Subgaussian convex-order comparison theorem** (explicit-constant form on finite-dimensional
real inner product spaces). Let $E$ be a finite-dimensional Borel real inner product space,
$X : \Omega \to E$ a $1$-subgaussian random vector on a probability space $(\Omega, \mu)$,
$G : \Omega' \to E$ a standard Gaussian random vector with law `stdGaussian E` under $\nu$, and
$\varphi : E \to \mathbb{R}$ a globally convex function such that $\varphi \circ G$ is
$\nu$-integrable. Then
$\omega \mapsto \varphi(\mathrm{subgaussianComparisonConst}^{-1} \cdot X(\omega))$ is
$\mu$-integrable and
$\int \varphi(\mathrm{subgaussianComparisonConst}^{-1} \cdot X(\omega))\,d\mu(\omega) \le
\int \varphi(G(\omega'))\,d\nu(\omega')$. -/
theorem integral_convex_inv_smul_le_stdGaussian
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Ω'}
    {X : Ω → E} {G : Ω' → E} {φ : E → ℝ}
    (hX : IsSubgaussianVec X 1 μ)
    (hG : HasLaw G (stdGaussian E) ν)
    (hφ : ConvexOn ℝ Set.univ φ)
    (hφG : Integrable (fun ω' ↦ φ (G ω')) ν) :
    Integrable (fun ω ↦ φ (subgaussianComparisonConst⁻¹ • X ω)) μ ∧
      ∫ ω, φ (subgaussianComparisonConst⁻¹ • X ω) ∂μ ≤ ∫ ω', φ (G ω') ∂ν := by
  let U : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (stdOrthonormalBasis ℝ E).repr
  have hX' : IsSubgaussianVec (U ∘ X) 1 μ := hX.comp_linearIsometryEquiv U
  have hG' : HasLaw (U ∘ G) (stdGaussian (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) ν := by
    refine ⟨U.continuous.measurable.comp_aemeasurable hG.aemeasurable, ?_⟩
    rw [← AEMeasurable.map_map_of_aemeasurable U.continuous.aemeasurable hG.aemeasurable,
      hG.map_eq, stdGaussian_map U]
  let φ' : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ := fun y ↦ φ (U.symm y)
  have hφ' : ConvexOn ℝ Set.univ φ' := hφ.comp_linearMap U.symm.toLinearMap
  have hφG' : Integrable (fun ω' ↦ φ' ((U ∘ G) ω')) ν := by
    simpa only [Function.comp_apply, φ', LinearIsometryEquiv.symm_apply_apply] using hφG
  have hres := integral_convex_inv_smul_le_stdGaussian_euclidean hX' hG' hφ' hφG'
  simpa only [Function.comp_apply, φ', map_smul, LinearIsometryEquiv.symm_apply_apply] using hres

/-- **Subgaussian convex-order comparison theorem** (Song–Talagrand): there exists a positive
universal constant $L > 0$ such that for every dimension $N$, every $1$-subgaussian random vector
$X : \Omega \to \mathbb{R}^N$, every standard Gaussian random vector
$G : \Omega' \to \mathbb{R}^N$, and every globally convex function
$\varphi : \mathbb{R}^N \to \mathbb{R}$ for which $\varphi \circ G$ is integrable, the rescaled
composition $\omega \mapsto \varphi(L^{-1} \cdot X(\omega))$ is integrable and satisfies
$\mathbb{E}[\varphi(L^{-1} X)] \le \mathbb{E}[\varphi(G)]$. -/
theorem subgaussian_convex_order_comparison :
    ∃ L : ℝ, 0 < L ∧
      ∀ (N : ℕ) {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
        (μ : Measure Ω) [IsProbabilityMeasure μ]
        (ν : Measure Ω') [IsProbabilityMeasure ν]
        (X : Ω → EuclideanSpace ℝ (Fin N))
        (G : Ω' → EuclideanSpace ℝ (Fin N))
        (φ : EuclideanSpace ℝ (Fin N) → ℝ),
        IsSubgaussianVec X 1 μ →
        HasLaw G (stdGaussian (EuclideanSpace ℝ (Fin N))) ν →
        ConvexOn ℝ Set.univ φ →
        Integrable (fun ω' ↦ φ (G ω')) ν →
        Integrable (fun ω ↦ φ (L⁻¹ • X ω)) μ ∧
          ∫ ω, φ (L⁻¹ • X ω) ∂μ ≤ ∫ ω', φ (G ω') ∂ν :=
  ⟨subgaussianComparisonConst, subgaussianComparisonConst_pos,
    fun _ _ _ _ _ _ _ _ _ _ _ _ hX hG hφ hφG ↦
      integral_convex_inv_smul_le_stdGaussian hX hG hφ hφG⟩

/-- Single-probability-space specialization of `subgaussian_convex_order_comparison` when the
$1$-subgaussian vector $X$ and the standard Gaussian vector $G$ are defined on the same probability
space $(\Omega, \mu)$. -/
theorem subgaussian_convex_order_comparison_same_space :
    ∃ L : ℝ, 0 < L ∧
      ∀ (N : ℕ) {Ω : Type*} [MeasurableSpace Ω]
        (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X G : Ω → EuclideanSpace ℝ (Fin N))
        (φ : EuclideanSpace ℝ (Fin N) → ℝ),
        IsSubgaussianVec X 1 μ →
        HasLaw G (stdGaussian (EuclideanSpace ℝ (Fin N))) μ →
        ConvexOn ℝ Set.univ φ →
        Integrable (fun ω ↦ φ (G ω)) μ →
        Integrable (fun ω ↦ φ (L⁻¹ • X ω)) μ ∧
          ∫ ω, φ (L⁻¹ • X ω) ∂μ ≤ ∫ ω, φ (G ω) ∂μ :=
  ⟨subgaussianComparisonConst, subgaussianComparisonConst_pos,
    fun _ _ _ _ _ _ _ _ hX hG hφ hφG ↦
      integral_convex_inv_smul_le_stdGaussian hX hG hφ hφG⟩

end MainComparison

/-! ### 3. Convex Stochastic Order Dominance -/

section ConvexOrderDominance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → E}

/-- For any $1$-subgaussian random vector $X : \Omega \to E$ on a probability space $(\Omega, \mu)$,
the pushforward law of $\mathrm{subgaussianComparisonConst}^{-1} \cdot X$ precedes `stdGaussian E`
in the unrestricted convex stochastic order `IsConvexOrderLe`. -/
theorem isConvexOrderLe_map_inv_smul_stdGaussian (hX : IsSubgaussianVec X 1 μ) :
    IsConvexOrderLe (μ.map (fun ω ↦ subgaussianComparisonConst⁻¹ • X ω)) (stdGaussian E) := by
  let Y : Ω → E := fun ω ↦ subgaussianComparisonConst⁻¹ • X ω
  have hY_sub := hX.const_smul subgaussianComparisonConst⁻¹
  have hY_meas : AEMeasurable Y μ := IsSubgaussianVec.aemeasurable_of_finiteDimensional hY_sub
  have hY_int : Integrable Y μ := IsSubgaussianVec.integrable_of_finiteDimensional hY_sub
  have hG_law : HasLaw (id : E → E) (stdGaussian E) (stdGaussian E) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  rw [isConvexOrderLe_iff]
  refine ⟨(integrable_map_measure aestronglyMeasurable_id hY_meas).mpr hY_int,
    IsSubgaussianVec.integrable_of_finiteDimensional
      (HasLaw.isSubgaussianVec_stdGaussian hG_law), fun f hf _ hfG ↦ ?_⟩
  have hf_cont : Continuous f := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
  rw [integral_map hY_meas hf_cont.aestronglyMeasurable]
  exact (integral_convex_inv_smul_le_stdGaussian hX hG_law hf hfG).2

/-- For any $1$-subgaussian random vector $X : \Omega \to E$ on a probability space $(\Omega, \mu)$,
the pushforward law of $\mathrm{subgaussianComparisonConst}^{-1} \cdot X$ is dominated by
`stdGaussian E` in `ConvexOrder`. -/
theorem convexOrder_map_inv_smul_stdGaussian (hX : IsSubgaussianVec X 1 μ) :
    ConvexOrder (μ.map (fun ω ↦ subgaussianComparisonConst⁻¹ • X ω)) (stdGaussian E) := by
  have hY_meas : AEMeasurable (fun ω ↦ subgaussianComparisonConst⁻¹ • X ω) μ :=
    IsSubgaussianVec.aemeasurable_of_finiteDimensional
      (hX.const_smul subgaussianComparisonConst⁻¹)
  have : IsProbabilityMeasure (μ.map (fun ω ↦ subgaussianComparisonConst⁻¹ • X ω)) :=
    ⟨by
      rw [Measure.map_apply_of_aemeasurable hY_meas MeasurableSet.univ, Set.preimage_univ,
        IsProbabilityMeasure.measure_univ]⟩
  exact (isConvexOrderLe_map_inv_smul_stdGaussian hX).convexOrder

end ConvexOrderDominance

/-! ### 4. Intended-Domain Non-Vacuity and Centering Sharpness Witnesses -/

section Witnesses

/-- Joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` using two-coordinate Rademacher sign
vectors `rademacherEuclideanVec (Fin 2)` under `rademacherProductMeasure (Fin 2)`, the identity
standard Gaussian vector `id` under `stdGaussian (EuclideanSpace ℝ (Fin 2))`, the strictly positive
quadratic functional $\varphi(x) = \|x\|^2$, and the closed ball $C = \overline{B}(0, 4)$,
simultaneously inhabiting both the convex-set dilation lemma and the convex-order comparison
inequality with strictly positive rescaled expectation. -/
theorem exists_rademacher_subgaussian_comparison_witness :
    ∃ (X : (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 2))
      (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (C : Set (EuclideanSpace ℝ (Fin 2))),
      IsSubgaussianVec X 1 (rademacherProductMeasure (Fin 2)) ∧
      HasLaw G (stdGaussian (EuclideanSpace ℝ (Fin 2)))
        (stdGaussian (EuclideanSpace ℝ (Fin 2))) ∧
      Convex ℝ C ∧
      7 / 8 ≤ (stdGaussian (EuclideanSpace ℝ (Fin 2))).real {g | G g ∈ C} ∧
      1 / 2 ≤ (rademacherProductMeasure (Fin 2)).real
        {ω | X ω ∈ subgaussianComparisonConst • C} ∧
      ConvexOn ℝ Set.univ φ ∧
      Integrable (φ ∘ G) (stdGaussian (EuclideanSpace ℝ (Fin 2))) ∧
      0 < ∫ ω, φ (subgaussianComparisonConst⁻¹ • X ω)
        ∂rademacherProductMeasure (Fin 2) ∧
      ∫ ω, φ (subgaussianComparisonConst⁻¹ • X ω)
          ∂rademacherProductMeasure (Fin 2) ≤
        ∫ g, φ (G g) ∂stdGaussian (EuclideanSpace ℝ (Fin 2)) := by
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let μ := rademacherProductMeasure (Fin 2)
  let ν := stdGaussian E₂
  let X : (Fin 2 → Bool) → E₂ := rademacherEuclideanVec (Fin 2)
  let G : E₂ → E₂ := id
  let φ : E₂ → ℝ := fun x ↦ ‖x‖ ^ 2
  let C : Set E₂ := Metric.closedBall 0 4
  have hX : IsSubgaussianVec X 1 μ := isSubgaussianVec_rademacherEuclideanVec (Fin 2)
  have hG : HasLaw G (stdGaussian E₂) ν := ⟨aemeasurable_id, Measure.map_id⟩
  have hC : Convex ℝ C := convex_closedBall 0 4
  let b : OrthonormalBasis (Fin 2) ℝ E₂ := EuclideanSpace.basisFun (Fin 2) ℝ
  have hnorm_sq_eq : ∀ g : E₂, ‖g‖ ^ 2 = ∑ i, ⟪b i, g⟫ ^ 2 :=
    fun g ↦ (b.sum_sq_inner_right g).symm
  have hφG_int : Integrable (fun g : E₂ ↦ ‖g‖ ^ 2) ν := by
    simp_rw [hnorm_sq_eq]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      (TauCeti.Probability.memLp_inner_stdGaussian (b i) 2 (by simp)).integrable_sq
  have hφG_integral : ∫ g : E₂, ‖g‖ ^ 2 ∂ν = 2 := by
    have hsum : ∫ g : E₂, ‖g‖ ^ 2 ∂ν = ∑ i, ∫ g : E₂, ⟪b i, g⟫ ^ 2 ∂ν := by
      simp_rw [hnorm_sq_eq]
      exact integral_finsetSum Finset.univ fun i _ ↦
        (TauCeti.Probability.memLp_inner_stdGaussian (b i) 2 (by simp)).integrable_sq
    rw [hsum]
    have hterm : ∀ i, ∫ g : E₂, ⟪b i, g⟫ ^ 2 ∂ν = 1 := fun i ↦ by
      rw [TauCeti.Probability.integral_sq_inner_stdGaussian, b.orthonormal.1 i, one_pow]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  have hGC : 7 / 8 ≤ ν.real {g : E₂ | G g ∈ C} := by
    have htail_le : ν.real {g : E₂ | 16 < ‖g‖ ^ 2} ≤ 1 / 8 := by
      have hmarkov := mul_meas_ge_le_integral_of_nonneg
        (.of_forall fun g : E₂ ↦ sq_nonneg ‖g‖) hφG_int 16
      have hsub : ν.real {g : E₂ | 16 < ‖g‖ ^ 2} ≤ ν.real {g : E₂ | 16 ≤ ‖g‖ ^ 2} :=
        measureReal_mono fun _ (hg : 16 < _) ↦ hg.le
      rw [hφG_integral] at hmarkov
      linarith
    have hmeas_gt : MeasurableSet {g : E₂ | 16 < ‖g‖ ^ 2} :=
      (isOpen_lt continuous_const (continuous_norm.pow 2)).measurableSet
    have heq_compl : {g : E₂ | G g ∈ C} = {g : E₂ | 16 < ‖g‖ ^ 2}ᶜ := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt, G, id_eq, C,
        Metric.mem_closedBall, dist_zero_right]
      constructor
      · intro hg
        nlinarith [norm_nonneg g]
      · intro hg
        nlinarith [norm_nonneg g]
    rw [heq_compl, probReal_compl_eq_one_sub hmeas_gt]
    linarith
  have hXC : 1 / 2 ≤ μ.real {ω | X ω ∈ subgaussianComparisonConst • C} :=
    prob_mem_smul_convex_ge_half hX hG hC hGC
  have hφ_conv : ConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [φ, smul_eq_mul]
    have hdiff : 0 ≤ a * b * ‖x - y‖ ^ 2 := by positivity
    have hid : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖a • x + b • y‖ ^ 2 = a * b * ‖x - y‖ ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
        Real.norm_of_nonneg hb, real_inner_smul_left, real_inner_smul_right]
      calc a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 -
            ((a * ‖x‖) ^ 2 + 2 * (a * (b * ⟪x, y⟫)) + (b * ‖y‖) ^ 2)
          = a * (1 - a) * ‖x‖ ^ 2 + b * (1 - b) * ‖y‖ ^ 2 - 2 * a * b * ⟪x, y⟫ := by ring
        _ = a * b * (‖x‖ ^ 2 - 2 * ⟪x, y⟫ + ‖y‖ ^ 2) := by
            have hb_eq : 1 - a = b := by linarith
            have ha_eq : 1 - b = a := by linarith
            rw [hb_eq, ha_eq]
            ring
    linarith
  have hcomp := integral_convex_inv_smul_le_stdGaussian hX hG hφ_conv hφG_int
  have hpos_int : 0 < ∫ ω, φ (subgaussianComparisonConst⁻¹ • X ω) ∂μ := by
    have hL₀ : 0 < subgaussianComparisonConst := subgaussianComparisonConst_pos
    have hconst : ∀ ω : Fin 2 → Bool,
        φ (subgaussianComparisonConst⁻¹ • X ω) = 2 * (subgaussianComparisonConst⁻¹) ^ 2 :=
      fun ω ↦ by
        dsimp only [φ, X]
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hL₀.le, norm_rademacherEuclideanVec,
          Fintype.card_fin, mul_pow, Real.sq_sqrt (by norm_num)]
        ring
    simp_rw [hconst]
    rw [integral_const, probReal_univ, one_smul]
    positivity
  exact ⟨X, G, φ, C, hX, hG, hC, hGC, hXC, hφ_conv, hφG_int, hpos_int, hcomp.2⟩

/-- Sharpness of centering in the subgaussian convex-order comparison theorem: for every scaling
factor $L > 0$, the nonzero deterministic vector $X \equiv e_0$ in `EuclideanSpace ℝ (Fin 1)` under
`Measure.dirac PUnit.unit` and the continuous linear functional $\varphi(x) = \langle e_0, x\rangle$
satisfy `ConvexOn ℝ Set.univ φ` and Gaussian integrability, yet
$\int \varphi(L^{-1} \cdot X(\omega))\,d\delta_{\star}(\omega) = L^{-1} > 0 =
\int \varphi(g)\,d(\mathrm{stdGaussian})\,g$. -/
theorem exists_not_integral_convex_inv_smul_le_stdGaussian_of_uncentered {L : ℝ} (hL : 0 < L) :
    ∃ (X : PUnit → EuclideanSpace ℝ (Fin 1))
      (φ : EuclideanSpace ℝ (Fin 1) → ℝ),
      ConvexOn ℝ Set.univ φ ∧
      Integrable (fun g ↦ φ g) (stdGaussian (EuclideanSpace ℝ (Fin 1))) ∧
      ¬ (∫ ω, φ (L⁻¹ • X ω) ∂Measure.dirac PUnit.unit ≤
          ∫ g, φ g ∂stdGaussian (EuclideanSpace ℝ (Fin 1))) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let l₀ : StrongDual ℝ (EuclideanSpace ℝ (Fin 1)) := innerSL ℝ e₀
  have hl₀_int : Integrable (fun g ↦ l₀ g) (stdGaussian (EuclideanSpace ℝ (Fin 1))) :=
    (TauCeti.Probability.memLp_inner_stdGaussian e₀ 1 (by simp)).integrable le_rfl
  refine ⟨fun _ ↦ e₀, fun x ↦ l₀ x, l₀.toLinearMap.convexOn convex_univ, hl₀_int, ?_⟩
  rw [integral_dirac, integral_strongDual_stdGaussian l₀]
  dsimp only
  have hval : l₀ (L⁻¹ • e₀) = L⁻¹ := by
    simp [l₀, e₀, innerSL_apply_apply ℝ, real_inner_smul_right]
  rw [hval]
  exact not_le.mpr (inv_pos.mpr hL)

end Witnesses

end

end Papers.arxiv_2610_07876
