module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuchen Zhu, Zhengyang Huang, Yuqi Xu,
   Peijin Li, "Subspace Optimization for Efficient Federated Learning under Heterogeneous Data",
   arXiv:2604.25467 (v1), https://arxiv.org/abs/2604.25467v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25467.OneRoundProgressPrep
public import Papers.arxiv_2604_25467.OneRoundProgressRegime1
public import Papers.arxiv_2604_25467.OneRoundProgressRegime2

/-!
# One-Round Progress Lemma (Lemma 3) for SSF

Formalization of Lemma 3 (`lemma:one_round_progress`, `theory.tex:279-664`) bounding
`E[F(x^{t+1})]` by `F(x^t) - (ρ * η̃ / 4) ‖∇F(x^t)‖^2 + (L * η̃^2 / (2 N K)) σ^2 +
(3 / 2) L^2 η̃ E_drift^t` whenever `η̃ ≤ 1 / (4 L)`.

Rather than the invalid `E⟪𝒫_t ḡ_t, 𝒫_t ξ̄_t⟫ = 0` step in `theory.tex:529-542`, this proof
combines the small-local-stepsize regime (`OneRoundProgressRegime1`) and the large-local-stepsize
regime (`oneRoundProgress_regime2` via `OneRoundProgressRegime2`).

## Main declarations

* `oneRoundProgress`: main one-round progress lemma (`4 * L * effectiveStepSize ηg ηl K ≤ 1`).
* `oneRoundProgress_of_inv`: inverse-form wrapper (`effectiveStepSize ηg ηl K ≤ (4 * L)⁻¹`).

## Source correspondence

* `theory.tex` (`sec:theory`): Lemma `\label{lemma:one_round_progress}` (`L279--L664`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2604_25467

section MainTheorem

private lemma det_quad_absorb_two {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {θ : ℝ} (hθ4 : 4 * θ ≤ 1) (u v : E) :
    -(1 - θ / 2) * ‖u‖ ^ 2 - (1 - θ) * ⟪u, v⟫ + (θ / 2) * ‖v‖ ^ 2 ≤
      -(1 / 4 : ℝ) * ‖u‖ ^ 2 + (7 / 20 : ℝ) * ‖v‖ ^ 2 := by
  let d : ℝ := 3 - 2 * θ
  have hd_pos : 0 < d := by dsimp [d]; linarith
  have hsq : 0 ≤ (d / 4) * ‖u + ((2 * (1 - θ)) / d) • v‖ ^ 2 := by positivity
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hsq
  have h1 : (d / 4) * (2 * ((2 * (1 - θ)) / d * ⟪u, v⟫)) = (1 - θ) * ⟪u, v⟫ := by
    field_simp [hd_pos.ne']; norm_num
  have h2 : (d / 4) * ((2 * (1 - θ)) / d) ^ 2 = (1 - θ) ^ 2 / d := by
    field_simp [hd_pos.ne']; ring
  have hbound : -(d / 4) * ‖u‖ ^ 2 - (1 - θ) * ⟪u, v⟫ ≤ (1 - θ) ^ 2 / d * ‖v‖ ^ 2 := by
    nlinarith [h1, h2]
  have hcoeff : (1 - θ) ^ 2 / d + θ / 2 ≤ 7 / 20 := by
    have hrew : (1 - θ) ^ 2 / d + θ / 2 = ((1 - θ) ^ 2 + (θ / 2) * d) / d := by
      field_simp [hd_pos.ne']
    rw [hrew, div_le_iff₀ hd_pos]; dsimp [d]; nlinarith
  have hv_le := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖v‖)
  have hd_eq : -(1 - θ / 2) * ‖u‖ ^ 2 = -(1 / 4 : ℝ) * ‖u‖ ^ 2 - (d / 4) * ‖u‖ ^ 2 := by
    dsimp [d]; ring
  linarith

private lemma integrable_inner_memLp {E Ω : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace Ω] {prob : Measure Ω}
    {f g : Ω → E} (hf : MemLp f 2 prob) (hg : MemLp g 2 prob) :
    Integrable (fun ω ↦ ⟪f ω, g ω⟫) prob := by
  have hsm : AEStronglyMeasurable (fun ω ↦ ⟪f ω, g ω⟫) prob :=
    (continuous_fst.inner continuous_snd).comp_aestronglyMeasurable
      (hf.aestronglyMeasurable.prodMk hg.aestronglyMeasurable)
  exact (hf.norm.integrable_mul hg.norm).mono' hsm (Eventually.of_forall fun ω ↦ by
    simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (f ω) (g ω))

private lemma oneRoundProgress_regime2 {d r N K : ℕ} {Ω Ωs : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ωs] {prob : Measure Ω} [IsProbabilityMeasure prob]
    {μ : Fin N → Measure Ωs} [∀ i, IsProbabilityMeasure (μ i)]
    (hN : 0 < N) (hK : 0 < K) {L σ : ℝ} (hL : 0 < L)
    {F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)}
    (hA1 : HasClientLipschitzGrad L F gradF)
    (hA2 : ∀ i, IsStochasticGradOracle (gradF i) σ (g i) (μ i))
    {P : Ω → Matrix (Fin r) (Fin d) ℝ} (hP : IsRandomSubspaceProjector r d P prob)
    {ηg ηl : ℝ} (hηl : 0 ≤ ηl) (hηt_pos : 0 < effectiveStepSize ηg ηl K)
    (hηt : 4 * L * effectiveStepSize ηg ηl K ≤ 1) (hKLηl : 1 < (K : ℝ) * L * ηl)
    (x : EuclideanSpace ℝ (Fin d)) (cClient : Fin N → EuclideanSpace ℝ (Fin d))
    {cGlob : EuclideanSpace ℝ (Fin d)} (hc : cGlob = (N : ℝ)⁻¹ • ∑ i : Fin N, cClient i)
    {ξ : Fin N → Fin K → Ω → Ωs}
    (hξ_m : ∀ i k, Measurable (ξ i k)) (hξ_map : ∀ i k, prob.map (ξ i k) = μ i)
    (hIndep : iIndepFun (roundFamily P ξ) prob) :
    ∫ ω, globalObjective F (nextX g ηg ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω)) ∂prob ≤
      globalObjective F x -
        (subspaceRatio r d * effectiveStepSize ηg ηl K / 4) * ‖globalGrad gradF x‖ ^ 2 +
        L * effectiveStepSize ηg ηl K ^ 2 / (2 * (N : ℝ) * K) * σ ^ 2 +
        3 / 2 * L ^ 2 * effectiveStepSize ηg ηl K *
          (((N : ℝ) * K)⁻¹ * ∑ i : Fin N, ∑ k : Fin K,
            ∫ ω, ‖localProjIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k.1 -
              xProj (P ω) x‖ ^ 2 ∂prob) := by
  let ηt : ℝ := effectiveStepSize ηg ηl K
  let θ : ℝ := L * ηt
  have hθ4 : 4 * θ ≤ 1 := by dsimp [θ, ηt]; linarith
  have hA1' := hasClientLipschitzGrad_iff.1 hA1
  have hF_lip := hasLipschitzGrad_globalObjective hN hA1
  have hMem := round_memLp_iterates hA1 hA2 hP ηl x cClient cGlob hξ_m hξ_map hIndep
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
  obtain ⟨hΔ_L2, hδ_L2, hpGt_L2, hpδ_L2, hpξ_L2, _, hFx_int, hGt_zero⟩ :=
    round_memLp_prep hN hK hA1 hA2 hP ηg ηl x cClient hc hξ_m hξ_map hIndep
  let xNext : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    nextX g ηg ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω)
  let Δ : Fin N → Fin K → Ω → EuclideanSpace ℝ (Fin r) := fun i k ω ↦
    localProjIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k.1 - xProj (P ω) x
  let drift : Ω → ℝ := fun ω ↦ ((N : ℝ) * K)⁻¹ * ∑ i : Fin N, ∑ k : Fin K, ‖Δ i k ω‖ ^ 2
  let δ : Fin N → Fin K → Ω → EuclideanSpace ℝ (Fin d) := fun i k ω ↦
    gradF i (localFullIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k.1) - gradF i x
  let δBar : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    ((N : ℝ) * K)⁻¹ • ∑ i : Fin N, ∑ k : Fin K, δ i k ω
  let pGt : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    (projMat (P ω)).toEuclideanLin (globalGrad gradF x)
  let pδ : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ (projMat (P ω)).toEuclideanLin (δBar ω)
  let pξ : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    (projMat (P ω)).toEuclideanLin
      (avgLocalNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω))
  have hxNext_sub : ∀ ω, xNext ω - x = -(ηt • (pGt ω + pδ ω + pξ ω)) := fun ω ↦ by
    dsimp only [xNext, ηt, pGt, pδ, pξ, δBar, δ]
    rw [nextX_eq_sub_projMat_avg hN hK gradF g ηg ηl (P ω) x cClient hc,
      avgLocalFullGrad_eq_globalGrad_add hN hK, map_add, map_add]
    abel
  have hpt_bound : ∀ ω, globalObjective F (xNext ω) - globalObjective F x ≤
      -(ηt / 4) * ‖pGt ω‖ ^ 2 + (-ηt * (1 - θ)) * ⟪pGt ω, pξ ω⟫ +
        (L * ηt ^ 2) * ⟪pδ ω, pξ ω⟫ + (L * ηt ^ 2 / 2) * ‖pξ ω‖ ^ 2 +
        (7 / 20 : ℝ) * L ^ 2 * ηt * drift ω := by
    intro ω
    let u : EuclideanSpace ℝ (Fin d) := pGt ω + pδ ω + pξ ω
    have hu_proj : (projMat (P ω)).toEuclideanLin u = u := by
      dsimp only [u, pGt, pδ, pξ]
      rw [map_add, map_add, projMat_projMat (hP.isOrthonormalCols ω),
        projMat_projMat (hP.isOrthonormalCols ω), projMat_projMat (hP.isOrthonormalCols ω)]
    have hboundA : globalObjective F (xNext ω) - globalObjective F x ≤
        -ηt * ⟪pGt ω, u⟫ + (ηt * θ / 2) * ‖u‖ ^ 2 := by
      have hdesc := hF_lip.apply_le_add_inner_add_div_norm_sq x (xNext ω)
      rw [hxNext_sub ω, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
        Real.norm_of_nonneg hηt_pos.le, mul_pow] at hdesc
      have hGu : ⟪globalGrad gradF x, u⟫ = ⟪pGt ω, u⟫ := by
        dsimp only [pGt]
        calc ⟪globalGrad gradF x, u⟫
            = ⟪globalGrad gradF x, (projMat (P ω)).toEuclideanLin u⟫ := by rw [hu_proj]
          _ = ⟪(projMat (P ω)).toEuclideanLin (globalGrad gradF x), u⟫ :=
              (inner_projMat_left _ _ _).symm
      have hLη : L / 2 * (effectiveStepSize ηg ηl K ^ 2 * ‖u‖ ^ 2) =
          ηt * θ / 2 * ‖u‖ ^ 2 := by
        dsimp [θ, ηt]; ring
      rw [show pGt ω + pδ ω + pξ ω = u from rfl, hGu, hLη] at hdesc; linarith
    have hu_exp : -ηt * ⟪pGt ω, u⟫ + (ηt * θ / 2) * ‖u‖ ^ 2 =
        ηt * (-(1 - θ / 2) * ‖pGt ω‖ ^ 2 - (1 - θ) * ⟪pGt ω, pδ ω⟫ + (θ / 2) * ‖pδ ω‖ ^ 2) +
          (-ηt * (1 - θ)) * ⟪pGt ω, pξ ω⟫ + (L * ηt ^ 2) * ⟪pδ ω, pξ ω⟫ +
          (L * ηt ^ 2 / 2) * ‖pξ ω‖ ^ 2 := by
      have hu2 : ‖u‖ ^ 2 = ‖pGt ω‖ ^ 2 + 2 * ⟪pGt ω, pδ ω⟫ + ‖pδ ω‖ ^ 2 +
          2 * ⟪pGt ω, pξ ω⟫ + 2 * ⟪pδ ω, pξ ω⟫ + ‖pξ ω‖ ^ 2 := by
        dsimp only [u]; rw [norm_add_sq_real, norm_add_sq_real, inner_add_left]; ring
      have h1 : ⟪pGt ω, u⟫ = ‖pGt ω‖ ^ 2 + ⟪pGt ω, pδ ω⟫ + ⟪pGt ω, pξ ω⟫ := by
        dsimp only [u]; rw [inner_add_right, inner_add_right, real_inner_self_eq_norm_sq]
      rw [hu2, h1]; dsimp [θ]; ring
    have hpδ_le := norm_projMat_avgGradDiff_sq_le (g := g) hN hK hA1 (hP.isOrthonormalCols ω)
      ηl x cClient cGlob (fun a b ↦ ξ a b ω)
    have habs := mul_le_mul_of_nonneg_left (det_quad_absorb_two hθ4 (pGt ω) (pδ ω)) hηt_pos.le
    have habs_dist : ηt * (-(1 / 4 : ℝ) * ‖pGt ω‖ ^ 2 + (7 / 20 : ℝ) * ‖pδ ω‖ ^ 2) =
        -(ηt / 4) * ‖pGt ω‖ ^ 2 + (7 / 20 : ℝ) * ηt * ‖pδ ω‖ ^ 2 := by ring
    have hpδ_term : (7 / 20 : ℝ) * ηt * ‖pδ ω‖ ^ 2 ≤ (7 / 20 : ℝ) * L ^ 2 * ηt * drift ω := by
      have hmul := mul_le_mul_of_nonneg_left hpδ_le (by positivity : 0 ≤ (7 / 20 : ℝ) * ηt)
      have heq : (7 / 20 : ℝ) * ηt * (L ^ 2 * drift ω) = (7 / 20 : ℝ) * L ^ 2 * ηt * drift ω := by
        ring
      linarith
    rw [habs_dist] at habs
    linarith
  have hpGt_sq_int := hpGt_L2.integrable_norm_pow (by norm_num)
  have hGt_ξ_int := integrable_inner_memLp hpGt_L2 hpξ_L2
  have hδ_ξ_int := integrable_inner_memLp hpδ_L2 hpξ_L2
  have hpξ_sq_int := hpξ_L2.integrable_norm_pow (by norm_num)
  have hdrift_int : Integrable drift prob :=
    (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun k _ ↦
      (hΔ_L2 i k).integrable_norm_pow (by norm_num)).const_mul _
  have hlhs_int : Integrable (fun ω ↦ globalObjective F (xNext ω) - globalObjective F x) prob :=
    hFx_int.sub (integrable_const _)
  have hrhs_int : Integrable (fun ω ↦ -(ηt / 4) * ‖pGt ω‖ ^ 2 + (-ηt * (1 - θ)) * ⟪pGt ω, pξ ω⟫ +
        (L * ηt ^ 2) * ⟪pδ ω, pξ ω⟫ + (L * ηt ^ 2 / 2) * ‖pξ ω‖ ^ 2 +
        (7 / 20 : ℝ) * L ^ 2 * ηt * drift ω) prob :=
    ((((hpGt_sq_int.const_mul (-(ηt / 4))).add
      (hGt_ξ_int.const_mul (-ηt * (1 - θ)))).add
      (hδ_ξ_int.const_mul (L * ηt ^ 2))).add (hpξ_sq_int.const_mul (L * ηt ^ 2 / 2))).add
      (hdrift_int.const_mul ((7 / 20 : ℝ) * L ^ 2 * ηt))
  have hmono := integral_mono hlhs_int hrhs_int hpt_bound
  have hi_lhs : ∫ ω, (globalObjective F (xNext ω) - globalObjective F x) ∂prob =
      ∫ ω, globalObjective F (xNext ω) ∂prob - globalObjective F x := by
    rw [integral_sub hFx_int (integrable_const _), integral_const, probReal_univ, one_smul]
  have hi_rhs : ∫ ω, (-(ηt / 4) * ‖pGt ω‖ ^ 2 + (-ηt * (1 - θ)) * ⟪pGt ω, pξ ω⟫ +
        (L * ηt ^ 2) * ⟪pδ ω, pξ ω⟫ + (L * ηt ^ 2 / 2) * ‖pξ ω‖ ^ 2 +
        (7 / 20 : ℝ) * L ^ 2 * ηt * drift ω) ∂prob =
      -(ηt / 4) * ∫ ω, ‖pGt ω‖ ^ 2 ∂prob + (-ηt * (1 - θ)) * ∫ ω, ⟪pGt ω, pξ ω⟫ ∂prob +
        (L * ηt ^ 2) * ∫ ω, ⟪pδ ω, pξ ω⟫ ∂prob + (L * ηt ^ 2 / 2) * ∫ ω, ‖pξ ω‖ ^ 2 ∂prob +
        (7 / 20 : ℝ) * L ^ 2 * ηt * ∫ ω, drift ω ∂prob := by
    have ha := (hpGt_sq_int.const_mul (-(ηt / 4))).add (hGt_ξ_int.const_mul (-ηt * (1 - θ)))
    have hb := ha.add (hδ_ξ_int.const_mul (L * ηt ^ 2))
    have hc' := hb.add (hpξ_sq_int.const_mul (L * ηt ^ 2 / 2))
    have hi1 := integral_add hc' (hdrift_int.const_mul ((7 / 20 : ℝ) * L ^ 2 * ηt))
    have hi2 := integral_add hb (hpξ_sq_int.const_mul (L * ηt ^ 2 / 2))
    have hi3 := integral_add ha (hδ_ξ_int.const_mul (L * ηt ^ 2))
    have hi4 := integral_add (hpGt_sq_int.const_mul (-(ηt / 4)))
      (hGt_ξ_int.const_mul (-ηt * (1 - θ)))
    dsimp only [Pi.add_apply] at hi1 hi2 hi3 hi4
    rw [hi1, hi2, hi3, hi4, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul]
  rw [hi_lhs, hi_rhs, hGt_zero, mul_zero, add_zero, integral_norm_projMat_sq hP] at hmono
  have hnoise_le := integral_projMat_avgLocalNoise_norm_sq_le hN hK hA1 hA2 hP ηl x cClient cGlob
    hξ_m hξ_map hIndep
  have hdrift_int_eq : ∫ ω, drift ω ∂prob = ((N : ℝ) * K)⁻¹ * ∑ i : Fin N, ∑ k : Fin K,
      ∫ ω, ‖Δ i k ω‖ ^ 2 ∂prob := by
    dsimp only [drift]
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun k _ ↦
      (hΔ_L2 i k).integrable_norm_pow (by norm_num)]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun k _ ↦
      (hΔ_L2 i k).integrable_norm_pow (by norm_num)
  have hdrift_nn : 0 ≤ ∫ ω, drift ω ∂prob := integral_nonneg fun _ ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hcross_le : (L * ηt ^ 2) * ∫ ω, ⟪pδ ω, pξ ω⟫ ∂prob ≤
      (3 / 4 : ℝ) * L ^ 2 * ηt * ∫ ω, drift ω ∂prob := by
    by_cases hK2 : K = 1
    · subst hK2
      have hpδ0 : ∀ ω, pδ ω = 0 := fun ω ↦ by
        dsimp only [pδ, δBar]
        have hs0 : ∑ i : Fin N, ∑ k : Fin 1, δ i k ω = 0 :=
          Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun k _ ↦ by
            have hk0 : k.1 = 0 := Fin.ext_iff.1 (Fin.eq_zero k)
            dsimp only [δ]; rw [hk0, localFullIterates_zero, sub_self]
        rw [hs0, smul_zero, map_zero]
      have hint0 : ∫ ω, ⟪pδ ω, pξ ω⟫ ∂prob = 0 := by simp_rw [hpδ0, inner_zero_left, integral_zero]
      rw [hint0, mul_zero]; exact mul_nonneg (mul_nonneg (by positivity) hηt_pos.le) hdrift_nn
    · have hK_ge2 : 2 ≤ K := by omega
      have hηl_pos : 0 < ηl := by
        by_contra hle
        have h0 : ηl = 0 := le_antisymm (not_lt.1 hle) hηl
        rw [h0, mul_zero] at hKLηl
        linarith
      let δP : Fin N → Fin K → Ω → EuclideanSpace ℝ (Fin r) := fun i k ω ↦ xProj (P ω) (δ i k ω)
      let Z : Fin N → Fin K → Ω → EuclideanSpace ℝ (Fin r) := fun i m ω ↦
        xProj (P ω) (localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i m)
      have hδP_L2 : ∀ i k, MemLp (δP i k) 2 prob := fun i k ↦
        memLp_xProj_apply hP.measurable hP.isOrthonormalCols (hδ_L2 i k)
      have hZ_L2 : ∀ i m, MemLp (Z i m) 2 prob := fun i m ↦
        memLp_xProj_apply hP.measurable hP.isOrthonormalCols (hMem.2.2.2 i m)
      have hcongr_in : (fun ω ↦ ⟪pδ ω, pξ ω⟫) = fun ω ↦
          ((N : ℝ) * K)⁻¹ ^ 2 * ∑ i : Fin N, ∑ k : Fin K, ∑ j : Fin N, ∑ m : Fin K,
            ⟪δP i k ω, Z j m ω⟫ := by
        ext ω
        dsimp only [pδ, pξ, δBar, δP, Z]
        rw [avgLocalNoise_def, map_smul, map_smul, real_inner_smul_left, real_inner_smul_right,
          map_sum, map_sum, sum_inner]
        have h1 : ∀ i : Fin N, ⟪(projMat (P ω)).toEuclideanLin (∑ k : Fin K, δ i k ω),
              ∑ j : Fin N, (projMat (P ω)).toEuclideanLin (∑ m : Fin K, localNoise gradF g ηl
                (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) j m)⟫ =
            ∑ k : Fin K, ∑ j : Fin N, ∑ m : Fin K, ⟪xProj (P ω) (δ i k ω),
              xProj (P ω) (localNoise gradF g ηl (P ω) x cClient cGlob
                (fun a b ↦ ξ a b ω) j m)⟫ := fun i ↦ by
          rw [map_sum, sum_inner]
          refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [inner_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [map_sum, inner_sum]
          exact Finset.sum_congr rfl fun m _ ↦ inner_projMat_projMat (hP.isOrthonormalCols ω) _ _
        rw [Finset.sum_congr rfl fun i _ ↦ h1 i]; ring
      have hint_ikjm : ∀ i j : Fin N, ∀ k m : Fin K,
          Integrable (fun ω ↦ ⟪δP i k ω, Z j m ω⟫) prob := fun i j k m ↦
        integrable_inner_memLp (hδP_L2 i k) (hZ_L2 j m)
      have hdiag_i : ∫ ω, ⟪pδ ω, pξ ω⟫ ∂prob = ((N : ℝ) * K)⁻¹ ^ 2 * ∑ i : Fin N,
          ∑ k : Fin K, ∑ m : Fin K, ∫ ω, ⟪δP i k ω, Z i m ω⟫ ∂prob := by
        rw [hcongr_in, integral_const_mul, integral_finsetSum _ fun i _ ↦
          integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun j _ ↦
            integrable_finsetSum _ fun m _ ↦ hint_ikjm i j k m]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun j _ ↦
          integrable_finsetSum _ fun m _ ↦ hint_ikjm i j k m]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun m _ ↦ hint_ikjm i j k m,
          Finset.sum_eq_single i]
        · exact integral_finsetSum _ fun m _ ↦ hint_ikjm i i k m
        · intro j _ hji
          rw [integral_finsetSum _ fun m _ ↦ hint_ikjm i j k m]
          exact Finset.sum_eq_zero fun m _ ↦
            integral_xProj_delta_inner_xProj_localNoise_eq_zero hA1 hA2 hP ηl x cClient cGlob
              hξ_m hξ_map hIndep i j k m (Or.inl hji.symm)
        · intro h; exact absurd (Finset.mem_univ i) h
      have hreg2_i : ∀ i : Fin N,
          ∑ k : Fin K, ∑ m : Fin K, ∫ ω, ⟪δP i k ω, Z i m ω⟫ ∂prob ≤
            3 * (K : ℝ) * L ^ 2 * ∑ k : Fin K, ∫ ω, ‖Δ i k ω‖ ^ 2 ∂prob := fun i ↦
        regime2_clientwise_cross_bound hK_ge2 hL hηl_pos hKLηl (hZ_L2 i) (hδP_L2 i) (hΔ_L2 i)
          (fun m n hmn ↦ integral_xProj_localNoise_inner_eq_zero hA1 hA2 hP ηl x cClient cGlob
            hξ_m hξ_map hIndep i i m n fun h ↦ hmn (Prod.ext_iff.1 h).2)
          (fun k ω ↦ by
            calc ‖δP i k ω‖ ≤ ‖δ i k ω‖ := norm_xProj_le (hP.isOrthonormalCols ω) _
              _ ≤ L * ‖localFullIterates g ηl (P ω) x cClient cGlob
                    (fun a b ↦ ξ a b ω) i k.1 - x‖ := (hA1' i).lipschitz _ _
              _ = L * ‖Δ i k ω‖ := by rw [norm_localFullIterates_sub g ηl (hP.isOrthonormalCols ω)])
          (fun k m hkm ↦ integral_xProj_delta_inner_xProj_localNoise_eq_zero hA1 hA2 hP ηl x
            cClient cGlob hξ_m hξ_map hIndep i i k m (Or.inr hkm))
          (fun k m hmk ↦ integral_delta_inner_xProj_localNoise_eq hA1 hA2 hP ηl x cClient
            cGlob hξ_m hξ_map hIndep i k m hmk)
      have hsum_i : (L * ηt ^ 2) * ∫ ω, ⟪pδ ω, pξ ω⟫ ∂prob ≤
          ((L * ηt ^ 2) * ((N : ℝ) * K)⁻¹ ^ 2 * (3 * (K : ℝ) * L ^ 2)) *
            ∑ i : Fin N, ∑ k : Fin K, ∫ ω, ‖Δ i k ω‖ ^ 2 ∂prob := by
        rw [hdiag_i]
        have h1 : ∑ i : Fin N, ∑ k : Fin K, ∑ m : Fin K, ∫ ω, ⟪δP i k ω, Z i m ω⟫ ∂prob ≤
            (3 * (K : ℝ) * L ^ 2) * ∑ i : Fin N, ∑ k : Fin K, ∫ ω, ‖Δ i k ω‖ ^ 2 ∂prob := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ hreg2_i i
        have h2 := mul_le_mul_of_nonneg_left h1
          (by positivity : 0 ≤ (L * ηt ^ 2) * ((N : ℝ) * K)⁻¹ ^ 2)
        linarith
      have hcoeff_id : (L * ηt ^ 2) * ((N : ℝ) * K)⁻¹ ^ 2 * (3 * (K : ℝ) * L ^ 2) =
          (3 * (L * ηt) * (N : ℝ)⁻¹ * L ^ 2 * ηt) * ((N : ℝ) * K)⁻¹ := by
        field_simp [hN_ne, hK_ne]
      have hcoeff_le : 3 * (L * ηt) * (N : ℝ)⁻¹ ≤ 3 / 4 := by
        have hinvN : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.2 hN)
        calc 3 * (L * ηt) * (N : ℝ)⁻¹ ≤ 3 * (1 / 4 : ℝ) * 1 := by gcongr; linarith
          _ = 3 / 4 := by norm_num
      have hmul_c := mul_le_mul_of_nonneg_right hcoeff_le
        (mul_nonneg (mul_nonneg (sq_nonneg L) hηt_pos.le) hdrift_nn)
      rw [hcoeff_id, mul_assoc _ ((N : ℝ) * K)⁻¹, mul_assoc (3 * (L * ηt) * (N : ℝ)⁻¹),
        mul_assoc (3 * (L * ηt) * (N : ℝ)⁻¹), ← hdrift_int_eq] at hsum_i
      linarith
  have hterm_noise : (L * ηt ^ 2 / 2) * ∫ ω, ‖pξ ω‖ ^ 2 ∂prob ≤
      L * ηt ^ 2 / (2 * (N : ℝ) * K) * σ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hnoise_le (by positivity : 0 ≤ L * ηt ^ 2 / 2)
    have h2 : L * ηt ^ 2 / 2 * (σ ^ 2 / ((N : ℝ) * K)) =
        L * ηt ^ 2 / (2 * (N : ℝ) * K) * σ ^ 2 := by
      ring
    linarith
  have hcomb_coeff : (7 / 20 : ℝ) * L ^ 2 * ηt * ∫ ω, drift ω ∂prob +
      (3 / 4 : ℝ) * L ^ 2 * ηt * ∫ ω, drift ω ∂prob ≤ 3 / 2 * L ^ 2 * ηt * ∫ ω, drift ω ∂prob := by
    have : ((7 / 20 : ℝ) + 3 / 4) ≤ 3 / 2 := by norm_num
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg L) hηt_pos.le) hdrift_nn]
  have hdrop_eq :
      -(effectiveStepSize ηg ηl K / 4) * (subspaceRatio r d * ‖globalGrad gradF x‖ ^ 2) =
        -(subspaceRatio r d * effectiveStepSize ηg ηl K / 4 * ‖globalGrad gradF x‖ ^ 2) := by
    ring
  rw [hdrop_eq, hdrift_int_eq] at hmono
  rw [hdrift_int_eq] at hcross_le hcomb_coeff
  dsimp [ηt, Δ] at hmono hterm_noise hcross_le hcomb_coeff
  linarith

/-- One-Round Progress (`lemma:one_round_progress`, `theory.tex:279-299`): under Assumptions A1--A3
and `4 * L * effectiveStepSize ηg ηl K ≤ 1`,
`E[F(x^{t+1})] ≤ F(x^t) - (ρ * η̃ / 4) ‖∇F(x^t)‖^2 + (L * η̃^2 / (2 N K)) σ^2 +
(3 / 2) L^2 η̃ E_drift^t`. -/
theorem oneRoundProgress
    {d r N K : ℕ} {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    {prob : Measure Ω} [IsProbabilityMeasure prob]
    {μ : Fin N → Measure Ωs} [∀ i, IsProbabilityMeasure (μ i)]
    (hN : 0 < N) (hK : 0 < K) {L σ : ℝ}
    {F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)}
    (hA1 : HasClientLipschitzGrad L F gradF)
    (hA2 : ∀ i, IsStochasticGradOracle (gradF i) σ (g i) (μ i))
    {P : Ω → Matrix (Fin r) (Fin d) ℝ} (hP : IsRandomSubspaceProjector r d P prob)
    {ηg ηl : ℝ} (hηg : 0 ≤ ηg) (hηl : 0 ≤ ηl)
    (hηt : 4 * L * effectiveStepSize ηg ηl K ≤ 1)
    (x : EuclideanSpace ℝ (Fin d)) (cClient : Fin N → EuclideanSpace ℝ (Fin d))
    {cGlob : EuclideanSpace ℝ (Fin d)} (hc : cGlob = (N : ℝ)⁻¹ • ∑ i : Fin N, cClient i)
    {ξ : Fin N → Fin K → Ω → Ωs}
    (hξ_m : ∀ i k, Measurable (ξ i k)) (hξ_map : ∀ i k, prob.map (ξ i k) = μ i)
    (hIndep : iIndepFun (roundFamily P ξ) prob) :
    ∫ ω, globalObjective F (nextX g ηg ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω)) ∂prob ≤
      globalObjective F x -
        (subspaceRatio r d * effectiveStepSize ηg ηl K / 4) * ‖globalGrad gradF x‖ ^ 2 +
        L * effectiveStepSize ηg ηl K ^ 2 / (2 * (N : ℝ) * K) * σ ^ 2 +
        3 / 2 * L ^ 2 * effectiveStepSize ηg ηl K *
          (((N : ℝ) * K)⁻¹ * ∑ i : Fin N, ∑ k : Fin K,
            ∫ ω, ‖localProjIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k.1 -
              xProj (P ω) x‖ ^ 2 ∂prob) := by
  have hL_nn : 0 ≤ L := ((hasClientLipschitzGrad_iff.1 hA1) ⟨0, hN⟩).nonneg
  have hηt_nn : 0 ≤ effectiveStepSize ηg ηl K := by rw [effectiveStepSize_def]; positivity
  rcases hηt_nn.eq_or_lt with hη0 | hη_pos
  · exact oneRoundProgress_of_eta_zero hN hK P ηg ηl hη0.symm x cClient hc ξ
  · rcases hL_nn.eq_or_lt with rfl | hL_pos
    · exact oneRoundProgress_of_L_zero hN hK hA1 hA2 hP hηg hηl x cClient hc hξ_m hξ_map hIndep
    · by_cases hKL : (K : ℝ) * L * ηl ≤ 1
      · exact oneRoundProgress_regime1 hN hK hL_pos hA1 hA2 hP hηl hη_pos hηt hKL x cClient hc
          hξ_m hξ_map hIndep
      · exact oneRoundProgress_regime2 hN hK hL_pos hA1 hA2 hP hηl hη_pos hηt (not_le.1 hKL) x
          cClient hc hξ_m hξ_map hIndep

/-- Inverse-stepsize wrapper for `oneRoundProgress` assuming `0 < L` and
`effectiveStepSize ηg ηl K ≤ (4 * L)⁻¹`. -/
theorem oneRoundProgress_of_inv
    {d r N K : ℕ} {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    {prob : Measure Ω} [IsProbabilityMeasure prob]
    {μ : Fin N → Measure Ωs} [∀ i, IsProbabilityMeasure (μ i)]
    (hN : 0 < N) (hK : 0 < K) {L σ : ℝ} (hL : 0 < L)
    {F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)}
    (hA1 : HasClientLipschitzGrad L F gradF)
    (hA2 : ∀ i, IsStochasticGradOracle (gradF i) σ (g i) (μ i))
    {P : Ω → Matrix (Fin r) (Fin d) ℝ} (hP : IsRandomSubspaceProjector r d P prob)
    {ηg ηl : ℝ} (hηg : 0 ≤ ηg) (hηl : 0 ≤ ηl)
    (hηt : effectiveStepSize ηg ηl K ≤ (4 * L)⁻¹)
    (x : EuclideanSpace ℝ (Fin d)) (cClient : Fin N → EuclideanSpace ℝ (Fin d))
    {cGlob : EuclideanSpace ℝ (Fin d)} (hc : cGlob = (N : ℝ)⁻¹ • ∑ i : Fin N, cClient i)
    {ξ : Fin N → Fin K → Ω → Ωs}
    (hξ_m : ∀ i k, Measurable (ξ i k)) (hξ_map : ∀ i k, prob.map (ξ i k) = μ i)
    (hIndep : iIndepFun (roundFamily P ξ) prob) :
    ∫ ω, globalObjective F (nextX g ηg ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω)) ∂prob ≤
      globalObjective F x -
        (subspaceRatio r d * effectiveStepSize ηg ηl K / 4) * ‖globalGrad gradF x‖ ^ 2 +
        L * effectiveStepSize ηg ηl K ^ 2 / (2 * (N : ℝ) * K) * σ ^ 2 +
        3 / 2 * L ^ 2 * effectiveStepSize ηg ηl K *
          (((N : ℝ) * K)⁻¹ * ∑ i : Fin N, ∑ k : Fin K,
            ∫ ω, ‖localProjIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k.1 -
              xProj (P ω) x‖ ^ 2 ∂prob) := by
  have hηt' : 4 * L * effectiveStepSize ηg ηl K ≤ 1 := by
    calc 4 * L * effectiveStepSize ηg ηl K ≤ 4 * L * (4 * L)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ (by positivity)
  exact oneRoundProgress hN hK hA1 hA2 hP hηg hηl hηt' x cClient hc hξ_m hξ_map hIndep

end MainTheorem

end Papers.arxiv_2604_25467

end
