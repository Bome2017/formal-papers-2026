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
public import Papers.arxiv_2604_25467.OneRoundProgressRegime2

/-!
# Regime 1 (`K L η_l ≤ 1`) Proof of Lemma 3 (`lemma:one_round_progress`)

Executes the small-local-stepsize (`K * L * η_l ≤ 1`) branch of Lemma 3 using the convex
combination `(1 - L η̃) BoundA + (L η̃) BoundB` via `shifted_baillon_haddad` to cancel
`⟪𝒫 δ̄, 𝒫 ξ̄⟫` and completing the square against future noise variance.

## Main declarations

* `oneRoundProgress_regime1`: Lemma 3 in the regime `0 < L`, `0 < η̃`, `4 * L * η̃ ≤ 1`, and
  `K * L * η_l ≤ 1`.

## Source correspondence

* `theory.tex` (`sec:theory`): Lemma `\label{lemma:one_round_progress}` (`L279--L664`),
  replacing the invalid orthogonality step `E⟪𝒫_t ḡ_t, 𝒫_t ξ̄_t⟫ = 0` (`theory.tex:529-542`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2604_25467

section Regime1

private lemma sum_sq_range_le_cube_div_three (r : ℕ) :
    ∑ s ∈ Finset.range r, (s : ℝ) ^ 2 ≤ (r : ℝ) ^ 3 / 3 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    linarith [Nat.cast_nonneg (α := ℝ) r]

private lemma sum_mul_sq_le_scalar {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    (∑ i ∈ s, a i * b i) ^ 2 ≤ (∑ i ∈ s, a i ^ 2) * ∑ i ∈ s, b i ^ 2 := by
  let A : ℝ := ∑ i ∈ s, a i ^ 2
  let B : ℝ := ∑ i ∈ s, b i ^ 2
  let C : ℝ := ∑ i ∈ s, a i * b i
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases hA_nn.eq_or_lt with hA0 | hApos
  · have ha0 : ∀ i ∈ s, a i ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 hA0.symm
    have hC0 : C = 0 := Finset.sum_eq_zero fun i hi ↦ by
      rw [sq_eq_zero_iff.1 (ha0 i hi), zero_mul]
    rw [show ∑ i ∈ s, a i * b i = C from rfl, hC0, zero_pow two_ne_zero]
    exact mul_nonneg hA_nn (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · have hquad : 0 ≤ ∑ i ∈ s, ((C / A) * a i - b i) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexp : ∑ i ∈ s, ((C / A) * a i - b i) ^ 2 =
        (C / A) ^ 2 * A - 2 * (C / A) * C + B := by
      have h1 : ∀ i ∈ s, ((C / A) * a i - b i) ^ 2 =
          (C / A) ^ 2 * a i ^ 2 - 2 * (C / A) * (a i * b i) + b i ^ 2 := fun i _ ↦ by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hexp] at hquad
    have hdiv : 0 ≤ B - C ^ 2 / A := by
      have : (C / A) ^ 2 * A - 2 * (C / A) * C + B = B - C ^ 2 / A := by
        field_simp [hApos.ne']; ring
      linarith
    have hmul := mul_le_mul_of_nonneg_right (sub_nonneg.1 hdiv) hApos.le
    rw [div_mul_cancel₀ _ hApos.ne', mul_comm B A] at hmul
    exact hmul

private lemma det_quad_absorb_three {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {θ L drift : ℝ} (hθ0 : 0 ≤ θ) (hθ4 : 4 * θ ≤ 1) (hL : 0 < L) (u v w : E)
    (hv : ‖v‖ ^ 2 ≤ L ^ 2 * drift) (hw : ‖w‖ ^ 2 ≤ drift) :
    -(1 - θ / 2) * ‖u‖ ^ 2 - ⟪u, v⟫ - (θ / 2) * ‖v‖ ^ 2 + (L * θ) * ⟪u, w⟫ + (L * θ) * ⟪v, w⟫ ≤
      -(1 / 4 : ℝ) * ‖u‖ ^ 2 + (7 / 20 : ℝ) * L ^ 2 * drift := by
  let d : ℝ := 3 - 2 * θ
  have hd : 5 / 2 ≤ d := by dsimp [d]; linarith
  have hd_pos : 0 < d := by linarith
  let z : E := (L * θ) • w - v
  have hsq : 0 ≤ (d / 4) * ‖u - (2 / d) • z‖ ^ 2 := by positivity
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hsq
  have h1 : (d / 4) * (2 * ((2 / d) * ⟪u, z⟫)) = ⟪u, z⟫ := by field_simp [hd_pos.ne']; norm_num
  have h2 : (d / 4) * (2 / d) ^ 2 = d⁻¹ := by field_simp [hd_pos.ne']; ring
  have hbound : -(d / 4) * ‖u‖ ^ 2 + ⟪u, z⟫ ≤ d⁻¹ * ‖z‖ ^ 2 := by nlinarith [h1, h2]
  have huz : ⟪u, z⟫ = (L * θ) * ⟪u, w⟫ - ⟪u, v⟫ := by
    dsimp [z]; rw [inner_sub_right, real_inner_smul_right]
  have hz2 : ‖z‖ ^ 2 = L ^ 2 * θ ^ 2 * ‖w‖ ^ 2 - 2 * (L * θ) * ⟪v, w⟫ + ‖v‖ ^ 2 := by
    dsimp [z]
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (mul_nonneg hL.le hθ0),
      real_inner_smul_left, real_inner_comm v w]
    ring
  have hcross : ⟪v, L • w⟫ ≤ L ^ 2 * drift := by
    have hnn : 0 ≤ ‖v - L • w‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hL.le] at hnn
    have hLw2 : ‖L • w‖ ^ 2 = L ^ 2 * ‖w‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg hL.le, mul_pow]
    linarith [mul_le_mul_of_nonneg_left hw (sq_nonneg L)]
  have hc1 : 0 ≤ d⁻¹ - θ / 2 := by
    have : θ / 2 * d ≤ 1 := by dsimp [d]; nlinarith
    rw [sub_nonneg, inv_eq_one_div, le_div_iff₀ hd_pos]; exact this
  have hc2 : 0 ≤ θ ^ 2 / d := by positivity
  have hc3 : 0 ≤ θ * (1 - 2 / d) :=
    mul_nonneg hθ0 (sub_nonneg.2 ((div_le_one hd_pos).2 (by linarith)))
  have hv_le := mul_le_mul_of_nonneg_left hv hc1
  have hw_le := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (sq_nonneg L)) hc2
  have hvw_le := mul_le_mul_of_nonneg_left hcross hc3
  have hcoeff : (d⁻¹ - θ / 2) + θ ^ 2 / d + θ * (1 - 2 / d) ≤ 7 / 20 := by
    have heq : (d⁻¹ - θ / 2) + θ ^ 2 / d + θ * (1 - 2 / d) =
        (2 * (1 + θ - θ ^ 2) - θ * d) / (2 * d) := by field_simp [hd_pos.ne']; ring
    rw [heq, div_le_iff₀ (by positivity)]; dsimp [d]; nlinarith
  have hd_eq : -(1 - θ / 2) * ‖u‖ ^ 2 = -(1 / 4 : ℝ) * ‖u‖ ^ 2 - (d / 4) * ‖u‖ ^ 2 := by
    dsimp [d]; ring
  have hcombine : d⁻¹ * ‖z‖ ^ 2 - (θ / 2) * ‖v‖ ^ 2 + (L * θ) * ⟪v, w⟫ =
      (d⁻¹ - θ / 2) * ‖v‖ ^ 2 + (θ ^ 2 / d) * (L ^ 2 * ‖w‖ ^ 2) +
        (θ * (1 - 2 / d)) * ⟪v, L • w⟫ := by
    rw [hz2, real_inner_smul_right]; field_simp [hd_pos.ne']; ring
  have hdrift_nn : 0 ≤ L ^ 2 * drift := le_trans (sq_nonneg ‖v‖) hv
  have htot := mul_le_mul_of_nonneg_right hcoeff hdrift_nn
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

private lemma regime1_cross_bound {d r N K : ℕ} {Ω Ωs : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ωs] {prob : Measure Ω} [IsProbabilityMeasure prob]
    {μ : Fin N → Measure Ωs} [∀ i, IsProbabilityMeasure (μ i)]
    (hN : 0 < N) (hK : 0 < K) {L σ : ℝ} (hL : 0 < L)
    {F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)}
    (hA1 : HasClientLipschitzGrad L F gradF)
    (hA2 : ∀ i, IsStochasticGradOracle (gradF i) σ (g i) (μ i))
    {P : Ω → Matrix (Fin r) (Fin d) ℝ} (hP : IsRandomSubspaceProjector r d P prob)
    {ηg ηl : ℝ} (hηl : 0 ≤ ηl) (hηt_nn : 0 ≤ effectiveStepSize ηg ηl K)
    (hηt : 4 * L * effectiveStepSize ηg ηl K ≤ 1) (hKLηl : (K : ℝ) * L * ηl ≤ 1)
    (x : EuclideanSpace ℝ (Fin d)) (cClient : Fin N → EuclideanSpace ℝ (Fin d))
    (cGlob : EuclideanSpace ℝ (Fin d)) {ξ : Fin N → Fin K → Ω → Ωs}
    (hξ_m : ∀ i k, Measurable (ξ i k)) (hξ_map : ∀ i k, prob.map (ξ i k) = μ i)
    (hIndep : iIndepFun (roundFamily P ξ) prob) :
    (L * effectiveStepSize ηg ηl K) ^ 2 *
        ∫ ω, ⟪(projMat (P ω)).toEuclideanLin
            (avgLocalNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω)),
          ((N : ℝ) * K)⁻¹ • ∑ i : Fin N, ∑ k : Fin K,
            (P ω)ᵀ.toEuclideanLin (localProjIterates g ηl (P ω) x cClient cGlob
              (fun a b ↦ ξ a b ω) i k.1 - xProj (P ω) x)⟫ ∂prob ≤
      (1 / 48 : ℝ) * L ^ 2 * effectiveStepSize ηg ηl K *
        (((N : ℝ) * K)⁻¹ * ∑ i : Fin N, ∑ k : Fin K,
          ∫ ω, ‖localProjIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k.1 -
            xProj (P ω) x‖ ^ 2 ∂prob) := by
  let ηt : ℝ := effectiveStepSize ηg ηl K
  let θ : ℝ := L * ηt
  have hA1' := hasClientLipschitzGrad_iff.1 hA1
  have hMem := round_memLp_iterates hA1 hA2 hP ηl x cClient cGlob hξ_m hξ_map hIndep
  let Δ : Fin N → Fin K → Ω → EuclideanSpace ℝ (Fin r) := fun i k ω ↦
    localProjIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k.1 - xProj (P ω) x
  let Z : Fin N → Fin K → Ω → EuclideanSpace ℝ (Fin r) := fun i k ω ↦
    xProj (P ω) (localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k)
  let δP : Fin N → Fin K → Ω → EuclideanSpace ℝ (Fin r) := fun i t ω ↦
    xProj (P ω) (gradF i (localFullIterates g ηl (P ω) x cClient cGlob
      (fun a b ↦ ξ a b ω) i t.1) - gradF i x)
  have hΔ_L2 : ∀ i k, MemLp (Δ i k) 2 prob := fun i k ↦
    (hMem.1 i k.1).sub (memLp_xProj_apply hP.measurable hP.isOrthonormalCols (memLp_const x))
  have hZ_L2 : ∀ i k, MemLp (Z i k) 2 prob := fun i k ↦
    memLp_xProj_apply hP.measurable hP.isOrthonormalCols (hMem.2.2.2 i k)
  have hδP_L2 : ∀ i t, MemLp (δP i t) 2 prob := fun i t ↦ by
    have hfun : (fun ω ↦ gradF i (localFullIterates g ηl (P ω) x cClient cGlob
        (fun a b ↦ ξ a b ω) i t.1) - gradF i x) =
        fun ω ↦ (localGrad g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i t -
          localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i t) - gradF i x := by
      funext ω; rw [localNoise_def]; abel
    have hL2 : MemLp (fun ω ↦ gradF i (localFullIterates g ηl (P ω) x cClient cGlob
        (fun a b ↦ ξ a b ω) i t.1) - gradF i x) 2 prob := by
      rw [hfun]; exact ((hMem.2.2.1 i t).sub (hMem.2.2.2 i t)).sub (memLp_const _)
    exact memLp_xProj_apply hP.measurable hP.isOrthonormalCols hL2
  have hcongr_in :
      (fun ω ↦ ⟪(projMat (P ω)).toEuclideanLin
          (avgLocalNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω)),
        ((N : ℝ) * K)⁻¹ • ∑ i : Fin N, ∑ k : Fin K, (P ω)ᵀ.toEuclideanLin (Δ i k ω)⟫) =
      fun ω ↦ ((N : ℝ) * K)⁻¹ ^ 2 *
        ∑ p : Fin N × Fin K, ∑ q : Fin N × Fin K, ⟪Z p.1 p.2 ω, Δ q.1 q.2 ω⟫ := by
    ext ω
    have hsum_noise : ∑ i : Fin N, ∑ k : Fin K, localNoise gradF g ηl (P ω) x cClient cGlob
        (fun a b ↦ ξ a b ω) i k = ∑ p : Fin N × Fin K,
        localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) p.1 p.2 :=
      (Fintype.sum_prod_type fun p : Fin N × Fin K ↦
        localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) p.1 p.2).symm
    have hsum_delta : ∑ i : Fin N, ∑ k : Fin K, (P ω)ᵀ.toEuclideanLin (Δ i k ω) =
        ∑ q : Fin N × Fin K, (P ω)ᵀ.toEuclideanLin (Δ q.1 q.2 ω) :=
      (Fintype.sum_prod_type fun q : Fin N × Fin K ↦
        (P ω)ᵀ.toEuclideanLin (Δ q.1 q.2 ω)).symm
    rw [avgLocalNoise_def, hsum_noise, hsum_delta, map_smul, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, map_sum, sum_inner]
    have h1 : ∀ p : Fin N × Fin K, ⟪(projMat (P ω)).toEuclideanLin (localNoise gradF g ηl (P ω)
          x cClient cGlob (fun a b ↦ ξ a b ω) p.1 p.2),
          ∑ q : Fin N × Fin K, (P ω)ᵀ.toEuclideanLin (Δ q.1 q.2 ω)⟫ =
        ∑ q : Fin N × Fin K, ⟪Z p.1 p.2 ω, Δ q.1 q.2 ω⟫ := fun p ↦ by
      rw [inner_sum]
      exact Finset.sum_congr rfl fun q _ ↦ inner_projMat_transpose (hP.isOrthonormalCols ω) _ _
    rw [Finset.sum_congr rfl fun p _ ↦ h1 p]; ring
  have hint_pq : ∀ p q : Fin N × Fin K,
      Integrable (fun ω ↦ ⟪Z p.1 p.2 ω, Δ q.1 q.2 ω⟫) prob := fun p q ↦
    integrable_inner_memLp (hZ_L2 p.1 p.2) (hΔ_L2 q.1 q.2)
  have hint_eq :
      ∫ ω, ⟪(projMat (P ω)).toEuclideanLin
          (avgLocalNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω)),
        ((N : ℝ) * K)⁻¹ • ∑ i : Fin N, ∑ k : Fin K, (P ω)ᵀ.toEuclideanLin (Δ i k ω)⟫ ∂prob =
      ((N : ℝ) * K)⁻¹ ^ 2 * ∑ i : Fin N, ∑ k : Fin K,
        ∑ m ∈ Finset.univ.filter (fun m : Fin K ↦ k.1 < m.1),
          ∫ ω, ⟪Δ i m ω, Z i k ω⟫ ∂prob := by
    rw [hcongr_in, integral_const_mul, integral_finsetSum _ fun p _ ↦
      integrable_finsetSum _ fun q _ ↦ hint_pq p q]
    congr 1; rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum _ fun q _ ↦ hint_pq (i, k) q, Fintype.sum_prod_type,
      Finset.sum_eq_single i]
    · rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin K))
          (fun m : Fin K ↦ k.1 < m.1)]
      have hzero_p : ∑ m ∈ Finset.univ.filter (fun m : Fin K ↦ ¬ k.1 < m.1),
          ∫ ω, ⟪Z i k ω, Δ i m ω⟫ ∂prob = 0 := Finset.sum_eq_zero fun m hm ↦ by
        rw [show (fun ω ↦ ⟪Z i k ω, Δ i m ω⟫) = fun ω ↦ ⟪Δ i m ω, Z i k ω⟫ from
          funext fun _ ↦ real_inner_comm _ _]
        exact integral_delta_inner_xProj_localNoise_eq_zero hA1 hA2 hP ηl x cClient cGlob
          hξ_m hξ_map hIndep i i m k (Or.inr (not_lt.1 (Finset.mem_filter.1 hm).2))
      rw [hzero_p, add_zero]
      exact Finset.sum_congr rfl fun m _ ↦ by
        rw [show (fun ω ↦ ⟪Z i k ω, Δ i m ω⟫) = fun ω ↦ ⟪Δ i m ω, Z i k ω⟫ from
          funext fun _ ↦ real_inner_comm _ _]
    · intro j _ hji
      exact Finset.sum_eq_zero fun m _ ↦ by
        rw [show (fun ω ↦ ⟪Z i k ω, Δ j m ω⟫) = fun ω ↦ ⟪Δ j m ω, Z i k ω⟫ from
          funext fun _ ↦ real_inner_comm _ _]
        exact integral_delta_inner_xProj_localNoise_eq_zero hA1 hA2 hP ηl x cClient cGlob
          hξ_m hξ_map hIndep j i m k (Or.inl hji)
    · intro h; exact absurd (Finset.mem_univ i) h
  have hclient_le : ∀ i : Fin N,
      ∑ k : Fin K, ∑ m ∈ Finset.univ.filter (fun m : Fin K ↦ k.1 < m.1),
          ∫ ω, ⟪Δ i m ω, Z i k ω⟫ ∂prob ≤
        ηl * ((K : ℝ) ^ 2 / 12) * L ^ 2 * ∑ t : Fin K, ∫ ω, ‖Δ i t ω‖ ^ 2 ∂prob := by
    intro i
    let v : Fin K → ℝ := fun k ↦ ∫ ω, ‖Z i k ω‖ ^ 2 ∂prob
    let W : Fin K → Fin K → ℝ := fun t k ↦
      if v k = 0 then 0 else (∫ ω, ⟪δP i t ω, Z i k ω⟫ ∂prob) / Real.sqrt (v k)
    have hv_nn : ∀ k, 0 ≤ v k := fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have hW_inner : ∀ t k : Fin K,
        ∫ ω, ⟪δP i t ω, Z i k ω⟫ ∂prob = Real.sqrt (v k) * W t k := fun t k ↦ by
      by_cases hvk : v k = 0
      · simp [W, hvk,
          integral_inner_eq_zero_of_integral_norm_sq_eq_zero (hδP_L2 i t) (hZ_L2 i k) hvk]
      · have hs_ne := (Real.sqrt_pos.2 (lt_of_le_of_ne (hv_nn k) (Ne.symm hvk))).ne'
        simp only [W, hvk, ↓reduceIte]; field_simp [hs_ne]
    have hcard_eq : ∀ t : Fin K,
        (Finset.univ.filter (fun m : Fin K ↦ t.1 < m.1)).card = K - 1 - t.1 := fun t ↦ by
      have hbij : (Finset.univ.filter (fun m : Fin K ↦ t.1 < m.1)).card =
          (Finset.range (K - 1 - t.1)).card :=
        Finset.card_bij (fun m _ ↦ m.1 - t.1 - 1)
          (fun m hm ↦
            Finset.mem_range.2 (by have := (Finset.mem_filter.1 hm).2; have := m.2; omega))
          (fun m1 hm1 m2 hm2 h ↦ Fin.ext (by
            have := (Finset.mem_filter.1 hm1).2; have := (Finset.mem_filter.1 hm2).2; omega))
          (fun s hs ↦ ⟨⟨t.1 + 1 + s, by have := Finset.mem_range.1 hs; omega⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp only; omega⟩, by dsimp only; omega⟩)
      rw [hbij, Finset.card_range]
    have hrewrite_k : ∀ k : Fin K,
        ∑ m ∈ Finset.univ.filter (fun m : Fin K ↦ k.1 < m.1), ∫ ω, ⟪Δ i m ω, Z i k ω⟫ ∂prob =
          -ηl * (((K - 1 - k.1 : ℕ) : ℝ) * v k + Real.sqrt (v k) *
            ∑ t ∈ Finset.univ.filter (fun t : Fin K ↦ k.1 < t.1),
              ((K - 1 - t.1 : ℕ) : ℝ) * W t k) := fun k ↦ by
      have hsub : ∑ m ∈ Finset.univ.filter (fun m : Fin K ↦ k.1 < m.1),
            ∫ ω, ⟪Δ i m ω, Z i k ω⟫ ∂prob =
          ∑ m ∈ Finset.univ.filter (fun m : Fin K ↦ k.1 < m.1),
            -ηl * (v k + ∑ t ∈ Finset.univ.filter (fun t : Fin K ↦ k.1 < t.1 ∧ t.1 < m.1),
              Real.sqrt (v k) * W t k) := Finset.sum_congr rfl fun m hm ↦ by
        rw [integral_delta_inner_xProj_localNoise_eq hA1 hA2 hP ηl x cClient cGlob
          hξ_m hξ_map hIndep i m k (Finset.mem_filter.1 hm).2]
        congr 2; exact Finset.sum_congr rfl fun t _ ↦ hW_inner t k
      rw [hsub, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        hcard_eq k]
      congr 1; congr 1
      have hswap_t :
          (∑ m ∈ Finset.univ.filter (fun m : Fin K ↦ k.1 < m.1),
              ∑ t ∈ Finset.univ.filter (fun t : Fin K ↦ k.1 < t.1 ∧ t.1 < m.1),
                Real.sqrt (v k) * W t k) =
            ∑ t ∈ Finset.univ.filter (fun t : Fin K ↦ k.1 < t.1),
              ∑ m ∈ Finset.univ.filter (fun m : Fin K ↦ t.1 < m.1),
                Real.sqrt (v k) * W t k := by
        have hlhs_f :
            (∑ m ∈ Finset.univ.filter (fun m : Fin K ↦ k.1 < m.1),
                ∑ t ∈ Finset.univ.filter (fun t : Fin K ↦ k.1 < t.1 ∧ t.1 < m.1),
                  Real.sqrt (v k) * W t k) =
              ∑ m : Fin K, ∑ t : Fin K,
                if k.1 < t.1 ∧ t.1 < m.1 then Real.sqrt (v k) * W t k else 0 := by
          simp_rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          by_cases hm : k.1 < m.1
          · simp only [hm, ↓reduceIte]
          · simp only [hm, ↓reduceIte]; symm
            exact Finset.sum_eq_zero fun t _ ↦ by
              simp only [ite_eq_right_iff, and_imp]
              exact fun h1 h2 ↦ absurd (lt_trans h1 h2) hm
        have hrhs_f :
            (∑ t ∈ Finset.univ.filter (fun t : Fin K ↦ k.1 < t.1),
                ∑ m ∈ Finset.univ.filter (fun m : Fin K ↦ t.1 < m.1),
                  Real.sqrt (v k) * W t k) =
              ∑ t : Fin K, ∑ m : Fin K,
                if k.1 < t.1 ∧ t.1 < m.1 then Real.sqrt (v k) * W t k else 0 := by
          simp_rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          by_cases ht : k.1 < t.1
          · simp [ht]
          · simp [ht]
        rw [hlhs_f, hrhs_f, Finset.sum_comm]
      rw [hswap_t, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Finset.sum_const, nsmul_eq_mul, hcard_eq t]; ring
    have hk_le : ∀ k : Fin K,
        -ηl * (((K - 1 - k.1 : ℕ) : ℝ) * v k + Real.sqrt (v k) *
            ∑ t ∈ Finset.univ.filter (fun t : Fin K ↦ k.1 < t.1),
              ((K - 1 - t.1 : ℕ) : ℝ) * W t k) ≤
          ηl * ((K : ℝ) ^ 2 / 12) *
            ∑ t ∈ Finset.univ.filter (fun t : Fin K ↦ k.1 < t.1), W t k ^ 2 := fun k ↦ by
      by_cases hk1 : k.1 = K - 1
      · have hemp : Finset.univ.filter (fun t : Fin K ↦ k.1 < t.1) = ∅ := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]; have := t.2; omega
        have h0 : K - 1 - k.1 = 0 := by omega
        rw [hemp, h0]; simp
      · have hk_lt : k.1 < K - 1 := by have := k.2; omega
        let rLen : ℕ := K - 1 - k.1
        have hr_pos : (0 : ℝ) < rLen := Nat.cast_pos.2 (by omega)
        have hr_le : (rLen : ℝ) ≤ K := Nat.cast_le.2 (by omega)
        let Bk : ℝ := ∑ t ∈ Finset.univ.filter (fun t : Fin K ↦ k.1 < t.1),
          ((K - 1 - t.1 : ℕ) : ℝ) * W t k
        have hcs_w := sum_mul_sq_le_scalar (Finset.univ.filter (fun t : Fin K ↦ k.1 < t.1))
          (fun t ↦ ((K - 1 - t.1 : ℕ) : ℝ)) (fun t ↦ W t k)
        have hbij_s :
            ∑ t ∈ Finset.univ.filter (fun t : Fin K ↦ k.1 < t.1), ((K - 1 - t.1 : ℕ) : ℝ) ^ 2 =
              ∑ s ∈ Finset.range rLen, (s : ℝ) ^ 2 :=
          Finset.sum_bij (fun t _ ↦ K - 1 - t.1)
            (fun t ht ↦ Finset.mem_range.2 (by
              have := (Finset.mem_filter.1 ht).2; dsimp only [rLen]; omega))
            (fun t1 ht1 t2 ht2 h ↦ Fin.ext (by
              have := (Finset.mem_filter.1 ht1).2; have := (Finset.mem_filter.1 ht2).2
              have := t1.2; have := t2.2; omega))
            (fun s hs ↦ ⟨⟨K - 1 - s, by
              have := Finset.mem_range.1 hs; dsimp only [rLen] at this; omega⟩,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, by
                have := Finset.mem_range.1 hs; dsimp only [rLen] at this; dsimp only; omega⟩,
              by have := Finset.mem_range.1 hs; dsimp only [rLen] at this; dsimp only; omega⟩)
            (fun _ _ ↦ rfl)
        have hsum_s_le :
            ∑ t ∈ Finset.univ.filter (fun t : Fin K ↦ k.1 < t.1), ((K - 1 - t.1 : ℕ) : ℝ) ^ 2 ≤
              (rLen : ℝ) ^ 3 / 3 := hbij_s.symm ▸ sum_sq_range_le_cube_div_three rLen
        have hsq_comp : 0 ≤ (rLen : ℝ) * (Real.sqrt (v k) + Bk / (2 * rLen)) ^ 2 := by positivity
        rw [add_sq, Real.sq_sqrt (hv_nn k)] at hsq_comp
        have hcomp_simp : (rLen : ℝ) * (v k + 2 * Real.sqrt (v k) * (Bk / (2 * rLen)) +
            (Bk / (2 * rLen)) ^ 2) =
            (rLen : ℝ) * v k + Real.sqrt (v k) * Bk + Bk ^ 2 / (4 * rLen) := by
          field_simp [hr_pos.ne']; ring
        rw [hcomp_simp] at hsq_comp
        have hneg_le : -((rLen : ℝ) * v k + Real.sqrt (v k) * Bk) ≤ Bk ^ 2 / (4 * rLen) := by
          linarith
        have hW2_nn : 0 ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin K ↦ k.1 < t.1), W t k ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hBk_le : Bk ^ 2 / (4 * rLen) ≤
            ((K : ℝ) ^ 2 / 12) *
              ∑ t ∈ Finset.univ.filter (fun t : Fin K ↦ k.1 < t.1), W t k ^ 2 := by
          calc Bk ^ 2 / (4 * rLen)
              ≤ ((rLen : ℝ) ^ 3 / 3 *
                  ∑ t ∈ Finset.univ.filter (fun t : Fin K ↦ k.1 < t.1), W t k ^ 2) / (4 * rLen) :=
                div_le_div_of_nonneg_right
                  (hcs_w.trans (mul_le_mul_of_nonneg_right hsum_s_le hW2_nn)) (by positivity)
            _ = ((rLen : ℝ) ^ 2 / 12) *
                  ∑ t ∈ Finset.univ.filter (fun t : Fin K ↦ k.1 < t.1), W t k ^ 2 := by
                field_simp [hr_pos.ne']; ring
            _ ≤ ((K : ℝ) ^ 2 / 12) *
                  ∑ t ∈ Finset.univ.filter (fun t : Fin K ↦ k.1 < t.1), W t k ^ 2 := by gcongr
        have hmul := mul_le_mul_of_nonneg_left (hneg_le.trans hBk_le) hηl
        linarith
    have hBessel_W : ∀ t : Fin K,
        ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ k.1 < t.1), W t k ^ 2 ≤
          L ^ 2 * ∫ ω, ‖Δ i t ω‖ ^ 2 ∂prob := fun t ↦ by
      have hb := finite_bessel_sq_le (Finset.univ.filter (fun k : Fin K ↦ k.1 < t.1))
        (fun k _ ↦ hZ_L2 i k)
        (fun k _ m _ hkm ↦ integral_xProj_localNoise_inner_eq_zero hA1 hA2 hP ηl x cClient cGlob
          hξ_m hξ_map hIndep i i k m fun h ↦ hkm (Prod.ext_iff.1 h).2)
        (hδP_L2 i t)
      have hδ_sq : ∫ ω, ‖δP i t ω‖ ^ 2 ∂prob ≤ L ^ 2 * ∫ ω, ‖Δ i t ω‖ ^ 2 ∂prob := by
        rw [← integral_const_mul]
        refine integral_mono ((hδP_L2 i t).integrable_norm_pow (by norm_num))
          (((hΔ_L2 i t).integrable_norm_pow (by norm_num)).const_mul (L ^ 2)) fun ω ↦ ?_
        have h1 : ‖δP i t ω‖ ≤ L * ‖Δ i t ω‖ := by
          calc ‖δP i t ω‖
              ≤ ‖gradF i (localFullIterates g ηl (P ω) x cClient cGlob
                  (fun a b ↦ ξ a b ω) i t.1) - gradF i x‖ :=
                norm_xProj_le (hP.isOrthonormalCols ω) _
            _ ≤ L * ‖localFullIterates g ηl (P ω) x cClient cGlob
                  (fun a b ↦ ξ a b ω) i t.1 - x‖ := (hA1' i).lipschitz _ _
            _ = L * ‖Δ i t ω‖ := by rw [norm_localFullIterates_sub g ηl (hP.isOrthonormalCols ω)]
        simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h1 2
      exact hb.trans hδ_sq
    calc ∑ k : Fin K, ∑ m ∈ Finset.univ.filter (fun m : Fin K ↦ k.1 < m.1),
            ∫ ω, ⟪Δ i m ω, Z i k ω⟫ ∂prob
        = ∑ k : Fin K, -ηl * (((K - 1 - k.1 : ℕ) : ℝ) * v k + Real.sqrt (v k) *
            ∑ t ∈ Finset.univ.filter (fun t : Fin K ↦ k.1 < t.1),
              ((K - 1 - t.1 : ℕ) : ℝ) * W t k) := Finset.sum_congr rfl fun k _ ↦ hrewrite_k k
      _ ≤ ∑ k : Fin K, ηl * ((K : ℝ) ^ 2 / 12) *
            ∑ t ∈ Finset.univ.filter (fun t : Fin K ↦ k.1 < t.1), W t k ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ hk_le k
      _ = ηl * ((K : ℝ) ^ 2 / 12) *
            ∑ t : Fin K, ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ k.1 < t.1), W t k ^ 2 := by
          rw [← Finset.mul_sum]; congr 1
          calc ∑ k : Fin K, ∑ t ∈ Finset.univ.filter (fun t : Fin K ↦ k.1 < t.1), W t k ^ 2
              = ∑ k : Fin K, ∑ t : Fin K, if k.1 < t.1 then W t k ^ 2 else 0 :=
                Finset.sum_congr rfl fun k _ ↦ Finset.sum_filter _ _
            _ = ∑ t : Fin K, ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ k.1 < t.1), W t k ^ 2 := by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun t _ ↦ (Finset.sum_filter _ _).symm
      _ ≤ ηl * ((K : ℝ) ^ 2 / 12) * ∑ t : Fin K, L ^ 2 * ∫ ω, ‖Δ i t ω‖ ^ 2 ∂prob :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ hBessel_W t) (by positivity)
      _ = ηl * ((K : ℝ) ^ 2 / 12) * L ^ 2 * ∑ t : Fin K, ∫ ω, ‖Δ i t ω‖ ^ 2 ∂prob := by
          rw [← Finset.mul_sum]; ring
  have hsum_i :
      (L * ηt) ^ 2 * (((N : ℝ) * K)⁻¹ ^ 2 * ∑ i : Fin N, ∑ k : Fin K,
          ∑ m ∈ Finset.univ.filter (fun m : Fin K ↦ k.1 < m.1),
            ∫ ω, ⟪Δ i m ω, Z i k ω⟫ ∂prob) ≤
        ((L * ηt) ^ 2 * ((N : ℝ) * K)⁻¹ ^ 2 * (ηl * ((K : ℝ) ^ 2 / 12) * L ^ 2)) *
          ∑ i : Fin N, ∑ t : Fin K, ∫ ω, ‖Δ i t ω‖ ^ 2 ∂prob := by
    have h1 : ∑ i : Fin N, ∑ k : Fin K,
          ∑ m ∈ Finset.univ.filter (fun m : Fin K ↦ k.1 < m.1),
            ∫ ω, ⟪Δ i m ω, Z i k ω⟫ ∂prob ≤
        (ηl * ((K : ℝ) ^ 2 / 12) * L ^ 2) * ∑ i : Fin N, ∑ t : Fin K, ∫ ω, ‖Δ i t ω‖ ^ 2 ∂prob := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ hclient_le i
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (L * ηt) ^ 2 * ((N : ℝ) * K)⁻¹ ^ 2)
    linarith
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
  have hdrift_nn : 0 ≤ ((N : ℝ) * K)⁻¹ * ∑ i : Fin N, ∑ t : Fin K, ∫ ω, ‖Δ i t ω‖ ^ 2 ∂prob :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      integral_nonneg fun _ ↦ sq_nonneg _)
  have hcoeff_id : (L * ηt) ^ 2 * ((N : ℝ) * K)⁻¹ ^ 2 * (ηl * ((K : ℝ) ^ 2 / 12) * L ^ 2) =
      (((1 / 12 : ℝ) * (θ * (N : ℝ)⁻¹) * ((K : ℝ) * L * ηl)) * L ^ 2 * ηt) * ((N : ℝ) * K)⁻¹ := by
    dsimp [θ]; field_simp [hN_ne, hK_ne]
  have hcoeff_le : (1 / 12 : ℝ) * (θ * (N : ℝ)⁻¹) * ((K : ℝ) * L * ηl) ≤ 1 / 48 := by
    have hinvN : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.2 hN)
    have hθ0 : 0 ≤ θ := mul_nonneg hL.le hηt_nn
    have hθ4 : 4 * θ ≤ 1 := by dsimp [θ, ηt]; linarith
    calc (1 / 12 : ℝ) * (θ * (N : ℝ)⁻¹) * ((K : ℝ) * L * ηl)
        ≤ (1 / 12 : ℝ) * ((1 / 4 : ℝ) * 1) * 1 := by gcongr; linarith
      _ = 1 / 48 := by norm_num
  rw [hint_eq]
  refine hsum_i.trans ?_
  rw [hcoeff_id, mul_assoc, mul_assoc, mul_assoc]
  have hle_tot := mul_le_mul_of_nonneg_right hcoeff_le
    (mul_nonneg (mul_nonneg (sq_nonneg L) hηt_nn) hdrift_nn)
  linarith

/-- Regime 1 (`K * L * ηl ≤ 1`) case of Lemma 3 (`lemma:one_round_progress`), proved via
`shifted_baillon_haddad` convex combination and completing the square over future noise offsets.
-/
theorem oneRoundProgress_regime1 {d r N K : ℕ} {Ω Ωs : Type*}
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
    (hηt : 4 * L * effectiveStepSize ηg ηl K ≤ 1) (hKLηl : (K : ℝ) * L * ηl ≤ 1)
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
  have hθ0 : 0 ≤ θ := mul_nonneg hL.le hηt_pos.le
  have hθ4 : 4 * θ ≤ 1 := by dsimp [θ, ηt]; linarith
  have hθ1 : 0 ≤ 1 - θ := by linarith
  have hA1' := hasClientLipschitzGrad_iff.1 hA1
  have hF_lip := hasLipschitzGrad_globalObjective hN hA1
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
  obtain ⟨hΔ_L2, _, hpGt_L2, _, hpξ_L2, hvBar_L2, hFx_int, hGt_zero⟩ :=
    round_memLp_prep hN hK hA1 hA2 hP ηg ηl x cClient hc hξ_m hξ_map hIndep
  let xNext : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    nextX g ηg ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω)
  let Δ : Fin N → Fin K → Ω → EuclideanSpace ℝ (Fin r) := fun i k ω ↦
    localProjIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k.1 - xProj (P ω) x
  let drift : Ω → ℝ := fun ω ↦ ((N : ℝ) * K)⁻¹ * ∑ i : Fin N, ∑ k : Fin K, ‖Δ i k ω‖ ^ 2
  let δBar : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ ((N : ℝ) * K)⁻¹ • ∑ i : Fin N, ∑ k : Fin K,
    (gradF i (localFullIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k.1) - gradF i x)
  let pGt : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    (projMat (P ω)).toEuclideanLin (globalGrad gradF x)
  let pδ : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ (projMat (P ω)).toEuclideanLin (δBar ω)
  let pξ : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    (projMat (P ω)).toEuclideanLin
      (avgLocalNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω))
  let vBar : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    ((N : ℝ) * K)⁻¹ • ∑ i : Fin N, ∑ k : Fin K, (P ω)ᵀ.toEuclideanLin (Δ i k ω)
  have hxNext_sub : ∀ ω, xNext ω - x = -(ηt • (pGt ω + pδ ω + pξ ω)) := fun ω ↦ by
    dsimp only [xNext, ηt, pGt, pδ, pξ, δBar]
    rw [nextX_eq_sub_projMat_avg hN hK gradF g ηg ηl (P ω) x cClient hc,
      avgLocalFullGrad_eq_globalGrad_add hN hK, map_add, map_add]
    abel
  have hpt_bound : ∀ ω, globalObjective F (xNext ω) - globalObjective F x ≤
      -(ηt / 4) * ‖pGt ω‖ ^ 2 + (-ηt * (1 - θ)) * ⟪pGt ω, pξ ω⟫ +
        θ ^ 2 * ⟪pξ ω, vBar ω⟫ + (L * ηt ^ 2 / 2) * ‖pξ ω‖ ^ 2 +
        (27 / 20 : ℝ) * L ^ 2 * ηt * drift ω := by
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
    have hboundB_ik : ∀ i : Fin N, ∀ k : Fin K, F i (xNext ω) - F i x ≤
        -ηt * ⟪gradF i (localFullIterates g ηl (P ω) x cClient cGlob
          (fun a b ↦ ξ a b ω) i k.1), u⟫ +
          (ηt * θ / 2) * ‖u‖ ^ 2 + L * ηt * ⟪u, (P ω)ᵀ.toEuclideanLin (Δ i k ω)⟫ +
          L * ‖Δ i k ω‖ ^ 2 := fun i k ↦ by
      let y := localFullIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k.1
      have dy_eq : y - x = (P ω)ᵀ.toEuclideanLin (Δ i k ω) :=
        localFullIterates_sub_eq_proj_transpose g ηl (P ω) x cClient cGlob _ i k.1
      have h1 := (hA1' i).apply_le_add_inner_add_div_norm_sq y (xNext ω)
      have h2 := shifted_baillon_haddad (hA1' i) hL x y
      have hdiff_eq : xNext ω - y = -(ηt • u) - (y - x) := by rw [← hxNext_sub ω]; abel
      have hlin_id : ⟪gradF i y, xNext ω - y⟫ +
            ⟪(1 / 2 : ℝ) • (gradF i x + gradF i y), y - x⟫ =
          -ηt * ⟪gradF i y, u⟫ - (1 / 2 : ℝ) * ⟪gradF i y - gradF i x, y - x⟫ := by
        rw [hdiff_eq, inner_sub_right, inner_neg_right, real_inner_smul_right,
          real_inner_smul_left, inner_add_left, inner_sub_left]
        ring
      have hcomp_sq : -(1 / 2 : ℝ) * ⟪gradF i y - gradF i x, y - x⟫ -
            (4 * L)⁻¹ * ‖gradF i y - gradF i x‖ ^ 2 ≤ (L / 4) * ‖y - x‖ ^ 2 := by
        have hnn : 0 ≤ (4 * L)⁻¹ * ‖(gradF i y - gradF i x) + L • (y - x)‖ ^ 2 := by positivity
        rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hL.le,
          mul_pow, mul_add, mul_add] at hnn
        have h1' : (4 * L)⁻¹ * (2 * (L * ⟪gradF i y - gradF i x, y - x⟫)) =
            (1 / 2 : ℝ) * ⟪gradF i y - gradF i x, y - x⟫ := by field_simp [hL.ne']; norm_num
        have h2' : (4 * L)⁻¹ * (L ^ 2 * ‖y - x‖ ^ 2) = (L / 4) * ‖y - x‖ ^ 2 := by
          field_simp [hL.ne']
        linarith
      have hquad_u : L / 2 * ‖xNext ω - y‖ ^ 2 =
          (ηt * θ / 2) * ‖u‖ ^ 2 + L * ηt * ⟪u, y - x⟫ + (L / 2) * ‖y - x‖ ^ 2 := by
        rw [hdiff_eq, norm_sub_sq_real, norm_neg, norm_smul, Real.norm_of_nonneg hηt_pos.le,
          mul_pow, inner_neg_left, real_inner_smul_left]
        dsimp [θ]; ring
      have hy_norm : ‖y - x‖ ^ 2 = ‖Δ i k ω‖ ^ 2 := by
        dsimp only [y, Δ]; rw [norm_localFullIterates_sub g ηl (hP.isOrthonormalCols ω)]
      have hquad_u' : L / 2 * ‖xNext ω - y‖ ^ 2 =
          (ηt * θ / 2) * ‖u‖ ^ 2 + L * ηt * ⟪u, (P ω)ᵀ.toEuclideanLin (Δ i k ω)⟫ +
            (L / 2) * ‖Δ i k ω‖ ^ 2 := by
        rw [hquad_u, ← dy_eq, hy_norm]
      have hL_comb :
          2 * ((L / 4) * ‖y - x‖ ^ 2) + (L / 2) * ‖Δ i k ω‖ ^ 2 = L * ‖Δ i k ω‖ ^ 2 := by
        rw [hy_norm]; ring
      change F i (xNext ω) - F i x ≤ -ηt * ⟪gradF i y, u⟫ + (ηt * θ / 2) * ‖u‖ ^ 2 +
        L * ηt * ⟪u, (P ω)ᵀ.toEuclideanLin (Δ i k ω)⟫ + L * ‖Δ i k ω‖ ^ 2
      linarith [h1, h2, hlin_id, hcomp_sq, hquad_u', hL_comb]
    have hboundB : globalObjective F (xNext ω) - globalObjective F x ≤
        -ηt * ⟪pGt ω + pδ ω, u⟫ + (ηt * θ / 2) * ‖u‖ ^ 2 + θ * ⟪u, vBar ω⟫ + L * drift ω := by
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
        Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hboundB_ik i k
      have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ ((N : ℝ) * K)⁻¹)
      have hlhs : ((N : ℝ) * K)⁻¹ * ∑ i : Fin N, ∑ k : Fin K, (F i (xNext ω) - F i x) =
          globalObjective F (xNext ω) - globalObjective F x := by
        simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum, globalObjective_def]
        field_simp [hN_ne, hK_ne]
      have hgrad_sum : ((N : ℝ) * K)⁻¹ * ∑ i : Fin N, ∑ k : Fin K,
            (-ηt * ⟪gradF i (localFullIterates g ηl (P ω) x cClient cGlob
              (fun a b ↦ ξ a b ω) i k.1), u⟫) = -ηt * ⟪pGt ω + pδ ω, u⟫ := by
        simp_rw [← Finset.mul_sum, ← sum_inner]
        have hinner :
            ⟪avgLocalFullGrad gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω), u⟫ =
              ⟪pGt ω + pδ ω, u⟫ := by
          calc ⟪avgLocalFullGrad gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω), u⟫
              = ⟪avgLocalFullGrad gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω),
                  (projMat (P ω)).toEuclideanLin u⟫ := by rw [hu_proj]
            _ = ⟪(projMat (P ω)).toEuclideanLin
                  (avgLocalFullGrad gradF g ηl (P ω) x cClient cGlob
                    (fun a b ↦ ξ a b ω)), u⟫ :=
                (inner_projMat_left _ _ _).symm
            _ = ⟪pGt ω + pδ ω, u⟫ := by
                rw [avgLocalFullGrad_eq_globalGrad_add hN hK, map_add]
        rw [mul_left_comm, ← real_inner_smul_left, ← avgLocalFullGrad_def, hinner]
      have hv_sum : ((N : ℝ) * K)⁻¹ * ∑ i : Fin N, ∑ k : Fin K,
            L * ηt * ⟪u, (P ω)ᵀ.toEuclideanLin (Δ i k ω)⟫ = θ * ⟪u, vBar ω⟫ := by
        simp_rw [← Finset.mul_sum, ← inner_sum]
        dsimp only [θ, vBar]
        rw [real_inner_smul_right]; ring
      have hdrift_sum : ((N : ℝ) * K)⁻¹ * ∑ i : Fin N, ∑ k : Fin K, L * ‖Δ i k ω‖ ^ 2 =
          L * drift ω := by
        simp_rw [← Finset.mul_sum]; dsimp [drift]; ring
      have hconst_sum : ((N : ℝ) * K)⁻¹ * ∑ _i : Fin N, ∑ _k : Fin K, ((ηt * θ / 2) * ‖u‖ ^ 2) =
          (ηt * θ / 2) * ‖u‖ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hN_ne, hK_ne]
      have hsplit : ((N : ℝ) * K)⁻¹ * ∑ i : Fin N, ∑ k : Fin K,
            (-ηt * ⟪gradF i (localFullIterates g ηl (P ω) x cClient cGlob
                (fun a b ↦ ξ a b ω) i k.1), u⟫ + (ηt * θ / 2) * ‖u‖ ^ 2 +
              L * ηt * ⟪u, (P ω)ᵀ.toEuclideanLin (Δ i k ω)⟫ + L * ‖Δ i k ω‖ ^ 2) =
          -ηt * ⟪pGt ω + pδ ω, u⟫ + (ηt * θ / 2) * ‖u‖ ^ 2 + θ * ⟪u, vBar ω⟫ + L * drift ω := by
        simp_rw [Finset.sum_add_distrib]
        rw [mul_add, mul_add, mul_add, hgrad_sum, hconst_sum, hv_sum, hdrift_sum]
      linarith
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left hboundA hθ1)
      (mul_le_mul_of_nonneg_left hboundB hθ0)
    have hrhs_c : (1 - θ) * (-ηt * ⟪pGt ω, u⟫ + (ηt * θ / 2) * ‖u‖ ^ 2) +
        θ * (-ηt * ⟪pGt ω + pδ ω, u⟫ + (ηt * θ / 2) * ‖u‖ ^ 2 + θ * ⟪u, vBar ω⟫ + L * drift ω) =
        ηt * (-(1 - θ / 2) * ‖pGt ω‖ ^ 2 - ⟪pGt ω, pδ ω⟫ - (θ / 2) * ‖pδ ω‖ ^ 2 +
          (L * θ) * ⟪pGt ω, vBar ω⟫ + (L * θ) * ⟪pδ ω, vBar ω⟫) +
          (-ηt * (1 - θ)) * ⟪pGt ω, pξ ω⟫ + θ ^ 2 * ⟪pξ ω, vBar ω⟫ +
          (L * ηt ^ 2 / 2) * ‖pξ ω‖ ^ 2 + L ^ 2 * ηt * drift ω := by
      have hu2 : ‖u‖ ^ 2 = ‖pGt ω‖ ^ 2 + 2 * ⟪pGt ω, pδ ω⟫ + ‖pδ ω‖ ^ 2 +
          2 * ⟪pGt ω, pξ ω⟫ + 2 * ⟪pδ ω, pξ ω⟫ + ‖pξ ω‖ ^ 2 := by
        dsimp only [u]; rw [norm_add_sq_real, norm_add_sq_real, inner_add_left]; ring
      have h1 : ⟪pGt ω, u⟫ = ‖pGt ω‖ ^ 2 + ⟪pGt ω, pδ ω⟫ + ⟪pGt ω, pξ ω⟫ := by
        dsimp only [u]; rw [inner_add_right, inner_add_right, real_inner_self_eq_norm_sq]
      have h2 : ⟪pGt ω + pδ ω, u⟫ = ‖pGt ω‖ ^ 2 + 2 * ⟪pGt ω, pδ ω⟫ + ‖pδ ω‖ ^ 2 +
          ⟪pGt ω, pξ ω⟫ + ⟪pδ ω, pξ ω⟫ := by
        dsimp only [u]
        rw [inner_add_left, inner_add_right, inner_add_right, inner_add_right, inner_add_right,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm (pδ ω) (pGt ω)]
        ring
      have h3 : ⟪u, vBar ω⟫ = ⟪pGt ω, vBar ω⟫ + ⟪pδ ω, vBar ω⟫ + ⟪pξ ω, vBar ω⟫ := by
        dsimp only [u]; rw [inner_add_left, inner_add_left]
      rw [hu2, h1, h2, h3]; dsimp [θ]; ring
    have hpδ_le := norm_projMat_avgGradDiff_sq_le (g := g) hN hK hA1 (hP.isOrthonormalCols ω)
      ηl x cClient cGlob (fun a b ↦ ξ a b ω)
    have hvBar_le := norm_vBar_sq_le hN hK (hP.isOrthonormalCols ω) (fun i k ↦ Δ i k ω)
    have habs := mul_le_mul_of_nonneg_left
      (det_quad_absorb_three hθ0 hθ4 hL (pGt ω) (pδ ω) (vBar ω) hpδ_le hvBar_le) hηt_pos.le
    have hcomb_lhs : (1 - θ) * (globalObjective F (xNext ω) - globalObjective F x) +
        θ * (globalObjective F (xNext ω) - globalObjective F x) =
        globalObjective F (xNext ω) - globalObjective F x := by ring
    have habs_dist : ηt * (-(1 / 4 : ℝ) * ‖pGt ω‖ ^ 2 + (7 / 20 : ℝ) * L ^ 2 * drift ω) =
        -(ηt / 4) * ‖pGt ω‖ ^ 2 + (7 / 20 : ℝ) * L ^ 2 * ηt * drift ω := by ring
    rw [hcomb_lhs, hrhs_c] at hcomb
    rw [habs_dist] at habs
    linarith
  have hpGt_sq_int := hpGt_L2.integrable_norm_pow (by norm_num)
  have hGt_ξ_int := integrable_inner_memLp hpGt_L2 hpξ_L2
  have hξ_v_int := integrable_inner_memLp hpξ_L2 hvBar_L2
  have hpξ_sq_int := hpξ_L2.integrable_norm_pow (by norm_num)
  have hdrift_int : Integrable drift prob :=
    (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun k _ ↦
      (hΔ_L2 i k).integrable_norm_pow (by norm_num)).const_mul _
  have hlhs_int : Integrable (fun ω ↦ globalObjective F (xNext ω) - globalObjective F x) prob :=
    hFx_int.sub (integrable_const _)
  have hrhs_int : Integrable (fun ω ↦ -(ηt / 4) * ‖pGt ω‖ ^ 2 + (-ηt * (1 - θ)) * ⟪pGt ω, pξ ω⟫ +
        θ ^ 2 * ⟪pξ ω, vBar ω⟫ + (L * ηt ^ 2 / 2) * ‖pξ ω‖ ^ 2 +
        (27 / 20 : ℝ) * L ^ 2 * ηt * drift ω) prob :=
    ((((hpGt_sq_int.const_mul (-(ηt / 4))).add
      (hGt_ξ_int.const_mul (-ηt * (1 - θ)))).add
      (hξ_v_int.const_mul (θ ^ 2))).add (hpξ_sq_int.const_mul (L * ηt ^ 2 / 2))).add
      (hdrift_int.const_mul ((27 / 20 : ℝ) * L ^ 2 * ηt))
  have hmono := integral_mono hlhs_int hrhs_int hpt_bound
  have hi_lhs : ∫ ω, (globalObjective F (xNext ω) - globalObjective F x) ∂prob =
      ∫ ω, globalObjective F (xNext ω) ∂prob - globalObjective F x := by
    rw [integral_sub hFx_int (integrable_const _), integral_const, probReal_univ, one_smul]
  have hi_rhs : ∫ ω, (-(ηt / 4) * ‖pGt ω‖ ^ 2 + (-ηt * (1 - θ)) * ⟪pGt ω, pξ ω⟫ +
        θ ^ 2 * ⟪pξ ω, vBar ω⟫ + (L * ηt ^ 2 / 2) * ‖pξ ω‖ ^ 2 +
        (27 / 20 : ℝ) * L ^ 2 * ηt * drift ω) ∂prob =
      -(ηt / 4) * ∫ ω, ‖pGt ω‖ ^ 2 ∂prob + (-ηt * (1 - θ)) * ∫ ω, ⟪pGt ω, pξ ω⟫ ∂prob +
        θ ^ 2 * ∫ ω, ⟪pξ ω, vBar ω⟫ ∂prob + (L * ηt ^ 2 / 2) * ∫ ω, ‖pξ ω‖ ^ 2 ∂prob +
        (27 / 20 : ℝ) * L ^ 2 * ηt * ∫ ω, drift ω ∂prob := by
    have ha := (hpGt_sq_int.const_mul (-(ηt / 4))).add (hGt_ξ_int.const_mul (-ηt * (1 - θ)))
    have hb := ha.add (hξ_v_int.const_mul (θ ^ 2))
    have hc' := hb.add (hpξ_sq_int.const_mul (L * ηt ^ 2 / 2))
    have hi1 := integral_add hc' (hdrift_int.const_mul ((27 / 20 : ℝ) * L ^ 2 * ηt))
    have hi2 := integral_add hb (hpξ_sq_int.const_mul (L * ηt ^ 2 / 2))
    have hi3 := integral_add ha (hξ_v_int.const_mul (θ ^ 2))
    have hi4 := integral_add (hpGt_sq_int.const_mul (-(ηt / 4)))
      (hGt_ξ_int.const_mul (-ηt * (1 - θ)))
    dsimp only [Pi.add_apply] at hi1 hi2 hi3 hi4
    rw [hi1, hi2, hi3, hi4, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul]
  rw [hi_lhs, hi_rhs, hGt_zero, mul_zero, add_zero, integral_norm_projMat_sq hP] at hmono
  have hnoise_le := integral_projMat_avgLocalNoise_norm_sq_le hN hK hA1 hA2 hP ηl x cClient cGlob
    hξ_m hξ_map hIndep
  have hcross_le := regime1_cross_bound hN hK hL hA1 hA2 hP hηl hηt_pos.le hηt hKLηl x cClient
    cGlob hξ_m hξ_map hIndep
  have hdrift_int_eq : ∫ ω, drift ω ∂prob = ((N : ℝ) * K)⁻¹ * ∑ i : Fin N, ∑ k : Fin K,
      ∫ ω, ‖Δ i k ω‖ ^ 2 ∂prob := by
    dsimp only [drift]
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun k _ ↦
      (hΔ_L2 i k).integrable_norm_pow (by norm_num)]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun k _ ↦
      (hΔ_L2 i k).integrable_norm_pow (by norm_num)
  have hdrift_nn : 0 ≤ ∫ ω, drift ω ∂prob := integral_nonneg fun _ ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hterm_noise : (L * ηt ^ 2 / 2) * ∫ ω, ‖pξ ω‖ ^ 2 ∂prob ≤
      L * ηt ^ 2 / (2 * (N : ℝ) * K) * σ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hnoise_le (by positivity : 0 ≤ L * ηt ^ 2 / 2)
    have h2 : L * ηt ^ 2 / 2 * (σ ^ 2 / ((N : ℝ) * K)) =
        L * ηt ^ 2 / (2 * (N : ℝ) * K) * σ ^ 2 := by
      ring
    linarith
  have hterm_cross : θ ^ 2 * ∫ ω, ⟪pξ ω, vBar ω⟫ ∂prob ≤
      (1 / 48 : ℝ) * L ^ 2 * ηt * ∫ ω, drift ω ∂prob := by rw [hdrift_int_eq]; exact hcross_le
  have hcomb_coeff : (27 / 20 : ℝ) * L ^ 2 * ηt * ∫ ω, drift ω ∂prob +
      (1 / 48 : ℝ) * L ^ 2 * ηt * ∫ ω, drift ω ∂prob ≤ 3 / 2 * L ^ 2 * ηt * ∫ ω, drift ω ∂prob := by
    have : ((27 / 20 : ℝ) + 1 / 48) ≤ 3 / 2 := by norm_num
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg L) hηt_pos.le) hdrift_nn]
  have hdrop_eq :
      -(effectiveStepSize ηg ηl K / 4) * (subspaceRatio r d * ‖globalGrad gradF x‖ ^ 2) =
        -(subspaceRatio r d * effectiveStepSize ηg ηl K / 4 * ‖globalGrad gradF x‖ ^ 2) := by
    ring
  rw [hdrop_eq, hdrift_int_eq] at hmono
  rw [hdrift_int_eq] at hterm_cross hcomb_coeff
  dsimp [ηt, Δ] at hmono hterm_noise hterm_cross hcomb_coeff
  linarith

end Regime1

end Papers.arxiv_2604_25467

end
