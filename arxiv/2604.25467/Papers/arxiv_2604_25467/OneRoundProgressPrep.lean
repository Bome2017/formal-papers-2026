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

public import Papers.arxiv_2604_25467.OneRoundProgressOrtho

/-!
# Shifted Baillon-Haddad Smoothness and Round Preparation for Lemma 3

Two-point smoothness inequality (`shifted_baillon_haddad`), round $L^2$ preparation, deterministic
drift-gradient Jensen bounds, and the degenerate `η̃ = 0` / `L = 0` cases for Lemma 3
(`lemma:one_round_progress`).

## Main declarations

* `shifted_baillon_haddad`: two-point smoothness descent bound for `TauCeti.HasLipschitzGrad`.
* `avgLocalFullGrad_eq_globalGrad_add`, `round_memLp_prep`, `norm_projMat_avgGradDiff_sq_le`,
  `norm_vBar_sq_le`: round preparation identities and drift Jensen bounds.
* `oneRoundProgress_of_eta_zero`, `oneRoundProgress_of_L_zero`: boundary cases of Lemma 3.

## Source correspondence

* `theory.tex` (`sec:theory`): Lemma `\label{lemma:one_round_progress}` (`L279--L664`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2604_25467

section RoundPrep

/-- Shifted two-point smoothness inequality for `TauCeti.HasLipschitzGrad` (`0 < L`):
`f y - f x ≤ ⟪(1 / 2 : ℝ) • (gf x + gf y), y - x⟫ + (L / 4) * ‖y - x‖ ^ 2 -
(4 * L)⁻¹ * ‖gf y - gf x‖ ^ 2`. -/
theorem shifted_baillon_haddad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} {f : E → ℝ} {gf : E → E} (hf : TauCeti.HasLipschitzGrad L f gf) (hL : 0 < L)
    (x y : E) :
    f y - f x ≤ ⟪(1 / 2 : ℝ) • (gf x + gf y), y - x⟫ + (L / 4) * ‖y - x‖ ^ 2 -
      (4 * L)⁻¹ * ‖gf y - gf x‖ ^ 2 := by
  let z : E := x + (1 / 2 : ℝ) • (y - x) + (2 * L)⁻¹ • (gf y - gf x)
  have hzx : z - x = (1 / 2 : ℝ) • (y - x) + (2 * L)⁻¹ • (gf y - gf x) := by
    dsimp [z]; abel
  have hyz : y - z = (1 / 2 : ℝ) • (y - x) - (2 * L)⁻¹ • (gf y - gf x) := by
    dsimp [z]
    have hhalf : (1 / 2 : ℝ) • (y - x) + (1 / 2 : ℝ) • (y - x) = y - x := by
      rw [← add_smul]; norm_num
    rw [sub_eq_iff_eq_add]
    calc y = x + (y - x) := by abel
      _ = x + ((1 / 2 : ℝ) • (y - x) + (1 / 2 : ℝ) • (y - x)) := by rw [hhalf]
      _ = _ := by abel
  have h1 : f z - f x ≤ ⟪gf x, z - x⟫ + L / 2 * ‖z - x‖ ^ 2 := by
    linarith [hf.apply_le_add_inner_add_div_norm_sq x z]
  have h2 : f y - f z ≤ ⟪gf y, y - z⟫ + L / 2 * ‖y - z‖ ^ 2 := by
    have hs := (abs_le.1 (hf.abs_sub_sub_inner_le y z)).1
    have hzy : z - y = -(y - z) := by abel
    rw [hzy, norm_neg, inner_neg_right] at hs
    linarith
  have hlin : ⟪gf x, z - x⟫ + ⟪gf y, y - z⟫ =
      ⟪(1 / 2 : ℝ) • (gf x + gf y), y - x⟫ - (2 * L)⁻¹ * ‖gf y - gf x‖ ^ 2 := by
    rw [hzx, hyz, inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_left, inner_add_left,
      ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right]
    ring
  have hquad : ‖z - x‖ ^ 2 + ‖y - z‖ ^ 2 =
      (1 / 2 : ℝ) * ‖y - x‖ ^ 2 + 2 * ((2 * L)⁻¹) ^ 2 * ‖gf y - gf x‖ ^ 2 := by
    rw [hzx, hyz, norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * L)⁻¹)]
    ring
  have hcoeff : L / 2 * (2 * ((2 * L)⁻¹) ^ 2) - (2 * L)⁻¹ = -(4 * L)⁻¹ := by
    field_simp [hL.ne']; ring
  have hadd : f y - f x ≤ (⟪gf x, z - x⟫ + ⟪gf y, y - z⟫) +
      L / 2 * (‖z - x‖ ^ 2 + ‖y - z‖ ^ 2) := by linarith
  rw [hlin, hquad] at hadd
  calc f y - f x
      ≤ ⟪(1 / 2 : ℝ) • (gf x + gf y), y - x⟫ - (2 * L)⁻¹ * ‖gf y - gf x‖ ^ 2 +
          L / 2 * ((1 / 2 : ℝ) * ‖y - x‖ ^ 2 + 2 * ((2 * L)⁻¹) ^ 2 * ‖gf y - gf x‖ ^ 2) := hadd
    _ = ⟪(1 / 2 : ℝ) • (gf x + gf y), y - x⟫ + (L / 4) * ‖y - x‖ ^ 2 +
          (L / 2 * (2 * ((2 * L)⁻¹) ^ 2) - (2 * L)⁻¹) * ‖gf y - gf x‖ ^ 2 := by ring
    _ = ⟪(1 / 2 : ℝ) • (gf x + gf y), y - x⟫ + (L / 4) * ‖y - x‖ ^ 2 -
          (4 * L)⁻¹ * ‖gf y - gf x‖ ^ 2 := by rw [hcoeff]; ring

private lemma norm_sum_sq_le_card_mul {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (s : Finset ι) (u : ι → E) :
    ‖∑ i ∈ s, u i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖u i‖ ^ 2 := by
  have h2 : 2 * ‖∑ i ∈ s, u i‖ ^ 2 ≤ 2 * ((s.card : ℝ) * ∑ i ∈ s, ‖u i‖ ^ 2) := by
    calc 2 * ‖∑ i ∈ s, u i‖ ^ 2
        = ∑ i ∈ s, ∑ j ∈ s, 2 * ⟪u i, u j⟫ := by
          rw [← real_inner_self_eq_norm_sq, sum_inner, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [inner_sum, Finset.mul_sum]
      _ ≤ ∑ i ∈ s, ∑ j ∈ s, (‖u i‖ ^ 2 + ‖u j‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
            have hnn : 0 ≤ ‖u i - u j‖ ^ 2 := sq_nonneg _
            rw [norm_sub_sq_real] at hnn
            linarith
      _ = 2 * ((s.card : ℝ) * ∑ i ∈ s, ‖u i‖ ^ 2) := by
          have h1 : ∀ i ∈ s, ∑ j ∈ s, (‖u i‖ ^ 2 + ‖u j‖ ^ 2) =
              (s.card : ℝ) * ‖u i‖ ^ 2 + ∑ j ∈ s, ‖u j‖ ^ 2 := fun i _ ↦ by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            ← Finset.mul_sum]
          ring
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

private lemma integrable_of_lip {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω}
    [IsFiniteMeasure prob] {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : TauCeti.HasLipschitzGrad L f gf) (x : EuclideanSpace ℝ (Fin d))
    {Y : Ω → EuclideanSpace ℝ (Fin d)} (hY : MemLp (fun ω ↦ Y ω - x) 2 prob) :
    Integrable (fun ω ↦ f (Y ω)) prob := by
  have hdom : Integrable (fun ω ↦ |f x| + ‖gf x‖ * ‖Y ω - x‖ + (L / 2) * ‖Y ω - x‖ ^ 2) prob :=
    ((integrable_const |f x|).add ((hY.integrable one_le_two).norm.const_mul ‖gf x‖)).add
      ((hY.integrable_norm_pow (by norm_num)).const_mul (L / 2))
  refine hdom.mono' (hf.continuous.comp_aestronglyMeasurable
    (by
      have hfun : Y = fun ω ↦ (Y ω - x) + x := funext fun ω ↦ (sub_add_cancel (Y ω) x).symm
      rw [hfun]
      exact hY.aestronglyMeasurable.add aestronglyMeasurable_const))
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  have hsand := hf.abs_sub_sub_inner_le x (Y ω)
  have hcs := abs_real_inner_le_norm (gf x) (Y ω - x)
  have h1 : |f (Y ω)| ≤ |f (Y ω) - f x - ⟪gf x, Y ω - x⟫| + |f x + ⟪gf x, Y ω - x⟫| := by
    simpa only [sub_add_add_cancel, sub_add_cancel] using
      abs_add_le (f (Y ω) - f x - ⟪gf x, Y ω - x⟫) (f x + ⟪gf x, Y ω - x⟫)
  linarith [abs_add_le (f x) ⟪gf x, Y ω - x⟫]

/-- Decomposition of `avgLocalFullGrad` into `globalGrad gradF x` plus client-drift gradient
differences. -/
theorem avgLocalFullGrad_eq_globalGrad_add {d r N K : ℕ} {Ωs : Type*}
    (hN : 0 < N) (hK : 0 < K)
    (gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d))
    (ηl : ℝ) (P : Matrix (Fin r) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (cClient : Fin N → EuclideanSpace ℝ (Fin d)) (cGlob : EuclideanSpace ℝ (Fin d))
    (ξ : Fin N → Fin K → Ωs) :
    avgLocalFullGrad gradF g ηl P x cClient cGlob ξ =
      globalGrad gradF x + ((N : ℝ) * K)⁻¹ • ∑ i : Fin N, ∑ k : Fin K,
        (gradF i (localFullIterates g ηl P x cClient cGlob ξ i k.1) - gradF i x) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
  rw [avgLocalFullGrad_def, globalGrad_def]
  have hsum : ∑ i : Fin N, ∑ k : Fin K,
        (gradF i (localFullIterates g ηl P x cClient cGlob ξ i k.1) - gradF i x) =
      (∑ i : Fin N, ∑ k : Fin K, gradF i (localFullIterates g ηl P x cClient cGlob ξ i k.1)) -
      K • ∑ i : Fin N, gradF i x := by
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [Finset.smul_sum]
  have hsub : ((N : ℝ) * K)⁻¹ • ∑ i : Fin N, ∑ k : Fin K,
        (gradF i (localFullIterates g ηl P x cClient cGlob ξ i k.1) - gradF i x) =
      ((N : ℝ) * K)⁻¹ • ∑ i : Fin N, ∑ k : Fin K,
        gradF i (localFullIterates g ηl P x cClient cGlob ξ i k.1) -
      (N : ℝ)⁻¹ • ∑ i : Fin N, gradF i x := by
    rw [hsum, smul_sub]
    congr 1; rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; congr 1; field_simp [hN_ne, hK_ne]
  rw [hsub]; abel

/-- Bundled `MemLp _ 2` integrability and constant-gradient noise orthogonality for one round.
-/
theorem round_memLp_prep {d r N K : ℕ} {Ω Ωs : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ωs] {prob : Measure Ω} [IsProbabilityMeasure prob]
    {μ : Fin N → Measure Ωs} [∀ i, IsProbabilityMeasure (μ i)]
    (hN : 0 < N) (hK : 0 < K) {L σ : ℝ}
    {F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)}
    (hA1 : HasClientLipschitzGrad L F gradF)
    (hA2 : ∀ i, IsStochasticGradOracle (gradF i) σ (g i) (μ i))
    {P : Ω → Matrix (Fin r) (Fin d) ℝ} (hP : IsRandomSubspaceProjector r d P prob)
    (ηg ηl : ℝ) (x : EuclideanSpace ℝ (Fin d)) (cClient : Fin N → EuclideanSpace ℝ (Fin d))
    {cGlob : EuclideanSpace ℝ (Fin d)} (hc : cGlob = (N : ℝ)⁻¹ • ∑ i : Fin N, cClient i)
    {ξ : Fin N → Fin K → Ω → Ωs}
    (hξ_m : ∀ i k, Measurable (ξ i k)) (hξ_map : ∀ i k, prob.map (ξ i k) = μ i)
    (hIndep : iIndepFun (roundFamily P ξ) prob) :
    (∀ i (k : Fin K), MemLp (fun ω ↦ localProjIterates g ηl (P ω) x cClient cGlob
        (fun a b ↦ ξ a b ω) i k.1 - xProj (P ω) x) 2 prob) ∧
      (∀ i (k : Fin K), MemLp (fun ω ↦ gradF i (localFullIterates g ηl (P ω) x cClient cGlob
          (fun a b ↦ ξ a b ω) i k.1) - gradF i x) 2 prob) ∧
      MemLp (fun ω ↦ (projMat (P ω)).toEuclideanLin (globalGrad gradF x)) 2 prob ∧
      MemLp (fun ω ↦ (projMat (P ω)).toEuclideanLin (((N : ℝ) * K)⁻¹ • ∑ i : Fin N, ∑ k : Fin K,
        (gradF i (localFullIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k.1) -
          gradF i x))) 2 prob ∧
      MemLp (fun ω ↦ (projMat (P ω)).toEuclideanLin
        (avgLocalNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω))) 2 prob ∧
      MemLp (fun ω ↦ ((N : ℝ) * K)⁻¹ • ∑ i : Fin N, ∑ k : Fin K,
        (P ω)ᵀ.toEuclideanLin (localProjIterates g ηl (P ω) x cClient cGlob
          (fun a b ↦ ξ a b ω) i k.1 - xProj (P ω) x)) 2 prob ∧
      Integrable (fun ω ↦ globalObjective F
        (nextX g ηg ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω))) prob ∧
      ∫ ω, ⟪(projMat (P ω)).toEuclideanLin (globalGrad gradF x),
        (projMat (P ω)).toEuclideanLin
          (avgLocalNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω))⟫ ∂prob = 0 := by
  have hMem := round_memLp_iterates hA1 hA2 hP ηl x cClient cGlob hξ_m hξ_map hIndep
  have hF_lip := hasLipschitzGrad_globalObjective hN hA1
  have hΔ_L2 : ∀ i (k : Fin K), MemLp (fun ω ↦ localProjIterates g ηl (P ω) x cClient cGlob
      (fun a b ↦ ξ a b ω) i k.1 - xProj (P ω) x) 2 prob := fun i k ↦
    (hMem.1 i k.1).sub (memLp_xProj_apply hP.measurable hP.isOrthonormalCols (memLp_const x))
  have hδ_L2 : ∀ i (k : Fin K), MemLp (fun ω ↦ gradF i (localFullIterates g ηl (P ω) x cClient cGlob
      (fun a b ↦ ξ a b ω) i k.1) - gradF i x) 2 prob := fun i k ↦ by
    have hfun : (fun ω ↦ gradF i (localFullIterates g ηl (P ω) x cClient cGlob
        (fun a b ↦ ξ a b ω) i k.1) - gradF i x) =
        fun ω ↦ (localGrad g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k -
          localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k) - gradF i x := by
      funext ω; rw [localNoise_def]; abel
    rw [hfun]
    exact ((hMem.2.2.1 i k).sub (hMem.2.2.2 i k)).sub (memLp_const _)
  have hδBar_L2 : MemLp (fun ω ↦ ((N : ℝ) * K)⁻¹ • ∑ i : Fin N, ∑ k : Fin K,
      (gradF i (localFullIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k.1) -
        gradF i x)) 2 prob := by
    have hfun : (fun ω ↦ ((N : ℝ) * K)⁻¹ • ∑ i : Fin N, ∑ k : Fin K,
          (gradF i (localFullIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k.1) -
            gradF i x)) =
        fun ω ↦ ((N : ℝ) * K)⁻¹ • ∑ q : Fin N × Fin K, (gradF q.1 (localFullIterates g ηl (P ω)
          x cClient cGlob (fun a b ↦ ξ a b ω) q.1 q.2.1) - gradF q.1 x) := by
      ext ω; simp only [Fintype.sum_prod_type]
    rw [hfun]
    have hsum : MemLp (fun ω ↦ ∑ q : Fin N × Fin K, (gradF q.1 (localFullIterates g ηl (P ω) x
        cClient cGlob (fun a b ↦ ξ a b ω) q.1 q.2.1) - gradF q.1 x)) 2 prob := by
      have : (fun ω ↦ ∑ q : Fin N × Fin K, (gradF q.1 (localFullIterates g ηl (P ω) x
          cClient cGlob (fun a b ↦ ξ a b ω) q.1 q.2.1) - gradF q.1 x)) =
          ∑ q ∈ (Finset.univ : Finset (Fin N × Fin K)), fun ω ↦
            gradF q.1 (localFullIterates g ηl (P ω) x cClient cGlob
              (fun a b ↦ ξ a b ω) q.1 q.2.1) - gradF q.1 x := funext fun ω ↦ by simp
      rw [this]
      exact memLp_finsetSum' Finset.univ fun q _ ↦ hδ_L2 q.1 q.2
    exact hsum.const_smul (((N : ℝ) * K)⁻¹)
  have hξBar_L2 : MemLp (fun ω ↦ avgLocalNoise gradF g ηl (P ω) x cClient cGlob
      (fun a b ↦ ξ a b ω)) 2 prob := by
    have hfun : (fun ω ↦ avgLocalNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω)) =
        fun ω ↦ ((N : ℝ) * K)⁻¹ • ∑ q : Fin N × Fin K, localNoise gradF g ηl (P ω) x cClient
          cGlob (fun a b ↦ ξ a b ω) q.1 q.2 := by
      ext ω; rw [avgLocalNoise_def, Fintype.sum_prod_type]
    rw [hfun]
    have hsum : MemLp (fun ω ↦ ∑ q : Fin N × Fin K, localNoise gradF g ηl (P ω) x cClient cGlob
        (fun a b ↦ ξ a b ω) q.1 q.2) 2 prob := by
      have : (fun ω ↦ ∑ q : Fin N × Fin K, localNoise gradF g ηl (P ω) x cClient cGlob
          (fun a b ↦ ξ a b ω) q.1 q.2) =
          ∑ q ∈ (Finset.univ : Finset (Fin N × Fin K)), fun ω ↦
            localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) q.1 q.2 :=
        funext fun ω ↦ by simp
      rw [this]
      exact memLp_finsetSum' Finset.univ fun q _ ↦ hMem.2.2.2 q.1 q.2
    exact hsum.const_smul (((N : ℝ) * K)⁻¹)
  have hpGt_L2 :=
    memLp_projMat_apply hP.measurable hP.isOrthonormalCols
      (memLp_const (μ := prob) (globalGrad gradF x))
  have hpδ_L2 := memLp_projMat_apply hP.measurable hP.isOrthonormalCols hδBar_L2
  have hpξ_L2 := memLp_projMat_apply hP.measurable hP.isOrthonormalCols hξBar_L2
  have hvBar_L2 : MemLp (fun ω ↦ ((N : ℝ) * K)⁻¹ • ∑ i : Fin N, ∑ k : Fin K,
      (P ω)ᵀ.toEuclideanLin (localProjIterates g ηl (P ω) x cClient cGlob
        (fun a b ↦ ξ a b ω) i k.1 - xProj (P ω) x)) 2 prob := by
    have hfun : (fun ω ↦ ((N : ℝ) * K)⁻¹ • ∑ i : Fin N, ∑ k : Fin K, (P ω)ᵀ.toEuclideanLin
          (localProjIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k.1 -
            xProj (P ω) x)) =
        fun ω ↦ ((N : ℝ) * K)⁻¹ • ∑ q : Fin N × Fin K, (P ω)ᵀ.toEuclideanLin
          (localProjIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) q.1 q.2.1 -
            xProj (P ω) x) := by
      ext ω; simp only [Fintype.sum_prod_type]
    rw [hfun]
    have hsum : MemLp (fun ω ↦ ∑ q : Fin N × Fin K, (P ω)ᵀ.toEuclideanLin
        (localProjIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) q.1 q.2.1 -
          xProj (P ω) x)) 2 prob := by
      have : (fun ω ↦ ∑ q : Fin N × Fin K, (P ω)ᵀ.toEuclideanLin (localProjIterates g ηl (P ω) x
          cClient cGlob (fun a b ↦ ξ a b ω) q.1 q.2.1 - xProj (P ω) x)) =
          ∑ q ∈ (Finset.univ : Finset (Fin N × Fin K)), fun ω ↦ (P ω)ᵀ.toEuclideanLin
            (localProjIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) q.1 q.2.1 -
              xProj (P ω) x) := funext fun ω ↦ by simp
      rw [this]
      exact memLp_finsetSum' Finset.univ fun q _ ↦
        memLp_transpose_apply hP.measurable hP.isOrthonormalCols (hΔ_L2 q.1 q.2)
    exact hsum.const_smul (((N : ℝ) * K)⁻¹)
  have hxNext_L2 : MemLp (fun ω ↦
      nextX g ηg ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) - x) 2 prob := by
    have hfun : (fun ω ↦ nextX g ηg ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) - x) =
        fun ω ↦ -(effectiveStepSize ηg ηl K •
          ((projMat (P ω)).toEuclideanLin (globalGrad gradF x) +
            (projMat (P ω)).toEuclideanLin (((N : ℝ) * K)⁻¹ • ∑ i : Fin N, ∑ k : Fin K,
              (gradF i (localFullIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k.1) -
                gradF i x)) +
            (projMat (P ω)).toEuclideanLin
              (avgLocalNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω)))) := by
      ext ω
      rw [nextX_eq_sub_projMat_avg hN hK gradF g ηg ηl (P ω) x cClient hc,
        avgLocalFullGrad_eq_globalGrad_add hN hK, map_add, map_add]
      abel
    rw [hfun]
    exact (((hpGt_L2.add hpδ_L2).add hpξ_L2).const_smul (effectiveStepSize ηg ηl K)).neg
  have hGt_zero : ∫ ω, ⟪(projMat (P ω)).toEuclideanLin (globalGrad gradF x),
      (projMat (P ω)).toEuclideanLin
        (avgLocalNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω))⟫ ∂prob = 0 := by
    have hcongr : (fun ω ↦ ⟪(projMat (P ω)).toEuclideanLin (globalGrad gradF x),
        (projMat (P ω)).toEuclideanLin
          (avgLocalNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω))⟫) =
        fun ω ↦ ((N : ℝ) * K)⁻¹ * ∑ i : Fin N, ∑ k : Fin K,
          ⟪(projMat (P ω)).toEuclideanLin (globalGrad gradF x),
            (projMat (P ω)).toEuclideanLin (localNoise gradF g ηl (P ω) x cClient cGlob
              (fun a b ↦ ξ a b ω) i k)⟫ := by
      ext ω; rw [avgLocalNoise_def, map_smul, map_sum, inner_smul_right, inner_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_sum, inner_sum]
    have hint_k : ∀ i k, Integrable (fun ω ↦ ⟪(projMat (P ω)).toEuclideanLin (globalGrad gradF x),
        (projMat (P ω)).toEuclideanLin (localNoise gradF g ηl (P ω) x cClient cGlob
          (fun a b ↦ ξ a b ω) i k)⟫) prob := fun i k ↦
      integrable_inner_memLp hpGt_L2 (memLp_projMat_apply hP.measurable hP.isOrthonormalCols
        (hMem.2.2.2 i k))
    rw [hcongr, integral_const_mul, integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun k _ ↦ hint_k i k]
    have hs0 : ∑ i : Fin N, ∫ ω, (∑ k : Fin K, ⟪(projMat (P ω)).toEuclideanLin (globalGrad gradF x),
        (projMat (P ω)).toEuclideanLin (localNoise gradF g ηl (P ω) x cClient cGlob
          (fun a b ↦ ξ a b ω) i k)⟫) ∂prob = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [integral_finsetSum _ fun k _ ↦ hint_k i k]
      exact Finset.sum_eq_zero fun k _ ↦
        integral_projMat_const_inner_localNoise_eq_zero hA1 hA2 hP ηl x cClient cGlob
          hξ_m hξ_map hIndep _ i k
    rw [hs0, mul_zero]
  exact ⟨hΔ_L2, hδ_L2, hpGt_L2, hpδ_L2, hpξ_L2, hvBar_L2, integrable_of_lip hF_lip x hxNext_L2,
    hGt_zero⟩

/-- Smoothness bound `‖(projMat P) δ̄‖^2 ≤ L^2 * avg_drift`. -/
theorem norm_projMat_avgGradDiff_sq_le {d r N K : ℕ} {Ωs : Type*}
    (hN : 0 < N) (hK : 0 < K) {L : ℝ}
    {F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)}
    (hA1 : HasClientLipschitzGrad L F gradF) {P : Matrix (Fin r) (Fin d) ℝ}
    (hP : Pᵀ.IsOrthonormalCols) (ηl : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (cClient : Fin N → EuclideanSpace ℝ (Fin d)) (cGlob : EuclideanSpace ℝ (Fin d))
    (ξ : Fin N → Fin K → Ωs) :
    ‖(projMat P).toEuclideanLin (((N : ℝ) * K)⁻¹ • ∑ i : Fin N, ∑ k : Fin K,
        (gradF i (localFullIterates g ηl P x cClient cGlob ξ i k.1) - gradF i x))‖ ^ 2 ≤
      L ^ 2 * (((N : ℝ) * K)⁻¹ * ∑ i : Fin N, ∑ k : Fin K,
        ‖localProjIterates g ηl P x cClient cGlob ξ i k.1 - xProj P x‖ ^ 2) := by
  have hA1' := hasClientLipschitzGrad_iff.1 hA1
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
  have h1 : ‖(projMat P).toEuclideanLin (((N : ℝ) * K)⁻¹ • ∑ i : Fin N, ∑ k : Fin K,
        (gradF i (localFullIterates g ηl P x cClient cGlob ξ i k.1) - gradF i x))‖ ^ 2 ≤
      ‖((N : ℝ) * K)⁻¹ • ∑ i : Fin N, ∑ k : Fin K,
        (gradF i (localFullIterates g ηl P x cClient cGlob ξ i k.1) - gradF i x)‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_projMat_le hP _) 2
  refine h1.trans ?_
  have hsum_eq : (∑ i : Fin N, ∑ k : Fin K,
      (gradF i (localFullIterates g ηl P x cClient cGlob ξ i k.1) - gradF i x)) =
      ∑ q : Fin N × Fin K,
        (gradF q.1 (localFullIterates g ηl P x cClient cGlob ξ q.1 q.2.1) - gradF q.1 x) :=
    (Fintype.sum_prod_type fun q : Fin N × Fin K ↦
      gradF q.1 (localFullIterates g ηl P x cClient cGlob ξ q.1 q.2.1) - gradF q.1 x).symm
  rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, hsum_eq]
  have hsum := norm_sum_sq_le_card_mul (Finset.univ : Finset (Fin N × Fin K))
    (fun q ↦ gradF q.1 (localFullIterates g ηl P x cClient cGlob ξ q.1 q.2.1) - gradF q.1 x)
  have hsum_rhs : (∑ q : Fin N × Fin K,
      ‖gradF q.1 (localFullIterates g ηl P x cClient cGlob ξ q.1 q.2.1) - gradF q.1 x‖ ^ 2) =
      ∑ i : Fin N, ∑ k : Fin K,
        ‖gradF i (localFullIterates g ηl P x cClient cGlob ξ i k.1) - gradF i x‖ ^ 2 :=
    Fintype.sum_prod_type _
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Nat.cast_mul, hsum_rhs] at hsum
  have hlip_sum : ∑ i : Fin N, ∑ k : Fin K,
        ‖gradF i (localFullIterates g ηl P x cClient cGlob ξ i k.1) - gradF i x‖ ^ 2 ≤
      L ^ 2 * ∑ i : Fin N, ∑ k : Fin K,
        ‖localProjIterates g ηl P x cClient cGlob ξ i k.1 - xProj P x‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
    have hlip := (hA1' i).lipschitz (localFullIterates g ηl P x cClient cGlob ξ i k.1) x
    rw [norm_localFullIterates_sub g ηl hP] at hlip
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hlip 2
  calc ((N : ℝ) * K)⁻¹ ^ 2 * ‖∑ q : Fin N × Fin K,
          (gradF q.1 (localFullIterates g ηl P x cClient cGlob ξ q.1 q.2.1) - gradF q.1 x)‖ ^ 2
      ≤ ((N : ℝ) * K)⁻¹ ^ 2 * (((N : ℝ) * K) * (L ^ 2 * ∑ i : Fin N, ∑ k : Fin K,
          ‖localProjIterates g ηl P x cClient cGlob ξ i k.1 - xProj P x‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_left hlip_sum (by positivity)))
          (by positivity)
    _ = L ^ 2 * (((N : ℝ) * K)⁻¹ * ∑ i : Fin N, ∑ k : Fin K,
          ‖localProjIterates g ηl P x cClient cGlob ξ i k.1 - xProj P x‖ ^ 2) := by
        field_simp [hN_ne, hK_ne]

/-- Jensen bound `‖v̄‖^2 ≤ avg_drift` for lifted projected local drifts. -/
theorem norm_vBar_sq_le {d r N K : ℕ} (hN : 0 < N) (hK : 0 < K)
    {P : Matrix (Fin r) (Fin d) ℝ} (hP : Pᵀ.IsOrthonormalCols)
    (Δ : Fin N → Fin K → EuclideanSpace ℝ (Fin r)) :
    ‖((N : ℝ) * K)⁻¹ • ∑ i : Fin N, ∑ k : Fin K, Pᵀ.toEuclideanLin (Δ i k)‖ ^ 2 ≤
      ((N : ℝ) * K)⁻¹ * ∑ i : Fin N, ∑ k : Fin K, ‖Δ i k‖ ^ 2 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
  have hsum_eq : (∑ i : Fin N, ∑ k : Fin K, Pᵀ.toEuclideanLin (Δ i k)) =
      ∑ q : Fin N × Fin K, Pᵀ.toEuclideanLin (Δ q.1 q.2) :=
    (Fintype.sum_prod_type fun q : Fin N × Fin K ↦ Pᵀ.toEuclideanLin (Δ q.1 q.2)).symm
  rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, hsum_eq]
  have hsum := norm_sum_sq_le_card_mul (Finset.univ : Finset (Fin N × Fin K))
    (fun q ↦ Pᵀ.toEuclideanLin (Δ q.1 q.2))
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Nat.cast_mul] at hsum
  have hisom : ∑ i : Fin N × Fin K, ‖Pᵀ.toEuclideanLin (Δ i.1 i.2)‖ ^ 2 =
      ∑ i : Fin N, ∑ k : Fin K, ‖Δ i k‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      rw [norm_transpose_toEuclideanLin hP]
  rw [hisom] at hsum
  calc ((N : ℝ) * K)⁻¹ ^ 2 * ‖∑ q : Fin N × Fin K, Pᵀ.toEuclideanLin (Δ q.1 q.2)‖ ^ 2
      ≤ ((N : ℝ) * K)⁻¹ ^ 2 * (((N : ℝ) * K) * ∑ i : Fin N, ∑ k : Fin K, ‖Δ i k‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ((N : ℝ) * K)⁻¹ * ∑ i : Fin N, ∑ k : Fin K, ‖Δ i k‖ ^ 2 := by
        field_simp [hN_ne, hK_ne]

/-- Degenerate boundary case `effectiveStepSize ηg ηl K = 0` of Lemma 3. -/
theorem oneRoundProgress_of_eta_zero {d r N K : ℕ} {Ω Ωs : Type*}
    [MeasurableSpace Ω] {prob : Measure Ω} [IsProbabilityMeasure prob]
    {L σ : ℝ} {F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)}
    (hN : 0 < N) (hK : 0 < K)
    (P : Ω → Matrix (Fin r) (Fin d) ℝ) (ηg ηl : ℝ) (hη0 : effectiveStepSize ηg ηl K = 0)
    (x : EuclideanSpace ℝ (Fin d)) (cClient : Fin N → EuclideanSpace ℝ (Fin d))
    {cGlob : EuclideanSpace ℝ (Fin d)} (hc : cGlob = (N : ℝ)⁻¹ • ∑ i : Fin N, cClient i)
    (ξ : Fin N → Fin K → Ω → Ωs) :
    ∫ ω, globalObjective F (nextX g ηg ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω)) ∂prob ≤
      globalObjective F x -
        (subspaceRatio r d * effectiveStepSize ηg ηl K / 4) * ‖globalGrad gradF x‖ ^ 2 +
        L * effectiveStepSize ηg ηl K ^ 2 / (2 * (N : ℝ) * K) * σ ^ 2 +
        3 / 2 * L ^ 2 * effectiveStepSize ηg ηl K *
          (((N : ℝ) * K)⁻¹ * ∑ i : Fin N, ∑ k : Fin K,
            ∫ ω, ‖localProjIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k.1 -
              xProj (P ω) x‖ ^ 2 ∂prob) := by
  have hnext : ∀ ω, nextX g ηg ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) = x := fun ω ↦ by
    rw [nextX_eq_sub_projMat_avg hN hK gradF g ηg ηl (P ω) x cClient hc, hη0, zero_smul, sub_zero]
  simp_rw [hnext, hη0]
  simp [integral_const, probReal_univ]

/-- Smoothness boundary case `L = 0` of Lemma 3. -/
theorem oneRoundProgress_of_L_zero {d r N K : ℕ} {Ω Ωs : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ωs] {prob : Measure Ω} [IsProbabilityMeasure prob]
    {μ : Fin N → Measure Ωs} [∀ i, IsProbabilityMeasure (μ i)]
    (hN : 0 < N) (hK : 0 < K) {σ : ℝ}
    {F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)}
    (hA1 : HasClientLipschitzGrad 0 F gradF)
    (hA2 : ∀ i, IsStochasticGradOracle (gradF i) σ (g i) (μ i))
    {P : Ω → Matrix (Fin r) (Fin d) ℝ} (hP : IsRandomSubspaceProjector r d P prob)
    {ηg ηl : ℝ} (hηg : 0 ≤ ηg) (hηl : 0 ≤ ηl)
    (x : EuclideanSpace ℝ (Fin d)) (cClient : Fin N → EuclideanSpace ℝ (Fin d))
    {cGlob : EuclideanSpace ℝ (Fin d)} (hc : cGlob = (N : ℝ)⁻¹ • ∑ i : Fin N, cClient i)
    {ξ : Fin N → Fin K → Ω → Ωs}
    (hξ_m : ∀ i k, Measurable (ξ i k)) (hξ_map : ∀ i k, prob.map (ξ i k) = μ i)
    (hIndep : iIndepFun (roundFamily P ξ) prob) :
    ∫ ω, globalObjective F (nextX g ηg ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω)) ∂prob ≤
      globalObjective F x -
        (subspaceRatio r d * effectiveStepSize ηg ηl K / 4) * ‖globalGrad gradF x‖ ^ 2 +
        0 * effectiveStepSize ηg ηl K ^ 2 / (2 * (N : ℝ) * K) * σ ^ 2 +
        3 / 2 * 0 ^ 2 * effectiveStepSize ηg ηl K *
          (((N : ℝ) * K)⁻¹ * ∑ i : Fin N, ∑ k : Fin K,
            ∫ ω, ‖localProjIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k.1 -
              xProj (P ω) x‖ ^ 2 ∂prob) := by
  let ηt : ℝ := effectiveStepSize ηg ηl K
  have hηt_nn : 0 ≤ ηt := by dsimp [ηt]; rw [effectiveStepSize_def]; positivity
  have hA1' := hasClientLipschitzGrad_iff.1 hA1
  have hF_lip := hasLipschitzGrad_globalObjective hN hA1
  obtain ⟨_, _, hpGt_L2, _, hpξ_L2, _, hFx_int, hGt_zero⟩ :=
    round_memLp_prep hN hK hA1 hA2 hP ηg ηl x cClient hc hξ_m hξ_map hIndep
  have hgBar_eq : ∀ ω, avgLocalFullGrad gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) =
      globalGrad gradF x := fun ω ↦ by
    rw [avgLocalFullGrad_eq_globalGrad_add hN hK]
    have hzero : ∑ i : Fin N, ∑ k : Fin K, (gradF i (localFullIterates g ηl (P ω) x cClient cGlob
        (fun a b ↦ ξ a b ω) i k.1) - gradF i x) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun k _ ↦ by
        have hlip := (hA1' i).lipschitz (localFullIterates g ηl (P ω) x cClient cGlob
          (fun a b ↦ ξ a b ω) i k.1) x
        rw [zero_mul, norm_le_zero_iff] at hlip
        exact hlip
    rw [hzero, smul_zero, add_zero]
  have hpG_sq_int := hpGt_L2.integrable_norm_pow (by norm_num)
  have hcross_int := integrable_inner_memLp hpGt_L2 hpξ_L2
  have hpt : ∀ ω, globalObjective F (nextX g ηg ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω)) ≤
      globalObjective F x - ηt * ‖(projMat (P ω)).toEuclideanLin (globalGrad gradF x)‖ ^ 2 -
        ηt * ⟪(projMat (P ω)).toEuclideanLin (globalGrad gradF x),
          (projMat (P ω)).toEuclideanLin (avgLocalNoise gradF g ηl (P ω) x cClient cGlob
            (fun a b ↦ ξ a b ω))⟫ := fun ω ↦ by
    have hnext_eq : nextX g ηg ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) =
        x - effectiveStepSize ηg ηl K •
          ((projMat (P ω)).toEuclideanLin (globalGrad gradF x) +
            (projMat (P ω)).toEuclideanLin (avgLocalNoise gradF g ηl (P ω) x cClient cGlob
              (fun a b ↦ ξ a b ω))) := by
      rw [nextX_eq_sub_projMat_avg hN hK gradF g ηg ηl (P ω) x cClient hc, hgBar_eq ω, map_add]
    have hdesc := hF_lip.apply_le_add_inner_add_div_norm_sq x
      (nextX g ηg ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω))
    rw [zero_div, zero_mul, add_zero, hnext_eq, sub_sub_cancel_left, inner_neg_right,
      real_inner_smul_right, inner_add_right] at hdesc
    have h1 : ⟪globalGrad gradF x, (projMat (P ω)).toEuclideanLin (globalGrad gradF x)⟫ =
        ‖(projMat (P ω)).toEuclideanLin (globalGrad gradF x)‖ ^ 2 :=
      (norm_projMat_sq_eq_inner (hP.isOrthonormalCols ω) _).symm
    have h2 : ⟪globalGrad gradF x, (projMat (P ω)).toEuclideanLin
          (avgLocalNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω))⟫ =
        ⟪(projMat (P ω)).toEuclideanLin (globalGrad gradF x), (projMat (P ω)).toEuclideanLin
          (avgLocalNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω))⟫ := by
      conv_lhs => rhs; rw [← projMat_projMat (hP.isOrthonormalCols ω)]
      rw [← inner_projMat_left]
    rw [h1, h2] at hdesc
    rw [hnext_eq]
    linarith
  have hrhs_int := ((integrable_const (globalObjective F x)).sub (hpG_sq_int.const_mul ηt)).sub
    (hcross_int.const_mul ηt)
  have hmono := integral_mono hFx_int hrhs_int hpt
  have hi1 := integral_sub ((integrable_const (globalObjective F x)).sub
    (hpG_sq_int.const_mul ηt)) (hcross_int.const_mul ηt)
  have hi2 := integral_sub (integrable_const (globalObjective F x)) (hpG_sq_int.const_mul ηt)
  dsimp only [Pi.sub_apply] at hi1 hi2 hmono
  rw [hi1, hi2, integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_const_mul, integral_norm_projMat_sq hP, hGt_zero, mul_zero, sub_zero] at hmono
  have hdrop : subspaceRatio r d * ηt / 4 * ‖globalGrad gradF x‖ ^ 2 ≤
      ηt * (subspaceRatio r d * ‖globalGrad gradF x‖ ^ 2) := by
    have : 0 ≤ subspaceRatio r d * ηt * ‖globalGrad gradF x‖ ^ 2 :=
      mul_nonneg (mul_nonneg (subspaceRatio_nonneg r d) hηt_nn) (sq_nonneg _)
    linarith
  have hrhs_simp : globalObjective F x -
      (subspaceRatio r d * effectiveStepSize ηg ηl K / 4) * ‖globalGrad gradF x‖ ^ 2 +
      0 * effectiveStepSize ηg ηl K ^ 2 / (2 * (N : ℝ) * K) * σ ^ 2 +
      3 / 2 * 0 ^ 2 * effectiveStepSize ηg ηl K *
        (((N : ℝ) * K)⁻¹ * ∑ i : Fin N, ∑ k : Fin K,
          ∫ ω, ‖localProjIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k.1 -
            xProj (P ω) x‖ ^ 2 ∂prob) =
      globalObjective F x - (subspaceRatio r d * ηt / 4) * ‖globalGrad gradF x‖ ^ 2 := by
    dsimp [ηt]; ring
  rw [hrhs_simp]; linarith

end RoundPrep

end Papers.arxiv_2604_25467

end
