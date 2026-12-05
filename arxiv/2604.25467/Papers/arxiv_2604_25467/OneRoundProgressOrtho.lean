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

public import Papers.arxiv_2604_25467.ProbAPI

/-!
# Leave-One-Out Measurability and Orthogonality for Lemma 3

Causal leave-one-out `blockSigma` measurability and $L^2$ orthogonality identities between
projected gradients, projected iterate drift, and projected local gradient noise for Lemma 3
(`lemma:one_round_progress`).

## Main declarations

* `inner_projMat_transpose`, `inner_projMat_projMat`: projected inner-product identities.
* `integral_projMat_const_inner_localNoise_eq_zero`, `integral_projMat_avgLocalNoise_norm_sq_le`:
  mean-zero orthogonality with constant directions and `σ^2 / (N K)` variance bound.
* `integral_xProj_delta_inner_xProj_localNoise_eq_zero`,
  `integral_xProj_localNoise_inner_eq_zero`, `integral_delta_inner_xProj_localNoise_eq_zero`,
  `integral_delta_inner_xProj_localNoise_eq`: causal orthogonality and exact cross-term expansion.

## Source correspondence

* `theory.tex` (`sec:theory`): Lemma `\label{lemma:one_round_progress}` (`L279--L664`), providing
  the cross-term orthogonality and variance infrastructure for the two-regime proof.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2604_25467

section MeasurabilityAndOrtho

private lemma measurable_xProj_const_mS {d r : ℕ} {Ω : Type*} [mS : MeasurableSpace Ω]
    {P : Ω → Matrix (Fin r) (Fin d) ℝ} (hP : Measurable[mS] P) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable[mS] (fun ω ↦ xProj (P ω) x) := by
  have h0 : (fun ω ↦ xProj (P ω) x) = fun ω ↦ (P ω).toEuclideanLin x :=
    funext fun ω ↦ xProj_def _ _
  rw [h0]
  exact (continuous_matrix_toEuclideanLin_apply x).measurable.comp hP

private lemma measurable_localProjIterates_compl_step {d r N K : ℕ} {Ω Ωs : Type*}
    [mS : MeasurableSpace Ω] [MeasurableSpace Ωs]
    {g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)}
    (hg : ∀ i : Fin N, StronglyMeasurable (Function.uncurry (g i)))
    (ηl : ℝ) (P : Ω → Matrix (Fin r) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (cClient : Fin N → EuclideanSpace ℝ (Fin d))
    (cGlob : EuclideanSpace ℝ (Fin d)) (ξ : Fin N → Fin K → Ω → Ωs)
    (i : Fin N) {k : ℕ} (hk : k < K)
    (hP_m : Measurable[mS] P)
    (ihk : Measurable[mS]
      (fun ω ↦ localProjIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k))
    (hξk : Measurable[mS] (ξ i ⟨k, hk⟩)) :
    Measurable[mS]
      (fun ω ↦ localProjIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i (k + 1)) := by
  have hcongr : (fun ω ↦ localProjIterates g ηl (P ω) x cClient cGlob
      (fun a b ↦ ξ a b ω) i (k + 1)) =
      fun ω ↦
        localProjIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k -
          ηl • (xProj (P ω) (g i
            ((P ω)ᵀ.toEuclideanLin
              (localProjIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k) +
                xRes (P ω) x)
            (ξ i ⟨k, hk⟩ ω)) - xProj (P ω) (cClient i) + xProj (P ω) cGlob) :=
    funext fun ω ↦ localProjIterates_succ_of_lt _ _ _ _ _ _ _ _ hk
  rw [hcongr]
  have hT := continuous_transpose_toEuclideanLin_prod.measurable.comp (hP_m.prodMk ihk)
  have hxRes_m := (continuous_xRes_apply x).measurable.comp hP_m
  have hg_m := (hg i).measurable.comp ((hT.add hxRes_m).prodMk hξk)
  have hproj_g := continuous_xProj_prod.measurable.comp (hP_m.prodMk hg_m)
  have hc1 := measurable_xProj_const_mS hP_m (cClient i)
  have hc2 := measurable_xProj_const_mS hP_m cGlob
  exact ihk.sub (((hproj_g.sub hc1).add hc2).const_smul ηl)

private lemma measurable_localFullIterates_mS {d r N K : ℕ} {Ω Ωs : Type*}
    [mS : MeasurableSpace Ω]
    (g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d))
    (ηl : ℝ) (P : Ω → Matrix (Fin r) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (cClient : Fin N → EuclideanSpace ℝ (Fin d))
    (cGlob : EuclideanSpace ℝ (Fin d)) (ξ : Fin N → Fin K → Ω → Ωs)
    (i : Fin N) (k : ℕ) (hP_m : Measurable[mS] P)
    (hProj_m : Measurable[mS]
      (fun ω ↦ localProjIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k)) :
    Measurable[mS]
      (fun ω ↦ localFullIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k) := by
  have hfun : (fun ω ↦ localFullIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k) =
      fun ω ↦ (P ω)ᵀ.toEuclideanLin (localProjIterates g ηl (P ω) x cClient cGlob
        (fun a b ↦ ξ a b ω) i k) + xRes (P ω) x :=
    funext fun ω ↦ localFullIterates_def _ _ _ _ _ _ _ _ _
  rw [hfun]
  exact (continuous_transpose_toEuclideanLin_prod.measurable.comp (hP_m.prodMk hProj_m)).add
    ((continuous_xRes_apply x).measurable.comp hP_m)

private lemma measurable_prodMk_mS {α β γ : Type*} [mS : MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {f : α → β} {g : α → γ}
    (hf : Measurable[mS] f) (hg : Measurable[mS] g) :
    Measurable[mS] (fun a ↦ (f a, g a)) :=
  hf.prodMk hg

private lemma measurable_localProjIterates_compl {d r N K : ℕ} {Ω Ωs : Type*}
    [MeasurableSpace Ωs]
    {g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)}
    (hg : ∀ i : Fin N, StronglyMeasurable (Function.uncurry (g i)))
    (ηl : ℝ) (P : Ω → Matrix (Fin r) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (cClient : Fin N → EuclideanSpace ℝ (Fin d))
    (cGlob : EuclideanSpace ℝ (Fin d)) (ξ : Fin N → Fin K → Ω → Ωs)
    (j : Fin N) (m : Fin K) (i : Fin N) :
    ∀ k : ℕ, (i ≠ j ∨ k ≤ m.1) →
      Measurable[blockSigma (roundFamily P ξ) ({some (j, m)}ᶜ)]
        (fun ω ↦ localProjIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k) := by
  let S : Set (Option (Fin N × Fin K)) := {some (j, m)}ᶜ
  have hP_m := measurable_P_blockSigma P ξ (S := S) (by simp [S])
  intro k hdisj
  induction k with
  | zero =>
    have h0 : (fun ω ↦ localProjIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i 0) =
        fun ω ↦ xProj (P ω) x := funext fun ω ↦ localProjIterates_zero _ _ _ _ _ _ _ _
    rw [h0]
    exact measurable_xProj_const_mS (mS := blockSigma (roundFamily P ξ) S) hP_m x
  | succ k ih =>
    have ihk := ih (hdisj.imp id Nat.le_of_succ_le)
    by_cases hk : k < K
    · have hmem : some (i, ⟨k, hk⟩) ∈ S := by
        simp only [S, Set.mem_compl_iff, Set.mem_singleton_iff, Option.some.injEq, Prod.ext_iff]
        rintro ⟨rfl, hkm⟩
        rcases hdisj with hne | hle
        · exact hne rfl
        · have : k = m.1 := congrArg Fin.val hkm; omega
      exact measurable_localProjIterates_compl_step (mS := blockSigma (roundFamily P ξ) S)
        hg ηl P x cClient cGlob ξ i hk hP_m ihk (measurable_xi_blockSigma P ξ hmem)
    · have hcongr : (fun ω ↦ localProjIterates g ηl (P ω) x cClient cGlob
          (fun a b ↦ ξ a b ω) i (k + 1)) =
          fun ω ↦ localProjIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k :=
        funext fun ω ↦ localProjIterates_succ_of_not_lt _ _ _ _ _ _ _ _ hk
      rw [hcongr]
      exact ihk

private lemma measurable_localFullIterates_compl {d r N K : ℕ} {Ω Ωs : Type*}
    [MeasurableSpace Ωs]
    {g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)}
    (hg : ∀ i : Fin N, StronglyMeasurable (Function.uncurry (g i)))
    (ηl : ℝ) (P : Ω → Matrix (Fin r) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (cClient : Fin N → EuclideanSpace ℝ (Fin d))
    (cGlob : EuclideanSpace ℝ (Fin d)) (ξ : Fin N → Fin K → Ω → Ωs)
    (j : Fin N) (m : Fin K) (i : Fin N) (k : ℕ) (hdisj : i ≠ j ∨ k ≤ m.1) :
    Measurable[blockSigma (roundFamily P ξ) ({some (j, m)}ᶜ)]
      (fun ω ↦ localFullIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k) :=
  measurable_localFullIterates_mS (mS := blockSigma (roundFamily P ξ) ({some (j, m)}ᶜ))
    g ηl P x cClient cGlob ξ i k
    (measurable_P_blockSigma P ξ (S := {some (j, m)}ᶜ) (by simp))
    (measurable_localProjIterates_compl hg ηl P x cClient cGlob ξ j m i k hdisj)

private lemma oracle_compl_facts {d r N K : ℕ} {Ω Ωs : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ωs] {prob : Measure Ω} [IsProbabilityMeasure prob]
    {μ : Fin N → Measure Ωs} [∀ i, IsProbabilityMeasure (μ i)]
    {L σ : ℝ} {F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)}
    (hA1 : HasClientLipschitzGrad L F gradF)
    (hA2 : ∀ i, IsStochasticGradOracle (gradF i) σ (g i) (μ i))
    {P : Ω → Matrix (Fin r) (Fin d) ℝ} (hP : IsRandomSubspaceProjector r d P prob)
    (ηl : ℝ) (x : EuclideanSpace ℝ (Fin d)) (cClient : Fin N → EuclideanSpace ℝ (Fin d))
    (cGlob : EuclideanSpace ℝ (Fin d)) {ξ : Fin N → Fin K → Ω → Ωs}
    (hξ_m : ∀ i k, Measurable (ξ i k)) (hξ_map : ∀ i k, prob.map (ξ i k) = μ i)
    (hIndep : iIndepFun (roundFamily P ξ) prob)
    (j : Fin N) (m : Fin K) {W : Ω → EuclideanSpace ℝ (Fin d)}
    (hW_block : Measurable[blockSigma (roundFamily P ξ) ({some (j, m)}ᶜ)] W)
    (hW_L2 : MemLp W 2 prob) :
    ∫ ω, ‖localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) j m‖ ^ 2 ∂prob ≤
        σ ^ 2 ∧
      ∫ ω, ⟪W ω, localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) j m⟫ ∂prob =
        0 := by
  have hA1' := hasClientLipschitzGrad_iff.1 hA1
  have hg_sm : ∀ i : Fin N, StronglyMeasurable (Function.uncurry (g i)) :=
    fun i ↦ (hA2 i).stronglyMeasurable
  have hle : blockSigma (roundFamily P ξ) ({some (j, m)}ᶜ) ≤
      (inferInstance : MeasurableSpace Ω) :=
    blockSigma_le _ fun o _ ↦ measurable_roundFamily hP.measurable hξ_m o
  let Y : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    localFullIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) j m.1
  have hY_block := measurable_localFullIterates_compl hg_sm ηl P x cClient cGlob ξ j m j m.1
    (Or.inr le_rfl)
  have hMem := round_memLp_iterates hA1 hA2 hP ηl x cClient cGlob hξ_m hξ_map hIndep
  have hInd := indepFun_of_blockSigma_not_mem hP.measurable hξ_m hIndep
    (S := {some (j, m)}ᶜ) (i := j) (k := m) (by simp)
    (measurable_prodMk_mS (mS := blockSigma (roundFamily P ξ) ({some (j, m)}ᶜ))
      hW_block hY_block)
  have hOrac := oracle_indep_facts (hA2 j) ⟨L, (hA1' j).lipschitz⟩ (hW_block.mono hle le_rfl)
    hW_L2 (hY_block.mono hle le_rfl) (hMem.2.1 j m.1) (hξ_m j m) (hξ_map j m) hInd
  have hnoise_pt : ∀ ω, localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) j m =
      g j (Y ω) (ξ j m ω) - gradF j (Y ω) := fun ω ↦ by
    rw [localNoise_def, localGrad_def]
  simp_rw [hnoise_pt]
  exact ⟨hOrac.2.2.1, hOrac.2.2.2⟩

/-- Inner-product adjointness for `projMat P` against `Pᵀ` when `Pᵀ.IsOrthonormalCols`. -/
theorem inner_projMat_transpose {d r : ℕ} {P : Matrix (Fin r) (Fin d) ℝ}
    (hP : Pᵀ.IsOrthonormalCols) (u : EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin r)) :
    ⟪(projMat P).toEuclideanLin u, Pᵀ.toEuclideanLin v⟫ = ⟪xProj P u, v⟫ := by
  rw [← transpose_toEuclideanLin_xProj, inner_toEuclideanLin_left_transpose,
    Matrix.transpose_transpose, ← mul_toEuclideanLin, (isOrthonormalCols_transpose_iff P).1 hP,
    one_toEuclideanLin]

/-- Idempotent inner-product reduction `⟪(projMat P) u, (projMat P) v⟫ = ⟪xProj P u, xProj P v⟫`.
-/
theorem inner_projMat_projMat {d r : ℕ} {P : Matrix (Fin r) (Fin d) ℝ}
    (hP : Pᵀ.IsOrthonormalCols) (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪(projMat P).toEuclideanLin u, (projMat P).toEuclideanLin v⟫ = ⟪xProj P u, xProj P v⟫ := by
  conv_lhs => rhs; rw [← transpose_toEuclideanLin_xProj]
  exact inner_projMat_transpose hP u (xProj P v)

private lemma integrable_inner_memLp {E Ω : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace Ω] {prob : Measure Ω}
    {f g : Ω → E} (hf : MemLp f 2 prob) (hg : MemLp g 2 prob) :
    Integrable (fun ω ↦ ⟪f ω, g ω⟫) prob := by
  have hsm : AEStronglyMeasurable (fun ω ↦ ⟪f ω, g ω⟫) prob :=
    (continuous_fst.inner continuous_snd).comp_aestronglyMeasurable
      (hf.aestronglyMeasurable.prodMk hg.aestronglyMeasurable)
  exact (hf.norm.integrable_mul hg.norm).mono' hsm (Eventually.of_forall fun ω ↦ by
    simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (f ω) (g ω))

private lemma integral_inner_xProj_localNoise_eq_zero {d r N K : ℕ} {Ω Ωs : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ωs] {prob : Measure Ω} [IsProbabilityMeasure prob]
    {μ : Fin N → Measure Ωs} [∀ i, IsProbabilityMeasure (μ i)]
    {L σ : ℝ} {F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)}
    (hA1 : HasClientLipschitzGrad L F gradF)
    (hA2 : ∀ i, IsStochasticGradOracle (gradF i) σ (g i) (μ i))
    {P : Ω → Matrix (Fin r) (Fin d) ℝ} (hP : IsRandomSubspaceProjector r d P prob)
    (ηl : ℝ) (x : EuclideanSpace ℝ (Fin d)) (cClient : Fin N → EuclideanSpace ℝ (Fin d))
    (cGlob : EuclideanSpace ℝ (Fin d)) {ξ : Fin N → Fin K → Ω → Ωs}
    (hξ_m : ∀ i k, Measurable (ξ i k)) (hξ_map : ∀ i k, prob.map (ξ i k) = μ i)
    (hIndep : iIndepFun (roundFamily P ξ) prob)
    (j : Fin N) (m : Fin K) {U : Ω → EuclideanSpace ℝ (Fin r)}
    (hU_m : Measurable[blockSigma (roundFamily P ξ) ({some (j, m)}ᶜ)] U)
    (hU_L2 : MemLp U 2 prob) :
    ∫ ω, ⟪U ω, xProj (P ω) (localNoise gradF g ηl (P ω) x cClient cGlob
      (fun a b ↦ ξ a b ω) j m)⟫ ∂prob = 0 := by
  have hP_m := measurable_P_blockSigma P ξ (S := {some (j, m)}ᶜ) (by simp)
  let W : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ (P ω)ᵀ.toEuclideanLin (U ω)
  have hW_m := continuous_transpose_toEuclideanLin_prod.measurable.comp (hP_m.prodMk hU_m)
  have hW_L2 := memLp_transpose_apply hP.measurable hP.isOrthonormalCols hU_L2
  have hcongr : (fun ω ↦ ⟪U ω, xProj (P ω) (localNoise gradF g ηl (P ω) x cClient cGlob
      (fun a b ↦ ξ a b ω) j m)⟫) =
      fun ω ↦ ⟪W ω, localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) j m⟫ := by
    ext ω
    dsimp only [W]
    rw [xProj_def, inner_toEuclideanLin_left_transpose, Matrix.transpose_transpose]
  rw [hcongr]
  exact (oracle_compl_facts hA1 hA2 hP ηl x cClient cGlob hξ_m hξ_map hIndep j m hW_m hW_L2).2

/-- Orthogonality of projected deterministic vector `(projMat P) v` and projected local noise.
-/
theorem integral_projMat_const_inner_localNoise_eq_zero {d r N K : ℕ} {Ω Ωs : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ωs] {prob : Measure Ω} [IsProbabilityMeasure prob]
    {μ : Fin N → Measure Ωs} [∀ i, IsProbabilityMeasure (μ i)]
    {L σ : ℝ} {F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)}
    (hA1 : HasClientLipschitzGrad L F gradF)
    (hA2 : ∀ i, IsStochasticGradOracle (gradF i) σ (g i) (μ i))
    {P : Ω → Matrix (Fin r) (Fin d) ℝ} (hP : IsRandomSubspaceProjector r d P prob)
    (ηl : ℝ) (x : EuclideanSpace ℝ (Fin d)) (cClient : Fin N → EuclideanSpace ℝ (Fin d))
    (cGlob : EuclideanSpace ℝ (Fin d)) {ξ : Fin N → Fin K → Ω → Ωs}
    (hξ_m : ∀ i k, Measurable (ξ i k)) (hξ_map : ∀ i k, prob.map (ξ i k) = μ i)
    (hIndep : iIndepFun (roundFamily P ξ) prob)
    (v : EuclideanSpace ℝ (Fin d)) (j : Fin N) (m : Fin K) :
    ∫ ω, ⟪(projMat (P ω)).toEuclideanLin v,
      (projMat (P ω)).toEuclideanLin
        (localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) j m)⟫ ∂prob = 0 := by
  have hP_m := measurable_P_blockSigma P ξ (S := {some (j, m)}ᶜ) (by simp)
  have hW_block := (continuous_projMat_apply v).measurable.comp hP_m
  have hW_L2 := memLp_projMat_apply hP.measurable hP.isOrthonormalCols (memLp_const (μ := prob) v)
  have hcongr : (fun ω ↦ ⟪(projMat (P ω)).toEuclideanLin v,
      (projMat (P ω)).toEuclideanLin
        (localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) j m)⟫) =
      fun ω ↦ ⟪(projMat (P ω)).toEuclideanLin v,
        localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) j m⟫ := by
    ext ω
    rw [← inner_projMat_left, projMat_projMat (hP.isOrthonormalCols ω)]
  rw [hcongr]
  exact (oracle_compl_facts hA1 hA2 hP ηl x cClient cGlob hξ_m hξ_map hIndep j m
    hW_block hW_L2).2

/-- Expected squared norm of projected averaged noise `‖(projMat P) ξ̄_t‖^2 ≤ σ^2 / (N K)`.
-/
theorem integral_projMat_avgLocalNoise_norm_sq_le {d r N K : ℕ} {Ω Ωs : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ωs] {prob : Measure Ω} [IsProbabilityMeasure prob]
    {μ : Fin N → Measure Ωs} [∀ i, IsProbabilityMeasure (μ i)]
    (hN : 0 < N) (hK : 0 < K) {L σ : ℝ} {F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)}
    (hA1 : HasClientLipschitzGrad L F gradF)
    (hA2 : ∀ i, IsStochasticGradOracle (gradF i) σ (g i) (μ i))
    {P : Ω → Matrix (Fin r) (Fin d) ℝ} (hP : IsRandomSubspaceProjector r d P prob)
    (ηl : ℝ) (x : EuclideanSpace ℝ (Fin d)) (cClient : Fin N → EuclideanSpace ℝ (Fin d))
    (cGlob : EuclideanSpace ℝ (Fin d)) {ξ : Fin N → Fin K → Ω → Ωs}
    (hξ_m : ∀ i k, Measurable (ξ i k)) (hξ_map : ∀ i k, prob.map (ξ i k) = μ i)
    (hIndep : iIndepFun (roundFamily P ξ) prob) :
    ∫ ω, ‖(projMat (P ω)).toEuclideanLin
        (avgLocalNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω))‖ ^ 2 ∂prob ≤
      σ ^ 2 / ((N : ℝ) * K) := by
  let ξLoc : Fin N → Fin K → Ω → EuclideanSpace ℝ (Fin d) := fun i k ω ↦
    localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k
  have hMem := round_memLp_iterates hA1 hA2 hP ηl x cClient cGlob hξ_m hξ_map hIndep
  have hg_sm : ∀ i : Fin N, StronglyMeasurable (Function.uncurry (g i)) :=
    fun i ↦ (hA2 i).stronglyMeasurable
  have hA1' := hasClientLipschitzGrad_iff.1 hA1
  have hcross_lt : ∀ (i j : Fin N) (k m : Fin K), i ≠ j ∨ k.1 < m.1 →
      ∫ ω, ⟪ξLoc i k ω, ξLoc j m ω⟫ ∂prob = 0 := by
    intro i j k m hdisj
    have hy_m := measurable_localFullIterates_compl hg_sm ηl P x cClient cGlob ξ j m i k.1
      (hdisj.imp id Nat.le_of_lt)
    have hmem : some (i, k) ∈ ({some (j, m)}ᶜ : Set (Option (Fin N × Fin K))) := by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Option.some.injEq, Prod.ext_iff]
      rintro ⟨rfl, hkm⟩
      rcases hdisj with hne | hlt
      · exact hne rfl
      · have : k.1 = m.1 := congrArg Fin.val hkm; omega
    have hξk_m := measurable_xi_blockSigma P ξ hmem
    have hW_m : Measurable[blockSigma (roundFamily P ξ) ({some (j, m)}ᶜ)] (ξLoc i k) := by
      have hfun : ξLoc i k = fun ω ↦ g i (localFullIterates g ηl (P ω) x cClient cGlob
          (fun a b ↦ ξ a b ω) i k.1) (ξ i k ω) -
          gradF i (localFullIterates g ηl (P ω) x cClient cGlob
            (fun a b ↦ ξ a b ω) i k.1) := funext fun ω ↦ by
        dsimp only [ξLoc]; rw [localNoise_def, localGrad_def]
      rw [hfun]
      exact ((hg_sm i).measurable.comp (hy_m.prodMk hξk_m)).sub
        ((hA1' i).continuous_grad.measurable.comp hy_m)
    exact (oracle_compl_facts hA1 hA2 hP ηl x cClient cGlob hξ_m hξ_map hIndep j m hW_m
      (hMem.2.2.2 i k)).2
  have hcross : ∀ p q : Fin N × Fin K, p ≠ q →
      ∫ ω, ⟪ξLoc p.1 p.2 ω, ξLoc q.1 q.2 ω⟫ ∂prob = 0 := by
    intro p q hpq
    by_cases hij : p.1 = q.1
    · rcases lt_or_gt_of_ne (fun hval ↦ hpq (Prod.ext hij (Fin.ext hval))) with hlt | hlt
      · exact hcross_lt p.1 q.1 p.2 q.2 (Or.inr hlt)
      · rw [show (fun ω ↦ ⟪ξLoc p.1 p.2 ω, ξLoc q.1 q.2 ω⟫) =
            fun ω ↦ ⟪ξLoc q.1 q.2 ω, ξLoc p.1 p.2 ω⟫ from funext fun _ ↦ real_inner_comm _ _]
        exact hcross_lt q.1 p.1 q.2 p.2 (Or.inr hlt)
    · exact hcross_lt p.1 q.1 p.2 q.2 (Or.inl hij)
  have hdiag : ∀ p : Fin N × Fin K, ∫ ω, ‖ξLoc p.1 p.2 ω‖ ^ 2 ∂prob ≤ σ ^ 2 := fun p ↦
    (oracle_compl_facts hA1 hA2 hP ηl x cClient cGlob hξ_m hξ_map hIndep p.1 p.2
      (measurable_const : Measurable[blockSigma (roundFamily P ξ) ({some (p.1, p.2)}ᶜ)]
        (fun _ : Ω ↦ (0 : EuclideanSpace ℝ (Fin d))))
      (memLp_const (μ := prob) (0 : EuclideanSpace ℝ (Fin d)))).1
  have hint_prod : ∀ p q : Fin N × Fin K,
      Integrable (fun ω ↦ ⟪ξLoc p.1 p.2 ω, ξLoc q.1 q.2 ω⟫) prob := fun p q ↦
    integrable_inner_memLp (hMem.2.2.2 p.1 p.2) (hMem.2.2.2 q.1 q.2)
  have hsum_L2 : MemLp (fun ω ↦ ∑ p : Fin N × Fin K, ξLoc p.1 p.2 ω) 2 prob := by
    have : (fun ω ↦ ∑ p : Fin N × Fin K, ξLoc p.1 p.2 ω) =
        ∑ p ∈ (Finset.univ : Finset (Fin N × Fin K)), ξLoc p.1 p.2 := funext fun ω ↦ by simp
    rw [this]
    exact memLp_finsetSum' Finset.univ fun p _ ↦ hMem.2.2.2 p.1 p.2
  have havg_L2 : MemLp (fun ω ↦ avgLocalNoise gradF g ηl (P ω) x cClient cGlob
      (fun a b ↦ ξ a b ω)) 2 prob := by
    have hfun : (fun ω ↦ avgLocalNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω)) =
        fun ω ↦ ((N : ℝ) * K)⁻¹ • ∑ p : Fin N × Fin K, ξLoc p.1 p.2 ω := by
      ext ω; rw [avgLocalNoise_def, Fintype.sum_prod_type]
    rw [hfun]
    exact hsum_L2.const_smul (((N : ℝ) * K)⁻¹)
  have hp_L2 := memLp_projMat_apply hP.measurable hP.isOrthonormalCols havg_L2
  have hstep1 := integral_mono (hp_L2.integrable_norm_pow (by norm_num))
    (havg_L2.integrable_norm_pow (by norm_num)) fun ω ↦
      pow_le_pow_left₀ (norm_nonneg _) (norm_projMat_le (hP.isOrthonormalCols ω) _) 2
  have havg_sq : (fun ω ↦ ‖avgLocalNoise gradF g ηl (P ω) x cClient cGlob
      (fun a b ↦ ξ a b ω)‖ ^ 2) =
      fun ω ↦ ((N : ℝ) * K)⁻¹ ^ 2 *
        ∑ p : Fin N × Fin K, ∑ q : Fin N × Fin K, ⟪ξLoc p.1 p.2 ω, ξLoc q.1 q.2 ω⟫ := by
    ext ω
    have hsum_eq : (∑ i : Fin N, ∑ k : Fin K, localNoise gradF g ηl (P ω) x cClient cGlob
        (fun a b ↦ ξ a b ω) i k) = ∑ p : Fin N × Fin K, ξLoc p.1 p.2 ω :=
      (Fintype.sum_prod_type fun p : Fin N × Fin K ↦ ξLoc p.1 p.2 ω).symm
    rw [avgLocalNoise_def, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
      ← real_inner_self_eq_norm_sq, hsum_eq, sum_inner]
    congr 1; exact Finset.sum_congr rfl fun p _ ↦ inner_sum _ _ _
  have hsum_int : ∫ ω, (∑ p : Fin N × Fin K, ∑ q : Fin N × Fin K,
      ⟪ξLoc p.1 p.2 ω, ξLoc q.1 q.2 ω⟫) ∂prob =
      ∑ p : Fin N × Fin K, ∫ ω, ‖ξLoc p.1 p.2 ω‖ ^ 2 ∂prob := by
    rw [integral_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ hint_prod p q]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [integral_finsetSum _ fun q _ ↦ hint_prod p q,
      Finset.sum_eq_single p (fun q _ hqp ↦ hcross p q hqp.symm) (by simp)]
    simp_rw [real_inner_self_eq_norm_sq]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
  calc ∫ ω, ‖(projMat (P ω)).toEuclideanLin
          (avgLocalNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω))‖ ^ 2 ∂prob
      ≤ ∫ ω, ‖avgLocalNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω)‖ ^ 2 ∂prob :=
        hstep1
    _ = ((N : ℝ) * K)⁻¹ ^ 2 * ∑ p : Fin N × Fin K, ∫ ω, ‖ξLoc p.1 p.2 ω‖ ^ 2 ∂prob := by
        rw [havg_sq, integral_const_mul, hsum_int]
    _ ≤ ((N : ℝ) * K)⁻¹ ^ 2 * ∑ _p : Fin N × Fin K, σ ^ 2 := by
        gcongr with p; exact hdiag p
    _ = σ ^ 2 / ((N : ℝ) * K) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
        field_simp [hN_ne, hK_ne]

private lemma measurable_xProj_gradDiff {d r : ℕ} {Ω : Type*} [mS : MeasurableSpace Ω]
    {P : Ω → Matrix (Fin r) (Fin d) ℝ} (hP : Measurable[mS] P)
    {Y : Ω → EuclideanSpace ℝ (Fin d)} (hY : Measurable[mS] Y)
    {gf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hgf : Continuous gf)
    (x : EuclideanSpace ℝ (Fin d)) :
    Measurable[mS] (fun ω ↦ xProj (P ω) (gf (Y ω) - gf x)) :=
  continuous_xProj_prod.measurable.comp
    (hP.prodMk ((hgf.measurable.comp hY).sub measurable_const))

private lemma measurable_xProj_localNoise_mS {d r : ℕ} {Ω Ωs : Type*}
    [mS : MeasurableSpace Ω] [MeasurableSpace Ωs]
    {P : Ω → Matrix (Fin r) (Fin d) ℝ} (hP : Measurable[mS] P)
    {Y : Ω → EuclideanSpace ℝ (Fin d)} (hY : Measurable[mS] Y)
    {ξk : Ω → Ωs} (hξ : Measurable[mS] ξk)
    {gi : EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)}
    (hg_sm : StronglyMeasurable (Function.uncurry gi))
    {gf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hgf : Continuous gf) :
    Measurable[mS] (fun ω ↦ xProj (P ω) (gi (Y ω) (ξk ω) - gf (Y ω))) :=
  continuous_xProj_prod.measurable.comp
    (hP.prodMk ((hg_sm.measurable.comp (hY.prodMk hξ)).sub (hgf.measurable.comp hY)))

private lemma measurable_sub_xProj_mS {d r : ℕ} {Ω : Type*} [mS : MeasurableSpace Ω]
    {P : Ω → Matrix (Fin r) (Fin d) ℝ} (hP : Measurable[mS] P)
    {Y : Ω → EuclideanSpace ℝ (Fin r)} (hY : Measurable[mS] Y)
    (x : EuclideanSpace ℝ (Fin d)) :
    Measurable[mS] (fun ω ↦ Y ω - xProj (P ω) x) := by
  have hx : Measurable[mS] (fun ω ↦ xProj (P ω) x) := by
    simp_rw [xProj_def]
    exact (continuous_matrix_toEuclideanLin_apply x).measurable.comp hP
  exact hY.sub hx

/-- Orthogonality of causal projected gradient differences and future projected local noise. -/
theorem integral_xProj_delta_inner_xProj_localNoise_eq_zero {d r N K : ℕ} {Ω Ωs : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ωs] {prob : Measure Ω} [IsProbabilityMeasure prob]
    {μ : Fin N → Measure Ωs} [∀ i, IsProbabilityMeasure (μ i)]
    {L σ : ℝ} {F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)}
    (hA1 : HasClientLipschitzGrad L F gradF)
    (hA2 : ∀ i, IsStochasticGradOracle (gradF i) σ (g i) (μ i))
    {P : Ω → Matrix (Fin r) (Fin d) ℝ} (hP : IsRandomSubspaceProjector r d P prob)
    (ηl : ℝ) (x : EuclideanSpace ℝ (Fin d)) (cClient : Fin N → EuclideanSpace ℝ (Fin d))
    (cGlob : EuclideanSpace ℝ (Fin d)) {ξ : Fin N → Fin K → Ω → Ωs}
    (hξ_m : ∀ i k, Measurable (ξ i k)) (hξ_map : ∀ i k, prob.map (ξ i k) = μ i)
    (hIndep : iIndepFun (roundFamily P ξ) prob)
    (i j : Fin N) (k m : Fin K) (hdisj : i ≠ j ∨ k.1 ≤ m.1) :
    ∫ ω, ⟪xProj (P ω) (gradF i (localFullIterates g ηl (P ω) x cClient cGlob
        (fun a b ↦ ξ a b ω) i k.1) - gradF i x),
      xProj (P ω) (localNoise gradF g ηl (P ω) x cClient cGlob
        (fun a b ↦ ξ a b ω) j m)⟫ ∂prob = 0 := by
  have hg_sm : ∀ a : Fin N, StronglyMeasurable (Function.uncurry (g a)) :=
    fun a ↦ (hA2 a).stronglyMeasurable
  have hA1' := hasClientLipschitzGrad_iff.1 hA1
  let δ : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    gradF i (localFullIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k.1) - gradF i x
  have hP_m := measurable_P_blockSigma P ξ (S := {some (j, m)}ᶜ) (by simp)
  have hy_m := measurable_localFullIterates_compl hg_sm ηl P x cClient cGlob ξ j m i k.1 hdisj
  have hU_m := measurable_xProj_gradDiff
    (mS := blockSigma (roundFamily P ξ) ({some (j, m)}ᶜ)) hP_m hy_m
    (hA1' i).continuous_grad x
  have hMem := round_memLp_iterates hA1 hA2 hP ηl x cClient cGlob hξ_m hξ_map hIndep
  have hδ_L2 : MemLp δ 2 prob := by
    have hfun : δ = fun ω ↦ (localGrad g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k -
        localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k) - gradF i x := by
      funext ω; dsimp only [δ]; rw [localNoise_def]; abel
    rw [hfun]
    exact ((hMem.2.2.1 i k).sub (hMem.2.2.2 i k)).sub (memLp_const (μ := prob) (gradF i x))
  exact integral_inner_xProj_localNoise_eq_zero hA1 hA2 hP ηl x cClient cGlob hξ_m hξ_map hIndep
    j m hU_m (memLp_xProj_apply hP.measurable hP.isOrthonormalCols hδ_L2)

/-- Orthogonality between distinct projected local noise vectors `(i, k) ≠ (j, m)`. -/
theorem integral_xProj_localNoise_inner_eq_zero {d r N K : ℕ} {Ω Ωs : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ωs] {prob : Measure Ω} [IsProbabilityMeasure prob]
    {μ : Fin N → Measure Ωs} [∀ i, IsProbabilityMeasure (μ i)]
    {L σ : ℝ} {F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)}
    (hA1 : HasClientLipschitzGrad L F gradF)
    (hA2 : ∀ i, IsStochasticGradOracle (gradF i) σ (g i) (μ i))
    {P : Ω → Matrix (Fin r) (Fin d) ℝ} (hP : IsRandomSubspaceProjector r d P prob)
    (ηl : ℝ) (x : EuclideanSpace ℝ (Fin d)) (cClient : Fin N → EuclideanSpace ℝ (Fin d))
    (cGlob : EuclideanSpace ℝ (Fin d)) {ξ : Fin N → Fin K → Ω → Ωs}
    (hξ_m : ∀ i k, Measurable (ξ i k)) (hξ_map : ∀ i k, prob.map (ξ i k) = μ i)
    (hIndep : iIndepFun (roundFamily P ξ) prob)
    (i j : Fin N) (k m : Fin K) (hne : (i, k) ≠ (j, m)) :
    ∫ ω, ⟪xProj (P ω) (localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k),
      xProj (P ω) (localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) j m)⟫
      ∂prob = 0 := by
  have hg_sm : ∀ a : Fin N, StronglyMeasurable (Function.uncurry (g a)) :=
    fun a ↦ (hA2 a).stronglyMeasurable
  have hA1' := hasClientLipschitzGrad_iff.1 hA1
  have hMem := round_memLp_iterates hA1 hA2 hP ηl x cClient cGlob hξ_m hξ_map hIndep
  have hlt_case : ∀ (a b : Fin N) (c e : Fin K), a ≠ b ∨ c.1 < e.1 →
      ∫ ω, ⟪xProj (P ω) (localNoise gradF g ηl (P ω) x cClient cGlob (fun u v ↦ ξ u v ω) a c),
        xProj (P ω) (localNoise gradF g ηl (P ω) x cClient cGlob (fun u v ↦ ξ u v ω) b e)⟫
        ∂prob = 0 := by
    intro a b c e hdisj
    have hP_m := measurable_P_blockSigma P ξ (S := {some (b, e)}ᶜ) (by simp)
    have hy_m := measurable_localFullIterates_compl hg_sm ηl P x cClient cGlob ξ b e a c.1
      (hdisj.imp id Nat.le_of_lt)
    have hmem : some (a, c) ∈ ({some (b, e)}ᶜ : Set (Option (Fin N × Fin K))) := by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Option.some.injEq, Prod.ext_iff]
      rintro ⟨rfl, hce⟩
      rcases hdisj with hne' | hlt'
      · exact hne' rfl
      · have : c.1 = e.1 := congrArg Fin.val hce; omega
    have hU_m_aux := measurable_xProj_localNoise_mS
      (mS := blockSigma (roundFamily P ξ) ({some (b, e)}ᶜ)) hP_m hy_m
      (measurable_xi_blockSigma P ξ hmem) (hg_sm a) (hA1' a).continuous_grad
    have hcongr : (fun ω ↦ ⟪xProj (P ω) (localNoise gradF g ηl (P ω) x cClient cGlob
          (fun u v ↦ ξ u v ω) a c),
        xProj (P ω) (localNoise gradF g ηl (P ω) x cClient cGlob (fun u v ↦ ξ u v ω) b e)⟫) =
        fun ω ↦ ⟪xProj (P ω) (g a (localFullIterates g ηl (P ω) x cClient cGlob
            (fun u v ↦ ξ u v ω) a c.1) (ξ a c ω) -
          gradF a (localFullIterates g ηl (P ω) x cClient cGlob
            (fun u v ↦ ξ u v ω) a c.1)),
          xProj (P ω) (localNoise gradF g ηl (P ω) x cClient cGlob
            (fun u v ↦ ξ u v ω) b e)⟫ :=
      funext fun ω ↦ by rw [localNoise_def, localGrad_def]
    have hL2_eq : (fun ω ↦ xProj (P ω) (localNoise gradF g ηl (P ω) x cClient cGlob
          (fun u v ↦ ξ u v ω) a c)) =
        fun ω ↦ xProj (P ω) (g a (localFullIterates g ηl (P ω) x cClient cGlob
            (fun u v ↦ ξ u v ω) a c.1) (ξ a c ω) -
          gradF a (localFullIterates g ηl (P ω) x cClient cGlob
            (fun u v ↦ ξ u v ω) a c.1)) :=
      funext fun ω ↦ by rw [localNoise_def, localGrad_def]
    rw [hcongr]
    exact integral_inner_xProj_localNoise_eq_zero hA1 hA2 hP ηl x cClient cGlob hξ_m hξ_map
      hIndep b e hU_m_aux
      (hL2_eq ▸ memLp_xProj_apply hP.measurable hP.isOrthonormalCols (hMem.2.2.2 a c))
  by_cases hij : i = j
  · rcases lt_or_gt_of_ne (fun hval ↦ hne (Prod.ext hij (Fin.ext hval))) with hlt | hlt
    · exact hlt_case i j k m (Or.inr hlt)
    · rw [show (fun ω ↦ ⟪xProj (P ω) (localNoise gradF g ηl (P ω) x cClient cGlob
          (fun a b ↦ ξ a b ω) i k), xProj (P ω) (localNoise gradF g ηl (P ω) x cClient cGlob
          (fun a b ↦ ξ a b ω) j m)⟫) =
          fun ω ↦ ⟪xProj (P ω) (localNoise gradF g ηl (P ω) x cClient cGlob
            (fun a b ↦ ξ a b ω) j m),
            xProj (P ω) (localNoise gradF g ηl (P ω) x cClient cGlob
              (fun a b ↦ ξ a b ω) i k)⟫ from funext fun _ ↦ real_inner_comm _ _]
      exact hlt_case j i m k (Or.inr hlt)
  · exact hlt_case i j k m (Or.inl hij)

/-- Orthogonality of causal projected iterate drift and future projected local noise. -/
theorem integral_delta_inner_xProj_localNoise_eq_zero {d r N K : ℕ} {Ω Ωs : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ωs] {prob : Measure Ω} [IsProbabilityMeasure prob]
    {μ : Fin N → Measure Ωs} [∀ i, IsProbabilityMeasure (μ i)]
    {L σ : ℝ} {F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)}
    (hA1 : HasClientLipschitzGrad L F gradF)
    (hA2 : ∀ i, IsStochasticGradOracle (gradF i) σ (g i) (μ i))
    {P : Ω → Matrix (Fin r) (Fin d) ℝ} (hP : IsRandomSubspaceProjector r d P prob)
    (ηl : ℝ) (x : EuclideanSpace ℝ (Fin d)) (cClient : Fin N → EuclideanSpace ℝ (Fin d))
    (cGlob : EuclideanSpace ℝ (Fin d)) {ξ : Fin N → Fin K → Ω → Ωs}
    (hξ_m : ∀ i k, Measurable (ξ i k)) (hξ_map : ∀ i k, prob.map (ξ i k) = μ i)
    (hIndep : iIndepFun (roundFamily P ξ) prob)
    (i j : Fin N) (k m : Fin K) (hdisj : i ≠ j ∨ k.1 ≤ m.1) :
    ∫ ω, ⟪localProjIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k.1 -
        xProj (P ω) x,
      xProj (P ω) (localNoise gradF g ηl (P ω) x cClient cGlob
        (fun a b ↦ ξ a b ω) j m)⟫ ∂prob = 0 := by
  have hg_sm : ∀ a : Fin N, StronglyMeasurable (Function.uncurry (g a)) :=
    fun a ↦ (hA2 a).stronglyMeasurable
  let Δ : Ω → EuclideanSpace ℝ (Fin r) := fun ω ↦
    localProjIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k.1 - xProj (P ω) x
  have hP_m := measurable_P_blockSigma P ξ (S := {some (j, m)}ᶜ) (by simp)
  have hy_m := measurable_localProjIterates_compl hg_sm ηl P x cClient cGlob ξ j m i k.1 hdisj
  have hΔ_m := measurable_sub_xProj_mS (mS := blockSigma (roundFamily P ξ) ({some (j, m)}ᶜ))
    hP_m hy_m x
  have hMem := round_memLp_iterates hA1 hA2 hP ηl x cClient cGlob hξ_m hξ_map hIndep
  have hΔ_L2 : MemLp Δ 2 prob :=
    (hMem.1 i k.1).sub
      (memLp_xProj_apply hP.measurable hP.isOrthonormalCols (memLp_const (μ := prob) x))
  exact integral_inner_xProj_localNoise_eq_zero hA1 hA2 hP ηl x cClient cGlob hξ_m hξ_map hIndep
    j m hΔ_m hΔ_L2

/-- Exact cross-term expansion `E[⟪y_{i,proj}^{t,k} - x_proj^t, P ξ_i^{t,m}⟫]` for `m < k`.
-/
theorem integral_delta_inner_xProj_localNoise_eq {d r N K : ℕ} {Ω Ωs : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ωs] {prob : Measure Ω} [IsProbabilityMeasure prob]
    {μ : Fin N → Measure Ωs} [∀ i, IsProbabilityMeasure (μ i)]
    {L σ : ℝ} {F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)}
    (hA1 : HasClientLipschitzGrad L F gradF)
    (hA2 : ∀ i, IsStochasticGradOracle (gradF i) σ (g i) (μ i))
    {P : Ω → Matrix (Fin r) (Fin d) ℝ} (hP : IsRandomSubspaceProjector r d P prob)
    (ηl : ℝ) (x : EuclideanSpace ℝ (Fin d)) (cClient : Fin N → EuclideanSpace ℝ (Fin d))
    (cGlob : EuclideanSpace ℝ (Fin d)) {ξ : Fin N → Fin K → Ω → Ωs}
    (hξ_m : ∀ i k, Measurable (ξ i k)) (hξ_map : ∀ i k, prob.map (ξ i k) = μ i)
    (hIndep : iIndepFun (roundFamily P ξ) prob)
    (i : Fin N) (k m : Fin K) (hmk : m.1 < k.1) :
    ∫ ω, ⟪localProjIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k.1 -
        xProj (P ω) x,
      xProj (P ω) (localNoise gradF g ηl (P ω) x cClient cGlob
        (fun a b ↦ ξ a b ω) i m)⟫ ∂prob =
      -ηl * (∫ ω, ‖xProj (P ω) (localNoise gradF g ηl (P ω) x cClient cGlob
          (fun a b ↦ ξ a b ω) i m)‖ ^ 2 ∂prob +
        ∑ t ∈ Finset.univ.filter (fun t : Fin K ↦ m.1 < t.1 ∧ t.1 < k.1),
          ∫ ω, ⟪xProj (P ω) (gradF i (localFullIterates g ηl (P ω) x cClient cGlob
              (fun a b ↦ ξ a b ω) i t.1) - gradF i x),
            xProj (P ω) (localNoise gradF g ηl (P ω) x cClient cGlob
              (fun a b ↦ ξ a b ω) i m)⟫ ∂prob) := by
  have hMem := round_memLp_iterates hA1 hA2 hP ηl x cClient cGlob hξ_m hξ_map hIndep
  let Zm : Ω → EuclideanSpace ℝ (Fin r) := fun ω ↦
    xProj (P ω) (localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i m)
  have hZm_L2 := memLp_xProj_apply hP.measurable hP.isOrthonormalCols (hMem.2.2.2 i m)
  let cTerm : Ω → EuclideanSpace ℝ (Fin r) := fun ω ↦ xProj (P ω) (gradF i x - cClient i + cGlob)
  have hcTerm_L2 := memLp_xProj_apply hP.measurable hP.isOrthonormalCols
    (memLp_const (μ := prob) (gradF i x - cClient i + cGlob))
  let δP : Fin K → Ω → EuclideanSpace ℝ (Fin r) := fun t ω ↦
    xProj (P ω) (gradF i (localFullIterates g ηl (P ω) x cClient cGlob
      (fun a b ↦ ξ a b ω) i t.1) - gradF i x)
  have hδP_L2 : ∀ t : Fin K, MemLp (δP t) 2 prob := fun t ↦ by
    have hfun : (fun ω ↦ gradF i (localFullIterates g ηl (P ω) x cClient cGlob
        (fun a b ↦ ξ a b ω) i t.1) - gradF i x) =
        fun ω ↦ (localGrad g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i t -
          localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i t) - gradF i x := by
      funext ω; rw [localNoise_def]; abel
    have hL2 : MemLp (fun ω ↦ gradF i (localFullIterates g ηl (P ω) x cClient cGlob
        (fun a b ↦ ξ a b ω) i t.1) - gradF i x) 2 prob := by
      rw [hfun]; exact ((hMem.2.2.1 i t).sub (hMem.2.2.2 i t)).sub
        (memLp_const (μ := prob) (gradF i x))
    exact memLp_xProj_apply hP.measurable hP.isOrthonormalCols hL2
  let Z : Fin K → Ω → EuclideanSpace ℝ (Fin r) := fun t ω ↦
    xProj (P ω) (localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i t)
  have hZ_L2 : ∀ t : Fin K, MemLp (Z t) 2 prob := fun t ↦
    memLp_xProj_apply hP.measurable hP.isOrthonormalCols (hMem.2.2.2 i t)
  have hexp : ∀ ω, ⟪localProjIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k.1 -
        xProj (P ω) x, Zm ω⟫ =
      -ηl * ∑ j : Fin k.1, (⟪cTerm ω, Zm ω⟫ +
        ⟪δP ⟨j.1, Nat.lt_trans j.2 k.2⟩ ω, Zm ω⟫ + ⟪Z ⟨j.1, Nat.lt_trans j.2 k.2⟩ ω, Zm ω⟫) := by
    intro ω
    rw [localProjIterates_sub_xProj_eq g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k.1
      k.2.le, neg_smul, inner_neg_left, real_inner_smul_left, sum_inner]
    have hsum : ∀ j : Fin k.1, ⟪xProj (P ω) (localGrad g ηl (P ω) x cClient cGlob
          (fun a b ↦ ξ a b ω) i ⟨j.1, Nat.lt_trans j.2 k.2⟩) -
          xProj (P ω) (cClient i) + xProj (P ω) cGlob, Zm ω⟫ =
        ⟪cTerm ω, Zm ω⟫ + ⟪δP ⟨j.1, Nat.lt_trans j.2 k.2⟩ ω, Zm ω⟫ +
          ⟪Z ⟨j.1, Nat.lt_trans j.2 k.2⟩ ω, Zm ω⟫ := fun j ↦ by
      have hdecomp : xProj (P ω) (localGrad g ηl (P ω) x cClient cGlob
            (fun a b ↦ ξ a b ω) i ⟨j.1, Nat.lt_trans j.2 k.2⟩) -
            xProj (P ω) (cClient i) + xProj (P ω) cGlob =
          cTerm ω + δP ⟨j.1, Nat.lt_trans j.2 k.2⟩ ω + Z ⟨j.1, Nat.lt_trans j.2 k.2⟩ ω := by
        dsimp only [cTerm, δP, Z]
        rw [localNoise_def]; simp only [xProj_def, map_add, map_sub]; abel
      rw [hdecomp, inner_add_left, inner_add_left]
    rw [Finset.sum_congr rfl fun j _ ↦ hsum j]; ring
  have hint_j : ∀ j : Fin k.1, Integrable (fun ω ↦ ⟪cTerm ω, Zm ω⟫ +
      ⟪δP ⟨j.1, Nat.lt_trans j.2 k.2⟩ ω, Zm ω⟫ + ⟪Z ⟨j.1, Nat.lt_trans j.2 k.2⟩ ω, Zm ω⟫) prob :=
    fun j ↦ ((integrable_inner_memLp hcTerm_L2 hZm_L2).add
      (integrable_inner_memLp (hδP_L2 _) hZm_L2)).add (integrable_inner_memLp (hZ_L2 _) hZm_L2)
  have hc_zero : ∫ ω, ⟪cTerm ω, Zm ω⟫ ∂prob = 0 := by
    have hcongr : (fun ω ↦ ⟪cTerm ω, Zm ω⟫) = fun ω ↦ ⟪(projMat (P ω)).toEuclideanLin
        (gradF i x - cClient i + cGlob), (projMat (P ω)).toEuclideanLin
          (localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i m)⟫ := by
      ext ω; dsimp only [cTerm, Zm]
      exact (inner_projMat_projMat (hP.isOrthonormalCols ω) _ _).symm
    rw [hcongr]
    exact integral_projMat_const_inner_localNoise_eq_zero hA1 hA2 hP ηl x cClient cGlob
      hξ_m hξ_map hIndep _ i m
  have hcongr_int : ∫ ω, ⟪localProjIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k.1 -
        xProj (P ω) x, Zm ω⟫ ∂prob =
      -ηl * ∑ j : Fin k.1, (∫ ω, ⟪δP ⟨j.1, Nat.lt_trans j.2 k.2⟩ ω, Zm ω⟫ ∂prob +
        ∫ ω, ⟪Z ⟨j.1, Nat.lt_trans j.2 k.2⟩ ω, Zm ω⟫ ∂prob) := by
    simp_rw [hexp]; rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ hint_j j]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hi1 := integral_add ((integrable_inner_memLp hcTerm_L2 hZm_L2).add
        (integrable_inner_memLp (hδP_L2 ⟨j.1, Nat.lt_trans j.2 k.2⟩) hZm_L2))
      (integrable_inner_memLp (hZ_L2 ⟨j.1, Nat.lt_trans j.2 k.2⟩) hZm_L2)
    have hi2 := integral_add (integrable_inner_memLp hcTerm_L2 hZm_L2)
      (integrable_inner_memLp (hδP_L2 ⟨j.1, Nat.lt_trans j.2 k.2⟩) hZm_L2)
    dsimp only [Pi.add_apply] at hi1 hi2
    rw [hi1, hi2, hc_zero, zero_add]
  rw [hcongr_int, Finset.sum_add_distrib]; congr 1
  have hZ_sum : ∑ j : Fin k.1, ∫ ω, ⟪Z ⟨j.1, Nat.lt_trans j.2 k.2⟩ ω, Zm ω⟫ ∂prob =
      ∫ ω, ‖Zm ω‖ ^ 2 ∂prob := by
    rw [Finset.sum_eq_single ⟨m.1, hmk⟩]
    · simp only [Z, Zm, Fin.eta, real_inner_self_eq_norm_sq]
    · intro j _ hjne
      have hj_ne_m : (⟨j.1, Nat.lt_trans j.2 k.2⟩ : Fin K) ≠ m := fun heq ↦
        hjne (Fin.ext (congrArg (Fin.val : Fin K → ℕ) heq))
      exact integral_xProj_localNoise_inner_eq_zero hA1 hA2 hP ηl x cClient cGlob
        hξ_m hξ_map hIndep i i _ m fun heq ↦ hj_ne_m (Prod.ext_iff.1 heq).2
    · intro h; exact absurd (Finset.mem_univ (⟨m.1, hmk⟩ : Fin k.1)) h
  have hδ_sum : ∑ j : Fin k.1, ∫ ω, ⟪δP ⟨j.1, Nat.lt_trans j.2 k.2⟩ ω, Zm ω⟫ ∂prob =
      ∑ t ∈ Finset.univ.filter (fun t : Fin K ↦ m.1 < t.1 ∧ t.1 < k.1),
        ∫ ω, ⟪δP t ω, Zm ω⟫ ∂prob := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k.1))
      (fun j : Fin k.1 ↦ m.1 < j.1)]
    have hzero_p : ∑ j ∈ Finset.univ.filter (fun j : Fin k.1 ↦ ¬ m.1 < j.1),
        ∫ ω, ⟪δP ⟨j.1, Nat.lt_trans j.2 k.2⟩ ω, Zm ω⟫ ∂prob = 0 :=
      Finset.sum_eq_zero fun j hj ↦
        integral_xProj_delta_inner_xProj_localNoise_eq_zero hA1 hA2 hP ηl x cClient cGlob
          hξ_m hξ_map hIndep i i _ m (Or.inr (not_lt.1 (Finset.mem_filter.1 hj).2))
    rw [hzero_p, add_zero]
    refine Finset.sum_bij (fun j _ ↦ (⟨j.1, Nat.lt_trans j.2 k.2⟩ : Fin K))
      (fun j hj ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hj).2, j.2⟩)
      (fun j1 _ j2 _ h ↦ Fin.ext (congrArg (Fin.val : Fin K → ℕ) h))
      (fun t ht ↦ ⟨⟨t.1, (Finset.mem_filter.1 ht).2.2⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 ht).2.1⟩, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hZ_sum, hδ_sum, add_comm]

end MeasurabilityAndOrtho

end Papers.arxiv_2604_25467

end
