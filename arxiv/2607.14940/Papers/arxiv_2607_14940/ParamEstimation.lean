module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phevos Paschalidis, Constantinos
   Daskalakis, Devavrat Shah, "Causal Inference for Sequential Settings under Interference and
   Latent Confounding", arXiv:2607.14940 (v1), https://arxiv.org/abs/2607.14940. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.HighDimensional.LowRankCovering
public import Papers.arxiv_2607_14940.CausalEstimation
public import Papers.arxiv_2607_14940.PointwiseSeparation

/-!
# Sequential MPLE Parameter Estimation, Consistency, and Causal Rate Bounds

Existence of the sequential maximum pseudo-likelihood estimator (`IsSeqMPLE`), uniform low-rank
covering-number bounds on `detDist` and `starredNormSq`, asymptotic consistency in probability,
and end-to-end Generalized Treatment Effect (`gte`) estimation rates for Paschalidis, Daskalakis,
and Shah (`arXiv:2607.14940v1`).

All results rely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) together
with the discrete modified log-Sobolev megatheorem
`ProbabilityTheory.isingGibbsMeasure_discrete_logSobolev` imported transitively through
`PointwiseSeparation` (`exists_isSeqMPLE` depends on standard Lean axioms alone).

## Main declarations

- `Papers.«arxiv-2607.14940».exists_isSeqMPLE`
- `Papers.«arxiv-2607.14940».detDist_mple_bound`,
  `Papers.«arxiv-2607.14940».detDist_mple_bound_of_model`
- `Papers.«arxiv-2607.14940».mple_param_estimation`,
  `Papers.«arxiv-2607.14940».mple_param_estimation_of_model`
- `Papers.«arxiv-2607.14940».mple_param_estimation_consistent`
- `Papers.«arxiv-2607.14940».gte_mple_estimation_of_margin`,
  `Papers.«arxiv-2607.14940».gte_mple_estimation`,
  `Papers.«arxiv-2607.14940».gte_mple_estimation_of_model`
- `Papers.«arxiv-2607.14940».mple_estimation_nontrivial_witness`

## Source correspondence (`arXiv:2607.14940v1`, `main_revised.tex`)

- Section 3.1 (`L326–334`): `\label{eq:mple.seq}` (`exists_isSeqMPLE`).
- Section 3.1 & Appendix B (`L341–353`, `L892–903`): `\label{thm:param_est}`
  (`mple_param_estimation`, `mple_param_estimation_of_model`).
- Section 3.1 (`L356–359`): `\label{cor:main}` (`mple_param_estimation_consistent`).
- Section 3.2 (`L387–395`): `\label{cor:causal.est.cor}` (`gte_mple_estimation_of_margin`,
  `gte_mple_estimation`, `gte_mple_estimation_of_model`).
- Appendix B & B.3 (`L883–890`, `L1137–1304`): `\label{lem:d_hat_theta}` (`detDist_mple_bound`,
  `detDist_mple_bound_of_model`).
-/

public section

open Finset Matrix ProbabilityTheory
open scoped BigOperators Matrix

namespace Papers.arxiv_2607_14940

/-! ### 1. Compactness of the low-rank parameter space and existence of Sequential MPLE -/
section ExistenceOfMPLE

private abbrev FactorSpace (N T k : ℕ) : Type :=
  (EuclideanSpace ℝ (Fin k) ×
    (Fin k → EuclideanSpace ℝ (Fin N)) ×
    (Fin k → EuclideanSpace ℝ (Fin T))) ×
  (ℝ × ℝ × ℝ)

private noncomputable def toParam {N T k : ℕ} (p : FactorSpace N T k) : ModelParam N T :=
  ⟨Matrix.of fun i t ↦ ∑ j : Fin k, p.1.1 j * p.1.2.1 j i * p.1.2.2 j t,
    p.2.1, p.2.2.1, p.2.2.2⟩

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_factor_entry {N T k : ℕ} (i : Fin N) (t : Fin T) :
    Continuous (fun p : FactorSpace N T k ↦
      ∑ j : Fin k, p.1.1 j * p.1.2.1 j i * p.1.2.2 j t) := by
  refine continuous_sum_finset Finset.univ fun j _ ↦ ?_
  have hs : Continuous (fun p : FactorSpace N T k ↦ p.1.1 j) :=
    (PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) j).comp (continuous_fst.comp continuous_fst)
  have hu : Continuous (fun p : FactorSpace N T k ↦ p.1.2.1 j i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) i).comp
      ((continuous_apply j).comp (continuous_fst.comp (continuous_snd.comp continuous_fst)))
  have hw : Continuous (fun p : FactorSpace N T k ↦ p.1.2.2 j t) :=
    (PiLp.continuous_apply 2 (fun _ : Fin T ↦ ℝ) t).comp
      ((continuous_apply j).comp (continuous_snd.comp (continuous_snd.comp continuous_fst)))
  exact (hs.mul hu).mul hw

private lemma continuous_seqMpleObj_toParam {N T k : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ)
    (z : Fin T → Fin N → Bool) (x0 : Fin N → Bool) (x : Fin T → Fin N → Bool) :
    Continuous (fun p : FactorSpace N T k ↦ seqMpleObj Γ (toParam p) z x0 x) := by
  have hbeta : Continuous (fun p : FactorSpace N T k ↦ (toParam p).beta) :=
    continuous_fst.comp continuous_snd
  have hxi : Continuous (fun p : FactorSpace N T k ↦ (toParam p).xi) :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have heta : Continuous (fun p : FactorSpace N T k ↦ (toParam p).eta) :=
    continuous_snd.comp (continuous_snd.comp continuous_snd)
  have hext (t : Fin T) (xPrev : Fin N → Bool) (i : Fin N) :
      Continuous (fun p : FactorSpace N T k ↦ extField (toParam p) z t xPrev i) := by
    simp_rw [extField_def]
    have hlat : Continuous (fun p : FactorSpace N T k ↦ (toParam p).latents i t) :=
      continuous_factor_entry i t
    exact (hlat.add (hbeta.mul continuous_const)).add (heta.mul continuous_const)
  have hham (t : Fin T) (xPrev ω : Fin N → Bool) :
      Continuous (fun p : FactorSpace N T k ↦
        isingHamiltonian ((toParam p).xi • Γ) (extField (toParam p) z t xPrev) ω) := by
    simp_rw [isingHamiltonian_def, Matrix.smul_apply, smul_eq_mul]
    have hquad : Continuous (fun p : FactorSpace N T k ↦
        ∑ i : Fin N, ∑ j : Fin N,
          ((toParam p).xi * Γ i j) * isingSpin (ω i) * isingSpin (ω j)) :=
      continuous_sum_finset Finset.univ fun i _ ↦
        continuous_sum_finset Finset.univ fun j _ ↦
          ((hxi.mul continuous_const).mul continuous_const).mul continuous_const
    have hlin : Continuous (fun p : FactorSpace N T k ↦
        ∑ i : Fin N, extField (toParam p) z t xPrev i * isingSpin (ω i)) :=
      continuous_sum_finset Finset.univ fun i _ ↦ (hext t xPrev i).mul continuous_const
    exact (continuous_const.mul hquad).sub hlin
  have hboltz (t : Fin T) (xPrev ω : Fin N → Bool) :
      Continuous (fun p : FactorSpace N T k ↦
        isingBoltzmannWeight 1 ((toParam p).xi • Γ) (extField (toParam p) z t xPrev) ω) := by
    simp_rw [isingBoltzmannWeight_def]
    exact Real.continuous_exp.comp (continuous_const.mul (hham t xPrev ω))
  have hpart (t : Fin T) (xPrev : Fin N → Bool) :
      Continuous (fun p : FactorSpace N T k ↦
        isingPartition 1 ((toParam p).xi • Γ) (extField (toParam p) z t xPrev)) := by
    simp_rw [← sum_isingBoltzmannWeight_eq_isingPartition]
    exact continuous_sum_finset Finset.univ fun ω _ ↦ hboltz t xPrev ω
  have hstep (t : Fin T) (xPrev ω : Fin N → Bool) :
      Continuous (fun p : FactorSpace N T k ↦ stepProb Γ (toParam p) z t xPrev ω) := by
    simp_rw [stepProb_def, isingGibbsVec_def]
    exact (hboltz t xPrev ω).div (hpart t xPrev) fun p ↦ (isingPartition_pos _ _ _).ne'
  have hmass (t : Fin T) (xPrev xCurr : Fin N → Bool) (i : Fin N) :
      Continuous (fun p : FactorSpace N T k ↦
        siteCondMass (stepProb Γ (toParam p) z t xPrev) i xCurr) := by
    simp_rw [siteCondMass_def]
    exact continuous_sum_finset Finset.univ fun u _ ↦ hstep t xPrev (Function.update xCurr i u)
  have hcond (t : Fin T) (xPrev xCurr : Fin N → Bool) (i : Fin N) (u : Bool) :
      Continuous (fun p : FactorSpace N T k ↦
        siteCondDist (stepProb Γ (toParam p) z t xPrev) i xCurr u) := by
    simp_rw [siteCondDist_def]
    exact (hstep t xPrev (Function.update xCurr i u)).div (hmass t xPrev xCurr i) fun p ↦
      (siteCondMass_pos (stepProb_pos Γ (toParam p) z t xPrev) i xCurr).ne'
  simp_rw [seqMpleObj_def, seqMpleStep_def]
  refine continuous_sum_finset Finset.univ fun t _ ↦ Continuous.neg ?_
  refine continuous_sum_finset Finset.univ fun i _ ↦ ?_
  exact (hcond t (prevState x0 x t) (x t) i (x t i)).log fun p ↦
    (siteCondDist_pos (stepProb_pos Γ (toParam p) z t (prevState x0 x t)) i (x t) (x t i)).ne'

private noncomputable def compactFactorSet (N T k : ℕ) (B : ℝ) : Set (FactorSpace N T k) :=
  ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) (B * Real.sqrt ((N : ℝ) * (T : ℝ))) ×ˢ
      ((Set.univ.pi fun _ : Fin k ↦ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1) ×ˢ
        (Set.univ.pi fun _ : Fin k ↦ Metric.closedBall (0 : EuclideanSpace ℝ (Fin T)) 1))) ×ˢ
    (Set.Icc (-B) B ×ˢ (Set.Icc (-B) B ×ˢ Set.Icc (-B) B))) ∩
    {p : FactorSpace N T k |
      ∀ (i : Fin N) (t : Fin T), |∑ j : Fin k, p.1.1 j * p.1.2.1 j i * p.1.2.2 j t| ≤ B}

private lemma isCompact_compactFactorSet (N T k : ℕ) (B : ℝ) :
    IsCompact (compactFactorSet N T k B) := by
  have hK₀ : IsCompact
      ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) (B * Real.sqrt ((N : ℝ) * (T : ℝ))) ×ˢ
          ((Set.univ.pi fun _ : Fin k ↦ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1) ×ˢ
            (Set.univ.pi fun _ : Fin k ↦ Metric.closedBall (0 : EuclideanSpace ℝ (Fin T)) 1))) ×ˢ
        (Set.Icc (-B) B ×ˢ (Set.Icc (-B) B ×ˢ Set.Icc (-B) B))) :=
    ((isCompact_closedBall _ _).prod
      ((isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _).prod
        (isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _))).prod
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have hclosed : IsClosed {p : FactorSpace N T k |
      ∀ (i : Fin N) (t : Fin T), |∑ j : Fin k, p.1.1 j * p.1.2.1 j i * p.1.2.2 j t| ≤ B} := by
    have hEq : {p : FactorSpace N T k |
        ∀ (i : Fin N) (t : Fin T), |∑ j : Fin k, p.1.1 j * p.1.2.1 j i * p.1.2.2 j t| ≤ B} =
        ⋂ i : Fin N, ⋂ t : Fin T,
          (fun p : FactorSpace N T k ↦
            |∑ j : Fin k, p.1.1 j * p.1.2.1 j i * p.1.2.2 j t|) ⁻¹' Set.Iic B := by
      ext p; simp
    rw [hEq]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun t ↦
      isClosed_Iic.preimage (continuous_abs.comp (continuous_factor_entry i t))
  exact hK₀.inter_right hclosed

private lemma zero_mem_compactFactorSet {N T k : ℕ} {B : ℝ} (hB : 0 ≤ B) :
    (0 : FactorSpace N T k) ∈ compactFactorSet N T k B := by
  refine ⟨⟨⟨Metric.mem_closedBall_self (by positivity), ⟨fun _ _ ↦
      Metric.mem_closedBall_self zero_le_one, fun _ _ ↦
      Metric.mem_closedBall_self zero_le_one⟩⟩,
    ⟨⟨by simpa using neg_nonpos.mpr hB, by simpa using hB⟩,
      ⟨by simpa using neg_nonpos.mpr hB, by simpa using hB⟩,
      ⟨by simpa using neg_nonpos.mpr hB, by simpa using hB⟩⟩⟩, ?_⟩
  intro i t
  simpa using hB

private lemma toParam_mem_paramSpace {N T k : ℕ} {B : ℝ} {p : FactorSpace N T k}
    (hp : p ∈ compactFactorSet N T k B) :
    toParam p ∈ paramSpace N T k B := by
  rcases hp with ⟨⟨_, hb, hx, he⟩, hentry⟩
  rw [mem_paramSpace_iff]
  refine ⟨fun i t ↦ hentry i t, abs_le.mpr hb, abs_le.mpr hx, abs_le.mpr he, ?_⟩
  rw [← hasLowRankLatent_iff, hasLowRankLatent_iff_exists_factorization]
  refine ⟨Matrix.of fun i j ↦ p.1.1 j * p.1.2.1 j i, Matrix.of fun t j ↦ p.1.2.2 j t, ?_⟩
  ext i t
  simp [toParam, Matrix.mul_apply]

private lemma exists_compactFactorSet_eq_of_mem_paramSpace {N T k : ℕ} {B : ℝ} (hB : 0 ≤ B)
    {θ : ModelParam N T} (hθ : θ ∈ paramSpace N T k B) :
    ∃ p ∈ compactFactorSet N T k B, toParam p = θ := by
  rcases mem_paramSpace_iff.mp hθ with ⟨hlat, hb, hx, he, hrank⟩
  obtain ⟨s, u, w, _, hs_sq, hu_norm, _, hw_norm, _, hA_eq⟩ :=
    Matrix.exists_lowRank_orthogonal_factorization θ.latents hrank
  let p : FactorSpace N T k := ((s, u, w), (θ.beta, θ.xi, θ.eta))
  refine ⟨p, ?_, ?_⟩
  · refine ⟨⟨⟨?_, ⟨fun j _ ↦ ?_, fun j _ ↦ ?_⟩⟩,
      ⟨abs_le.mp hb, abs_le.mp hx, abs_le.mp he⟩⟩, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      have hfrob : ∑ i : Fin N, ∑ t : Fin T, (θ.latents i t) ^ 2 ≤
          (B * Real.sqrt ((N : ℝ) * (T : ℝ))) ^ 2 := by
        calc ∑ i : Fin N, ∑ t : Fin T, (θ.latents i t) ^ 2
            ≤ ∑ _i : Fin N, ∑ _t : Fin T, B ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun t _ ↦ by
                rw [← sq_abs (θ.latents i t)]
                exact pow_le_pow_left₀ (abs_nonneg _) (hlat i t) 2
          _ = B ^ 2 * ((N : ℝ) * (T : ℝ)) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
          _ = (B * Real.sqrt ((N : ℝ) * (T : ℝ))) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hsq : ‖s‖ ^ 2 ≤ (B * Real.sqrt ((N : ℝ) * (T : ℝ))) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, hs_sq]
        exact hfrob
      exact le_of_sq_le_sq hsq (by positivity)
    · simpa only [Metric.mem_closedBall, dist_zero_right] using hu_norm j
    · simpa only [Metric.mem_closedBall, dist_zero_right] using hw_norm j
    · intro i t
      simpa only [p, ← hA_eq i t] using hlat i t
  · ext i t
    · exact (hA_eq i t).symm
    · rfl
    · rfl
    · rfl

/-- For any interaction matrix `Γ`, rank bound `k`, non-negative parameter bound `B ≥ 0`,
intervention trajectory `z`, initial state `x0`, and observed trajectory `x`, there exists a
minimizer `θHat ∈ paramSpace N T k B` of `seqMpleObj Γ · z x0 x`. -/
theorem exists_isSeqMPLE {N T k : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ) {B : ℝ} (hB : 0 ≤ B)
    (z : Fin T → Fin N → Bool) (x0 : Fin N → Bool) (x : Fin T → Fin N → Bool) :
    ∃ θHat : ModelParam N T, IsSeqMPLE Γ k B z x0 x θHat := by
  obtain ⟨pHat, hpHat_mem, hpHat_min⟩ :=
    (isCompact_compactFactorSet N T k B).exists_isMinOn ⟨0, zero_mem_compactFactorSet hB⟩
      (continuous_seqMpleObj_toParam Γ z x0 x).continuousOn
  refine ⟨toParam pHat, (isSeqMPLE_iff Γ k B z x0 x (toParam pHat)).mpr
    ⟨toParam_mem_paramSpace hpHat_mem, ?_⟩⟩
  intro θ hθ
  obtain ⟨p, hp_mem, rfl⟩ := exists_compactFactorSet_eq_of_mem_paramSpace hB hθ
  exact hpHat_min hp_mem

end ExistenceOfMPLE

/-! ### 2. Low-rank covering bound on deterministic distance `detDist` -/
section DetDistMPLEBound

private lemma exists_paramSpace_net {N T k : ℕ} (hk : 1 ≤ k) (hN : 2 ≤ N) (hT : 2 ≤ T)
    {B : ℝ} (hB : 1 ≤ B) :
    ∃ 𝒩 : Finset (ModelParam N T),
      (∀ θ' ∈ 𝒩, θ' ∈ paramSpace N T k B) ∧
      (∀ θ ∈ paramSpace N T k B, ∃ θ' ∈ 𝒩,
        matrixFrobSq (θ.latents - θ'.latents) ≤ (N : ℝ) / (T : ℝ) ∧
        |θ.beta - θ'.beta| + |θ.xi - θ'.xi| + |θ.eta - θ'.eta| ≤ 1 / (T : ℝ)) ∧
      (𝒩.card : ℝ) ≤
        Real.exp (2 * (18 / Real.log 2 + 1) * B *
          ((k : ℝ) * ((N : ℝ) + (T : ℝ)) * Real.log (T : ℝ))) := by
  classical
  have hNR_pos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hTR_pos : 0 < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hTR_ge2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hB_nn : 0 ≤ B := by linarith
  let S_A : Set (Matrix (Fin N) (Fin T) ℝ) := {A | (∀ i t, |A i t| ≤ B) ∧ A.rank ≤ k}
  set R_A : ℝ := B * Real.sqrt ((N : ℝ) * (T : ℝ))
  set ε_A : ℝ := Real.sqrt ((N : ℝ) / (T : ℝ))
  have hRA_pos : 0 < R_A := mul_pos (by linarith) (Real.sqrt_pos.mpr (mul_pos hNR_pos hTR_pos))
  have hεA_pos : 0 < ε_A := Real.sqrt_pos.mpr (div_pos hNR_pos hTR_pos)
  have hεA_le : ε_A ≤ R_A := by
    have hdiv_le : (N : ℝ) / (T : ℝ) ≤ (N : ℝ) * (T : ℝ) :=
      (div_le_self hNR_pos.le (by linarith)).trans
        (le_mul_of_one_le_right hNR_pos.le (by linarith))
    exact (Real.sqrt_le_sqrt hdiv_le).trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) hB)
  have hSA : ∀ A ∈ S_A, A.rank ≤ k ∧ ∑ i : Fin N, ∑ t : Fin T, (A i t) ^ 2 ≤ R_A ^ 2 := by
    rintro A ⟨hA_entry, hA_rank⟩
    refine ⟨hA_rank, ?_⟩
    calc ∑ i : Fin N, ∑ t : Fin T, (A i t) ^ 2
        ≤ ∑ _i : Fin N, ∑ _t : Fin T, B ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun t _ ↦ by
            rw [← sq_abs (A i t)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hA_entry i t) 2
      _ = B ^ 2 * ((N : ℝ) * (T : ℝ)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ = R_A ^ 2 := by rw [mul_pow, Real.sq_sqrt (by positivity)]
  obtain ⟨𝒩_A, h𝒩A_sub, h𝒩A_cov, h𝒩A_card⟩ :=
    Matrix.exists_lowRank_frobenius_net N T k hRA_pos hεA_pos hεA_le S_A hSA
  obtain ⟨𝒩_s, h𝒩s_mem, h𝒩s_cov, h𝒩s_card⟩ :=
    Metric.exists_box_l1_finset_net hB_nn (by positivity : 0 < 1 / (T : ℝ))
  let mkP : Matrix (Fin N) (Fin T) ℝ × (ℝ × ℝ × ℝ) → ModelParam N T :=
    fun p ↦ ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  refine ⟨(𝒩_A ×ˢ 𝒩_s).image mkP, ?_, ?_, ?_⟩
  · intro θ' hθ'
    rcases Finset.mem_image.mp hθ' with ⟨⟨A', q⟩, hmem, rfl⟩
    rcases Finset.mem_product.mp hmem with ⟨hA', hq⟩
    rcases h𝒩A_sub hA' with ⟨hA'_entry, hA'_rank⟩
    rcases h𝒩s_mem q hq with ⟨hq1, hq2, hq3⟩
    exact ⟨hA'_entry, hq1, hq2, hq3, hA'_rank⟩
  · intro θ hθ
    rcases mem_paramSpace_iff.mp hθ with ⟨hlat, hb, hx, he, hrank⟩
    obtain ⟨A', hA'_mem, hA'_dist⟩ := h𝒩A_cov θ.latents ⟨hlat, hrank⟩
    obtain ⟨q, hq_mem, hq_dist⟩ := h𝒩s_cov (θ.beta, θ.xi, θ.eta) hb hx he
    refine ⟨mkP (A', q), Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨hA'_mem, hq_mem⟩),
      ?_, hq_dist⟩
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hA'_dist 2
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.sq_sqrt (by positivity)] at hsq
    simpa only [matrixFrobSq_def, mkP, Matrix.sub_apply] using hsq
  · have hratio : 18 * R_A / ε_A = 18 * B * (T : ℝ) := by
      dsimp only [R_A, ε_A]
      rw [Real.sqrt_mul hNR_pos.le, Real.sqrt_div hNR_pos.le]
      have hsqN : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNR_pos).ne'
      have hsqT : Real.sqrt (T : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hTR_pos).ne'
      field_simp [hsqN, hsqT]
      rw [sq, Real.mul_self_sqrt hTR_pos.le]
    rw [hratio] at h𝒩A_card
    have h𝒩s_card' : (𝒩_s.card : ℝ) ≤ (18 * B * (T : ℝ)) ^ 3 := by
      rw [show 3 * B / (1 / (T : ℝ)) + 1 = 3 * B * (T : ℝ) + 1 by field_simp] at h𝒩s_card
      have hbase_le : 3 * B * (T : ℝ) + 1 ≤ 18 * B * (T : ℝ) := by nlinarith
      exact h𝒩s_card.trans (pow_le_pow_left₀ (by positivity) hbase_le 3)
    have hexp_nat : k * (N + T + 1) + 3 ≤ 2 * k * (N + T) := by nlinarith
    have h18_ge1 : (1 : ℝ) ≤ 18 * B * (T : ℝ) := by nlinarith
    have hcard_pow : (((𝒩_A ×ˢ 𝒩_s).image mkP).card : ℝ) ≤
        (18 * B * (T : ℝ)) ^ (2 * k * (N + T)) := by
      calc (((𝒩_A ×ˢ 𝒩_s).image mkP).card : ℝ)
          ≤ ((𝒩_A ×ˢ 𝒩_s).card : ℝ) := by exact_mod_cast Finset.card_image_le
        _ = (𝒩_A.card : ℝ) * (𝒩_s.card : ℝ) := by simp [Finset.card_product]
        _ ≤ (18 * B * (T : ℝ)) ^ (k * (N + T + 1)) * (18 * B * (T : ℝ)) ^ 3 := by gcongr
        _ = (18 * B * (T : ℝ)) ^ (k * (N + T + 1) + 3) := (pow_add _ _ _).symm
        _ ≤ (18 * B * (T : ℝ)) ^ (2 * k * (N + T)) := pow_le_pow_right₀ h18_ge1 hexp_nat
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogT_ge : Real.log 2 ≤ Real.log (T : ℝ) := Real.log_le_log (by norm_num) hTR_ge2
    have h18_exp : 18 * B * (T : ℝ) ≤
        Real.exp ((18 / Real.log 2 + 1) * B * Real.log (T : ℝ)) := by
      have h1 : 18 * B ≤ Real.exp (18 * B) := by linarith [Real.add_one_le_exp (18 * B)]
      have h2 : 18 * B * (T : ℝ) ≤ Real.exp (18 * B + Real.log (T : ℝ)) := by
        rw [Real.exp_add, Real.exp_log hTR_pos]
        exact mul_le_mul_of_nonneg_right h1 hTR_pos.le
      refine h2.trans (Real.exp_le_exp.mpr ?_)
      have hB_log : 18 * B ≤ (18 / Real.log 2) * B * Real.log (T : ℝ) := by
        have hmul : 18 * B * Real.log 2 ≤ 18 * B * Real.log (T : ℝ) :=
          mul_le_mul_of_nonneg_left hlogT_ge (by positivity)
        have hrew : (18 / Real.log 2) * B * Real.log (T : ℝ) =
            (18 * B * Real.log (T : ℝ)) / Real.log 2 := by ring
        rw [hrew, le_div_iff₀ hlog2_pos]
        exact hmul
      have hT_log : Real.log (T : ℝ) ≤ B * Real.log (T : ℝ) :=
        le_mul_of_one_le_left (hlog2_pos.le.trans hlogT_ge) hB
      linarith
    refine hcard_pow.trans ?_
    calc (18 * B * (T : ℝ)) ^ (2 * k * (N + T))
        ≤ (Real.exp ((18 / Real.log 2 + 1) * B * Real.log (T : ℝ))) ^ (2 * k * (N + T)) :=
          pow_le_pow_left₀ (by positivity) h18_exp _
      _ = Real.exp (2 * (18 / Real.log 2 + 1) * B *
            ((k : ℝ) * ((N : ℝ) + (T : ℝ)) * Real.log (T : ℝ))) := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          ring

private lemma detDistPair_and_lipschitz_of_net_approx {N T : ℕ} (hN : 2 ≤ N) (hT : 2 ≤ T)
    {Γ : Matrix (Fin N) (Fin N) ℝ} (hΓ_symm : Γ.IsSymm) (hΓ_diag : ∀ i, Γ i i = 0)
    (hΓ_inf : matrixInfNorm Γ = 1) {θ θ' : ModelParam N T}
    (hfrob : matrixFrobSq (θ.latents - θ'.latents) ≤ (N : ℝ) / (T : ℝ))
    (hscal : |θ.beta - θ'.beta| + |θ.xi - θ'.xi| + |θ.eta - θ'.eta| ≤ 1 / (T : ℝ))
    (z : Fin T → Fin N → Bool) (x0 : Fin N → Bool) (x : Fin T → Fin N → Bool) :
    detDistPair Γ θ θ' ≤ (N : ℝ) ∧
      |seqMpleObj Γ θ z x0 x - seqMpleObj Γ θ' z x0 x| ≤ 4 * (N : ℝ) := by
  have hNR_pos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hTR_pos : 0 < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hTR_ge2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  refine ⟨?_, ?_⟩
  · have hlat_term : matrixFrobSq (θ.latents - θ'.latents) / ((N : ℝ) * (T : ℝ)) ≤
        1 / (T : ℝ) ^ 2 := by
      calc matrixFrobSq (θ.latents - θ'.latents) / ((N : ℝ) * (T : ℝ))
          ≤ ((N : ℝ) / (T : ℝ)) / ((N : ℝ) * (T : ℝ)) :=
            div_le_div_of_nonneg_right hfrob (by positivity)
        _ = 1 / (T : ℝ) ^ 2 := by field_simp [hNR_pos.ne', hTR_pos.ne']
    have hscal_sq : (θ.beta - θ'.beta) ^ 2 + (θ.xi - θ'.xi) ^ 2 + (θ.eta - θ'.eta) ^ 2 ≤
        1 / (T : ℝ) ^ 2 := by
      set b := |θ.beta - θ'.beta|
      set x_d := |θ.xi - θ'.xi|
      set e := |θ.eta - θ'.eta|
      have hsum_sq : b ^ 2 + x_d ^ 2 + e ^ 2 ≤ (b + x_d + e) ^ 2 := by
        nlinarith [abs_nonneg (θ.beta - θ'.beta), abs_nonneg (θ.xi - θ'.xi),
          abs_nonneg (θ.eta - θ'.eta)]
      have h1 : (b + x_d + e) ^ 2 ≤ (1 / (T : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hscal 2
      rw [← sq_abs (θ.beta - θ'.beta), ← sq_abs (θ.xi - θ'.xi), ← sq_abs (θ.eta - θ'.eta)]
      exact hsum_sq.trans (h1.trans_eq (by ring))
    have hstar_le : starredNormSq θ θ' ≤ 2 / (T : ℝ) ^ 2 := by
      rw [starredNormSq_def]
      linarith [hlat_term, hscal_sq,
        show 1 / (T : ℝ) ^ 2 + 1 / (T : ℝ) ^ 2 = 2 / (T : ℝ) ^ 2 by ring]
    calc detDistPair Γ θ θ'
        ≤ (T : ℝ) * matrixFrobSq Γ * (2 / (T : ℝ) ^ 2) := by
          rw [detDistPair_def]
          exact mul_le_mul_of_nonneg_left hstar_le
            (mul_nonneg hTR_pos.le (matrixFrobSq_nonneg Γ))
      _ = (2 / (T : ℝ)) * matrixFrobSq Γ := by field_simp [hTR_pos.ne']
      _ ≤ 1 * matrixFrobSq Γ :=
          mul_le_mul_of_nonneg_right ((div_le_one hTR_pos).mpr hTR_ge2) (matrixFrobSq_nonneg Γ)
      _ ≤ (N : ℝ) := by rw [one_mul]; exact frobSq_le_card_of_infNorm_eq_one hΓ_inf
  · set Δ := θ.latents - θ'.latents
    have hl1_sq : (matrixL1Norm Δ) ^ 2 ≤ (N : ℝ) ^ 2 := by
      have hcs1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : Fin N ↦ (1 : ℝ)) (fun i : Fin N ↦ ∑ t : Fin T, |Δ i t|)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at hcs1
      have hcs2 (i : Fin N) :
          (∑ t : Fin T, |Δ i t|) ^ 2 ≤ (T : ℝ) * ∑ t : Fin T, (Δ i t) ^ 2 := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun _ : Fin T ↦ (1 : ℝ)) (fun t : Fin T ↦ |Δ i t|)
        simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, sq_abs] using h
      calc (matrixL1Norm Δ) ^ 2
          ≤ (N : ℝ) * ∑ i : Fin N, (∑ t : Fin T, |Δ i t|) ^ 2 := by
            rw [matrixL1Norm_def]; exact hcs1
        _ ≤ (N : ℝ) * ∑ i : Fin N, (T : ℝ) * ∑ t : Fin T, (Δ i t) ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hcs2 i) hNR_pos.le
        _ = ((N : ℝ) * (T : ℝ)) * matrixFrobSq Δ := by
            rw [matrixFrobSq_def, ← Finset.mul_sum]; ring
        _ ≤ ((N : ℝ) * (T : ℝ)) * ((N : ℝ) / (T : ℝ)) :=
            mul_le_mul_of_nonneg_left hfrob (by positivity)
        _ = (N : ℝ) ^ 2 := by field_simp [hTR_pos.ne']
    have hl1_nn : 0 ≤ matrixL1Norm Δ := by
      rw [matrixL1Norm_def]
      exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hl1_le : matrixL1Norm Δ ≤ (N : ℝ) := le_of_sq_le_sq hl1_sq hNR_pos.le
    have hscal_nt :
        (N : ℝ) * (T : ℝ) *
          (|θ.beta - θ'.beta| + |θ.xi - θ'.xi| + |θ.eta - θ'.eta|) ≤ (N : ℝ) := by
      calc (N : ℝ) * (T : ℝ) * (|θ.beta - θ'.beta| + |θ.xi - θ'.xi| + |θ.eta - θ'.eta|)
          ≤ (N : ℝ) * (T : ℝ) * (1 / (T : ℝ)) :=
            mul_le_mul_of_nonneg_left hscal (by positivity)
        _ = (N : ℝ) := by field_simp [hTR_pos.ne']
    exact (lipschitz_seqMpleObj hΓ_symm hΓ_diag hΓ_inf θ θ' z x0 x).trans (by linarith)

private lemma detDist_quarter_le_of_le_of_pair_le {N T : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ)
    {θStar θ θ' : ModelParam N T} {R : ℝ} (hR : 0 ≤ R)
    (hd : R ≤ detDist Γ θStar θ) (hp : detDistPair Γ θ θ' ≤ R / 4) :
    R / 4 ≤ detDist Γ θStar θ' := by
  have htri := sqrt_detDistPair_triangle Γ θ θ' θStar
  rw [← detDist_def Γ θStar θ, ← detDist_def Γ θStar θ'] at htri
  have h1 : Real.sqrt R ≤ Real.sqrt (detDist Γ θStar θ) := Real.sqrt_le_sqrt hd
  have hsq4 : Real.sqrt 4 = (2 : ℝ) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h2 : Real.sqrt (detDistPair Γ θ θ') ≤ Real.sqrt R / 2 := by
    refine (Real.sqrt_le_sqrt hp).trans_eq ?_
    rw [Real.sqrt_div hR, hsq4]
  have h3 : Real.sqrt R / 2 ≤ Real.sqrt (detDist Γ θStar θ') := by linarith
  have hd'_nn : 0 ≤ detDist Γ θStar θ' := by
    rw [detDist_def, detDistPair_def]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg T) (matrixFrobSq_nonneg Γ))
      (starredNormSq_nonneg _ _)
  have hsq := pow_le_pow_left₀ (by positivity) h3 2
  rwa [Real.sq_sqrt hd'_nn, div_pow, Real.sq_sqrt hR, show (2 : ℝ) ^ 2 = 4 by norm_num] at hsq

private lemma net_tail_product_le_delta {N T k : ℕ} (hk : 1 ≤ k) (hN : 2 ≤ N) (hT : 2 ≤ T)
    {B c₂ C₂ c δ K_card : ℝ} (hB1 : 1 ≤ B) (hC₂ : 0 < C₂) (hδ_pos : 0 < δ) (hδ_lt : δ < 1 / 2)
    (hcard : K_card ≤ Real.exp (2 * (18 / Real.log 2 + 1) * B *
      ((k : ℝ) * ((N : ℝ) + (T : ℝ)) * Real.log (T : ℝ))))
    (hexp4 : (4 : ℝ) ≤ Real.exp ((c - c₂) * B))
    (hexp_a₀ : 4 * (2 * (18 / Real.log 2 + 1) + C₂ / Real.log 2) * B ≤
      Real.exp ((c - c₂) * B)) :
    let L := (k : ℝ) * ((N : ℝ) + (T : ℝ)) * Real.log (T : ℝ) + Real.log (1 / δ)
    let R := Real.exp (c * B) * L
    K_card * (C₂ * Real.log ((N : ℝ) * (T : ℝ)) * Real.exp (-Real.exp (-c₂ * B) * (R / 4))) ≤
      δ := by
  intro L R
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hNR_pos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hTR_pos : 0 < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hkR_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkR_pos : 0 < (k : ℝ) := by linarith
  have hlogT_ge : Real.log 2 ≤ Real.log (T : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hT)
  have hlogT_pos : 0 < Real.log (T : ℝ) := hlog2_pos.trans_le hlogT_ge
  have hlogδ_pos : 0 < Real.log (1 / δ) :=
    Real.log_pos ((one_lt_div hδ_pos).mpr (by linarith))
  set M : ℝ := (k : ℝ) * ((N : ℝ) + (T : ℝ)) * Real.log (T : ℝ)
  have hM_pos : 0 < M := by positivity
  let a₀ : ℝ := 2 * (18 / Real.log 2 + 1) + C₂ / Real.log 2
  have hlogNT_le : Real.log ((N : ℝ) * (T : ℝ)) ≤ (N : ℝ) + (T : ℝ) := by
    rw [Real.log_mul hNR_pos.ne' hTR_pos.ne']
    linarith [Real.log_le_sub_one_of_pos hNR_pos, Real.log_le_sub_one_of_pos hTR_pos]
  have hC₂_log_exp : C₂ * Real.log ((N : ℝ) * (T : ℝ)) ≤
      Real.exp ((C₂ / Real.log 2) * B * M) := by
    have h1 : C₂ * Real.log ((N : ℝ) * (T : ℝ)) ≤ C₂ * ((N : ℝ) + (T : ℝ)) :=
      mul_le_mul_of_nonneg_left hlogNT_le hC₂.le
    have h2 : C₂ * ((N : ℝ) + (T : ℝ)) ≤ Real.exp (C₂ * ((N : ℝ) + (T : ℝ))) := by
      linarith [Real.add_one_le_exp (C₂ * ((N : ℝ) + (T : ℝ)))]
    refine (h1.trans h2).trans (Real.exp_le_exp.mpr ?_)
    have hNT_M : ((N : ℝ) + (T : ℝ)) * Real.log 2 ≤ B * M := by
      calc ((N : ℝ) + (T : ℝ)) * Real.log 2
          ≤ 1 * (((N : ℝ) + (T : ℝ)) * Real.log (T : ℝ)) := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_left hlogT_ge (by positivity)
        _ ≤ (k : ℝ) * (((N : ℝ) + (T : ℝ)) * Real.log (T : ℝ)) :=
            mul_le_mul_of_nonneg_right hkR_ge1 (by positivity)
        _ = M := by ring
        _ ≤ B * M := le_mul_of_one_le_left hM_pos.le hB1
    rw [show (C₂ / Real.log 2) * B * M = C₂ * (B * M) / Real.log 2 by ring,
      le_div_iff₀ hlog2_pos]
    calc C₂ * ((N : ℝ) + (T : ℝ)) * Real.log 2
        = C₂ * (((N : ℝ) + (T : ℝ)) * Real.log 2) := by ring
      _ ≤ C₂ * (B * M) := mul_le_mul_of_nonneg_left hNT_M hC₂.le
  have hlog_nn : 0 ≤ Real.log ((N : ℝ) * (T : ℝ)) :=
    Real.log_nonneg (by exact_mod_cast (by nlinarith : 1 ≤ N * T))
  calc K_card * (C₂ * Real.log ((N : ℝ) * (T : ℝ)) * Real.exp (-Real.exp (-c₂ * B) * (R / 4)))
      = (K_card * (C₂ * Real.log ((N : ℝ) * (T : ℝ)))) *
          Real.exp (-Real.exp (-c₂ * B) * (R / 4)) := by ring
    _ ≤ (Real.exp (2 * (18 / Real.log 2 + 1) * B * M) *
          Real.exp ((C₂ / Real.log 2) * B * M)) *
          Real.exp (-Real.exp (-c₂ * B) * (R / 4)) := by gcongr
    _ = Real.exp (a₀ * B * M - Real.exp (-c₂ * B) * (R / 4)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [a₀]; ring
    _ ≤ Real.exp (-Real.log (1 / δ)) := by
        refine Real.exp_le_exp.mpr ?_
        have hR_exp : Real.exp (-c₂ * B) * (R / 4) =
            (Real.exp ((c - c₂) * B) / 4) * (M + Real.log (1 / δ)) := by
          dsimp only [R, L, M]
          rw [show Real.exp (-c₂ * B) *
                (Real.exp (c * B) * ((k : ℝ) * ((N : ℝ) + (T : ℝ)) * Real.log (T : ℝ) +
                  Real.log (1 / δ)) / 4) =
              ((Real.exp (-c₂ * B) * Real.exp (c * B)) / 4) *
                ((k : ℝ) * ((N : ℝ) + (T : ℝ)) * Real.log (T : ℝ) + Real.log (1 / δ)) by ring,
            ← Real.exp_add, show -c₂ * B + c * B = (c - c₂) * B by ring]
        rw [hR_exp]
        have h1 : a₀ * B * M ≤ (Real.exp ((c - c₂) * B) / 4) * M :=
          mul_le_mul_of_nonneg_right (by dsimp only [a₀]; linarith [hexp_a₀]) hM_pos.le
        have h2 : Real.log (1 / δ) ≤ (Real.exp ((c - c₂) * B) / 4) * Real.log (1 / δ) :=
          le_mul_of_one_le_left hlogδ_pos.le (by linarith [hexp4])
        linarith
    _ = δ := by rw [one_div, Real.log_inv, neg_neg, Real.exp_log hδ_pos]

/-- Uniform Dobrushin-margin deterministic distance bound for any sequential MPLE (`1 ≤ k`,
`2 ≤ T`): for `0 ≤ α < 1` and `c_exc : ℝ`, there exists `c > 0` depending only on `(α, c_exc)`
such that under `HasLowRankLatent k θStar`, `HasBoundedInteraction Γ θStar B`, `|θStar.xi| ≤ α`,
and `HasExcitableInterventions k B c_exc θStar z`, for every `δ ∈ (0, 1 / 2)`, with probability
at least `1 - δ`, every sequential MPLE `θHat` satisfies
`detDist Γ θStar θHat ≤ exp(c B) (k (N + T) log T + log(1 / δ))`. -/
theorem detDist_mple_bound {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (c_exc : ℝ) :
    ∃ c > 0,
      ∀ {N T k : ℕ}, 1 ≤ k → 2 ≤ T → ∀ (Γ : Matrix (Fin N) (Fin N) ℝ)
        (θStar : ModelParam N T) (B : ℝ) (z : Fin T → Fin N → Bool) (x0 : Fin N → Bool),
        HasLowRankLatent k θStar → HasBoundedInteraction Γ θStar B → |θStar.xi| ≤ α →
        HasExcitableInterventions k B c_exc θStar z →
        ∀ δ ∈ Set.Ioo (0 : ℝ) (1 / 2),
          1 - δ ≤ finProb (trajProb Γ θStar z x0)
            {x | ∀ θHat, IsSeqMPLE Γ k B z x0 x θHat →
              detDist Γ θStar θHat ≤
                Real.exp (c * B) *
                  ((k : ℝ) * ((N : ℝ) + (T : ℝ)) * Real.log (T : ℝ) + Real.log (1 / δ))} := by
  obtain ⟨c₂, hc₂, C₂, hC₂, hsep⟩ := pointwise_deterministic_separation hα0 hα1 c_exc
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let a₀ : ℝ := 2 * (18 / Real.log 2 + 1) + C₂ / Real.log 2
  have ha₀_pos : 0 < a₀ := by positivity
  let d₁ : ℝ := max 2 (4 * a₀)
  let d₂ : ℝ := max 0 (Real.log (16 / Real.log 2))
  let c : ℝ := c₂ + max d₁ d₂
  have hc_pos : 0 < c := by
    have hd₁ : (2 : ℝ) ≤ max d₁ d₂ := (le_max_left 2 (4 * a₀)).trans (le_max_left d₁ d₂)
    linarith
  refine ⟨c, hc_pos, ?_⟩
  intro N T k hk hT Γ θStar B z x0 hLow hBound hxi hExc δ ⟨hδ_pos, hδ_lt⟩
  classical
  rcases (hasBoundedInteraction_iff Γ θStar B).mp hBound with
    ⟨hΓ_symm, hΓ_diag, hΓ_inf, hB1, _⟩
  have hN2 : 2 ≤ N := two_le_of_diag_zero_of_infNorm_eq_one hΓ_diag hΓ_inf
  have hNR_pos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hTR_pos : 0 < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hkR_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkR_pos : 0 < (k : ℝ) := by linarith
  have hlogT_ge : Real.log 2 ≤ Real.log (T : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hT)
  have hlogT_pos : 0 < Real.log (T : ℝ) := hlog2_pos.trans_le hlogT_ge
  have hlogδ_pos : 0 < Real.log (1 / δ) :=
    Real.log_pos ((one_lt_div hδ_pos).mpr (by linarith))
  set M : ℝ := (k : ℝ) * ((N : ℝ) + (T : ℝ)) * Real.log (T : ℝ)
  have hM_pos : 0 < M := by positivity
  set L : ℝ := M + Real.log (1 / δ)
  have hL_pos : 0 < L := by positivity
  set R : ℝ := Real.exp (c * B) * L
  have hR_pos : 0 < R := by positivity
  obtain ⟨𝒩, h𝒩_sub, h𝒩_cov, h𝒩_card⟩ := exists_paramSpace_net hk hN2 hT hB1
  let 𝒩_far : Finset (ModelParam N T) := 𝒩.filter fun θ' ↦ R / 4 ≤ detDist Γ θStar θ'
  let F : ModelParam N T → Set (Fin T → Fin N → Bool) := fun θ' ↦
    {x | seqMpleObj Γ θ' z x0 x < seqMpleObj Γ θStar z x0 x + Real.exp (-c₂ * B) * (R / 4)}
  let E_net : Set (Fin T → Fin N → Bool) :=
    {x | ∀ θ' ∈ 𝒩_far, seqMpleObj Γ θStar z x0 x + Real.exp (-c₂ * B) * (R / 4) ≤
      seqMpleObj Γ θ' z x0 x}
  have hcc₂_ge_d₁ : d₁ ≤ c - c₂ := by simp only [c, add_sub_cancel_left]; exact le_max_left _ _
  have hcc₂_ge_d₂ : d₂ ≤ c - c₂ := by simp only [c, add_sub_cancel_left]; exact le_max_right _ _
  have hexp_ge4 : (4 : ℝ) ≤ Real.exp ((c - c₂) * B) := by
    have hge2 : (2 : ℝ) ≤ (c - c₂) * B := by
      nlinarith [hB1, (le_max_left 2 (4 * a₀)).trans hcc₂_ge_d₁]
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have he2 : (4 : ℝ) ≤ Real.exp 2 := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) he1 2
        _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    exact he2.trans (Real.exp_le_exp.mpr hge2)
  have hexp_ge_a₀ : 4 * a₀ * B ≤ Real.exp ((c - c₂) * B) := by
    have hle : 4 * a₀ * B ≤ (c - c₂) * B :=
      mul_le_mul_of_nonneg_right ((le_max_right 2 (4 * a₀)).trans hcc₂_ge_d₁) (by linarith)
    exact hle.trans (by linarith [Real.add_one_le_exp ((c - c₂) * B)])
  have hexp_ge_16 : 16 / Real.log 2 ≤ Real.exp ((c - c₂) * B) := by
    have hlog_le : Real.log (16 / Real.log 2) ≤ (c - c₂) * B := by
      have hd₂_nn : 0 ≤ d₂ := le_max_left 0 _
      calc Real.log (16 / Real.log 2)
          ≤ d₂ := le_max_right 0 _
        _ ≤ d₂ * B := le_mul_of_one_le_right hd₂_nn hB1
        _ ≤ (c - c₂) * B := mul_le_mul_of_nonneg_right hcc₂_ge_d₂ (by linarith)
    rw [← Real.exp_log (by positivity : 0 < 16 / Real.log 2)]
    exact Real.exp_le_exp.mpr hlog_le
  have hEnet_compl_prob : finProb (trajProb Γ θStar z x0) E_netᶜ ≤ δ := by
    have hcompl_eq : E_netᶜ = ⋃ θ' ∈ 𝒩_far, F θ' := by ext x; simp [E_net, F]
    rw [hcompl_eq]
    have hterm (θ' : ModelParam N T) (hθ' : θ' ∈ 𝒩_far) :
        finProb (trajProb Γ θStar z x0) (F θ') ≤
          C₂ * Real.log ((N : ℝ) * (T : ℝ)) * Real.exp (-Real.exp (-c₂ * B) * (R / 4)) := by
      rcases Finset.mem_filter.mp hθ' with ⟨hθ'_mem, hθ'_far⟩
      set u₂ : ℝ := Real.sqrt (R / 4)
      have hu₂_pos : 0 < u₂ := Real.sqrt_pos.mpr (by positivity)
      have hu₂_sq : u₂ ^ 2 = R / 4 := Real.sq_sqrt (by positivity)
      have hp := hsep hT Γ θStar θ' B z x0 hLow hBound hxi hExc (h𝒩_sub θ' hθ'_mem)
        u₂ hu₂_pos (hu₂_sq.trans_le hθ'_far)
      rw [hu₂_sq] at hp
      have hFc : (F θ')ᶜ =
          {x | seqMpleObj Γ θStar z x0 x + Real.exp (-c₂ * B) * (R / 4) ≤
            seqMpleObj Γ θ' z x0 x} := by ext x; simp [F]
      rw [← hFc] at hp
      linarith [finProb_compl (trajProb_sum_eq_one Γ θStar z x0) (F θ')]
    have hcard_le : (𝒩_far.card : ℝ) ≤
        Real.exp (2 * (18 / Real.log 2 + 1) * B * M) :=
      (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans h𝒩_card
    calc finProb (trajProb Γ θStar z x0) (⋃ θ' ∈ 𝒩_far, F θ')
        ≤ ∑ θ' ∈ 𝒩_far, finProb (trajProb Γ θStar z x0) (F θ') :=
          finProb_biUnion_le (trajProb_nonneg Γ θStar z x0) 𝒩_far F
      _ ≤ ∑ _θ' ∈ 𝒩_far,
            C₂ * Real.log ((N : ℝ) * (T : ℝ)) * Real.exp (-Real.exp (-c₂ * B) * (R / 4)) :=
          Finset.sum_le_sum fun θ' hθ' ↦ hterm θ' hθ'
      _ = (𝒩_far.card : ℝ) *
            (C₂ * Real.log ((N : ℝ) * (T : ℝ)) * Real.exp (-Real.exp (-c₂ * B) * (R / 4))) := by
          simp
      _ ≤ δ := net_tail_product_le_delta hk hN2 hT hB1 hC₂ hδ_pos hδ_lt hcard_le
          hexp_ge4 hexp_ge_a₀
  have hN_lt_L : (N : ℝ) * Real.log 2 < L := by
    have hN_le_M : (N : ℝ) * Real.log 2 ≤ M := by
      calc (N : ℝ) * Real.log 2
          ≤ 1 * (((N : ℝ) + (T : ℝ)) * Real.log (T : ℝ)) := by
            rw [one_mul]
            exact mul_le_mul (by linarith) hlogT_ge hlog2_pos.le (by positivity)
        _ ≤ (k : ℝ) * (((N : ℝ) + (T : ℝ)) * Real.log (T : ℝ)) :=
            mul_le_mul_of_nonneg_right hkR_ge1 (by positivity)
        _ = M := by ring
    dsimp only [L]
    linarith
  have h4N_lt_sep : 4 * (N : ℝ) < Real.exp (-c₂ * B) * (R / 4) := by
    have hR_exp : Real.exp (-c₂ * B) * (R / 4) = (Real.exp ((c - c₂) * B) / 4) * L := by
      dsimp only [R]
      rw [show Real.exp (-c₂ * B) * (Real.exp (c * B) * L / 4) =
          ((Real.exp (-c₂ * B) * Real.exp (c * B)) / 4) * L by ring,
        ← Real.exp_add, show -c₂ * B + c * B = (c - c₂) * B by ring]
    rw [hR_exp]
    have h4N_eq : 4 * (N : ℝ) = ((16 / Real.log 2) / 4) * ((N : ℝ) * Real.log 2) := by
      field_simp [hlog2_pos.ne']; ring
    rw [h4N_eq]
    calc ((16 / Real.log 2) / 4) * ((N : ℝ) * Real.log 2)
        < ((16 / Real.log 2) / 4) * L :=
          mul_lt_mul_of_pos_left hN_lt_L (by positivity)
      _ ≤ (Real.exp ((c - c₂) * B) / 4) * L :=
          mul_le_mul_of_nonneg_right (by linarith [hexp_ge_16]) hL_pos.le
  have hN_le_R4 : (N : ℝ) ≤ R / 4 := by
    have hle : Real.exp (-c₂ * B) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h1 : Real.exp (-c₂ * B) * (R / 4) ≤ R / 4 :=
      mul_le_of_le_one_left (by positivity) hle
    linarith
  let E_target : Set (Fin T → Fin N → Bool) :=
    {x | ∀ θHat, IsSeqMPLE Γ k B z x0 x θHat → detDist Γ θStar θHat ≤ R}
  have hsub : E_net ⊆ E_target := fun x hx θHat hMPLE ↦ by
    rcases (isSeqMPLE_iff Γ k B z x0 x θHat).mp hMPLE with ⟨hθHat_mem, hθHat_min⟩
    have hmin_star := hθHat_min θStar (hBound.mem_paramSpace hLow)
    by_contra hgt
    push Not at hgt
    obtain ⟨θ', hθ'_mem, hfrob, hscal⟩ := h𝒩_cov θHat hθHat_mem
    obtain ⟨hpair_le, hlip⟩ :=
      detDistPair_and_lipschitz_of_net_approx hN2 hT hΓ_symm hΓ_diag hΓ_inf hfrob hscal z x0 x
    have hθ'_far : R / 4 ≤ detDist Γ θStar θ' :=
      detDist_quarter_le_of_le_of_pair_le Γ hR_pos.le hgt.le (hpair_le.trans hN_le_R4)
    have hsep_θ' := hx θ' (Finset.mem_filter.mpr ⟨hθ'_mem, hθ'_far⟩)
    have hdiff_le : seqMpleObj Γ θ' z x0 x - seqMpleObj Γ θHat z x0 x ≤ 4 * (N : ℝ) := by
      rw [abs_sub_comm] at hlip
      exact (le_abs_self _).trans hlip
    linarith
  have hprob_net : 1 - δ ≤ finProb (trajProb Γ θStar z x0) E_net := by
    linarith [finProb_compl (trajProb_sum_eq_one Γ θStar z x0) E_net, hEnet_compl_prob]
  exact hprob_net.trans (finProb_mono (trajProb_nonneg Γ θStar z x0) hsub)

/-- Fixed-model deterministic distance bound for any sequential MPLE (`1 ≤ k`, `2 ≤ T`) under
`HasLowRankLatent`, `HasBoundedInteraction`, and `HasExcitableInterventions` (see
`detDist_mple_bound` for the uniform `Real.exp (c * B)` scaling across models). -/
theorem detDist_mple_bound_of_model {N T k : ℕ} (hk : 1 ≤ k) (hT : 2 ≤ T)
    {Γ : Matrix (Fin N) (Fin N) ℝ} {θStar : ModelParam N T} {B c_exc : ℝ}
    {z : Fin T → Fin N → Bool}
    (hLow : HasLowRankLatent k θStar)
    (hBound : HasBoundedInteraction Γ θStar B)
    (hExc : HasExcitableInterventions k B c_exc θStar z) :
    ∃ C_B > 0, ∀ (x0 : Fin N → Bool), ∀ δ ∈ Set.Ioo (0 : ℝ) (1 / 2),
      1 - δ ≤ finProb (trajProb Γ θStar z x0)
        {x | ∀ θHat, IsSeqMPLE Γ k B z x0 x θHat →
          detDist Γ θStar θHat ≤
            C_B * ((k : ℝ) * ((N : ℝ) + (T : ℝ)) * Real.log (T : ℝ) + Real.log (1 / δ))} := by
  obtain ⟨c, _, hdet⟩ := detDist_mple_bound (abs_nonneg θStar.xi) hBound.2.2.2.2.1 c_exc
  exact ⟨Real.exp (c * B), Real.exp_pos _, fun x0 δ hδ ↦
    hdet hk hT Γ θStar B z x0 hLow hBound le_rfl hExc δ hδ⟩

end DetDistMPLEBound

/-! ### 3. Single-sample parameter estimation rate in `starredNormSq` -/
section ParamEstimation

/-- Uniform Dobrushin-margin single-sample parameter estimation bound (`1 ≤ k`, `2 ≤ T`): for
`0 ≤ α < 1` and `c_exc : ℝ`, there exists `c > 0` depending only on `(α, c_exc)` such that under
`HasLowRankLatent k θStar`, `HasBoundedInteraction Γ θStar B`, `|θStar.xi| ≤ α`, and
`HasExcitableInterventions k B c_exc θStar z`, for every `δ ∈ (0, 1 / 2)`, with probability at
least `1 - δ`, every sequential MPLE `θHat` satisfies
`starredNormSq θHat θStar ≤ exp(c B) ((k (N + T) log T + log(1 / δ)) / (T ‖Γ‖_F²))`. -/
theorem mple_param_estimation {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (c_exc : ℝ) :
    ∃ c > 0,
      ∀ {N T k : ℕ}, 1 ≤ k → 2 ≤ T → ∀ (Γ : Matrix (Fin N) (Fin N) ℝ)
        (θStar : ModelParam N T) (B : ℝ) (z : Fin T → Fin N → Bool) (x0 : Fin N → Bool),
        HasLowRankLatent k θStar → HasBoundedInteraction Γ θStar B → |θStar.xi| ≤ α →
        HasExcitableInterventions k B c_exc θStar z →
        ∀ δ ∈ Set.Ioo (0 : ℝ) (1 / 2),
          1 - δ ≤ finProb (trajProb Γ θStar z x0)
            {x | ∀ θHat, IsSeqMPLE Γ k B z x0 x θHat →
              starredNormSq θHat θStar ≤
                Real.exp (c * B) *
                  (((k : ℝ) * ((N : ℝ) + (T : ℝ)) * Real.log (T : ℝ) + Real.log (1 / δ)) /
                    ((T : ℝ) * matrixFrobSq Γ))} := by
  obtain ⟨c, hc, hdet⟩ := detDist_mple_bound hα0 hα1 c_exc
  refine ⟨c, hc, ?_⟩
  intro N T k hk hT Γ θStar B z x0 hLow hBound hxi hExc δ hδ
  have hTR_pos : 0 < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hFrob_pos : 0 < matrixFrobSq Γ := frobSq_pos_of_infNorm_eq_one hBound.2.2.1
  have hTF_pos : 0 < (T : ℝ) * matrixFrobSq Γ := mul_pos hTR_pos hFrob_pos
  refine (hdet hk hT Γ θStar B z x0 hLow hBound hxi hExc δ hδ).trans
    (finProb_mono (trajProb_nonneg Γ θStar z x0) fun x hx θHat hMPLE ↦ ?_)
  have hd := hx θHat hMPLE
  rw [detDist_def, detDistPair_def] at hd
  rw [← mul_div_assoc]
  exact (le_div_iff₀' hTF_pos).mpr hd

/-- Fixed-model single-sample parameter estimation bound (`1 ≤ k`, `2 ≤ T`) under
`HasLowRankLatent`, `HasBoundedInteraction`, and `HasExcitableInterventions` (see
`mple_param_estimation` for the uniform `Real.exp (c * B)` scaling across models). -/
theorem mple_param_estimation_of_model {N T k : ℕ} (hk : 1 ≤ k) (hT : 2 ≤ T)
    {Γ : Matrix (Fin N) (Fin N) ℝ} {θStar : ModelParam N T} {B c_exc : ℝ}
    {z : Fin T → Fin N → Bool}
    (hLow : HasLowRankLatent k θStar)
    (hBound : HasBoundedInteraction Γ θStar B)
    (hExc : HasExcitableInterventions k B c_exc θStar z) :
    ∃ C_B > 0, ∀ (x0 : Fin N → Bool), ∀ δ ∈ Set.Ioo (0 : ℝ) (1 / 2),
      1 - δ ≤ finProb (trajProb Γ θStar z x0)
        {x | ∀ θHat, IsSeqMPLE Γ k B z x0 x θHat →
          starredNormSq θHat θStar ≤
            C_B * (((k : ℝ) * ((N : ℝ) + (T : ℝ)) * Real.log (T : ℝ) + Real.log (1 / δ)) /
              ((T : ℝ) * matrixFrobSq Γ))} := by
  obtain ⟨c, _, hmple⟩ := mple_param_estimation (abs_nonneg θStar.xi) hBound.2.2.2.2.1 c_exc
  exact ⟨Real.exp (c * B), Real.exp_pos _, fun x0 δ hδ ↦
    hmple hk hT Γ θStar B z x0 hLow hBound le_rfl hExc δ hδ⟩

end ParamEstimation

/-! ### 4. Asymptotic consistency in probability -/
section Consistency

/-- Sequence consistency in probability of any sequential MPLE: for fixed rank `1 ≤ k`, uniform
parameters `(B, α, c_exc)` with `0 ≤ α < 1`, dimensions `T n ≤ N n` with `T n → ∞`, and
`(N n * log(T n)) / (T n * ‖Γ n‖_F²) → 0`, the trajectory probability that every sequential MPLE
`θHat` satisfies `starredNormSq θHat (θStar n) ≤ ε` converges to `1` for every `ε > 0`. -/
theorem mple_param_estimation_consistent {k : ℕ} (hk : 1 ≤ k) {B α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (c_exc : ℝ)
    {N T : ℕ → ℕ} (hTN : ∀ n, T n ≤ N n)
    (hT_top : Filter.Tendsto T Filter.atTop Filter.atTop)
    (Γ : ∀ n, Matrix (Fin (N n)) (Fin (N n)) ℝ)
    (θStar : ∀ n, ModelParam (N n) (T n))
    (z : ∀ n, Fin (T n) → Fin (N n) → Bool)
    (x0 : ∀ n, Fin (N n) → Bool)
    (hLow : ∀ n, HasLowRankLatent k (θStar n))
    (hBound : ∀ n, HasBoundedInteraction (Γ n) (θStar n) B)
    (hxi : ∀ n, |(θStar n).xi| ≤ α)
    (hExc : ∀ n, HasExcitableInterventions k B c_exc (θStar n) (z n))
    (hRate : Filter.Tendsto
      (fun n ↦ ((N n : ℝ) * Real.log (T n : ℝ)) / ((T n : ℝ) * matrixFrobSq (Γ n)))
      Filter.atTop (nhds 0)) :
    ∀ ε > 0, Filter.Tendsto
      (fun n ↦ finProb (trajProb (Γ n) (θStar n) (z n) (x0 n))
        {x | ∀ θHat, IsSeqMPLE (Γ n) k B (z n) (x0 n) x θHat →
          starredNormSq θHat (θStar n) ≤ ε})
      Filter.atTop (nhds 1) := by
  obtain ⟨c, _, hmple⟩ := mple_param_estimation hα0 hα1 c_exc
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  intro ε hε
  rw [Metric.tendsto_nhds]
  intro η hη
  set δ : ℝ := min (η / 2) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hη) (by norm_num)
  have hδ_lt_half : δ < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  have hδ_lt_η : δ < η := (min_le_left _ _).trans_lt (half_lt_self hη)
  have hlogδ_pos : 0 < Real.log (1 / δ) :=
    Real.log_pos ((one_lt_div hδ_pos).mpr (by linarith))
  set K_δ : ℝ := Real.exp (c * B) * (2 * (k : ℝ) + Real.log (1 / δ) / (2 * Real.log 2))
  have hKδ_pos : 0 < K_δ := by positivity
  have hev_T : ∀ᶠ n in Filter.atTop, 2 ≤ T n :=
    hT_top.eventually (Filter.eventually_ge_atTop 2)
  have hev_r : ∀ᶠ n in Filter.atTop,
      dist (((N n : ℝ) * Real.log (T n : ℝ)) / ((T n : ℝ) * matrixFrobSq (Γ n))) 0 <
        ε / K_δ :=
    (Metric.tendsto_nhds.mp hRate) (ε / K_δ) (div_pos hε hKδ_pos)
  filter_upwards [hev_T, hev_r] with n hTn hrn
  have hNn_ge2 : (2 : ℝ) ≤ (N n : ℝ) := by exact_mod_cast (hTn.trans (hTN n))
  have hTN_real : (T n : ℝ) ≤ (N n : ℝ) := by exact_mod_cast hTN n
  have hTR_pos : 0 < (T n : ℝ) := by exact_mod_cast (by omega : 0 < T n)
  have hFrob_pos : 0 < matrixFrobSq (Γ n) := frobSq_pos_of_infNorm_eq_one (hBound n).2.2.1
  have hTF_pos : 0 < (T n : ℝ) * matrixFrobSq (Γ n) := mul_pos hTR_pos hFrob_pos
  have hlogT_ge : Real.log 2 ≤ Real.log (T n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hTn)
  set r_n : ℝ := ((N n : ℝ) * Real.log (T n : ℝ)) / ((T n : ℝ) * matrixFrobSq (Γ n))
  have hrn_nn : 0 ≤ r_n := div_nonneg (mul_nonneg (by positivity) (hlog2_pos.le.trans hlogT_ge))
    hTF_pos.le
  have hrn_lt : r_n < ε / K_δ := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hrn_nn] using hrn
  have hK_rn_le : K_δ * r_n ≤ ε := by
    have hmul := mul_lt_mul_of_pos_left hrn_lt hKδ_pos
    rw [mul_div_cancel₀ ε hKδ_pos.ne'] at hmul
    exact hmul.le
  have hbound_le_ε :
      Real.exp (c * B) *
        (((k : ℝ) * ((N n : ℝ) + (T n : ℝ)) * Real.log (T n : ℝ) + Real.log (1 / δ)) /
          ((T n : ℝ) * matrixFrobSq (Γ n))) ≤ ε := by
    have hnum1 : (k : ℝ) * ((N n : ℝ) + (T n : ℝ)) * Real.log (T n : ℝ) ≤
        2 * (k : ℝ) * ((N n : ℝ) * Real.log (T n : ℝ)) := by
      have hsum : (N n : ℝ) + (T n : ℝ) ≤ 2 * (N n : ℝ) := by linarith
      calc (k : ℝ) * ((N n : ℝ) + (T n : ℝ)) * Real.log (T n : ℝ)
          = (k : ℝ) * (((N n : ℝ) + (T n : ℝ)) * Real.log (T n : ℝ)) := by ring
        _ ≤ (k : ℝ) * ((2 * (N n : ℝ)) * Real.log (T n : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hsum (hlog2_pos.le.trans hlogT_ge)) (Nat.cast_nonneg k)
        _ = 2 * (k : ℝ) * ((N n : ℝ) * Real.log (T n : ℝ)) := by ring
    have hNlog_ge : 2 * Real.log 2 ≤ (N n : ℝ) * Real.log (T n : ℝ) :=
      mul_le_mul hNn_ge2 hlogT_ge hlog2_pos.le (by positivity)
    have hnum2 : Real.log (1 / δ) ≤
        (Real.log (1 / δ) / (2 * Real.log 2)) * ((N n : ℝ) * Real.log (T n : ℝ)) := by
      have h1 : 1 ≤ ((N n : ℝ) * Real.log (T n : ℝ)) / (2 * Real.log 2) :=
        (one_le_div (by positivity)).mpr hNlog_ge
      calc Real.log (1 / δ)
          ≤ Real.log (1 / δ) * (((N n : ℝ) * Real.log (T n : ℝ)) / (2 * Real.log 2)) :=
            le_mul_of_one_le_right hlogδ_pos.le h1
        _ = (Real.log (1 / δ) / (2 * Real.log 2)) * ((N n : ℝ) * Real.log (T n : ℝ)) := by ring
    have hfrac : (((k : ℝ) * ((N n : ℝ) + (T n : ℝ)) * Real.log (T n : ℝ) + Real.log (1 / δ)) /
          ((T n : ℝ) * matrixFrobSq (Γ n))) ≤
        (2 * (k : ℝ) + Real.log (1 / δ) / (2 * Real.log 2)) * r_n := by
      calc (((k : ℝ) * ((N n : ℝ) + (T n : ℝ)) * Real.log (T n : ℝ) + Real.log (1 / δ)) /
              ((T n : ℝ) * matrixFrobSq (Γ n)))
          ≤ ((2 * (k : ℝ) + Real.log (1 / δ) / (2 * Real.log 2)) *
              ((N n : ℝ) * Real.log (T n : ℝ))) / ((T n : ℝ) * matrixFrobSq (Γ n)) := by
            refine div_le_div_of_nonneg_right ?_ hTF_pos.le
            linarith
        _ = (2 * (k : ℝ) + Real.log (1 / δ) / (2 * Real.log 2)) * r_n := by
            dsimp only [r_n]; ring
    calc Real.exp (c * B) *
            (((k : ℝ) * ((N n : ℝ) + (T n : ℝ)) * Real.log (T n : ℝ) + Real.log (1 / δ)) /
              ((T n : ℝ) * matrixFrobSq (Γ n)))
        ≤ Real.exp (c * B) * ((2 * (k : ℝ) + Real.log (1 / δ) / (2 * Real.log 2)) * r_n) :=
          mul_le_mul_of_nonneg_left hfrac (Real.exp_pos _).le
      _ = K_δ * r_n := by dsimp only [K_δ]; ring
      _ ≤ ε := hK_rn_le
  set p_n := finProb (trajProb (Γ n) (θStar n) (z n) (x0 n))
    {x | ∀ θHat, IsSeqMPLE (Γ n) k B (z n) (x0 n) x θHat → starredNormSq θHat (θStar n) ≤ ε}
  have hp_lo : 1 - δ ≤ p_n :=
    (hmple hk hTn (Γ n) (θStar n) B (z n) (x0 n) (hLow n) (hBound n) (hxi n) (hExc n)
      δ ⟨hδ_pos, hδ_lt_half⟩).trans
      (finProb_mono (trajProb_nonneg (Γ n) (θStar n) (z n) (x0 n))
        fun x hx θHat hMPLE ↦ (hx θHat hMPLE).trans hbound_le_ε)
  have hp_hi : p_n ≤ 1 :=
    finProb_le_one (trajProb_nonneg (Γ n) (θStar n) (z n) (x0 n))
      (trajProb_sum_eq_one (Γ n) (θStar n) (z n) (x0 n)) _
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end Consistency

/-! ### 5. End-to-end Generalized Treatment Effect (`gte`) estimation rates and non-vacuity -/
section GTEEstimation

private lemma abs_meanOutcome_le_one {N T : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ)
    (θ : ModelParam N T) (x0 : Fin N → Bool) (z : Fin T → Fin N → Bool) :
    |meanOutcome Γ θ x0 z| ≤ 1 := by
  by_cases hNT : N = 0 ∨ T = 0
  · rcases hNT with rfl | rfl <;> simp [meanOutcome_def]
  · push Not at hNT
    have hNR_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hNT.1)
    have hTR_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hNT.2)
    have hNT_pos : 0 < (N : ℝ) * (T : ℝ) := mul_pos hNR_pos hTR_pos
    rw [meanOutcome_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ x : Fin T → Fin N → Bool,
            |trajProb Γ θ z x0 x *
              ((∑ t : Fin T, ∑ i : Fin N, isingSpin (x t i)) / ((N : ℝ) * (T : ℝ)))|
        ≤ ∑ x : Fin T → Fin N → Bool, trajProb Γ θ z x0 x * 1 := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (trajProb_nonneg Γ θ z x0 x)]
          refine mul_le_mul_of_nonneg_left ?_ (trajProb_nonneg Γ θ z x0 x)
          rw [abs_div, abs_of_pos hNT_pos, div_le_one hNT_pos]
          calc |∑ t : Fin T, ∑ i : Fin N, isingSpin (x t i)|
              ≤ ∑ t : Fin T, |∑ i : Fin N, isingSpin (x t i)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _t : Fin T, ∑ _i : Fin N, (1 : ℝ) :=
                Finset.sum_le_sum fun t _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum fun i _ ↦ by rw [abs_isingSpin])
            _ = (N : ℝ) * (T : ℝ) := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                ring
      _ = 1 := by simp [trajProb_sum_eq_one]

private lemma gte_sub_sq_le_sixteen {N T : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ)
    (θ θ' : ModelParam N T) (x0 : Fin N → Bool) (z1 z0 : Fin T → Fin N → Bool) :
    (gte Γ θ x0 z1 z0 - gte Γ θ' x0 z1 z0) ^ 2 ≤ 16 := by
  have h1 := abs_meanOutcome_le_one Γ θ x0 z1
  have h2 := abs_meanOutcome_le_one Γ θ x0 z0
  have h3 := abs_meanOutcome_le_one Γ θ' x0 z1
  have h4 := abs_meanOutcome_le_one Γ θ' x0 z0
  have habs : |gte Γ θ x0 z1 z0 - gte Γ θ' x0 z1 z0| ≤ 4 := by
    rw [gte_def, gte_def]
    have ht1 := abs_sub (meanOutcome Γ θ x0 z1 - meanOutcome Γ θ x0 z0)
      (meanOutcome Γ θ' x0 z1 - meanOutcome Γ θ' x0 z0)
    have ht2 := abs_sub (meanOutcome Γ θ x0 z1) (meanOutcome Γ θ x0 z0)
    have ht3 := abs_sub (meanOutcome Γ θ' x0 z1) (meanOutcome Γ θ' x0 z0)
    linarith
  have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
  rwa [sq_abs, show (4 : ℝ) ^ 2 = 16 by norm_num] at hsq

private lemma gte_sub_sq_le_unconditional_of_star_margin {N T : ℕ}
    {Γ : Matrix (Fin N) (Fin N) ℝ} {θ θStar : ModelParam N T} {α_c : ℝ}
    (hΓ_symm : Γ.IsSymm) (hΓ_diag : ∀ i, Γ i i = 0) (hΓ_inf : matrixInfNorm Γ = 1)
    (hStar : |θStar.eta| + |θStar.xi| ≤ α_c) (hα1 : α_c < 1)
    (x0 : Fin N → Bool) (z1 z0 : Fin T → Fin N → Bool) :
    (gte Γ θ x0 z1 z0 - gte Γ θStar x0 z1 z0) ^ 2 ≤
      (256 / (1 - α_c) ^ 4) * starredNormSq θ θStar := by
  have hα0 : 0 ≤ α_c := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans hStar
  set m : ℝ := (1 - α_c) / 2
  have hm_pos : 0 < m := by dsimp only [m]; linarith
  have hm_le_half : m ≤ 1 / 2 := by dsimp only [m]; linarith
  have hconst_eq : 16 / m ^ 4 = 256 / (1 - α_c) ^ 4 := by
    dsimp only [m]; field_simp [(sub_pos.mpr hα1).ne']; ring
  by_cases hsmall : starredNormSq θ θStar ≤ m ^ 2 / 2
  · have hex_sq : (θ.eta - θStar.eta) ^ 2 + (θ.xi - θStar.xi) ^ 2 ≤ m ^ 2 / 2 := by
      have hlat_nn : 0 ≤ matrixFrobSq (θ.latents - θStar.latents) / ((N : ℝ) * (T : ℝ)) :=
        div_nonneg (matrixFrobSq_nonneg _) (by positivity)
      rw [starredNormSq_def] at hsmall
      linarith [sq_nonneg (θ.beta - θStar.beta)]
    have hsum_abs_sq : (|θ.eta - θStar.eta| + |θ.xi - θStar.xi|) ^ 2 ≤ m ^ 2 := by
      have hcs : (|θ.eta - θStar.eta| + |θ.xi - θStar.xi|) ^ 2 ≤
          2 * (|θ.eta - θStar.eta| ^ 2 + |θ.xi - θStar.xi| ^ 2) := by
        nlinarith [sq_nonneg (|θ.eta - θStar.eta| - |θ.xi - θStar.xi|)]
      rw [sq_abs, sq_abs] at hcs
      linarith
    have hsum_abs : |θ.eta - θStar.eta| + |θ.xi - θStar.xi| ≤ m :=
      le_of_sq_le_sq hsum_abs_sq hm_pos.le
    have hθ_margin : |θ.eta| + |θ.xi| ≤ (1 + α_c) / 2 := by
      have he : |θ.eta| ≤ |θStar.eta| + |θ.eta - θStar.eta| := by
        simpa [add_comm] using abs_add_le θStar.eta (θ.eta - θStar.eta)
      have hx : |θ.xi| ≤ |θStar.xi| + |θ.xi - θStar.xi| := by
        simpa [add_comm] using abs_add_le θStar.xi (θ.xi - θStar.xi)
      have hmid : α_c + m = (1 + α_c) / 2 := by dsimp only [m]; ring
      linarith
    have hStar_margin : |θStar.eta| + |θStar.xi| ≤ (1 + α_c) / 2 :=
      hStar.trans (by linarith)
    have hmargin_lt : (1 + α_c) / 2 < 1 := by linarith
    have hg := gte_sub_sq_le_starredNormSq_of_margin hΓ_symm hΓ_diag hΓ_inf
      hθ_margin hStar_margin hmargin_lt x0 z1 z0
    rwa [show 1 - (1 + α_c) / 2 = m by dsimp only [m]; ring, hconst_eq] at hg
  · push Not at hsmall
    have h16 := gte_sub_sq_le_sixteen Γ θ θStar x0 z1 z0
    have hlarge : 16 ≤ (32 / m ^ 2) * starredNormSq θ θStar := by
      calc (16 : ℝ) = (32 / m ^ 2) * (m ^ 2 / 2) := by field_simp [hm_pos.ne']; ring
        _ ≤ (32 / m ^ 2) * starredNormSq θ θStar :=
            mul_le_mul_of_nonneg_left hsmall.le (by positivity)
    have h32_le : 32 / m ^ 2 ≤ 16 / m ^ 4 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hm2 : m ^ 2 ≤ 1 / 4 := by nlinarith
      nlinarith [pow_pos hm_pos 2]
    exact h16.trans (hlarge.trans (by
      rw [← hconst_eq]
      exact mul_le_mul_of_nonneg_right h32_le (starredNormSq_nonneg θ θStar)))

/-- Uniform Dobrushin-margin GTE estimation bound under explicit estimator margin (`1 ≤ k`,
`2 ≤ T`): for `0 ≤ α_c < 1` and `c_exc : ℝ`, there exists `c > 0` depending only on `(α_c, c_exc)`
such that under `HasLowRankLatent k θStar`, `HasBoundedInteraction Γ θStar B`,
`|θStar.eta| + |θStar.xi| ≤ α_c`, and `HasExcitableInterventions k B c_exc θStar z`, for every
`δ ∈ (0, 1 / 2)`, with probability at least `1 - δ`, every sequential MPLE `θHat` satisfying
`|θHat.eta| + |θHat.xi| ≤ α_c` obeys
`(gte Γ θHat x0 z1 z0 - gte Γ θStar x0 z1 z0)² ≤ exp(c B) ((k (N + T) log T + log(1 / δ)) /
(T ‖Γ‖_F²))`. -/
theorem gte_mple_estimation_of_margin {α_c : ℝ} (hα0 : 0 ≤ α_c) (hα1 : α_c < 1) (c_exc : ℝ) :
    ∃ c > 0,
      ∀ {N T k : ℕ}, 1 ≤ k → 2 ≤ T → ∀ (Γ : Matrix (Fin N) (Fin N) ℝ)
        (θStar : ModelParam N T) (B : ℝ) (z : Fin T → Fin N → Bool) (x0 : Fin N → Bool)
        (z1 z0 : Fin T → Fin N → Bool),
        HasLowRankLatent k θStar → HasBoundedInteraction Γ θStar B →
        |θStar.eta| + |θStar.xi| ≤ α_c →
        HasExcitableInterventions k B c_exc θStar z →
        ∀ δ ∈ Set.Ioo (0 : ℝ) (1 / 2),
          1 - δ ≤ finProb (trajProb Γ θStar z x0)
            {x | ∀ θHat, IsSeqMPLE Γ k B z x0 x θHat → |θHat.eta| + |θHat.xi| ≤ α_c →
              (gte Γ θHat x0 z1 z0 - gte Γ θStar x0 z1 z0) ^ 2 ≤
                Real.exp (c * B) *
                  (((k : ℝ) * ((N : ℝ) + (T : ℝ)) * Real.log (T : ℝ) + Real.log (1 / δ)) /
                    ((T : ℝ) * matrixFrobSq Γ))} := by
  obtain ⟨c₁, hc₁, hmple⟩ := mple_param_estimation hα0 hα1 c_exc
  have h1α : 0 < 1 - α_c := sub_pos.mpr hα1
  let K_m : ℝ := 16 / (1 - α_c) ^ 4
  have hKm_pos : 0 < K_m := by positivity
  let d : ℝ := max 0 (Real.log K_m)
  let c : ℝ := c₁ + d
  refine ⟨c, by linarith [le_max_left 0 (Real.log K_m)], ?_⟩
  intro N T k hk hT Γ θStar B z x0 z1 z0 hLow hBound hStar hExc δ hδ
  rcases (hasBoundedInteraction_iff Γ θStar B).mp hBound with
    ⟨hΓ_symm, hΓ_diag, hΓ_inf, hB1, _⟩
  have hxi : |θStar.xi| ≤ α_c := (le_add_of_nonneg_left (abs_nonneg θStar.eta)).trans hStar
  have hKm_exp : K_m * Real.exp (c₁ * B) ≤ Real.exp (c * B) := by
    have hlog : Real.log K_m ≤ d * B :=
      (le_max_right 0 (Real.log K_m)).trans (le_mul_of_one_le_right (le_max_left 0 _) hB1)
    have hKm_le : K_m ≤ Real.exp (d * B) := by
      rw [← Real.exp_log hKm_pos]; exact Real.exp_le_exp.mpr hlog
    exact (mul_le_mul_of_nonneg_right hKm_le (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add]; congr 1; dsimp only [c]; ring)
  refine (hmple hk hT Γ θStar B z x0 hLow hBound hxi hExc δ hδ).trans
    (finProb_mono (trajProb_nonneg Γ θStar z x0) fun x hx θHat hMPLE hHat ↦ ?_)
  have hg := gte_sub_sq_le_starredNormSq_of_margin hΓ_symm hΓ_diag hΓ_inf
    hHat hStar hα1 x0 z1 z0
  have hrate := hx θHat hMPLE
  have hFrac_nn : 0 ≤ (((k : ℝ) * ((N : ℝ) + (T : ℝ)) * Real.log (T : ℝ) + Real.log (1 / δ)) /
      ((T : ℝ) * matrixFrobSq Γ)) :=
    (starredNormSq_nonneg θHat θStar).trans hrate |> fun h ↦
      nonneg_of_mul_nonneg_right h (Real.exp_pos _)
  calc (gte Γ θHat x0 z1 z0 - gte Γ θStar x0 z1 z0) ^ 2
      ≤ K_m * starredNormSq θHat θStar := hg
    _ ≤ K_m * (Real.exp (c₁ * B) *
          (((k : ℝ) * ((N : ℝ) + (T : ℝ)) * Real.log (T : ℝ) + Real.log (1 / δ)) /
            ((T : ℝ) * matrixFrobSq Γ))) :=
        mul_le_mul_of_nonneg_left hrate hKm_pos.le
    _ = (K_m * Real.exp (c₁ * B)) *
          (((k : ℝ) * ((N : ℝ) + (T : ℝ)) * Real.log (T : ℝ) + Real.log (1 / δ)) /
            ((T : ℝ) * matrixFrobSq Γ)) := by ring
    _ ≤ Real.exp (c * B) *
          (((k : ℝ) * ((N : ℝ) + (T : ℝ)) * Real.log (T : ℝ) + Real.log (1 / δ)) /
            ((T : ℝ) * matrixFrobSq Γ)) :=
        mul_le_mul_of_nonneg_right hKm_exp hFrac_nn

/-- Uniform Dobrushin-margin GTE estimation bound for all sequential MPLEs (`1 ≤ k`, `2 ≤ T`): for
`0 ≤ α_c < 1` and `c_exc : ℝ`, there exists `c > 0` depending only on `(α_c, c_exc)` such that
under `HasLowRankLatent k θStar`, `HasBoundedInteraction Γ θStar B`, `|θStar.eta| + |θStar.xi| ≤
α_c`, and `HasExcitableInterventions k B c_exc θStar z`, for every `δ ∈ (0, 1 / 2)`, with
probability at least `1 - δ`, every sequential MPLE `θHat` (without assuming `|θHat.eta| +
|θHat.xi| < 1` a priori) satisfies `(gte Γ θHat x0 z1 z0 - gte Γ θStar x0 z1 z0)² ≤ exp(c B)
((k (N + T) log T + log(1 / δ)) / (T ‖Γ‖_F²))`. -/
theorem gte_mple_estimation {α_c : ℝ} (hα0 : 0 ≤ α_c) (hα1 : α_c < 1) (c_exc : ℝ) :
    ∃ c > 0,
      ∀ {N T k : ℕ}, 1 ≤ k → 2 ≤ T → ∀ (Γ : Matrix (Fin N) (Fin N) ℝ)
        (θStar : ModelParam N T) (B : ℝ) (z : Fin T → Fin N → Bool) (x0 : Fin N → Bool)
        (z1 z0 : Fin T → Fin N → Bool),
        HasLowRankLatent k θStar → HasBoundedInteraction Γ θStar B →
        |θStar.eta| + |θStar.xi| ≤ α_c →
        HasExcitableInterventions k B c_exc θStar z →
        ∀ δ ∈ Set.Ioo (0 : ℝ) (1 / 2),
          1 - δ ≤ finProb (trajProb Γ θStar z x0)
            {x | ∀ θHat, IsSeqMPLE Γ k B z x0 x θHat →
              (gte Γ θHat x0 z1 z0 - gte Γ θStar x0 z1 z0) ^ 2 ≤
                Real.exp (c * B) *
                  (((k : ℝ) * ((N : ℝ) + (T : ℝ)) * Real.log (T : ℝ) + Real.log (1 / δ)) /
                    ((T : ℝ) * matrixFrobSq Γ))} := by
  obtain ⟨c₁, hc₁, hmple⟩ := mple_param_estimation hα0 hα1 c_exc
  have h1α : 0 < 1 - α_c := sub_pos.mpr hα1
  let K_u : ℝ := 256 / (1 - α_c) ^ 4
  have hKu_pos : 0 < K_u := by positivity
  let d : ℝ := max 0 (Real.log K_u)
  let c : ℝ := c₁ + d
  refine ⟨c, by linarith [le_max_left 0 (Real.log K_u)], ?_⟩
  intro N T k hk hT Γ θStar B z x0 z1 z0 hLow hBound hStar hExc δ hδ
  rcases (hasBoundedInteraction_iff Γ θStar B).mp hBound with
    ⟨hΓ_symm, hΓ_diag, hΓ_inf, hB1, _⟩
  have hxi : |θStar.xi| ≤ α_c := (le_add_of_nonneg_left (abs_nonneg θStar.eta)).trans hStar
  have hKu_exp : K_u * Real.exp (c₁ * B) ≤ Real.exp (c * B) := by
    have hlog : Real.log K_u ≤ d * B :=
      (le_max_right 0 (Real.log K_u)).trans (le_mul_of_one_le_right (le_max_left 0 _) hB1)
    have hKu_le : K_u ≤ Real.exp (d * B) := by
      rw [← Real.exp_log hKu_pos]; exact Real.exp_le_exp.mpr hlog
    exact (mul_le_mul_of_nonneg_right hKu_le (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add]; congr 1; dsimp only [c]; ring)
  refine (hmple hk hT Γ θStar B z x0 hLow hBound hxi hExc δ hδ).trans
    (finProb_mono (trajProb_nonneg Γ θStar z x0) fun x hx θHat hMPLE ↦ ?_)
  have hg := gte_sub_sq_le_unconditional_of_star_margin hΓ_symm hΓ_diag hΓ_inf
    hStar hα1 x0 z1 z0 (θ := θHat)
  have hrate := hx θHat hMPLE
  have hFrac_nn : 0 ≤ (((k : ℝ) * ((N : ℝ) + (T : ℝ)) * Real.log (T : ℝ) + Real.log (1 / δ)) /
      ((T : ℝ) * matrixFrobSq Γ)) :=
    (starredNormSq_nonneg θHat θStar).trans hrate |> fun h ↦
      nonneg_of_mul_nonneg_right h (Real.exp_pos _)
  calc (gte Γ θHat x0 z1 z0 - gte Γ θStar x0 z1 z0) ^ 2
      ≤ K_u * starredNormSq θHat θStar := hg
    _ ≤ K_u * (Real.exp (c₁ * B) *
          (((k : ℝ) * ((N : ℝ) + (T : ℝ)) * Real.log (T : ℝ) + Real.log (1 / δ)) /
            ((T : ℝ) * matrixFrobSq Γ))) :=
        mul_le_mul_of_nonneg_left hrate hKu_pos.le
    _ = (K_u * Real.exp (c₁ * B)) *
          (((k : ℝ) * ((N : ℝ) + (T : ℝ)) * Real.log (T : ℝ) + Real.log (1 / δ)) /
            ((T : ℝ) * matrixFrobSq Γ)) := by ring
    _ ≤ Real.exp (c * B) *
          (((k : ℝ) * ((N : ℝ) + (T : ℝ)) * Real.log (T : ℝ) + Real.log (1 / δ)) /
            ((T : ℝ) * matrixFrobSq Γ)) :=
        mul_le_mul_of_nonneg_right hKu_exp hFrac_nn

/-- Fixed-model end-to-end GTE estimation bound (`1 ≤ k`, `2 ≤ T`) under `HasLowRankLatent`,
`HasBoundedInteraction`, `|θStar.eta| + |θStar.xi| < 1`, and `HasExcitableInterventions` (see
`gte_mple_estimation` for the uniform `Real.exp (c * B)` scaling across models). -/
theorem gte_mple_estimation_of_model {N T k : ℕ} (hk : 1 ≤ k) (hT : 2 ≤ T)
    {Γ : Matrix (Fin N) (Fin N) ℝ} {θStar : ModelParam N T} {B c_exc : ℝ}
    {z : Fin T → Fin N → Bool}
    (hLow : HasLowRankLatent k θStar)
    (hBound : HasBoundedInteraction Γ θStar B)
    (hDob : |θStar.eta| + |θStar.xi| < 1)
    (hExc : HasExcitableInterventions k B c_exc θStar z) :
    ∃ C_B > 0, ∀ (x0 : Fin N → Bool) (z1 z0 : Fin T → Fin N → Bool),
      ∀ δ ∈ Set.Ioo (0 : ℝ) (1 / 2),
        1 - δ ≤ finProb (trajProb Γ θStar z x0)
          {x | ∀ θHat, IsSeqMPLE Γ k B z x0 x θHat →
            (gte Γ θHat x0 z1 z0 - gte Γ θStar x0 z1 z0) ^ 2 ≤
              C_B * (((k : ℝ) * ((N : ℝ) + (T : ℝ)) * Real.log (T : ℝ) + Real.log (1 / δ)) /
                ((T : ℝ) * matrixFrobSq Γ))} := by
  obtain ⟨c, _, hgte⟩ :=
    gte_mple_estimation (add_nonneg (abs_nonneg θStar.eta) (abs_nonneg θStar.xi)) hDob c_exc
  exact ⟨Real.exp (c * B), Real.exp_pos _, fun x0 z1 z0 δ hδ ↦
    hgte hk hT Γ θStar B z x0 z1 z0 hLow hBound le_rfl hExc δ hδ⟩

/-- Concrete non-vacuity witness on a genuinely interacting `3 × 3` sequential Ising model
(`k = 1`, `B = 1`, `c_exc = 4`, nonzero `A*`, `β*`, `ξ*`, `η*`, and `‖Γ‖_F² > 0`): every
trajectory admits a sequential MPLE `θHat`, and both the parameter estimation bound and the GTE
estimation bound hold with probability at least `3 / 4`. -/
theorem mple_estimation_nontrivial_witness :
    ∃ (Γ : Matrix (Fin 3) (Fin 3) ℝ) (θStar : ModelParam 3 3) (z : Fin 3 → Fin 3 → Bool)
      (C_B : ℝ),
      θStar.latents ≠ 0 ∧ θStar.beta ≠ 0 ∧ θStar.xi ≠ 0 ∧ θStar.eta ≠ 0 ∧
      0 < matrixFrobSq Γ ∧ 0 < C_B ∧
      (∀ (x0 : Fin 3 → Bool) (x : Fin 3 → Fin 3 → Bool),
        ∃ θHat, IsSeqMPLE Γ 1 1 z x0 x θHat) ∧
      (∀ (x0 : Fin 3 → Bool) (z1 z0 : Fin 3 → Fin 3 → Bool),
        (3 / 4 : ℝ) ≤ finProb (trajProb Γ θStar z x0)
          {x | ∀ θHat, IsSeqMPLE Γ 1 1 z x0 x θHat →
            starredNormSq θHat θStar ≤
              C_B * (((6 : ℝ) * Real.log 3 + Real.log 4) / (3 * matrixFrobSq Γ)) ∧
            (gte Γ θHat x0 z1 z0 - gte Γ θStar x0 z1 z0) ^ 2 ≤
              C_B * (((6 : ℝ) * Real.log 3 + Real.log 4) / (3 * matrixFrobSq Γ))}) := by
  obtain ⟨Γ, θStar, z, hA, hb, hx, he, hF, hLow, hBound, hExc, _, hDob⟩ :=
    exists_nontrivial_model_witness
  obtain ⟨C₁, hC₁, hmple⟩ :=
    mple_param_estimation_of_model (by omega : 1 ≤ 1) (by omega : 2 ≤ 3) hLow hBound hExc
  let K_u : ℝ := 256 / (1 - (|θStar.eta| + |θStar.xi|)) ^ 4
  have hKu_pos : 0 < K_u := by
    have : 0 < 1 - (|θStar.eta| + |θStar.xi|) := sub_pos.mpr hDob
    positivity
  let C_B : ℝ := max C₁ (K_u * C₁)
  have hCB_pos : 0 < C_B := lt_max_of_lt_left hC₁
  refine ⟨Γ, θStar, z, C_B, hA, hb, hx, he, hF, hCB_pos,
    fun x0 x ↦ exists_isSeqMPLE Γ zero_le_one z x0 x, fun x0 z1 z0 ↦ ?_⟩
  have hδ4 : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hp1 := hmple x0 (1 / 4) hδ4
  set q : ℝ := ((6 : ℝ) * Real.log 3 + Real.log 4) / (3 * matrixFrobSq Γ)
  have hq_eq : (((1 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) + ((3 : ℕ) : ℝ)) * Real.log ((3 : ℕ) : ℝ) +
      Real.log (1 / (1 / 4 : ℝ))) / (((3 : ℕ) : ℝ) * matrixFrobSq Γ) = q := by
    dsimp only [q]; push_cast; norm_num
  have hq_nn : 0 ≤ q := by
    dsimp only [q]
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    positivity
  refine (by linarith : (3 / 4 : ℝ) ≤ 1 - 1 / 4).trans (hp1.trans
    (finProb_mono (trajProb_nonneg Γ θStar z x0) fun x hx_ev θHat hMPLE ↦ ?_))
  have hstar_le : starredNormSq θHat θStar ≤ C₁ * q := by
    have h0 := hx_ev θHat hMPLE
    rwa [hq_eq] at h0
  refine ⟨hstar_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hq_nn), ?_⟩
  rcases (hasBoundedInteraction_iff Γ θStar 1).mp hBound with ⟨hΓ_symm, hΓ_diag, hΓ_inf, _⟩
  have hg := gte_sub_sq_le_unconditional_of_star_margin hΓ_symm hΓ_diag hΓ_inf
    le_rfl hDob x0 z1 z0 (θ := θHat)
  calc (gte Γ θHat x0 z1 z0 - gte Γ θStar x0 z1 z0) ^ 2
      ≤ K_u * (C₁ * q) := hg.trans (mul_le_mul_of_nonneg_left hstar_le hKu_pos.le)
    _ = (K_u * C₁) * q := by ring
    _ ≤ C_B * q := mul_le_mul_of_nonneg_right (le_max_right _ _) hq_nn

end GTEEstimation

end Papers.arxiv_2607_14940
