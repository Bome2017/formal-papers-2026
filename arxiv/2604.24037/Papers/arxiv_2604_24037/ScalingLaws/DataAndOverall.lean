module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Shu, Junxiong Jia, Deyu Meng, Zongben
   Xu, "A Limit Theory of Foundation Models: A Mathematical Approach to Understanding Emergent
   Intelligence and Scaling Laws", arXiv:2604.24037 (v1), https://arxiv.org/abs/2604.24037.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.Generalization
public import Papers.arxiv_2604_24037.CoveringNumbers.MLP
public import Papers.arxiv_2604_24037.CoveringNumbers.Transformer
public import Papers.arxiv_2604_24037.ScalingLaws.GeneralizationEntropy
public import Papers.arxiv_2604_24037.ScalingLaws.OptimizationAndModel

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Architecture Data-Size Scaling and Overall Foundation Model Scaling Laws

Formalizes the concrete infinite-depth MLP and exponentially decaying Transformer data-size
scaling instantiations (Section 7.3 & Appendices C.2.3–C.2.4) and the Overall Foundation Model
Scaling Law (Section 7.4 Theorem 8) of Shu, Jia, Meng, and Xu (`arXiv:2604.24037v1`) under
standard Lean axioms.

## Main declarations

- **Concrete Architecture Data-Size Instantiations**: `pacGeneralizationBound`,
  `mlp_infinite_depth_inv_sq_covering`, `mlp_data_scaling_law`,
  `transformer_finite_depth_data_scaling_law`, `transformer_infinite_depth_inv_sq_covering`,
  and `transformer_data_scaling_law`.
- **Section 7.4 Theorem 8 (Overall Foundation Model Scaling Law)**:
  `overall_foundation_model_scaling_law`, `inv_sqrt_log_le_const_inv_qtr`,
  `isNeuralScalingLaw_overall`, `overall_scaling_law_of_gd_sqne_entropy`,
  `gpt2_overall_scaling_law`, `gpt2_overall_scaling_law_nonvacuous`, and
  `overall_scaling_law_nonvacuous`.

## Source correspondence

- Section 7.3 & Appendices C.2.3–C.2.4 (`LLMlimit.tex`,
  lines 1393–1429 and 3847–4202): `mlp_infinite_depth_inv_sq_covering`, `mlp_data_scaling_law`,
  `transformer_finite_depth_data_scaling_law`, `transformer_infinite_depth_inv_sq_covering`,
  `transformer_data_scaling_law`.
- Section 7.4 (`LLMlimit.tex`, lines 1432–1439, Theorem 8): `overall_foundation_model_scaling_law`,
  `inv_sqrt_log_le_const_inv_qtr`, `isNeuralScalingLaw_overall`,
  `overall_scaling_law_of_gd_sqne_entropy`, `gpt2_overall_scaling_law`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2604_24037

/-! ### 1. Concrete Architecture Data-Size Scaling Laws (MLP & Transformer) -/

section ArchitectureDataScaling

private lemma pow_le_inv_mul_of_lt_one {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {K : ℕ} (hK : 1 ≤ K) :
    γ ^ K ≤ 1 / ((K : ℝ) * ((1 - γ) / γ)) ∨ γ = 0 := by
  rcases eq_or_lt_of_le hγ0 with rfl | hpos
  · exact Or.inr rfl
  · left
    have hq : 0 < (1 - γ) / γ := div_pos (sub_pos.mpr hγ1) hpos
    have h1q : 1 + (1 - γ) / γ = γ⁻¹ := by field_simp; ring
    have hbern : 1 + (K : ℝ) * ((1 - γ) / γ) ≤ (γ⁻¹) ^ K :=
      h1q ▸ one_add_mul_le_pow (by linarith) K
    have hmul1 : γ ^ K * (γ⁻¹) ^ K = 1 := by rw [← mul_pow, mul_inv_cancel₀ hpos.ne', one_pow]
    have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    rw [le_div_iff₀ (mul_pos hK_pos hq)]
    have hprod := mul_le_mul_of_nonneg_left hbern (pow_nonneg hpos.le K)
    nlinarith [pow_nonneg hpos.le K]

private lemma log_add_ceil_le_inv_sq {C_tail M_in ε B₀ c C_card : ℝ} {K_ε : ℕ}
    (hCT : 0 ≤ C_tail) (hε : 0 < ε) (hεM : ε ≤ M_in) (hc : 0 ≤ c) (hKpos : (0 : ℝ) < K_ε)
    (hK_le : (K_ε : ℝ) ≤ C_tail / ε + c + 1)
    (hbi : C_card ≤ (K_ε : ℝ) * Real.exp (B₀ / ε ^ 2)) :
    C_card ≤ Real.exp ((C_tail * M_in + c * M_in ^ 2 + B₀ + 1) / ε ^ 2) := by
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have h1 : Real.log (K_ε : ℝ) ≤ C_tail / ε + c :=
    (Real.log_le_sub_one_of_pos hKpos).trans (by linarith)
  have h2 : C_tail / ε ≤ C_tail * M_in / ε ^ 2 := by
    rw [div_le_div_iff₀ hε hε2]; nlinarith [mul_le_mul_of_nonneg_left hεM hCT]
  have h3 : c ≤ c * M_in ^ 2 / ε ^ 2 := by
    have h1_le : (1 : ℝ) ≤ M_in ^ 2 / ε ^ 2 := (one_le_div hε2).mpr (pow_le_pow_left₀ hε.le hεM 2)
    simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left h1_le hc
  refine hbi.trans ((by rw [Real.exp_add, Real.exp_log hKpos] :
    (K_ε : ℝ) * Real.exp (B₀ / ε ^ 2) = Real.exp (Real.log (K_ε : ℝ) + B₀ / ε ^ 2)).symm ▸
    Real.exp_le_exp.mpr ?_)
  have h1_nn : 0 ≤ 1 / ε ^ 2 := by positivity
  rw [show (C_tail * M_in + c * M_in ^ 2 + B₀ + 1) / ε ^ 2 =
    C_tail * M_in / ε ^ 2 + c * M_in ^ 2 / ε ^ 2 + B₀ / ε ^ 2 + 1 / ε ^ 2 by ring]
  linarith

/-- Sample-independent $O(1 / \varepsilon^2)$ log-covering bound for the infinite-depth contractive
MLP union class `mlpInfiniteDepthUnionClass σ B₁ B₂` on $\varepsilon \in (0, M_{\mathrm{in}}]$. -/
theorem mlp_infinite_depth_inv_sq_covering {s n N : ℕ} (hs : 0 < s) (hN : 1 ≤ N)
    {σ : ℝ → ℝ} {L_σ : ℝ≥0} (hσ : LipschitzWith L_σ σ) (hσ0 : σ 0 = 0)
    {B₁ B₂ : ℕ → ℝ} {B_Z γ M_in : ℝ} (hBZ : 0 < B_Z) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hMin : 0 < M_in) (hB1 : ∀ k, 0 ≤ B₁ k) (hB2 : ∀ k, 0 ≤ B₂ k)
    (hcontr : ∀ k, (L_σ : ℝ) * B₁ k * B₂ k ≤ γ) :
    ∃ A_MLP : ℝ, 0 < A_MLP ∧
      ∀ (Z_sample : Fin N → BatchAct s n), (∀ j, ‖Z_sample j‖ ≤ B_Z) →
        ∀ {ε : ℝ}, 0 < ε → ε ≤ M_in →
          empiricalCoveringNumber (mlpInfiniteDepthUnionClass σ B₁ B₂) ε Z_sample ≤
            ENNReal.ofReal (Real.exp (A_MLP / ε ^ 2)) := by
  classical
  have hN_pos : 0 < N := Nat.pos_of_ne_zero (by omega)
  let C_MLP : ℝ := (2 * (B_Z * γ) ^ (2 / 3 : ℝ) / (1 - γ ^ (2 / 3 : ℝ))) ^ 3
  let L_dim : ℝ := Real.log (2 * ((n : ℝ) + 1) * ((s : ℝ) * (N : ℝ)))
  have hL_dim_nn : 0 ≤ L_dim := by
    have hmul1 : (1 : ℝ) ≤ ((n : ℝ) + 1) * ((s : ℝ) * (N : ℝ)) :=
      one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) n])
        (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hs) (Nat.one_le_cast.mpr hN))
    exact Real.log_nonneg (by linarith)
  have hC_MLP_nn : 0 ≤ C_MLP := by
    dsimp [C_MLP]
    have hden : 0 < 1 - γ ^ (2 / 3 : ℝ) := sub_pos.mpr (Real.rpow_lt_one hγ0 hγ1 (by norm_num))
    positivity
  let C_tail : ℝ := 4 * B_Z * γ / (1 - γ)
  have hCT_nn : 0 ≤ C_tail := by dsimp [C_tail]; have := sub_pos.mpr hγ1; positivity
  let A_MLP : ℝ := C_tail * M_in + M_in ^ 2 + 1536 * C_MLP * L_dim + 1
  have hA_pos : 0 < A_MLP := by
    dsimp [A_MLP, C_tail]; have h1 : 0 < 1 - γ := sub_pos.mpr hγ1; positivity
  refine ⟨A_MLP, hA_pos, fun Z_sample hZ {ε} hε hεM ↦ ?_⟩
  let K_ε : ℕ := 1 + Nat.ceil (C_tail / ε)
  have hK1 : 1 ≤ K_ε := Nat.le_add_right 1 _
  have htail_Kε : 2 * γ ^ K_ε * B_Z ≤ ε / 2 := by
    rcases eq_or_lt_of_le hγ0 with rfl | hpos_γ
    · rw [zero_pow (by omega : K_ε ≠ 0)]; linarith
    · rcases pow_le_inv_mul_of_lt_one hγ0 hγ1 hK1 with hpow | rfl
      · have hq_pos : 0 < (1 - γ) / γ := div_pos (sub_pos.mpr hγ1) hpos_γ
        have hK_ge : C_tail / ε ≤ (K_ε : ℝ) :=
          (Nat.le_ceil (C_tail / ε)).trans (by exact_mod_cast Nat.le_add_left _ 1)
        have hK_pos : (0 : ℝ) < K_ε := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
        have h1 : γ ^ K_ε ≤ ε / (4 * B_Z) := by
          refine hpow.trans ?_
          rw [div_le_div_iff₀ (mul_pos hK_pos hq_pos) (by positivity)]
          have hmul : C_tail ≤ (K_ε : ℝ) * ε := (div_le_iff₀ hε).mp hK_ge
          have heq2 : C_tail * ((1 - γ) / γ) = 4 * B_Z := by
            dsimp [C_tail]; have h1g : (1 - γ) ≠ 0 := (sub_pos.mpr hγ1).ne'
            have hg0' : γ ≠ 0 := hpos_γ.ne'; field_simp
          nlinarith [mul_le_mul_of_nonneg_right hmul hq_pos.le]
        calc 2 * γ ^ K_ε * B_Z ≤ 2 * (ε / (4 * B_Z)) * B_Z :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 zero_le_two) hBZ.le
          _ = ε / 2 := by field_simp; norm_num
      · exact absurd rfl hpos_γ.ne'
  set B_exp : ℝ := 1536 * (C_MLP / ε ^ 2) * L_dim
  have hcov_each : ∀ K : ℕ, ∃ CK : Finset (BatchAct s n → BatchAct s n),
      CK.Nonempty ∧ IsEmpiricalNet (mlpFiniteDepthClass σ B₁ B₂ K) (ε / 2) Z_sample CK ∧
      (CK.card : ℝ) ≤ Real.exp B_exp := fun K ↦ by
    obtain ⟨CK, hne, hcov, hlog⟩ := mlp_finite_depth_covering hs hN_pos hσ hσ0 hBZ.le hγ0 hγ1.le
      hB1 hB2 hcontr Z_sample hZ K (half_pos hε)
    have hpos : (0 : ℝ) < CK.card := by exact_mod_cast hne.card_pos
    have hCF := mlpFiniteComplexity_le_uniform hBZ.le hγ0 hγ1 L_σ.coe_nonneg hB1 hB2 hcontr K
    have hle : Real.log (CK.card : ℝ) ≤ B_exp :=
      hlog.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hCF (by positivity)) (by norm_num)) hL_dim_nn).trans_eq
        (by dsimp only [B_exp, C_MLP, L_dim]; ring))
    exact ⟨CK, hne, hcov, (Real.exp_log hpos).symm ▸ Real.exp_le_exp.mpr hle⟩
  choose CK hCK_ne hCK_cov hCK_card using hcov_each
  let C := (Finset.Icc 1 K_ε).biUnion CK
  obtain ⟨g₁, hg₁⟩ := hCK_ne 1
  have hCne : C.Nonempty := ⟨g₁, Finset.mem_biUnion.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hK1⟩, hg₁⟩⟩
  have hnet : IsEmpiricalNet (mlpInfiniteDepthUnionClass σ B₁ B₂) ε Z_sample C := by
    refine ⟨fun g hg ↦ ?_, fun f hf ↦ ?_⟩
    · rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hg) with ⟨K, hKm, hgK⟩
      exact Set.mem_iUnion₂.mpr ⟨K, (Finset.mem_Icc.mp hKm).1, (hCK_cov K).1 hgK⟩
    · rcases Set.mem_iUnion₂.mp hf with ⟨K, hK_ge1, hfK⟩
      by_cases hle : K ≤ K_ε
      · obtain ⟨g, hg, herr⟩ := (hCK_cov K).2 f hfK
        exact ⟨g, Finset.mem_biUnion.mpr ⟨K, Finset.mem_Icc.mpr ⟨hK_ge1, hle⟩, hg⟩,
          fun j ↦ (herr j).trans (by linarith)⟩
      · push Not at hle; obtain ⟨W, hW, rfl⟩ := hfK
        obtain ⟨g, hg, herr⟩ := (hCK_cov K_ε).2 (fun Z ↦ evalLayers (fun _ ↦ mlpLayer σ) K_ε Z W)
          ⟨W, fun k hk ↦ hW k (lt_trans hk hle), rfl⟩
        refine ⟨g, Finset.mem_biUnion.mpr ⟨K_ε, Finset.mem_Icc.mpr ⟨hK1, le_rfl⟩, hg⟩, fun j ↦ ?_⟩
        have hK_norm := (norm_mlp_evalLayers_le hσ hσ0 hγ0 hcontr W K hW (Z_sample j)).trans
          (mul_le_mul (pow_le_pow_of_le_one hγ0 hγ1.le hle.le) (hZ j) (norm_nonneg _)
            (pow_nonneg hγ0 _))
        have hKε_norm := (norm_mlp_evalLayers_le hσ hσ0 hγ0 hcontr W K_ε
          (fun k hk ↦ hW k (lt_trans hk hle)) (Z_sample j)).trans
          (mul_le_mul_of_nonneg_left (hZ j) (pow_nonneg hγ0 _))
        have hdiff : ‖evalLayers (fun _ ↦ mlpLayer σ) K (Z_sample j) W -
            evalLayers (fun _ ↦ mlpLayer σ) K_ε (Z_sample j) W‖ ≤ ε / 2 :=
          (norm_sub_le _ _).trans (by linarith)
        linarith [norm_sub_le_norm_sub_add_norm_sub
          (evalLayers (fun _ ↦ mlpLayer σ) K (Z_sample j) W)
          (evalLayers (fun _ ↦ mlpLayer σ) K_ε (Z_sample j) W) (g (Z_sample j)), herr j]
  have hKpos : (0 : ℝ) < K_ε := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hbi : (C.card : ℝ) ≤ (K_ε : ℝ) * Real.exp ((1536 * C_MLP * L_dim) / ε ^ 2) := by
    have h1 : (C.card : ℝ) ≤ ∑ K ∈ Finset.Icc 1 K_ε, ((CK K).card : ℝ) :=
      by exact_mod_cast (Finset.card_biUnion_le : C.card ≤ _)
    have hBeq : B_exp = (1536 * C_MLP * L_dim) / ε ^ 2 := by dsimp [B_exp]; ring
    calc (C.card : ℝ) ≤ ∑ _K ∈ Finset.Icc 1 K_ε, Real.exp B_exp :=
          h1.trans (Finset.sum_le_sum fun K _ ↦ hCK_card K)
      _ = (K_ε : ℝ) * Real.exp ((1536 * C_MLP * L_dim) / ε ^ 2) := by
          simp [Finset.sum_const, nsmul_eq_mul, hBeq]
  have hK_le : (K_ε : ℝ) ≤ C_tail / ε + 1 + 1 := by
    dsimp [K_ε]; push_cast; linarith [(Nat.ceil_lt_add_one (div_nonneg hCT_nn hε.le)).le]
  have hcard_exp := log_add_ceil_le_inv_sq hCT_nn hε hεM zero_le_one hKpos hK_le hbi
  rw [one_mul] at hcard_exp
  exact empiricalCoveringNumber_le_ofReal_of_isEmpiricalNet hnet hcard_exp

private lemma empiricalCoveringNumber_postcomp_le {𝒳 Y Z : Type*} [SeminormedAddCommGroup Y]
    [SeminormedAddCommGroup Z] {ℱ : Set (𝒳 → Y)} {φ : Y → Z} {L : ℝ≥0} (hL : 0 < (L : ℝ))
    (hφ : LipschitzWith L φ) {N : ℕ} (x : Fin N → 𝒳) {ε : ℝ} :
    empiricalCoveringNumber ((fun f z ↦ φ (f z)) '' ℱ) ε x ≤
      empiricalCoveringNumber ℱ (ε / (L : ℝ)) x := by
  classical
  refine le_iInf₂ fun C hC ↦ ?_
  let C' : Finset (𝒳 → Z) := C.image (fun g z ↦ φ (g z))
  have hnet : IsEmpiricalNet ((fun f z ↦ φ (f z)) '' ℱ) ε x C' := by
    refine ⟨fun g' hg ↦ ?_, by
      rintro _ ⟨f, hf, rfl⟩
      obtain ⟨g, hgC, hfg⟩ := hC.2 f hf
      refine ⟨fun z ↦ φ (g z), Finset.mem_image_of_mem _ hgC, fun i ↦ ?_⟩
      have h1 := hφ.dist_le_mul (f (x i)) (g (x i))
      rw [dist_eq_norm, dist_eq_norm] at h1
      exact h1.trans (((mul_le_mul_of_nonneg_left (hfg i) L.coe_nonneg)).trans_eq
        (mul_div_cancel₀ ε hL.ne'))⟩
    obtain ⟨g, hgC, hgeq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hg)
    subst hgeq; exact ⟨g, hC.1 (Finset.mem_coe.mpr hgC), rfl⟩
  exact (iInf₂_le C' hnet).trans (mod_cast Finset.card_image_le)

/-- Truncated-Dudley PAC generalization error bound `96 L₀ √(C_ℱ / N) (1 + max 0 (log (2 A √(N /
C_ℱ)))) + 10 G √(log (4 / δ) / N)`. -/
def pacGeneralizationBound (L₀ : ℝ≥0) (A C_ℱ G δ : ℝ) (N : ℕ) : ℝ :=
  96 * (L₀ : ℝ) * √(C_ℱ / (N : ℝ)) * (1 + max 0 (Real.log (2 * A * √((N : ℝ) / C_ℱ)))) +
    10 * G * √(Real.log (4 / δ) / (N : ℝ))

theorem pacGeneralizationBound_def (L₀ : ℝ≥0) (A C_ℱ G δ : ℝ) (N : ℕ) :
    pacGeneralizationBound L₀ A C_ℱ G δ N =
      96 * (L₀ : ℝ) * √(C_ℱ / (N : ℝ)) * (1 + max 0 (Real.log (2 * A * √((N : ℝ) / C_ℱ)))) +
        10 * G * √(Real.log (4 / δ) / (N : ℝ)) := rfl

private lemma data_scaling_law_of_inv_sq_postcomp {s n N : ℕ} {𝒴 : Type*}
    [MeasurableSpace (BatchAct s n × 𝒴)]
    (hN : 1 ≤ N) (μ : Measure (BatchAct s n × 𝒴)) [IsProbabilityMeasure μ]
    (hZ_supp : ∀ᵐ z ∂μ, ‖z.1‖ ≤ 1)
    {L_read L₀ L_g : ℝ≥0} {readout : BatchAct s n → ℝ} (hread0 : 0 < (L_read : ℝ))
    (hread : LipschitzWith L_read readout) (hread_zero : readout 0 = 0)
    {ℓ : ℝ → 𝒴 → ℝ} (hL₀ : 0 < (L₀ : ℝ))
    (hℓ_lip : ∀ y, LipschitzWith L₀ (fun yhat ↦ ℓ yhat y))
    {G : ℝ} (hG : 0 ≤ G) (hℓ_bdd : ∀ yhat y, |ℓ yhat y| ≤ G)
    (ℋ : Set (BatchAct s n → BatchAct s n))
    (hℋ_bdd : ∀ h ∈ ℋ, ∀ Z : BatchAct s n, ‖Z‖ ≤ 1 → ‖h Z‖ ≤ 1)
    (hsep : ProbabilityTheory.HasCountablePointwiseDense
      ((fun f (z : BatchAct s n × 𝒴) ↦ ℓ (f z.1) z.2) '' ((fun h Z ↦ readout (h Z)) '' ℋ)))
    (hmeas : ∀ h ∈ ℋ, Measurable (fun z : BatchAct s n × 𝒴 ↦ ℓ (readout (h z.1)) z.2))
    (f_hat : (Fin N → BatchAct s n × 𝒴) → BatchAct s n → ℝ)
    (hf_hat_mem : ∀ D, f_hat D ∈ ((fun h Z ↦ readout (h Z)) '' ℋ))
    {ε_opt : ℝ}
    (herm : ∀ D, ∀ f ∈ ((fun h Z ↦ readout (h Z)) '' ℋ),
      empiricalRisk ℓ (f_hat D) D ≤ empiricalRisk ℓ f D + ε_opt)
    {g : ℝ → ℝ} (hg : LipschitzOnWith L_g g (Ici 0)) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {A₀ : ℝ} (hA₀ : 0 < A₀)
    (hcov₀ : ∀ (Z_sample : Fin N → BatchAct s n), (∀ j, ‖Z_sample j‖ ≤ 1) →
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 2 * ((L_read : ℝ) + 1) / (L_read : ℝ) →
        empiricalCoveringNumber ℋ ε Z_sample ≤ ENNReal.ofReal (Real.exp (A₀ / ε ^ 2))) :
    let ℱ := (fun h Z ↦ readout (h Z)) '' ℋ
    ∃ C_ℱ : ℝ, 0 < C_ℱ ∧
      1 - δ ≤ (Measure.pi fun _ : Fin N ↦ μ).real
        {D : Fin N → BatchAct s n × 𝒴 | |g (excessRisk μ ℓ ℱ (f_hat D)) - g 0| ≤
          (L_g : ℝ) * (ε_opt + pacGeneralizationBound L₀ ((L_read : ℝ) + 1) C_ℱ G δ N)} := by
  intro ℱ
  have hA_pos : 0 < (L_read : ℝ) + 1 := by positivity
  let C_ℱ : ℝ := A₀ * (L_read : ℝ) ^ 2
  have hCF_pos : 0 < C_ℱ := by positivity
  obtain ⟨z₀⟩ := Measure.nonempty_of_neZero μ
  have hne : ℱ.Nonempty := ⟨f_hat (fun _ ↦ z₀), hf_hat_mem _⟩
  have hmeas' : ∀ f ∈ ℱ, Measurable (fun z : BatchAct s n × 𝒴 ↦ ℓ (f z.1) z.2) := by
    rintro _ ⟨h, hh, rfl⟩; exact hmeas h hh
  have hf_bdd : ∀ f ∈ ℱ, ∀ Z ∈ {Z : BatchAct s n | ‖Z‖ ≤ 1}, ‖f Z‖ ≤ (L_read : ℝ) + 1 := by
    rintro _ ⟨h, hh, rfl⟩ Z (hZ : ‖Z‖ ≤ 1)
    have hr := hread.dist_le_mul (h Z) 0
    rw [hread_zero, dist_zero_right, dist_zero_right] at hr
    change ‖readout (h Z)‖ ≤ (L_read : ℝ) + 1
    linarith [mul_le_mul_of_nonneg_left (hℋ_bdd h hh Z hZ) L_read.coe_nonneg]
  have hcov' : ∀ (x : Fin N → BatchAct s n), (∀ i, x i ∈ {Z : BatchAct s n | ‖Z‖ ≤ 1}) →
      ∀ {ε : ℝ}, 0 < ε →
        empiricalCoveringNumber ℱ ε x ≤ ENNReal.ofReal (Real.exp (C_ℱ / ε ^ 2)) := by
    intro x hx ε hε
    by_cases hεA : ε ≤ 2 * ((L_read : ℝ) + 1)
    · have h1 := empiricalCoveringNumber_postcomp_le (ℱ := ℋ) hread0 hread x (ε := ε)
      have h2 := hcov₀ x hx (div_pos hε hread0) (div_le_div_of_nonneg_right hεA L_read.coe_nonneg)
      have heq : Real.exp (A₀ / (ε / (L_read : ℝ)) ^ 2) = Real.exp (C_ℱ / ε ^ 2) := by
        dsimp [C_ℱ]; congr 1; field_simp
      exact (ENat.toENNReal_mono h1).trans (h2.trans_eq (by rw [heq]))
    · push Not at hεA
      obtain ⟨f₀, hf₀⟩ := hne
      have hnet : IsEmpiricalNet ℱ ε x {f₀} := by
        refine ⟨by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.mpr hf₀,
          fun f hf ↦ ⟨f₀, Finset.mem_singleton_self _, fun i ↦ ?_⟩⟩
        calc ‖f (x i) - f₀ (x i)‖ ≤ ‖f (x i)‖ + ‖f₀ (x i)‖ := norm_sub_le ..
          _ ≤ ((L_read : ℝ) + 1) + ((L_read : ℝ) + 1) :=
              add_le_add (hf_bdd f hf (x i) (hx i)) (hf_bdd f₀ hf₀ (x i) (hx i))
          _ ≤ ε := by linarith
      refine empiricalCoveringNumber_le_ofReal_of_isEmpiricalNet hnet ?_
      simp [Real.one_le_exp (div_nonneg hCF_pos.le (sq_nonneg ε))]
  refine ⟨C_ℱ, hCF_pos, ?_⟩
  rw [pacGeneralizationBound_def, ← add_assoc]
  exact data_size_scaling_law_agnostic μ hZ_supp hL₀ hℓ_lip hG hℓ_bdd hne hsep hmeas'
    hA_pos hCF_pos hf_bdd hN hcov' f_hat hf_hat_mem herm hg hδ hδ1

/-- **End-to-End Infinite-Depth MLP Data-Size Scaling Law (`LLMlimit.tex`, Section 7.3 &
Appendix C.2.3)**: composing `mlpInfiniteDepthUnionClass σ B₁ B₂` with an
$L_{\mathrm{read}}$-Lipschitz scalar readout (`readout 0 = 0`) and a $G$-bounded $L_0$-Lipschitz
loss $\ell$ yields an explicit high-probability excess-risk scaling law
`pacGeneralizationBound` over $\mathcal{D} \sim \mu^N$. -/
theorem mlp_data_scaling_law {s n N : ℕ} {𝒴 : Type*} [MeasurableSpace (BatchAct s n × 𝒴)]
    (hs : 0 < s) (hN : 1 ≤ N) (μ : Measure (BatchAct s n × 𝒴)) [IsProbabilityMeasure μ]
    (hZ_supp : ∀ᵐ z ∂μ, ‖z.1‖ ≤ 1)
    {σ : ℝ → ℝ} {L_σ L_read L₀ L_g : ℝ≥0} (hσ : LipschitzWith L_σ σ) (hσ0 : σ 0 = 0)
    {B₁ B₂ : ℕ → ℝ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hB1 : ∀ k, 0 ≤ B₁ k) (hB2 : ∀ k, 0 ≤ B₂ k)
    (hcontr : ∀ k, (L_σ : ℝ) * B₁ k * B₂ k ≤ γ)
    {readout : BatchAct s n → ℝ} (hread0 : 0 < (L_read : ℝ))
    (hread : LipschitzWith L_read readout) (hread_zero : readout 0 = 0)
    {ℓ : ℝ → 𝒴 → ℝ} (hL₀ : 0 < (L₀ : ℝ))
    (hℓ_lip : ∀ y, LipschitzWith L₀ (fun yhat ↦ ℓ yhat y))
    {G : ℝ} (hG : 0 ≤ G) (hℓ_bdd : ∀ yhat y, |ℓ yhat y| ≤ G)
    (hsep : ProbabilityTheory.HasCountablePointwiseDense
      ((fun f (z : BatchAct s n × 𝒴) ↦ ℓ (f z.1) z.2) ''
        ((fun h Z ↦ readout (h Z)) '' mlpInfiniteDepthUnionClass σ B₁ B₂)))
    (hmeas : ∀ h ∈ mlpInfiniteDepthUnionClass σ B₁ B₂,
      Measurable (fun z : BatchAct s n × 𝒴 ↦ ℓ (readout (h z.1)) z.2))
    (f_hat : (Fin N → BatchAct s n × 𝒴) → BatchAct s n → ℝ)
    (hf_hat_mem : ∀ D, f_hat D ∈
      ((fun h Z ↦ readout (h Z)) '' mlpInfiniteDepthUnionClass σ B₁ B₂))
    {ε_opt : ℝ}
    (herm : ∀ D, ∀ f ∈ ((fun h Z ↦ readout (h Z)) '' mlpInfiniteDepthUnionClass σ B₁ B₂),
      empiricalRisk ℓ (f_hat D) D ≤ empiricalRisk ℓ f D + ε_opt)
    {g : ℝ → ℝ} (hg : LipschitzOnWith L_g g (Ici 0))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    let ℱ := (fun h Z ↦ readout (h Z)) '' mlpInfiniteDepthUnionClass σ B₁ B₂
    ∃ C_ℱ : ℝ, 0 < C_ℱ ∧
      1 - δ ≤ (Measure.pi fun _ : Fin N ↦ μ).real
        {D : Fin N → BatchAct s n × 𝒴 | |g (excessRisk μ ℓ ℱ (f_hat D)) - g 0| ≤
          (L_g : ℝ) * (ε_opt + pacGeneralizationBound L₀ ((L_read : ℝ) + 1) C_ℱ G δ N)} := by
  have hMin_pos : 0 < 2 * ((L_read : ℝ) + 1) / (L_read : ℝ) := by positivity
  obtain ⟨A_MLP, hAMLP_pos, hcov_mlp⟩ := mlp_infinite_depth_inv_sq_covering (s := s) (n := n)
    (N := N) hs hN hσ hσ0 zero_lt_one hγ0 hγ1 hMin_pos hB1 hB2 hcontr
  refine data_scaling_law_of_inv_sq_postcomp hN μ hZ_supp hread0 hread hread_zero hL₀ hℓ_lip hG
    hℓ_bdd (mlpInfiniteDepthUnionClass σ B₁ B₂) (fun h hh Z hZ ↦ ?_) hsep hmeas f_hat hf_hat_mem
    herm hg hδ hδ1 hAMLP_pos hcov_mlp
  rcases Set.mem_iUnion₂.mp hh with ⟨K, _, W, hW, rfl⟩
  calc ‖evalLayers (fun _ ↦ mlpLayer σ) K Z W‖ ≤ γ ^ K * ‖Z‖ :=
        norm_mlp_evalLayers_le hσ hσ0 hγ0 hcontr W K hW Z
    _ ≤ 1 * 1 := mul_le_mul (pow_le_one₀ hγ0 hγ1.le) hZ (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- **Finite-Depth Exponentially Decaying Transformer Data-Size Scaling Law (`LLMlimit.tex`,
Section 7.3 & Appendix C.2.4)**: for finite-depth Transformers `transformerFiniteDepthClass`
with exponentially decaying $(2,1)$ weight bounds $B_{i1}, B_{i2}, B_{i3} \le C_W \rho^i$
($\rho < 1$), composing with an $L_{\mathrm{read}}$-Lipschitz scalar readout (`readout 0 = 0`)
and a $G$-bounded $L_0$-Lipschitz loss $\ell$ yields a depth-independent PAC excess-risk bound
`pacGeneralizationBound` over $\mathcal{D} \sim \mu^N$. -/
theorem transformer_finite_depth_data_scaling_law {s n k N K : ℕ} {𝒴 : Type*}
    [MeasurableSpace (BatchAct s n × 𝒴)]
    (hs : 0 < s) (hN : 1 ≤ N) (μ : Measure (BatchAct s n × 𝒴)) [IsProbabilityMeasure μ]
    (hZ_supp : ∀ᵐ z ∂μ, ‖z.1‖ ≤ 1)
    {σ : ℝ → ℝ} {L_σ L_read L₀ L_g : ℝ≥0} (hσ : LipschitzWith L_σ σ) (hσ0 : σ 0 = 0)
    (Z₀_mid : BatchAct s n → BatchAct s k) {C_W ρ : ℝ} (hCW : 0 ≤ C_W) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {B₁ B₂ B₃ : ℕ → ℝ} (hB1 : ∀ i, 0 ≤ B₁ i) (hB2 : ∀ i, 0 ≤ B₂ i) (hB3 : ∀ i, 0 ≤ B₃ i)
    (hdecay : ∀ i, B₁ i ≤ C_W * ρ ^ i ∧ B₂ i ≤ C_W * ρ ^ i ∧ B₃ i ≤ C_W * ρ ^ i)
    {readout : BatchAct s n → ℝ} (hread0 : 0 < (L_read : ℝ))
    (hread : LipschitzWith L_read readout) (hread_zero : readout 0 = 0)
    {ℓ : ℝ → 𝒴 → ℝ} (hL₀ : 0 < (L₀ : ℝ))
    (hℓ_lip : ∀ y, LipschitzWith L₀ (fun yhat ↦ ℓ yhat y))
    {G : ℝ} (hG : 0 ≤ G) (hℓ_bdd : ∀ yhat y, |ℓ yhat y| ≤ G)
    (hsep : ProbabilityTheory.HasCountablePointwiseDense
      ((fun f (z : BatchAct s n × 𝒴) ↦ ℓ (f z.1) z.2) ''
        ((fun h Z ↦ readout (h Z)) '' transformerFiniteDepthClass σ Z₀_mid B₁ B₂ B₃ K)))
    (hmeas : ∀ h ∈ transformerFiniteDepthClass σ Z₀_mid B₁ B₂ B₃ K,
      Measurable (fun z : BatchAct s n × 𝒴 ↦ ℓ (readout (h z.1)) z.2))
    (f_hat : (Fin N → BatchAct s n × 𝒴) → BatchAct s n → ℝ)
    (hf_hat_mem : ∀ D, f_hat D ∈
      ((fun h Z ↦ readout (h Z)) '' transformerFiniteDepthClass σ Z₀_mid B₁ B₂ B₃ K))
    {ε_opt : ℝ}
    (herm : ∀ D, ∀ f ∈
      ((fun h Z ↦ readout (h Z)) '' transformerFiniteDepthClass σ Z₀_mid B₁ B₂ B₃ K),
      empiricalRisk ℓ (f_hat D) D ≤ empiricalRisk ℓ f D + ε_opt)
    {g : ℝ → ℝ} (hg : LipschitzOnWith L_g g (Ici 0))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    let ℱ := (fun h Z ↦ readout (h Z)) '' transformerFiniteDepthClass σ Z₀_mid B₁ B₂ B₃ K
    ∃ C_ℱ : ℝ, 0 < C_ℱ ∧
      1 - δ ≤ (Measure.pi fun _ : Fin N ↦ μ).real
        {D : Fin N → BatchAct s n × 𝒴 | |g (excessRisk μ ℓ ℱ (f_hat D)) - g 0| ≤
          (L_g : ℝ) * (ε_opt + pacGeneralizationBound L₀ ((L_read : ℝ) + 1) C_ℱ G δ N)} := by
  have hN_pos : 0 < N := Nat.pos_of_ne_zero (by omega)
  obtain ⟨_, _, M_tr, hM_nn, hM_bd⟩ := transformer_exp_decay_complexity_bound L_σ.coe_nonneg hCW
    hρ0 hρ1 hB1 hB2 hB3 hdecay
  let L_dim : ℝ := Real.log (2 * ((max n k : ℝ) + 1) * ((s : ℝ) * (N : ℝ)))
  have hL_dim_nn : 0 ≤ L_dim := by
    have hmul1 : (1 : ℝ) ≤ ((max n k : ℝ) + 1) * ((s : ℝ) * (N : ℝ)) :=
      one_le_mul_of_one_le_of_one_le
        (le_add_of_nonneg_left (le_max_of_le_left (Nat.cast_nonneg n)))
        (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hs) (Nat.one_le_cast.mpr hN))
    exact Real.log_nonneg (by linarith)
  refine data_scaling_law_of_inv_sq_postcomp hN μ hZ_supp hread0 hread hread_zero hL₀ hℓ_lip hG
    hℓ_bdd (transformerFiniteDepthClass σ Z₀_mid B₁ B₂ B₃ K) (fun h hh Z hZ ↦ ?_) hsep hmeas
    f_hat hf_hat_mem herm hg hδ hδ1 (A₀ := 384 * M_tr * L_dim + 1) (by positivity)
    fun x hx {ε} hε _ ↦ ?_
  · obtain ⟨W, _, rfl⟩ := hh
    cases K with | zero => exact hZ | succ _ => exact norm_unitBallRowProj_le_one _
  · obtain ⟨C, hneC, hcovC, hlogC⟩ := transformer_finite_depth_covering hs hN_pos hσ hσ0 Z₀_mid
      hB1 hB2 hB3 x hx K hε
    have h1 : 384 * (transformerFiniteComplexity (L_σ : ℝ) B₁ B₂ B₃ K / ε ^ 2) * L_dim ≤
        (384 * M_tr * L_dim + 1) / ε ^ 2 := by
      have hM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (hM_bd K) (sq_nonneg ε)) (by norm_num : (0 : ℝ) ≤ 384))
        hL_dim_nn
      refine hM.trans ?_
      have hpos : 0 < ε ^ 2 := sq_pos_of_pos hε
      rw [show 384 * (M_tr / ε ^ 2) * L_dim = 384 * M_tr * L_dim / ε ^ 2 by ring]
      exact div_le_div_of_nonneg_right (by linarith) hpos.le
    have hposC : (0 : ℝ) < C.card := by exact_mod_cast hneC.card_pos
    exact empiricalCoveringNumber_le_ofReal_of_isEmpiricalNet hcovC
      ((Real.exp_log hposC).symm ▸ Real.exp_le_exp.mpr (hlogC.trans h1))

/-- Sample-independent $O(1 / \varepsilon^2)$ log-covering bound for
`transformerInfiniteDepthUnionClass σ Z₀_mid B₁ B₂ B₃` on $\varepsilon \in (0, M_{\mathrm{in}}]$. -/
theorem transformer_infinite_depth_inv_sq_covering {s n k N : ℕ} (hs : 0 < s) (hN : 1 ≤ N)
    {σ : ℝ → ℝ} {L_σ : ℝ≥0} (hσ : LipschitzWith L_σ σ) (hσ0 : σ 0 = 0)
    (Z₀_mid : BatchAct s n → BatchAct s k) {C_W ρ M_in : ℝ}
    (hCW : 0 ≤ C_W) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hMin : 0 < M_in)
    {B₁ B₂ B₃ : ℕ → ℝ} (hB1 : ∀ i, 0 ≤ B₁ i) (hB2 : ∀ i, 0 ≤ B₂ i) (hB3 : ∀ i, 0 ≤ B₃ i)
    (hdecay : ∀ i, B₁ i ≤ C_W * ρ ^ i ∧ B₂ i ≤ C_W * ρ ^ i ∧ B₃ i ≤ C_W * ρ ^ i) :
    ∃ A_tr : ℝ, 0 < A_tr ∧
      ∀ (Z_sample : Fin N → BatchAct s n), (∀ j, ‖Z_sample j‖ ≤ 1) →
        ∀ {ε : ℝ}, 0 < ε → ε ≤ M_in →
          empiricalCoveringNumber
            (transformerInfiniteDepthUnionClass σ Z₀_mid B₁ B₂ B₃) ε Z_sample ≤
            ENNReal.ofReal (Real.exp (A_tr / ε ^ 2)) := by
  classical
  have hN_pos : 0 < N := Nat.pos_of_ne_zero (by omega)
  obtain ⟨_, _, M_tr, hM_nn, hM_bd⟩ := transformer_exp_decay_complexity_bound L_σ.coe_nonneg hCW
    hρ0 hρ1 hB1 hB2 hB3 hdecay
  let L_dim : ℝ := Real.log (2 * ((max n k : ℝ) + 1) * ((s : ℝ) * (N : ℝ)))
  have hL_dim_nn : 0 ≤ L_dim := by
    have hmul1 : (1 : ℝ) ≤ ((max n k : ℝ) + 1) * ((s : ℝ) * (N : ℝ)) :=
      one_le_mul_of_one_le_of_one_le
        (le_add_of_nonneg_left (le_max_of_le_left (Nat.cast_nonneg n)))
        (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hs) (Nat.one_le_cast.mpr hN))
    exact Real.log_nonneg (by linarith)
  let C_tail : ℝ := 4 * (L_σ : ℝ) * C_W / (1 - ρ)
  have hCT_nn : 0 ≤ C_tail := by
    dsimp [C_tail]; have h1 : 0 < 1 - ρ := sub_pos.mpr hρ1; positivity
  let A_tr : ℝ := C_tail * M_in + 2 * M_in ^ 2 + 1536 * M_tr * L_dim + 1
  have hA_pos : 0 < A_tr := by dsimp [A_tr]; positivity
  refine ⟨A_tr, hA_pos, fun Z_sample hZ {ε} hε hεM ↦ ?_⟩
  let K₀ : ℕ := 1 + Nat.ceil (C_tail / ε)
  let K_ε : ℕ := K₀ + 1
  have hK0_1 : 1 ≤ K₀ := Nat.le_add_right 1 _
  have hK1 : 1 ≤ K_ε := by dsimp [K_ε]; omega
  have htail_Kε : 2 * (L_σ : ℝ) * C_W * ρ ^ (K_ε - 1) ≤ ε / 2 := by
    change 2 * (L_σ : ℝ) * C_W * ρ ^ K₀ ≤ ε / 2
    rcases pow_le_inv_mul_of_lt_one hρ0.le hρ1 hK0_1 with hpow | rfl
    · have hq_pos : 0 < (1 - ρ) / ρ := div_pos (sub_pos.mpr hρ1) hρ0
      have hK0_pos : (0 : ℝ) < K₀ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
      have hprod_le1 : (K₀ : ℝ) * ((1 - ρ) / ρ) * ρ ^ K₀ ≤ 1 :=
        (mul_le_mul_of_nonneg_left hpow (mul_nonneg hK0_pos.le hq_pos.le)).trans_eq
          (mul_one_div_cancel (mul_pos hK0_pos hq_pos).ne')
      have h1mρ_le : 1 - ρ ≤ (1 - ρ) / ρ := le_div_self (sub_pos.mpr hρ1).le hρ0 hρ1.le
      have hprod_le1' : (K₀ : ℝ) * (1 - ρ) * ρ ^ K₀ ≤ 1 :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1mρ_le hK0_pos.le)
          (pow_nonneg hρ0.le K₀)).trans hprod_le1
      have hK0_ge : C_tail / ε ≤ (K₀ : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_left _ 1)
      have h4lc : 4 * (L_σ : ℝ) * C_W ≤ (K₀ : ℝ) * (1 - ρ) * ε := by
        have hm : C_tail ≤ (K₀ : ℝ) * ε := (div_le_iff₀ hε).mp hK0_ge
        dsimp only [C_tail] at hm
        exact ((div_le_iff₀ (sub_pos.mpr hρ1)).mp hm).trans_eq (by ring)
      have h4lc_pow : 4 * (L_σ : ℝ) * C_W * ρ ^ K₀ ≤ ε := calc
        4 * (L_σ : ℝ) * C_W * ρ ^ K₀ ≤ ((K₀ : ℝ) * (1 - ρ) * ε) * ρ ^ K₀ :=
            mul_le_mul_of_nonneg_right h4lc (pow_nonneg hρ0.le K₀)
        _ = ((K₀ : ℝ) * (1 - ρ) * ρ ^ K₀) * ε := by ring
        _ ≤ 1 * ε := mul_le_mul_of_nonneg_right hprod_le1' hε.le
        _ = ε := one_mul ε
      linarith
    · exact absurd rfl hρ0.ne'
  set B_exp : ℝ := 1536 * (M_tr / ε ^ 2) * L_dim
  have hcov_each : ∀ K : ℕ, ∃ CK : Finset (BatchAct s n → BatchAct s n),
      CK.Nonempty ∧
      IsEmpiricalNet (transformerFiniteDepthClass σ Z₀_mid B₁ B₂ B₃ K) (ε / 2) Z_sample CK ∧
      (CK.card : ℝ) ≤ Real.exp B_exp := fun K ↦ by
    obtain ⟨CK, hne, hcov, hlog⟩ := transformer_finite_depth_covering hs hN_pos hσ hσ0 Z₀_mid
      hB1 hB2 hB3 Z_sample hZ K (half_pos hε)
    have hpos : (0 : ℝ) < CK.card := by exact_mod_cast hne.card_pos
    have hle : Real.log (CK.card : ℝ) ≤ B_exp :=
      hlog.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (hM_bd K) (by positivity)) (by norm_num)) hL_dim_nn).trans_eq
        (by dsimp only [B_exp, L_dim]; ring))
    exact ⟨CK, hne, hcov, (Real.exp_log hpos).symm ▸ Real.exp_le_exp.mpr hle⟩
  choose CK hCK_ne hCK_cov hCK_card using hcov_each
  let C := (Finset.Icc 1 K_ε).biUnion CK
  obtain ⟨g₁, hg₁⟩ := hCK_ne 1
  have hCne : C.Nonempty :=
    ⟨g₁, Finset.mem_biUnion.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hK1⟩, hg₁⟩⟩
  have hnet : IsEmpiricalNet
      (transformerInfiniteDepthUnionClass σ Z₀_mid B₁ B₂ B₃) ε Z_sample C := by
    refine ⟨fun g hg ↦ ?_, fun f hf ↦ ?_⟩
    · rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hg) with ⟨K, hKm, hgK⟩
      exact Set.mem_iUnion₂.mpr ⟨K, (Finset.mem_Icc.mp hKm).1, (hCK_cov K).1 hgK⟩
    · rcases Set.mem_iUnion₂.mp hf with ⟨K, hK_ge1, hfK⟩
      by_cases hle : K ≤ K_ε
      · obtain ⟨g, hg, herr⟩ := (hCK_cov K).2 f hfK
        exact ⟨g, Finset.mem_biUnion.mpr ⟨K, Finset.mem_Icc.mpr ⟨hK_ge1, hle⟩, hg⟩,
          fun j ↦ (herr j).trans (by linarith)⟩
      · push Not at hle; obtain ⟨W, hW, rfl⟩ := hfK
        obtain ⟨g, hg, herr⟩ := (hCK_cov K_ε).2
          (fun Z ↦ evalLayers (fun _ ↦ transformerLayer σ Z (Z₀_mid Z)) K_ε Z W)
          ⟨W, fun i hi ↦ hW i (lt_trans hi hle), rfl⟩
        refine ⟨g, Finset.mem_biUnion.mpr ⟨K_ε, Finset.mem_Icc.mpr ⟨hK1, le_rfl⟩, hg⟩, fun j ↦ ?_⟩
        have hdiff := norm_transformer_evalLayers_tail_le hσ hσ0 Z₀_mid hρ0 hρ1
          (fun i ↦ (hdecay i).2.2) hK1 hle.le W (fun i hi ↦ (hW i hi).2.2) (Z_sample j)
        linarith [norm_sub_le_norm_sub_add_norm_sub
          (evalLayers (fun _ ↦ transformerLayer σ (Z_sample j) (Z₀_mid (Z_sample j))) K
            (Z_sample j) W)
          (evalLayers (fun _ ↦ transformerLayer σ (Z_sample j) (Z₀_mid (Z_sample j))) K_ε
            (Z_sample j) W)
          (g (Z_sample j)), herr j]
  have hKpos : (0 : ℝ) < K_ε := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hbi : (C.card : ℝ) ≤ (K_ε : ℝ) * Real.exp ((1536 * M_tr * L_dim) / ε ^ 2) := by
    have h1 : (C.card : ℝ) ≤ ∑ K ∈ Finset.Icc 1 K_ε, ((CK K).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le : C.card ≤ _)
    have hBeq : B_exp = (1536 * M_tr * L_dim) / ε ^ 2 := by dsimp [B_exp]; ring
    calc (C.card : ℝ) ≤ ∑ _K ∈ Finset.Icc 1 K_ε, Real.exp B_exp :=
          h1.trans (Finset.sum_le_sum fun K _ ↦ hCK_card K)
      _ = (K_ε : ℝ) * Real.exp ((1536 * M_tr * L_dim) / ε ^ 2) := by
          simp [Finset.sum_const, nsmul_eq_mul, hBeq]
  have hK_le : (K_ε : ℝ) ≤ C_tail / ε + 2 + 1 := by
    dsimp [K_ε, K₀]; push_cast; linarith [(Nat.ceil_lt_add_one (div_nonneg hCT_nn hε.le)).le]
  have hcard_exp := log_add_ceil_le_inv_sq hCT_nn hε hεM zero_le_two hKpos hK_le hbi
  exact empiricalCoveringNumber_le_ofReal_of_isEmpiricalNet hnet hcard_exp

/-- **End-to-End Infinite-Depth Exponentially Decaying Transformer Data-Size Scaling Law
(`LLMlimit.tex`, Section 7.3 & Appendix C.2.4)**: composing the infinite-depth union class
`transformerInfiniteDepthUnionClass σ Z₀_mid B₁ B₂ B₃` under exponentially decaying $(2,1)$
weight bounds $B_{i1}, B_{i2}, B_{i3} \le C_W \rho^i$ ($\rho < 1$) with an
$L_{\mathrm{read}}$-Lipschitz scalar readout (`readout 0 = 0`) and a $G$-bounded $L_0$-Lipschitz
loss $\ell$ yields an explicit PAC excess-risk scaling law `pacGeneralizationBound` over
$\mathcal{D} \sim \mu^N$. -/
theorem transformer_data_scaling_law {s n k N : ℕ} {𝒴 : Type*}
    [MeasurableSpace (BatchAct s n × 𝒴)]
    (hs : 0 < s) (hN : 1 ≤ N) (μ : Measure (BatchAct s n × 𝒴)) [IsProbabilityMeasure μ]
    (hZ_supp : ∀ᵐ z ∂μ, ‖z.1‖ ≤ 1)
    {σ : ℝ → ℝ} {L_σ L_read L₀ L_g : ℝ≥0} (hσ : LipschitzWith L_σ σ) (hσ0 : σ 0 = 0)
    (Z₀_mid : BatchAct s n → BatchAct s k) {C_W ρ : ℝ} (hCW : 0 ≤ C_W) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {B₁ B₂ B₃ : ℕ → ℝ} (hB1 : ∀ i, 0 ≤ B₁ i) (hB2 : ∀ i, 0 ≤ B₂ i) (hB3 : ∀ i, 0 ≤ B₃ i)
    (hdecay : ∀ i, B₁ i ≤ C_W * ρ ^ i ∧ B₂ i ≤ C_W * ρ ^ i ∧ B₃ i ≤ C_W * ρ ^ i)
    {readout : BatchAct s n → ℝ} (hread0 : 0 < (L_read : ℝ))
    (hread : LipschitzWith L_read readout) (hread_zero : readout 0 = 0)
    {ℓ : ℝ → 𝒴 → ℝ} (hL₀ : 0 < (L₀ : ℝ))
    (hℓ_lip : ∀ y, LipschitzWith L₀ (fun yhat ↦ ℓ yhat y))
    {G : ℝ} (hG : 0 ≤ G) (hℓ_bdd : ∀ yhat y, |ℓ yhat y| ≤ G)
    (hsep : ProbabilityTheory.HasCountablePointwiseDense
      ((fun f (z : BatchAct s n × 𝒴) ↦ ℓ (f z.1) z.2) ''
        ((fun h Z ↦ readout (h Z)) '' transformerInfiniteDepthUnionClass σ Z₀_mid B₁ B₂ B₃)))
    (hmeas : ∀ h ∈ transformerInfiniteDepthUnionClass σ Z₀_mid B₁ B₂ B₃,
      Measurable (fun z : BatchAct s n × 𝒴 ↦ ℓ (readout (h z.1)) z.2))
    (f_hat : (Fin N → BatchAct s n × 𝒴) → BatchAct s n → ℝ)
    (hf_hat_mem : ∀ D, f_hat D ∈
      ((fun h Z ↦ readout (h Z)) '' transformerInfiniteDepthUnionClass σ Z₀_mid B₁ B₂ B₃))
    {ε_opt : ℝ}
    (herm : ∀ D, ∀ f ∈
      ((fun h Z ↦ readout (h Z)) '' transformerInfiniteDepthUnionClass σ Z₀_mid B₁ B₂ B₃),
      empiricalRisk ℓ (f_hat D) D ≤ empiricalRisk ℓ f D + ε_opt)
    {g : ℝ → ℝ} (hg : LipschitzOnWith L_g g (Ici 0))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    let ℱ := (fun h Z ↦ readout (h Z)) '' transformerInfiniteDepthUnionClass σ Z₀_mid B₁ B₂ B₃
    ∃ C_ℱ : ℝ, 0 < C_ℱ ∧
      1 - δ ≤ (Measure.pi fun _ : Fin N ↦ μ).real
        {D : Fin N → BatchAct s n × 𝒴 | |g (excessRisk μ ℓ ℱ (f_hat D)) - g 0| ≤
          (L_g : ℝ) * (ε_opt + pacGeneralizationBound L₀ ((L_read : ℝ) + 1) C_ℱ G δ N)} := by
  have hMin_pos : 0 < 2 * ((L_read : ℝ) + 1) / (L_read : ℝ) := by positivity
  obtain ⟨A_tr, hAtr_pos, hcov_tr⟩ := transformer_infinite_depth_inv_sq_covering hs hN hσ hσ0
    Z₀_mid hCW hρ0 hρ1 hMin_pos hB1 hB2 hB3 hdecay
  refine data_scaling_law_of_inv_sq_postcomp hN μ hZ_supp hread0 hread hread_zero hL₀ hℓ_lip hG
    hℓ_bdd (transformerInfiniteDepthUnionClass σ Z₀_mid B₁ B₂ B₃) (fun h hh Z _ ↦ ?_) hsep hmeas
    f_hat hf_hat_mem herm hg hδ hδ1 hAtr_pos hcov_tr
  rcases Set.mem_iUnion₂.mp hh with ⟨K, hK1, W, _, rfl⟩
  cases K with
  | zero => exact absurd hK1 (by decide)
  | succ _ => exact norm_unitBallRowProj_le_one _

end ArchitectureDataScaling

/-! ### 2. Section 7.4 — Overall Foundation Model Scaling Law (Theorem 8) -/

section OverallScalingLaw

private lemma bddBelow_populationRisk {𝒳 𝒴 Ŷ : Type*} [MeasurableSpace (𝒳 × 𝒴)]
    (μ : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure μ] (ℓ : Ŷ → 𝒴 → ℝ)
    (ℱ : Set (𝒳 → Ŷ)) {G : ℝ} (hℓ_bdd : ∀ yhat y, |ℓ yhat y| ≤ G)
    (hmeas : ∀ f ∈ ℱ, Measurable (fun z : 𝒳 × 𝒴 ↦ ℓ (f z.1) z.2)) :
    BddBelow (populationRisk μ ℓ '' ℱ) := by
  refine ⟨-G, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  rw [populationRisk_def]
  have hint : Integrable (fun z : 𝒳 × 𝒴 ↦ ℓ (f z.1) z.2) μ :=
    Integrable.of_bound (hmeas f hf).aestronglyMeasurable G
      (ae_of_all μ fun z ↦ (Real.norm_eq_abs _).trans_le (hℓ_bdd (f z.1) z.2))
  calc -G = ∫ _ : 𝒳 × 𝒴, -G ∂μ := by simp
    _ ≤ ∫ z : 𝒳 × 𝒴, ℓ (f z.1) z.2 ∂μ :=
        integral_mono (integrable_const (-G)) hint fun z ↦ (abs_le.mp (hℓ_bdd (f z.1) z.2)).1

/-- **Overall Foundation Model Scaling Law (`LLMlimit.tex`, Section 7.4 Theorem 8,
lines 1433–1438)**: combining the training-steps, model-size, and high-probability sample-size
bounds on a $1 - \delta$ event over $\mathcal{D} \sim \mu^N$ yields
$|\mathcal{E}_{\mathcal{D}}(N, P, K) - \mathcal{E}(\infty, \infty, \infty)| \le
C_1 \beta^K + C_2 P^{-1/2} + C_3 N^{-1/2} (\log(C_{\mathrm{dim}} N) + \sqrt{\log(4/\delta)})$
for all $N \ge 1$, $P \ge 1$, and $K \ge 0$. -/
theorem overall_foundation_model_scaling_law {𝒳 𝒴 : Type*} [MeasurableSpace (𝒳 × 𝒴)]
    (μ : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure μ] {N : ℕ}
    {ℰ : (Fin N → 𝒳 × 𝒴) → ℕ → ℕ → ℕ → ℝ} {ℰ_NP : (Fin N → 𝒳 × 𝒴) → ℕ → ℕ → ℝ}
    {ℰ_N : (Fin N → 𝒳 × 𝒴) → ℕ → ℝ} {ℰ_inf C₁ β C₂ C₃ C_dim δ : ℝ}
    (hopt : ∀ D P K, 1 ≤ P → |ℰ D N P K - ℰ_NP D N P| ≤ C₁ * β ^ K)
    (harch : ∀ D P, 1 ≤ P → |ℰ_NP D N P - ℰ_N D N| ≤ C₂ * (P : ℝ) ^ (-(1 / 2 : ℝ)))
    (hsamp : 1 - δ ≤ (Measure.pi fun _ : Fin N ↦ μ).real
      {D : Fin N → 𝒳 × 𝒴 | |ℰ_N D N - ℰ_inf| ≤
        C₃ * (N : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (C_dim * (N : ℝ)) + √(Real.log (4 / δ)))}) :
    1 - δ ≤ (Measure.pi fun _ : Fin N ↦ μ).real
      {D : Fin N → 𝒳 × 𝒴 | ∀ P K : ℕ, 1 ≤ P → |ℰ D N P K - ℰ_inf| ≤
        C₁ * β ^ K + C₂ * (P : ℝ) ^ (-(1 / 2 : ℝ)) +
          C₃ * (N : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (C_dim * (N : ℝ)) + √(Real.log (4 / δ)))} := by
  refine hsamp.trans (measureReal_mono fun D hD P K hP ↦ ?_)
  have hD' : |ℰ_N D N - ℰ_inf| ≤
      C₃ * (N : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (C_dim * (N : ℝ)) + √(Real.log (4 / δ))) := hD
  have htri := abs_sub_le_error_decomposition (ℰ D) (ℰ_NP D) (ℰ_N D) ℰ_inf N P K
  simp only [weightError_apply, archError_apply, sampleError_apply] at htri
  linarith [hopt D P K hP, harch D P hP]

/-- Explicit $O(N^{-1/4})$ upper bound absorbing logarithmic sample-size factors for all
$N \ge 1$ and $c \ge 0$: $N^{-1/2} (1 + \max(0, \log(c \sqrt{N}))) \le
(1 + 2\sqrt{c}) N^{-1/4}$. -/
theorem inv_sqrt_log_le_const_inv_qtr {c : ℝ} (hc : 0 ≤ c) {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) ^ (-(1 / 2 : ℝ)) * (1 + max 0 (Real.log (c * √(N : ℝ)))) ≤
      (1 + 2 * √c) * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_qtr_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
  have hN_qtr_nn : 0 ≤ (N : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg hN_pos.le _
  have hlog_le : max 0 (Real.log (c * √(N : ℝ))) ≤ (2 * √c) * (N : ℝ) ^ (1 / 4 : ℝ) := by
    refine max_le (by positivity) ?_
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · simp
    · let u : ℝ := √c * (N : ℝ) ^ (1 / 4 : ℝ)
      have hu_pos : 0 < u := mul_pos (Real.sqrt_pos.mpr hc_pos) (Real.rpow_pos_of_pos hN_pos _)
      have hu_sq : u ^ 2 = c * √(N : ℝ) := by
        calc u ^ 2 = (√c) ^ 2 * ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by dsimp [u]; ring
          _ = c * ((N : ℝ) ^ (1 / 4 : ℝ)) ^ (2 : ℕ) := by rw [Real.sq_sqrt hc]
          _ = c * (N : ℝ) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hN_pos.le]
              norm_num
          _ = c * √(N : ℝ) := by rw [Real.sqrt_eq_rpow]
      calc Real.log (c * √(N : ℝ)) = Real.log (u ^ 2) := by rw [hu_sq]
        _ = (2 : ℕ) * Real.log u := Real.log_pow u 2
        _ ≤ 2 * (u - 1) := by
            push_cast
            exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hu_pos) zero_le_two
        _ ≤ 2 * u := by linarith
        _ = (2 * √c) * (N : ℝ) ^ (1 / 4 : ℝ) := by dsimp [u]; ring
  have hsum : 1 + max 0 (Real.log (c * √(N : ℝ))) ≤ (1 + 2 * √c) * (N : ℝ) ^ (1 / 4 : ℝ) := by
    linarith
  have hm := mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hN_pos.le (-(1 / 2 : ℝ)))
  refine hm.trans_eq ?_
  calc (N : ℝ) ^ (-(1 / 2 : ℝ)) * ((1 + 2 * √c) * (N : ℝ) ^ (1 / 4 : ℝ))
      = (1 + 2 * √c) * ((N : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ (1 / 4 : ℝ)) := by ring
    _ = (1 + 2 * √c) * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
        rw [← Real.rpow_add hN_pos]; norm_num

/-- **Deterministic Asymptotic `IsNeuralScalingLaw` Corollary (`LLMlimit.tex`, Section 7.4)**:
when the sample-size factor decays as $O(N^{-1/4})$ (absorbing $\log N$ into $N^{1/4}$), the
model-size factor decays as $O(P^{-1/2})$, and the optimization factor decays as $O(\beta^K)$
($0 \le \beta < 1$), `ℰ` satisfies `IsNeuralScalingLaw ℰ ℰ_inf`. -/
theorem isNeuralScalingLaw_overall {ℰ : ℕ → ℕ → ℕ → ℝ} {ℰ_inf C₁ β C₂ C₃ : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hbd : ∀ N P K, |ℰ N P K - ℰ_inf| ≤
      C₃ * (N : ℝ) ^ (-(1 / 4 : ℝ)) + C₂ * (P : ℝ) ^ (-(1 / 2 : ℝ)) + C₁ * β ^ K) :
    IsNeuralScalingLaw ℰ ℰ_inf (fun N P K ↦
      C₃ * (N : ℝ) ^ (-(1 / 4 : ℝ)) + C₂ * (P : ℝ) ^ (-(1 / 2 : ℝ)) + C₁ * β ^ K) := by
  refine isNeuralScalingLaw_of_sum_rates ?_ ?_ ?_ hbd
  · simpa using (tendsto_power_scaling_zero (by norm_num : (0 : ℝ) < 1 / 4)).const_mul C₃
  · simpa using (tendsto_power_scaling_zero (by norm_num : (0 : ℝ) < 1 / 2)).const_mul C₂
  · simpa using (tendsto_exp_scaling_zero hβ0 hβ1).1.const_mul C₁

private lemma sample_rate_inv_qtr_le {N : ℕ} (hN : 1 ≤ N) {L₀ : ℝ≥0} {A C_ℱ G_ℓ δ : ℝ}
    (hA : 0 < A) (hCF : 0 < C_ℱ) (hG : 0 ≤ G_ℓ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    96 * (L₀ : ℝ) * √(C_ℱ / (N : ℝ)) * (1 + max 0 (Real.log (2 * A * √((N : ℝ) / C_ℱ)))) +
      10 * G_ℓ * √(Real.log (4 / δ) / (N : ℝ)) ≤
      (96 * (L₀ : ℝ) * √C_ℱ * (1 + 2 * √(2 * A / √C_ℱ)) +
        10 * G_ℓ * √(Real.log (4 / δ))) * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hsqrt_cov : √(C_ℱ / (N : ℝ)) = √C_ℱ * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_div hCF.le, Real.sqrt_eq_rpow (N : ℝ), div_eq_mul_inv, ← Real.rpow_neg hN_pos.le]
  have hlog_arg : 2 * A * √((N : ℝ) / C_ℱ) = (2 * A / √C_ℱ) * √(N : ℝ) := by
    rw [Real.sqrt_div hN_pos.le]; ring
  have hterm1 : 96 * (L₀ : ℝ) * √(C_ℱ / (N : ℝ)) *
      (1 + max 0 (Real.log (2 * A * √((N : ℝ) / C_ℱ)))) ≤
      96 * (L₀ : ℝ) * √C_ℱ * (1 + 2 * √(2 * A / √C_ℱ)) * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [hsqrt_cov, hlog_arg,
      show 96 * (L₀ : ℝ) * (√C_ℱ * (N : ℝ) ^ (-(1 / 2 : ℝ))) *
        (1 + max 0 (Real.log ((2 * A / √C_ℱ) * √(N : ℝ)))) =
        (96 * (L₀ : ℝ) * √C_ℱ) * ((N : ℝ) ^ (-(1 / 2 : ℝ)) *
          (1 + max 0 (Real.log ((2 * A / √C_ℱ) * √(N : ℝ))))) by ring]
    exact (mul_le_mul_of_nonneg_left
      (inv_sqrt_log_le_const_inv_qtr (by positivity) hN) (by positivity)).trans_eq (by ring)
  have hterm2 : 10 * G_ℓ * √(Real.log (4 / δ) / (N : ℝ)) ≤
      10 * G_ℓ * √(Real.log (4 / δ)) * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have hlog4 : 0 ≤ Real.log (4 / δ) := Real.log_nonneg ((one_le_div hδ).mpr (by linarith))
    rw [Real.sqrt_div hlog4, Real.sqrt_eq_rpow (N : ℝ), div_eq_mul_inv, ← Real.rpow_neg hN_pos.le]
    have hle_qtr : (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    calc 10 * G_ℓ * (√(Real.log (4 / δ)) * (N : ℝ) ^ (-(1 / 2 : ℝ)))
        ≤ 10 * G_ℓ * (√(Real.log (4 / δ)) * (N : ℝ) ^ (-(1 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hle_qtr (Real.sqrt_nonneg _)) (by positivity)
      _ = 10 * G_ℓ * √(Real.log (4 / δ)) * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by ring
  linarith

private lemma overall_beta_and_opt_bd
    {𝒳 𝒴 Ŷ H_W : Type*} [MeasurableSpace (𝒳 × 𝒴)] [NormedAddCommGroup Ŷ]
    [NormedAddCommGroup H_W] [InnerProductSpace ℝ H_W]
    (μ : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure μ]
    {ℓ : Ŷ → 𝒴 → ℝ} {L₀ L_g : ℝ≥0}
    (hℓ_lip : ∀ y, LipschitzWith L₀ (fun yhat ↦ ℓ yhat y))
    {G_ℓ : ℝ} (hℓ_bdd : ∀ yhat y, |ℓ yhat y| ≤ G_ℓ)
    {ℱ : Set (𝒳 → Ŷ)} (hmeas_ℱ : ∀ f ∈ ℱ, Measurable (fun z : 𝒳 × 𝒴 ↦ ℓ (f z.1) z.2))
    {N : ℕ} {model : ℕ → H_W → 𝒳 → Ŷ} {L_m : ℝ} (hLm : 0 ≤ L_m)
    (hmodel_lip : ∀ L w₁ w₂ x, dist (model L w₁ x) (model L w₂ x) ≤ L_m * ‖w₁ - w₂‖)
    (hmodel_mem : ∀ L w, model L w ∈ ℱ)
    {μ_sc G_sm γ_min R_W : ℝ} (hμ_sc : 0 < μ_sc) (hμG : μ_sc ≤ G_sm) (hγ_min : 0 < γ_min)
    {F_obj : (Fin N → 𝒳 × 𝒴) → ℕ → H_W → ℝ}
    {gradF : (Fin N → 𝒳 × 𝒴) → ℕ → H_W → H_W}
    {W₀ W_star : (Fin N → 𝒳 × 𝒴) → ℕ → H_W}
    {γ_gd : (Fin N → 𝒳 × 𝒴) → ℕ → ℕ → ℝ}
    (hsmooth : ∀ D L, TauCeti.HasLipschitzGrad G_sm (F_obj D L) (gradF D L))
    (hsc : ∀ D L, StrongConvexOn univ μ_sc (F_obj D L))
    (hstar : ∀ D L, gradF D L (W_star D L) = 0)
    (hinit : ∀ D L, ‖W₀ D L - W_star D L‖ ≤ R_W)
    (hγ_gd : ∀ D L k, γ_min ≤ γ_gd D L k ∧ γ_gd D L k ≤ 1 / G_sm)
    {g : ℝ → ℝ} (hg : LipschitzOnWith L_g g (Ici 0)) :
    let β : ℝ := Real.sqrt (1 - γ_min * μ_sc)
    let C₁ : ℝ := (L_g : ℝ) * (L₀ : ℝ) * L_m * R_W
    β ∈ Ico (0 : ℝ) 1 ∧ BddBelow (populationRisk μ ℓ '' ℱ) ∧
      (∀ f ∈ ℱ, Integrable (fun z : 𝒳 × 𝒴 ↦ ℓ (f z.1) z.2) μ) ∧
      ∀ D L K, |g (excessRisk μ ℓ ℱ (model L (gdIterates (gradF D L) (γ_gd D L) (W₀ D L) K))) -
        g (excessRisk μ ℓ ℱ (model L (W_star D L)))| ≤ C₁ * β ^ K := by
  intro β C₁
  have hG_sm : 0 < G_sm := hμ_sc.trans_le hμG
  have hβ_nn_lt : β ∈ Ico (0 : ℝ) 1 := by
    obtain ⟨z₀⟩ := Measure.nonempty_of_neZero μ
    have hmul : γ_min * μ_sc ≤ (1 / G_sm) * G_sm :=
      mul_le_mul ((hγ_gd (fun _ ↦ z₀) 0 0).1.trans (hγ_gd (fun _ ↦ z₀) 0 0).2)
        hμG hμ_sc.le (one_div_nonneg.mpr hG_sm.le)
    rw [one_div_mul_cancel hG_sm.ne'] at hmul
    exact ⟨Real.sqrt_nonneg _,
      (Real.sqrt_lt_sqrt (by linarith) (by linarith [mul_pos hγ_min hμ_sc])).trans_eq Real.sqrt_one⟩
  have hbdd_ℱ := bddBelow_populationRisk μ ℓ ℱ hℓ_bdd hmeas_ℱ
  have hint_ℱ : ∀ f ∈ ℱ, Integrable (fun z : 𝒳 × 𝒴 ↦ ℓ (f z.1) z.2) μ := fun f hf ↦
    Integrable.of_bound (hmeas_ℱ f hf).aestronglyMeasurable G_ℓ
      (Eventually.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using hℓ_bdd (f z.1) z.2)
  refine ⟨hβ_nn_lt, hbdd_ℱ, hint_ℱ, fun D L K ↦ ?_⟩
  have htr := (training_steps_scaling_law_excessRisk μ hℓ_lip (hmodel_mem L) hbdd_ℱ
    (fun w ↦ hint_ℱ _ (hmodel_mem L w)) hLm (hmodel_lip L) hμ_sc hμG (hsmooth D L)
    (hsc D L) (hstar D L) hγ_min (hγ_gd D L) hg (W₀ D L)).2 K
  have hcoeff : (L_g : ℝ) * (L₀ : ℝ) * L_m * ‖W₀ D L - W_star D L‖ ≤ C₁ := by
    dsimp [C₁]
    exact mul_le_mul_of_nonneg_left (hinit D L)
      (mul_nonneg (mul_nonneg L_g.coe_nonneg L₀.coe_nonneg) hLm)
  exact htr.trans (mul_le_mul_of_nonneg_right hcoeff (pow_nonneg hβ_nn_lt.1 K))

private lemma overall_combine_rates
    {𝒳 𝒴 Ŷ H_W : Type*} [MeasurableSpace (𝒳 × 𝒴)] [AddCommGroup H_W] [Module ℝ H_W]
    (μ : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure μ] (ℓ : Ŷ → 𝒴 → ℝ) (ℱ : Set (𝒳 → Ŷ))
    {N : ℕ} (hN : 1 ≤ N) {L₀ L_g : ℝ≥0} {A C_ℱ G_ℓ ε_opt δ : ℝ}
    (hA : 0 < A) (hCF : 0 < C_ℱ) (hG_ℓ : 0 ≤ G_ℓ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {model : ℕ → H_W → 𝒳 → Ŷ}
    {gradF : (Fin N → 𝒳 × 𝒴) → ℕ → H_W → H_W}
    {W₀ W_star : (Fin N → 𝒳 × 𝒴) → ℕ → H_W}
    {γ_gd : (Fin N → 𝒳 × 𝒴) → ℕ → ℕ → ℝ}
    {f_lim : (Fin N → 𝒳 × 𝒴) → 𝒳 → Ŷ} {g : ℝ → ℝ}
    {errOpt : ℕ → ℕ → ℝ} {errArch : ℕ → ℝ}
    (hopt : ∀ D L K,
      |g (excessRisk μ ℓ ℱ (model L (gdIterates (gradF D L) (γ_gd D L) (W₀ D L) K))) -
        g (excessRisk μ ℓ ℱ (model L (W_star D L)))| ≤ errOpt L K)
    (harch : ∀ D L, 1 ≤ L →
      |g (excessRisk μ ℓ ℱ (model L (W_star D L))) - g (excessRisk μ ℓ ℱ (f_lim D))| ≤
        errArch L)
    (hsamp : 1 - δ ≤ (Measure.pi fun _ : Fin N ↦ μ).real
      {D : Fin N → 𝒳 × 𝒴 | |g (excessRisk μ ℓ ℱ (f_lim D)) - g 0| ≤
        (L_g : ℝ) * (ε_opt + pacGeneralizationBound L₀ A C_ℱ G_ℓ δ N)}) :
    let C₃ : ℝ := (L_g : ℝ) * (96 * (L₀ : ℝ) * √C_ℱ *
      (1 + 2 * √(2 * A / √C_ℱ)) + 10 * G_ℓ * √(Real.log (4 / δ)))
    1 - δ ≤ (Measure.pi fun _ : Fin N ↦ μ).real
      {D : Fin N → 𝒳 × 𝒴 | ∀ L K : ℕ, 1 ≤ L →
        |g (excessRisk μ ℓ ℱ (model L (gdIterates (gradF D L) (γ_gd D L) (W₀ D L) K))) - g 0| ≤
          errOpt L K + errArch L +
            ((L_g : ℝ) * pacGeneralizationBound L₀ A C_ℱ G_ℓ δ N + (L_g : ℝ) * ε_opt) ∧
        |g (excessRisk μ ℓ ℱ (model L (gdIterates (gradF D L) (γ_gd D L) (W₀ D L) K))) - g 0| ≤
          errOpt L K + errArch L + (C₃ * (N : ℝ) ^ (-(1 / 4 : ℝ)) + (L_g : ℝ) * ε_opt)} := by
  intro C₃
  have hrate := mul_le_mul_of_nonneg_left
    (sample_rate_inv_qtr_le hN (L₀ := L₀) hA hCF hG_ℓ hδ hδ1) L_g.coe_nonneg
  refine hsamp.trans (measureReal_mono fun D hD L K hL ↦ ?_)
  rw [Set.mem_ofPred_eq, pacGeneralizationBound_def] at hD
  rw [pacGeneralizationBound_def]
  have h12 := abs_sub_le
    (g (excessRisk μ ℓ ℱ (model L (gdIterates (gradF D L) (γ_gd D L) (W₀ D L) K))))
    (g (excessRisk μ ℓ ℱ (model L (W_star D L)))) (g (excessRisk μ ℓ ℱ (f_lim D)))
  have h23 := abs_sub_le
    (g (excessRisk μ ℓ ℱ (model L (gdIterates (gradF D L) (γ_gd D L) (W₀ D L) K))))
    (g (excessRisk μ ℓ ℱ (f_lim D))) (g 0)
  have h1 := hopt D L K; have h2 := harch D L hL
  refine ⟨by linarith, by dsimp [C₃] at hrate ⊢; linarith⟩

/-- **End-to-End Theorem 8 (`LLMlimit.tex`, Section 7.4, lines 1433–1438)** directly combining:
1. Smooth $\mu$-strongly convex GD optimization (`training_steps_scaling_law_excessRisk`) giving
   weight error $C_1 \beta^K$ ($\beta = \sqrt{1 - \gamma_{\min} \mu_{\mathrm{sc}}} < 1$);
2. Countable-block $\gamma_{\mathrm{sqne}}$-SQNE + metric subregularity
   (`model_size_scaling_law_countable`) + $L_{\mathrm{read}}$-Lipschitz readout giving model-size
   error $C_2 P^{-1/2}$ ($P = L d_{\mathrm{param}}$);
3. Inverse-square empirical covering entropy `C_ℱ / ε^2` + ERM (`data_size_scaling_law_agnostic`)
   giving the sample-size error $O(N^{-1/2}(\log N + \sqrt{\log(4/\delta)})) \le O(N^{-1/4})$. -/
theorem overall_scaling_law_of_gd_sqne_entropy
    {𝒳 𝒴 Ŷ E H_W : Type*} [MeasurableSpace (𝒳 × 𝒴)] [NormedAddCommGroup Ŷ]
    [NormedAddCommGroup E] [NormedAddCommGroup H_W] [InnerProductSpace ℝ H_W]
    (μ : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure μ]
    {Ω_X : Set 𝒳} (hΩ_X : ∀ᵐ z ∂μ, z.1 ∈ Ω_X)
    {ℓ : Ŷ → 𝒴 → ℝ} {L₀ L_read L_g : ℝ≥0} (hL₀ : 0 < (L₀ : ℝ))
    (hℓ_lip : ∀ y, LipschitzWith L₀ (fun yhat ↦ ℓ yhat y))
    {G_ℓ : ℝ} (hG_ℓ : 0 ≤ G_ℓ) (hℓ_bdd : ∀ yhat y, |ℓ yhat y| ≤ G_ℓ)
    {ℱ : Set (𝒳 → Ŷ)} (hne : ℱ.Nonempty)
    (hsep : ProbabilityTheory.HasCountablePointwiseDense
      ((fun f (z : 𝒳 × 𝒴) ↦ ℓ (f z.1) z.2) '' ℱ))
    (hmeas_ℱ : ∀ f ∈ ℱ, Measurable (fun z : 𝒳 × 𝒴 ↦ ℓ (f z.1) z.2))
    {A C_ℱ : ℝ} (hA : 0 < A) (hCF : 0 < C_ℱ) (hf_bdd : ∀ f ∈ ℱ, ∀ x ∈ Ω_X, ‖f x‖ ≤ A)
    {N d_param : ℕ} (hN : 1 ≤ N) (hd : 1 ≤ d_param)
    (hcov : ∀ (x : Fin N → 𝒳), (∀ i, x i ∈ Ω_X) → ∀ {ε : ℝ}, 0 < ε →
      empiricalCoveringNumber ℱ ε x ≤ ENNReal.ofReal (Real.exp (C_ℱ / ε ^ 2)))
    {D_dom : (Fin N → 𝒳 × 𝒴) → 𝒳 → Set E} {f₀ : 𝒳 → E} (hf₀ : ∀ D x, f₀ x ∈ D_dom D x)
    {readout : E → Ŷ} (hread : LipschitzWith L_read readout)
    {T_seq : (Fin N → 𝒳 × 𝒴) → ℕ → E → E}
    {f_star : (Fin N → 𝒳 × 𝒴) → 𝒳 → E}
    {γ_sqne C_err B₀ : ℝ} (hγ_sqne : 0 < γ_sqne) (hC_err : 0 < C_err)
    (hf_star : ∀ D x, f_star D x ∈ D_dom D x)
    (hbdd₀ : ∀ D x, ‖f₀ x - f_star D x‖ ≤ B₀)
    (hmaps : ∀ D k x, MapsTo (T_seq D k) (D_dom D x) (D_dom D x))
    (hsqne : ∀ D k x, IsStronglyQuasiNonexpansiveOn γ_sqne (D_dom D x) (T_seq D k))
    (hfix : ∀ D k x, T_seq D k (f_star D x) = f_star D x)
    (herr : ∀ D k x, ∀ Z ∈ D_dom D x, ‖Z - f_star D x‖ ≤ C_err * ‖Z - T_seq D k Z‖)
    (hf_inf_mem : ∀ D, (fun x ↦ readout (f_star D x)) ∈ ℱ)
    {ε_opt : ℝ}
    (herm : ∀ D, ∀ f ∈ ℱ,
      empiricalRisk ℓ (fun x ↦ readout (f_star D x)) D ≤ empiricalRisk ℓ f D + ε_opt)
    {model : ℕ → H_W → 𝒳 → Ŷ} {L_m : ℝ} (hLm : 0 ≤ L_m)
    (hmodel_lip : ∀ L w₁ w₂ x, dist (model L w₁ x) (model L w₂ x) ≤ L_m * ‖w₁ - w₂‖)
    (hmodel_mem : ∀ L w, model L w ∈ ℱ)
    {μ_sc G_sm γ_min R_W : ℝ} (hμ_sc : 0 < μ_sc) (hμG : μ_sc ≤ G_sm) (hγ_min : 0 < γ_min)
    {F_obj : (Fin N → 𝒳 × 𝒴) → ℕ → H_W → ℝ}
    {gradF : (Fin N → 𝒳 × 𝒴) → ℕ → H_W → H_W}
    {W₀ W_star : (Fin N → 𝒳 × 𝒴) → ℕ → H_W}
    {γ_gd : (Fin N → 𝒳 × 𝒴) → ℕ → ℕ → ℝ}
    (hsmooth : ∀ D L, TauCeti.HasLipschitzGrad G_sm (F_obj D L) (gradF D L))
    (hsc : ∀ D L, StrongConvexOn univ μ_sc (F_obj D L))
    (hstar : ∀ D L, gradF D L (W_star D L) = 0)
    (hinit : ∀ D L, ‖W₀ D L - W_star D L‖ ≤ R_W)
    (hγ_gd : ∀ D L k, γ_min ≤ γ_gd D L k ∧ γ_gd D L k ≤ 1 / G_sm)
    (hmatch : ∀ D L x,
      model L (W_star D L) x = readout (archIterate (T_seq D) L (f₀ x)))
    {g : ℝ → ℝ} (hg : LipschitzOnWith L_g g (Ici 0))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    let β : ℝ := Real.sqrt (1 - γ_min * μ_sc)
    let C₁ : ℝ := (L_g : ℝ) * (L₀ : ℝ) * L_m * R_W
    let C₂ : ℝ := (L_g : ℝ) * (L₀ : ℝ) * (L_read : ℝ) * C_err * B₀ *
      Real.sqrt (d_param : ℝ) / Real.sqrt γ_sqne
    let C₃ : ℝ := (L_g : ℝ) * (96 * (L₀ : ℝ) * √C_ℱ *
      (1 + 2 * √(2 * A / √C_ℱ)) + 10 * G_ℓ * √(Real.log (4 / δ)))
    β ∈ Ico (0 : ℝ) 1 ∧
      1 - δ ≤ (Measure.pi fun _ : Fin N ↦ μ).real
        {D : Fin N → 𝒳 × 𝒴 | ∀ L K : ℕ, 1 ≤ L →
          |g (excessRisk μ ℓ ℱ (model L (gdIterates (gradF D L) (γ_gd D L) (W₀ D L) K))) -
            g 0| ≤
            C₁ * β ^ K +
            C₂ * (totalParamCount (fun _ ↦ d_param) L : ℝ) ^ (-(1 / 2 : ℝ)) +
            ((L_g : ℝ) * (96 * (L₀ : ℝ) * √(C_ℱ / (N : ℝ)) *
              (1 + max 0 (Real.log (2 * A * √((N : ℝ) / C_ℱ)))) +
              10 * G_ℓ * √(Real.log (4 / δ) / (N : ℝ))) + (L_g : ℝ) * ε_opt) ∧
          |g (excessRisk μ ℓ ℱ (model L (gdIterates (gradF D L) (γ_gd D L) (W₀ D L) K))) -
            g 0| ≤
            C₁ * β ^ K +
            C₂ * (totalParamCount (fun _ ↦ d_param) L : ℝ) ^ (-(1 / 2 : ℝ)) +
            (C₃ * (N : ℝ) ^ (-(1 / 4 : ℝ)) + (L_g : ℝ) * ε_opt)} := by
  intro β C₁ C₂ C₃
  obtain ⟨hβ_nn_lt, hbdd_ℱ, hint_ℱ, hopt_bd⟩ := overall_beta_and_opt_bd μ hℓ_lip hℓ_bdd
    hmeas_ℱ hLm hmodel_lip hmodel_mem hμ_sc hμG hγ_min hsmooth hsc hstar hinit hγ_gd hg
  have harch_bd : ∀ D L, 1 ≤ L →
      |g (excessRisk μ ℓ ℱ (model L (W_star D L))) -
        g (excessRisk μ ℓ ℱ (fun x ↦ readout (f_star D x)))| ≤
      C₂ * (totalParamCount (fun _ ↦ d_param) L : ℝ) ^ (-(1 / 2 : ℝ)) := fun D L hL ↦ by
    have hpt : ∀ x : 𝒳, ‖model L (W_star D L) x - readout (f_star D x)‖ ≤
        (L_read : ℝ) * (C_err * B₀ / Real.sqrt (γ_sqne * (L : ℝ))) := fun x ↦ by
      rw [hmatch D L x]
      have hr := hread.dist_le_mul (archIterate (T_seq D) L (f₀ x)) (f_star D x)
      rw [dist_eq_norm, dist_eq_norm] at hr
      have hcnt := (model_size_scaling_law_countable hγ_sqne hC_err (fun k ↦ hmaps D k x)
        (fun k ↦ hsqne D k x) (hf₀ D x) (hf_star D x) (fun k ↦ hfix D k x)
        (fun k Z hZ ↦ herr D k x Z hZ)
        (R := fun _ ↦ 0) (R_inf := 0) (L₀ := 0) (L_g := 0)
        (LipschitzOnWith.of_dist_le_mul fun _ _ _ _ ↦ by simp) (fun _ _ ↦ le_rfl)
        (g := fun _ ↦ 0) (LipschitzOnWith.of_dist_le_mul fun _ _ _ _ ↦ by simp) hd hL).2.1
      have hleB := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hbdd₀ D x) hC_err.le) (Real.sqrt_nonneg (γ_sqne * (L : ℝ)))
      exact hr.trans (mul_le_mul_of_nonneg_left (hcnt.trans hleB) L_read.coe_nonneg)
    have hpop : |populationRisk μ ℓ (model L (W_star D L)) -
        populationRisk μ ℓ (fun x ↦ readout (f_star D x))| ≤
        (L₀ : ℝ) * ((L_read : ℝ) * (C_err * B₀ / Real.sqrt (γ_sqne * (L : ℝ)))) := by
      have hint₁ := hint_ℱ _ (hmodel_mem L (W_star D L))
      have hint₂ := hint_ℱ _ (hf_inf_mem D)
      rw [populationRisk_def, populationRisk_def, ← integral_sub hint₁ hint₂]
      have hpt_z : ∀ z : 𝒳 × 𝒴,
          |ℓ (model L (W_star D L) z.1) z.2 - ℓ (readout (f_star D z.1)) z.2| ≤
            (L₀ : ℝ) * ((L_read : ℝ) * (C_err * B₀ / Real.sqrt (γ_sqne * (L : ℝ)))) := fun z ↦ by
        have h1 := (hℓ_lip z.2).dist_le_mul (model L (W_star D L) z.1) (readout (f_star D z.1))
        rw [Real.dist_eq, dist_eq_norm] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (hpt z.1) L₀.coe_nonneg)
      have hni := norm_integral_le_integral_norm (μ := μ)
        (fun z : 𝒳 × 𝒴 ↦ ℓ (model L (W_star D L) z.1) z.2 - ℓ (readout (f_star D z.1)) z.2)
      simp only [Real.norm_eq_abs] at hni
      exact hni.trans ((integral_mono (hint₁.sub hint₂).abs
        (integrable_const _) hpt_z).trans_eq (by simp))
    have hglip := hg.dist_le_mul _ (mem_Ici.mpr (excessRisk_nonneg (hmodel_mem L (W_star D L))
      hbdd_ℱ)) _ (mem_Ici.mpr (excessRisk_nonneg (hf_inf_mem D) hbdd_ℱ))
    rw [Real.dist_eq, Real.dist_eq, excessRisk_sub_excessRisk] at hglip
    have hparam : (Real.sqrt (L : ℝ))⁻¹ =
        Real.sqrt (d_param : ℝ) * (totalParamCount (fun _ ↦ d_param) L : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [totalParamCount_const]
      have hd_pos : (0 : ℝ) < d_param := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
      have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
      have hP_pos : (0 : ℝ) < ((L * d_param : ℕ) : ℝ) := by positivity
      rw [Real.rpow_neg hP_pos.le, ← Real.sqrt_eq_rpow, Nat.cast_mul, Real.sqrt_mul hL_pos.le]
      field_simp [(Real.sqrt_pos.mpr hd_pos).ne', (Real.sqrt_pos.mpr hL_pos).ne']
    have hsplit : C_err * B₀ / Real.sqrt (γ_sqne * (L : ℝ)) =
        (C_err * B₀ / Real.sqrt γ_sqne) * (Real.sqrt (L : ℝ))⁻¹ := by
      rw [Real.sqrt_mul hγ_sqne.le, div_mul_eq_div_div, div_eq_mul_inv]
    calc |g (excessRisk μ ℓ ℱ (model L (W_star D L))) -
          g (excessRisk μ ℓ ℱ (fun x ↦ readout (f_star D x)))|
        ≤ (L_g : ℝ) * |populationRisk μ ℓ (model L (W_star D L)) -
            populationRisk μ ℓ (fun x ↦ readout (f_star D x))| := hglip
      _ ≤ (L_g : ℝ) * ((L₀ : ℝ) * ((L_read : ℝ) * (C_err * B₀ / Real.sqrt (γ_sqne * (L : ℝ))))) :=
          mul_le_mul_of_nonneg_left hpop L_g.coe_nonneg
      _ = C₂ * (totalParamCount (fun _ ↦ d_param) L : ℝ) ^ (-(1 / 2 : ℝ)) := by
          dsimp [C₂]; rw [hsplit, hparam]; ring
  have hsamp := data_size_scaling_law_agnostic μ hΩ_X hL₀ hℓ_lip hG_ℓ hℓ_bdd hne hsep hmeas_ℱ
    hA hCF hf_bdd hN hcov (fun D x ↦ readout (f_star D x)) hf_inf_mem herm hg hδ hδ1
  have hcomb := overall_combine_rates μ ℓ ℱ hN hA hCF hG_ℓ hδ hδ1 hopt_bd harch_bd
    (by simpa only [pacGeneralizationBound_def, add_assoc] using hsamp)
  exact ⟨hβ_nn_lt, by simpa only [pacGeneralizationBound_def, add_assoc] using hcomb⟩

/-- **Concrete GPT-2 Theorem 8 Instantiation (`LLMlimit.tex`, Section 7.4)**: instantiates
`overall_scaling_law_of_gd_sqne_entropy` on Pre-LayerNorm `gpt2Arch` models
(`TokenMatrix s d → TokenMatrix s d_out`) with per-input invariant slices `D_dom D x`, combining
GD optimization, `preLNTransformerBlock` SQNE architecture scaling, and empirical covering-number
generalization bounds (exposing both the $N^{-1/2} \log N$ and $N^{-1/4}$ rates). -/
theorem gpt2_overall_scaling_law
    {𝒳 𝒴 H_W : Type*} [MeasurableSpace (𝒳 × 𝒴)]
    [NormedAddCommGroup H_W] [InnerProductSpace ℝ H_W]
    {s d K_head d_K d_V d_ff d_out N d_param : ℕ} (hN : 1 ≤ N) (hd : 1 ≤ d_param)
    (μ : Measure (𝒳 × 𝒴)) [IsProbabilityMeasure μ]
    {Ω_X : Set 𝒳} (hΩ_X : ∀ᵐ z ∂μ, z.1 ∈ Ω_X)
    {ℓ : TokenMatrix s d_out → 𝒴 → ℝ} {L₀ K_pred L_g : ℝ≥0} (hL₀ : 0 < (L₀ : ℝ))
    (hℓ_lip : ∀ y, LipschitzWith L₀ (fun yhat ↦ ℓ yhat y))
    {G_ℓ : ℝ} (hG_ℓ : 0 ≤ G_ℓ) (hℓ_bdd : ∀ yhat y, |ℓ yhat y| ≤ G_ℓ)
    {ℱ : Set (𝒳 → TokenMatrix s d_out)} (hne : ℱ.Nonempty)
    (hsep : ProbabilityTheory.HasCountablePointwiseDense
      ((fun f (z : 𝒳 × 𝒴) ↦ ℓ (f z.1) z.2) '' ℱ))
    (hmeas_ℱ : ∀ f ∈ ℱ, Measurable (fun z : 𝒳 × 𝒴 ↦ ℓ (f z.1) z.2))
    {A C_ℱ : ℝ} (hA : 0 < A) (hCF : 0 < C_ℱ) (hf_bdd : ∀ f ∈ ℱ, ∀ x ∈ Ω_X, ‖f x‖ ≤ A)
    (hcov : ∀ (x : Fin N → 𝒳), (∀ i, x i ∈ Ω_X) → ∀ {ε : ℝ}, 0 < ε →
      empiricalCoveringNumber ℱ ε x ≤ ENNReal.ofReal (Real.exp (C_ℱ / ε ^ 2)))
    {D_dom : (Fin N → 𝒳 × 𝒴) → 𝒳 → Set (TokenMatrix s d)}
    {f₀ : 𝒳 → TokenMatrix s d} (hf₀ : ∀ D x, f₀ x ∈ D_dom D x)
    {layers : (Fin N → 𝒳 × 𝒴) → ℕ → TransformerWeights d K_head d_K d_V d_ff}
    {W_pred : (Fin N → 𝒳 × 𝒴) → Matrix (Fin d_out) (Fin d) ℝ}
    (hpred : ∀ D, LipschitzWith K_pred (linearBlock (W_pred D)))
    {f_star : (Fin N → 𝒳 × 𝒴) → 𝒳 → TokenMatrix s d}
    {γ_sqne C_err B₀ : ℝ} (hγ_sqne : 0 < γ_sqne) (hC_err : 0 < C_err)
    (hf_star : ∀ D x, f_star D x ∈ D_dom D x)
    (hbdd₀ : ∀ D x, ‖f₀ x - f_star D x‖ ≤ B₀)
    (hmaps : ∀ D i x, MapsTo (preLNTransformerBlock (N := s) (layers D i))
      (D_dom D x) (D_dom D x))
    (hsqne : ∀ D i x, IsStronglyQuasiNonexpansiveOn γ_sqne (D_dom D x)
      (preLNTransformerBlock (N := s) (layers D i)))
    (hfix : ∀ D i x, preLNTransformerBlock (N := s) (layers D i) (f_star D x) = f_star D x)
    (herr : ∀ D i x, ∀ Z ∈ D_dom D x,
      ‖Z - f_star D x‖ ≤ C_err * ‖Z - preLNTransformerBlock (N := s) (layers D i) Z‖)
    (hf_inf_mem : ∀ D, (fun x ↦ rowLinear (W_pred D) (f_star D x)) ∈ ℱ)
    {ε_opt : ℝ}
    (herm : ∀ D, ∀ f ∈ ℱ,
      empiricalRisk ℓ (fun x ↦ rowLinear (W_pred D) (f_star D x)) D ≤ empiricalRisk ℓ f D + ε_opt)
    {model : ℕ → H_W → 𝒳 → TokenMatrix s d_out} {L_m : ℝ} (hLm : 0 ≤ L_m)
    (hmodel_lip : ∀ L w₁ w₂ x, dist (model L w₁ x) (model L w₂ x) ≤ L_m * ‖w₁ - w₂‖)
    (hmodel_mem : ∀ L w, model L w ∈ ℱ)
    {μ_sc G_sm γ_min R_W : ℝ} (hμ_sc : 0 < μ_sc) (hμG : μ_sc ≤ G_sm) (hγ_min : 0 < γ_min)
    {F_obj : (Fin N → 𝒳 × 𝒴) → ℕ → H_W → ℝ}
    {gradF : (Fin N → 𝒳 × 𝒴) → ℕ → H_W → H_W}
    {W₀ W_star : (Fin N → 𝒳 × 𝒴) → ℕ → H_W}
    {γ_gd : (Fin N → 𝒳 × 𝒴) → ℕ → ℕ → ℝ}
    (hsmooth : ∀ D L, TauCeti.HasLipschitzGrad G_sm (F_obj D L) (gradF D L))
    (hsc : ∀ D L, StrongConvexOn univ μ_sc (F_obj D L))
    (hstar : ∀ D L, gradF D L (W_star D L) = 0)
    (hinit : ∀ D L, ‖W₀ D L - W_star D L‖ ≤ R_W)
    (hγ_gd : ∀ D L k, γ_min ≤ γ_gd D L k ∧ γ_gd D L k ≤ 1 / G_sm)
    (hmatch : ∀ D L x,
      model L (W_star D L) x = gpt2Arch f₀ (layers D) (W_pred D) L x)
    {g : ℝ → ℝ} (hg : LipschitzOnWith L_g g (Ici 0))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    let β : ℝ := Real.sqrt (1 - γ_min * μ_sc)
    let C₁ : ℝ := (L_g : ℝ) * (L₀ : ℝ) * L_m * R_W
    let C₂ : ℝ := (L_g : ℝ) * (L₀ : ℝ) * (K_pred : ℝ) * C_err * B₀ *
      Real.sqrt (d_param : ℝ) / Real.sqrt γ_sqne
    let C₃ : ℝ := (L_g : ℝ) * (96 * (L₀ : ℝ) * √C_ℱ *
      (1 + 2 * √(2 * A / √C_ℱ)) + 10 * G_ℓ * √(Real.log (4 / δ)))
    β ∈ Ico (0 : ℝ) 1 ∧
      1 - δ ≤ (Measure.pi fun _ : Fin N ↦ μ).real
        {D : Fin N → 𝒳 × 𝒴 | ∀ L K : ℕ, 1 ≤ L →
          |g (excessRisk μ ℓ ℱ (model L (gdIterates (gradF D L) (γ_gd D L) (W₀ D L) K))) -
            g 0| ≤
            C₁ * β ^ K +
            C₂ * (totalParamCount (fun _ ↦ d_param) L : ℝ) ^ (-(1 / 2 : ℝ)) +
            ((L_g : ℝ) * (96 * (L₀ : ℝ) * √(C_ℱ / (N : ℝ)) *
              (1 + max 0 (Real.log (2 * A * √((N : ℝ) / C_ℱ)))) +
              10 * G_ℓ * √(Real.log (4 / δ) / (N : ℝ))) + (L_g : ℝ) * ε_opt) ∧
          |g (excessRisk μ ℓ ℱ (model L (gdIterates (gradF D L) (γ_gd D L) (W₀ D L) K))) -
            g 0| ≤
            C₁ * β ^ K +
            C₂ * (totalParamCount (fun _ ↦ d_param) L : ℝ) ^ (-(1 / 2 : ℝ)) +
            (C₃ * (N : ℝ) ^ (-(1 / 4 : ℝ)) + (L_g : ℝ) * ε_opt)} := by
  intro β C₁ C₂ C₃
  obtain ⟨hβ_nn_lt, hbdd_ℱ, hint_ℱ, hopt_bd⟩ := overall_beta_and_opt_bd μ hℓ_lip hℓ_bdd
    hmeas_ℱ hLm hmodel_lip hmodel_mem hμ_sc hμG hγ_min hsmooth hsc hstar hinit hγ_gd hg
  have harch_bd : ∀ D L, 1 ≤ L →
      |g (excessRisk μ ℓ ℱ (model L (W_star D L))) -
        g (excessRisk μ ℓ ℱ (fun x ↦ rowLinear (W_pred D) (f_star D x)))| ≤
      C₂ * (totalParamCount (fun _ ↦ d_param) L : ℝ) ^ (-(1 / 2 : ℝ)) := fun D L hL ↦ by
    rw [show model L (W_star D L) = gpt2Arch f₀ (layers D) (W_pred D) L from funext (hmatch D L)]
    exact gpt2_model_size_scaling_law μ hγ_sqne hC_err (hf₀ D) (hf_star D) (hbdd₀ D)
      (hmaps D) (hsqne D) (hfix D) (herr D) (hpred D) hℓ_lip
      (fun L' _ ↦ (funext (hmatch D L')) ▸ hmodel_mem L' (W_star D L')) (hf_inf_mem D) hbdd_ℱ
      (fun L' _ ↦ (funext (hmatch D L')) ▸ hint_ℱ _ (hmodel_mem L' (W_star D L')))
      (hint_ℱ _ (hf_inf_mem D)) hg hd hL
  have hsamp := data_size_scaling_law_agnostic μ hΩ_X hL₀ hℓ_lip hG_ℓ hℓ_bdd hne hsep hmeas_ℱ
    hA hCF hf_bdd hN hcov (fun D x ↦ rowLinear (W_pred D) (f_star D x)) hf_inf_mem herm hg hδ hδ1
  have hcomb := overall_combine_rates μ ℓ ℱ hN hA hCF hG_ℓ hδ hδ1 hopt_bd harch_bd
    (by simpa only [pacGeneralizationBound_def, add_assoc] using hsamp)
  exact ⟨hβ_nn_lt, by simpa only [pacGeneralizationBound_def, add_assoc] using hcomb⟩

private lemma nonvac_loss_lip : ∀ y : Fin 2, LipschitzWith (2 : ℝ≥0)
    (fun yhat : TokenMatrix 1 2 ↦
      min 1 (‖yhat - constToken12 (if y = 0 then 0 else 2)‖ ^ 2)) := fun y ↦
  LipschitzWith.of_dist_le_mul fun u v ↦ by
    rw [NNReal.coe_ofNat, Real.dist_eq, dist_eq_norm]
    set w := constToken12 (if y = 0 then 0 else 2)
    set a := ‖u - w‖; set b := ‖v - w‖
    have ha0 : 0 ≤ a := norm_nonneg _; have hb0 : 0 ≤ b := norm_nonneg _
    have hab : |a - b| ≤ ‖u - v‖ := by
      simpa [a, b, show (u - w) - (v - w) = u - v by abel] using
        abs_norm_sub_norm_le (u - w) (v - w)
    have hdiff_le : |min 1 (a ^ 2) - min 1 (b ^ 2)| ≤ 2 * |a - b| := by
      rcases le_total a 1 with ha | ha <;> rcases le_total b 1 with hb | hb
      · rw [min_eq_right (by nlinarith), min_eq_right (by nlinarith),
          show a ^ 2 - b ^ 2 = (a + b) * (a - b) by ring, abs_mul, abs_of_nonneg (by linarith)]
        exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      · rw [min_eq_right (by nlinarith), min_eq_left (by nlinarith),
          abs_of_nonpos (by nlinarith), neg_sub, show 1 - a ^ 2 = (1 + a) * (1 - a) by ring]
        nlinarith [abs_nonneg (a - b), neg_le_abs (a - b)]
      · rw [min_eq_left (by nlinarith), min_eq_right (by nlinarith),
          abs_of_nonneg (by nlinarith), show 1 - b ^ 2 = (1 + b) * (1 - b) by ring]
        nlinarith [abs_nonneg (a - b), le_abs_self (a - b)]
      · rw [min_eq_left (by nlinarith), min_eq_left (by nlinarith), sub_self, abs_zero]; positivity
    exact hdiff_le.trans (mul_le_mul_of_nonneg_left hab zero_le_two)

private lemma nonvac_anti_norm_le_two : ‖antiToken12‖ ≤ 2 := by
  have hsq : ‖antiToken12‖ ^ 2 = 2 := by
    rw [tokenMatrix_norm_sq_entries, Fin.sum_univ_one, Fin.sum_univ_two]
    simp [antiToken12_ofLp]; norm_num
  exact (sq_le_sq₀ (norm_nonneg _) zero_le_two).mp (by rw [hsq]; norm_num)

private lemma nonvac_const_norm_le_two (c : ℝ) (hc0 : 0 ≤ c) (hc2 : c ≤ 2) :
    ‖constToken12 c‖ ≤ 2 := by
  have hsq : ‖constToken12 c‖ ^ 2 = c ^ 2 / 2 := by
    rw [tokenMatrix_norm_sq_entries, Fin.sum_univ_one, Fin.sum_univ_two]
    simp [constToken12_ofLp]; ring
  exact (sq_le_sq₀ (norm_nonneg _) zero_le_two).mp (by rw [hsq]; nlinarith)

private lemma nonvac_covering {N : ℕ} (ℱ : Set (Bool → TokenMatrix 1 2))
    (hℱ : ℱ = (fun t x ↦ constToken12 (if x then 2 else 0) + t • antiToken12) ''
      Icc (-1 / 4 : ℝ) (1 / 4))
    (x : Fin N → Bool) {ε : ℝ} (hε : 0 < ε) :
    empiricalCoveringNumber ℱ ε x ≤ ENNReal.ofReal (Real.exp (3 / ε ^ 2)) := by
  classical
  subst hℱ
  let f₀ : Bool → TokenMatrix 1 2 := fun b ↦ constToken12 (if b then 2 else 0)
  by_cases hε1 : 1 ≤ ε
  · have hmem0 : f₀ ∈ (fun t b ↦ f₀ b + t • antiToken12) '' Icc (-1 / 4 : ℝ) (1 / 4) :=
      ⟨0, ⟨by norm_num, by norm_num⟩, funext fun _ ↦ by simp⟩
    have hnet : IsEmpiricalNet ((fun t b ↦ f₀ b + t • antiToken12) '' Icc (-1 / 4 : ℝ) (1 / 4))
        ε x {f₀} := ⟨by simpa using hmem0, fun _ ⟨t, ht, h⟩ ↦ ⟨f₀, Finset.mem_singleton_self _,
      fun i ↦ by
        rw [← h, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        have hle := mul_le_mul (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩) nonvac_anti_norm_le_two
          (norm_nonneg _) (by norm_num)
        linarith⟩⟩
    exact empiricalCoveringNumber_le_ofReal_of_isEmpiricalNet hnet
      (by simpa using Real.one_le_exp (div_nonneg (by norm_num) (sq_nonneg ε)))
  · push Not at hε1
    let M : ℕ := Nat.ceil (1 / ε)
    let g_fn : ℕ → Bool → TokenMatrix 1 2 := fun j b ↦
      f₀ b + min (1 / 4 : ℝ) (-1 / 4 + (j : ℝ) * (ε / 2)) • antiToken12
    let C := (Finset.range (M + 1)).image g_fn
    have hnet : IsEmpiricalNet
        ((fun t b ↦ f₀ b + t • antiToken12) '' Icc (-1 / 4 : ℝ) (1 / 4)) ε x C := by
      refine ⟨fun g hg ↦ ?_, ?_⟩
      · rcases Finset.mem_image.mp (Finset.mem_coe.mp hg) with ⟨j, _, rfl⟩
        have hpos_j : 0 ≤ (j : ℝ) * (ε / 2) := mul_nonneg (Nat.cast_nonneg j) (half_pos hε).le
        exact ⟨min (1 / 4 : ℝ) (-1 / 4 + (j : ℝ) * (ε / 2)),
          ⟨le_min (by norm_num) (by linarith), min_le_left _ _⟩, rfl⟩
      · rintro _ ⟨t, ht, rfl⟩
        let k : ℕ := Nat.floor ((t + 1 / 4) / (ε / 2))
        have harg_nn : 0 ≤ (t + 1 / 4) / (ε / 2) := div_nonneg (by linarith [ht.1]) (half_pos hε).le
        have harg_le : (t + 1 / 4) / (ε / 2) ≤ 1 / ε := by
          rw [div_le_div_iff₀ (half_pos hε) hε]; nlinarith [ht.2, hε]
        have hk_le : (k : ℝ) ≤ (t + 1 / 4) / (ε / 2) := Nat.floor_le harg_nn
        have hk_lt : (t + 1 / 4) / (ε / 2) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
        have hk_mem : k ∈ Finset.range (M + 1) := Finset.mem_range.mpr
          (Nat.lt_succ_of_le (by exact_mod_cast hk_le.trans (harg_le.trans (Nat.le_ceil (1 / ε)))))
        have hlow : -1 / 4 + (k : ℝ) * (ε / 2) ≤ t := by
          have hm := (le_div_iff₀ (half_pos hε)).mp hk_le; linarith
        have hup : t < -1 / 4 + ((k : ℝ) + 1) * (ε / 2) := by
          have hm := (div_lt_iff₀ (half_pos hε)).mp hk_lt; linarith
        have hdiff_t : |t - min (1 / 4 : ℝ) (-1 / 4 + (k : ℝ) * (ε / 2))| ≤ ε / 2 := by
          rw [min_eq_right (hlow.trans ht.2), abs_of_nonneg (by linarith)]; linarith
        refine ⟨g_fn k, Finset.mem_image_of_mem _ hk_mem, fun i ↦ ?_⟩
        rw [show (f₀ (x i) + t • antiToken12) - g_fn k (x i) =
            (t - min (1 / 4 : ℝ) (-1 / 4 + (k : ℝ) * (ε / 2))) • antiToken12 by
          dsimp [g_fn]; rw [add_sub_add_left_eq_sub, sub_smul], norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul hdiff_t nonvac_anti_norm_le_two (norm_nonneg _) (half_pos hε).le).trans_eq
          (by ring)
    have hcard_exp : (C.card : ℝ) ≤ Real.exp (3 / ε ^ 2) := by
      have hc1 : (C.card : ℝ) ≤ (M : ℝ) + 1 :=
        mod_cast (Finset.card_image_le.trans_eq (Finset.card_range (M + 1)))
      have hc2 : (M : ℝ) + 1 ≤ 1 / ε + 2 := by
        linarith [(Nat.ceil_lt_add_one (one_div_nonneg.mpr hε.le)).le]
      have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
      have hc3 : 1 / ε + 2 ≤ 3 / ε ^ 2 := by
        rw [le_div_iff₀ hε2]; nlinarith [mul_div_cancel₀ (1 : ℝ) hε.ne']
      exact (hc1.trans hc2).trans (hc3.trans (by linarith [Real.add_one_le_exp (3 / ε ^ 2)]))
    exact empiricalCoveringNumber_le_ofReal_of_isEmpiricalNet hnet hcard_exp

private lemma nonvac_gd_quad (a : ℝ) :
    TauCeti.HasLipschitzGrad 1 (fun w : ℝ ↦ (1 / 2 : ℝ) * (w - a) ^ 2) (fun w : ℝ ↦ w - a) ∧
    StrongConvexOn univ 1 (fun w : ℝ ↦ (1 / 2 : ℝ) * (w - a) ^ 2) := by
  refine ⟨TauCeti.hasLipschitzGrad_iff.mpr ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ by simp⟩, ?_⟩
  · have hd' : HasDerivAt (fun w : ℝ ↦ (1 / 2 : ℝ) * (w - a) ^ 2) (x - a) x := by
      simpa using (((hasDerivAt_id x).sub_const a).pow 2).const_mul (1 / 2 : ℝ)
    have hlin : ContinuousLinearMap.toSpanSingleton ℝ (x - a) = innerSL ℝ (x - a) := by ext; simp
    exact hlin ▸ hd'.hasFDerivAt
  · refine strongConvexOn_iff_convex.mpr ⟨convex_univ, fun x _ y _ c d _ _ hcd ↦ ?_⟩
    have hx_eq : ∀ z : ℝ, (1 / 2 : ℝ) * (z - a) ^ 2 - 1 / 2 * ‖z‖ ^ 2 =
        -a * z + (1 / 2 : ℝ) * a ^ 2 := fun z ↦ by simp only [Real.norm_eq_abs, sq_abs]; ring
    simp only [smul_eq_mul, hx_eq]; nlinarith

private noncomputable def nonvacMu : Measure (Bool × Fin 2) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (false, 0) + (1 / 2 : ℝ≥0∞) • Measure.dirac (true, 1)
private def nonvacFStarPt : Bool → TokenMatrix 1 2 := fun x ↦ constToken12 (if x then 2 else 0)
private def nonvacDom : Bool → Set (TokenMatrix 1 2) :=
  fun x ↦ rowSumSlice12 (if x then 2 else 0) (1 / 2)
private def nonvacF0 : Bool → TokenMatrix 1 2 := fun x ↦ nonvacFStarPt x + (1 / 4 : ℝ) • antiToken12
private def nonvacLayers : ℕ → TransformerWeights 2 1 1 2 2 :=
  fun _ ↦ scalePreLNWeights strictAccretivePreLNWeights (1 / 2) (1 / 2)
private noncomputable def nonvacLoss : TokenMatrix 1 2 → Fin 2 → ℝ :=
  fun yhat y ↦ min 1 (‖yhat - constToken12 (if y = 0 then 0 else 2)‖ ^ 2)
private def nonvacClass : Set (Bool → TokenMatrix 1 2) :=
  (fun t x ↦ nonvacFStarPt x + t • antiToken12) '' Icc (-1 / 4 : ℝ) (1 / 4)
private noncomputable def nonvacTSeq : ℕ → ℝ :=
  fun L ↦ (strictAccretiveHalfStep ∘ strictAccretiveHalfStep)^[L] (1 / 4)
private def nonvacModel : ℕ → ℝ → Bool → TokenMatrix 1 2 :=
  fun _ w x ↦ nonvacFStarPt x + max (-1 / 4 : ℝ) (min (1 / 4 : ℝ) w) • antiToken12

private lemma nonvac_witness_core (N : ℕ) :
    IsProbabilityMeasure nonvacMu ∧
      (∀ _ : Fin N → Bool × Fin 2, nonvacFStarPt false ≠ nonvacFStarPt true) ∧
      (∀ (_ : Fin N → Bool × Fin 2) x, nonvacF0 x ∈ nonvacDom x) ∧
      (∀ (_ : Fin N → Bool × Fin 2) x, nonvacFStarPt x ∈ nonvacDom x) ∧
      (∀ (_ : Fin N → Bool × Fin 2) x, ‖nonvacF0 x - nonvacFStarPt x‖ ≤ 1 / 2) ∧
      (∀ (_ : Fin N → Bool × Fin 2) i x,
        MapsTo (preLNTransformerBlock (N := 1) (nonvacLayers i)) (nonvacDom x) (nonvacDom x)) ∧
      (∀ (_ : Fin N → Bool × Fin 2) i x, IsStronglyQuasiNonexpansiveOn
        ((1 - (289 / 625 : ℝ)) / (1 + (289 / 625 : ℝ))) (nonvacDom x)
        (preLNTransformerBlock (N := 1) (nonvacLayers i))) ∧
      (∀ (_ : Fin N → Bool × Fin 2) i x,
        preLNTransformerBlock (N := 1) (nonvacLayers i) (nonvacFStarPt x) = nonvacFStarPt x) ∧
      (∀ (_ : Fin N → Bool × Fin 2) i x, ∀ Z ∈ nonvacDom x, ‖Z - nonvacFStarPt x‖ ≤
        (1 - (289 / 625 : ℝ))⁻¹ * ‖Z - preLNTransformerBlock (N := 1) (nonvacLayers i) Z‖) ∧
      nonvacClass.Nonempty ∧ ProbabilityTheory.HasCountablePointwiseDense
        ((fun f (z : Bool × Fin 2) ↦ nonvacLoss (f z.1) z.2) '' nonvacClass) ∧
      (∀ f ∈ nonvacClass, ∀ x ∈ (univ : Set Bool), ‖f x‖ ≤ (3 : ℝ)) ∧
      (∀ (x : Fin N → Bool), (∀ i, x i ∈ (univ : Set Bool)) → ∀ {ε : ℝ}, 0 < ε →
        empiricalCoveringNumber nonvacClass ε x ≤ ENNReal.ofReal (Real.exp (3 / ε ^ 2))) ∧
      (∀ Z : TokenMatrix 1 2, rowLinear (1 : Matrix (Fin 2) (Fin 2) ℝ) Z = Z) ∧
      (∀ _ : Fin N → Bool × Fin 2, nonvacFStarPt ∈ nonvacClass) ∧
      (∀ D : Fin N → Bool × Fin 2, ∀ f ∈ nonvacClass,
        empiricalRisk nonvacLoss nonvacFStarPt D ≤ empiricalRisk nonvacLoss f D + 0) ∧
      (∀ L w₁ w₂ x, dist (nonvacModel L w₁ x) (nonvacModel L w₂ x) ≤ (2 : ℝ) * ‖w₁ - w₂‖) ∧
      (∀ L w, nonvacModel L w ∈ nonvacClass) ∧ (∀ L : ℕ, |nonvacTSeq L| ≤ 1 / 4) ∧
      (∀ (_ : Fin N → Bool × Fin 2) L x, nonvacModel L (nonvacTSeq L) x =
        archIterate (fun i ↦ preLNTransformerBlock (N := 1) (nonvacLayers i)) L (nonvacF0 x)) := by
  have hP_prob : IsProbabilityMeasure nonvacMu := ⟨by simp [nonvacMu, ENNReal.inv_two_add_inv_two]⟩
  have hne_star : ∀ _ : Fin N → Bool × Fin 2, nonvacFStarPt false ≠ nonvacFStarPt true :=
    fun _ h ↦ by
      have h0 := congrArg (fun Z : TokenMatrix 1 2 ↦ Z.ofLp 0 0) h
      simp only [nonvacFStarPt, constToken12_ofLp] at h0; norm_num at h0
  have hanti_norm : ‖(1 / 4 : ℝ) • antiToken12‖ ≤ 1 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith [nonvac_anti_norm_le_two]
  have hf_star : ∀ (_ : Fin N → Bool × Fin 2) x, nonvacFStarPt x ∈ nonvacDom x :=
    fun _ x ↦ (rowSumSlice12_strictAccretive_props _).1
  have hf₀ : ∀ (_ : Fin N → Bool × Fin 2) x, nonvacF0 x ∈ nonvacDom x := fun _ x ↦ ⟨by
    simp only [nonvacF0, nonvacFStarPt, constToken12_ofLp, antiToken12_ofLp, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]; ring,
    by simpa [nonvacF0, nonvacFStarPt, add_sub_cancel_left] using hanti_norm⟩
  have hbdd₀ : ∀ (_ : Fin N → Bool × Fin 2) x, ‖nonvacF0 x - nonvacFStarPt x‖ ≤ 1 / 2 :=
    fun _ x ↦ by simpa [nonvacF0, nonvacFStarPt, add_sub_cancel_left] using hanti_norm
  have hmaps : ∀ (_ : Fin N → Bool × Fin 2) i x,
      MapsTo (preLNTransformerBlock (N := 1) (nonvacLayers i)) (nonvacDom x) (nonvacDom x) :=
    fun _ _ x ↦ (rowSumSlice12_preLN_half_props (if x then 2 else 0)).1
  have hsqne : ∀ (_ : Fin N → Bool × Fin 2) i x,
      IsStronglyQuasiNonexpansiveOn ((1 - (289 / 625 : ℝ)) / (1 + (289 / 625 : ℝ)))
        (nonvacDom x) (preLNTransformerBlock (N := 1) (nonvacLayers i)) := fun _ _ x ↦
    isStronglyQuasiNonexpansiveOn_of_contraction (by norm_num) (by norm_num)
      (rowSumSlice12_preLN_half_props (if x then 2 else 0)).2.1
  have hfix : ∀ (_ : Fin N → Bool × Fin 2) i x,
      preLNTransformerBlock (N := 1) (nonvacLayers i) (nonvacFStarPt x) = nonvacFStarPt x :=
    fun _ _ x ↦ (rowSumSlice12_preLN_half_props (if x then 2 else 0)).2.2.1
  have herr : ∀ (_ : Fin N → Bool × Fin 2) i x, ∀ Z ∈ nonvacDom x, ‖Z - nonvacFStarPt x‖ ≤
      (1 - (289 / 625 : ℝ))⁻¹ * ‖Z - preLNTransformerBlock (N := 1) (nonvacLayers i) Z‖ :=
    fun D _ x Z hZ ↦ norm_sub_le_inv_one_sub_mul_of_contraction (by norm_num)
      (rowSumSlice12_preLN_half_props (if x then 2 else 0)).2.1 (hf_star D x) (hfix D 0 x) hZ
  have hne : nonvacClass.Nonempty :=
    ⟨nonvacFStarPt, ⟨0, ⟨by norm_num, by norm_num⟩, funext fun _ ↦ by simp⟩⟩
  have hsep : ProbabilityTheory.HasCountablePointwiseDense
      ((fun f (z : Bool × Fin 2) ↦ nonvacLoss (f z.1) z.2) '' nonvacClass) := by
    dsimp only [nonvacClass]; rw [Set.image_image]
    exact ProbabilityTheory.hasCountablePointwiseDense_image_of_continuous _ _ fun z ↦
      continuous_const.min ((((continuous_const.add (continuous_id.smul continuous_const)).sub
        continuous_const).norm).pow 2)
  have hf_bdd : ∀ f ∈ nonvacClass, ∀ x ∈ (univ : Set Bool), ‖f x‖ ≤ (3 : ℝ) := by
    rintro _ ⟨t, ht, rfl⟩ x _
    have h1 : ‖nonvacFStarPt x‖ ≤ 2 := by
      dsimp [nonvacFStarPt]
      split_ifs <;> exact nonvac_const_norm_le_two _ (by norm_num) (by norm_num)
    have h2 : ‖t • antiToken12‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩) nonvac_anti_norm_le_two
        (norm_nonneg _) (by norm_num)).trans (by norm_num)
    exact (norm_add_le _ _).trans (by linarith)
  have hcov : ∀ (x : Fin N → Bool), (∀ i, x i ∈ (univ : Set Bool)) → ∀ {ε : ℝ}, 0 < ε →
      empiricalCoveringNumber nonvacClass ε x ≤ ENNReal.ofReal (Real.exp (3 / ε ^ 2)) :=
    fun x _ _ hε ↦ nonvac_covering nonvacClass rfl x hε
  have hrow1 : ∀ Z : TokenMatrix 1 2, rowLinear (1 : Matrix (Fin 2) (Fin 2) ℝ) Z = Z := fun Z ↦ by
    ext i j
    change (linearBlock (1 : Matrix (Fin 2) (Fin 2) ℝ) (Z.ofLp i)).ofLp j = Z.ofLp i j
    simp [linearBlock_def]
  have hf_inf_mem : ∀ _ : Fin N → Bool × Fin 2, nonvacFStarPt ∈ nonvacClass := fun _ ↦
    ⟨0, ⟨by norm_num, by norm_num⟩, funext fun _ ↦ by simp⟩
  have herm : ∀ D : Fin N → Bool × Fin 2, ∀ f ∈ nonvacClass,
      empiricalRisk nonvacLoss nonvacFStarPt D ≤ empiricalRisk nonvacLoss f D + 0 := by
    rintro D _ ⟨t, _, rfl⟩
    rw [add_zero, empiricalRisk_def, empiricalRisk_def]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ min_le_min le_rfl ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg N))
    rw [tokenMatrix_norm_sq_entries, tokenMatrix_norm_sq_entries]
    simp only [Fin.sum_univ_one, Fin.sum_univ_two, nonvacFStarPt, constToken12_ofLp,
      antiToken12_ofLp, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith [sq_nonneg t]
  have hmodel_lip : ∀ L w₁ w₂ x,
      dist (nonvacModel L w₁ x) (nonvacModel L w₂ x) ≤ (2 : ℝ) * ‖w₁ - w₂‖ := by
    intro _ w₁ w₂ x; dsimp [nonvacModel]
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]
    have h1 : |min (1 / 4 : ℝ) w₁ - min (1 / 4 : ℝ) w₂| ≤ |w₁ - w₂| := by
      rcases le_total w₁ (1 / 4 : ℝ) with h1 | h1 <;>
        rcases le_total w₂ (1 / 4 : ℝ) with h2 | h2 <;>
        simp only [min_eq_left, min_eq_right, h1, h2] <;> rw [abs_le] <;> constructor <;>
        linarith [le_abs_self (w₁ - w₂), neg_le_abs (w₁ - w₂)]
    have h2 : |max (-1 / 4 : ℝ) (min (1 / 4 : ℝ) w₁) -
        max (-1 / 4 : ℝ) (min (1 / 4 : ℝ) w₂)| ≤ |min (1 / 4 : ℝ) w₁ - min (1 / 4 : ℝ) w₂| := by
      set u₁ := min (1 / 4 : ℝ) w₁; set u₂ := min (1 / 4 : ℝ) w₂
      rcases le_total (-1 / 4 : ℝ) u₁ with hu1 | hu1 <;>
        rcases le_total (-1 / 4 : ℝ) u₂ with hu2 | hu2 <;>
        simp only [max_eq_left, max_eq_right, hu1, hu2] <;> rw [abs_le] <;> constructor <;>
        linarith [le_abs_self (u₁ - u₂), neg_le_abs (u₁ - u₂)]
    exact (mul_le_mul (h2.trans h1) nonvac_anti_norm_le_two (norm_nonneg _)
      (abs_nonneg _)).trans_eq (by ring)
  have hmodel_mem : ∀ L w, nonvacModel L w ∈ nonvacClass := fun _ w ↦
    ⟨max (-1 / 4 : ℝ) (min (1 / 4 : ℝ) w),
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩, rfl⟩
  have ht_abs : ∀ L : ℕ, |nonvacTSeq L| ≤ 1 / 4 := fun L ↦ by
    induction L with
    | zero => dsimp [nonvacTSeq]; norm_num
    | succ L ih =>
      dsimp only [nonvacTSeq] at ih ⊢; rw [Function.iterate_succ_apply']
      exact (abs_strictAccretiveHalfStep_le _).trans ((abs_strictAccretiveHalfStep_le _).trans ih)
  have hmatch : ∀ (_ : Fin N → Bool × Fin 2) L x, nonvacModel L (nonvacTSeq L) x =
      archIterate (fun i ↦ preLNTransformerBlock (N := 1) (nonvacLayers i)) L (nonvacF0 x) :=
    fun _ L x ↦ by
      have hit : archIterate (fun i ↦ preLNTransformerBlock (N := 1) (nonvacLayers i)) L
          (nonvacF0 x) = nonvacFStarPt x + nonvacTSeq L • antiToken12 := by
        induction L with
        | zero => rfl
        | succ L ih =>
          rw [archIterate_succ, ih]; dsimp only [nonvacTSeq]; rw [Function.iterate_succ_apply']
          exact (rowSumSlice12_preLN_half_props (if x then 2 else 0)).2.2.2 _
      have h := abs_le.mp (ht_abs L)
      rw [hit]; dsimp [nonvacModel]; rw [min_eq_right h.2, max_eq_right (by linarith [h.1])]
  exact ⟨hP_prob, hne_star, hf₀, hf_star, hbdd₀, hmaps, hsqne, hfix, herr, hne, hsep, hf_bdd,
    hcov, hrow1, hf_inf_mem, herm, hmodel_lip, hmodel_mem, ht_abs, hmatch⟩

/-- **Joint non-vacuity witness for `gpt2_overall_scaling_law`**: all hypotheses hold
simultaneously for every `N ≥ 1` and `δ ∈ (0, 1]` on `Bool × Fin 2` with strictly non-constant
`f_star D`, per-input slices `rowSumSlice12`, Pre-LN `strictAccretivePreLNWeights` blocks,
strongly convex GD optimization, and $O(1/\varepsilon^2)$ covering numbers. -/
theorem gpt2_overall_scaling_law_nonvacuous {N : ℕ} (hN : 1 ≤ N) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    let μ : Measure (Bool × Fin 2) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac (false, 0) + (1 / 2 : ℝ≥0∞) • Measure.dirac (true, 1)
    let f_star_pt : Bool → TokenMatrix 1 2 := fun x ↦ constToken12 (if x then 2 else 0)
    let f_star : (Fin N → Bool × Fin 2) → Bool → TokenMatrix 1 2 := fun _ ↦ f_star_pt
    let D_dom : (Fin N → Bool × Fin 2) → Bool → Set (TokenMatrix 1 2) :=
      fun _ x ↦ rowSumSlice12 (if x then 2 else 0) (1 / 2)
    let f₀ : Bool → TokenMatrix 1 2 := fun x ↦ f_star_pt x + (1 / 4 : ℝ) • antiToken12
    let layers : (Fin N → Bool × Fin 2) → ℕ → TransformerWeights 2 1 1 2 2 :=
      fun _ _ ↦ scalePreLNWeights strictAccretivePreLNWeights (1 / 2) (1 / 2)
    let ℓ : TokenMatrix 1 2 → Fin 2 → ℝ :=
      fun yhat y ↦ min 1 (‖yhat - constToken12 (if y = 0 then 0 else 2)‖ ^ 2)
    let ℱ : Set (Bool → TokenMatrix 1 2) :=
      (fun t x ↦ f_star_pt x + t • antiToken12) '' Icc (-1 / 4 : ℝ) (1 / 4)
    let t_seq : ℕ → ℝ := fun L ↦ (strictAccretiveHalfStep ∘ strictAccretiveHalfStep)^[L] (1 / 4)
    let model : ℕ → ℝ → Bool → TokenMatrix 1 2 :=
      fun _ w x ↦ f_star_pt x + max (-1 / 4 : ℝ) (min (1 / 4 : ℝ) w) • antiToken12
    let gradF : (Fin N → Bool × Fin 2) → ℕ → ℝ → ℝ := fun _ L w ↦ w - t_seq L
    let W₀ : (Fin N → Bool × Fin 2) → ℕ → ℝ := fun _ _ ↦ 0
    let γ_gd : (Fin N → Bool × Fin 2) → ℕ → ℕ → ℝ := fun _ _ _ ↦ 1 / 2
    let γ_sqne : ℝ := (1 - (289 / 625 : ℝ)) / (1 + (289 / 625 : ℝ))
    let C_err : ℝ := (1 - (289 / 625 : ℝ))⁻¹
    let C₂ : ℝ := 2 * matrixSpectralNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) *
      C_err * (1 / 2) / Real.sqrt γ_sqne
    let C₃ : ℝ := 96 * 2 * √3 * (1 + 2 * √(2 * 3 / √3)) + 10 * √(Real.log (4 / δ))
    IsProbabilityMeasure μ ∧ (∀ D, f_star D false ≠ f_star D true) ∧
      (∀ D x, f₀ x ∈ D_dom D x) ∧ (∀ D x, f_star D x ∈ D_dom D x) ∧
      (∀ D i x, MapsTo (preLNTransformerBlock (N := 1) (layers D i)) (D_dom D x) (D_dom D x)) ∧
      1 - δ ≤ (Measure.pi fun _ : Fin N ↦ μ).real
        {D : Fin N → Bool × Fin 2 | ∀ L K : ℕ, 1 ≤ L →
          |excessRisk μ ℓ ℱ (model L (gdIterates (gradF D L) (γ_gd D L) (W₀ D L) K))| ≤
            (Real.sqrt (1 - (1 / 2 : ℝ) * 1)) ^ K +
            C₂ * (totalParamCount (fun _ ↦ 1) L : ℝ) ^ (-(1 / 2 : ℝ)) +
            C₃ * (N : ℝ) ^ (-(1 / 4 : ℝ))} := by
  intro μ f_star_pt f_star D_dom f₀ layers ℓ ℱ t_seq model gradF W₀ γ_gd γ_sqne C_err C₂ C₃
  let W_pred : (Fin N → Bool × Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  obtain ⟨hP_prob, hne_star, hf₀, hf_star, hbdd₀, hmaps, hsqne, hfix, herr, hne, hsep, hf_bdd,
    hcov, hrow1, hf_inf_mem, herm, hmodel_lip, hmodel_mem, ht_abs, hmatch_it⟩ :=
    nonvac_witness_core N
  have : IsProbabilityMeasure μ := hP_prob
  have hrow_eq : ∀ D, (fun x ↦ rowLinear (W_pred D) (f_star D x)) = f_star D :=
    fun _ ↦ funext fun _ ↦ hrow1 _
  let F_obj : (Fin N → Bool × Fin 2) → ℕ → ℝ → ℝ := fun _ L w ↦ (1 / 2 : ℝ) * (w - t_seq L) ^ 2
  let W_star : (Fin N → Bool × Fin 2) → ℕ → ℝ := fun _ L ↦ t_seq L
  have hmain := (gpt2_overall_scaling_law (𝒳 := Bool) (𝒴 := Fin 2) (H_W := ℝ)
    (s := 1) (d := 2) (K_head := 1) (d_K := 1) (d_V := 2) (d_ff := 2) (d_out := 2)
    hN (d_param := 1) le_rfl μ (Ω_X := univ) (ae_of_all _ fun _ ↦ mem_univ _)
    (ℓ := ℓ) (L₀ := 2) (K_pred := Real.toNNReal (matrixSpectralNorm (1 : Matrix (Fin 2) (Fin 2) ℝ)))
    (L_g := 1) (by norm_num) nonvac_loss_lip (G_ℓ := 1) zero_le_one
    (fun _ _ ↦ by rw [abs_of_nonneg (le_min zero_le_one (sq_nonneg _))]; exact min_le_left _ _)
    (ℱ := ℱ) hne hsep (fun _ _ ↦ Measurable.of_discrete) (A := 3) (C_ℱ := 3)
    (by norm_num) (by norm_num) hf_bdd hcov (D_dom := D_dom) (f₀ := f₀) hf₀
    (layers := layers) (W_pred := W_pred) (fun _ ↦ lipschitzWith_linearBlock 1)
    (f_star := f_star) (div_pos (by norm_num [γ_sqne]) (by norm_num [γ_sqne]))
    (inv_pos.mpr (by norm_num)) hf_star hbdd₀ hmaps hsqne hfix herr
    (fun D ↦ by rw [hrow_eq D]; exact hf_inf_mem D) (ε_opt := 0)
    (fun D f hf ↦ by rw [hrow_eq D]; exact herm D f hf)
    (model := model) (L_m := 2) zero_le_two hmodel_lip hmodel_mem
    (μ_sc := 1) (G_sm := 1) (γ_min := 1 / 2) (R_W := 1 / 4) zero_lt_one le_rfl (by norm_num)
    (F_obj := F_obj) (gradF := gradF) (W₀ := W₀) (W_star := W_star) (γ_gd := γ_gd)
    (fun _ L ↦ (nonvac_gd_quad (t_seq L)).1) (fun _ L ↦ (nonvac_gd_quad (t_seq L)).2)
    (fun _ L ↦ sub_self (t_seq L))
    (fun _ L ↦ by dsimp only [W₀, W_star]; rw [Real.norm_eq_abs, zero_sub, abs_neg]; exact ht_abs L)
    (fun _ _ _ ↦ ⟨le_rfl, by norm_num⟩)
    (fun D L x ↦ (hmatch_it D L x).trans (by rw [gpt2Arch_apply, hrow1]; rfl))
    (g := id) (LipschitzWith.id.lipschitzOnWith (s := Ici 0)) hδ hδ1).2
  refine ⟨hP_prob, hne_star, hf₀, hf_star, hmaps,
    hmain.trans (measureReal_mono fun D hD L K hL ↦ ?_)⟩
  have h2 := (hD L K hL).2; dsimp only [id] at h2; rw [sub_zero] at h2
  refine h2.trans_eq ?_
  rw [NNReal.coe_one, show ((2 : ℝ≥0) : ℝ) = 2 by norm_num, Nat.cast_one,
    Real.coe_toNNReal _ (matrixSpectralNorm_nonneg _), Real.sqrt_one]
  dsimp only [C₂, C₃, γ_sqne, C_err]; ring

/-- **Joint non-vacuity witness for `overall_scaling_law_of_gd_sqne_entropy`**: exhibits a concrete
`Bool × Fin 2` instantiation with strictly non-constant `f_star D` and `readout := id`. -/
theorem overall_scaling_law_nonvacuous {N : ℕ} (hN : 1 ≤ N) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    let μ : Measure (Bool × Fin 2) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac (false, 0) + (1 / 2 : ℝ≥0∞) • Measure.dirac (true, 1)
    let f_star_pt : Bool → TokenMatrix 1 2 := fun x ↦ constToken12 (if x then 2 else 0)
    let f_star : (Fin N → Bool × Fin 2) → Bool → TokenMatrix 1 2 := fun _ ↦ f_star_pt
    let D_dom : (Fin N → Bool × Fin 2) → Bool → Set (TokenMatrix 1 2) :=
      fun _ x ↦ rowSumSlice12 (if x then 2 else 0) (1 / 2)
    let f₀ : Bool → TokenMatrix 1 2 := fun x ↦ f_star_pt x + (1 / 4 : ℝ) • antiToken12
    let layers : (Fin N → Bool × Fin 2) → ℕ → TransformerWeights 2 1 1 2 2 :=
      fun _ _ ↦ scalePreLNWeights strictAccretivePreLNWeights (1 / 2) (1 / 2)
    let ℓ : TokenMatrix 1 2 → Fin 2 → ℝ :=
      fun yhat y ↦ min 1 (‖yhat - constToken12 (if y = 0 then 0 else 2)‖ ^ 2)
    let ℱ : Set (Bool → TokenMatrix 1 2) :=
      (fun t x ↦ f_star_pt x + t • antiToken12) '' Icc (-1 / 4 : ℝ) (1 / 4)
    let t_seq : ℕ → ℝ := fun L ↦ (strictAccretiveHalfStep ∘ strictAccretiveHalfStep)^[L] (1 / 4)
    let model : ℕ → ℝ → Bool → TokenMatrix 1 2 :=
      fun _ w x ↦ f_star_pt x + max (-1 / 4 : ℝ) (min (1 / 4 : ℝ) w) • antiToken12
    let gradF : (Fin N → Bool × Fin 2) → ℕ → ℝ → ℝ := fun _ L w ↦ w - t_seq L
    let W₀ : (Fin N → Bool × Fin 2) → ℕ → ℝ := fun _ _ ↦ 0
    let γ_gd : (Fin N → Bool × Fin 2) → ℕ → ℕ → ℝ := fun _ _ _ ↦ 1 / 2
    let γ_sqne : ℝ := (1 - (289 / 625 : ℝ)) / (1 + (289 / 625 : ℝ))
    let C_err : ℝ := (1 - (289 / 625 : ℝ))⁻¹
    let C₂ : ℝ := 2 * C_err * (1 / 2) / Real.sqrt γ_sqne
    let C₃ : ℝ := 96 * 2 * √3 * (1 + 2 * √(2 * 3 / √3)) + 10 * √(Real.log (4 / δ))
    IsProbabilityMeasure μ ∧ (∀ D, f_star D false ≠ f_star D true) ∧
      (∀ D x, f₀ x ∈ D_dom D x) ∧ (∀ D x, f_star D x ∈ D_dom D x) ∧
      (∀ D i x, MapsTo (preLNTransformerBlock (N := 1) (layers D i)) (D_dom D x) (D_dom D x)) ∧
      1 - δ ≤ (Measure.pi fun _ : Fin N ↦ μ).real
        {D : Fin N → Bool × Fin 2 | ∀ L K : ℕ, 1 ≤ L →
          |excessRisk μ ℓ ℱ (model L (gdIterates (gradF D L) (γ_gd D L) (W₀ D L) K))| ≤
            (Real.sqrt (1 - (1 / 2 : ℝ) * 1)) ^ K +
            C₂ * (totalParamCount (fun _ ↦ 1) L : ℝ) ^ (-(1 / 2 : ℝ)) +
            C₃ * (N : ℝ) ^ (-(1 / 4 : ℝ))} := by
  intro μ f_star_pt f_star D_dom f₀ layers ℓ ℱ t_seq model gradF W₀ γ_gd γ_sqne C_err C₂ C₃
  obtain ⟨hP_prob, hne_star, hf₀, hf_star, hbdd₀, hmaps, hsqne, hfix, herr, hne, hsep, hf_bdd,
    hcov, _, hf_inf_mem, herm, hmodel_lip, hmodel_mem, ht_abs, hmatch_it⟩ :=
    nonvac_witness_core N
  have : IsProbabilityMeasure μ := hP_prob
  let F_obj : (Fin N → Bool × Fin 2) → ℕ → ℝ → ℝ := fun _ L w ↦ (1 / 2 : ℝ) * (w - t_seq L) ^ 2
  let W_star : (Fin N → Bool × Fin 2) → ℕ → ℝ := fun _ L ↦ t_seq L
  have hmain := (overall_scaling_law_of_gd_sqne_entropy
    (𝒳 := Bool) (𝒴 := Fin 2) (Ŷ := TokenMatrix 1 2) (E := TokenMatrix 1 2) (H_W := ℝ)
    μ (Ω_X := univ) (ae_of_all _ fun _ ↦ mem_univ _) (ℓ := ℓ) (L₀ := 2) (L_read := 1) (L_g := 1)
    (by norm_num) nonvac_loss_lip (G_ℓ := 1) zero_le_one
    (fun _ _ ↦ by rw [abs_of_nonneg (le_min zero_le_one (sq_nonneg _))]; exact min_le_left _ _)
    (ℱ := ℱ) hne hsep (fun _ _ ↦ Measurable.of_discrete) (A := 3) (C_ℱ := 3)
    (by norm_num) (by norm_num) hf_bdd hN (d_param := 1) le_rfl hcov
    (D_dom := D_dom) (f₀ := f₀) hf₀ (readout := id) LipschitzWith.id
    (T_seq := fun D i ↦ preLNTransformerBlock (N := 1) (layers D i)) (f_star := f_star)
    (div_pos (by norm_num [γ_sqne]) (by norm_num [γ_sqne])) (inv_pos.mpr (by norm_num))
    hf_star hbdd₀ hmaps hsqne hfix herr hf_inf_mem (ε_opt := 0) herm
    (model := model) (L_m := 2) zero_le_two hmodel_lip hmodel_mem
    (μ_sc := 1) (G_sm := 1) (γ_min := 1 / 2) (R_W := 1 / 4) zero_lt_one le_rfl (by norm_num)
    (F_obj := F_obj) (gradF := gradF) (W₀ := W₀) (W_star := W_star) (γ_gd := γ_gd)
    (fun _ L ↦ (nonvac_gd_quad (t_seq L)).1) (fun _ L ↦ (nonvac_gd_quad (t_seq L)).2)
    (fun _ L ↦ sub_self (t_seq L))
    (fun _ L ↦ by dsimp only [W₀, W_star]; rw [Real.norm_eq_abs, zero_sub, abs_neg]; exact ht_abs L)
    (fun _ _ _ ↦ ⟨le_rfl, by norm_num⟩) (fun D L x ↦ (hmatch_it D L x).trans rfl)
    (g := id) (LipschitzWith.id.lipschitzOnWith (s := Ici 0)) hδ hδ1).2
  refine ⟨hP_prob, hne_star, hf₀, hf_star, hmaps,
    hmain.trans (measureReal_mono fun D hD L K hL ↦ ?_)⟩
  have h2 := (hD L K hL).2; dsimp only [id] at h2; rw [sub_zero] at h2
  refine h2.trans_eq ?_
  rw [NNReal.coe_one, show ((2 : ℝ≥0) : ℝ) = 2 by norm_num, Nat.cast_one, Real.sqrt_one]
  dsimp only [C₂, C₃, γ_sqne, C_err]; ring

end OverallScalingLaw

end Papers.arxiv_2604_24037
