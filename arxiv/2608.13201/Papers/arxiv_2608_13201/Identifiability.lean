module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Han Dong, Jiaming Li, Yongqiang Gong, Ruixi
   Li, Yin Liu, "Sinkhorn Linearization and the Spectral Proxy: Unifying the Statistical and
   Algorithmic Theory of Feature-Parameterized Inverse Optimal Transport via a Single Spectral
   Sandwich", arXiv:2608.13201 (v1), https://arxiv.org/abs/2608.13201. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13201.RegularizationBounds
public import Papers.arxiv_2608_13201.SinkhornJacobian
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Quotient-Space and Full-Rank Identifiability, Stacked Sensitivity Gram, and Spectral Bounds

Quotient-space parameterization and global identifiability (`Theorem 4.1`), gauge-kernel invariance
and rank preservation of the stacked multi-marginal sensitivity Gram matrix (`Proposition 4.4`),
off-gauge positive eigenvalue `lambdaMinPos`, two-sided quotient/off-gauge spectral sandwich,
off-gauge condition number bound, spectral-scale positivity (`Remark`), and concrete `K = 3, F = 2`
witnesses for `arXiv:2608.13201v1` under standard Lean axioms.

## Main declarations
- `paramCondOp_eq_iff_sub_mem_gaugeKernel`, `quotParamCondOp`, `quotParamCondOp_injective`,
  `paramCondOp_add_mem_gaugeKernel`, `cleanedGram_rank_eq_iff_isFullRankOffGauge`,
  `cleanedGram_posDef_iff_rank_eq`, `le_sq_sub_one_of_rank_cleanedGram_eq`,
  `paramCondOp_injective_iff_isFullRankOffGauge`, `paramCondOp_injective_iff_fullRank`.
- `stackedSensGram`, `ker_condJacobianCLM_eq_gaugeKernel`, `ker_opGramMat_toEuclideanLin`,
  `opGramMat_condJacobianCLM_mulVec_eq_zero_iff`, `ker_stackedSensGram_eq_gaugeKernel`,
  `rank_stackedSensGram_eq`.
- `offGaugeSubspace`, `offGaugeBasisIsometry`, `restrictedCleanedGram`, `lambdaMinPos`,
  `lambdaMinPos_pos`, `lambdaMinPos_mul_norm_sq_le_inner`, `lambdaMinPos_eq_lambdaMin_of_fullRank`,
  `marginalLowerEnvelope`, `marginalUpperEnvelope`, `stackedSensGram_offGauge_sandwich`,
  `stackedSensGram_quotient_sandwich`, `restrictedStackedSensGram`,
  `restrictedStackedSensGram_loewner_sandwich`, `offGaugeCond`, `offGaugeCond_le`.
- `minSingularValue_condJacobianCLM_pos`, `restrictedCondJacobianCLM`,
  `minSingularValue_restrictedCondJacobianCLM_ge`, `minSingularValue_restrictedCondJacobianCLM_pos`.
- `exists_identifiability_witness`, `exists_quotient_identifiability_rankDeficient_witness`.

## Source correspondence
- `sections/t1_identifiability.tex` (1–147): Theorem 4.1 (`thm:T1`), Proposition 4.4, quotient and
  off-gauge spectral sandwich, condition number bound, and Remark on spectral scale.
- `sections/preliminaries.tex` (63–66, 211–220): `lambdaMinPos` on `offGaugeSubspace` and
  quotient-space parameterization domain.
-/

public section
namespace Papers.arxiv_2608_13201

open Matrix
open scoped InnerProductSpace MatrixOrder

local notation:max "Mat" K:max => Matrix (Fin K) (Fin K) ℝ

variable {L F K : ℕ} {a b : Fin K → ℝ} {ε : ℝ} {Φ : Fin F → Mat K} {θ θ' v : ParamSpace F}

private theorem vecMin_pos_of_pair (hab : IsPositiveMarginalPair a b) : 0 < vecMin a :=
  (isPositiveMarginalPair_iff.mp hab).1.vecMin_pos

private theorem vecMax_pos_of_pair (hab : IsPositiveMarginalPair a b) : 0 < vecMax a := by
  have hK : 0 < K := IsPositiveMarginalPair.pos_K hab
  exact lt_of_lt_of_le (vecMin_pos_of_pair hab)
    ((vecMin_le a ⟨0, hK⟩).trans (le_vecMax a ⟨0, hK⟩))

private theorem nonempty_fin_finrank {S : Submodule ℝ (ParamSpace F)} (hS : S ≠ ⊥) :
    Nonempty (Fin (Module.finrank ℝ S)) :=
  Fin.pos_iff_nonempty.mp (Nat.pos_iff_ne_zero.mpr (mt Submodule.finrank_eq_zero.mp hS))

private theorem isEmpty_fin_finrank {S : Submodule ℝ (ParamSpace F)} (hS : S = ⊥) :
    IsEmpty (Fin (Module.finrank ℝ S)) := by
  rw [Submodule.finrank_eq_zero.mpr hS]
  exact Fin.isEmpty

private theorem posDef_lambdaMin_pos {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) : 0 < A.lambdaMin := by
  obtain ⟨i, hi⟩ := hA.isHermitian.exists_eigenvalues_eq_lambdaMin
  exact hi ▸ hA.eigenvalues_pos i

private theorem smul_one_le_iff_mul_norm_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) (c : ℝ) :
    c • (1 : Matrix ι ι ℝ) ≤ M ↔
      ∀ x : EuclideanSpace ℝ ι, c * ‖x‖ ^ 2 ≤ ⟪x, M.toEuclideanLin x⟫_ℝ := by
  rw [Matrix.le_iff]
  refine ⟨fun h x ↦ ?_, fun h ↦ posSemidef_of_inner_nonneg (hM.sub (isSymm_one.smul c)) fun x ↦ ?_⟩
  · have hq := inner_nonneg_of_posSemidef h x
    rwa [map_sub, LinearMap.sub_apply, inner_sub_right, toEuclideanLin_smul_one,
      real_inner_smul_right, real_inner_self_eq_norm_sq, sub_nonneg] at hq
  · rw [map_sub, LinearMap.sub_apply, inner_sub_right, toEuclideanLin_smul_one,
      real_inner_smul_right, real_inner_self_eq_norm_sq, sub_nonneg]
    exact h x

private theorem le_smul_one_iff_inner_le_mul_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) (c : ℝ) :
    M ≤ c • (1 : Matrix ι ι ℝ) ↔
      ∀ x : EuclideanSpace ℝ ι, ⟪x, M.toEuclideanLin x⟫_ℝ ≤ c * ‖x‖ ^ 2 := by
  rw [Matrix.le_iff]
  refine ⟨fun h x ↦ ?_, fun h ↦ posSemidef_of_inner_nonneg ((isSymm_one.smul c).sub hM) fun x ↦ ?_⟩
  · have hq := inner_nonneg_of_posSemidef h x
    rwa [map_sub, LinearMap.sub_apply, inner_sub_right, toEuclideanLin_smul_one,
      real_inner_smul_right, real_inner_self_eq_norm_sq, sub_nonneg] at hq
  · rw [map_sub, LinearMap.sub_apply, inner_sub_right, toEuclideanLin_smul_one,
      real_inner_smul_right, real_inner_self_eq_norm_sq, sub_nonneg]
    exact h x

/-! ### 1. Quotient-Space Parameterization and Identifiability (`Theorem 4.1`) -/

/-- Two parameters induce the same conditional transition operator at fixed `ε > 0` iff their
difference belongs to `gaugeKernel Φ`. -/
theorem paramCondOp_eq_iff_sub_mem_gaugeKernel (Φ : Fin F → Mat K)
    (hab : IsPositiveMarginalPair a b) (hε : 0 < ε) (θ θ' : ParamSpace F) :
    paramCondOp Φ a b θ ε = paramCondOp Φ a b θ' ε ↔ θ - θ' ∈ gaugeKernel Φ := by
  rw [prop_eps_ident_iff hab hε hε, ← smul_sub]
  exact ⟨fun h ↦ by simpa [smul_smul, mul_inv_cancel₀ hε.ne'] using (gaugeKernel Φ).smul_mem ε h,
    fun h ↦ (gaugeKernel Φ).smul_mem ε⁻¹ h⟩

/-- Quotient-space conditional transition operator `[θ] ↦ Q_θ(a, b, ε)` on
`ParamSpace F ⧸ gaugeKernel Φ`. -/
noncomputable def quotParamCondOp (Φ : Fin F → Mat K) {a b : Fin K → ℝ} {ε : ℝ}
    (hab : IsPositiveMarginalPair a b) (hε : 0 < ε) :
    ParamSpace F ⧸ gaugeKernel Φ → Mat K :=
  Quotient.lift (fun θ : ParamSpace F ↦ paramCondOp Φ a b θ ε) fun θ θ' hrel ↦
    (paramCondOp_eq_iff_sub_mem_gaugeKernel Φ hab hε θ θ').mpr
      ((Submodule.quotientRel_def (gaugeKernel Φ)).mp hrel)

theorem quotParamCondOp_def (Φ : Fin F → Mat K) {a b : Fin K → ℝ} {ε : ℝ}
    (hab : IsPositiveMarginalPair a b) (hε : 0 < ε) :
    quotParamCondOp Φ hab hε = Quotient.lift (fun θ : ParamSpace F ↦ paramCondOp Φ a b θ ε)
      fun θ θ' hrel ↦ (paramCondOp_eq_iff_sub_mem_gaugeKernel Φ hab hε θ θ').mpr
        ((Submodule.quotientRel_def (gaugeKernel Φ)).mp hrel) := by rfl

@[simp, grind =] theorem quotParamCondOp_mk (Φ : Fin F → Mat K) {a b : Fin K → ℝ} {ε : ℝ}
    (hab : IsPositiveMarginalPair a b) (hε : 0 < ε) (θ : ParamSpace F) :
    quotParamCondOp Φ hab hε (Submodule.Quotient.mk θ) = paramCondOp Φ a b θ ε := by rfl

theorem quotParamCondOp_mkQ (Φ : Fin F → Mat K) {a b : Fin K → ℝ} {ε : ℝ}
    (hab : IsPositiveMarginalPair a b) (hε : 0 < ε) (θ : ParamSpace F) :
    quotParamCondOp Φ hab hε ((gaugeKernel Φ).mkQ θ) = paramCondOp Φ a b θ ε := by rfl

/-- **Theorem 4.1 (0) (Quotient-space identifiability)**: for positive marginals and `ε > 0`,
`quotParamCondOp Φ hab hε` is globally injective on `ParamSpace F ⧸ gaugeKernel Φ` without any
full-rank assumption. -/
theorem quotParamCondOp_injective (Φ : Fin F → Mat K) {a b : Fin K → ℝ} {ε : ℝ}
    (hab : IsPositiveMarginalPair a b) (hε : 0 < ε) :
    Function.Injective (quotParamCondOp Φ hab hε) := by
  intro q₁ q₂ h
  induction q₁ using Submodule.Quotient.induction_on with
  | H θ₁ =>
    induction q₂ using Submodule.Quotient.induction_on with
    | H θ₂ =>
      rw [quotParamCondOp_mk, quotParamCondOp_mk,
        paramCondOp_eq_iff_sub_mem_gaugeKernel Φ hab hε] at h
      exact (Submodule.Quotient.eq (gaugeKernel Φ)).mpr h

/-- **Theorem 4.1 (1) (Gauge invariance)**: adding any perturbation `Δθ ∈ gaugeKernel Φ` leaves
`paramCondOp` unchanged without any full-rank assumption. -/
theorem paramCondOp_add_mem_gaugeKernel (Φ : Fin F → Mat K) (hab : IsPositiveMarginalPair a b)
    (hε : 0 < ε) (θ : ParamSpace F) {Δθ : ParamSpace F} (hΔ : Δθ ∈ gaugeKernel Φ) :
    paramCondOp Φ a b (θ + Δθ) ε = paramCondOp Φ a b θ ε :=
  (paramCondOp_eq_iff_sub_mem_gaugeKernel Φ hab hε (θ + Δθ) θ).mpr (by simpa using hΔ)

private theorem matrix_rank_add_finrank_ker (A : Matrix (Fin F) (Fin F) ℝ) :
    A.rank + Module.finrank ℝ (LinearMap.ker A.toEuclideanLin) = F := by
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin, LinearMap.finrank_range_add_finrank_ker,
    finrank_euclideanSpace_fin]

private theorem matrix_rank_eq_iff_ker_eq_bot (A : Matrix (Fin F) (Fin F) ℝ) :
    A.rank = F ↔ LinearMap.ker A.toEuclideanLin = ⊥ := by
  have h := matrix_rank_add_finrank_ker A
  rw [← Submodule.finrank_eq_zero (R := ℝ) (M := ParamSpace F)]
  exact ⟨fun hr ↦ by rw [hr] at h; exact Nat.add_left_cancel h,
    fun hk ↦ by rw [hk, add_zero] at h; exact h⟩

/-- Kernel of `(cleanedGram Φ).toEuclideanLin` equals `gaugeKernel Φ`. -/
theorem ker_cleanedGram_toEuclideanLin (Φ : Fin F → Mat K) :
    LinearMap.ker (cleanedGram Φ).toEuclideanLin = gaugeKernel Φ := by
  rcases eq_or_ne K 0 with rfl | hK
  · ext v
    have hmem : v ∈ gaugeKernel Φ :=
      mem_gaugeKernel_iff.mpr (mem_gaugeSubspace_iff.mpr ⟨0, 0, fun i ↦ i.elim0⟩)
    have hgram : cleanedGram Φ = 0 := by ext k k'; simp [cleanedGram_apply, frobInner_eq_sum]
    have hlin : (cleanedGram Φ).toEuclideanLin v = 0 := by ext k; simp [hgram]
    simp [hmem, hlin]
  · have : NeZero K := ⟨hK⟩
    ext v
    exact (mem_gaugeKernel_iff_toEuclideanLin_eq_zero (Φ := Φ)).symm

/-- Full rank `(cleanedGram Φ).rank = F` is equivalent to `IsFullRankOffGauge Φ`. -/
theorem cleanedGram_rank_eq_iff_isFullRankOffGauge (Φ : Fin F → Mat K) :
    (cleanedGram Φ).rank = F ↔ IsFullRankOffGauge Φ := by
  rw [matrix_rank_eq_iff_ker_eq_bot, ker_cleanedGram_toEuclideanLin, isFullRankOffGauge_iff]

/-- Positive definiteness of `cleanedGram Φ` is equivalent to full rank
`(cleanedGram Φ).rank = F`. -/
theorem cleanedGram_posDef_iff_rank_eq (Φ : Fin F → Mat K) :
    (cleanedGram Φ).PosDef ↔ (cleanedGram Φ).rank = F := by
  rcases eq_or_ne K 0 with rfl | hK
  · have hgram : cleanedGram Φ = 0 := by ext k k'; simp [cleanedGram_apply, frobInner_eq_sum]
    rw [hgram, Matrix.rank_zero, eq_comm, Matrix.posDef_iff_dotProduct_mulVec]
    rcases eq_or_ne F 0 with rfl | hF
    · exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨isHermitian_zero,
        fun x hx0 ↦ (hx0 (Subsingleton.elim _ _)).elim⟩⟩
    · refine ⟨fun ⟨_, hpos⟩ ↦ False.elim ?_, fun h ↦ (hF h).elim⟩
      have hx0 : (fun _ : Fin F ↦ (1 : ℝ)) ≠ 0 := fun h ↦
        one_ne_zero (congr_fun h ⟨0, Nat.pos_of_ne_zero hF⟩)
      simpa using hpos hx0
  · have : NeZero K := ⟨hK⟩
    rw [cleanedGram_posDef_iff, cleanedGram_rank_eq_iff_isFullRankOffGauge]

/-- Dimension bound `F ≤ (K - 1) ^ 2` whenever `(cleanedGram Φ).rank = F`. -/
theorem le_sq_sub_one_of_rank_cleanedGram_eq {Φ : Fin F → Mat K}
    (h : (cleanedGram Φ).rank = F) : F ≤ (K - 1) ^ 2 := by
  rcases eq_or_ne K 0 with rfl | hK
  · have hgram : cleanedGram Φ = 0 := by ext k k'; simp [cleanedGram_apply, frobInner_eq_sum]
    rw [hgram, Matrix.rank_zero, eq_comm] at h; omega
  · have : NeZero K := ⟨hK⟩
    exact le_sq_sub_one_of_isFullRankOffGauge ((cleanedGram_rank_eq_iff_isFullRankOffGauge Φ).mp h)

/-- Original-space identifiability is equivalent to `IsFullRankOffGauge Φ`. -/
theorem paramCondOp_injective_iff_isFullRankOffGauge (Φ : Fin F → Mat K)
    (hab : IsPositiveMarginalPair a b) (hε : 0 < ε) :
    Function.Injective (fun θ ↦ paramCondOp Φ a b θ ε) ↔ IsFullRankOffGauge Φ := by
  rw [isFullRankOffGauge_iff, Submodule.eq_bot_iff]
  refine ⟨fun hinj v hv ↦ hinj ?_, fun hbot θ θ' hQ ↦ ?_⟩
  · exact (paramCondOp_eq_iff_sub_mem_gaugeKernel Φ hab hε v 0).mpr (by simpa using hv)
  · exact sub_eq_zero.mp (hbot _ ((paramCondOp_eq_iff_sub_mem_gaugeKernel Φ hab hε θ θ').mp hQ))

/-- **Theorem 4.1 (2) (Original-space identifiability)**: on `ParamSpace F`, `θ ↦ Q_θ(a, b, ε)`
is injective if and only if `(cleanedGram Φ).rank = F`. -/
theorem paramCondOp_injective_iff_fullRank (Φ : Fin F → Mat K)
    (hab : IsPositiveMarginalPair a b) (hε : 0 < ε) :
    Function.Injective (fun θ ↦ paramCondOp Φ a b θ ε) ↔ (cleanedGram Φ).rank = F :=
  (paramCondOp_injective_iff_isFullRankOffGauge Φ hab hε).trans
    (cleanedGram_rank_eq_iff_isFullRankOffGauge Φ).symm

/-! ### 2. Stacked Multi-Marginal Sensitivity Gram Matrix (`Proposition 4.4`) -/

/-- Stacked multi-marginal sensitivity Gram matrix `S_L = ∑_{l=1}^L J^(l)ᵀ J^(l)`. -/
noncomputable def stackedSensGram (Φ : Fin F → Mat K) (a b : Fin L → Fin K → ℝ)
    (θ : ParamSpace F) (ε : ℝ) : Matrix (Fin F) (Fin F) ℝ :=
  ∑ l : Fin L, opGramMat (condJacobianCLM Φ (a l) (b l) θ ε)

theorem stackedSensGram_def (Φ : Fin F → Mat K) (a b : Fin L → Fin K → ℝ)
    (θ : ParamSpace F) (ε : ℝ) :
    stackedSensGram Φ a b θ ε = ∑ l : Fin L, opGramMat (condJacobianCLM Φ (a l) (b l) θ ε) :=
  by rfl

theorem stackedSensGram_isSymm (Φ : Fin F → Mat K) (a b : Fin L → Fin K → ℝ)
    (θ : ParamSpace F) (ε : ℝ) : (stackedSensGram Φ a b θ ε).IsSymm := by
  rw [stackedSensGram_def, IsSymm, transpose_sum]
  exact Finset.sum_congr rfl fun l _ ↦ opGramMat_isSymm _

theorem stackedSensGram_posSemidef (Φ : Fin F → Mat K) (a b : Fin L → Fin K → ℝ)
    (θ : ParamSpace F) (ε : ℝ) : (stackedSensGram Φ a b θ ε).PosSemidef := by
  rw [stackedSensGram_def]
  exact Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂) PosSemidef.zero
    fun l _ ↦ opGramMat_posSemidef _

private theorem toEuclideanLin_sum {ι : Type*} (s : Finset ι)
    (M : ι → Matrix (Fin F) (Fin F) ℝ) (x : ParamSpace F) :
    (∑ i ∈ s, M i).toEuclideanLin x = ∑ i ∈ s, (M i).toEuclideanLin x := by
  classical
  induction s using Finset.induction with
  | empty => ext j; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    ext j; simp [Matrix.toLpLin_apply]

theorem inner_stackedSensGram_toEuclideanLin (Φ : Fin F → Mat K) (a b : Fin L → Fin K → ℝ)
    (θ : ParamSpace F) (ε : ℝ) (v w : ParamSpace F) :
    ⟪v, (stackedSensGram Φ a b θ ε).toEuclideanLin w⟫_ℝ =
      ∑ l : Fin L, ⟪condJacobianCLM Φ (a l) (b l) θ ε v,
        condJacobianCLM Φ (a l) (b l) θ ε w⟫_ℝ := by
  rw [stackedSensGram_def, toEuclideanLin_sum, inner_sum]
  exact Finset.sum_congr rfl fun l _ ↦ inner_opGramMat_toEuclideanLin _ v w

theorem inner_stackedSensGram_toEuclideanLin_self (Φ : Fin F → Mat K)
    (a b : Fin L → Fin K → ℝ) (θ : ParamSpace F) (ε : ℝ) (v : ParamSpace F) :
    ⟪v, (stackedSensGram Φ a b θ ε).toEuclideanLin v⟫_ℝ =
      ∑ l : Fin L, ‖condJacobianCLM Φ (a l) (b l) θ ε v‖ ^ 2 := by
  rw [inner_stackedSensGram_toEuclideanLin]
  exact Finset.sum_congr rfl fun l _ ↦ real_inner_self_eq_norm_sq _

/-- For each positive marginal pair `(a, b)`, the kernel of `condJacobianCLM Φ a b θ ε` equals
`gaugeKernel Φ`. -/
theorem ker_condJacobianCLM_eq_gaugeKernel (Φ : Fin F → Mat K)
    (hab : IsPositiveMarginalPair a b) (hε : 0 < ε) (θ : ParamSpace F) :
    LinearMap.ker (condJacobianCLM Φ a b θ ε).toLinearMap = gaugeKernel Φ := by
  have := hab.neZero_K
  ext v
  rw [LinearMap.mem_ker, ← norm_eq_zero,
    mem_gaugeKernel_iff, ← tangentProj_eq_zero_iff, ← frobNorm_eq_zero_iff]
  change ‖condJacobianCLM Φ a b θ ε v‖ = 0 ↔ _
  obtain ⟨hlo, hhi⟩ := norm_condJacobianCLM_sandwich Φ hab hε θ v
  have hmin_pos := planMin_sinkhornPlan_pos (paramCost Φ θ) hab hε
  refine ⟨fun h0 ↦ le_antisymm ?_ (frobNorm_nonneg _), fun h0 ↦ le_antisymm ?_ (norm_nonneg _)⟩
  · rw [h0] at hlo
    exact nonpos_of_mul_nonpos_right hlo (div_pos hmin_pos (mul_pos (vecMax_pos_of_pair hab) hε))
  · rw [h0, mul_zero] at hhi; exact hhi

theorem ker_opGramMat_toEuclideanLin {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (L : EuclideanSpace ℝ ι →L[ℝ] E) :
    LinearMap.ker (opGramMat L).toEuclideanLin = LinearMap.ker L.toLinearMap := by
  ext v
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  change (opGramMat L).toEuclideanLin v = 0 ↔ L v = 0
  refine ⟨fun h0 ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp ?_),
    fun h0 ↦ ext_inner_left ℝ fun w ↦ by rw [inner_opGramMat_toEuclideanLin, h0, inner_zero_right,
      inner_zero_right]⟩
  rw [← real_inner_self_eq_norm_sq, ← inner_opGramMat_toEuclideanLin, h0, inner_zero_right]

theorem opGramMat_condJacobianCLM_mulVec_eq_zero_iff (Φ : Fin F → Mat K)
    (hab : IsPositiveMarginalPair a b) (hε : 0 < ε) (θ v : ParamSpace F) :
    opGramMat (condJacobianCLM Φ a b θ ε) *ᵥ v.ofLp = 0 ↔ v ∈ gaugeKernel Φ := by
  rw [← ker_condJacobianCLM_eq_gaugeKernel Φ hab hε θ, ← ker_opGramMat_toEuclideanLin,
    LinearMap.mem_ker]
  exact ⟨fun h ↦ WithLp.ofLp_injective 2 (by simpa [Matrix.toLpLin_apply] using h),
    fun h ↦ by simpa [Matrix.toLpLin_apply] using congr_arg WithLp.ofLp h⟩

theorem opGramMat_condJacobianCLM_mulVec_eq_zero_iff' (Φ : Fin F → Mat K)
    (hab : IsPositiveMarginalPair a b) (hε : 0 < ε) (θ : ParamSpace F) (x : Fin F → ℝ) :
    opGramMat (condJacobianCLM Φ a b θ ε) *ᵥ x = 0 ↔ WithLp.toLp 2 x ∈ gaugeKernel Φ := by
  simpa using opGramMat_condJacobianCLM_mulVec_eq_zero_iff Φ hab hε θ (WithLp.toLp 2 x)

/-- **Proposition 4.4 (Kernel invariance in `L`)**: for `0 < L` and positive marginal pairs, the
kernel of `(stackedSensGram Φ a b θ ε).toEuclideanLin` equals `gaugeKernel Φ`,
  independent of `L`. -/
theorem ker_stackedSensGram_eq_gaugeKernel (Φ : Fin F → Mat K) {a b : Fin L → Fin K → ℝ}
    (hab : ∀ l, IsPositiveMarginalPair (a l) (b l)) (hε : 0 < ε) (hL : 0 < L)
    (θ : ParamSpace F) :
    LinearMap.ker (stackedSensGram Φ a b θ ε).toEuclideanLin = gaugeKernel Φ := by
  ext v; rw [LinearMap.mem_ker]
  refine ⟨fun hv ↦ ?_, fun hv ↦ ext_inner_left ℝ fun w ↦ ?_⟩
  · have hsum : ∑ l : Fin L, ‖condJacobianCLM Φ (a l) (b l) θ ε v‖ ^ 2 = 0 := by
      rw [← inner_stackedSensGram_toEuclideanLin_self, hv, inner_zero_right]
    let l₀ : Fin L := ⟨0, hL⟩
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ sq_nonneg _).mp hsum l₀
      (Finset.mem_univ l₀)
    rw [← ker_condJacobianCLM_eq_gaugeKernel Φ (hab l₀) hε θ, LinearMap.mem_ker]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  · rw [inner_stackedSensGram_toEuclideanLin, inner_zero_right]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hj0 : condJacobianCLM Φ (a l) (b l) θ ε v = 0 := by
      have hmem : v ∈ LinearMap.ker (condJacobianCLM Φ (a l) (b l) θ ε).toLinearMap := by
        rw [ker_condJacobianCLM_eq_gaugeKernel Φ (hab l) hε θ]; exact hv
      exact LinearMap.mem_ker.mp hmem
    rw [hj0, inner_zero_right]

/-- **Proposition 4.4 (Rank invariance in `L`)**: for every `L ≥ 1` and positive marginal pairs,
`(stackedSensGram Φ a b θ ε).rank = (cleanedGram Φ).rank`. -/
theorem rank_stackedSensGram_eq (Φ : Fin F → Mat K) {a b : Fin L → Fin K → ℝ}
    (hab : ∀ l, IsPositiveMarginalPair (a l) (b l)) (hε : 0 < ε) (hL : 0 < L)
    (θ : ParamSpace F) :
    (stackedSensGram Φ a b θ ε).rank = (cleanedGram Φ).rank := by
  have h1 := matrix_rank_add_finrank_ker (stackedSensGram Φ a b θ ε)
  have h2 := matrix_rank_add_finrank_ker (cleanedGram Φ)
  rw [ker_stackedSensGram_eq_gaugeKernel Φ hab hε hL θ] at h1
  rw [ker_cleanedGram_toEuclideanLin Φ] at h2
  omega

theorem stackedSensGram_posDef_iff_fullRank (Φ : Fin F → Mat K) {a b : Fin L → Fin K → ℝ}
    (hab : ∀ l, IsPositiveMarginalPair (a l) (b l)) (hε : 0 < ε) (hL : 0 < L)
    (θ : ParamSpace F) :
    (stackedSensGram Φ a b θ ε).PosDef ↔ (cleanedGram Φ).rank = F := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hpos⟩ ↦ ?_, fun hrank ↦
    ⟨(stackedSensGram_posSemidef Φ a b θ ε).isHermitian, fun x hx0 ↦ ?_⟩⟩
  · rw [← rank_stackedSensGram_eq Φ hab hε hL θ, matrix_rank_eq_iff_ker_eq_bot,
      Submodule.eq_bot_iff]
    intro v hv; by_contra hv0
    have hlt := hpos (fun h ↦ hv0 (WithLp.ofLp_injective 2 h))
    rw [dotProduct_mulVec_eq_inner, WithLp.toLp_ofLp, LinearMap.mem_ker.mp hv,
      inner_zero_right] at hlt
    exact lt_irrefl 0 hlt
  · rw [dotProduct_mulVec_eq_inner]
    refine (inner_nonneg_of_posSemidef (stackedSensGram_posSemidef Φ a b θ ε)
      (WithLp.toLp 2 x)).lt_of_ne' fun h0 ↦ hx0 ?_
    have hsum : ∑ l : Fin L, ‖condJacobianCLM Φ (a l) (b l) θ ε (WithLp.toLp 2 x)‖ ^ 2 = 0 := by
      rw [← inner_stackedSensGram_toEuclideanLin_self, h0]
    let l₀ : Fin L := ⟨0, hL⟩
    have hl₀ := (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ sq_nonneg _).mp hsum l₀
      (Finset.mem_univ l₀)
    have hv_ker : WithLp.toLp 2 x ∈ gaugeKernel Φ := by
      rw [← ker_condJacobianCLM_eq_gaugeKernel Φ (hab l₀) hε θ, LinearMap.mem_ker]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hl₀)
    rw [isFullRankOffGauge_iff.mp ((cleanedGram_rank_eq_iff_isFullRankOffGauge Φ).mp hrank),
      Submodule.mem_bot] at hv_ker
    simpa using congr_arg WithLp.ofLp hv_ker

/-! ### 3. Off-Gauge Subspace, Positive Eigenvalue, Spectral Sandwich, and Condition Number -/

/-- Off-gauge orthogonal complement subspace `𝒱 = 𝒩_Φ^⊥ ⊆ ParamSpace F`. -/
noncomputable def offGaugeSubspace (Φ : Fin F → Mat K) : Submodule ℝ (ParamSpace F) :=
  (gaugeKernel Φ)ᗮ

theorem offGaugeSubspace_def (Φ : Fin F → Mat K) :
    offGaugeSubspace Φ = (gaugeKernel Φ)ᗮ := by rfl

theorem offGaugeSubspace_eq_top_of_isFullRankOffGauge {Φ : Fin F → Mat K}
    (h : IsFullRankOffGauge Φ) : offGaugeSubspace Φ = ⊤ := by
  rw [offGaugeSubspace_def, isFullRankOffGauge_iff.mp h, Submodule.bot_orthogonal_eq_top]

/-- Canonical orthonormal basis isometry of `offGaugeSubspace Φ`. -/
noncomputable def offGaugeBasisIsometry (Φ : Fin F → Mat K) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ (offGaugeSubspace Φ))) →ₗᵢ[ℝ] ParamSpace F :=
  (offGaugeSubspace Φ).subtypeₗᵢ.comp
    ((stdOrthonormalBasis ℝ (offGaugeSubspace Φ)).repr.symm.toLinearIsometry)

theorem range_offGaugeBasisIsometry (Φ : Fin F → Mat K) :
    LinearMap.range (offGaugeBasisIsometry Φ).toLinearMap = offGaugeSubspace Φ := by
  ext x
  simp only [offGaugeBasisIsometry, LinearIsometry.coe_toLinearMap, LinearIsometry.coe_comp,
    LinearMap.mem_range, Function.comp_apply, Submodule.coe_subtypeₗᵢ]
  exact ⟨fun ⟨_, h⟩ ↦ h ▸ Subtype.coe_prop _,
    fun hx ↦ ⟨(stdOrthonormalBasis ℝ (offGaugeSubspace Φ)).repr ⟨x, hx⟩, by simp⟩⟩

private noncomputable def restrictOffGaugeMat (Φ : Fin F → Mat K) (M : Matrix (Fin F) (Fin F) ℝ) :
    Matrix (Fin (Module.finrank ℝ (offGaugeSubspace Φ)))
      (Fin (Module.finrank ℝ (offGaugeSubspace Φ))) ℝ :=
  (Matrix.toEuclideanCLM (n := Fin (Module.finrank ℝ (offGaugeSubspace Φ))) (𝕜 := ℝ)).symm
    ((offGaugeBasisIsometry Φ).toContinuousLinearMap.adjoint.comp
      ((Matrix.toEuclideanCLM (n := Fin F) (𝕜 := ℝ) M).comp
        (offGaugeBasisIsometry Φ).toContinuousLinearMap))

private theorem inner_restrictOffGaugeMat (Φ : Fin F → Mat K) (M : Matrix (Fin F) (Fin F) ℝ)
    (w z : EuclideanSpace ℝ (Fin (Module.finrank ℝ (offGaugeSubspace Φ)))) :
    ⟪w, (restrictOffGaugeMat Φ M).toEuclideanLin z⟫_ℝ =
      ⟪offGaugeBasisIsometry Φ w, M.toEuclideanLin (offGaugeBasisIsometry Φ z)⟫_ℝ := by
  rw [← Matrix.toEuclideanCLM_apply, restrictOffGaugeMat,
    (Matrix.toEuclideanCLM (n := Fin (Module.finrank ℝ (offGaugeSubspace Φ)))
      (𝕜 := ℝ)).apply_symm_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    Matrix.toEuclideanCLM_apply]

private theorem restrictOffGaugeMat_isSymm (Φ : Fin F → Mat K) {M : Matrix (Fin F) (Fin F) ℝ}
    (hM : M.IsSymm) : (restrictOffGaugeMat Φ M).IsSymm := by
  rw [← Matrix.isHermitian_iff_isSymm]
  apply (Matrix.toEuclideanCLM (n := Fin (Module.finrank ℝ (offGaugeSubspace Φ)))
    (𝕜 := ℝ)).injective
  change Matrix.toEuclideanCLM (n := _) (𝕜 := ℝ) (restrictOffGaugeMat Φ M)ᴴ =
    Matrix.toEuclideanCLM (n := _) (𝕜 := ℝ) (restrictOffGaugeMat Φ M)
  have hMH : Mᴴ = M := Matrix.isHermitian_iff_isSymm.mpr hM
  rw [← Matrix.adjoint_toEuclideanCLM, restrictOffGaugeMat,
    (Matrix.toEuclideanCLM (n := _) (𝕜 := ℝ)).apply_symm_apply]
  simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    Matrix.adjoint_toEuclideanCLM, hMH, ContinuousLinearMap.comp_assoc]

/-- Restriction of `cleanedGram Φ` to `offGaugeSubspace Φ` in its canonical orthonormal basis. -/
noncomputable def restrictedCleanedGram (Φ : Fin F → Mat K) :
    Matrix (Fin (Module.finrank ℝ (offGaugeSubspace Φ)))
      (Fin (Module.finrank ℝ (offGaugeSubspace Φ))) ℝ :=
  restrictOffGaugeMat Φ (cleanedGram Φ)

theorem inner_restrictedCleanedGram_toEuclideanLin (Φ : Fin F → Mat K)
    (w z : EuclideanSpace ℝ (Fin (Module.finrank ℝ (offGaugeSubspace Φ)))) :
    ⟪w, (restrictedCleanedGram Φ).toEuclideanLin z⟫_ℝ =
      ⟪offGaugeBasisIsometry Φ w, (cleanedGram Φ).toEuclideanLin (offGaugeBasisIsometry Φ z)⟫_ℝ :=
  inner_restrictOffGaugeMat Φ (cleanedGram Φ) w z

theorem restrictedCleanedGram_isSymm (Φ : Fin F → Mat K) :
    (restrictedCleanedGram Φ).IsSymm :=
  restrictOffGaugeMat_isSymm Φ (cleanedGram_isSymm Φ)

theorem restrictedCleanedGram_posSemidef (Φ : Fin F → Mat K) :
    (restrictedCleanedGram Φ).PosSemidef :=
  posSemidef_of_inner_nonneg (restrictedCleanedGram_isSymm Φ) fun z ↦ by
    rw [inner_restrictedCleanedGram_toEuclideanLin, inner_cleanedGram_toEuclideanLin]
    exact frobNormSq_nonneg _

theorem restrictedCleanedGram_posDef (Φ : Fin F → Mat K) (hV : offGaugeSubspace Φ ≠ ⊥) :
    (restrictedCleanedGram Φ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (restrictedCleanedGram_isSymm Φ), fun x hx0 ↦ ?_⟩
  let z := WithLp.toLp 2 x
  rw [dotProduct_mulVec_eq_inner, inner_restrictedCleanedGram_toEuclideanLin,
    inner_cleanedGram_toEuclideanLin]
  refine (frobNormSq_nonneg _).lt_of_ne' fun hsq0 ↦ hx0 ?_
  have hK0 : K ≠ 0 := by
    rintro rfl; apply hV; rw [offGaugeSubspace_def, eq_bot_iff]; intro v hv
    have hmem : v ∈ gaugeKernel Φ :=
      mem_gaugeKernel_iff.mpr (mem_gaugeSubspace_iff.mpr ⟨0, 0, fun i ↦ i.elim0⟩)
    exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp hv _ hmem)
  have : NeZero K := ⟨hK0⟩
  have hBz_mem : offGaugeBasisIsometry Φ z ∈ gaugeKernel Φ :=
    mem_gaugeKernel_iff.mpr (tangentProj_eq_zero_iff.mp (frobNormSq_eq_zero_iff.mp hsq0))
  have hBz0 : offGaugeBasisIsometry Φ z = 0 :=
    inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp (Subtype.coe_prop _) _ hBz_mem)
  exact congr_arg WithLp.ofLp ((offGaugeBasisIsometry Φ).injective (by simpa using hBz0))

/-- Smallest positive eigenvalue `λ_min^+(Σ)` of `cleanedGram Φ` on `offGaugeSubspace Φ`. -/
noncomputable def lambdaMinPos (Φ : Fin F → Mat K) : ℝ :=
  (restrictedCleanedGram Φ).lambdaMin

theorem lambdaMinPos_def (Φ : Fin F → Mat K) :
    lambdaMinPos Φ = (restrictedCleanedGram Φ).lambdaMin := by rfl

theorem lambdaMinPos_nonneg (Φ : Fin F → Mat K) : 0 ≤ lambdaMinPos Φ :=
  (restrictedCleanedGram_posSemidef Φ).lambdaMin_nonneg

theorem lambdaMinPos_pos (Φ : Fin F → Mat K) (hV : offGaugeSubspace Φ ≠ ⊥) :
    0 < lambdaMinPos Φ := by
  have := nonempty_fin_finrank hV
  exact posDef_lambdaMin_pos (restrictedCleanedGram_posDef Φ hV)

/-- Rayleigh quotient lower bound on `offGaugeSubspace Φ`:
`lambdaMinPos Φ * ‖v‖ ^ 2 ≤ ⟪v, (cleanedGram Φ).toEuclideanLin v⟫_ℝ`. -/
theorem lambdaMinPos_mul_norm_sq_le_inner (Φ : Fin F → Mat K) {v : ParamSpace F}
    (hv : v ∈ offGaugeSubspace Φ) :
    lambdaMinPos Φ * ‖v‖ ^ 2 ≤ ⟪v, (cleanedGram Φ).toEuclideanLin v⟫_ℝ := by
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  have hV : offGaugeSubspace Φ ≠ ⊥ := fun hbot ↦ hv0 (by simpa [hbot] using hv)
  have := nonempty_fin_finrank hV
  obtain ⟨z, hz⟩ : v ∈ LinearMap.range (offGaugeBasisIsometry Φ).toLinearMap :=
    (range_offGaugeBasisIsometry Φ).symm ▸ hv
  change offGaugeBasisIsometry Φ z = v at hz
  have hq := (smul_one_le_iff_mul_norm_sq_le (restrictedCleanedGram_isSymm Φ)
    (lambdaMinPos Φ)).mp (((restrictedCleanedGram_isSymm Φ).le_lambdaMin_iff_smul_one_le _).mp
      le_rfl) z
  have hnorm : ‖z‖ = ‖v‖ := by rw [← hz, (offGaugeBasisIsometry Φ).norm_map]
  rwa [inner_restrictedCleanedGram_toEuclideanLin, hz, hnorm] at hq

theorem lambdaMin_le_lambdaMinPos (Φ : Fin F → Mat K) (hV : offGaugeSubspace Φ ≠ ⊥) :
    (cleanedGram Φ).lambdaMin ≤ lambdaMinPos Φ := by
  have := nonempty_fin_finrank hV
  rcases eq_or_ne F 0 with rfl | hF
  · exact (hV (eq_bot_iff.mpr fun v _ ↦ Subsingleton.elim v 0)).elim
  have : Nonempty (Fin F) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hF)
  rw [lambdaMinPos_def, (restrictedCleanedGram_isSymm Φ).le_lambdaMin_iff_smul_one_le,
    smul_one_le_iff_mul_norm_sq_le (restrictedCleanedGram_isSymm Φ)]
  intro z
  rw [inner_restrictedCleanedGram_toEuclideanLin, ← (offGaugeBasisIsometry Φ).norm_map z]
  exact (smul_one_le_iff_mul_norm_sq_le (cleanedGram_isSymm Φ) (cleanedGram Φ).lambdaMin).mp
    (((cleanedGram_isSymm Φ).le_lambdaMin_iff_smul_one_le _).mp le_rfl) _

/-- Under `IsFullRankOffGauge Φ`, `lambdaMinPos Φ` coincides with `(cleanedGram Φ).lambdaMin`. -/
theorem lambdaMinPos_eq_lambdaMin_of_fullRank {Φ : Fin F → Mat K}
    (hfull : IsFullRankOffGauge Φ) : lambdaMinPos Φ = (cleanedGram Φ).lambdaMin := by
  rcases eq_or_ne F 0 with rfl | hF
  · have := isEmpty_fin_finrank (S := offGaugeSubspace Φ)
      (eq_bot_iff.mpr fun v _ ↦ Subsingleton.elim v 0)
    rw [lambdaMinPos_def, Matrix.lambdaMin_empty, Matrix.lambdaMin_empty]
  have : Nonempty (Fin F) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hF)
  have htop : offGaugeSubspace Φ = ⊤ := offGaugeSubspace_eq_top_of_isFullRankOffGauge hfull
  have hV : offGaugeSubspace Φ ≠ ⊥ := by rw [htop]; exact top_ne_bot
  refine le_antisymm ?_ (lambdaMin_le_lambdaMinPos Φ hV)
  rw [(cleanedGram_isSymm Φ).le_lambdaMin_iff_smul_one_le,
    smul_one_le_iff_mul_norm_sq_le (cleanedGram_isSymm Φ)]
  exact fun v ↦ lambdaMinPos_mul_norm_sq_le_inner Φ (htop ▸ Submodule.mem_top)

theorem exists_unit_mem_offGaugeSubspace_inner_eq_lambdaMinPos (Φ : Fin F → Mat K)
    (hV : offGaugeSubspace Φ ≠ ⊥) :
    ∃ v ∈ offGaugeSubspace Φ, ‖v‖ = 1 ∧
      ⟪v, (cleanedGram Φ).toEuclideanLin v⟫_ℝ = lambdaMinPos Φ := by
  have := nonempty_fin_finrank hV
  have hH : (restrictedCleanedGram Φ).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (restrictedCleanedGram_isSymm Φ)
  obtain ⟨i, hi⟩ := hH.exists_eigenvalues_eq_lambdaMin
  let z := hH.eigenvectorBasis i
  refine ⟨offGaugeBasisIsometry Φ z, Subtype.coe_prop _, by simp [z], ?_⟩
  have heig := hH.eigenvalues_eq i
  simp only [RCLike.re_to_real] at heig
  rw [dotProduct_mulVec_eq_inner, WithLp.toLp_ofLp] at heig
  rw [← inner_restrictedCleanedGram_toEuclideanLin]
  change ⟪hH.eigenvectorBasis i, (restrictedCleanedGram Φ).toEuclideanLin
    (hH.eigenvectorBasis i)⟫_ℝ = lambdaMinPos Φ
  rw [← heig, hi, lambdaMinPos_def]

/-- Lower off-gauge spectral envelope `m_l^+ = (π_min / (a_max * ε))^2 * λ_min^+(Σ)`. -/
noncomputable def marginalLowerEnvelope (Φ : Fin F → Mat K) (a b : Fin K → ℝ)
    (θ : ParamSpace F) (ε : ℝ) : ℝ :=
  (planMin (sinkhornPlan (paramCost Φ θ) a b ε) / (vecMax a * ε)) ^ 2 * lambdaMinPos Φ

/-- Upper off-gauge spectral envelope `M_l^+ = (π_max / (a_min * ε))^2 * λ_max(Σ)`. -/
noncomputable def marginalUpperEnvelope (Φ : Fin F → Mat K) (a b : Fin K → ℝ)
    (θ : ParamSpace F) (ε : ℝ) : ℝ :=
  (planMax (sinkhornPlan (paramCost Φ θ) a b ε) / (vecMin a * ε)) ^ 2 * (cleanedGram Φ).lambdaMax

theorem marginalLowerEnvelope_def (Φ : Fin F → Mat K) (a b : Fin K → ℝ)
    (θ : ParamSpace F) (ε : ℝ) : marginalLowerEnvelope Φ a b θ ε =
      (planMin (sinkhornPlan (paramCost Φ θ) a b ε) / (vecMax a * ε)) ^ 2 * lambdaMinPos Φ :=
  by rfl

theorem marginalUpperEnvelope_def (Φ : Fin F → Mat K) (a b : Fin K → ℝ)
    (θ : ParamSpace F) (ε : ℝ) : marginalUpperEnvelope Φ a b θ ε =
      (planMax (sinkhornPlan (paramCost Φ θ) a b ε) / (vecMin a * ε)) ^ 2 *
        (cleanedGram Φ).lambdaMax := by rfl

theorem marginalLowerEnvelope_nonneg (Φ : Fin F → Mat K) (a b : Fin K → ℝ)
    (θ : ParamSpace F) (ε : ℝ) : 0 ≤ marginalLowerEnvelope Φ a b θ ε :=
  mul_nonneg (sq_nonneg _) (lambdaMinPos_nonneg Φ)

theorem marginalUpperEnvelope_nonneg (Φ : Fin F → Mat K) (a b : Fin K → ℝ)
    (θ : ParamSpace F) (ε : ℝ) : 0 ≤ marginalUpperEnvelope Φ a b θ ε :=
  mul_nonneg (sq_nonneg _) (cleanedGram_posSemidef Φ).lambdaMax_nonneg

theorem marginalLowerEnvelope_pos (Φ : Fin F → Mat K) (hab : IsPositiveMarginalPair a b)
    (hε : 0 < ε) (hV : offGaugeSubspace Φ ≠ ⊥) (θ : ParamSpace F) :
    0 < marginalLowerEnvelope Φ a b θ ε := by
  have := hab.neZero_K
  exact mul_pos (sq_pos_of_pos (div_pos (planMin_sinkhornPlan_pos (paramCost Φ θ) hab hε)
    (mul_pos (vecMax_pos_of_pair hab) hε))) (lambdaMinPos_pos Φ hV)

theorem marginalUpperEnvelope_pos (Φ : Fin F → Mat K) (hab : IsPositiveMarginalPair a b)
    (hε : 0 < ε) (hV : offGaugeSubspace Φ ≠ ⊥) (θ : ParamSpace F) :
    0 < marginalUpperEnvelope Φ a b θ ε := by
  have hK : 0 < K := IsPositiveMarginalPair.pos_K hab
  have hmin_pos := planMin_sinkhornPlan_pos (paramCost Φ θ) hab hε
  have hmax_pos : 0 < planMax (sinkhornPlan (paramCost Φ θ) a b ε) := lt_of_lt_of_le hmin_pos
    ((matMin_le _ ⟨0, hK⟩ ⟨0, hK⟩).trans (le_matMax _ ⟨0, hK⟩ ⟨0, hK⟩))
  obtain ⟨v, _, hvnorm, hvin⟩ := exists_unit_mem_offGaugeSubspace_inner_eq_lambdaMinPos Φ hV
  rcases eq_or_ne F 0 with rfl | hF
  · exact (hV (eq_bot_iff.mpr fun w _ ↦ Subsingleton.elim w 0)).elim
  have : Nonempty (Fin F) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hF)
  have hlmax_pos : 0 < (cleanedGram Φ).lambdaMax := by
    have hle := (le_smul_one_iff_inner_le_mul_norm_sq (cleanedGram_isSymm Φ) _).mp
      (((cleanedGram_isSymm Φ).lambdaMax_le_iff_le_smul_one _).mp le_rfl) v
    rw [hvin, hvnorm, one_pow, mul_one] at hle
    exact lt_of_lt_of_le (lambdaMinPos_pos Φ hV) hle
  exact mul_pos (sq_pos_of_pos (div_pos hmax_pos (mul_pos (vecMin_pos_of_pair hab) hε)))
    hlmax_pos

private theorem opGramMat_condJacobianCLM_sandwich (Φ : Fin F → Mat K)
    (hab : IsPositiveMarginalPair a b) (hε : 0 < ε) (θ : ParamSpace F) {v : ParamSpace F}
    (hv : v ∈ offGaugeSubspace Φ) :
    marginalLowerEnvelope Φ a b θ ε * ‖v‖ ^ 2 ≤
        ⟪v, (opGramMat (condJacobianCLM Φ a b θ ε)).toEuclideanLin v⟫_ℝ ∧
      ⟪v, (opGramMat (condJacobianCLM Φ a b θ ε)).toEuclideanLin v⟫_ℝ ≤
        marginalUpperEnvelope Φ a b θ ε * ‖v‖ ^ 2 := by
  have := hab.neZero_K
  rw [inner_opGramMat_toEuclideanLin, real_inner_self_eq_norm_sq]
  obtain ⟨hlo, hhi⟩ := norm_condJacobianCLM_sandwich Φ hab hε θ v
  set π_θ := sinkhornPlan (paramCost Φ θ) a b ε
  have hmin_pos := planMin_sinkhornPlan_pos (paramCost Φ θ) hab hε
  refine ⟨?_, ?_⟩
  · have hsq : (planMin π_θ / (vecMax a * ε)) ^ 2 * frobNormSq (tangentProj (paramCost Φ v)) ≤
        ‖condJacobianCLM Φ a b θ ε v‖ ^ 2 := by
      rw [← sq_frobNorm, ← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (div_pos hmin_pos
        (mul_pos (vecMax_pos_of_pair hab) hε)).le (frobNorm_nonneg _)) hlo 2
    rw [← inner_cleanedGram_toEuclideanLin] at hsq
    calc marginalLowerEnvelope Φ a b θ ε * ‖v‖ ^ 2
        = (planMin π_θ / (vecMax a * ε)) ^ 2 * (lambdaMinPos Φ * ‖v‖ ^ 2) := by
          rw [marginalLowerEnvelope_def]; ring
      _ ≤ (planMin π_θ / (vecMax a * ε)) ^ 2 * ⟪v, (cleanedGram Φ).toEuclideanLin v⟫_ℝ :=
          mul_le_mul_of_nonneg_left (lambdaMinPos_mul_norm_sq_le_inner Φ hv) (sq_nonneg _)
      _ ≤ ‖condJacobianCLM Φ a b θ ε v‖ ^ 2 := hsq
  · have hsq : ‖condJacobianCLM Φ a b θ ε v‖ ^ 2 ≤
        (planMax π_θ / (vecMin a * ε)) ^ 2 * frobNormSq (tangentProj (paramCost Φ v)) := by
      rw [← sq_frobNorm, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hhi 2
    rw [← inner_cleanedGram_toEuclideanLin] at hsq
    rcases eq_or_ne F 0 with rfl | hF
    · simp [Subsingleton.elim v 0]
    have : Nonempty (Fin F) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hF)
    have hlmax := (le_smul_one_iff_inner_le_mul_norm_sq (cleanedGram_isSymm Φ) _).mp
      (((cleanedGram_isSymm Φ).lambdaMax_le_iff_le_smul_one _).mp le_rfl) v
    calc ‖condJacobianCLM Φ a b θ ε v‖ ^ 2
        ≤ (planMax π_θ / (vecMin a * ε)) ^ 2 * ⟪v, (cleanedGram Φ).toEuclideanLin v⟫_ℝ := hsq
      _ ≤ (planMax π_θ / (vecMin a * ε)) ^ 2 * ((cleanedGram Φ).lambdaMax * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hlmax (sq_nonneg _)
      _ = marginalUpperEnvelope Φ a b θ ε * ‖v‖ ^ 2 := by
          rw [marginalUpperEnvelope_def]; ring

/-- **Off-gauge spectral sandwich**: for all `v ∈ offGaugeSubspace Φ`,
`(∑ l, m_l^+) * ‖v‖ ^ 2 ≤ ⟪v, (stackedSensGram Φ a b θ ε).toEuclideanLin v⟫_ℝ ≤
  (∑ l, M_l^+) * ‖v‖ ^ 2`. -/
theorem stackedSensGram_offGauge_sandwich (Φ : Fin F → Mat K) {a b : Fin L → Fin K → ℝ}
    (hab : ∀ l, IsPositiveMarginalPair (a l) (b l)) (hε : 0 < ε) (θ : ParamSpace F)
    {v : ParamSpace F} (hv : v ∈ offGaugeSubspace Φ) :
    (∑ l : Fin L, marginalLowerEnvelope Φ (a l) (b l) θ ε) * ‖v‖ ^ 2 ≤
        ⟪v, (stackedSensGram Φ a b θ ε).toEuclideanLin v⟫_ℝ ∧
      ⟪v, (stackedSensGram Φ a b θ ε).toEuclideanLin v⟫_ℝ ≤
        (∑ l : Fin L, marginalUpperEnvelope Φ (a l) (b l) θ ε) * ‖v‖ ^ 2 := by
  rw [stackedSensGram_def, toEuclideanLin_sum, inner_sum, Finset.sum_mul, Finset.sum_mul]
  exact ⟨Finset.sum_le_sum fun l _ ↦ (opGramMat_condJacobianCLM_sandwich Φ (hab l) hε θ hv).1,
    Finset.sum_le_sum fun l _ ↦ (opGramMat_condJacobianCLM_sandwich Φ (hab l) hε θ hv).2⟩

/-- **Quotient-space spectral sandwich** via `Submodule.quotientEquivOrthogonal` on
`ParamSpace F ⧸ gaugeKernel Φ`. -/
theorem stackedSensGram_quotient_sandwich (Φ : Fin F → Mat K) {a b : Fin L → Fin K → ℝ}
    (hab : ∀ l, IsPositiveMarginalPair (a l) (b l)) (hε : 0 < ε) (θ : ParamSpace F)
    (q : ParamSpace F ⧸ gaugeKernel Φ) :
    let v : ParamSpace F := ((gaugeKernel Φ).quotientEquivOrthogonal q : ParamSpace F)
    (∑ l : Fin L, marginalLowerEnvelope Φ (a l) (b l) θ ε) * ‖q‖ ^ 2 ≤
        ⟪v, (stackedSensGram Φ a b θ ε).toEuclideanLin v⟫_ℝ ∧
      ⟪v, (stackedSensGram Φ a b θ ε).toEuclideanLin v⟫_ℝ ≤
        (∑ l : Fin L, marginalUpperEnvelope Φ (a l) (b l) θ ε) * ‖q‖ ^ 2 := by
  intro v
  have hv_norm : ‖v‖ = ‖q‖ := (gaugeKernel Φ).quotientEquivOrthogonal.norm_map q
  have h := stackedSensGram_offGauge_sandwich Φ hab hε θ
    (Subtype.coe_prop ((gaugeKernel Φ).quotientEquivOrthogonal q))
  change _ ≤ ⟪v, _⟫_ℝ ∧ ⟪v, _⟫_ℝ ≤ _ at h
  rwa [hv_norm] at h

theorem stackedSensGram_quotient_sandwich_mk (Φ : Fin F → Mat K) {a b : Fin L → Fin K → ℝ}
    (hab : ∀ l, IsPositiveMarginalPair (a l) (b l)) (hε : 0 < ε) (hL : 0 < L)
    (θ θ₀ : ParamSpace F) :
    (∑ l : Fin L, marginalLowerEnvelope Φ (a l) (b l) θ ε) *
        ‖(Submodule.Quotient.mk θ₀ : ParamSpace F ⧸ gaugeKernel Φ)‖ ^ 2 ≤
        ⟪θ₀, (stackedSensGram Φ a b θ ε).toEuclideanLin θ₀⟫_ℝ ∧
      ⟪θ₀, (stackedSensGram Φ a b θ ε).toEuclideanLin θ₀⟫_ℝ ≤
        (∑ l : Fin L, marginalUpperEnvelope Φ (a l) (b l) θ ε) *
          ‖(Submodule.Quotient.mk θ₀ : ParamSpace F ⧸ gaugeKernel Φ)‖ ^ 2 := by
  set q : ParamSpace F ⧸ gaugeKernel Φ := Submodule.Quotient.mk θ₀
  let v : ParamSpace F := ((gaugeKernel Φ).quotientEquivOrthogonal q : ParamSpace F)
  have hmk_eq : (Submodule.Quotient.mk v : ParamSpace F ⧸ gaugeKernel Φ) = q := by
    have hsymm := (gaugeKernel Φ).quotientEquivOrthogonal_symm_eq_mk v
      (Subtype.coe_prop ((gaugeKernel Φ).quotientEquivOrthogonal q))
    exact hsymm.symm.trans (by simp [v])
  have hS_diff : (stackedSensGram Φ a b θ ε).toEuclideanLin (θ₀ - v) = 0 := by
    rw [← LinearMap.mem_ker, ker_stackedSensGram_eq_gaugeKernel Φ hab hε hL θ]
    exact (Submodule.Quotient.eq (gaugeKernel Φ)).mp hmk_eq.symm
  have hS_eq : (stackedSensGram Φ a b θ ε).toEuclideanLin θ₀ =
      (stackedSensGram Φ a b θ ε).toEuclideanLin v :=
    sub_eq_zero.mp (by rw [← map_sub, hS_diff])
  have hinner_eq : ⟪θ₀, (stackedSensGram Φ a b θ ε).toEuclideanLin θ₀⟫_ℝ =
      ⟪v, (stackedSensGram Φ a b θ ε).toEuclideanLin v⟫_ℝ := by
    have hH := Matrix.isHermitian_iff_isSymm.mpr (stackedSensGram_isSymm Φ a b θ ε)
    have hadj := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH) (θ₀ - v) v
    rw [hS_diff, inner_zero_left] at hadj
    calc ⟪θ₀, (stackedSensGram Φ a b θ ε).toEuclideanLin θ₀⟫_ℝ
        = ⟪(θ₀ - v) + v, (stackedSensGram Φ a b θ ε).toEuclideanLin v⟫_ℝ := by
          rw [hS_eq, sub_add_cancel]
      _ = ⟪θ₀ - v, (stackedSensGram Φ a b θ ε).toEuclideanLin v⟫_ℝ +
            ⟪v, (stackedSensGram Φ a b θ ε).toEuclideanLin v⟫_ℝ := inner_add_left _ _ _
      _ = ⟪v, (stackedSensGram Φ a b θ ε).toEuclideanLin v⟫_ℝ := by rw [← hadj, zero_add]
  rw [hinner_eq]
  exact stackedSensGram_quotient_sandwich Φ hab hε θ q

/-- Restriction of `stackedSensGram Φ a b θ ε` to `offGaugeSubspace Φ` in its canonical
orthonormal basis. -/
noncomputable def restrictedStackedSensGram (Φ : Fin F → Mat K) (a b : Fin L → Fin K → ℝ)
    (θ : ParamSpace F) (ε : ℝ) :
    Matrix (Fin (Module.finrank ℝ (offGaugeSubspace Φ)))
      (Fin (Module.finrank ℝ (offGaugeSubspace Φ))) ℝ :=
  restrictOffGaugeMat Φ (stackedSensGram Φ a b θ ε)

theorem inner_restrictedStackedSensGram_toEuclideanLin (Φ : Fin F → Mat K)
    (a b : Fin L → Fin K → ℝ) (θ : ParamSpace F) (ε : ℝ)
    (w z : EuclideanSpace ℝ (Fin (Module.finrank ℝ (offGaugeSubspace Φ)))) :
    ⟪w, (restrictedStackedSensGram Φ a b θ ε).toEuclideanLin z⟫_ℝ =
      ⟪offGaugeBasisIsometry Φ w,
        (stackedSensGram Φ a b θ ε).toEuclideanLin (offGaugeBasisIsometry Φ z)⟫_ℝ :=
  inner_restrictOffGaugeMat Φ (stackedSensGram Φ a b θ ε) w z

theorem restrictedStackedSensGram_isSymm (Φ : Fin F → Mat K) (a b : Fin L → Fin K → ℝ)
    (θ : ParamSpace F) (ε : ℝ) : (restrictedStackedSensGram Φ a b θ ε).IsSymm :=
  restrictOffGaugeMat_isSymm Φ (stackedSensGram_isSymm Φ a b θ ε)

theorem restrictedStackedSensGram_posSemidef (Φ : Fin F → Mat K) (a b : Fin L → Fin K → ℝ)
    (θ : ParamSpace F) (ε : ℝ) : (restrictedStackedSensGram Φ a b θ ε).PosSemidef :=
  posSemidef_of_inner_nonneg (restrictedStackedSensGram_isSymm Φ a b θ ε) fun z ↦ by
    rw [inner_restrictedStackedSensGram_toEuclideanLin]
    exact inner_nonneg_of_posSemidef (stackedSensGram_posSemidef Φ a b θ ε) _

/-- Loewner order sandwich `(∑ l, m_l^+) • I_𝒱 ≤ S_L|_𝒱 ≤ (∑ l, M_l^+) • I_𝒱`. -/
theorem restrictedStackedSensGram_loewner_sandwich (Φ : Fin F → Mat K)
    {a b : Fin L → Fin K → ℝ} (hab : ∀ l, IsPositiveMarginalPair (a l) (b l)) (hε : 0 < ε)
    (θ : ParamSpace F) :
    (∑ l : Fin L, marginalLowerEnvelope Φ (a l) (b l) θ ε) • (1 : Matrix _ _ ℝ) ≤
        restrictedStackedSensGram Φ a b θ ε ∧
      restrictedStackedSensGram Φ a b θ ε ≤
        (∑ l : Fin L, marginalUpperEnvelope Φ (a l) (b l) θ ε) • (1 : Matrix _ _ ℝ) := by
  have hsymm := restrictedStackedSensGram_isSymm Φ a b θ ε
  rw [smul_one_le_iff_mul_norm_sq_le hsymm, le_smul_one_iff_inner_le_mul_norm_sq hsymm]
  refine ⟨fun z ↦ ?_, fun z ↦ ?_⟩
  · rw [inner_restrictedStackedSensGram_toEuclideanLin, ← (offGaugeBasisIsometry Φ).norm_map z]
    exact (stackedSensGram_offGauge_sandwich Φ hab hε θ (Subtype.coe_prop _)).1
  · rw [inner_restrictedStackedSensGram_toEuclideanLin, ← (offGaugeBasisIsometry Φ).norm_map z]
    exact (stackedSensGram_offGauge_sandwich Φ hab hε θ (Subtype.coe_prop _)).2

/-- Off-gauge condition number `cond_𝒱(S_L) = λ_max(S_L|_𝒱) / λ_min(S_L|_𝒱)`. -/
noncomputable def offGaugeCond (Φ : Fin F → Mat K) (a b : Fin L → Fin K → ℝ)
    (θ : ParamSpace F) (ε : ℝ) : ℝ :=
  (restrictedStackedSensGram Φ a b θ ε).lambdaMax /
    (restrictedStackedSensGram Φ a b θ ε).lambdaMin

theorem offGaugeCond_def (Φ : Fin F → Mat K) (a b : Fin L → Fin K → ℝ)
    (θ : ParamSpace F) (ε : ℝ) : offGaugeCond Φ a b θ ε =
      (restrictedStackedSensGram Φ a b θ ε).lambdaMax /
        (restrictedStackedSensGram Φ a b θ ε).lambdaMin := by rfl

/-- Off-gauge condition number bound `cond_𝒱(S_L) ≤ (∑ l, M_l^+) / (∑ l, m_l^+)` when
`0 < ∑ l, m_l^+`. -/
theorem offGaugeCond_le (Φ : Fin F → Mat K) {a b : Fin L → Fin K → ℝ}
    (hab : ∀ l, IsPositiveMarginalPair (a l) (b l)) (hε : 0 < ε) (θ : ParamSpace F)
    (hm_pos : 0 < ∑ l : Fin L, marginalLowerEnvelope Φ (a l) (b l) θ ε) :
    offGaugeCond Φ a b θ ε ≤
      (∑ l : Fin L, marginalUpperEnvelope Φ (a l) (b l) θ ε) /
        (∑ l : Fin L, marginalLowerEnvelope Φ (a l) (b l) θ ε) := by
  have hV : offGaugeSubspace Φ ≠ ⊥ := by
    intro hbot
    have := isEmpty_fin_finrank hbot
    have hl0 : lambdaMinPos Φ = 0 := by rw [lambdaMinPos_def, Matrix.lambdaMin_empty]
    exact hm_pos.ne' (by simp [marginalLowerEnvelope_def, hl0])
  have := nonempty_fin_finrank hV
  obtain ⟨hlo, hhi⟩ := restrictedStackedSensGram_loewner_sandwich Φ hab hε θ
  have hsymm := restrictedStackedSensGram_isSymm Φ a b θ ε
  have hpsd := restrictedStackedSensGram_posSemidef Φ a b θ ε
  have hmin_ge : ∑ l : Fin L, marginalLowerEnvelope Φ (a l) (b l) θ ε ≤
      (restrictedStackedSensGram Φ a b θ ε).lambdaMin :=
    (hsymm.le_lambdaMin_iff_smul_one_le
      (∑ l : Fin L, marginalLowerEnvelope Φ (a l) (b l) θ ε)).mpr hlo
  have hmax_le : (restrictedStackedSensGram Φ a b θ ε).lambdaMax ≤
      ∑ l : Fin L, marginalUpperEnvelope Φ (a l) (b l) θ ε :=
    (hsymm.lambdaMax_le_iff_le_smul_one
      (∑ l : Fin L, marginalUpperEnvelope Φ (a l) (b l) θ ε)).mpr hhi
  rw [offGaugeCond_def]
  exact (div_le_div_of_nonneg_left hpsd.lambdaMax_nonneg hm_pos hmin_ge).trans
    (div_le_div_of_nonneg_right hmax_le hm_pos.le)

theorem offGaugeCond_eq_of_fullRank {Φ : Fin F → Mat K} (hfull : IsFullRankOffGauge Φ)
    (a b : Fin L → Fin K → ℝ) (θ : ParamSpace F) (ε : ℝ) :
    offGaugeCond Φ a b θ ε =
      (stackedSensGram Φ a b θ ε).lambdaMax / (stackedSensGram Φ a b θ ε).lambdaMin := by
  rcases eq_or_ne F 0 with rfl | hF
  · have := isEmpty_fin_finrank (S := offGaugeSubspace Φ)
      (eq_bot_iff.mpr fun v _ ↦ Subsingleton.elim v 0)
    simp [offGaugeCond_def]
  have : Nonempty (Fin F) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hF)
  have htop : offGaugeSubspace Φ = ⊤ := offGaugeSubspace_eq_top_of_isFullRankOffGauge hfull
  have hV : offGaugeSubspace Φ ≠ ⊥ := by rw [htop]; exact top_ne_bot
  have := nonempty_fin_finrank hV
  have hsymm_r := restrictedStackedSensGram_isSymm Φ a b θ ε
  have hsymm_s := stackedSensGram_isSymm Φ a b θ ε
  have hmin_eq : (restrictedStackedSensGram Φ a b θ ε).lambdaMin =
      (stackedSensGram Φ a b θ ε).lambdaMin := by
    refine le_antisymm ?_ ?_
    · rw [hsymm_s.le_lambdaMin_iff_smul_one_le, smul_one_le_iff_mul_norm_sq_le hsymm_s]
      intro v
      obtain ⟨z, hz⟩ : v ∈ LinearMap.range (offGaugeBasisIsometry Φ).toLinearMap :=
        (range_offGaugeBasisIsometry Φ).symm ▸ (htop ▸ Submodule.mem_top)
      change offGaugeBasisIsometry Φ z = v at hz
      have hq := (smul_one_le_iff_mul_norm_sq_le hsymm_r _).mp
        ((hsymm_r.le_lambdaMin_iff_smul_one_le _).mp le_rfl) z
      have hnorm : ‖z‖ = ‖v‖ := by rw [← hz, (offGaugeBasisIsometry Φ).norm_map]
      rwa [inner_restrictedStackedSensGram_toEuclideanLin, hz, hnorm] at hq
    · rw [hsymm_r.le_lambdaMin_iff_smul_one_le, smul_one_le_iff_mul_norm_sq_le hsymm_r]
      intro z
      rw [inner_restrictedStackedSensGram_toEuclideanLin, ← (offGaugeBasisIsometry Φ).norm_map z]
      exact (smul_one_le_iff_mul_norm_sq_le hsymm_s _).mp
        ((hsymm_s.le_lambdaMin_iff_smul_one_le _).mp le_rfl) _
  have hmax_eq : (restrictedStackedSensGram Φ a b θ ε).lambdaMax =
      (stackedSensGram Φ a b θ ε).lambdaMax := by
    refine le_antisymm ?_ ?_
    · rw [hsymm_r.lambdaMax_le_iff_le_smul_one, le_smul_one_iff_inner_le_mul_norm_sq hsymm_r]
      intro z
      rw [inner_restrictedStackedSensGram_toEuclideanLin, ← (offGaugeBasisIsometry Φ).norm_map z]
      exact (le_smul_one_iff_inner_le_mul_norm_sq hsymm_s _).mp
        ((hsymm_s.lambdaMax_le_iff_le_smul_one _).mp le_rfl) _
    · rw [hsymm_s.lambdaMax_le_iff_le_smul_one, le_smul_one_iff_inner_le_mul_norm_sq hsymm_s]
      intro v
      obtain ⟨z, hz⟩ : v ∈ LinearMap.range (offGaugeBasisIsometry Φ).toLinearMap :=
        (range_offGaugeBasisIsometry Φ).symm ▸ (htop ▸ Submodule.mem_top)
      change offGaugeBasisIsometry Φ z = v at hz
      have hq := (le_smul_one_iff_inner_le_mul_norm_sq hsymm_r _).mp
        ((hsymm_r.lambdaMax_le_iff_le_smul_one _).mp le_rfl) z
      have hnorm : ‖z‖ = ‖v‖ := by rw [← hz, (offGaugeBasisIsometry Φ).norm_map]
      rwa [inner_restrictedStackedSensGram_toEuclideanLin, hz, hnorm] at hq
  rw [offGaugeCond_def, hmin_eq, hmax_eq]

/-! ### 4. Spectral Scale of the Sinkhorn Linearization (`Remark`) -/

/-- Strict positivity of the spectral-scale lower bound in `minSingularValue_condJacobianCLM_ge`
under `IsFullRankOffGauge Φ` and `NeZero F`. -/
theorem minSingularValue_condJacobianCLM_pos [NeZero F] {Φ : Fin F → Mat K}
    (hfull : IsFullRankOffGauge Φ) (hab : IsPositiveMarginalPair a b) (hε : 0 < ε)
    (θ : ParamSpace F) :
    0 < (planMin (sinkhornPlan (paramCost Φ θ) a b ε) / (vecMax a * ε)) *
        Real.sqrt (cleanedGram Φ).lambdaMin ∧
      0 < minSingularValue (condJacobianCLM Φ a b θ ε) := by
  have := hab.neZero_K
  have hmin_pos := planMin_sinkhornPlan_pos (paramCost Φ θ) hab hε
  have hlmin_pos : 0 < (cleanedGram Φ).lambdaMin :=
    posDef_lambdaMin_pos ((cleanedGram_posDef_iff (Φ := Φ)).mpr hfull)
  have hbound_pos : 0 < (planMin (sinkhornPlan (paramCost Φ θ) a b ε) / (vecMax a * ε)) *
      Real.sqrt (cleanedGram Φ).lambdaMin :=
    mul_pos (div_pos hmin_pos (mul_pos (vecMax_pos_of_pair hab) hε))
      (Real.sqrt_pos.mpr hlmin_pos)
  exact ⟨hbound_pos, lt_of_lt_of_le hbound_pos (minSingularValue_condJacobianCLM_ge Φ hab hε θ)⟩

/-- Restriction of `condJacobianCLM Φ a b θ ε` to `offGaugeSubspace Φ`. -/
noncomputable def restrictedCondJacobianCLM (Φ : Fin F → Mat K) (a b : Fin K → ℝ)
    (θ : ParamSpace F) (ε : ℝ) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ (offGaugeSubspace Φ))) →L[ℝ] VecMat K :=
  (condJacobianCLM Φ a b θ ε).comp (offGaugeBasisIsometry Φ).toContinuousLinearMap

theorem restrictedCondJacobianCLM_def (Φ : Fin F → Mat K) (a b : Fin K → ℝ)
    (θ : ParamSpace F) (ε : ℝ) :
    restrictedCondJacobianCLM Φ a b θ ε =
      (condJacobianCLM Φ a b θ ε).comp (offGaugeBasisIsometry Φ).toContinuousLinearMap := by rfl

@[simp, grind =] theorem restrictedCondJacobianCLM_apply (Φ : Fin F → Mat K) (a b : Fin K → ℝ)
    (θ : ParamSpace F) (ε : ℝ)
    (z : EuclideanSpace ℝ (Fin (Module.finrank ℝ (offGaugeSubspace Φ)))) :
    restrictedCondJacobianCLM Φ a b θ ε z =
      condJacobianCLM Φ a b θ ε (offGaugeBasisIsometry Φ z) := by rfl

/-- Off-gauge smallest singular value lower bound without requiring full rank on `ParamSpace F`. -/
theorem minSingularValue_restrictedCondJacobianCLM_ge (Φ : Fin F → Mat K)
    (hV : offGaugeSubspace Φ ≠ ⊥) (hab : IsPositiveMarginalPair a b) (hε : 0 < ε)
    (θ : ParamSpace F) :
    (planMin (sinkhornPlan (paramCost Φ θ) a b ε) / (vecMax a * ε)) *
        Real.sqrt (lambdaMinPos Φ) ≤
      minSingularValue (restrictedCondJacobianCLM Φ a b θ ε) := by
  have := hab.neZero_K
  have := nonempty_fin_finrank hV
  set π_θ := sinkhornPlan (paramCost Φ θ) a b ε
  have hmin_pos := planMin_sinkhornPlan_pos (paramCost Φ θ) hab hε
  have hc_nn : 0 ≤ (planMin π_θ / (vecMax a * ε)) * Real.sqrt (lambdaMinPos Φ) :=
    mul_nonneg (div_pos hmin_pos (mul_pos (vecMax_pos_of_pair hab) hε)).le (Real.sqrt_nonneg _)
  rw [le_minSingularValue_iff hc_nn]
  intro z
  rw [restrictedCondJacobianCLM_apply]
  have h1 := (norm_condJacobianCLM_sandwich Φ hab hε θ (offGaugeBasisIsometry Φ z)).1
  have h2 : Real.sqrt (lambdaMinPos Φ) * ‖z‖ ≤
      frobNorm (tangentProj (paramCost Φ (offGaugeBasisIsometry Φ z))) := by
    refine nonneg_le_nonneg_of_sq_le_sq (frobNorm_nonneg _) ?_
    rw [← sq, ← sq, mul_pow, Real.sq_sqrt (lambdaMinPos_nonneg Φ), sq_frobNorm,
      ← inner_cleanedGram_toEuclideanLin, ← (offGaugeBasisIsometry Φ).norm_map z]
    exact lambdaMinPos_mul_norm_sq_le_inner Φ (Subtype.coe_prop _)
  calc ((planMin π_θ / (vecMax a * ε)) * Real.sqrt (lambdaMinPos Φ)) * ‖z‖
      = (planMin π_θ / (vecMax a * ε)) * (Real.sqrt (lambdaMinPos Φ) * ‖z‖) := by ring
    _ ≤ (planMin π_θ / (vecMax a * ε)) *
          frobNorm (tangentProj (paramCost Φ (offGaugeBasisIsometry Φ z))) :=
        mul_le_mul_of_nonneg_left h2 (div_pos hmin_pos (mul_pos (vecMax_pos_of_pair hab) hε)).le
    _ ≤ ‖condJacobianCLM Φ a b θ ε (offGaugeBasisIsometry Φ z)‖ := h1

theorem minSingularValue_restrictedCondJacobianCLM_pos (Φ : Fin F → Mat K)
    (hV : offGaugeSubspace Φ ≠ ⊥) (hab : IsPositiveMarginalPair a b) (hε : 0 < ε)
    (θ : ParamSpace F) :
    0 < (planMin (sinkhornPlan (paramCost Φ θ) a b ε) / (vecMax a * ε)) *
        Real.sqrt (lambdaMinPos Φ) ∧
      0 < minSingularValue (restrictedCondJacobianCLM Φ a b θ ε) := by
  have := hab.neZero_K
  have hmin_pos := planMin_sinkhornPlan_pos (paramCost Φ θ) hab hε
  have hbound_pos : 0 < (planMin (sinkhornPlan (paramCost Φ θ) a b ε) / (vecMax a * ε)) *
      Real.sqrt (lambdaMinPos Φ) :=
    mul_pos (div_pos hmin_pos (mul_pos (vecMax_pos_of_pair hab) hε))
      (Real.sqrt_pos.mpr (lambdaMinPos_pos Φ hV))
  exact ⟨hbound_pos, lt_of_lt_of_le hbound_pos
    (minSingularValue_restrictedCondJacobianCLM_ge Φ hV hab hε θ)⟩

/-! ### 5. Non-Vacuity and Rank-Deficient Witnesses (`K = 3, F = 2`) -/

private def witnessFeat32 : Fin 2 → Mat 3
  | 0 => ![![1, -1, 0], ![-1, 1, 0], ![0, 0, 0]]
  | 1 => ![![0, 1, -1], ![-1, 0, 1], ![1, -1, 0]]

private theorem witnessFeat32_mem_tangent (k : Fin 2) :
    witnessFeat32 k ∈ tangentSubspace 3 := by
  rw [mem_tangentSubspace_iff, hasMarginals_def]
  fin_cases k
  · refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> simp [witnessFeat32, Fin.sum_univ_three]
    · fin_cases j <;> simp [witnessFeat32, Fin.sum_univ_three]
  · refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> simp [witnessFeat32, Fin.sum_univ_three]
    · fin_cases j <;> simp [witnessFeat32, Fin.sum_univ_three]

private theorem isFullRankOffGauge_witnessFeat32 : IsFullRankOffGauge witnessFeat32 := by
  rw [isFullRankOffGauge_iff, Submodule.eq_bot_iff]
  intro v hv
  have htan : paramCost witnessFeat32 v ∈ tangentSubspace 3 := by
    rw [paramCost_eq_neg_sum]
    exact (tangentSubspace 3).neg_mem ((tangentSubspace 3).sum_mem fun k _ ↦
      (tangentSubspace 3).smul_mem (v k) (witnessFeat32_mem_tangent k))
  have hbot : paramCost witnessFeat32 v = 0 := by
    have h0 := tangentProj_eq_zero_iff.mpr (mem_gaugeKernel_iff.mp hv)
    rwa [tangentProj_eq_self_of_mem htan] at h0
  have h00 : paramCost witnessFeat32 v 0 0 = 0 := by rw [hbot]; rfl
  have h01 : paramCost witnessFeat32 v 0 1 = 0 := by rw [hbot]; rfl
  simp only [paramCost_apply, Fin.sum_univ_two, witnessFeat32,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h01
  ext k; fin_cases k <;> simp <;> linarith

private noncomputable def witnessMargA : Fin 2 → Fin 3 → ℝ
  | 0 => ![1 / 3, 1 / 3, 1 / 3]
  | 1 => ![1 / 2, 1 / 4, 1 / 4]

private noncomputable def witnessMargB : Fin 2 → Fin 3 → ℝ
  | 0 => ![1 / 3, 1 / 3, 1 / 3]
  | 1 => ![1 / 4, 1 / 2, 1 / 4]

private theorem isPositiveMarginalPair_witnessMarg (l : Fin 2) :
    IsPositiveMarginalPair (witnessMargA l) (witnessMargB l) := by
  fin_cases l <;> rw [isPositiveMarginalPair_iff, isPositiveMarginal_iff,
    isPositiveMarginal_iff] <;>
    refine ⟨⟨fun i ↦ ?_, ?_⟩, ⟨fun j ↦ ?_, ?_⟩⟩
  · fin_cases i <;> simp [witnessMargA]
  · simp [witnessMargA, Fin.sum_univ_three]; norm_num
  · fin_cases j <;> simp [witnessMargB]
  · simp [witnessMargB, Fin.sum_univ_three]; norm_num
  · fin_cases i <;> simp [witnessMargA]
  · simp [witnessMargA, Fin.sum_univ_three]; norm_num
  · fin_cases j <;> simp [witnessMargB]
  · simp [witnessMargB, Fin.sum_univ_three]; norm_num

/-- Non-vacuity witness on `K = 3, F = 2` (`L = 2`) verifying positive marginals,
`IsFullRankOffGauge`, full rank `2` of both `cleanedGram` and `stackedSensGram`, and strict
positivity of all spectral and singular-value bounds. -/
theorem exists_identifiability_witness :
    ∃ (L : ℕ) (a b : Fin L → Fin 3 → ℝ) (Φ : Fin 2 → Mat 3) (θ : ParamSpace 2) (ε : ℝ),
      0 < L ∧ 0 < ε ∧ (∀ l, IsPositiveMarginalPair (a l) (b l)) ∧
      IsFullRankOffGauge Φ ∧ (cleanedGram Φ).rank = 2 ∧
      (stackedSensGram Φ a b θ ε).rank = 2 ∧ 0 < lambdaMinPos Φ ∧
      0 < (cleanedGram Φ).lambdaMin ∧ 0 < (cleanedGram Φ).lambdaMax ∧
      (∀ l, 0 < marginalLowerEnvelope Φ (a l) (b l) θ ε) ∧
      (∀ l, 0 < marginalUpperEnvelope Φ (a l) (b l) θ ε) ∧
      0 < ∑ l, marginalLowerEnvelope Φ (a l) (b l) θ ε ∧
      0 < ∑ l, marginalUpperEnvelope Φ (a l) (b l) θ ε ∧
      (∀ l, 0 < minSingularValue (condJacobianCLM Φ (a l) (b l) θ ε)) := by
  refine ⟨2, witnessMargA, witnessMargB, witnessFeat32, 0, 1, by omega, zero_lt_one,
    isPositiveMarginalPair_witnessMarg, isFullRankOffGauge_witnessFeat32, ?_⟩
  have hrank_g : (cleanedGram witnessFeat32).rank = 2 :=
    (cleanedGram_rank_eq_iff_isFullRankOffGauge witnessFeat32).mpr isFullRankOffGauge_witnessFeat32
  have hrank_s : (stackedSensGram witnessFeat32 witnessMargA witnessMargB 0 1).rank = 2 :=
    (rank_stackedSensGram_eq witnessFeat32 isPositiveMarginalPair_witnessMarg zero_lt_one
      (by omega) 0).trans hrank_g
  have hV : offGaugeSubspace witnessFeat32 ≠ ⊥ := by
    rw [offGaugeSubspace_eq_top_of_isFullRankOffGauge isFullRankOffGauge_witnessFeat32]
    exact top_ne_bot
  have hlmin_pos : 0 < (cleanedGram witnessFeat32).lambdaMin :=
    posDef_lambdaMin_pos ((cleanedGram_posDef_iff (Φ := witnessFeat32)).mpr
      isFullRankOffGauge_witnessFeat32)
  have hlmax_pos : 0 < (cleanedGram witnessFeat32).lambdaMax :=
    lt_of_lt_of_le hlmin_pos (cleanedGram_isSymm witnessFeat32).lambdaMin_le_lambdaMax
  have hlo : ∀ l, 0 < marginalLowerEnvelope witnessFeat32 (witnessMargA l) (witnessMargB l) 0 1 :=
    fun l ↦ marginalLowerEnvelope_pos witnessFeat32 (isPositiveMarginalPair_witnessMarg l)
      zero_lt_one hV 0
  have hhi : ∀ l, 0 < marginalUpperEnvelope witnessFeat32 (witnessMargA l) (witnessMargB l) 0 1 :=
    fun l ↦ marginalUpperEnvelope_pos witnessFeat32 (isPositiveMarginalPair_witnessMarg l)
      zero_lt_one hV 0
  exact ⟨hrank_g, hrank_s, lambdaMinPos_pos witnessFeat32 hV, hlmin_pos, hlmax_pos, hlo, hhi,
    Finset.sum_pos (fun l _ ↦ hlo l) ⟨0, Finset.mem_univ 0⟩,
    Finset.sum_pos (fun l _ ↦ hhi l) ⟨0, Finset.mem_univ 0⟩,
    fun l ↦ (minSingularValue_condJacobianCLM_pos isFullRankOffGauge_witnessFeat32
      (isPositiveMarginalPair_witnessMarg l) zero_lt_one 0).2⟩

/-- Rank-deficient witness on `K = 3, F = 2` where quotient identifiability and `0 < lambdaMinPos`
hold while full-rank original-space identifiability fails. -/
theorem exists_quotient_identifiability_rankDeficient_witness :
    ∃ (a b : Fin 3 → ℝ) (Φ : Fin 2 → Mat 3) (ε : ℝ)
      (hab : IsPositiveMarginalPair a b) (hε : 0 < ε),
      ¬ IsFullRankOffGauge Φ ∧ (cleanedGram Φ).rank = 1 ∧
      Function.Injective (quotParamCondOp Φ hab hε) ∧
      ¬ Function.Injective (fun θ ↦ paramCondOp Φ a b θ ε) ∧
      offGaugeSubspace Φ ≠ ⊥ ∧ 0 < lambdaMinPos Φ := by
  let Φ : Fin 2 → Mat 3 := fun k ↦ if k = 0 then witnessFeat32 0 else 0
  have hab := isPositiveMarginalPair_witnessMarg 0
  have he1_ker : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ gaugeKernel Φ := by
    rw [mem_gaugeKernel_iff]
    convert (gaugeSubspace 3).zero_mem using 1
    ext i j; simp [Φ, paramCost_apply]
  have he1_ne0 : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ≠ 0 := fun h ↦ by
    simpa using congr_fun (congr_arg WithLp.ofLp h) 1
  have hnotfull : ¬ IsFullRankOffGauge Φ := fun hbot ↦
    he1_ne0 (by rwa [isFullRankOffGauge_iff.mp hbot, Submodule.mem_bot] at he1_ker)
  have hker_eq : gaugeKernel Φ = Submodule.span ℝ {EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} := by
    refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he1_ker))
    intro v hv
    have htan : paramCost Φ v ∈ tangentSubspace 3 := by
      rw [paramCost_eq_neg_sum]
      refine (tangentSubspace 3).neg_mem ((tangentSubspace 3).sum_mem fun k _ ↦ ?_)
      fin_cases k
      · simpa [Φ] using (tangentSubspace 3).smul_mem (v 0) (witnessFeat32_mem_tangent 0)
      · simp [Φ]
    have hbot : paramCost Φ v = 0 := by
      have h0 := tangentProj_eq_zero_iff.mpr (mem_gaugeKernel_iff.mp hv)
      rwa [tangentProj_eq_self_of_mem htan] at h0
    have h00 : paramCost Φ v 0 0 = 0 := by rw [hbot]; rfl
    simp only [Φ, paramCost_apply, Fin.sum_univ_two, witnessFeat32,
      Matrix.cons_val_zero, ↓reduceIte, one_ne_zero, Matrix.zero_apply,
      mul_zero, add_zero, neg_eq_zero, mul_one] at h00
    have hv_eq : v = v 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext k; fin_cases k <;> simp [h00]
    rw [hv_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  have hrank : (cleanedGram Φ).rank = 1 := by
    have h1 := matrix_rank_add_finrank_ker (cleanedGram Φ)
    rw [ker_cleanedGram_toEuclideanLin, hker_eq, finrank_span_singleton he1_ne0] at h1
    omega
  have hV : offGaugeSubspace Φ ≠ ⊥ := by
    intro hbot
    have htop : gaugeKernel Φ = ⊤ := by
      rw [← Submodule.orthogonal_orthogonal (gaugeKernel Φ), ← offGaugeSubspace_def, hbot,
        Submodule.bot_orthogonal_eq_top]
    have hfin : Module.finrank ℝ (gaugeKernel Φ) =
        Module.finrank ℝ (⊤ : Submodule ℝ (ParamSpace 2)) := by rw [htop]
    rw [hker_eq, finrank_span_singleton he1_ne0, finrank_top, finrank_euclideanSpace_fin] at hfin
    omega
  exact ⟨witnessMargA 0, witnessMargB 0, Φ, 1, hab, zero_lt_one, hnotfull, hrank,
    quotParamCondOp_injective Φ hab zero_lt_one,
    (paramCondOp_injective_iff_isFullRankOffGauge Φ hab zero_lt_one).not.mpr hnotfull,
    hV, lambdaMinPos_pos Φ hV⟩

end Papers.arxiv_2608_13201
