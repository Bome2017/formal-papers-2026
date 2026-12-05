module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Semrl, "Order embeddings of real
   matrix domains", arXiv:2606.20126, https://arxiv.org/abs/2606.20126. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_20126.ContinuityAndConjugacy

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Identity Theorem for Order Embeddings of Real Matrix Domains

Formalization of the interval and domain uniqueness (identity) theorems in Section 3 of Peter
Šemrl's paper, proved under standard Lean axioms:

* `lemma_kakjihje`: order embeddings `φ₁, φ₂ : [0, I] → S_n` (`n ≥ 2`) with `φ₁(0) = φ₂(0) = 0`,
  continuous at `0` and `I`, that agree on `[0, C]` for some `C ∈ (0, I)` are equal on `[0, I]`
  (`\ref{kakjihje}`).
* `corollary_kakjihje2`, `lemma_kakjihje3`, `corollary_kakjihje4`: extensions to `[A, B]` (`A < B`)
  from agreement on `[A, C]`, `[C, B]`, or `[C, D]` with `A < C < D < B` (`\ref{kakjihje2}`,
  `\ref{kakjihje3}`, `\ref{kakjihje4}`).
* `corollary_jjmj`: propagation of agreement between `[A, B]` and `[C, D]` when `[A, B] ∩ [C, D]`
  has nonempty interior (`\ref{jjmj}`).
* `theorem_mmjm`: identity theorem for order embeddings on a matrix domain `U ⊆ S_n` (`n ≥ 2`)
  agreeing on a nonempty open subset `W ⊆ U` (`\ref{mmjm}`).

## Main declarations

* `lemma_kakjihje` (`\ref{kakjihje}`)
* `corollary_kakjihje2` (`\ref{kakjihje2}`)
* `lemma_kakjihje3` (`\ref{kakjihje3}`)
* `corollary_kakjihje4` (`\ref{kakjihje4}`)
* `corollary_jjmj` (`\ref{jjmj}`)
* `theorem_mmjm` (`\ref{mmjm}`)

## Source correspondence

Citing `orderembedreal.tex` (`arXiv:2606.20126`, Section 3):
* Lemma `\ref{kakjihje}` (lines 1069–1088): `lemma_kakjihje`.
* Corollary `\ref{kakjihje2}` (lines 1092–1095): `corollary_kakjihje2`.
* Lemma `\ref{kakjihje3}` (lines 1099–1102): `lemma_kakjihje3`.
* Corollary `\ref{kakjihje4}` (lines 1104–1111): `corollary_kakjihje4`.
* Corollary `\ref{jjmj}` (lines 1114–1121): `corollary_jjmj`.
* Theorem `\ref{mmjm}` (lines 1126–1129): `theorem_mmjm`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_20126

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

section UnitIntervalIdentity

private lemma exists_smul_rankOneProj_of_nonneg_of_rank_one {n : ℕ} {M : SymmetricMatrix n}
    (hM0 : 0 ≤ M) (hrank : (M : Matrix (Fin n) (Fin n) ℝ).rank = 1) :
    ∃ (R : RankOneProj n) (s : ℝ), 0 < s ∧ M = s • R.1 := by
  classical
  let H := symm_isHermitian M
  have hM_pd : (M : Matrix (Fin n) (Fin n) ℝ).PosSemidef := by
    simpa using symm_le_iff.mp hM0
  have hcard1 : Fintype.card {i : Fin n // H.eigenvalues i ≠ 0} = 1 := by
    rw [← Matrix.rank_diagonal, ← H.rank_eq_rank_diagonal]; exact hrank
  obtain ⟨⟨i₀, hi₀⟩, huniq⟩ := Fintype.card_eq_one_iff.mp hcard1
  let x : EuclideanSpace ℝ (Fin n) := H.eigenvectorBasis i₀
  have hx : ‖x‖ = 1 := H.eigenvectorBasis.orthonormal.1 i₀
  let R : RankOneProj n := rankOneProjOfUnitVec x hx
  have hs_pos : 0 < H.eigenvalues i₀ :=
    lt_of_le_of_ne (hM_pd.eigenvalues_nonneg i₀) hi₀.symm
  refine ⟨R, H.eigenvalues i₀, hs_pos, ?_⟩
  apply ext_symm; rw [coe_smul_symm]; dsimp only [R]; rw [coe_rankOneProjOfUnitVec]
  apply Matrix.toEuclideanLin.injective; apply LinearMap.ext; intro z
  have hspec_diag : ∀ j : Fin n, H.eigenvalues j = if j = i₀ then H.eigenvalues i₀ else 0 :=
    fun j ↦ by
      split_ifs with hj
      · subst hj; rfl
      · by_contra hne0
        have := huniq ⟨j, hne0⟩
        exact hj (congrArg Subtype.val this)
  have hM_exp : (M : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin z =
      (H.eigenvalues i₀ * ⟪x, z⟫_ℝ) • x := by
    conv_lhs => rhs; rw [← H.eigenvectorBasis.sum_repr' z]
    rw [map_sum]
    have hterm : ∀ j : Fin n,
        (M : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin
          (⟪H.eigenvectorBasis j, z⟫_ℝ • H.eigenvectorBasis j) =
          if j = i₀ then (H.eigenvalues i₀ * ⟪x, z⟫_ℝ) • x else 0 := fun j ↦ by
      rw [map_smul]
      have hbj : (M : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin (H.eigenvectorBasis j) =
          H.eigenvalues j • H.eigenvectorBasis j := PiLp.ext fun k ↦ by
        simpa [H, Matrix.toLpLin_apply] using congr_fun (H.mulVec_eigenvectorBasis j) k
      rw [hbj, smul_smul, hspec_diag j]
      split_ifs with hj
      · subst hj; rw [mul_comm]
      · rw [mul_zero, zero_smul]
    simp_rw [hterm]
    simp
  rw [hM_exp]
  apply PiLp.ext; intro i
  have hinner : ⟪x, z⟫_ℝ = x.ofLp ⬝ᵥ z.ofLp := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; simp
  simp only [Matrix.toLpLin_apply, PiLp.smul_apply, smul_eq_mul, hinner, Matrix.smul_mulVec]
  change (H.eigenvalues i₀ * (x.ofLp ⬝ᵥ z.ofLp)) * x.ofLp i =
    (H.eigenvalues i₀ • (Matrix.vecMulVec x.ofLp x.ofLp *ᵥ z.ofLp)) i
  rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, dotProduct,
    Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.vecMulVec_apply]; ring

private lemma trace_smul_rankOneProj {n : ℕ} (t : ℝ) (P : RankOneProj n) :
    ((t • P.1 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ).trace = t := by
  rw [coe_smul_symm, Matrix.trace_smul, smul_eq_mul, trace_rankOneProj P, mul_one]

private lemma smul_proj_le_smul_one {n : ℕ} {P : RankOneProj n} {t δ : ℝ}
    (ht : 0 ≤ t) (htδ : t ≤ δ) : t • P.1 ≤ δ • (1 : SymmetricMatrix n) := by
  have h1 : t • P.1 ≤ t • (1 : SymmetricMatrix n) := by
    rw [symm_le_iff, coe_smul_symm, coe_smul_symm, coe_one_symm, ← smul_sub]
    have hP1 : (1 - (P.1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
      simpa using symm_le_iff.mp P.2.le_one
    exact hP1.smul ht
  have h2 : t • (1 : SymmetricMatrix n) ≤ δ • (1 : SymmetricMatrix n) := by
    rw [symm_le_iff, coe_smul_symm, coe_smul_symm, coe_one_symm, ← sub_smul]
    exact Matrix.PosDef.one.posSemidef.smul (sub_nonneg.mpr htδ)
  exact h1.trans h2

private lemma exists_smul_proj_eq_of_le_phi {n : ℕ} (hn : 2 ≤ n)
    {φ : Set.Icc (0 : SymmetricMatrix n) 1 → SymmetricMatrix n}
    (hφ : IsOrderEmbeddingOn (Set.Icc 0 1) φ)
    (h0 : φ ⟨0, zero_mem_Icc_zero_one⟩ = 0)
    (hcont0 : ContinuousAt φ ⟨0, zero_mem_Icc_zero_one⟩)
    (hcont1 : ContinuousAt φ ⟨1, one_mem_Icc_zero_one⟩)
    {X : Set.Icc (0 : SymmetricMatrix n) 1} {P : RankOneProj n} {t : ℝ}
    (ht0 : 0 ≤ t) (htle : t • P.1 ≤ φ X) :
    ∃ (Q : RankOneProj n) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1),
      φ ⟨s • Q.1, smul_proj_mem_Icc_zero_one Q hs⟩ = t • P.1 := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · refine ⟨P, 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    have hsub : (⟨(0 : ℝ) • P.1, smul_proj_mem_Icc_zero_one P ⟨le_rfl, zero_le_one⟩⟩ :
        Set.Icc (0 : SymmetricMatrix n) 1) = ⟨0, zero_mem_Icc_zero_one⟩ :=
      Subtype.ext (zero_smul ℝ P.1)
    rw [hsub, h0, zero_smul]
  · let S : SymmetricMatrix n := φ ⟨1, one_mem_Icc_zero_one⟩
    have hS : StrictlyLoewnerLT 0 S :=
      strictlyLoewnerLT_zero_of_orderEmbedding_Icc hφ h0 hcont0 strictlyLoewnerLT_zero_one
    let C : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt (S : Matrix (Fin n) (Fin n) ℝ)
    have hC_unit := isUnit_cfcSqrt_of_strictlyLoewnerLT hS
    have hCinv_unit : IsUnit C⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hC_unit
    have hCinv_S : symmConj C⁻¹ S = 1 := symmConj_inv_cfcSqrt hS
    let ψ : Set.Icc (0 : SymmetricMatrix n) 1 → SymmetricMatrix n := fun Z ↦ symmConj C⁻¹ (φ Z)
    have hψ_emb : IsOrderEmbeddingOn (Set.Icc 0 1) ψ := by
      rw [isOrderEmbeddingOn_iff]; intro Z₁ Z₂
      exact (isOrderEmbeddingOn_iff.mp hφ Z₁ Z₂).trans
        (symmConj_le_iff_of_isUnit hCinv_unit _ _).symm
    have hψ0 : ψ ⟨0, zero_mem_Icc_zero_one⟩ = 0 := by simp [ψ, h0]
    have hψ1 : ψ ⟨1, one_mem_Icc_zero_one⟩ = 1 := hCinv_S
    have hψ_cont0 : ContinuousAt ψ ⟨0, zero_mem_Icc_zero_one⟩ :=
      (continuous_symmConj C⁻¹).continuousAt.comp hcont0
    have hψ_cont1 : ContinuousAt ψ ⟨1, one_mem_Icc_zero_one⟩ :=
      (continuous_symmConj C⁻¹).continuousAt.comp hcont1
    obtain ⟨T, hT⟩ := corollary_crev hn hψ_emb hψ0 hψ1 hψ_cont0 hψ_cont1
    let M : SymmetricMatrix n := symmConj C⁻¹ (t • P.1)
    have h0_tP : 0 ≤ t • P.1 := by
      rw [symm_le_iff, coe_zero_symm, sub_zero, coe_smul_symm]
      exact P.2.posSemidef.smul ht_pos.le
    have htP_S : t • P.1 ≤ S :=
      htle.trans ((isOrderEmbeddingOn_iff.mp hφ X ⟨1, one_mem_Icc_zero_one⟩).mp X.2.2)
    have hM_mem : M ∈ Set.Icc (0 : SymmetricMatrix n) 1 := by
      refine ⟨?_, ?_⟩
      · have h := (symmConj_le_iff_of_isUnit hCinv_unit 0 (t • P.1)).mpr h0_tP
        rwa [symmConj_zero] at h
      · have h := (symmConj_le_iff_of_isUnit hCinv_unit (t • P.1) S).mpr htP_S
        rwa [hCinv_S] at h
    obtain ⟨Z₀, hZ₀⟩ := (lemma_MZ T.isUnit).1.2 ⟨M, hM_mem⟩
    have hψZ₀ : ψ Z₀ = M := by
      rw [hT Z₀]
      exact congrArg Subtype.val hZ₀
    have hφZ₀ : φ Z₀ = t • P.1 := by
      have hconj := congrArg (symmConj C) hψZ₀
      dsimp only [ψ, M] at hconj
      rwa [symmConj_self_inv hC_unit, symmConj_self_inv hC_unit] at hconj
    have hrange_eq :
        LinearMap.range ((t • P.1 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ).mulVecLin =
          LinearMap.range (P.1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin := by
      ext w
      simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, coe_smul_symm, Matrix.smul_mulVec]
      refine ⟨fun ⟨v, hv⟩ ↦ ⟨t • v, by rwa [Matrix.mulVec_smul]⟩, fun ⟨v, hv⟩ ↦ ⟨t⁻¹ • v, ?_⟩⟩
      rw [Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul, hv]
    have hrank_tP : ((t • P.1 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ).rank = 1 := by
      rw [Matrix.rank, hrange_eq]
      exact P.2.2
    have hrank_Z₀ : (Z₀.1 : Matrix (Fin n) (Fin n) ℝ).rank = 1 := by
      rw [← (lemma_nicce hφ h0 hcont0).2 Z₀, hφZ₀, hrank_tP]
    obtain ⟨Q, s, hs_pos, hZ₀_eq⟩ := exists_smul_rankOneProj_of_nonneg_of_rank_one Z₀.2.1 hrank_Z₀
    have hs_le : s ≤ 1 := (smul_proj_le_one_iff Q s).mp (hZ₀_eq ▸ Z₀.2.2)
    have hs : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs_pos.le, hs_le⟩
    refine ⟨Q, s, hs, ?_⟩
    have hsub : (⟨s • Q.1, smul_proj_mem_Icc_zero_one Q hs⟩ :
        Set.Icc (0 : SymmetricMatrix n) 1) = Z₀ := Subtype.ext hZ₀_eq.symm
    rw [hsub, hφZ₀]

/-- **Lemma `kakjihje`**: Let `n ≥ 2` and `φ₁, φ₂ : [0, I] → S_n` be order embeddings with
`φ₁(0) = φ₂(0) = 0`, continuous at `0` and `I`. If `C ∈ (0, I)` and `φ₁(X) = φ₂(X)` for every
`X ∈ [0, C]`, then `φ₁ = φ₂`. -/
theorem lemma_kakjihje {n : ℕ} (hn : 2 ≤ n)
    {φ₁ φ₂ : Set.Icc (0 : SymmetricMatrix n) 1 → SymmetricMatrix n}
    (hφ₁ : IsOrderEmbeddingOn (Set.Icc 0 1) φ₁)
    (hφ₂ : IsOrderEmbeddingOn (Set.Icc 0 1) φ₂)
    (h0₁ : φ₁ ⟨0, zero_mem_Icc_zero_one⟩ = 0)
    (h0₂ : φ₂ ⟨0, zero_mem_Icc_zero_one⟩ = 0)
    (hcont₁0 : ContinuousAt φ₁ ⟨0, zero_mem_Icc_zero_one⟩)
    (hcont₁1 : ContinuousAt φ₁ ⟨1, one_mem_Icc_zero_one⟩)
    (hcont₂0 : ContinuousAt φ₂ ⟨0, zero_mem_Icc_zero_one⟩)
    (hcont₂1 : ContinuousAt φ₂ ⟨1, one_mem_Icc_zero_one⟩)
    {C : SymmetricMatrix n} (hC : C ∈ OpenMatrixInterval (0 : SymmetricMatrix n) 1)
    (hagree : ∀ X : Set.Icc (0 : SymmetricMatrix n) 1, X.1 ≤ C → φ₁ X = φ₂ X) :
    φ₁ = φ₂ := by
  have hcont_smul : Continuous (fun t : ℝ ↦ t • (1 : SymmetricMatrix n)) :=
    continuous_id.smul continuous_const
  have hnhds : {t : ℝ | StrictlyLoewnerLT (t • (1 : SymmetricMatrix n)) C} ∈ nhds (0 : ℝ) :=
    hcont_smul.continuousAt.preimage_mem_nhds
      ((isOpen_strictlyLoewnerLT_right C).mem_nhds (by simpa using hC.1))
  obtain ⟨ε, hε, hε_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  let δ : ℝ := min (ε / 2) 1
  have hδ0 : 0 < δ := lt_min (by positivity) one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδC : δ • (1 : SymmetricMatrix n) ≤ C := by
    have hmem : δ ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ0]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    exact (hε_sub hmem).le
  have hray_eq : ∀ (P : RankOneProj n) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
      φ₁ ⟨t • P.1, smul_proj_mem_Icc_zero_one P ht⟩ =
        φ₂ ⟨t • P.1, smul_proj_mem_Icc_zero_one P ht⟩ := by
    intro P t ht
    obtain ⟨x, hx, rfl⟩ := exists_rankOneProjOfUnitVec P
    obtain ⟨u₁, hu₁, a₁, b₁, ha₁, hb₁, hray₁⟩ :=
      corollary_zrev hn hφ₁ h0₁ hcont₁0 hcont₁1 x hx
    obtain ⟨u₂, hu₂, a₂, b₂, ha₂, hb₂, hray₂⟩ :=
      corollary_zrev hn hφ₂ h0₂ hcont₂0 hcont₂1 x hx
    let Q₁ := rankOneProjOfUnitVec u₁ hu₁
    let Q₂ := rankOneProjOfUnitVec u₂ hu₂
    have hagree_ray : ∀ s ∈ Set.Icc (0 : ℝ) δ,
        (a₁ * s / (b₁ * s + 1)) • Q₁.1 = (a₂ * s / (b₂ * s + 1)) • Q₂.1 := by
      intro s hs
      have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hδ1⟩
      have hsC : s • (rankOneProjOfUnitVec x hx).1 ≤ C :=
        (smul_proj_le_smul_one hs.1 hs.2).trans hδC
      have heq := hagree ⟨s • (rankOneProjOfUnitVec x hx).1,
        smul_proj_mem_Icc_zero_one _ hs01⟩ hsC
      rwa [hray₁ s hs01, hray₂ s hs01] at heq
    have hQ_eq : Q₁.1 = Q₂.1 := by
      have hδ_eq := hagree_ray δ ⟨hδ0.le, le_rfl⟩
      have hc1_pos : 0 < a₁ * δ / (b₁ * δ + 1) := by
        have hden : 0 < b₁ * δ + 1 := by
          have : b₁ * δ + 1 = (b₁ + 1) * δ + (1 - δ) := by ring
          nlinarith [mul_pos (by linarith : 0 < b₁ + 1) hδ0, sub_nonneg.mpr hδ1]
        exact div_pos (mul_pos ha₁ hδ0) hden
      have hc_eq : a₁ * δ / (b₁ * δ + 1) = a₂ * δ / (b₂ * δ + 1) := by
        have htr := congrArg (fun M : SymmetricMatrix n ↦
          (M : Matrix (Fin n) (Fin n) ℝ).trace) hδ_eq
        rwa [trace_smul_rankOneProj, trace_smul_rankOneProj] at htr
      rw [← hc_eq] at hδ_eq
      have hinv := congrArg ((a₁ * δ / (b₁ * δ + 1))⁻¹ • ·) hδ_eq
      rwa [smul_smul, smul_smul, inv_mul_cancel₀ hc1_pos.ne', one_smul, one_smul] at hinv
    have hcoeff_eq : ∀ s ∈ Set.Icc (0 : ℝ) δ,
        a₁ * s / (b₁ * s + 1) = a₂ * s / (b₂ * s + 1) := fun s hs ↦ by
      have hs_eq := hagree_ray s hs
      rw [← hQ_eq] at hs_eq
      have htr := congrArg (fun M : SymmetricMatrix n ↦
        (M : Matrix (Fin n) (Fin n) ℝ).trace) hs_eq
      rwa [trace_smul_rankOneProj, trace_smul_rankOneProj] at htr
    obtain ⟨rfl, rfl⟩ := remark_ysr ha₁ ha₂ hb₁ hb₂ hδ0 hδ1 hcoeff_eq
    rw [hray₁ t ht, hray₂ t ht]
    exact congrArg ((a₁ * t / (b₁ * t + 1)) • ·) hQ_eq
  funext X
  have h0φ₁ : 0 ≤ φ₁ X := by
    calc (0 : SymmetricMatrix n) = φ₁ ⟨0, zero_mem_Icc_zero_one⟩ := h0₁.symm
      _ ≤ φ₁ X := (isOrderEmbeddingOn_iff.mp hφ₁ ⟨0, zero_mem_Icc_zero_one⟩ X).mp X.2.1
  have h0φ₂ : 0 ≤ φ₂ X := by
    calc (0 : SymmetricMatrix n) = φ₂ ⟨0, zero_mem_Icc_zero_one⟩ := h0₂.symm
      _ ≤ φ₂ X := (isOrderEmbeddingOn_iff.mp hφ₂ ⟨0, zero_mem_Icc_zero_one⟩ X).mp X.2.1
  rw [corollary_equal1 h0φ₁ h0φ₂]
  intro P
  refine le_antisymm ?_ ?_
  · have ht1 : 0 ≤ alpha 0 P (φ₁ X) := alpha_nonneg P h0φ₁
    have hle1 : alpha 0 P (φ₁ X) • P.1 ≤ φ₁ X := by
      simpa using (le_alpha_iff P h0φ₁ (alpha 0 P (φ₁ X))).mp le_rfl
    obtain ⟨Q, s, hs, hs_eq⟩ :=
      exists_smul_proj_eq_of_le_phi hn hφ₁ h0₁ hcont₁0 hcont₁1 ht1 hle1
    have hsX : ⟨s • Q.1, smul_proj_mem_Icc_zero_one Q hs⟩ ≤ X :=
      (isOrderEmbeddingOn_iff.mp hφ₁ ⟨s • Q.1, smul_proj_mem_Icc_zero_one Q hs⟩ X).mpr
        (hs_eq.symm ▸ hle1)
    have hle2 : alpha 0 P (φ₁ X) • P.1 ≤ φ₂ X := by
      rw [← hs_eq, hray_eq Q s hs]
      exact (isOrderEmbeddingOn_iff.mp hφ₂ ⟨s • Q.1, smul_proj_mem_Icc_zero_one Q hs⟩ X).mp hsX
    exact (le_alpha_iff P h0φ₂ (alpha 0 P (φ₁ X))).mpr (by simpa using hle2)
  · have ht2 : 0 ≤ alpha 0 P (φ₂ X) := alpha_nonneg P h0φ₂
    have hle2 : alpha 0 P (φ₂ X) • P.1 ≤ φ₂ X := by
      simpa using (le_alpha_iff P h0φ₂ (alpha 0 P (φ₂ X))).mp le_rfl
    obtain ⟨Q, s, hs, hs_eq⟩ :=
      exists_smul_proj_eq_of_le_phi hn hφ₂ h0₂ hcont₂0 hcont₂1 ht2 hle2
    have hsX : ⟨s • Q.1, smul_proj_mem_Icc_zero_one Q hs⟩ ≤ X :=
      (isOrderEmbeddingOn_iff.mp hφ₂ ⟨s • Q.1, smul_proj_mem_Icc_zero_one Q hs⟩ X).mpr
        (hs_eq.symm ▸ hle2)
    have hle1 : alpha 0 P (φ₂ X) • P.1 ≤ φ₁ X := by
      rw [← hs_eq, ← hray_eq Q s hs]
      exact (isOrderEmbeddingOn_iff.mp hφ₁ ⟨s • Q.1, smul_proj_mem_Icc_zero_one Q hs⟩ X).mp hsX
    exact (le_alpha_iff P h0φ₁ (alpha 0 P (φ₂ X))).mpr (by simpa using hle1)

end UnitIntervalIdentity

section IntervalAndDomainIdentity

/-- **Corollary `kakjihje2`**: Let `n ≥ 2`, `A < B`, and `φ₁, φ₂ : [A, B] → S_n` be order
embeddings continuous at `A` and `B`. If `C ∈ (A, B)` and `φ₁(X) = φ₂(X)` for every `X ∈ [A, C]`,
then `φ₁ = φ₂` on `[A, B]`. -/
theorem corollary_kakjihje2 {n : ℕ} (hn : 2 ≤ n)
    {A B : SymmetricMatrix n} (hAB : StrictlyLoewnerLT A B)
    {φ₁ φ₂ : Set.Icc A B → SymmetricMatrix n}
    (hφ₁ : IsOrderEmbeddingOn (Set.Icc A B) φ₁)
    (hφ₂ : IsOrderEmbeddingOn (Set.Icc A B) φ₂)
    (hcont₁A : ContinuousAt φ₁ ⟨A, Set.left_mem_Icc.mpr hAB.le⟩)
    (hcont₁B : ContinuousAt φ₁ ⟨B, Set.right_mem_Icc.mpr hAB.le⟩)
    (hcont₂A : ContinuousAt φ₂ ⟨A, Set.left_mem_Icc.mpr hAB.le⟩)
    (hcont₂B : ContinuousAt φ₂ ⟨B, Set.right_mem_Icc.mpr hAB.le⟩)
    {C : SymmetricMatrix n} (hC : C ∈ OpenMatrixInterval A B)
    (hagree : ∀ X : Set.Icc A B, X.1 ≤ C → φ₁ X = φ₂ X) :
    φ₁ = φ₂ := by
  let K₁ : SymmetricMatrix n := φ₁ ⟨A, Set.left_mem_Icc.mpr hAB.le⟩
  let K₂ : SymmetricMatrix n := φ₂ ⟨A, Set.left_mem_Icc.mpr hAB.le⟩
  have hK : K₁ = K₂ := hagree ⟨A, Set.left_mem_Icc.mpr hAB.le⟩ hC.1.le
  let e := intervalAffineHomeo hAB
  let ψ₁ : Set.Icc (0 : SymmetricMatrix n) 1 → SymmetricMatrix n := fun Z ↦ φ₁ (e Z) - K₁
  let ψ₂ : Set.Icc (0 : SymmetricMatrix n) 1 → SymmetricMatrix n := fun Z ↦ φ₂ (e Z) - K₂
  have hψ₁_emb : IsOrderEmbeddingOn (Set.Icc 0 1) ψ₁ := by
    rw [isOrderEmbeddingOn_iff]; intro Z₁ Z₂
    dsimp only [ψ₁]
    rw [sub_le_sub_iff_right, ← isOrderEmbeddingOn_iff.mp hφ₁]
    exact (intervalAffineOrderIso hAB).map_rel_iff.symm
  have hψ₂_emb : IsOrderEmbeddingOn (Set.Icc 0 1) ψ₂ := by
    rw [isOrderEmbeddingOn_iff]; intro Z₁ Z₂
    dsimp only [ψ₂]
    rw [sub_le_sub_iff_right, ← isOrderEmbeddingOn_iff.mp hφ₂]
    exact (intervalAffineOrderIso hAB).map_rel_iff.symm
  have hψ₁0 : ψ₁ ⟨0, zero_mem_Icc_zero_one⟩ = 0 := by
    dsimp only [ψ₁, e, K₁]; rw [intervalAffineHomeo_zero, sub_self]
  have hψ₂0 : ψ₂ ⟨0, zero_mem_Icc_zero_one⟩ = 0 := by
    dsimp only [ψ₂, e, K₂]; rw [intervalAffineHomeo_zero, sub_self]
  have hψ₁_cont0 : ContinuousAt ψ₁ ⟨0, zero_mem_Icc_zero_one⟩ :=
    ((intervalAffineHomeo_zero hAB).symm ▸ hcont₁A).comp e.continuous.continuousAt |>.sub
      continuousAt_const
  have hψ₁_cont1 : ContinuousAt ψ₁ ⟨1, one_mem_Icc_zero_one⟩ :=
    ((intervalAffineHomeo_one hAB).symm ▸ hcont₁B).comp e.continuous.continuousAt |>.sub
      continuousAt_const
  have hψ₂_cont0 : ContinuousAt ψ₂ ⟨0, zero_mem_Icc_zero_one⟩ :=
    ((intervalAffineHomeo_zero hAB).symm ▸ hcont₂A).comp e.continuous.continuousAt |>.sub
      continuousAt_const
  have hψ₂_cont1 : ContinuousAt ψ₂ ⟨1, one_mem_Icc_zero_one⟩ :=
    ((intervalAffineHomeo_one hAB).symm ▸ hcont₂B).comp e.continuous.continuousAt |>.sub
      continuousAt_const
  let C_AB : Set.Icc A B := ⟨C, openMatrixInterval_subset_Icc A B hC⟩
  let C' : Set.Icc (0 : SymmetricMatrix n) 1 := e.symm C_AB
  have hC' : C'.1 ∈ OpenMatrixInterval 0 1 := by
    rw [← intervalAffineHomeo_mem_openMatrixInterval_iff hAB C']
    have heC' : e C' = C_AB := e.apply_symm_apply C_AB
    rw [heC']
    exact hC
  have hagree_ψ : ∀ Z : Set.Icc (0 : SymmetricMatrix n) 1, Z.1 ≤ C'.1 → ψ₁ Z = ψ₂ Z := by
    intro Z hZ
    have hZ' : Z ≤ C' := hZ
    have heZ : (e Z : SymmetricMatrix n) ≤ C := by
      change e Z ≤ C_AB
      rw [← e.apply_symm_apply C_AB]
      exact (intervalAffineOrderIso hAB).map_rel_iff.mpr hZ'
    dsimp only [ψ₁, ψ₂]
    rw [hagree (e Z) heZ, hK]
  have hψ_eq : ψ₁ = ψ₂ :=
    lemma_kakjihje hn hψ₁_emb hψ₂_emb hψ₁0 hψ₂0 hψ₁_cont0 hψ₁_cont1 hψ₂_cont0 hψ₂_cont1 hC'
      hagree_ψ
  funext Y
  have hval := congr_fun hψ_eq (e.symm Y)
  dsimp only [ψ₁, ψ₂] at hval
  rw [e.apply_symm_apply Y, hK] at hval
  exact sub_left_inj.mp hval

/-- **Lemma `kakjihje3`**: Let `n ≥ 2`, `A < B`, and `φ₁, φ₂ : [A, B] → S_n` be order
embeddings continuous at `A` and `B`. If `C ∈ (A, B)` and `φ₁(X) = φ₂(X)` for every `X ∈ [C, B]`,
then `φ₁ = φ₂` on `[A, B]`. -/
theorem lemma_kakjihje3 {n : ℕ} (hn : 2 ≤ n)
    {A B : SymmetricMatrix n} (hAB : StrictlyLoewnerLT A B)
    {φ₁ φ₂ : Set.Icc A B → SymmetricMatrix n}
    (hφ₁ : IsOrderEmbeddingOn (Set.Icc A B) φ₁)
    (hφ₂ : IsOrderEmbeddingOn (Set.Icc A B) φ₂)
    (hcont₁A : ContinuousAt φ₁ ⟨A, Set.left_mem_Icc.mpr hAB.le⟩)
    (hcont₁B : ContinuousAt φ₁ ⟨B, Set.right_mem_Icc.mpr hAB.le⟩)
    (hcont₂A : ContinuousAt φ₂ ⟨A, Set.left_mem_Icc.mpr hAB.le⟩)
    (hcont₂B : ContinuousAt φ₂ ⟨B, Set.right_mem_Icc.mpr hAB.le⟩)
    {C : SymmetricMatrix n} (hC : C ∈ OpenMatrixInterval A B)
    (hagree : ∀ X : Set.Icc A B, C ≤ X.1 → φ₁ X = φ₂ X) :
    φ₁ = φ₂ := by
  have hinv_mem : ∀ X : Set.Icc A B, A + B - X.1 ∈ Set.Icc A B := fun X ↦ by
    refine ⟨?_, ?_⟩
    · rw [symm_le_iff]
      have hsub : ((A + B - X.1 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) - A =
          (B : Matrix (Fin n) (Fin n) ℝ) - X.1 := by
        rw [coe_sub_symm, coe_add_symm]; abel
      rw [hsub]; exact symm_le_iff.mp X.2.2
    · rw [symm_le_iff]
      have hsub : (B : Matrix (Fin n) (Fin n) ℝ) -
          ((A + B - X.1 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) =
          (X.1 : Matrix (Fin n) (Fin n) ℝ) - A := by
        rw [coe_sub_symm, coe_add_symm]; abel
      rw [hsub]; exact symm_le_iff.mp X.2.1
  let invAB : Set.Icc A B → Set.Icc A B := fun X ↦ ⟨A + B - X.1, hinv_mem X⟩
  have hinv_invol : ∀ X : Set.Icc A B, invAB (invAB X) = X := fun X ↦ by
    apply Subtype.ext; change A + B - (A + B - X.1) = X.1; abel
  have hinv_A : invAB ⟨A, Set.left_mem_Icc.mpr hAB.le⟩ = ⟨B, Set.right_mem_Icc.mpr hAB.le⟩ := by
    apply Subtype.ext; change A + B - A = B; abel
  have hinv_B : invAB ⟨B, Set.right_mem_Icc.mpr hAB.le⟩ = ⟨A, Set.left_mem_Icc.mpr hAB.le⟩ := by
    apply Subtype.ext; change A + B - B = A; abel
  have hinv_cont : Continuous invAB :=
    Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _
  let ψ₁ : Set.Icc A B → SymmetricMatrix n := fun X ↦ -φ₁ (invAB X)
  let ψ₂ : Set.Icc A B → SymmetricMatrix n := fun X ↦ -φ₂ (invAB X)
  have hinv_ord : ∀ X Y : Set.Icc A B, X ≤ Y ↔ invAB Y ≤ invAB X := fun X Y ↦ by
    change X.1 ≤ Y.1 ↔ A + B - Y.1 ≤ A + B - X.1
    rw [sub_le_sub_iff_left]
  have hψ₁_emb : IsOrderEmbeddingOn (Set.Icc A B) ψ₁ := by
    rw [isOrderEmbeddingOn_iff]; intro X Y
    dsimp only [ψ₁]; rw [neg_le_neg_iff, ← isOrderEmbeddingOn_iff.mp hφ₁]
    exact hinv_ord X Y
  have hψ₂_emb : IsOrderEmbeddingOn (Set.Icc A B) ψ₂ := by
    rw [isOrderEmbeddingOn_iff]; intro X Y
    dsimp only [ψ₂]; rw [neg_le_neg_iff, ← isOrderEmbeddingOn_iff.mp hφ₂]
    exact hinv_ord X Y
  have hψ₁_contA : ContinuousAt ψ₁ ⟨A, Set.left_mem_Icc.mpr hAB.le⟩ :=
    ((hinv_A ▸ hcont₁B).comp hinv_cont.continuousAt).neg
  have hψ₁_contB : ContinuousAt ψ₁ ⟨B, Set.right_mem_Icc.mpr hAB.le⟩ :=
    ((hinv_B ▸ hcont₁A).comp hinv_cont.continuousAt).neg
  have hψ₂_contA : ContinuousAt ψ₂ ⟨A, Set.left_mem_Icc.mpr hAB.le⟩ :=
    ((hinv_A ▸ hcont₂B).comp hinv_cont.continuousAt).neg
  have hψ₂_contB : ContinuousAt ψ₂ ⟨B, Set.right_mem_Icc.mpr hAB.le⟩ :=
    ((hinv_B ▸ hcont₂A).comp hinv_cont.continuousAt).neg
  let C' : SymmetricMatrix n := A + B - C
  have hC' : C' ∈ OpenMatrixInterval A B := by
    rw [mem_openMatrixInterval_iff, strictlyLoewnerLT_iff, strictlyLoewnerLT_iff]
    refine ⟨?_, ?_⟩
    · have h1 : ((C' : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) - A = B - C := by
        dsimp only [C']; rw [coe_sub_symm, coe_add_symm]; abel
      rw [h1]; exact strictlyLoewnerLT_iff.mp hC.2
    · have h2 : (B : Matrix (Fin n) (Fin n) ℝ) - C' = C - A := by
        dsimp only [C']; rw [coe_sub_symm, coe_add_symm]; abel
      rw [h2]; exact strictlyLoewnerLT_iff.mp hC.1
  have hagree_ψ : ∀ X : Set.Icc A B, X.1 ≤ C' → ψ₁ X = ψ₂ X := by
    intro X hX
    have hCX : C ≤ (invAB X).1 := by
      change C ≤ A + B - X.1
      have hsub := sub_le_sub_left hX (A + B)
      rwa [show A + B - C' = C by dsimp only [C']; abel] at hsub
    dsimp only [ψ₁, ψ₂]
    rw [hagree (invAB X) hCX]
  have hψ_eq := corollary_kakjihje2 hn hAB hψ₁_emb hψ₂_emb hψ₁_contA hψ₁_contB hψ₂_contA
    hψ₂_contB hC' hagree_ψ
  funext Y
  have hval := congr_fun hψ_eq (invAB Y)
  dsimp only [ψ₁, ψ₂] at hval
  rw [hinv_invol Y] at hval
  exact neg_inj.mp hval

/-- **Corollary `kakjihje4`**: Let `n ≥ 2`, `A < B`, and `φ₁, φ₂ : [A, B] → S_n` be order
embeddings continuous at `A` and `B`. If `A < C < D < B` and `φ₁(X) = φ₂(X)` for every
`X ∈ [C, D]`, then `φ₁ = φ₂` on `[A, B]`. -/
theorem corollary_kakjihje4 {n : ℕ} (hn : 2 ≤ n)
    {A B : SymmetricMatrix n} (hAB : StrictlyLoewnerLT A B)
    {φ₁ φ₂ : Set.Icc A B → SymmetricMatrix n}
    (hφ₁ : IsOrderEmbeddingOn (Set.Icc A B) φ₁)
    (hφ₂ : IsOrderEmbeddingOn (Set.Icc A B) φ₂)
    (hcont₁A : ContinuousAt φ₁ ⟨A, Set.left_mem_Icc.mpr hAB.le⟩)
    (hcont₁B : ContinuousAt φ₁ ⟨B, Set.right_mem_Icc.mpr hAB.le⟩)
    (hcont₂A : ContinuousAt φ₂ ⟨A, Set.left_mem_Icc.mpr hAB.le⟩)
    (hcont₂B : ContinuousAt φ₂ ⟨B, Set.right_mem_Icc.mpr hAB.le⟩)
    {C D : SymmetricMatrix n} (hAC : StrictlyLoewnerLT A C)
    (hCD : StrictlyLoewnerLT C D) (hDB : StrictlyLoewnerLT D B)
    (hagree : ∀ X : Set.Icc A B, X.1 ∈ Set.Icc C D → φ₁ X = φ₂ X) :
    φ₁ = φ₂ := by
  have hφ₁_cont : Continuous φ₁ := corollary_verc2 hn hAB hφ₁ hcont₁A hcont₁B
  have hφ₂_cont : Continuous φ₂ := corollary_verc2 hn hAB hφ₂ hcont₂A hcont₂B
  have hAD : StrictlyLoewnerLT A D := hAC.trans hCD
  have hAD_sub : Set.Icc A D ⊆ Set.Icc A B := fun _ hX ↦ ⟨hX.1, hX.2.trans hDB.le⟩
  let φ₁_AD : Set.Icc A D → SymmetricMatrix n := fun X ↦ φ₁ ⟨X.1, hAD_sub X.2⟩
  let φ₂_AD : Set.Icc A D → SymmetricMatrix n := fun X ↦ φ₂ ⟨X.1, hAD_sub X.2⟩
  have hφ₁_AD_emb : IsOrderEmbeddingOn (Set.Icc A D) φ₁_AD := by
    rw [isOrderEmbeddingOn_iff]; intro X₁ X₂
    exact isOrderEmbeddingOn_iff.mp hφ₁ ⟨X₁.1, hAD_sub X₁.2⟩ ⟨X₂.1, hAD_sub X₂.2⟩
  have hφ₂_AD_emb : IsOrderEmbeddingOn (Set.Icc A D) φ₂_AD := by
    rw [isOrderEmbeddingOn_iff]; intro X₁ X₂
    exact isOrderEmbeddingOn_iff.mp hφ₂ ⟨X₁.1, hAD_sub X₁.2⟩ ⟨X₂.1, hAD_sub X₂.2⟩
  have hincl_cont : Continuous (fun X : Set.Icc A D ↦ (⟨X.1, hAD_sub X.2⟩ : Set.Icc A B)) :=
    Continuous.subtype_mk continuous_subtype_val _
  have hφ₁_AD_cont : Continuous φ₁_AD := hφ₁_cont.comp hincl_cont
  have hφ₂_AD_cont : Continuous φ₂_AD := hφ₂_cont.comp hincl_cont
  have hagree_AD : φ₁_AD = φ₂_AD :=
    lemma_kakjihje3 hn hAD hφ₁_AD_emb hφ₂_AD_emb
      hφ₁_AD_cont.continuousAt hφ₁_AD_cont.continuousAt
      hφ₂_AD_cont.continuousAt hφ₂_AD_cont.continuousAt
      ⟨hAC, hCD⟩ fun X hCX ↦ hagree ⟨X.1, hAD_sub X.2⟩ ⟨hCX, X.2.2⟩
  refine corollary_kakjihje2 hn hAB hφ₁ hφ₂ hcont₁A hcont₁B hcont₂A hcont₂B ⟨hAD, hDB⟩ ?_
  intro X hXD
  have heq := congr_fun hagree_AD ⟨X.1, X.2.1, hXD⟩
  exact heq

/-- **Corollary `jjmj`**: Let `n ≥ 2`, `U ⊆ S_n` be a matrix domain, `[A, B], [C, D] ⊆ U` with
`C < D` (generalizing the paper's `A < B` assumption, which already follows from nonempty interior
of `[A, B] ∩ [C, D]`), and `φ₁, φ₂ : U → S_n` be order embeddings. If `[A, B] ∩ [C, D]` has
nonempty interior and `φ₁(X) = φ₂(X)` for every `X ∈ [A, B]`, then `φ₁(X) = φ₂(X)` for every
`X ∈ [C, D]`. -/
theorem corollary_jjmj {n : ℕ} (hn : 2 ≤ n)
    {U : Set (SymmetricMatrix n)} (hU : IsMatrixDomain U)
    {A B C D : SymmetricMatrix n} (hCD : StrictlyLoewnerLT C D)
    (hIcc_AB : Set.Icc A B ⊆ U) (hIcc_CD : Set.Icc C D ⊆ U)
    {φ₁ φ₂ : U → SymmetricMatrix n}
    (hφ₁ : IsOrderEmbeddingOn U φ₁) (hφ₂ : IsOrderEmbeddingOn U φ₂)
    (hinter : (interior (Set.Icc A B ∩ Set.Icc C D)).Nonempty)
    (hagree : ∀ (X : SymmetricMatrix n) (hX : X ∈ Set.Icc A B),
      φ₁ ⟨X, hIcc_AB hX⟩ = φ₂ ⟨X, hIcc_AB hX⟩) :
    ∀ X : U, X.1 ∈ Set.Icc C D → φ₁ X = φ₂ X := by
  obtain ⟨Z, hZ⟩ := hinter
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior Z hZ
  have hball_sub : Metric.ball Z ε ⊆ Set.Icc A B ∩ Set.Icc C D :=
    hball.trans interior_subset
  let E : SymmetricMatrix n := Z - (ε / 2) • 1
  let F : SymmetricMatrix n := Z + (ε / 2) • 1
  let M : SymmetricMatrix n := Z - (ε / 4) • 1
  let N : SymmetricMatrix n := Z + (ε / 4) • 1
  have hE_ball : E ∈ Metric.ball Z ε := by
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, ← mem_openMatrixInterval_smul_one_iff hε,
      mem_openMatrixInterval_iff, strictlyLoewnerLT_iff, strictlyLoewnerLT_iff]
    refine ⟨?_, ?_⟩
    · have hmat : (E : Matrix (Fin n) (Fin n) ℝ) -
          ((Z - ε • 1 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) = (ε / 2) • 1 := by
        dsimp only [E]; ext i j; simp; ring
      rw [hmat]; exact Matrix.PosDef.one.smul (by positivity)
    · have hmat : ((Z + ε • 1 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) - E =
          (3 * ε / 2) • 1 := by
        dsimp only [E]; ext i j; simp; ring
      rw [hmat]; exact Matrix.PosDef.one.smul (by positivity)
  have hF_ball : F ∈ Metric.ball Z ε := by
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, ← mem_openMatrixInterval_smul_one_iff hε,
      mem_openMatrixInterval_iff, strictlyLoewnerLT_iff, strictlyLoewnerLT_iff]
    refine ⟨?_, ?_⟩
    · have hmat : (F : Matrix (Fin n) (Fin n) ℝ) -
          ((Z - ε • 1 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) = (3 * ε / 2) • 1 := by
        dsimp only [F]; ext i j; simp; ring
      rw [hmat]; exact Matrix.PosDef.one.smul (by positivity)
    · have hmat : ((Z + ε • 1 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) - F =
          (ε / 2) • 1 := by
        dsimp only [F]; ext i j; simp; ring
      rw [hmat]; exact Matrix.PosDef.one.smul (by positivity)
  have hE_mem := hball_sub hE_ball
  have hF_mem := hball_sub hF_ball
  have hEM : StrictlyLoewnerLT E M := by
    rw [strictlyLoewnerLT_iff]
    have hmat : (M : Matrix (Fin n) (Fin n) ℝ) - E = (ε / 4) • 1 := by
      dsimp only [E, M]; ext i j; simp; ring
    rw [hmat]; exact Matrix.PosDef.one.smul (by positivity)
  have hMN : StrictlyLoewnerLT M N := by
    rw [strictlyLoewnerLT_iff]
    have hmat : (N : Matrix (Fin n) (Fin n) ℝ) - M = (ε / 2) • 1 := by
      dsimp only [M, N]; ext i j; simp; ring
    rw [hmat]; exact Matrix.PosDef.one.smul (by positivity)
  have hNF : StrictlyLoewnerLT N F := by
    rw [strictlyLoewnerLT_iff]
    have hmat : (F : Matrix (Fin n) (Fin n) ℝ) - N = (ε / 4) • 1 := by
      dsimp only [N, F]; ext i j; simp; ring
    rw [hmat]; exact Matrix.PosDef.one.smul (by positivity)
  have hCM : StrictlyLoewnerLT C M := StrictlyLoewnerLT.le_trans hE_mem.2.1 hEM
  have hND : StrictlyLoewnerLT N D := StrictlyLoewnerLT.trans_le hNF hF_mem.2.2
  have hMN_sub_AB : Set.Icc M N ⊆ Set.Icc A B := fun _ hX ↦
    ⟨hE_mem.1.1.trans (hEM.le.trans hX.1), (hX.2.trans hNF.le).trans hF_mem.1.2⟩
  let φ₁_CD : Set.Icc C D → SymmetricMatrix n := fun Y ↦ φ₁ ⟨Y.1, hIcc_CD Y.2⟩
  let φ₂_CD : Set.Icc C D → SymmetricMatrix n := fun Y ↦ φ₂ ⟨Y.1, hIcc_CD Y.2⟩
  have hφ₁_CD_emb : IsOrderEmbeddingOn (Set.Icc C D) φ₁_CD := by
    rw [isOrderEmbeddingOn_iff]; intro Y₁ Y₂
    exact isOrderEmbeddingOn_iff.mp hφ₁ ⟨Y₁.1, hIcc_CD Y₁.2⟩ ⟨Y₂.1, hIcc_CD Y₂.2⟩
  have hφ₂_CD_emb : IsOrderEmbeddingOn (Set.Icc C D) φ₂_CD := by
    rw [isOrderEmbeddingOn_iff]; intro Y₁ Y₂
    exact isOrderEmbeddingOn_iff.mp hφ₂ ⟨Y₁.1, hIcc_CD Y₁.2⟩ ⟨Y₂.1, hIcc_CD Y₂.2⟩
  have hincl_cont : Continuous (fun Y : Set.Icc C D ↦ (⟨Y.1, hIcc_CD Y.2⟩ : U)) :=
    Continuous.subtype_mk continuous_subtype_val _
  have hφ₁_CD_cont : Continuous φ₁_CD := (proposition_aqaq hn hU hφ₁).comp hincl_cont
  have hφ₂_CD_cont : Continuous φ₂_CD := (proposition_aqaq hn hU hφ₂).comp hincl_cont
  have hagree_MN : ∀ Y : Set.Icc C D, Y.1 ∈ Set.Icc M N → φ₁_CD Y = φ₂_CD Y := fun Y hY ↦
    hagree Y.1 (hMN_sub_AB hY)
  have hCD_eq := corollary_kakjihje4 hn hCD hφ₁_CD_emb hφ₂_CD_emb
    hφ₁_CD_cont.continuousAt hφ₁_CD_cont.continuousAt
    hφ₂_CD_cont.continuousAt hφ₂_CD_cont.continuousAt
    hCM hMN hND hagree_MN
  intro X hXCD
  exact congr_fun hCD_eq ⟨X.1, hXCD⟩

/-- **Theorem `mmjm` (Identity Theorem)**: Let `n ≥ 2`, `U ⊆ S_n` be a matrix domain, and
`W ⊆ U` be a nonempty open subset. If `φ₁, φ₂ : U → S_n` are order embeddings agreeing on `W`,
then `φ₁ = φ₂`. -/
theorem theorem_mmjm {n : ℕ} (hn : 2 ≤ n)
    {U : Set (SymmetricMatrix n)} (hU : IsMatrixDomain U)
    {W : Set (SymmetricMatrix n)} (hW_open : IsOpen W) (hW_ne : W.Nonempty) (hWU : W ⊆ U)
    {φ₁ φ₂ : U → SymmetricMatrix n}
    (hφ₁ : IsOrderEmbeddingOn U φ₁) (hφ₂ : IsOrderEmbeddingOn U φ₂)
    (hagree : ∀ X : U, X.1 ∈ W → φ₁ X = φ₂ X) :
    φ₁ = φ₂ := by
  obtain ⟨Z, hZW⟩ := hW_ne
  have hZU : Z ∈ U := hWU hZW
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW_open Z hZW
  let A₀ : SymmetricMatrix n := Z - (ε / 2) • 1
  let B₀ : SymmetricMatrix n := Z + (ε / 2) • 1
  have hIcc0_W : Set.Icc A₀ B₀ ⊆ W := fun Y hY ↦ by
    refine hball ?_
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
    have hnorm := (norm_sub_le_iff_Icc_smul_one (by positivity : (0 : ℝ) ≤ ε / 2)).mpr hY
    linarith
  have hIcc0_U : Set.Icc A₀ B₀ ⊆ U := hIcc0_W.trans hWU
  have hZ0 : Z ∈ OpenMatrixInterval A₀ B₀ := by
    rw [mem_openMatrixInterval_smul_one_iff (by positivity : 0 < ε / 2), sub_self, norm_zero]
    positivity
  funext X
  obtain ⟨m, hm, A, B, hAB, hov, hZ_mem, hX_mem⟩ := lemma_trivialn hU hZU X.1 X.2
  have hchain : ∀ (k : ℕ) (hk : k < m),
      ∀ Y : U, Y.1 ∈ Set.Icc (A ⟨k, hk⟩) (B ⟨k, hk⟩) → φ₁ Y = φ₂ Y := fun k ↦ by
    induction k with
    | zero =>
      intro hk
      have hinter : (interior (Set.Icc A₀ B₀ ∩
          Set.Icc (A ⟨0, hk⟩) (B ⟨0, hk⟩))).Nonempty := by
        have hopen : IsOpen (OpenMatrixInterval A₀ B₀ ∩
            OpenMatrixInterval (A ⟨0, hk⟩) (B ⟨0, hk⟩)) :=
          (isOpen_openMatrixInterval _ _).inter (isOpen_openMatrixInterval _ _)
        have hsub : OpenMatrixInterval A₀ B₀ ∩
            OpenMatrixInterval (A ⟨0, hk⟩) (B ⟨0, hk⟩) ⊆
            Set.Icc A₀ B₀ ∩ Set.Icc (A ⟨0, hk⟩) (B ⟨0, hk⟩) :=
          Set.inter_subset_inter (openMatrixInterval_subset_Icc _ _)
            (openMatrixInterval_subset_Icc _ _)
        exact ⟨Z, interior_maximal hsub hopen ⟨hZ0, hZ_mem⟩⟩
      exact corollary_jjmj hn hU (hAB ⟨0, hk⟩).2.2.1 hIcc0_U (hAB ⟨0, hk⟩).2.2.2
        hφ₁ hφ₂ hinter fun Y hY ↦ hagree ⟨Y, hIcc0_U hY⟩ (hIcc0_W hY)
    | succ k ih =>
      intro hk
      have hk' : k < m := Nat.lt_of_succ_lt hk
      exact corollary_jjmj hn hU (hAB ⟨k + 1, hk⟩).2.2.1
        (hAB ⟨k, hk'⟩).2.2.2 (hAB ⟨k + 1, hk⟩).2.2.2 hφ₁ hφ₂ (hov ⟨k, hk'⟩ hk)
        fun Y hY ↦ ih hk' ⟨Y, (hAB ⟨k, hk'⟩).2.2.2 hY⟩ hY
  exact hchain (m - 1) (Nat.sub_lt hm Nat.one_pos) X (openMatrixInterval_subset_Icc _ _ hX_mem)

end IntervalAndDomainIdentity

end Papers.arxiv_2606_20126
