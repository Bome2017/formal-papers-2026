module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boxiao Chen, Jiashuo Jiang, Stefanus Jasin,
   "Decentralized Multi-product Pricing: Diagonal Dominance, Nash Equilibrium, and Price of
   Anarchy", arXiv:2601.18117 (v2), https://arxiv.org/abs/2601.18117. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_18117.ExactSpectralAndExamples

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Spectral Price of Anarchy Examples (`Section 5.3` and Symmetric Witness)

Formalizes Section 5.3 (`paper.tex`, `lines 2089–2194`) of Chen–Jiang–Jasin
(`arXiv:2601.18117v2`, `paper.tex`), proved under standard Lean
axioms:
- `ex_uniform_spectralInteractionParam`: uniform local connectivity
  without assuming symmetry of `B`, deriving `M_norm *ᵥ 1 = μ • 1`, `M_normᵀ *ᵥ 1 = μ • 1`,
  `S *ᵥ 1 = μ • 1`, `Q *ᵥ 1 = (μ^2 / (1 - μ)) • 1`, `μ_spectral = μ`, and `PoA_min = f(μ)`.
- `starDemandMatrix` and `ex_star_five_numerical`: `N`-product star network
  with exact characteristic polynomial, `μ_spectral = ρ * sqrt(N - 1)`, strict improvement over
  the scalar dominance bound (`3 ≤ N`, `0 < ρ`), and the `N = 5`, `ρ = 0.15` numerical example.
- `complementExample3` (`lines 2089–2095`): symmetric `3 × 3` complement witness showing
  `λ_max(M_norm) = 1 / 4 < 1 / 2 = μ_spectral` and `minPriceOfAnarchy = 24 / 25 ≠ 8 / 9`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_18117

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

section Helpers

private lemma dotProduct_self_pos {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ x := by
  classical
  simpa only [star_trivial, Matrix.one_mulVec] using Matrix.PosDef.one.dotProduct_mulVec_pos hx

private lemma eigenvectorBasis_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (k : ι) :
    (⇑(hA.eigenvectorBasis k) : ι → ℝ) ≠ 0 := fun h0 ↦ by
  have hnorm := hA.eigenvectorBasis.norm_eq_one k
  rw [show hA.eigenvectorBasis k = 0 from WithLp.ofLp_injective 2 h0, norm_zero] at hnorm
  exact zero_ne_one hnorm

private lemma one_add_quarter_mul_sq_div_one_sub {t : ℝ} (ht : t < 1) :
    (1 + (1 / 4 : ℝ) * (t ^ 2 / (1 - t)))⁻¹ = poaBoundFun t := by
  rw [poaBoundFun_def]
  have h1 : 1 - t ≠ 0 := (sub_pos.mpr ht).ne'; have h2 : 2 - t ≠ 0 := by linarith
  field_simp; ring

private lemma isSymm_normInteractionMatrix {ι : Type*} [DecidableEq ι] {B : Matrix ι ι ℝ}
    (hB : B.IsSymm) : (normInteractionMatrix B).IsSymm := by
  ext i j; rw [Matrix.transpose_apply, normInteractionMatrix_apply, normInteractionMatrix_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · simp [hij, Ne.symm hij, hB.apply j i, mul_comm]

end Helpers

/-! ### Uniform Local Connectivity (`ex:uniform`, Asymmetric `B`) -/

section UniformConnectivity

/-- Uniform local connectivity example: without assuming `B.IsSymm`, if
all own-price sensitivities equal `d > 0`, all off-diagonal entries are nonnegative, every row
satisfies `localDiagDomSigned B i = μ` with `μ < 1`, and every column satisfies Assumption 3
column dominance (`∑ i ≠ j, |B i j| ≤ μ * |B j j|`), then `M_norm *ᵥ 1 = μ • 1`,
`M_normᵀ *ᵥ 1 = μ • 1`, `S *ᵥ 1 = μ • 1`, `Q *ᵥ 1 = (μ ^ 2 / (1 - μ)) • 1`,
`spectralInteractionParam B = μ`, and `minPriceOfAnarchy B = poaBoundFun μ`. -/
theorem ex_uniform_spectralInteractionParam {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {B : Matrix ι ι ℝ} {d μ : ℝ} (hd_pos : 0 < d) (hd : ∀ i, -B i i = d)
    (hB_sub : ∀ i j, i ≠ j → 0 ≤ B i j) (hμ1 : μ < 1)
    (hμ_row : ∀ i, localDiagDomSigned B i = μ)
    (hμ_col : ∀ j, ∑ i ∈ Finset.univ.erase j, |B i j| ≤ μ * |B j j|) :
    normInteractionMatrix B *ᵥ (fun _ ↦ 1) = μ • (fun _ ↦ 1) ∧
      (normInteractionMatrix B)ᵀ *ᵥ (fun _ ↦ 1) = μ • (fun _ ↦ 1) ∧
      normInteractionSymm B *ᵥ (fun _ ↦ 1) = μ • (fun _ ↦ 1) ∧
      externalityMatrix B *ᵥ (fun _ ↦ 1) = (μ ^ 2 / (1 - μ)) • (fun _ ↦ 1) ∧
      spectralInteractionParam B = μ ∧
      minPriceOfAnarchy B = poaBoundFun μ := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hB_neg : ∀ i, B i i < 0 := fun i ↦ by linarith [hd i]
  have hμ0 : 0 ≤ μ := by
    rw [← hμ_row i₀, localDiagDomSigned_def]
    exact div_nonneg (Finset.sum_nonneg fun j hj ↦
      hB_sub i₀ j (Finset.ne_of_mem_erase hj).symm) (neg_pos.mpr (hB_neg i₀)).le
  have hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i| := fun i ↦ by
    refine max_le ?_ (hμ_col i)
    have habs : ∑ j ∈ Finset.univ.erase i, |B i j| = ∑ j ∈ Finset.univ.erase i, B i j :=
      Finset.sum_congr rfl fun j hj ↦ abs_of_nonneg (hB_sub i j (Finset.ne_of_mem_erase hj).symm)
    have hrow := hμ_row i
    rw [localDiagDomSigned_def, div_eq_iff (neg_pos.mpr (hB_neg i)).ne'] at hrow
    rw [habs, hrow, abs_of_neg (hB_neg i)]
  have hM_diag : ∀ i, normInteractionMatrix B i i = 0 := fun i ↦ by
    simp [normInteractionMatrix_apply]
  have hM_off : ∀ i j, i ≠ j → normInteractionMatrix B i j = B i j / d := fun i j hij ↦ by
    simp [normInteractionMatrix_apply, hij, hd i, hd j, Real.sqrt_mul_self hd_pos.le]
  have hM_ones : normInteractionMatrix B *ᵥ (fun _ : ι ↦ (1 : ℝ)) = μ • (fun _ ↦ 1) := by
    ext i; simp only [Matrix.mulVec, dotProduct, mul_one, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hM_diag, zero_add]
    have hsum : ∑ j ∈ Finset.univ.erase i, normInteractionMatrix B i j =
        (∑ j ∈ Finset.univ.erase i, B i j) / d := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j hj ↦ hM_off i j (Finset.ne_of_mem_erase hj).symm
    rw [hsum, ← hd i, ← localDiagDomSigned_def, hμ_row i]
  have hcol_le : ∀ j : ι, ((normInteractionMatrix B)ᵀ *ᵥ (fun _ : ι ↦ (1 : ℝ))) j ≤ μ :=
    fun j ↦ by
      simp only [Matrix.mulVec, dotProduct, mul_one, Matrix.transpose_apply]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hM_diag, zero_add]
      have hsum : ∑ i ∈ Finset.univ.erase j, normInteractionMatrix B i j =
          (∑ i ∈ Finset.univ.erase j, |B i j|) / d := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hij := Finset.ne_of_mem_erase hi
        rw [hM_off i j hij, abs_of_nonneg (hB_sub i j hij)]
      rw [hsum, div_le_iff₀ hd_pos]
      simpa only [abs_of_neg (hB_neg j), hd j] using hμ_col j
  have hMT_ones : (normInteractionMatrix B)ᵀ *ᵥ (fun _ : ι ↦ (1 : ℝ)) = μ • (fun _ ↦ 1) := by
    have htot : ∑ j : ι, ((normInteractionMatrix B)ᵀ *ᵥ (fun _ : ι ↦ (1 : ℝ))) j =
        ∑ _ : ι, μ := by
      simp only [Matrix.mulVec, dotProduct, mul_one, Matrix.transpose_apply]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simpa only [Matrix.mulVec, dotProduct, mul_one, Pi.smul_apply, smul_eq_mul] using
        congrFun hM_ones i
    have hzero := Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sub_nonneg.mpr (hcol_le j)) |>.mp
      (by rw [Finset.sum_sub_distrib, htot, sub_self])
    ext j; simp only [Pi.smul_apply, smul_eq_mul, mul_one]; linarith [hzero j (Finset.mem_univ j)]
  have hS_ones : normInteractionSymm B *ᵥ (fun _ : ι ↦ (1 : ℝ)) = μ • (fun _ ↦ 1) := by
    rw [normInteractionSymm_def, symmPart_def, Matrix.smul_mulVec, Matrix.add_mulVec, hM_ones,
      hMT_ones]
    ext i; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_one]; ring
  have hμs_lt1 := (spectralInteractionParam_nonneg_and_lt_one hB_neg hμ1 hB_dom).2.2.2
  let _ : Invertible (1 - normInteractionSymm B) :=
    (one_sub_normInteractionSymm_posDef hμs_lt1).isUnit.invertible
  have h1S_inv_ones :
      (1 - normInteractionSymm B)⁻¹ *ᵥ (fun _ : ι ↦ (1 : ℝ)) = (1 - μ)⁻¹ • (fun _ ↦ 1) := by
    have h2 := congrArg ((1 - normInteractionSymm B)⁻¹ *ᵥ ·) (show
      (1 - normInteractionSymm B) *ᵥ (fun _ : ι ↦ (1 : ℝ)) = (1 - μ) • (fun _ ↦ 1) by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hS_ones, sub_smul, one_smul])
    rw [Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible, Matrix.one_mulVec,
      Matrix.mulVec_smul] at h2
    have h3 := congrArg ((1 - μ)⁻¹ • ·) h2
    rwa [smul_smul, inv_mul_cancel₀ (sub_pos.mpr hμ1).ne', one_smul, eq_comm] at h3
  have hQ_ones :
      externalityMatrix B *ᵥ (fun _ : ι ↦ (1 : ℝ)) = (μ ^ 2 / (1 - μ)) • (fun _ ↦ 1) := by
    rw [externalityMatrix_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hMT_ones,
      Matrix.mulVec_smul, h1S_inv_ones, Matrix.mulVec_smul, Matrix.mulVec_smul, hM_ones,
      smul_smul, smul_smul]
    congr 1; ring
  have hμ_le_spec : μ ≤ spectralInteractionParam B := by
    let ones : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun _ : ι ↦ (1 : ℝ))
    have hones_ne : ones ≠ 0 := fun h0 ↦ by
      have := congrArg (fun x : EuclideanSpace ℝ ι ↦ x i₀) h0; simp [ones] at this
    have hclm_eq : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (normInteractionMatrix B) ones =
        μ • ones := WithLp.ofLp_injective 2 (by rw [Matrix.ofLp_toEuclideanCLM]; exact hM_ones)
    have hle := (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
      (normInteractionMatrix B)).le_opNorm ones
    rw [hclm_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hμ0,
      Matrix.l2_opNorm_toEuclideanCLM, ← spectralInteractionParam_def] at hle
    exact (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hones_ne)).mp hle
  have hspec : spectralInteractionParam B = μ :=
    le_antisymm (spectralInteractionParam_nonneg_and_lt_one hB_neg hμ1 hB_dom).2.2.1 hμ_le_spec
  have hpoa : minPriceOfAnarchy B = poaBoundFun μ := by
    set hQ := isHermitian_externalityMatrix B
    have h11_pos : (0 : ℝ) < (fun _ : ι ↦ (1 : ℝ)) ⬝ᵥ (fun _ : ι ↦ (1 : ℝ)) :=
      dotProduct_self_pos fun h0 ↦ by simpa using congrFun h0 i₀
    have hray := hQ.dotProduct_le_maxEigenvalue_mul (fun _ : ι ↦ (1 : ℝ))
    rw [hQ_ones, dotProduct_smul, smul_eq_mul] at hray
    have hQ_ge : μ ^ 2 / (1 - μ) ≤ hQ.maxEigenvalue := (mul_le_mul_iff_left₀ h11_pos).mp hray
    have hQ_nn : 0 ≤ μ ^ 2 / (1 - μ) := div_nonneg (sq_nonneg _) (sub_pos.mpr hμ1).le
    have hpoa_le : minPriceOfAnarchy B ≤ poaBoundFun μ := by
      rw [(minPriceOfAnarchy_eq_externality_maxEigenvalue hB_neg hμ1 hB_dom).1,
        ← one_add_quarter_mul_sq_div_one_sub hμ1]
      exact inv_anti₀ (by linarith) (by linarith)
    exact le_antisymm hpoa_le
      (hspec ▸ (poaBoundFun_spectral_le_minPriceOfAnarchy hB_neg hμ1 hB_dom).2)
  exact ⟨hM_ones, hMT_ones, hS_ones, hQ_ones, hspec, hpoa⟩

end UniformConnectivity

/-! ### Star Network (`ex:star`) -/

section StarNetwork

/-- Demand sensitivity matrix of an `N`-product star network in which center product `0` interacts
with every peripheral product `j ≥ 1` with sensitivity `ρ`, peripheral products do not interact
with one another, and all own-price sensitivities equal `-1`. -/
def starDemandMatrix (N : ℕ) (ρ : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if i = j then -1 else if i.val = 0 ∨ j.val = 0 then ρ else 0

theorem starDemandMatrix_def (N : ℕ) (ρ : ℝ) :
    starDemandMatrix N ρ =
      Matrix.of fun i j ↦ if i = j then -1 else if i.val = 0 ∨ j.val = 0 then ρ else 0 := by rfl

@[simp]
theorem starDemandMatrix_apply (N : ℕ) (ρ : ℝ) (i j : Fin N) :
    starDemandMatrix N ρ i j =
      if i = j then -1 else if i.val = 0 ∨ j.val = 0 then ρ else 0 := by rfl

/-- The star-network demand sensitivity matrix is symmetric. -/
theorem isSymm_starDemandMatrix (N : ℕ) (ρ : ℝ) : (starDemandMatrix N ρ).IsSymm := by
  ext i j; rw [Matrix.transpose_apply, starDemandMatrix_apply, starDemandMatrix_apply]
  by_cases hij : j = i
  · subst hij; simp
  · simp [hij, Ne.symm hij, or_comm]

/-- Every diagonal entry of `starDemandMatrix N ρ` equals `-1 < 0`. -/
theorem starDemandMatrix_diag_neg (N : ℕ) (ρ : ℝ) (i : Fin N) :
    starDemandMatrix N ρ i i < 0 := by simp

/-- Signed local interaction parameters of the star network: `((N : ℝ) - 1) * ρ` at the center
product `i.val = 0` and `ρ` at every peripheral product `i.val ≠ 0`. -/
theorem localDiagDomSigned_starDemandMatrix (N : ℕ) (ρ : ℝ) (i : Fin N) :
    localDiagDomSigned (starDemandMatrix N ρ) i =
      if i.val = 0 then ((N : ℝ) - 1) * ρ else ρ := by
  have hN1 : 1 ≤ N := by have := i.isLt; omega
  rw [localDiagDomSigned_def]; have hdiag : -starDemandMatrix N ρ i i = 1 := by simp
  rw [hdiag, div_one]; split_ifs with hi0
  · have hsum : ∑ j ∈ Finset.univ.erase i, starDemandMatrix N ρ i j =
        ∑ _ ∈ Finset.univ.erase i, ρ := Finset.sum_congr rfl fun j hj ↦ by
      simp only [starDemandMatrix_apply, (Finset.ne_of_mem_erase hj).symm, hi0, true_or, ↓reduceIte]
    rw [hsum, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, Nat.cast_sub hN1, Nat.cast_one]
  · set z : Fin N := ⟨0, by omega⟩; have hzi : z ≠ i := fun h ↦ hi0 (by rw [← h])
    rw [Finset.sum_eq_single z]
    · simp only [starDemandMatrix_apply, hzi.symm, z, or_true, ↓reduceIte]
    · intro j hj hjz; have hj0 : j.val ≠ 0 := fun h ↦ hjz (Fin.ext h)
      simp only [starDemandMatrix_apply, (Finset.ne_of_mem_erase hj).symm, hi0, hj0,
        or_self, ↓reduceIte]
    · exact fun hz ↦ absurd (Finset.mem_erase.mpr ⟨hzi, Finset.mem_univ z⟩) hz

/-- Absolute local row diagonal-dominance parameters of the star network when `0 ≤ ρ`. -/
theorem localDiagDomAbs_starDemandMatrix {N : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (i : Fin N) :
    localDiagDomAbs (starDemandMatrix N ρ) i =
      if i.val = 0 then ((N : ℝ) - 1) * ρ else ρ := by
  have heq : localDiagDomAbs (starDemandMatrix N ρ) i =
      localDiagDomSigned (starDemandMatrix N ρ) i := by
    rw [localDiagDomAbs_def, localDiagDomSigned_def]; congr 1
    refine Finset.sum_congr rfl fun j hj ↦ abs_of_nonneg ?_
    simp only [starDemandMatrix_apply, (Finset.ne_of_mem_erase hj).symm, ↓reduceIte]
    split_ifs <;> linarith
  rw [heq, localDiagDomSigned_starDemandMatrix]

/-- Two-sided local diagonal-dominance parameters of the star network when `0 ≤ ρ`. -/
theorem localDiagDomTwoSided_starDemandMatrix {N : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (i : Fin N) :
    localDiagDomTwoSided (starDemandMatrix N ρ) i =
      if i.val = 0 then ((N : ℝ) - 1) * ρ else ρ := by
  have hcol : ∑ j ∈ Finset.univ.erase i, |starDemandMatrix N ρ j i| =
      ∑ j ∈ Finset.univ.erase i, |starDemandMatrix N ρ i j| :=
    Finset.sum_congr rfl fun j _ ↦ by rw [(isSymm_starDemandMatrix N ρ).apply j i]
  rw [localDiagDomTwoSided_def, hcol, max_self, ← localDiagDomAbs_def,
    localDiagDomAbs_starDemandMatrix hρ]

/-- For `2 ≤ N` and `0 ≤ ρ`, the maximum two-sided local interaction parameter of the star network
equals `((N : ℝ) - 1) * ρ`. -/
theorem sup'_localDiagDomTwoSided_starDemandMatrix {N : ℕ} [NeZero N] (hN : 2 ≤ N) {ρ : ℝ}
    (hρ : 0 ≤ ρ) :
    Finset.univ.sup' Finset.univ_nonempty (localDiagDomTwoSided (starDemandMatrix N ρ)) =
      ((N : ℝ) - 1) * ρ := by
  have hN_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    rw [localDiagDomTwoSided_starDemandMatrix hρ]; split_ifs <;> nlinarith
  · set z : Fin N := ⟨0, NeZero.pos N⟩
    have hz : localDiagDomTwoSided (starDemandMatrix N ρ) z = ((N : ℝ) - 1) * ρ := by
      simp [localDiagDomTwoSided_starDemandMatrix hρ, z]
    exact hz.symm.trans_le
      (Finset.le_sup' (localDiagDomTwoSided (starDemandMatrix N ρ)) (Finset.mem_univ z))

private lemma starDemandMatrix_diagDom {N : ℕ} (hN : 2 ≤ N) {ρ : ℝ} (hρ : 0 ≤ ρ) (i : Fin N) :
    max (∑ j ∈ Finset.univ.erase i, |starDemandMatrix N ρ i j|)
        (∑ j ∈ Finset.univ.erase i, |starDemandMatrix N ρ j i|) ≤
      (((N : ℝ) - 1) * ρ) * |starDemandMatrix N ρ i i| := by
  have : NeZero N := ⟨by omega⟩
  have h := Finset.le_sup' (localDiagDomTwoSided (starDemandMatrix N ρ)) (Finset.mem_univ i)
  rw [sup'_localDiagDomTwoSided_starDemandMatrix hN hρ, localDiagDomTwoSided_def] at h
  have hdiag : -starDemandMatrix N ρ i i = 1 := by simp
  have habs : |starDemandMatrix N ρ i i| = 1 := by simp
  rw [hdiag, div_one] at h; rwa [habs, mul_one]

/-- Normalized interaction matrix of the star network: `normInteractionMatrix` of
`starDemandMatrix N ρ` equals `starDemandMatrix N ρ + 1`. -/
theorem normInteractionMatrix_starDemandMatrix (N : ℕ) (ρ : ℝ) :
    normInteractionMatrix (starDemandMatrix N ρ) = starDemandMatrix N ρ + 1 := by
  ext i j; rw [normInteractionMatrix_apply, Matrix.add_apply, starDemandMatrix_apply,
    starDemandMatrix_apply, starDemandMatrix_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; norm_num
  · simp only [hij, ↓reduceIte, neg_neg, mul_one, Real.sqrt_one, div_one, add_zero]

/-- Characteristic polynomial of the normalized interaction matrix of the `N`-product star network
(`2 ≤ N`): `X^(N - 2) * (X^2 - (N - 1) * ρ^2)`. -/
theorem charpoly_normInteractionMatrix_star {N : ℕ} (hN : 2 ≤ N) (ρ : ℝ) :
    (normInteractionMatrix (starDemandMatrix N ρ)).charpoly =
      Polynomial.X ^ (N - 2) * (Polynomial.X ^ 2 - Polynomial.C (((N : ℝ) - 1) * ρ ^ 2)) := by
  set M := normInteractionMatrix (starDemandMatrix N ρ)
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.Ioi_infinite (0 : ℝ)).mono fun t ht_mem ↦ ?_
  have ht : t ≠ 0 := (ht_mem : 0 < t).ne'
  rw [Set.mem_ofPred_eq, Matrix.eval_charpoly]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub,
    Polynomial.eval_C]
  set m : ℕ := N - 1
  set e : Fin N ≃ Fin 1 ⊕ Fin m := (finCongr (by omega : N = 1 + m)).trans finSumFinEquiv.symm
  set A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ t
  set B₁ : Matrix (Fin 1) (Fin m) ℝ := Matrix.of fun _ _ ↦ -ρ
  set C₁ : Matrix (Fin m) (Fin 1) ℝ := Matrix.of fun _ _ ↦ -ρ
  set D₁ : Matrix (Fin m) (Fin m) ℝ := t • (1 : Matrix (Fin m) (Fin m) ℝ)
  have hblocks : Matrix.reindex e e (Matrix.scalar (Fin N) t - M) =
      Matrix.fromBlocks A B₁ C₁ D₁ := by
    ext x y; rcases x with i | i <;> rcases y with j | j
    · fin_cases i; fin_cases j; simp [e, A, M, normInteractionMatrix_starDemandMatrix]
    · fin_cases i
      have hne : e.symm (Sum.inl 0) ≠ e.symm (Sum.inr j) := e.symm.injective.ne Sum.inl_ne_inr
      simp [B₁, M, normInteractionMatrix_starDemandMatrix, Matrix.sub_apply, hne,
        show (e.symm (Sum.inl 0)).val = 0 by simp [e]]
    · fin_cases j
      have hne : e.symm (Sum.inr i) ≠ e.symm (Sum.inl 0) := e.symm.injective.ne Sum.inr_ne_inl
      simp [C₁, M, normInteractionMatrix_starDemandMatrix, Matrix.sub_apply, hne,
        show (e.symm (Sum.inl 0)).val = 0 by simp [e]]
    · have hi0 : (e.symm (Sum.inr i)).val ≠ 0 := by simp [e]
      have hj0 : (e.symm (Sum.inr j)).val ≠ 0 := by simp [e]
      by_cases hij : i = j
      · subst hij; simp [D₁, M, normInteractionMatrix_starDemandMatrix]
      · simp [D₁, M, normInteractionMatrix_starDemandMatrix, Matrix.sub_apply, hij,
          e.symm.injective.ne (Sum.inr_injective.ne hij), hi0, hj0]
  let _ : Invertible D₁ := ⟨t⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ),
    by dsimp only [D₁]; rw [smul_mul_smul_comm, inv_mul_cancel₀ ht, one_mul, one_smul],
    by dsimp only [D₁]; rw [smul_mul_smul_comm, mul_inv_cancel₀ ht, one_mul, one_smul]⟩
  have hdetD : D₁.det = t ^ m := by
    dsimp only [D₁]; rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
  have hdetSchur : (A - B₁ * ⅟D₁ * C₁).det = t - (m : ℝ) * (ρ ^ 2 * t⁻¹) := by
    rw [Matrix.det_fin_one]
    change A 0 0 - (B₁ * (t⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ)) * C₁) 0 0 = _
    simp only [A, B₁, C₁, Matrix.of_apply, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply,
      Matrix.mul_apply, smul_eq_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  rw [← Matrix.det_reindex_self e, hblocks, Matrix.det_fromBlocks₂₂, hdetD, hdetSchur,
    show t ^ m = t ^ (N - 2) * t by rw [← pow_succ, show N - 2 + 1 = m by omega],
    show (m : ℝ) = (N : ℝ) - 1 by dsimp only [m]; rw [Nat.cast_sub (by omega), Nat.cast_one]]
  field_simp

/-- Spectral interaction parameter of the `N`-product star network (`2 ≤ N`, `0 ≤ ρ`):
`spectralInteractionParam (starDemandMatrix N ρ) = ρ * Real.sqrt (N - 1)`. -/
theorem spectralInteractionParam_starDemandMatrix {N : ℕ} (hN : 2 ≤ N) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    spectralInteractionParam (starDemandMatrix N ρ) = ρ * Real.sqrt ((N : ℝ) - 1) := by
  have : NeZero N := ⟨by omega⟩
  set M := normInteractionMatrix (starDemandMatrix N ρ)
  set hM := Matrix.isHermitian_iff_isSymm.mpr
    (isSymm_normInteractionMatrix (isSymm_starDemandMatrix N ρ))
  set s : ℝ := ρ * Real.sqrt ((N : ℝ) - 1)
  have hN1_nn : (0 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hs_nn : 0 ≤ s := mul_nonneg hρ (Real.sqrt_nonneg _)
  have hs_sq : s ^ 2 = ((N : ℝ) - 1) * ρ ^ 2 := by
    dsimp only [s]; rw [mul_pow, Real.sq_sqrt hN1_nn]; ring
  have hroots_eq : M.charpoly.roots = Multiset.map hM.eigenvalues Finset.univ.val := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using hM.roots_charpoly_eq_eigenvalues
  apply le_antisymm
  · rw [spectralInteractionParam_def, hM.l2_opNorm_eq_max_abs_minEigenvalue_maxEigenvalue]
    have heig_le : ∀ k : Fin N, |hM.eigenvalues k| ≤ s := fun k ↦ by
      have heval : M.charpoly.eval (hM.eigenvalues k) = 0 := Polynomial.isRoot_of_mem_roots
        (hroots_eq ▸ Multiset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩)
      rw [charpoly_normInteractionMatrix_star hN ρ, ← hs_sq] at heval
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_sub, Polynomial.eval_C] at heval
      rcases mul_eq_zero.mp heval with hpow | hquad
      · rw [eq_zero_of_pow_eq_zero hpow, abs_zero]; exact hs_nn
      · rcases mul_eq_zero.mp (show (hM.eigenvalues k - s) * (hM.eigenvalues k + s) = 0 by
          linarith) with h1 | h2
        · rw [sub_eq_zero.mp h1, abs_of_nonneg hs_nn]
        · rw [eq_neg_of_add_eq_zero_left h2, abs_neg, abs_of_nonneg hs_nn]
    obtain ⟨k₁, hk₁⟩ := hM.isGreatest_range_eigenvalues_maxEigenvalue.1
    obtain ⟨k₂, hk₂⟩ := hM.isLeast_range_eigenvalues_minEigenvalue.1
    exact max_le (hk₂ ▸ heig_le k₂) (hk₁ ▸ heig_le k₁)
  · have hs_eval : M.charpoly.eval s = 0 := by
      rw [charpoly_normInteractionMatrix_star hN ρ, ← hs_sq]; simp
    obtain ⟨k, _, hk⟩ := Multiset.mem_map.mp
      (hroots_eq ▸ (Polynomial.mem_roots (Matrix.charpoly_monic M).ne_zero).mpr hs_eval)
    rw [spectralInteractionParam_def, hM.l2_opNorm_eq_max_abs_minEigenvalue_maxEigenvalue]
    exact ((hk ▸ hM.eigenvalues_le_maxEigenvalue k).trans (le_abs_self _)).trans (le_max_right _ _)

/-- Exact worst-case Price of Anarchy of the `N`-product star network (`2 ≤ N`, `0 ≤ ρ`,
`((N : ℝ) - 1) * ρ < 1`). -/
theorem minPriceOfAnarchy_starDemandMatrix {N : ℕ} (hN : 2 ≤ N) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hdom : ((N : ℝ) - 1) * ρ < 1) :
    minPriceOfAnarchy (starDemandMatrix N ρ) = poaBoundFun (ρ * Real.sqrt ((N : ℝ) - 1)) := by
  have : NeZero N := ⟨by omega⟩
  have hsub : ∀ i j : Fin N, i ≠ j → 0 ≤ starDemandMatrix N ρ i j := fun i j hij ↦ by
    simp only [starDemandMatrix_apply, hij, ↓reduceIte]; split_ifs <;> linarith
  rw [(minPriceOfAnarchy_eq_poaBoundFun_spectral_of_isSymm_nonneg
      (isSymm_normInteractionMatrix (isSymm_starDemandMatrix N ρ))
      (starDemandMatrix_diag_neg N ρ) hdom (starDemandMatrix_diagDom hN hρ) hsub).2.1,
    spectralInteractionParam_starDemandMatrix hN hρ]

/-- For `3 ≤ N`, `0 < ρ`, and `((N : ℝ) - 1) * ρ < 1`, the exact worst-case Price of Anarchy of
the star network is strictly larger than the scalar two-sided dominance bound
`poaBoundFun (((N : ℝ) - 1) * ρ)`. -/
theorem minPriceOfAnarchy_starDemandMatrix_gt_rowSum {N : ℕ} (hN : 3 ≤ N) {ρ : ℝ} (hρ : 0 < ρ)
    (hdom : ((N : ℝ) - 1) * ρ < 1) :
    poaBoundFun (((N : ℝ) - 1) * ρ) < minPriceOfAnarchy (starDemandMatrix N ρ) := by
  rw [minPriceOfAnarchy_starDemandMatrix (by omega) hρ.le hdom]
  have hN_gt : (1 : ℝ) < (N : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hsqrt_pos : 0 < Real.sqrt ((N : ℝ) - 1) := Real.sqrt_pos.mpr (by linarith)
  have hsqrt_gt1 : 1 < Real.sqrt ((N : ℝ) - 1) := by rw [Real.lt_sqrt zero_le_one]; linarith
  have hsqrt_lt : Real.sqrt ((N : ℝ) - 1) < (N : ℝ) - 1 := by
    calc Real.sqrt ((N : ℝ) - 1) = Real.sqrt ((N : ℝ) - 1) * 1 := (mul_one _).symm
      _ < Real.sqrt ((N : ℝ) - 1) * Real.sqrt ((N : ℝ) - 1) :=
          mul_lt_mul_of_pos_left hsqrt_gt1 hsqrt_pos
      _ = (N : ℝ) - 1 := Real.mul_self_sqrt (by linarith)
  have hlt : ρ * Real.sqrt ((N : ℝ) - 1) < ((N : ℝ) - 1) * ρ := by nlinarith
  exact strictAntiOn_poaBoundFun ⟨mul_nonneg hρ.le hsqrt_pos.le, hlt.trans hdom⟩
    ⟨by positivity, hdom⟩ hlt

/-- Numerical benchmark for the `N = 5` star network with `ρ = 3 / 20` (`0.15`):
`max_i μ_i = 3 / 5` (`0.6`), `μ_spectral = 3 / 10` (`0.3`), scalar bound `40 / 49` (`≈ 0.816`),
and exact `minPriceOfAnarchy = 280 / 289` (`≈ 0.969`). -/
theorem ex_star_five_numerical :
    Finset.univ.sup' Finset.univ_nonempty
        (localDiagDomTwoSided (starDemandMatrix 5 (3 / 20))) = 3 / 5 ∧
      spectralInteractionParam (starDemandMatrix 5 (3 / 20)) = 3 / 10 ∧
      poaBoundFun (3 / 5) = 40 / 49 ∧
      minPriceOfAnarchy (starDemandMatrix 5 (3 / 20)) = 280 / 289 ∧
      (40 / 49 : ℝ) < 280 / 289 := by
  have hsqrt4 : Real.sqrt (((5 : ℕ) : ℝ) - 1) = 2 := by
    rw [show ((5 : ℕ) : ℝ) - 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_, ?_, ?_, by norm_num⟩
  · rw [sup'_localDiagDomTwoSided_starDemandMatrix (by omega) (by norm_num)]; norm_num
  · rw [spectralInteractionParam_starDemandMatrix (by omega) (by norm_num), hsqrt4]; norm_num
  · rw [poaBoundFun_def]; norm_num
  · rw [minPriceOfAnarchy_starDemandMatrix (by omega) (by norm_num) (by norm_num), hsqrt4,
      poaBoundFun_def]
    norm_num

end StarNetwork

/-! ### Symmetric Complement Specialization Witness (`paper.tex:2089–2095`) -/

section ComplementWitness

/-- Symmetric `3 × 3` complement demand sensitivity matrix with diagonal `-1` and off-diagonal
`-1 / 4`, illustrating in the symmetric specialization (`paper.tex:2089–2095`) that
`λ_max(M_norm) < μ_spectral` and `minPriceOfAnarchy ≠ poaBoundFun (spectralInteractionParam _)`. -/
noncomputable def complementExample3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![(-1 : ℝ), -(1 / 4), -(1 / 4)],
    ![-(1 / 4), -1, -(1 / 4)], ![-(1 / 4), -(1 / 4), -1]]

theorem complementExample3_def :
    complementExample3 =
      Matrix.of ![![(-1 : ℝ), -(1 / 4), -(1 / 4)],
        ![-(1 / 4), -1, -(1 / 4)], ![-(1 / 4), -(1 / 4), -1]] := by rfl

@[simp]
theorem complementExample3_apply (i j : Fin 3) :
    complementExample3 i j = if i = j then -1 else -(1 / 4) := by
  fin_cases i <;> fin_cases j <;> simp [complementExample3_def]

/-- `complementExample3` is symmetric. -/
theorem isSymm_complementExample3 : complementExample3.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `normInteractionMatrix complementExample3` is symmetric. -/
theorem isSymm_normInteractionMatrix_complementExample3 :
    (normInteractionMatrix complementExample3).IsSymm :=
  isSymm_normInteractionMatrix isSymm_complementExample3

/-- Witness properties of `complementExample3`: it satisfies negative own-price effects and
two-sided strict diagonal dominance with `μ = 1 / 2 < 1`, while `λ_max(M_norm) = 1 / 4`,
`λ_min(M_norm) = -1 / 2`, `μ_spectral = 1 / 2`, `minPriceOfAnarchy = 24 / 25`,
`poaBoundFun μ_spectral = 8 / 9`, and `minPriceOfAnarchy ≠ poaBoundFun μ_spectral`. -/
theorem complementExample3_witness :
    let hM := Matrix.isHermitian_iff_isSymm.mpr isSymm_normInteractionMatrix_complementExample3
    complementExample3.IsSymm ∧ (∀ i, complementExample3 i i < 0) ∧
      ((0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) < 1) ∧
      (∀ i, max (∑ j ∈ Finset.univ.erase i, |complementExample3 i j|)
          (∑ j ∈ Finset.univ.erase i, |complementExample3 j i|) ≤
        (1 / 2) * |complementExample3 i i|) ∧
      hM.maxEigenvalue = 1 / 4 ∧ hM.minEigenvalue = -(1 / 2) ∧
      spectralInteractionParam complementExample3 = 1 / 2 ∧
      hM.maxEigenvalue ≠ spectralInteractionParam complementExample3 ∧
      minPriceOfAnarchy complementExample3 = 24 / 25 ∧
      poaBoundFun (spectralInteractionParam complementExample3) = 8 / 9 ∧
      minPriceOfAnarchy complementExample3 ≠
        poaBoundFun (spectralInteractionParam complementExample3) := by
  intro hM
  have hneg : ∀ i, complementExample3 i i < 0 := fun i ↦ by fin_cases i <;> norm_num
  have hdom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |complementExample3 i j|)
      (∑ j ∈ Finset.univ.erase i, |complementExample3 j i|) ≤
      (1 / 2) * |complementExample3 i i| := fun i ↦ by fin_cases i <;> norm_num [Fin.sum_univ_three]
  set M := normInteractionMatrix complementExample3
  have hM_apply : ∀ i j : Fin 3, M i j = if i = j then 0 else -(1 / 4) := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [M, normInteractionMatrix_apply]
  set vStar : Fin 3 → ℝ := ![1, -1, 0]; set uOnes : Fin 3 → ℝ := ![1, 1, 1]
  have hvStar_ne : vStar ≠ 0 := fun h0 ↦ by have := congrFun h0 0; norm_num [vStar] at this
  have huOnes_ne : uOnes ≠ 0 := fun h0 ↦ by have := congrFun h0 0; norm_num [uOnes] at this
  have hvStar_eig : M *ᵥ vStar = (1 / 4 : ℝ) • vStar := by
    ext i; fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hM_apply, vStar]
  have huOnes_eig : M *ᵥ uOnes = (-(1 / 2) : ℝ) • uOnes := by
    ext i; fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hM_apply, uOnes]
  have hquad_eq : ∀ x : Fin 3 → ℝ,
      x ⬝ᵥ (M *ᵥ x) = -(1 / 2) * (x 0 * x 1 + x 0 * x 2 + x 1 * x 2) := fun x ↦ by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, hM_apply]; norm_num; ring
  have hquad_hi : ∀ x : Fin 3 → ℝ, x ⬝ᵥ (M *ᵥ x) ≤ (1 / 4) * (x ⬝ᵥ x) := fun x ↦ by
    rw [hquad_eq x]; simp only [dotProduct, Fin.sum_univ_three]
    nlinarith [sq_nonneg (x 0 + x 1 + x 2)]
  have hquad_lo : ∀ x : Fin 3 → ℝ, (-(1 / 2)) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x) := fun x ↦ by
    rw [hquad_eq x]; simp only [dotProduct, Fin.sum_univ_three]
    nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0 - x 2), sq_nonneg (x 1 - x 2)]
  have hmax : hM.maxEigenvalue = 1 / 4 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨k, hk⟩ := hM.isGreatest_range_eigenvalues_maxEigenvalue.1
      have h1 := hquad_hi ⇑(hM.eigenvectorBasis k)
      rw [hM.mulVec_eigenvectorBasis k, dotProduct_smul, smul_eq_mul, hk] at h1
      exact (mul_le_mul_iff_left₀ (dotProduct_self_pos (eigenvectorBasis_ne_zero hM k))).mp h1
    · obtain ⟨k, hk⟩ := hM.spectrum_real_eq_range_eigenvalues ▸
        Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨vStar, hvStar_ne, hvStar_eig⟩
      exact hk ▸ hM.eigenvalues_le_maxEigenvalue k
  have hmin : hM.minEigenvalue = -(1 / 2) := by
    refine le_antisymm ?_ ?_
    · obtain ⟨k, hk⟩ := hM.spectrum_real_eq_range_eigenvalues ▸
        Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨uOnes, huOnes_ne, huOnes_eig⟩
      exact hk ▸ hM.minEigenvalue_le_eigenvalues k
    · obtain ⟨k, hk⟩ := hM.isLeast_range_eigenvalues_minEigenvalue.1
      have h1 := hquad_lo ⇑(hM.eigenvectorBasis k)
      rw [hM.mulVec_eigenvectorBasis k, dotProduct_smul, smul_eq_mul, hk] at h1
      exact (mul_le_mul_iff_left₀ (dotProduct_self_pos (eigenvectorBasis_ne_zero hM k))).mp h1
  have hspec : spectralInteractionParam complementExample3 = 1 / 2 := by
    rw [spectralInteractionParam_def, hM.l2_opNorm_eq_max_abs_minEigenvalue_maxEigenvalue,
      hmax, hmin]; norm_num
  have hminPoA : minPriceOfAnarchy complementExample3 = 24 / 25 := by
    rw [(minPriceOfAnarchy_eq_min_poaBoundFun_extrema_of_isSymm
        isSymm_normInteractionMatrix_complementExample3 hneg (by norm_num) hdom).1,
      hmax, hmin, poaBoundFun_def, poaBoundFun_def]; norm_num
  have hpoa_spec : poaBoundFun (spectralInteractionParam complementExample3) = 8 / 9 := by
    rw [hspec, poaBoundFun_half]
  exact ⟨isSymm_complementExample3, hneg, ⟨by norm_num, by norm_num⟩, hdom, hmax, hmin, hspec,
    by rw [hmax, hspec]; norm_num, hminPoA, hpoa_spec, by rw [hminPoA, hpoa_spec]; norm_num⟩

end ComplementWitness

end Papers.arxiv_2601_18117
