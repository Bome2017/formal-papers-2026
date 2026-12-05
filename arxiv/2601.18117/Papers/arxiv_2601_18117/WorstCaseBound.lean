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

public import Papers.arxiv_2601_18117.SpectralPoA
public import Papers.arxiv_2601_18117.Tightness

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Worst-Case Price of Anarchy Bound via Diagonal Dominance

Formalizes Section 4.3 and Appendices B.7–B.8 of `paper.tex`
(`arXiv:2601.18117v2`, Chen–Jiang–Jasin) for general asymmetric `B` under negative own-price
effects and two-sided strict diagonal dominance (`μ < 1`): diagonal square-root factorizations,
normalized interaction bounds
(`‖M_norm‖_2 ≤ μ` and `C H⁻¹ Cᵀ ≤ (μ^2/(1 - μ)) D`), the direct
revenue-gap proof of `4(1 - μ)/(2 - μ)^2 ≤ PoA_min(B)`, tightness, and properties of `poaBoundFun`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_18117

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

private lemma loewner_congr {ι : Type*} [Fintype ι] {A C : Matrix ι ι ℝ} (T : Matrix ι ι ℝ)
    (hT : T.IsSymm) (hAC : A ≤ C) : T * A * T ≤ T * C * T := by
  rw [Matrix.le_iff, show T * C * T - T * A * T = Tᴴ * (C - A) * T by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hT.eq, Matrix.mul_sub, Matrix.sub_mul]]
  exact (Matrix.le_iff.mp hAC).conjTranspose_mul_mul_same T
private lemma dotProduct_mulVec_le_of_loewner {ι : Type*} [Fintype ι] {A C : Matrix ι ι ℝ}
    (hAC : A ≤ C) (x : ι → ℝ) : x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ (C *ᵥ x) := by
  simpa only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] using
    (Matrix.le_iff.mp hAC).dotProduct_mulVec_nonneg x
private lemma loewner_le_of_dotProduct_mulVec {ι : Type*} [Fintype ι] {A C : Matrix ι ι ℝ}
    (hA : A.IsSymm) (hC : C.IsSymm) (h : ∀ x : ι → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ (C *ᵥ x)) :
    A ≤ C := by
  rw [Matrix.le_iff]; refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (hC.sub hA)) fun x ↦ ?_
  simpa only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] using h x
private lemma dotProduct_conj_transpose_mulVec {ι : Type*} [Fintype ι]
    (C M : Matrix ι ι ℝ) (v : ι → ℝ) :
    v ⬝ᵥ ((C * M * Cᵀ) *ᵥ v) = (Cᵀ *ᵥ v) ⬝ᵥ (M *ᵥ (Cᵀ *ᵥ v)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]
private lemma inv_ownPriceDiag_eq_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB_neg : ∀ i, B i i < 0) :
    (ownPriceDiag B)⁻¹ = Matrix.diagonal (fun i ↦ (-B i i)⁻¹) := by
  apply Matrix.inv_eq_right_inv; rw [ownPriceDiag_def, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]; congr 1; ext i; exact mul_inv_cancel₀ (neg_pos.mpr (hB_neg i)).ne'

/-! ### Diagonal Square Roots and Normalized Factorizations -/

section NormalizedFactorizations

variable {ι : Type*}

/-- Symmetry of `normInteractionSymm B = (M_norm + M_normᵀ) / 2`. -/
theorem isSymm_normInteractionSymm [DecidableEq ι] (B : Matrix ι ι ℝ) :
    (normInteractionSymm B).IsSymm := by rw [normInteractionSymm_def]; exact isSymm_symmPart _

/-- Hermiticity of `normInteractionSymm B = (M_norm + M_normᵀ) / 2`. -/
theorem isHermitian_normInteractionSymm [DecidableEq ι] (B : Matrix ι ι ℝ) :
    (normInteractionSymm B).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_normInteractionSymm B)

variable [Fintype ι] [DecidableEq ι]

/-- Explicit diagonal formula `D^{1/2} = diag(sqrt(-b_11), ..., sqrt(-b_NN))`. -/
theorem sqrt_ownPriceDiag_eq_diagonal {B : Matrix ι ι ℝ} (hB_neg : ∀ i, B i i < 0) :
    CFC.sqrt (ownPriceDiag B) = Matrix.diagonal (fun i ↦ Real.sqrt (-B i i)) := by
  rw [CFC.sqrt_eq_iff _ _ (ownPriceDiag_posDef hB_neg).posSemidef.nonneg
      (Matrix.posSemidef_diagonal_iff.mpr fun i ↦ Real.sqrt_nonneg (-B i i)).nonneg,
    Matrix.diagonal_mul_diagonal, ownPriceDiag_def]
  congr 1; ext i; exact Real.mul_self_sqrt (neg_pos.mpr (hB_neg i)).le

/-- Explicit diagonal formula `(D⁻¹)^{1/2} = diag(sqrt(-b_11)⁻¹, ..., sqrt(-b_NN)⁻¹)`. -/
theorem sqrt_inv_ownPriceDiag_eq_diagonal {B : Matrix ι ι ℝ} (hB_neg : ∀ i, B i i < 0) :
    CFC.sqrt (ownPriceDiag B)⁻¹ = Matrix.diagonal (fun i ↦ (Real.sqrt (-B i i))⁻¹) := by
  rw [CFC.sqrt_eq_iff _ _ (ownPriceDiag_posDef hB_neg).inv.posSemidef.nonneg
      (Matrix.posSemidef_diagonal_iff.mpr fun i ↦ inv_nonneg.mpr
        (Real.sqrt_nonneg (-B i i))).nonneg, Matrix.diagonal_mul_diagonal,
    inv_ownPriceDiag_eq_diagonal hB_neg]
  congr 1; ext i; rw [← mul_inv, Real.mul_self_sqrt (neg_pos.mpr (hB_neg i)).le]

/-- Explicit diagonal formula `(D^{1/2})⁻¹ = diag(sqrt(-b_11)⁻¹, ..., sqrt(-b_NN)⁻¹)`. -/
theorem inv_sqrt_ownPriceDiag_eq_diagonal {B : Matrix ι ι ℝ} (hB_neg : ∀ i, B i i < 0) :
    (CFC.sqrt (ownPriceDiag B))⁻¹ = Matrix.diagonal (fun i ↦ (Real.sqrt (-B i i))⁻¹) := by
  rw [(ownPriceDiag_posDef hB_neg).posSemidef.inv_sqrt, sqrt_inv_ownPriceDiag_eq_diagonal hB_neg]

private lemma sqrt_mul_sqrt_inv_ownPriceDiag {B : Matrix ι ι ℝ} (hB_neg : ∀ i, B i i < 0) :
    CFC.sqrt (ownPriceDiag B) * CFC.sqrt (ownPriceDiag B)⁻¹ = 1 := by
  rw [sqrt_ownPriceDiag_eq_diagonal hB_neg, sqrt_inv_ownPriceDiag_eq_diagonal hB_neg,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext i; exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (neg_pos.mpr (hB_neg i))).ne'
private lemma sqrt_inv_mul_sqrt_ownPriceDiag {B : Matrix ι ι ℝ} (hB_neg : ∀ i, B i i < 0) :
    CFC.sqrt (ownPriceDiag B)⁻¹ * CFC.sqrt (ownPriceDiag B) = 1 := by
  rw [sqrt_ownPriceDiag_eq_diagonal hB_neg, sqrt_inv_ownPriceDiag_eq_diagonal hB_neg,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext i; exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (neg_pos.mpr (hB_neg i))).ne'

/-- Matrix congruence formula `M_norm = D^{-1/2} C D^{-1/2}` (`eq:M-norm-matrix`). -/
theorem normInteractionMatrix_eq_conj {B : Matrix ι ι ℝ} (hB_neg : ∀ i, B i i < 0) :
    normInteractionMatrix B =
      CFC.sqrt (ownPriceDiag B)⁻¹ * offDiagPart B * CFC.sqrt (ownPriceDiag B)⁻¹ := by
  rw [sqrt_inv_ownPriceDiag_eq_diagonal hB_neg]; ext i j
  rw [normInteractionMatrix_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, offDiagPart_apply]
  split_ifs with h
  · simp
  · rw [Real.sqrt_mul (neg_pos.mpr (hB_neg i)).le, div_eq_mul_inv, mul_inv]; ring

/-- Matrix congruence formula `C = D^{1/2} M_norm D^{1/2}`. -/
theorem offDiagPart_eq_conj_normInteractionMatrix {B : Matrix ι ι ℝ} (hB_neg : ∀ i, B i i < 0) :
    offDiagPart B =
      CFC.sqrt (ownPriceDiag B) * normInteractionMatrix B * CFC.sqrt (ownPriceDiag B) := by
  rw [normInteractionMatrix_eq_conj hB_neg]; simp only [Matrix.mul_assoc]
  rw [sqrt_inv_mul_sqrt_ownPriceDiag hB_neg, Matrix.mul_one, ← Matrix.mul_assoc,
    sqrt_mul_sqrt_inv_ownPriceDiag hB_neg, Matrix.one_mul]

/-- Matrix congruence formula `S = D^{-1/2} (B_s + D) D^{-1/2}`. -/
theorem normInteractionSymm_eq_conj {B : Matrix ι ι ℝ} (hB_neg : ∀ i, B i i < 0) :
    normInteractionSymm B =
      CFC.sqrt (ownPriceDiag B)⁻¹ * (symmPart B + ownPriceDiag B) *
        CFC.sqrt (ownPriceDiag B)⁻¹ := by
  rw [normInteractionSymm_def, symmPart_def, normInteractionMatrix_eq_conj hB_neg,
    Matrix.transpose_mul, Matrix.transpose_mul,
    (by rw [sqrt_inv_ownPriceDiag_eq_diagonal hB_neg]
        exact Matrix.isSymm_diagonal _ : (CFC.sqrt (ownPriceDiag B)⁻¹).IsSymm).eq,
    offDiagPart_def, Matrix.transpose_add,
    (by rw [ownPriceDiag_def]; exact Matrix.isSymm_diagonal _ : (ownPriceDiag B).IsSymm).eq,
    ← Matrix.mul_assoc, ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.smul_mul, ← Matrix.mul_smul,
    show (1 / 2 : ℝ) • (B + ownPriceDiag B + (Bᵀ + ownPriceDiag B)) = symmPart B + ownPriceDiag B
      by ext i j; simp [symmPart_apply]; ring]

/-- Symmetric factorization `H = D^{1/2} (I - S) D^{1/2}`. -/
theorem demandPosH_eq_factor_symm {B : Matrix ι ι ℝ} (hB_neg : ∀ i, B i i < 0) :
    demandPosH B =
      CFC.sqrt (ownPriceDiag B) * (1 - normInteractionSymm B) * CFC.sqrt (ownPriceDiag B) := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    CFC.sqrt_mul_sqrt_self _ (ownPriceDiag_posDef hB_neg).posSemidef.nonneg,
    normInteractionSymm_eq_conj hB_neg]; simp only [Matrix.mul_assoc]
  rw [sqrt_inv_mul_sqrt_ownPriceDiag hB_neg, Matrix.mul_one, ← Matrix.mul_assoc,
    sqrt_mul_sqrt_inv_ownPriceDiag hB_neg, Matrix.one_mul, demandPosH_def]; abel

end NormalizedFactorizations

/-! ### Spectral Norm Bounds and `lem:interaction-norm` -/

section InteractionNormBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Operator-norm contraction `‖S‖_2 ≤ ‖M_norm‖_2` (`lem:interaction-norm`). -/
theorem l2_opNorm_normInteractionSymm_le (B : Matrix ι ι ℝ) :
    ‖normInteractionSymm B‖ ≤ spectralInteractionParam B := by
  rw [normInteractionSymm_def, symmPart_def, spectralInteractionParam_def, norm_smul,
    show ‖(1 / 2 : ℝ)‖ = 1 / 2 by norm_num]
  have hT : ‖(normInteractionMatrix B)ᵀ‖ = ‖normInteractionMatrix B‖ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.l2_opNorm_conjTranspose (normInteractionMatrix B)
  linarith [(norm_add_le (normInteractionMatrix B) (normInteractionMatrix B)ᵀ).trans_eq
    (by rw [hT, ← two_mul])]

/-- Eigenvalues of `S = normInteractionSymm B` lie in `[-μ_spectral, μ_spectral]`. -/
theorem normInteractionSymm_eigenvalues_mem_Icc (B : Matrix ι ι ℝ) (i : ι) :
    (isHermitian_normInteractionSymm B).eigenvalues i ∈
      Set.Icc (-spectralInteractionParam B) (spectralInteractionParam B) := by
  set hS := isHermitian_normInteractionSymm B; have h := norm_le_pi_norm hS.eigenvalues i
  rw [Real.norm_eq_abs, ← hS.l2_opNorm_eq_norm_eigenvalues] at h
  exact abs_le.mp (h.trans (l2_opNorm_normInteractionSymm_le B))

private lemma normInteractionSymm_spectral_sub (B : Matrix ι ι ℝ) (c : ℝ) :
    c • (1 : Matrix ι ι ℝ) - normInteractionSymm B =
      Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ)
        (isHermitian_normInteractionSymm B).eigenvectorUnitary
        (Matrix.diagonal fun i ↦ c - (isHermitian_normInteractionSymm B).eigenvalues i) := by
  set hS := isHermitian_normInteractionSymm B
  set φ := Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) hS.eigenvectorUnitary
  conv_lhs => rw [show normInteractionSymm B = φ (Matrix.diagonal hS.eigenvalues) by
    simpa only [φ, RCLike.ofReal_real_eq_id, Function.id_comp] using hS.spectral_theorem]
  rw [← map_one φ, ← map_smul, ← map_sub, ← Matrix.diagonal_one, ← Matrix.diagonal_smul,
    ← Matrix.diagonal_sub]; simp only [Pi.smul_def, smul_eq_mul, mul_one]

/-- Loewner lower bound `(1 - μ_spectral) • I ≤ I - S`. -/
theorem one_sub_normInteractionSymm_loewner (B : Matrix ι ι ℝ) :
    (1 - spectralInteractionParam B) • (1 : Matrix ι ι ℝ) ≤ 1 - normInteractionSymm B := by
  rw [Matrix.le_iff, show (1 - normInteractionSymm B) -
      (1 - spectralInteractionParam B) • (1 : Matrix ι ι ℝ) =
      spectralInteractionParam B • (1 : Matrix ι ι ℝ) - normInteractionSymm B by
      rw [sub_smul, one_smul]; abel,
    normInteractionSymm_spectral_sub, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
  exact (Matrix.posSemidef_diagonal_iff.mpr fun i ↦
    sub_nonneg.mpr (normInteractionSymm_eigenvalues_mem_Icc B i).2).mul_mul_conjTranspose_same _

/-- Strict positive definiteness `0 ≺ I - S` when `spectralInteractionParam B < 1`. -/
theorem one_sub_normInteractionSymm_posDef {B : Matrix ι ι ℝ}
    (hμs : spectralInteractionParam B < 1) : (1 - normInteractionSymm B).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_one.sub (isHermitian_normInteractionSymm B)) fun x hx ↦ ?_
  have hxx : 0 < x ⬝ᵥ x := by
    simpa only [star_trivial, Matrix.one_mulVec] using Matrix.PosDef.one.dotProduct_mulVec_pos hx
  have hlo := dotProduct_mulVec_le_of_loewner (one_sub_normInteractionSymm_loewner B) x
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] at hlo
  simpa only [star_trivial] using (mul_pos (sub_pos.mpr hμs) hxx).trans_le hlo

/-- Loewner upper bound `(I - S)⁻¹ ≤ (1 - μ_spectral)⁻¹ • I` when `μ_spectral < 1`. -/
theorem inv_one_sub_normInteractionSymm_le {B : Matrix ι ι ℝ}
    (hμs : spectralInteractionParam B < 1) :
    (1 - normInteractionSymm B)⁻¹ ≤
      (1 - spectralInteractionParam B)⁻¹ • (1 : Matrix ι ι ℝ) := by
  set hS := isHermitian_normInteractionSymm B
  set φ := Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) hS.eigenvectorUnitary
  have hinv : (1 - normInteractionSymm B)⁻¹ =
      φ (Matrix.diagonal fun i ↦ (1 - hS.eigenvalues i)⁻¹) := by
    rw [show 1 - normInteractionSymm B = φ (Matrix.diagonal fun i ↦ 1 - hS.eigenvalues i) by
      simpa only [one_smul] using normInteractionSymm_spectral_sub B 1]
    apply Matrix.inv_eq_right_inv; rw [← map_mul, Matrix.diagonal_mul_diagonal, ← map_one φ,
      ← Matrix.diagonal_one]; congr 2; ext i
    exact mul_inv_cancel₀ (by linarith [(normInteractionSymm_eigenvalues_mem_Icc B i).2])
  rw [Matrix.le_iff, show (1 - spectralInteractionParam B)⁻¹ • (1 : Matrix ι ι ℝ) =
      φ (Matrix.diagonal fun _ ↦ (1 - spectralInteractionParam B)⁻¹) by
    rw [← map_one φ, ← map_smul, ← Matrix.diagonal_one, ← Matrix.diagonal_smul]
    simp only [Pi.smul_def, smul_eq_mul, mul_one], hinv, ← map_sub, Matrix.diagonal_sub,
    Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
  exact (Matrix.posSemidef_diagonal_iff.mpr fun i ↦ sub_nonneg.mpr (inv_anti₀ (sub_pos.mpr hμs)
    (sub_le_sub_left (normInteractionSymm_eigenvalues_mem_Icc B i).2 1))).mul_mul_conjTranspose_same
    _

/-- Normalized inverse factorization `H⁻¹ = D^{-1/2} (I - S)⁻¹ D^{-1/2}`. -/
theorem demandPosH_inv_eq_conj_normInteractionSymm {B : Matrix ι ι ℝ}
    (hB_neg : ∀ i, B i i < 0) (hμs : spectralInteractionParam B < 1) :
    (demandPosH B)⁻¹ =
      CFC.sqrt (ownPriceDiag B)⁻¹ * (1 - normInteractionSymm B)⁻¹ *
        CFC.sqrt (ownPriceDiag B)⁻¹ := by
  let _ := (one_sub_normInteractionSymm_posDef hμs).isUnit.invertible
  apply Matrix.inv_eq_right_inv; rw [demandPosH_eq_factor_symm hB_neg]
  set S := CFC.sqrt (ownPriceDiag B); set T := CFC.sqrt (ownPriceDiag B)⁻¹
  rw [show (S * (1 - normInteractionSymm B) * S) * (T * (1 - normInteractionSymm B)⁻¹ * T) =
      S * (((1 - normInteractionSymm B) * (S * T)) * (1 - normInteractionSymm B)⁻¹ * T) by
    simp only [Matrix.mul_assoc], sqrt_mul_sqrt_inv_ownPriceDiag hB_neg, Matrix.mul_one,
    Matrix.mul_inv_of_invertible, Matrix.one_mul, sqrt_mul_sqrt_inv_ownPriceDiag hB_neg]

/-- Derives `0 ≤ μ` from negative own-price effects and two-sided diagonal dominance. -/
theorem nonneg_of_twoSided_diagDom [Nonempty ι] {B : Matrix ι ι ℝ} {μ : ℝ}
    (hB_neg : ∀ i, B i i < 0)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) : 0 ≤ μ := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have : 0 ≤ ∑ j ∈ Finset.univ.erase i, |B i j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have : 0 < |B i i| := abs_pos.mpr (hB_neg i).ne
  nlinarith [(le_max_left _ _).trans (hB_dom i)]

private lemma offDiagPart_abs_sum_row {B : Matrix ι ι ℝ} {μ : ℝ} (hB_neg : ∀ i, B i i < 0)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) (i : ι) :
    ∑ j, |offDiagPart B i j| ≤ μ * (-B i i) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), show |offDiagPart B i i| = 0 by simp,
    zero_add]
  simpa only [offDiagPart_apply, abs_of_neg (hB_neg i)] using (Finset.sum_congr rfl fun j hj ↦
    by simp only [(Finset.ne_of_mem_erase hj).symm, ↓reduceIte]).trans_le
    ((le_max_left _ _).trans (hB_dom i))

private lemma offDiagPart_inv_diag_mulVec_norm_sq_le_aux {B : Matrix ι ι ℝ} {μ : ℝ}
    (hB_neg : ∀ i, B i i < 0) (hμ0 : 0 ≤ μ)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) (v : ι → ℝ) :
    ∑ i, ((offDiagPart B *ᵥ v) i) ^ 2 / (-B i i) ≤ μ ^ 2 * (v ⬝ᵥ (ownPriceDiag B *ᵥ v)) := by
  set C := offDiagPart B
  have hpt (i : ι) : ((C *ᵥ v) i) ^ 2 / (-B i i) ≤ μ * ∑ j, |C i j| * v j ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j ↦ Real.sqrt |C i j|) (fun j ↦ Real.sqrt |C i j| * |v j|)
    simp only [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _), Real.sq_sqrt (abs_nonneg _),
      mul_pow, sq_abs] at hcs
    have htri : |(C *ᵥ v) i| ≤ ∑ j, |C i j| * |v j| :=
      (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ abs_mul _ _)
    rw [div_le_iff₀ (neg_pos.mpr (hB_neg i)), ← sq_abs]
    exact ((pow_le_pow_left₀ (abs_nonneg _) htri 2).trans hcs).trans ((mul_le_mul_of_nonneg_right
      (offDiagPart_abs_sum_row hB_neg hB_dom i)
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))).trans_eq (by ring))
  have hcol_le : ∑ j, v j ^ 2 * ∑ i, |C i j| ≤ μ * (v ⬝ᵥ (ownPriceDiag B *ᵥ v)) := by
    rw [show v ⬝ᵥ (ownPriceDiag B *ᵥ v) = ∑ j, (-B j j) * v j ^ 2 by
      simp only [dotProduct, ownPriceDiag_def, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun j _ ↦ by ring, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ (mul_le_mul_of_nonneg_left (by
      simpa only [show ∀ i, C i j = offDiagPart Bᵀ j i by intro i; simp [C, eq_comm],
        Matrix.transpose_apply] using offDiagPart_abs_sum_row (B := Bᵀ) hB_neg
        (fun i ↦ by simpa only [Matrix.transpose_apply, max_comm] using hB_dom i) j :
      ∑ i, |C i j| ≤ μ * (-B j j)) (sq_nonneg _)).trans_eq (by ring)
  exact ((Finset.sum_le_sum fun i _ ↦ hpt i).trans_eq (by
    rw [← Finset.mul_sum, Finset.sum_comm]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)).trans
    ((mul_le_mul_of_nonneg_left hcol_le hμ0).trans_eq (by ring))

/-- Weighted Cauchy–Schwarz bound `∑ i, ((C *ᵥ v) i)^2 / (-B i i) ≤ μ^2 * (vᵀ D v)`
(`lem:interaction-norm`). -/
theorem offDiagPart_inv_diag_mulVec_norm_sq_le {B : Matrix ι ι ℝ} {μ : ℝ}
    (hB_neg : ∀ i, B i i < 0)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) (v : ι → ℝ) :
    ∑ i, ((offDiagPart B *ᵥ v) i) ^ 2 / (-B i i) ≤ μ ^ 2 * (v ⬝ᵥ (ownPriceDiag B *ᵥ v)) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp
  · exact offDiagPart_inv_diag_mulVec_norm_sq_le_aux hB_neg
      (nonneg_of_twoSided_diagDom hB_neg hB_dom) hB_dom v

/-- Transpose weighted Cauchy–Schwarz bound
`∑ i, (((offDiagPart B)ᵀ *ᵥ v) i)^2 / (-B i i) ≤ μ^2 * (vᵀ D v)` (`lem:interaction-norm`). -/
theorem offDiagPart_transpose_inv_diag_mulVec_norm_sq_le {B : Matrix ι ι ℝ} {μ : ℝ}
    (hB_neg : ∀ i, B i i < 0)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) (v : ι → ℝ) :
    ∑ i, (((offDiagPart B)ᵀ *ᵥ v) i) ^ 2 / (-B i i) ≤ μ ^ 2 * (v ⬝ᵥ (ownPriceDiag B *ᵥ v)) := by
  simpa only [show offDiagPart Bᵀ = (offDiagPart B)ᵀ by ext i j; simp [eq_comm],
    show ownPriceDiag Bᵀ = ownPriceDiag B by ext i j; simp, Matrix.transpose_apply] using
    offDiagPart_inv_diag_mulVec_norm_sq_le (B := Bᵀ) hB_neg
      (fun i ↦ by simpa only [Matrix.transpose_apply, max_comm] using hB_dom i) v

/-- Spectral norm bound `‖M_norm‖_2 ≤ μ` (`lem:interaction-norm`). -/
theorem spectralInteractionParam_le_of_twoSided {B : Matrix ι ι ℝ} {μ : ℝ}
    (hB_neg : ∀ i, B i i < 0) (hμ0 : 0 ≤ μ)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) :
    spectralInteractionParam B ≤ μ := by
  rw [spectralInteractionParam_def, ← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hμ0 fun z ↦ ?_
  set T := CFC.sqrt (ownPriceDiag B)⁻¹; set v : ι → ℝ := T *ᵥ z.ofLp
  have hT : T = Matrix.diagonal (fun i ↦ (Real.sqrt (-B i i))⁻¹) :=
    sqrt_inv_ownPriceDiag_eq_diagonal hB_neg
  have hnorm_sq : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (normInteractionMatrix B) z‖ ^ 2 =
      ∑ i, ((offDiagPart B *ᵥ v) i) ^ 2 / (-B i i) := by
    rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (normInteractionMatrix B) z).ofLp i‖ ^ 2 = _
    rw [Matrix.ofLp_toEuclideanCLM, normInteractionMatrix_eq_conj hB_neg, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, show CFC.sqrt (ownPriceDiag B)⁻¹ *ᵥ offDiagPart B *ᵥ v =
        T *ᵥ (offDiagPart B *ᵥ v) from rfl, hT, Matrix.mulVec_diagonal, Real.norm_eq_abs, sq_abs,
      mul_pow, inv_pow, Real.sq_sqrt (neg_pos.mpr (hB_neg i)).le, div_eq_inv_mul]
  have hv_norm : v ⬝ᵥ (ownPriceDiag B *ᵥ v) = ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp only [dotProduct, ownPriceDiag_def,
      Matrix.mulVec_diagonal, v, hT]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Real.norm_eq_abs, sq_abs]
    field_simp [(Real.sqrt_pos.mpr (neg_pos.mpr (hB_neg i))).ne']
    rw [Real.sq_sqrt (neg_pos.mpr (hB_neg i)).le]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hμ0 (norm_nonneg _))).mp (by
    rw [hnorm_sq, mul_pow, ← hv_norm]
    exact offDiagPart_inv_diag_mulVec_norm_sq_le_aux hB_neg hμ0 hB_dom v)

/-- Loewner bound `C D⁻¹ Cᵀ ≤ μ^2 D` (`lem:interaction-norm`). -/
theorem offDiagPart_conj_inv_diag_le {B : Matrix ι ι ℝ} {μ : ℝ}
    (hB_neg : ∀ i, B i i < 0) (hμ0 : 0 ≤ μ)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) :
    offDiagPart B * (ownPriceDiag B)⁻¹ * (offDiagPart B)ᵀ ≤ (μ ^ 2) • ownPriceDiag B := by
  refine loewner_le_of_dotProduct_mulVec (by rw [Matrix.IsSymm, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose,
      (by rw [inv_ownPriceDiag_eq_diagonal hB_neg]
          exact Matrix.isSymm_diagonal _ : ((ownPriceDiag B)⁻¹).IsSymm).eq, Matrix.mul_assoc])
    (by rw [ownPriceDiag_def]; exact (Matrix.isSymm_diagonal _).smul _) fun v ↦ ?_
  rw [dotProduct_conj_transpose_mulVec, inv_ownPriceDiag_eq_diagonal hB_neg,
    show ((offDiagPart B)ᵀ *ᵥ v) ⬝ᵥ (Matrix.diagonal (fun i ↦ (-B i i)⁻¹) *ᵥ
      ((offDiagPart B)ᵀ *ᵥ v)) = ∑ i, (((offDiagPart B)ᵀ *ᵥ v) i) ^ 2 / (-B i i) by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [div_eq_inv_mul]; ring,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  simpa only [show offDiagPart Bᵀ = (offDiagPart B)ᵀ by ext i j; simp [eq_comm],
    show ownPriceDiag Bᵀ = ownPriceDiag B by ext i j; simp, Matrix.transpose_apply] using
    offDiagPart_inv_diag_mulVec_norm_sq_le_aux (B := Bᵀ) hB_neg hμ0
      (fun i ↦ by simpa only [Matrix.transpose_apply, max_comm] using hB_dom i) v

/-- Loewner bound `H⁻¹ ≤ (1 - μ)⁻¹ D⁻¹` (`lem:interaction-norm`). -/
theorem demandPosH_inv_le_inv_one_sub_mul_inv_diag {B : Matrix ι ι ℝ} {μ : ℝ}
    (hB_neg : ∀ i, B i i < 0) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) :
    (demandPosH B)⁻¹ ≤ (1 - μ)⁻¹ • (ownPriceDiag B)⁻¹ := by
  have hμs_le := spectralInteractionParam_le_of_twoSided hB_neg hμ0 hB_dom
  have hμs1 : spectralInteractionParam B < 1 := hμs_le.trans_lt hμ1
  have hc := loewner_congr (CFC.sqrt (ownPriceDiag B)⁻¹)
    (by rw [sqrt_inv_ownPriceDiag_eq_diagonal hB_neg]; exact Matrix.isSymm_diagonal _)
    ((inv_one_sub_normInteractionSymm_le hμs1).trans (by
      rw [Matrix.le_iff, ← sub_smul]; exact Matrix.PosSemidef.one.smul
        (sub_nonneg.mpr (inv_anti₀ (sub_pos.mpr hμ1) (sub_le_sub_left hμs_le 1)))))
  rwa [← demandPosH_inv_eq_conj_normInteractionSymm hB_neg hμs1, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, CFC.sqrt_mul_sqrt_self _ (ownPriceDiag_posDef hB_neg).inv.posSemidef.nonneg]
    at hc

/-- **Normalized interaction bounds** (`lem:interaction-norm`):
`‖M_norm‖_2 ≤ μ` and `C H⁻¹ Cᵀ ≤ (μ^2 / (1 - μ)) D`. -/
theorem interaction_norm_bounds {B : Matrix ι ι ℝ} {μ : ℝ}
    (hB_neg : ∀ i, B i i < 0) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) :
    spectralInteractionParam B ≤ μ ∧
      offDiagPart B * (demandPosH B)⁻¹ * (offDiagPart B)ᵀ ≤
        (μ ^ 2 / (1 - μ)) • ownPriceDiag B := by
  refine ⟨spectralInteractionParam_le_of_twoSided hB_neg hμ0 hB_dom, ?_⟩
  refine loewner_le_of_dotProduct_mulVec (by rw [Matrix.IsSymm, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, (Matrix.isHermitian_iff_isSymm.mp
        (demandPosH_posDef hB_neg hμ1 hB_dom).inv.isHermitian).eq, Matrix.mul_assoc])
    (by rw [ownPriceDiag_def]; exact (Matrix.isSymm_diagonal _).smul _) fun v ↦ ?_
  rw [dotProduct_conj_transpose_mulVec]
  have h1 := dotProduct_mulVec_le_of_loewner
    (demandPosH_inv_le_inv_one_sub_mul_inv_diag hB_neg hμ0 hμ1 hB_dom) ((offDiagPart B)ᵀ *ᵥ v)
  have h2 := dotProduct_mulVec_le_of_loewner (offDiagPart_conj_inv_diag_le hB_neg hμ0 hB_dom) v
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    ← dotProduct_conj_transpose_mulVec (offDiagPart B) (ownPriceDiag B)⁻¹ v] at h1
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at h2 ⊢
  exact (h1.trans (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (sub_nonneg.mpr hμ1.le)))).trans_eq
    (by ring)

/-! ### Worst-Case Price of Anarchy Bound (`thm:PoA-mu-bound`) -/

omit [Fintype ι] in
private lemma demandPosG_sub_two_smul_demandPosH (B : Matrix ι ι ℝ) :
    demandPosG B - (2 : ℝ) • demandPosH B = (offDiagPart B)ᵀ := by
  ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, demandPosG_apply, demandPosH_apply,
    Matrix.transpose_apply, offDiagPart_apply, smul_eq_mul]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]; ring
private lemma demandPosG_mulVec_nashEquilibriumPrice {B : Matrix ι ι ℝ} {μ : ℝ} (a : ι → ℝ)
    (hB_neg : ∀ i, B i i < 0) (hμ1 : μ < 1)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) :
    demandPosG B *ᵥ nashEquilibriumPrice B a = a := by
  rw [demandPosG_def, Matrix.neg_mulVec, (isPricingNashEquilibrium_iff_nashMatrix_mulVec hB_neg).mp
    (existsUnique_isPricingNashEquilibrium a hB_neg hμ1 hB_dom).2, neg_neg]

/-- At the Nash equilibrium `x = nashEquilibriumPrice B a`, `R(x) = xᵀ D x`. -/
theorem revenue_nashEquilibriumPrice_eq_ownPriceDiag {B : Matrix ι ι ℝ} {μ : ℝ} (a : ι → ℝ)
    (hB_neg : ∀ i, B i i < 0) (hμ1 : μ < 1)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) :
    revenue a B (nashEquilibriumPrice B a) =
      nashEquilibriumPrice B a ⬝ᵥ (ownPriceDiag B *ᵥ nashEquilibriumPrice B a) := by
  set x := nashEquilibriumPrice B a
  rw [revenue_def, dotProduct_comm a x, ← dotProduct_add,
    show a + B *ᵥ x = ownPriceDiag B *ᵥ x by
      rw [← demandPosG_mulVec_nashEquilibriumPrice a hB_neg hμ1 hB_dom,
        demandPosG_eq_ownPriceDiag_sub, Matrix.sub_mulVec]; abel]

/-- Exact revenue difference around the Nash equilibrium `x = nashEquilibriumPrice B a`. -/
theorem revenue_sub_nash_eq {B : Matrix ι ι ℝ} {μ : ℝ} (a : ι → ℝ)
    (hB_neg : ∀ i, B i i < 0) (hμ1 : μ < 1)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) (p : ι → ℝ) :
    revenue a B p - revenue a B (nashEquilibriumPrice B a) =
      ((offDiagPart B)ᵀ *ᵥ nashEquilibriumPrice B a) ⬝ᵥ (p - nashEquilibriumPrice B a) -
        (p - nashEquilibriumPrice B a) ⬝ᵥ (demandPosH B *ᵥ (p - nashEquilibriumPrice B a)) := by
  set x := nashEquilibriumPrice B a; set Δ := p - x
  have ha_sub : a - (2 : ℝ) • (demandPosH B *ᵥ x) = (offDiagPart B)ᵀ *ᵥ x := by
    rw [← demandPosG_mulVec_nashEquilibriumPrice a hB_neg hμ1 hB_dom, ← Matrix.smul_mulVec,
      ← Matrix.sub_mulVec, demandPosG_sub_two_smul_demandPosH]
  have hsym : x ⬝ᵥ (demandPosH B *ᵥ Δ) = Δ ⬝ᵥ (demandPosH B *ᵥ x) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      (by rw [demandPosH_def]; exact (isSymm_symmPart B).neg : (demandPosH B).IsSymm).eq,
      dotProduct_comm]
  have hxp : (x + Δ) ⬝ᵥ (demandPosH B *ᵥ (x + Δ)) =
      x ⬝ᵥ (demandPosH B *ᵥ x) + 2 * (Δ ⬝ᵥ (demandPosH B *ᵥ x)) + Δ ⬝ᵥ (demandPosH B *ᵥ Δ) := by
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hsym]; ring
  have hadot : (a - (2 : ℝ) • (demandPosH B *ᵥ x)) ⬝ᵥ Δ =
      a ⬝ᵥ Δ - 2 * (Δ ⬝ᵥ (demandPosH B *ᵥ x)) := by
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm (demandPosH B *ᵥ x) Δ]
  rw [show p = x + Δ by dsimp only [Δ]; abel, revenue_eq_symmPart, revenue_eq_symmPart,
    show symmPart B = -demandPosH B by rw [demandPosH_def, neg_neg]]
  simp only [Matrix.neg_mulVec, dotProduct_neg]; rw [hxp, dotProduct_add, ← ha_sub, hadot]; ring

/-- Exact centralized-to-Nash revenue gap `R(p*) - R(x) = (1 / 4) xᵀ C H⁻¹ Cᵀ x`. -/
theorem revenue_centralOptimal_sub_nash {B : Matrix ι ι ℝ} {μ : ℝ} (a : ι → ℝ)
    (hB_neg : ∀ i, B i i < 0) (hμ1 : μ < 1)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) :
    revenue a B (centralOptimalPrice B a) - revenue a B (nashEquilibriumPrice B a) =
      (1 / 4 : ℝ) * (nashEquilibriumPrice B a ⬝ᵥ
        ((offDiagPart B * (demandPosH B)⁻¹ * (offDiagPart B)ᵀ) *ᵥ nashEquilibriumPrice B a)) := by
  set x := nashEquilibriumPrice B a; set H := demandPosH B; set w := (offDiagPart B)ᵀ *ᵥ x
  let _ : Invertible H := (demandPosH_posDef hB_neg hμ1 hB_dom).isUnit.invertible
  have ha_eq : a = (2 : ℝ) • (H *ᵥ x) + w := by
    dsimp only [w, H]; rw [← demandPosG_mulVec_nashEquilibriumPrice a hB_neg hμ1 hB_dom,
      ← demandPosG_sub_two_smul_demandPosH B, Matrix.sub_mulVec, Matrix.smul_mulVec]; abel
  have hΔ : centralOptimalPrice B a - x = (1 / 2 : ℝ) • (H⁻¹ *ᵥ w) := by
    rw [centralOptimalPrice_def, show (symmPart B)⁻¹ = -H⁻¹ by
      rw [← posDefRevL_eq_inv_demandPosH, posDefRevL_def, neg_neg], Matrix.neg_mulVec,
      neg_smul_neg, ha_eq, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.inv_mul_of_invertible, Matrix.one_mulVec, smul_add, smul_smul]; norm_num
  rw [revenue_sub_nash_eq a hB_neg hμ1 hB_dom (centralOptimalPrice B a)]
  change w ⬝ᵥ (centralOptimalPrice B a - x) -
    (centralOptimalPrice B a - x) ⬝ᵥ (H *ᵥ (centralOptimalPrice B a - x)) = _
  rw [show H *ᵥ (centralOptimalPrice B a - x) = (1 / 2 : ℝ) • w by
    rw [hΔ, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible,
      Matrix.one_mulVec], hΔ]
  simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [dotProduct_comm (H⁻¹ *ᵥ w) w,
    show w ⬝ᵥ (H⁻¹ *ᵥ w) = x ⬝ᵥ ((offDiagPart B * H⁻¹ * (offDiagPart B)ᵀ) *ᵥ x) from
      (dotProduct_conj_transpose_mulVec (offDiagPart B) H⁻¹ x).symm]; ring

/-- Universal lower bound `4(1 - μ) / (2 - μ)^2 ≤ priceOfAnarchy B a` (`thm:PoA-mu-bound`). -/
theorem poaBoundFun_le_priceOfAnarchy {B : Matrix ι ι ℝ} {μ : ℝ} {a : ι → ℝ} (ha : a ≠ 0)
    (hB_neg : ∀ i, B i i < 0) (hμ1 : μ < 1)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) :
    poaBoundFun μ ≤ priceOfAnarchy B a := by
  have : Nonempty ι := by obtain ⟨i, _⟩ := Function.ne_iff.mp ha; exact ⟨i⟩
  have hμ0 : 0 ≤ μ := nonneg_of_twoSided_diagDom hB_neg hB_dom
  set x := nashEquilibriumPrice B a; have h1μ := sub_pos.mpr hμ1
  have hle := mul_le_mul_of_nonneg_left (dotProduct_mulVec_le_of_loewner
    (interaction_norm_bounds hB_neg hμ0 hμ1 hB_dom).2 x) h1μ.le
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ h1μ.ne',
    ← revenue_nashEquilibriumPrice_eq_ownPriceDiag a hB_neg hμ1 hB_dom,
    show x ⬝ᵥ ((offDiagPart B * (demandPosH B)⁻¹ * (offDiagPart B)ᵀ) *ᵥ x) =
      4 * (revenue a B (centralOptimalPrice B a) - revenue a B x) by
      linarith [revenue_centralOptimal_sub_nash a hB_neg hμ1 hB_dom]] at hle
  rw [priceOfAnarchy_def, poaBoundFun_def, div_le_div_iff₀ (sq_pos_of_pos (by linarith))
    (revenue_centralOptimalPrice_pos ha hB_neg hμ1 hB_dom)]; dsimp only [x] at hle; linarith

/-- **Worst-case Price of Anarchy lower bound on `λ_min(M)`** (`thm:PoA-mu-bound`). -/
theorem poaBoundFun_le_minEigenvalue [Nonempty ι] {B : Matrix ι ι ℝ} {μ : ℝ}
    (hB_neg : ∀ i, B i i < 0) (hμ1 : μ < 1)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) :
    poaBoundFun μ ≤ (isHermitian_poaMatrix B).minEigenvalue := by
  obtain ⟨_, a, ha, ha_eq⟩ := minPriceOfAnarchy_eq_minEigenvalue hB_neg hμ1 hB_dom
  exact (poaBoundFun_le_priceOfAnarchy ha hB_neg hμ1 hB_dom).trans_eq ha_eq

/-- **Worst-case Price of Anarchy bound** (`thm:PoA-mu-bound`). -/
theorem poaBoundFun_le_minPriceOfAnarchy [Nonempty ι] {B : Matrix ι ι ℝ} {μ : ℝ}
    (hB_neg : ∀ i, B i i < 0) (hμ1 : μ < 1)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ μ * |B i i|) :
    poaBoundFun μ ≤ minPriceOfAnarchy B := by
  rw [(minPriceOfAnarchy_eq_minEigenvalue hB_neg hμ1 hB_dom).1]
  exact poaBoundFun_le_minEigenvalue hB_neg hμ1 hB_dom

/-- When `μ = 0` (independent products), `PoA(a) = 1` for every nonzero `a`. -/
theorem priceOfAnarchy_eq_one_of_diagDom_zero {B : Matrix ι ι ℝ} {a : ι → ℝ} (ha : a ≠ 0)
    (hB_neg : ∀ i, B i i < 0)
    (hB_dom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |B i j|)
      (∑ j ∈ Finset.univ.erase i, |B j i|) ≤ 0 * |B i i|) : priceOfAnarchy B a = 1 := by
  have hge := poaBoundFun_le_priceOfAnarchy ha hB_neg zero_lt_one hB_dom
  rw [show poaBoundFun 0 = 1 by rw [poaBoundFun_def]; norm_num] at hge
  exact le_antisymm (priceOfAnarchy_le_one ha hB_neg zero_lt_one hB_dom) hge

/-- Exact worst-case Price of Anarchy of the symmetric exchangeable model (`thm:PoA-tight`). -/
theorem minPriceOfAnarchy_symmExchangeable_eq [Nonempty ι] {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hμ : ((Fintype.card ι : ℝ) - 1) * ρ < 1) :
    minPriceOfAnarchy (symmExchangeableMatrix ι ρ) =
      poaBoundFun (((Fintype.card ι : ℝ) - 1) * ρ) :=
  le_antisymm (minPriceOfAnarchy_symmExchangeable_le hρ hμ)
    (poaBoundFun_le_minPriceOfAnarchy (symmExchangeableMatrix_diag_neg ρ) hμ
      (symmExchangeableMatrix_twoSided_diagDom hρ))

end InteractionNormBounds

/-! ### Analytic Properties of `poaBoundFun` (`rem:PoA-bound-numerical`) -/

/-- Completing-the-square identity `f(μ) = 1 - (μ / (2 - μ))^2` for `μ ≠ 2`. -/
theorem poaBoundFun_eq_one_sub_sq {μ : ℝ} (hμ : μ ≠ 2) : poaBoundFun μ = 1 - (μ / (2 - μ)) ^ 2 :=
  by rw [poaBoundFun_def]; field_simp [sub_ne_zero.mpr (Ne.symm hμ)]; ring
/-- Value `f(0) = 1`. -/
@[simp] theorem poaBoundFun_zero : poaBoundFun 0 = 1 := by rw [poaBoundFun_def]; norm_num
/-- Value `f(1) = 0`. -/
@[simp] theorem poaBoundFun_one : poaBoundFun 1 = 0 := by rw [poaBoundFun_def]; norm_num
/-- Exact value `f(1 / 2) = 8 / 9`. -/
theorem poaBoundFun_half : poaBoundFun (1 / 2) = 8 / 9 := by rw [poaBoundFun_def]; norm_num
/-- Numerical enclosure `0.888 < f(1 / 2) < 0.889` corresponding to the rounded `88.9%` display. -/
theorem poaBoundFun_half_bounds :
    (888 : ℝ) / 1000 < poaBoundFun (1 / 2) ∧ poaBoundFun (1 / 2) < (889 : ℝ) / 1000 := by
  rw [poaBoundFun_half]; constructor <;> norm_num
/-- Strict positivity `0 < f(μ)` whenever `μ < 1`. -/
theorem poaBoundFun_pos_of_lt_one {μ : ℝ} (hμ1 : μ < 1) : 0 < poaBoundFun μ := by
  rw [poaBoundFun_def]; exact div_pos (by linarith) (sq_pos_of_pos (by linarith))
/-- Strict positivity `0 < f(μ)` for `μ ∈ [0, 1)`. -/
theorem poaBoundFun_pos_of_mem_Ico {μ : ℝ} (hμ : μ ∈ Set.Ico (0 : ℝ) 1) : 0 < poaBoundFun μ :=
  poaBoundFun_pos_of_lt_one hμ.2
/-- Upper bound `f(μ) ≤ 1` for all `μ : ℝ`. -/
theorem poaBoundFun_le_one (μ : ℝ) : poaBoundFun μ ≤ 1 := by
  by_cases hμ2 : μ = 2
  · subst hμ2; rw [poaBoundFun_def]; norm_num
  · rw [poaBoundFun_eq_one_sub_sq hμ2]; linarith [sq_nonneg (μ / (2 - μ))]

/-- Strict monotonicity (decreasing) of `poaBoundFun` on `[0, 1)`. -/
theorem strictAntiOn_poaBoundFun : StrictAntiOn poaBoundFun (Set.Ico (0 : ℝ) 1) := by
  intro μ₁ hμ₁ μ₂ hμ₂ hlt
  have h1 : 0 < 2 - μ₁ := by linarith [hμ₁.2]
  have h2 : 0 < 2 - μ₂ := by linarith [hμ₂.2]
  rw [poaBoundFun_eq_one_sub_sq (by linarith [hμ₁.2]),
    poaBoundFun_eq_one_sub_sq (by linarith [hμ₂.2])]
  have : μ₁ / (2 - μ₁) < μ₂ / (2 - μ₂) := by rw [div_lt_div_iff₀ h1 h2]; nlinarith
  nlinarith [div_nonneg hμ₁.1 h1.le, sq_nonneg (μ₂ / (2 - μ₂) - μ₁ / (2 - μ₁))]
/-- Antitonicity of `poaBoundFun` on `[0, 1)`. -/
theorem antitoneOn_poaBoundFun : AntitoneOn poaBoundFun (Set.Ico (0 : ℝ) 1) :=
  strictAntiOn_poaBoundFun.antitoneOn

/-- Strict concavity of `poaBoundFun` on `[0, 1)`. -/
theorem strictConcaveOn_poaBoundFun : StrictConcaveOn ℝ (Set.Ico (0 : ℝ) 1) poaBoundFun := by
  refine ⟨convex_Ico 0 1, fun x hx y hy hxy u v hu hv huv ↦ ?_⟩
  obtain rfl : v = 1 - u := by linarith
  set a := 2 - x; set b := 2 - y; set c := u * a + (1 - u) * b
  have hc_eq : 2 - (u * x + (1 - u) * y) = c := by dsimp only [a, b, c]; ring
  have hc1 : 1 < c := by dsimp only [c]; nlinarith [hx.2, hy.2]
  have hc2 : c < 2 := by
    rcases lt_or_gt_of_ne hxy with _ | _ <;> dsimp only [c] <;> nlinarith [hx.1, hy.1]
  set rx := 1 / a; set ry := 1 / b; set rc := 1 / c; set S := u * rx + (1 - u) * ry
  have hS : 0 < S - rc := (show S - rc = u * (1 - u) * (a - b) ^ 2 / (a * b * c) by
    dsimp only [S, rx, ry, rc, c]; field_simp [show a ≠ 0 by linarith [hx.2],
      show b ≠ 0 by linarith [hy.2], show u * a + (1 - u) * b ≠ 0 by nlinarith [hx.2, hy.2]]
    ring) ▸ div_pos (mul_pos (mul_pos hu hv) (sq_pos_of_ne_zero fun h ↦ hxy (by linarith)))
      (mul_pos (mul_pos (by linarith [hx.2]) (by linarith [hy.2])) (by linarith))
  have hdiff : 0 < (rc - rc ^ 2) - (u * (rx - rx ^ 2) + (1 - u) * (ry - ry ^ 2)) :=
    (show (rc - rc ^ 2) - (u * (rx - rx ^ 2) + (1 - u) * (ry - ry ^ 2)) =
        (S - rc) * (S + rc - 1) + u * (1 - u) * (rx - ry) ^ 2 by dsimp only [S]; ring) ▸
      add_pos_of_pos_of_nonneg (mul_pos hS (by
        linarith [one_div_lt_one_div_of_lt (by linarith : (0 : ℝ) < c) hc2]))
        (mul_nonneg (mul_nonneg hu.le hv.le) (sq_nonneg _))
  have hpoa : ∀ t ≠ 2, poaBoundFun t = 4 * (1 / (2 - t) - (1 / (2 - t)) ^ 2) := fun t ht ↦ by
    rw [poaBoundFun_def]; field_simp [sub_ne_zero.mpr (Ne.symm ht)]; ring
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hpoa x (by linarith [hx.2]),
    hpoa y (by linarith [hy.2]), hpoa _ (by linarith [hc_eq, hc1]), hc_eq]
  change u * (4 * (rx - rx ^ 2)) + (1 - u) * (4 * (ry - ry ^ 2)) < 4 * (rc - rc ^ 2); linarith

/-- Continuity of `poaBoundFun` at `μ = 1`. -/
theorem continuousAt_poaBoundFun_one : ContinuousAt poaBoundFun 1 := by
  rw [show poaBoundFun = fun μ : ℝ ↦ 4 * (1 - μ) / (2 - μ) ^ 2 from funext poaBoundFun_def]
  exact ((continuousAt_const.sub continuousAt_id).const_mul 4).div
    ((continuousAt_const.sub continuousAt_id).pow 2) (by norm_num)
/-- Limit `f(μ) → 0` as `μ → 1⁻`. -/
theorem tendsto_poaBoundFun_one_left :
    Filter.Tendsto poaBoundFun (nhdsWithin 1 (Set.Iio 1)) (nhds 0) :=
  poaBoundFun_one ▸ continuousAt_poaBoundFun_one.tendsto.mono_left nhdsWithin_le_nhds

end Papers.arxiv_2601_18117
