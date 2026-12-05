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

public import Papers.arxiv_2606_20126.ProjectiveCollineation
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Order.IntermediateValue

/-!
# Orthogonal Conjugation Rigidity and Jensen Midpoint Theorem

Derives orthogonal conjugation rigidity for rank-one projection maps in dimension `3 ≤ n` (via
`exists_linearEquiv_of_injective_ortho_joinLine`) and in dimension `n = 2` (via the 2×2 Wigner
trace-preservation theorem), together with Jensen's midpoint theorem on `[1, ∞)`. All results are
proved under standard Lean axioms.

## Main declarations

* `exists_orthogonal_conj_of_rankOneProj_map`: injective orthogonality- and collinearity-preserving
  maps `P_n^1 → P_n^1` (`3 ≤ n`) are conjugations by `O : Matrix.orthogonalGroup (Fin n) ℝ`.
* `exists_orthogonal_conj_fin_two_of_trace_mul_eq`: trace-preserving maps `P_2^1 → P_2^1` are
  conjugations by `O : Matrix.orthogonalGroup (Fin 2) ℝ`.
* `eq_id_of_continuousOn_Ici_midpoint`: continuous midpoint-linear maps on `[1, ∞)` fixing `1`
  and `2` equal the identity.

## Source correspondence

Citing `orderembedreal.tex` (`arXiv:2606.20126`):
* Section 2, Proposition `\ref{nice}` (lines 596–616): `exists_orthogonal_conj_of_rankOneProj_map`.
* Section 2, Proposition `\ref{nice2}` (lines 647–731):
  `exists_orthogonal_conj_fin_two_of_trace_mul_eq`, `eq_id_of_continuousOn_Ici_midpoint`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_20126

open Matrix Projectivization InnerProductSpace
open scoped LinearAlgebra.Projectivization

section ProjectiveOrthogonalDimGeThree

private lemma vecMulVec_mul_conj_eq_mulVec {n m : ℕ} (O : Matrix (Fin n) (Fin m) ℝ)
    (v : Fin m → ℝ) : Matrix.vecMulVec (O *ᵥ v) (O *ᵥ v) = O * Matrix.vecMulVec v v * Oᵀ := by
  ext i j
  simp only [Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply]
  trans ∑ l : Fin m, ∑ k : Fin m, O i l * v l * (O j k * v k)
  · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ ↦ by rw [Finset.mul_sum]
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ ↦ by ring

private lemma vecMulVec_mul_conj_eq_mulVec_symm {n m : ℕ} (O : Matrix (Fin n) (Fin m) ℝ)
    (v : Fin m → ℝ) : O * Matrix.vecMulVec v v * Oᵀ = Matrix.vecMulVec (O *ᵥ v) (O *ᵥ v) :=
  (vecMulVec_mul_conj_eq_mulVec O v).symm

/-- **Projective orthogonal conjugation (`3 ≤ n`)**: every injective map
`φ : RankOneProj n → RankOneProj n` preserving orthogonality and collinearity of ranges is
conjugation by an orthogonal matrix `O : Matrix.orthogonalGroup (Fin n) ℝ`. -/
theorem exists_orthogonal_conj_of_rankOneProj_map {n : ℕ} (hn : 3 ≤ n)
    (φ : RankOneProj n → RankOneProj n) (hφ_inj : Function.Injective φ)
    (hφ_ortho : ∀ P Q : RankOneProj n, AreOrthogonalProj P Q → AreOrthogonalProj (φ P) (φ Q))
    (hφ_col : ∀ P Q R : RankOneProj n,
      LinearMap.range (P.1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin ≤
        LinearMap.range (R.1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin ⊔
          LinearMap.range (Q.1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin →
      LinearMap.range ((φ P).1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin ≤
        LinearMap.range ((φ R).1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin ⊔
          LinearMap.range ((φ Q).1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin) :
    ∃ O : Matrix.orthogonalGroup (Fin n) ℝ, ∀ P : RankOneProj n,
      ((φ P : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) =
        (O : Matrix (Fin n) (Fin n) ℝ) * P.1 * (O : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  let pe := rankOneProjEquivProjectivization n
  let T : ℙ ℝ (Fin n → ℝ) → ℙ ℝ (Fin n → ℝ) := fun p ↦ pe (φ (pe.symm p))
  have hT_inj : Function.Injective T := pe.injective.comp (hφ_inj.comp pe.symm.injective)
  have hT_ortho : ∀ p q, p.rep ⬝ᵥ q.rep = 0 → (T p).rep ⬝ᵥ (T q).rep = 0 := fun p q hpq ↦ by
    have ho : AreOrthogonalProj (pe.symm p) (pe.symm q) := by
      rw [areOrthogonalProj_iff_dotProduct_rep_eq_zero, pe.apply_symm_apply, pe.apply_symm_apply]
      exact hpq
    have ho' := hφ_ortho _ _ ho; rwa [areOrthogonalProj_iff_dotProduct_rep_eq_zero] at ho'
  have hT_line : ∀ p q r, r ∈ joinLine p q → T r ∈ joinLine (T p) (T q) := fun p q r hr ↦ by
    have hcol : LinearMap.range ((pe.symm r).1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin ≤
        LinearMap.range ((pe.symm p).1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin ⊔
          LinearMap.range ((pe.symm q).1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin := by
      rw [range_le_sup_iff_mem_joinLine, pe.apply_symm_apply, pe.apply_symm_apply,
        pe.apply_symm_apply]; exact hr
    have hcol' := hφ_col _ _ _ hcol; rwa [range_le_sup_iff_mem_joinLine] at hcol'
  obtain ⟨e, hTe⟩ := exists_linearEquiv_of_injective_ortho_joinLine hn T hT_inj hT_ortho hT_line
  have he_ortho : ∀ u v : Fin n → ℝ, u ⬝ᵥ v = 0 → e u ⬝ᵥ e v = 0 := fun u v huv ↦ by
    by_cases hu : u = 0; · subst hu; simp
    by_cases hv : v = 0; · subst hv; simp
    have hp := dotProduct_eq_zero_of_mk_eq hu (Projectivization.mk ℝ u hu).rep_ne_zero
      (Projectivization.mk_rep _).symm huv
    have hpq : (Projectivization.mk ℝ u hu).rep ⬝ᵥ (Projectivization.mk ℝ v hv).rep = 0 := by
      rw [dotProduct_comm] at hp ⊢
      exact dotProduct_eq_zero_of_mk_eq hv (Projectivization.mk ℝ v hv).rep_ne_zero
        (Projectivization.mk_rep _).symm hp
    have hTpTq := hT_ortho _ _ hpq; rw [hTe, mapEquiv_mk, mapEquiv_mk] at hTpTq
    have heu : e u ≠ 0 := map_zero e ▸ e.injective.ne hu
    have hev : e v ≠ 0 := map_zero e ▸ e.injective.ne hv
    have h1 := dotProduct_eq_zero_of_mk_eq (Projectivization.mk ℝ (e u) heu).rep_ne_zero heu
      (Projectivization.mk_rep _) hTpTq
    rw [dotProduct_comm] at h1 ⊢
    exact dotProduct_eq_zero_of_mk_eq (Projectivization.mk ℝ (e v) hev).rep_ne_zero hev
      (Projectivization.mk_rep _) h1
  let b : Fin n → Fin n → ℝ := fun i ↦ Pi.single i 1; let i₀ : Fin n := ⟨0, by omega⟩
  have hb_norm : ∀ i : Fin n, b i ⬝ᵥ b i = 1 := fun i ↦ by simp [b, dotProduct, Pi.single_apply]
  have hb_ortho : ∀ i j : Fin n, i ≠ j → b i ⬝ᵥ b j = 0 := fun i j hij ↦ by
    simp [b, dotProduct, Pi.single_apply, Ne.symm hij]
  have heb_norm_eq : ∀ i j : Fin n, e (b i) ⬝ᵥ e (b i) = e (b j) ⬝ᵥ e (b j) := fun i j ↦ by
    by_cases hij : i = j; · subst hij; rfl
    · have hor : (b i + b j) ⬝ᵥ (b i - b j) = 0 := by
        rw [add_dotProduct, dotProduct_sub, dotProduct_sub, hb_norm i, hb_norm j,
          hb_ortho i j hij, dotProduct_comm (b j) (b i), hb_ortho i j hij]; ring
      have heor := he_ortho _ _ hor
      rw [map_add, map_sub, add_dotProduct, dotProduct_sub, dotProduct_sub,
        dotProduct_comm (e (b j)) (e (b i))] at heor; linarith
  have hc_pos : 0 < e (b i₀) ⬝ᵥ e (b i₀) := by
    have hne : e (b i₀) ≠ 0 := by
      rw [← map_zero e]; exact e.injective.ne fun h0 ↦ by have := congr_fun h0 i₀; simp [b] at this
    have hnonneg : 0 ≤ e (b i₀) ⬝ᵥ e (b i₀) := by
      simpa [dotProduct, sq] using Finset.sum_nonneg fun k _ ↦ sq_nonneg (e (b i₀) k)
    exact lt_of_le_of_ne hnonneg (Ne.symm (dotProduct_self_ne_zero hne))
  let r : ℝ := Real.sqrt (e (b i₀) ⬝ᵥ e (b i₀))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hc_pos
  have hr_sq : r ^ 2 = e (b i₀) ⬝ᵥ e (b i₀) := Real.sq_sqrt hc_pos.le
  let O_mat : Matrix (Fin n) (Fin n) ℝ := r⁻¹ • LinearMap.toMatrix' e.toLinearMap
  have hO_col : ∀ j : Fin n, O_mat *ᵥ b j = r⁻¹ • e (b j) := fun j ↦ by
    rw [Matrix.smul_mulVec, LinearMap.toMatrix'_mulVec, LinearEquiv.coe_coe]
  have hOO : O_matᵀ * O_mat = 1 := by
    ext i j
    have hcol_i : (fun k ↦ O_mat k i) = r⁻¹ • e (b i) := by
      ext k; simpa [b, Matrix.mulVec_single] using congr_fun (hO_col i) k
    have hcol_j : (fun k ↦ O_mat k j) = r⁻¹ • e (b j) := by
      ext k; simpa [b, Matrix.mulVec_single] using congr_fun (hO_col j) k
    have hentry : (O_matᵀ * O_mat) i j = (r⁻¹ • e (b i)) ⬝ᵥ (r⁻¹ • e (b j)) := by
      rw [← hcol_i, ← hcol_j]; rfl
    rw [hentry, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, Matrix.one_apply]
    split_ifs with hij
    · subst hij; rw [heb_norm_eq i i₀, ← hr_sq]; field_simp [hr_pos.ne']
    · rw [he_ortho (b i) (b j) (hb_ortho i j hij), mul_zero, mul_zero]
  refine ⟨⟨O_mat, (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mpr hOO⟩, fun P ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ := exists_unitVec_eq_rankOneProj P
  let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (O_mat *ᵥ x.ofLp)
  have hy_norm : ‖y‖ = 1 := by
    have hy_dot : y.ofLp ⬝ᵥ y.ofLp = 1 := by
      calc (O_mat *ᵥ x.ofLp) ⬝ᵥ (O_mat *ᵥ x.ofLp)
        _ = (O_mat *ᵥ x.ofLp) ᵥ* O_mat ⬝ᵥ x.ofLp := by
            rw [dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm]
        _ = (x.ofLp ᵥ* O_matᵀ) ᵥ* O_mat ⬝ᵥ x.ofLp := by
            rw [Matrix.vecMul_transpose O_mat x.ofLp]
        _ = x.ofLp ᵥ* (O_matᵀ * O_mat) ⬝ᵥ x.ofLp := by
            rw [Matrix.vecMul_vecMul]
        _ = 1 := by
            rw [hOO, Matrix.vecMul_one]
            have h1 : ⟪x, x⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
            rw [EuclideanSpace.inner_eq_star_dotProduct] at h1; simpa [dotProduct] using h1
    have hinner : ⟪y, y⟫_ℝ = 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simpa [dotProduct] using hy_dot
    rw [real_inner_self_eq_norm_sq] at hinner; nlinarith [norm_nonneg y]
  have hy0 : y.ofLp ≠ 0 := fun h0 ↦ by
    have : y = 0 := PiLp.ext fun i ↦ congr_fun h0 i
    rw [this, norm_zero] at hy_norm; norm_num at hy_norm
  have hO_mulVec : O_mat *ᵥ x.ofLp = r⁻¹ • e x.ofLp := by
    rw [Matrix.smul_mulVec, LinearMap.toMatrix'_mulVec, LinearEquiv.coe_coe]
  have hx0 : x.ofLp ≠ 0 := fun h0 ↦ by
    have : x = 0 := PiLp.ext fun i ↦ congr_fun h0 i
    rw [this, norm_zero] at hx; norm_num at hx
  have hφP : φ (rankOneProjOfUnitVec x hx) = rankOneProjOfUnitVec y hy_norm := by
    apply pe.injective
    have hTp : T (pe (rankOneProjOfUnitVec x hx)) = pe (φ (rankOneProjOfUnitVec x hx)) := by
      dsimp [T]; rw [Equiv.symm_apply_apply]
    rw [← hTp, hTe, rankOneProjEquivProjectivization_rankOneProjOfUnitVec n x hx hx0,
      rankOneProjEquivProjectivization_rankOneProjOfUnitVec n y hy_norm hy0,
      mapEquiv_mk, mk_eq_mk_iff_mem_span _ hy0]
    exact Submodule.mem_span_singleton.mpr ⟨r, by
      change r • (O_mat *ᵥ x.ofLp) = e x.ofLp
      rw [hO_mulVec, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]⟩
  rw [hφP, coe_rankOneProjOfUnitVec, coe_rankOneProjOfUnitVec]
  exact vecMulVec_mul_conj_eq_mulVec O_mat x.ofLp

end ProjectiveOrthogonalDimGeThree

section WignerFinTwo

private lemma vecMulVec_fin_two_linComb {f₀ f₁ : Fin 2 → ℝ} (c₀ c₁ : ℝ) :
    Matrix.vecMulVec (c₀ • f₀ + c₁ • f₁) (c₀ • f₀ + c₁ • f₁) =
      (c₀ ^ 2) • Matrix.vecMulVec f₀ f₀ +
        (c₀ * c₁) • (Matrix.vecMulVec f₀ f₁ + Matrix.vecMulVec f₁ f₀) +
        (c₁ ^ 2) • Matrix.vecMulVec f₁ f₁ := by
  ext i j; simp only [Matrix.vecMulVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.add_apply, Matrix.smul_apply]; ring

private lemma norm_fin_two_eq_one_of_dot {x : EuclideanSpace ℝ (Fin 2)}
    (h : x.ofLp ⬝ᵥ x.ofLp = 1) : ‖x‖ = 1 := by
  have h1 : ⟪x, x⟫_ℝ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simpa [dotProduct] using h
  rw [real_inner_self_eq_norm_sq] at h1; nlinarith [norm_nonneg x]

/-- **2×2 Wigner / trace-preservation theorem**: every map `φ : RankOneProj 2 → RankOneProj 2`
preserving `trace (P * Q)` is conjugation by an orthogonal matrix
`O : Matrix.orthogonalGroup (Fin 2) ℝ`. -/
theorem exists_orthogonal_conj_fin_two_of_trace_mul_eq (φ : RankOneProj 2 → RankOneProj 2)
    (hφ : ∀ P Q : RankOneProj 2,
      (((φ P : SymmetricMatrix 2) : Matrix (Fin 2) (Fin 2) ℝ) * (φ Q : SymmetricMatrix 2)).trace =
      (((P : SymmetricMatrix 2) : Matrix (Fin 2) (Fin 2) ℝ) * Q).trace) :
    ∃ O : Matrix.orthogonalGroup (Fin 2) ℝ, ∀ P : RankOneProj 2,
      ((φ P : SymmetricMatrix 2) : Matrix (Fin 2) (Fin 2) ℝ) =
        (O : Matrix (Fin 2) (Fin 2) ℝ) * P.1 * (O : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let r2 : ℝ := (Real.sqrt 2)⁻¹; let ePlus : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![r2, r2]
  have hr2_sq : r2 ^ 2 = 1 / 2 := by
    simp only [r2, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have he₀ : ‖e₀‖ = 1 := norm_fin_two_eq_one_of_dot (by simp [e₀, dotProduct, Fin.sum_univ_two])
  have he₁ : ‖e₁‖ = 1 := norm_fin_two_eq_one_of_dot (by simp [e₁, dotProduct, Fin.sum_univ_two])
  have hePlus : ‖ePlus‖ = 1 := norm_fin_two_eq_one_of_dot (by
    simp only [ePlus, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; nlinarith [hr2_sq])
  let P₀ := rankOneProjOfUnitVec e₀ he₀; let P₁ := rankOneProjOfUnitVec e₁ he₁
  let PPlus := rankOneProjOfUnitVec ePlus hePlus
  obtain ⟨f₀, hf₀, hφP₀⟩ := exists_unitVec_eq_rankOneProj (φ P₀)
  obtain ⟨f₁', hf₁', hφP₁⟩ := exists_unitVec_eq_rankOneProj (φ P₁)
  obtain ⟨g, hg, hφPPlus⟩ := exists_unitVec_eq_rankOneProj (φ PPlus)
  have hf₀_f₁' : f₀.ofLp ⬝ᵥ f₁'.ofLp = 0 := by
    have htr := hφ P₀ P₁
    rw [hφP₀, hφP₁, trace_mul_rankOneProjOfUnitVec_pair, trace_mul_rankOneProjOfUnitVec_pair] at htr
    have he01 : e₀.ofLp ⬝ᵥ e₁.ofLp = 0 := by simp [e₀, e₁, dotProduct, Fin.sum_univ_two]
    rw [he01] at htr; nlinarith
  have hf₀_g_sq : (f₀.ofLp ⬝ᵥ g.ofLp) ^ 2 = 1 / 2 := by
    have htr := hφ P₀ PPlus
    rw [hφP₀, hφPPlus, trace_mul_rankOneProjOfUnitVec_pair,
      trace_mul_rankOneProjOfUnitVec_pair] at htr
    have he0p : e₀.ofLp ⬝ᵥ ePlus.ofLp = r2 := by simp [e₀, ePlus, dotProduct, Fin.sum_univ_two]
    rw [htr, he0p, hr2_sq]
  have hf₁'_g_sq : (f₁'.ofLp ⬝ᵥ g.ofLp) ^ 2 = 1 / 2 := by
    have htr := hφ P₁ PPlus
    rw [hφP₁, hφPPlus, trace_mul_rankOneProjOfUnitVec_pair,
      trace_mul_rankOneProjOfUnitVec_pair] at htr
    have he1p : e₁.ofLp ⬝ᵥ ePlus.ofLp = r2 := by simp [e₁, ePlus, dotProduct, Fin.sum_univ_two]
    rw [htr, he1p, hr2_sq]
  let s : ℝ := if 0 ≤ (f₀.ofLp ⬝ᵥ g.ofLp) * (f₁'.ofLp ⬝ᵥ g.ofLp) then 1 else -1
  have hs_sq : s ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
  let f₁ : EuclideanSpace ℝ (Fin 2) := s • f₁'; have hf₁_ofLp : f₁.ofLp = s • f₁'.ofLp := rfl
  have hf₁ : ‖f₁‖ = 1 := by
    rw [norm_smul, hf₁', mul_one, Real.norm_eq_abs]
    have : |s| ^ 2 = 1 := by rw [sq_abs]; exact hs_sq
    nlinarith [abs_nonneg s]
  have hφP₁' : φ P₁ = rankOneProjOfUnitVec f₁ hf₁ := by
    rw [hφP₁]; apply Subtype.ext; apply ext_symm
    rw [coe_rankOneProjOfUnitVec, coe_rankOneProjOfUnitVec]; ext i j
    simp only [hf₁_ofLp, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    calc f₁'.ofLp i * f₁'.ofLp j = s ^ 2 * (f₁'.ofLp i * f₁'.ofLp j) := by rw [hs_sq, one_mul]
      _ = s * f₁'.ofLp i * (s * f₁'.ofLp j) := by ring
  have hf₀_f₁ : f₀.ofLp ⬝ᵥ f₁.ofLp = 0 := by
    rw [hf₁_ofLp, dotProduct_smul, hf₀_f₁', smul_eq_mul, mul_zero]
  have hf_g_eq : f₀.ofLp ⬝ᵥ g.ofLp = f₁.ofLp ⬝ᵥ g.ofLp := by
    have hprod_nonneg : 0 ≤ (f₀.ofLp ⬝ᵥ g.ofLp) * (f₁.ofLp ⬝ᵥ g.ofLp) := by
      rw [hf₁_ofLp, smul_dotProduct, smul_eq_mul]
      have : (f₀.ofLp ⬝ᵥ g.ofLp) * (s * (f₁'.ofLp ⬝ᵥ g.ofLp)) =
          s * ((f₀.ofLp ⬝ᵥ g.ofLp) * (f₁'.ofLp ⬝ᵥ g.ofLp)) := by ring
      rw [this]; dsimp [s]; split_ifs with h <;> [linarith; (push Not at h; nlinarith)]
    have hf₁_g_sq : (f₁.ofLp ⬝ᵥ g.ofLp) ^ 2 = 1 / 2 := by
      rw [hf₁_ofLp, smul_dotProduct, smul_eq_mul, mul_pow, hs_sq, one_mul, hf₁'_g_sq]
    have hprod_sq : ((f₀.ofLp ⬝ᵥ g.ofLp) * (f₁.ofLp ⬝ᵥ g.ofLp)) ^ 2 = (1 / 2) ^ 2 := by
      calc ((f₀.ofLp ⬝ᵥ g.ofLp) * (f₁.ofLp ⬝ᵥ g.ofLp)) ^ 2
        _ = (f₀.ofLp ⬝ᵥ g.ofLp) ^ 2 * (f₁.ofLp ⬝ᵥ g.ofLp) ^ 2 := by ring
        _ = (1 / 2) ^ 2 := by rw [hf₀_g_sq, hf₁_g_sq]; ring
    have hprod_eq : (f₀.ofLp ⬝ᵥ g.ofLp) * (f₁.ofLp ⬝ᵥ g.ofLp) = 1 / 2 := by nlinarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith :
      (f₀.ofLp ⬝ᵥ g.ofLp - f₁.ofLp ⬝ᵥ g.ofLp) ^ 2 = 0))
  let O_mat : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if j = 0 then f₀.ofLp i else f₁.ofLp i
  have hOO : O_matᵀ * O_mat = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [O_mat, Matrix.mul_apply, Fin.sum_univ_two]
    · have h1 : ⟪f₀, f₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hf₀, one_pow]
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
      simpa [dotProduct, Fin.sum_univ_two] using h1
    · simpa [dotProduct, Fin.sum_univ_two] using hf₀_f₁
    · rw [dotProduct_comm] at hf₀_f₁; simpa [dotProduct, Fin.sum_univ_two] using hf₀_f₁
    · have h1 : ⟪f₁, f₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hf₁, one_pow]
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
      simpa [dotProduct, Fin.sum_univ_two] using h1
  have hOO_left : O_mat * O_matᵀ = 1 := mul_eq_one_comm.mp hOO
  have hdecomp : ∀ w : Fin 2 → ℝ, w = (w ⬝ᵥ f₀.ofLp) • f₀.ofLp + (w ⬝ᵥ f₁.ofLp) • f₁.ofLp := by
    intro w; have h1 : (O_mat * O_matᵀ) *ᵥ w = w := by rw [hOO_left, Matrix.one_mulVec]
    rw [← Matrix.mulVec_mulVec] at h1; ext i; have hi := congr_fun h1 i
    simp only [O_mat, Matrix.mulVec, Matrix.of_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      ite_true, ite_false, one_ne_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      dotProduct] at hi ⊢; linarith
  refine ⟨⟨O_mat, (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mpr hOO⟩, fun P ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ := exists_unitVec_eq_rankOneProj P
  obtain ⟨y, hy, hφP⟩ := exists_unitVec_eq_rankOneProj (φ (rankOneProjOfUnitVec x hx))
  let x₀ := x.ofLp 0; let x₁ := x.ofLp 1; let y₀ := y.ofLp ⬝ᵥ f₀.ofLp; let y₁ := y.ofLp ⬝ᵥ f₁.ofLp
  have hy0_sq : y₀ ^ 2 = x₀ ^ 2 := by
    have htr := hφ (rankOneProjOfUnitVec x hx) P₀
    rw [hφP, hφP₀, trace_mul_rankOneProjOfUnitVec_pair, trace_mul_rankOneProjOfUnitVec_pair] at htr
    have hx_e₀ : x.ofLp ⬝ᵥ e₀.ofLp = x₀ := by simp [e₀, x₀, dotProduct, Fin.sum_univ_two]
    rwa [hx_e₀] at htr
  have hy1_sq : y₁ ^ 2 = x₁ ^ 2 := by
    have htr := hφ (rankOneProjOfUnitVec x hx) P₁
    rw [hφP, hφP₁', trace_mul_rankOneProjOfUnitVec_pair, trace_mul_rankOneProjOfUnitVec_pair] at htr
    have hx_e₁ : x.ofLp ⬝ᵥ e₁.ofLp = x₁ := by simp [e₁, x₁, dotProduct, Fin.sum_univ_two]
    rwa [hx_e₁] at htr
  have hyg_eq : y.ofLp ⬝ᵥ g.ofLp = (f₀.ofLp ⬝ᵥ g.ofLp) * (y₀ + y₁) := by
    calc y.ofLp ⬝ᵥ g.ofLp = (y₀ • f₀.ofLp + y₁ • f₁.ofLp) ⬝ᵥ g.ofLp := by rw [← hdecomp y.ofLp]
      _ = (f₀.ofLp ⬝ᵥ g.ofLp) * (y₀ + y₁) := by
          rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
            ← hf_g_eq]; ring
  have hy_sum_sq : (y₀ + y₁) ^ 2 = (x₀ + x₁) ^ 2 := by
    have htr := hφ (rankOneProjOfUnitVec x hx) PPlus
    rw [hφP, hφPPlus, trace_mul_rankOneProjOfUnitVec_pair, trace_mul_rankOneProjOfUnitVec_pair,
      hyg_eq] at htr
    have hx_ePlus : x.ofLp ⬝ᵥ ePlus.ofLp = r2 * (x₀ + x₁) := by
      simp only [ePlus, x₀, x₁, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
    rw [hx_ePlus, mul_pow, mul_pow, hf₀_g_sq, hr2_sq] at htr; linarith
  have hy_prod : y₀ * y₁ = x₀ * x₁ := by nlinarith
  have hOx : O_mat *ᵥ x.ofLp = x₀ • f₀.ofLp + x₁ • f₁.ofLp := by
    ext i; simp [O_mat, x₀, x₁, Matrix.mulVec, mul_comm]
  rw [hφP, coe_rankOneProjOfUnitVec, coe_rankOneProjOfUnitVec]
  change Matrix.vecMulVec y.ofLp y.ofLp = O_mat * Matrix.vecMulVec x.ofLp x.ofLp * O_matᵀ
  rw [vecMulVec_mul_conj_eq_mulVec_symm, hOx, hdecomp y.ofLp,
    vecMulVec_fin_two_linComb y₀ y₁, vecMulVec_fin_two_linComb x₀ x₁, hy0_sq, hy1_sq, hy_prod]

end WignerFinTwo

section JensenMidpoint

private lemma eq_id_of_midpoint_nat_add {g : ℝ → ℝ} (hg1 : g 1 = 1) (hg2 : g 2 = 2)
    (hg_mid : ∀ u ≥ (1 : ℝ), ∀ v ≥ (1 : ℝ), g ((u + v) / 2) = (g u + g v) / 2) :
    ∀ m : ℕ, g (1 + (m : ℝ)) = 1 + (m : ℝ) := fun m ↦ by
  induction m using Nat.twoStepInduction with
  | zero => simpa using hg1
  | one => simpa [one_add_one_eq_two] using hg2
  | more m ih0 ih1 =>
    have hm := hg_mid (1 + m) (by linarith [Nat.cast_nonneg (α := ℝ) m])
      (1 + ((m + 2 : ℕ) : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) (m + 2)])
    have havg : ((1 + (m : ℝ)) + (1 + ((m + 2 : ℕ) : ℝ))) / 2 = 1 + ((m + 1 : ℕ) : ℝ) := by
      push_cast; ring
    rw [havg, ih1, ih0] at hm; push_cast at hm ⊢; linarith

private lemma eq_id_of_midpoint_dyadic {g : ℝ → ℝ} (hg1 : g 1 = 1) (hg2 : g 2 = 2)
    (hg_mid : ∀ u ≥ (1 : ℝ), ∀ v ≥ (1 : ℝ), g ((u + v) / 2) = (g u + g v) / 2) :
    ∀ (k m : ℕ), g (1 + (m : ℝ) / (2 : ℝ) ^ k) = 1 + (m : ℝ) / (2 : ℝ) ^ k := fun k ↦ by
  induction k with
  | zero => intro m; simpa using eq_id_of_midpoint_nat_add hg1 hg2 hg_mid m
  | succ k ih =>
    intro m; rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · rw [show 1 + ((q + q : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) = 1 + (q : ℝ) / (2 : ℝ) ^ k by
        push_cast; ring]; exact ih q
    · have hm := hg_mid (1 + q / (2 : ℝ) ^ k) (by
          have : (0 : ℝ) ≤ (q : ℝ) / (2 : ℝ) ^ k := by positivity
          linarith)
        (1 + ((q + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k) (by
          have : (0 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k := by positivity
          linarith)
      have havg : ((1 + (q : ℝ) / (2 : ℝ) ^ k) + (1 + ((q + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k)) / 2 =
          1 + ((2 * q + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) := by push_cast; ring
      rw [havg, ih q, ih (q + 1)] at hm; rw [hm, ← havg]

/-- **Jensen's midpoint theorem on `[1, ∞)`**: if `g : ℝ → ℝ` is continuous on `Set.Ici 1`,
fixes `1` and `2`, and satisfies `g ((u + v) / 2) = (g u + g v) / 2` for all `u, v ≥ 1`, then
`g u = u` for all `u ≥ 1`. -/
theorem eq_id_of_continuousOn_Ici_midpoint {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Ici (1 : ℝ))) (hg1 : g 1 = 1) (hg2 : g 2 = 2)
    (hg_mid : ∀ u ≥ (1 : ℝ), ∀ v ≥ (1 : ℝ), g ((u + v) / 2) = (g u + g v) / 2) :
    ∀ u ≥ (1 : ℝ), g u = u := fun u hu ↦ by
  let x : ℕ → ℝ := fun k ↦ 1 + (Nat.floor ((u - 1) * (2 : ℝ) ^ k) : ℝ) / (2 : ℝ) ^ k
  have hx_mem : ∀ k : ℕ, x k ∈ Set.Ici (1 : ℝ) := fun k ↦ by
    simp only [x, Set.mem_Ici, le_add_iff_nonneg_right]; positivity
  have hx_le : ∀ k : ℕ, x k ≤ u := fun k ↦ by
    have hnonneg : 0 ≤ (u - 1) * (2 : ℝ) ^ k := mul_nonneg (sub_nonneg.mpr hu) (by positivity)
    have hdiv := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)).mpr (Nat.floor_le hnonneg)
    dsimp [x]; linarith
  have hu_sub_le : ∀ k : ℕ, u - x k ≤ (1 / 2 : ℝ) ^ k := fun k ↦ by
    have hdiv := (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)).mpr
      (Nat.lt_floor_add_one ((u - 1) * (2 : ℝ) ^ k)).le
    have h1 : ((Nat.floor ((u - 1) * (2 : ℝ) ^ k) : ℝ) + 1) / (2 : ℝ) ^ k =
        (Nat.floor ((u - 1) * (2 : ℝ) ^ k) : ℝ) / (2 : ℝ) ^ k + (1 / 2 : ℝ) ^ k := by
      rw [add_div, one_div, ← inv_pow]; norm_num
    dsimp [x]; linarith
  have hx_tendsto : Filter.Tendsto x Filter.atTop (nhds u) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
    rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hx_le k))]; exact hu_sub_le k
  have hgx1 := (hg_cont u hu).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within x hx_tendsto
      (Filter.Eventually.of_forall hx_mem))
  have hgx2 : Filter.Tendsto (g ∘ x) Filter.atTop (nhds u) := by
    rw [show g ∘ x = x from funext fun k ↦ eq_id_of_midpoint_dyadic hg1 hg2 hg_mid k _]
    exact hx_tendsto
  exact tendsto_nhds_unique hgx1 hgx2

end JensenMidpoint

end Papers.arxiv_2606_20126
