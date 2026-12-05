module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanne Bradley, Chen Greif,
   "Classification of Double Saddle-Point Systems", arXiv:2605.14157 (v2),
   https://arxiv.org/abs/2605.14157. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14157.TridiagNormalizedForms

/-!
# Exact Preconditioned Spectra for $A_2 = 0$ (Theorems 11 and 12)

Exact characteristic polynomial factorizations, algebraic and geometric eigenvalue multiplicities,
and complex spectrum localizations for $(\mathcal{P}_D^t)^{-1}\mathcal{T}$ when $A_2 = 0$
(Susanne Bradley and Chen Greif, `arXiv:2605.14157v2`, Section 5.2.1), verified under standard Lean
axioms:

1. **Theorem 12 (repaired)**: `charpoly_tridiagDiagPrecond_inv_mul_zero₂`,
   `tridiagDiagPrecond_zero₂_multiplicities`, `tridiagDiagPrecond_zero₂_multiplicities_of_card_le`,
   `spectrum_complex_tridiagDiagPrecond_inv_mul_zero₂`, and the nullity erratum witness
   `thm12_nullity_erratum_counterexample`.
2. **Theorem 11**: `charpoly_tridiagDiagPrecond_inv_mul_zero₂₃`,
   `tridiagDiagPrecond_zero₂₃_multiplicities`, and
   `spectrum_complex_tridiagDiagPrecond_inv_mul_zero₂₃`.

## References

- `bg_arxiv_R.tex` (`arXiv:2605.14157v2`), Section 5.2.1
  (Theorem 11, lines 1909–1918; Theorem 12 `\label{thm:bounds_prec_c10}`, lines 1924–1934).
- Repaired erratum: TeX line 1924 defines $k$ as the nullity of $B_2$ ($\dim \ker B_2$), whereas
  the true invariant appearing in $n_1 - n_2 + k$, $n_2 - n_3 + k$ (when $n_3 \le n_2$, more
  generally $n_2 + k - n_3$), and $n_3 - k$ is `rowRankDeficiency B₂ = card n₃ - rank B₂`
  ($= \dim \ker(B_2^T)$). See `Papers/arxiv-2605.14157/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2605_14157

open Matrix Polynomial
open scoped InnerProductSpace MatrixOrder

section ZeroA2Proofs

variable {n₁ n₂ n₃ : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
  [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃]
  {A₁ : Matrix n₁ n₁ ℝ} {A₃ : Matrix n₃ n₃ ℝ}
  {B₁ : Matrix n₂ n₁ ℝ} {B₂ : Matrix n₃ n₂ ℝ}

private lemma charpoly_tridiagDiagPrecond_inv_mul_zero₂_aux
    (hA₁ : A₁.PosDef) (hA₃ : A₃.PosSemidef) (hB₁ : B₁.HasFullRowRank)
    (hT : IsUnit (tridiagMatrix A₁ (0 : Matrix n₂ n₂ ℝ) A₃ B₁ B₂)) :
    let B₂t := normB₂ A₁ 0 A₃ B₁ B₂
    let G := B₂t * B₂tᵀ
    have hG : G.IsHermitian := (posSemidef_self_mul_conjTranspose B₂t).isHermitian
    let μ := hG.eigenvalues
    let N₀ := {i : n₃ // μ i = 0}
    let Npos := {i : n₃ // 0 < μ i}
    Fintype.card N₀ = rowRankDeficiency B₂ ∧
      Fintype.card Npos = Fintype.card n₃ - rowRankDeficiency B₂ ∧
      (∀ i, 0 ≤ μ i ∧ μ i ≤ 1) ∧
      ((tridiagDiagPrecond A₁ 0 A₃ B₁ B₂)⁻¹ * tridiagMatrix A₁ 0 A₃ B₁ B₂).charpoly =
        (X - 1) ^ (Fintype.card n₁ - Fintype.card n₂ + rowRankDeficiency B₂) *
          (X ^ 2 - X - 1) ^ (Fintype.card n₂ + rowRankDeficiency B₂ - Fintype.card n₃) *
          ∏ i : Npos, tridiagPrecondCubic (μ i.1) := by
  classical
  let S₁ := tridiagSchur₁ A₁ (0 : Matrix n₂ n₂ ℝ) B₁
  let S₂ := tridiagSchur₂ A₁ (0 : Matrix n₂ n₂ ℝ) A₃ B₁ B₂
  have hS₁ : S₁.PosDef := posDef_tridiagSchur₁ hA₁ PosSemidef.zero hB₁
  have hS₂ : S₂.PosDef :=
    (posDef_tridiagSchur₂_iff_isUnit_tridiagMatrix hA₁ PosSemidef.zero hA₃ hB₁).mpr hT
  let B₁t := normB₁ A₁ (0 : Matrix n₂ n₂ ℝ) B₁
  let B₂t := normB₂ A₁ (0 : Matrix n₂ n₂ ℝ) A₃ B₁ B₂
  let A₃t := normA₃ A₁ (0 : Matrix n₂ n₂ ℝ) A₃ B₁ B₂
  let M := normTridiag A₁ (0 : Matrix n₂ n₂ ℝ) A₃ B₁ B₂
  have hconj := diagSqrtPrecond_mul_inv_diagPrecond_mul_tridiag hA₁ hS₁ hS₂
  have hchar_MK : M.charpoly =
      ((tridiagDiagPrecond A₁ 0 A₃ B₁ B₂)⁻¹ * tridiagMatrix A₁ 0 A₃ B₁ B₂).charpoly :=
    Matrix.charpoly_eq_of_mul_eq_mul
      ((isUnit_iff_isUnit_det _).mp (isUnit_diagSqrtPrecond hA₁ hS₁ hS₂)).ne_zero hconj.symm
  have hB₁t_mul : B₁t * B₁tᵀ = 1 := by
    have hS₁' : (0 + B₁ * A₁⁻¹ * B₁ᵀ).PosDef := by simpa only [S₁, tridiagSchur₁_def] using hS₁
    simpa [B₁t, normB₁_def, tridiagSchur₁_def] using inv_cfcSqrt_schur_identity hA₁ hS₁'
  have hA₃t_add : A₃t + B₂t * B₂tᵀ = 1 := by
    have hS₂' : (A₃ + B₂ * S₁⁻¹ * B₂ᵀ).PosDef := by simpa only [S₂, tridiagSchur₂_def] using hS₂
    simpa [A₃t, B₂t, normA₃_def, normB₂_def, tridiagSchur₂_def] using
      inv_cfcSqrt_schur_identity hS₁ hS₂'
  have hA₃t_psd : A₃t.PosSemidef := by
    dsimp only [A₃t]; rw [normA₃_def]; exact posSemidef_inv_cfcSqrt_conj hA₃
  let G : Matrix n₃ n₃ ℝ := B₂t * B₂tᵀ
  have hG_psd : G.PosSemidef := posSemidef_self_mul_conjTranspose B₂t
  have hG : G.IsHermitian := hG_psd.isHermitian
  let μ : n₃ → ℝ := hG.eigenvalues
  let u : n₃ → (n₃ → ℝ) := fun i ↦ (hG.eigenvectorBasis i).ofLp
  have hu_u : ∀ i j : n₃, u i ⬝ᵥ u j = if i = j then 1 else 0 := fun i j ↦ by
    have hite := (orthonormal_iff_ite.mp hG.eigenvectorBasis.orthonormal) i j
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hite
    simpa [star_trivial, dotProduct_comm] using hite
  have huu_self : ∀ i : n₃, u i ⬝ᵥ u i = 1 := fun i ↦ by simpa using hu_u i i
  have hGu : ∀ i : n₃, G *ᵥ u i = μ i • u i := fun i ↦ by
    simpa [u, μ] using hG.mulVec_eigenvectorBasis i
  have hμ_bounds : ∀ i : n₃, 0 ≤ μ i ∧ μ i ≤ 1 := fun i ↦ by
    refine ⟨hG_psd.eigenvalues_nonneg i, ?_⟩
    have hdotG : u i ⬝ᵥ (G *ᵥ u i) = μ i := by
      rw [hGu, dotProduct_smul, smul_eq_mul, huu_self i, mul_one]
    have hnn := hA₃t_psd.dotProduct_mulVec_nonneg (u i)
    rw [star_trivial, eq_sub_of_add_eq hA₃t_add, sub_mulVec, one_mulVec, dotProduct_sub,
      huu_self i, hdotG] at hnn
    linarith
  let N₀ := {i : n₃ // μ i = 0}
  let Npos := {i : n₃ // 0 < μ i}
  have hN_sum : Fintype.card N₀ + Fintype.card Npos = Fintype.card n₃ := by
    have he : {i : n₃ // ¬ μ i = 0} ≃ Npos :=
      { toFun := fun ⟨i, hi⟩ ↦ ⟨i, lt_of_le_of_ne (hμ_bounds i).1 (Ne.symm hi)⟩
        invFun := fun ⟨i, hi⟩ ↦ ⟨i, hi.ne'⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr he.symm, ← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl fun i : n₃ ↦ μ i = 0)
  let R₂ := hS₁.invSqrt
  let R₃ := hS₂.invSqrt
  have hB₂t : B₂t = R₃ * B₂ * R₂ := by
    rw [show B₂t = (CFC.sqrt S₂)⁻¹ * B₂ * (CFC.sqrt S₁)⁻¹ from normB₂_def _ _ _ _ _,
      ← hS₁.invSqrt_def, ← hS₂.invSqrt_def]
  have hB₂t_T : B₂tᵀ = R₂ * B₂ᵀ * R₃ := by
    rw [hB₂t, transpose_mul, transpose_mul, hS₁.isSymm_invSqrt.eq, hS₂.isSymm_invSqrt.eq,
      ← Matrix.mul_assoc]
  have hker_G_B₂t : LinearMap.ker G.mulVecLin = LinearMap.ker B₂tᵀ.mulVecLin := by
    ext x; simp only [LinearMap.mem_ker]; constructor
    · intro hx
      have hx' : G *ᵥ x = 0 := hx
      have hdot : (B₂tᵀ *ᵥ x) ⬝ᵥ (B₂tᵀ *ᵥ x) = x ⬝ᵥ (G *ᵥ x) := by
        change (B₂tᵀ *ᵥ x) ⬝ᵥ (B₂tᵀ *ᵥ x) = x ⬝ᵥ ((B₂t * B₂tᵀ) *ᵥ x)
        rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, mulVec_mulVec,
          dotProduct_comm]
      rw [hx', dotProduct_zero] at hdot
      exact dotProduct_self_eq_zero.mp hdot
    · intro hx
      have hx' : B₂tᵀ *ᵥ x = 0 := hx
      change (B₂t * B₂tᵀ) *ᵥ x = 0; rw [← mulVec_mulVec, hx', mulVec_zero]
  let eKerB₂ : LinearMap.ker B₂tᵀ.mulVecLin ≃ₗ[ℝ] LinearMap.ker B₂ᵀ.mulVecLin :=
    { toFun := fun x ↦ ⟨R₃ *ᵥ x.1, by
        rw [LinearMap.mem_ker]
        change B₂ᵀ *ᵥ (R₃ *ᵥ x.1) = 0
        have hx : (R₂ * B₂ᵀ * R₃) *ᵥ x.1 = 0 := by rw [← hB₂t_T]; exact x.2
        rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec] at hx
        exact mulVec_injective_of_isUnit hS₁.isUnit_invSqrt (hx.trans (mulVec_zero _).symm)⟩
      map_add' := fun _ _ ↦ by ext; simp [mulVec_add]
      map_smul' := fun _ _ ↦ by ext; simp [mulVec_smul]
      invFun := fun y ↦ ⟨CFC.sqrt S₂ *ᵥ y.1, by
        rw [LinearMap.mem_ker]; have hy : B₂ᵀ *ᵥ y.1 = 0 := y.2
        have hR : R₃ *ᵥ (CFC.sqrt S₂ *ᵥ y.1) = y.1 := by
          rw [mulVec_mulVec, hS₂.invSqrt_mul_sqrt, one_mulVec]
        change B₂tᵀ *ᵥ (CFC.sqrt S₂ *ᵥ y.1) = 0
        rw [hB₂t_T, Matrix.mul_assoc R₂ B₂ᵀ R₃, ← mulVec_mulVec, ← mulVec_mulVec, hR, hy,
          mulVec_zero]⟩
      left_inv := fun x ↦ by
        ext i; change (CFC.sqrt S₂ *ᵥ (R₃ *ᵥ x.1)) i = x.1 i
        rw [mulVec_mulVec, hS₂.sqrt_mul_invSqrt, one_mulVec]
      right_inv := fun y ↦ by
        ext i; change (R₃ *ᵥ (CFC.sqrt S₂ *ᵥ y.1)) i = y.1 i
        rw [mulVec_mulVec, hS₂.invSqrt_mul_sqrt, one_mulVec] }
  let eN₀ : (N₀ → ℝ) ≃ₗ[ℝ] LinearMap.ker G.mulVecLin :=
    { toFun := fun c ↦ ⟨∑ i : N₀, c i • u i.1, by
        rw [LinearMap.mem_ker]; change G *ᵥ (∑ i : N₀, c i • u i.1) = 0
        rw [mulVec_sum]; refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [mulVec_smul, hGu i.1, i.2, zero_smul, smul_zero]⟩
      map_add' := fun _ _ ↦ by ext; simp [Finset.sum_add_distrib, add_smul]
      map_smul' := fun _ _ ↦ by ext; simp [Finset.smul_sum, smul_smul]
      invFun := fun x i ↦ u i.1 ⬝ᵥ x.1
      left_inv := fun c ↦ by
        ext j
        change u j.1 ⬝ᵥ (∑ i : N₀, c i • u i.1) = c j
        rw [dotProduct_sum]; simp only [dotProduct_smul, smul_eq_mul, hu_u]
        have hsum : (∑ i : N₀, c i * (if j.1 = i.1 then 1 else 0)) =
            ∑ i : N₀, if i = j then c i else 0 := Finset.sum_congr rfl fun i _ ↦ by
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij, show j.1 ≠ i.1 from fun h ↦ hij (Subtype.ext h.symm)]
        rw [hsum, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ j)]
      right_inv := fun x ↦ by
        ext r
        have hrepr := hG.eigenvectorBasis.sum_repr' (WithLp.toLp 2 x.1)
        have hcoeff : ∀ i : n₃, i ∉ Finset.map ⟨Subtype.val, Subtype.val_injective⟩
            (Finset.univ : Finset N₀) → u i ⬝ᵥ x.1 = 0 := fun i hi ↦ by
          have hμne : μ i ≠ 0 := fun h0 ↦ hi (Finset.mem_map.mpr ⟨⟨i, h0⟩, Finset.mem_univ _, rfl⟩)
          have h0 : μ i * (u i ⬝ᵥ x.1) = 0 := by
            have h1 : (G *ᵥ u i) ⬝ᵥ x.1 = 0 := by
              rw [← dotProduct_mulVec_symm hG.isSymm, show G *ᵥ x.1 = 0 from x.2, dotProduct_zero]
            rwa [hGu, smul_dotProduct, smul_eq_mul] at h1
          exact (mul_eq_zero.mp h0).resolve_left hμne
        have hsum := congr_fun (congr_arg WithLp.ofLp hrepr) r
        simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hsum ⊢
        change ∑ i : N₀, (u i.1 ⬝ᵥ x.1) * u i.1 r = x.1 r
        have hmap : ∑ i : N₀, (u i.1 ⬝ᵥ x.1) * u i.1 r =
            ∑ i ∈ (Finset.univ : Finset N₀).map ⟨Subtype.val, Subtype.val_injective⟩,
              (u i ⬝ᵥ x.1) * u i r :=
          (Finset.sum_map (Finset.univ : Finset N₀) ⟨Subtype.val, Subtype.val_injective⟩
            (fun i ↦ (u i ⬝ᵥ x.1) * u i r)).symm
        rw [hmap, ← hsum]
        refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
          rw [hcoeff i hi, zero_mul]).trans ?_
        refine Finset.sum_congr rfl fun i _ ↦ by rw [dotProduct_comm] }
  have hkerB₂_dim : Module.finrank ℝ (LinearMap.ker B₂ᵀ.mulVecLin) = rowRankDeficiency B₂ := by
    have hrn := LinearMap.finrank_range_add_finrank_ker B₂ᵀ.mulVecLin
    rw [finrank_range_mulVecLin, Matrix.rank_transpose, Module.finrank_pi] at hrn
    rw [rowRankDeficiency_def]
    omega
  have hN₀_card : Fintype.card N₀ = rowRankDeficiency B₂ := by
    rw [← Module.finrank_pi (R := ℝ), eN₀.finrank_eq, hker_G_B₂t, eKerB₂.finrank_eq, hkerB₂_dim]
  have hNpos_card : Fintype.card Npos = Fintype.card n₃ - rowRankDeficiency B₂ := by omega
  have hkerB₁_dim :
      Module.finrank ℝ (LinearMap.ker B₁t.mulVecLin) = Fintype.card n₁ - Fintype.card n₂ := by
    have hB1t_inj : Function.Injective B₁tᵀ.mulVecLin :=
        (injective_iff_map_eq_zero _).mpr fun y hy ↦ by
      have hy' : B₁t *ᵥ (B₁tᵀ *ᵥ y) = 0 := by
        change B₁t *ᵥ (B₁tᵀ.mulVecLin y) = 0; rw [hy, mulVec_zero]
      rwa [mulVec_mulVec, hB₁t_mul, one_mulVec] at hy'
    have hrn := LinearMap.finrank_range_add_finrank_ker B₁t.mulVecLin
    have hrank : B₁t.rank = Fintype.card n₂ := by
      rw [← Matrix.rank_transpose B₁t, ← finrank_range_mulVecLin,
        LinearMap.finrank_range_of_inj hB1t_inj, Module.finrank_pi]
    rw [finrank_range_mulVecLin, hrank, Module.finrank_pi] at hrn; omega
  have hcard₂₁ : Fintype.card n₂ ≤ Fintype.card n₁ := card_le_of_hasFullRowRank hB₁
  have hrn_B₂t := LinearMap.finrank_range_add_finrank_ker B₂t.mulVecLin
  have hrange_B₂t : Module.finrank ℝ (LinearMap.range B₂t.mulVecLin) = Fintype.card Npos := by
    have h2 := LinearMap.finrank_range_add_finrank_ker B₂tᵀ.mulVecLin
    rw [finrank_range_mulVecLin, Matrix.rank_transpose B₂t, Module.finrank_pi,
      eKerB₂.finrank_eq, hkerB₂_dim] at h2
    rw [finrank_range_mulVecLin]; omega
  rw [hrange_B₂t, Module.finrank_pi] at hrn_B₂t
  have hkerB₂t_dim : Module.finrank ℝ (LinearMap.ker B₂t.mulVecLin) =
      Fintype.card n₂ + rowRankDeficiency B₂ - Fintype.card n₃ := by omega
  have hNpos_le : Fintype.card Npos ≤ Fintype.card n₂ := by omega
  obtain ⟨e₁', he₁'_ker, he₁'_orth⟩ := exists_orthonormal_ker_basis B₁t
  obtain ⟨e₂', he₂'_ker, he₂'_orth⟩ := exists_orthonormal_ker_basis B₂t
  set d₁ := Fintype.card n₁ - Fintype.card n₂
  set d₂ := Fintype.card n₂ + rowRankDeficiency B₂ - Fintype.card n₃
  let e₁ : Fin d₁ → (n₁ → ℝ) := fun a ↦ e₁' (Fin.cast hkerB₁_dim.symm a)
  let e₂ : Fin d₂ → (n₂ → ℝ) := fun b ↦ e₂' (Fin.cast hkerB₂t_dim.symm b)
  let v₀ : Npos → (n₂ → ℝ) := fun i ↦ (1 / Real.sqrt (μ i.1)) • (B₂tᵀ *ᵥ u i.1)
  have hB₂t_T_dot : ∀ i j : n₃, (B₂tᵀ *ᵥ u i) ⬝ᵥ (B₂tᵀ *ᵥ u j) = if i = j then μ i else 0 :=
    fun i j ↦ by
      have h1 : (B₂tᵀ *ᵥ u i) ⬝ᵥ (B₂tᵀ *ᵥ u j) = u i ⬝ᵥ (G *ᵥ u j) := by
        change (B₂tᵀ *ᵥ u i) ⬝ᵥ (B₂tᵀ *ᵥ u j) = u i ⬝ᵥ ((B₂t * B₂tᵀ) *ᵥ u j)
        rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, mulVec_mulVec]
        exact (dotProduct_mulVec_symm hG.isSymm (u i) (u j)).symm
      rw [h1, hGu j, dotProduct_smul, smul_eq_mul, hu_u i j]
      split_ifs with hij <;> simp [hij]
  have hv₀_orth : ∀ i j : Npos, v₀ i ⬝ᵥ v₀ j = if i = j then 1 else 0 := fun i j ↦ by
    dsimp [v₀]; rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hB₂t_T_dot i.1 j.1]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, ite_eq_left rfl]; field_simp [i.2.ne', Real.sqrt_ne_zero'.mpr i.2]
      exact (Real.sq_sqrt i.2.le).symm
    · have hij' : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
      rw [ite_eq_right hij', ite_eq_right hij, mul_zero, mul_zero]
  have hM_eq : M = Matrix.fromBlocks3 1 B₁tᵀ 0 B₁t 0 B₂tᵀ 0 B₂t A₃t := by
    simp [M, normTridiag_def, B₁t, B₂t, A₃t, normA₂_def]
  have hchar_M := normTridiag_charpoly_of_decomp B₁t B₂t A₃t hB₁t_mul
    e₁ (fun a ↦ he₁'_ker _) (fun a a' ↦ by
      simpa [e₁, Fin.cast_inj] using
        he₁'_orth (Fin.cast hkerB₁_dim.symm a) (Fin.cast hkerB₁_dim.symm a'))
    (fun i : N₀ ↦ u i.1) (fun i ↦ dotProduct_self_eq_zero.mp (by
      rw [hB₂t_T_dot i.1 i.1, ite_eq_left rfl, i.2]))
    (fun i ↦ by
      rw [eq_sub_of_add_eq hA₃t_add, sub_mulVec, one_mulVec, hGu, i.2, zero_smul, sub_zero])
    (fun i i' ↦ by
      by_cases h : i = i'
      · subst h; rw [huu_self, ite_eq_left rfl]
      · rw [hu_u i.1 i'.1, ite_eq_right (mt Subtype.ext h), ite_eq_right h])
    e₂ (fun b ↦ he₂'_ker _) (fun b b' ↦ by
      simpa [e₂, Fin.cast_inj] using
        he₂'_orth (Fin.cast hkerB₂t_dim.symm b) (Fin.cast hkerB₂t_dim.symm b'))
    v₀ (fun i : Npos ↦ u i.1) (fun i : Npos ↦ μ i.1) (fun i ↦ (hμ_bounds i.1).1)
    hv₀_orth (fun i i' ↦ by
      by_cases h : i = i'
      · subst h; rw [huu_self, ite_eq_left rfl]
      · rw [hu_u i.1 i'.1, ite_eq_right (mt Subtype.ext h), ite_eq_right h])
    (fun i j ↦ by
      rw [hu_u i.1 j.1, ite_eq_right fun h ↦ by linarith [j.2, h ▸ i.2]])
    (fun b i ↦ by
      dsimp [v₀]; rw [dotProduct_smul, smul_eq_mul, dotProduct_mulVec, ← mulVec_transpose,
        transpose_transpose, he₂'_ker, zero_dotProduct, mul_zero])
    (fun i ↦ by
      dsimp [v₀]; rw [mulVec_smul, mulVec_mulVec]
      change (1 / Real.sqrt (μ i.1)) • (G *ᵥ u i.1) = _
      rw [hGu, smul_smul]; congr 1
      field_simp [Real.sqrt_ne_zero'.mpr i.2]; exact (Real.sq_sqrt i.2.le).symm)
    (fun i ↦ by
      dsimp [v₀]; rw [smul_smul, mul_one_div_cancel (Real.sqrt_ne_zero'.mpr i.2), one_smul])
    (fun i ↦ by rw [eq_sub_of_add_eq hA₃t_add, sub_mulVec, one_mulVec, hGu, sub_smul, one_smul])
    (by simp only [Fintype.card_fin, d₁, d₂]; omega)
  refine ⟨hN₀_card, hNpos_card, hμ_bounds, ?_⟩
  rw [← hchar_MK, hM_eq, hchar_M, Fintype.card_fin, Fintype.card_fin, hN₀_card]

/-- Characteristic-polynomial factorization of $(\mathcal{P}_D^t)^{-1}\mathcal{T}$ when
$A_2 = 0$ and $A_3 \succeq 0$ (Theorem 12, repaired with `k = rowRankDeficiency B₂`). -/
theorem charpoly_tridiagDiagPrecond_inv_mul_zero₂
    (hA₁ : A₁.PosDef) (hA₃ : A₃.PosSemidef) (hB₁ : B₁.HasFullRowRank)
    (hT : IsUnit (tridiagMatrix A₁ (0 : Matrix n₂ n₂ ℝ) A₃ B₁ B₂)) :
    ∃ (m : ℕ) (μs : Fin m → ℝ),
      m = Fintype.card n₃ - rowRankDeficiency B₂ ∧
      (∀ j, 0 < μs j ∧ μs j ≤ 1) ∧
      ((tridiagDiagPrecond A₁ 0 A₃ B₁ B₂)⁻¹ * tridiagMatrix A₁ 0 A₃ B₁ B₂).charpoly =
        (X - 1) ^ (Fintype.card n₁ - Fintype.card n₂ + rowRankDeficiency B₂) *
          (X ^ 2 - X - 1) ^ (Fintype.card n₂ + rowRankDeficiency B₂ - Fintype.card n₃) *
          ∏ j : Fin m, tridiagPrecondCubic (μs j) := by
  have haux := charpoly_tridiagDiagPrecond_inv_mul_zero₂_aux hA₁ hA₃ hB₁ hT
  rcases haux with ⟨_, hNpos_card, hμ_bounds, hchar⟩
  let B₂t := normB₂ A₁ (0 : Matrix n₂ n₂ ℝ) A₃ B₁ B₂
  let G := B₂t * B₂tᵀ
  have hG : G.IsHermitian := (posSemidef_self_mul_conjTranspose B₂t).isHermitian
  let Npos := {i : n₃ // 0 < hG.eigenvalues i}
  let e : Fin (Fintype.card Npos) ≃ Npos := (Fintype.equivFin Npos).symm
  refine ⟨Fintype.card Npos, fun j ↦ hG.eigenvalues (e j).1, hNpos_card,
    fun j ↦ ⟨(e j).2, (hμ_bounds (e j).1).2⟩, ?_⟩
  rw [hchar]; congr 1
  exact (Fintype.prod_equiv e (fun j ↦ tridiagPrecondCubic (hG.eigenvalues (e j).1))
    (fun i ↦ tridiagPrecondCubic (hG.eigenvalues i.1)) (fun _ ↦ rfl)).symm

/-- **Theorem 12 (`\label{thm:bounds_prec_c10}`, repaired)**: when $A_2 = 0$, $A_3 \succeq 0$,
$B_1$ has full row rank, and $\mathcal{T}$ is invertible, let $k = \mathrm{rowRankDeficiency}(B_2)
= n_3 - \mathrm{rank}(B_2)$ (not nullity $\dim\ker B_2$). Both geometric and algebraic
multiplicities of $1$ are $n_1 - n_2 + k$; those of $(1 \pm \sqrt{5})/2$ are $n_2 + k - n_3$
(equal to $n_2 - n_3 + k$ when $n_3 \le n_2$); and each interval $I_1, I_2, I_3$ contains
$n_3 - k$ eigenvalues (counted with multiplicity). -/
theorem tridiagDiagPrecond_zero₂_multiplicities
    (hA₁ : A₁.PosDef) (hA₃ : A₃.PosSemidef) (hB₁ : B₁.HasFullRowRank)
    (hT : IsUnit (tridiagMatrix A₁ (0 : Matrix n₂ n₂ ℝ) A₃ B₁ B₂)) :
    let K := (tridiagDiagPrecond A₁ 0 A₃ B₁ B₂)⁻¹ * tridiagMatrix A₁ 0 A₃ B₁ B₂
    let k := rowRankDeficiency B₂
    K.charpoly.rootMultiplicity 1 = Fintype.card n₁ - Fintype.card n₂ + k ∧
      Module.finrank ℝ (Module.End.eigenspace K.mulVecLin 1) =
        Fintype.card n₁ - Fintype.card n₂ + k ∧
      K.charpoly.rootMultiplicity ((1 - Real.sqrt 5) / 2) =
        Fintype.card n₂ + k - Fintype.card n₃ ∧
      Module.finrank ℝ (Module.End.eigenspace K.mulVecLin ((1 - Real.sqrt 5) / 2)) =
        Fintype.card n₂ + k - Fintype.card n₃ ∧
      K.charpoly.rootMultiplicity ((1 + Real.sqrt 5) / 2) =
        Fintype.card n₂ + k - Fintype.card n₃ ∧
      Module.finrank ℝ (Module.End.eigenspace K.mulVecLin ((1 + Real.sqrt 5) / 2)) =
        Fintype.card n₂ + k - Fintype.card n₃ ∧
      (∀ [DecidablePred (· ∈ tridiagPrecondI₁)],
        K.charpoly.roots.countP (· ∈ tridiagPrecondI₁) = Fintype.card n₃ - k) ∧
      (∀ [DecidablePred (· ∈ tridiagPrecondI₂)],
        K.charpoly.roots.countP (· ∈ tridiagPrecondI₂) = Fintype.card n₃ - k) ∧
      (∀ [DecidablePred (· ∈ tridiagPrecondI₃)],
        K.charpoly.roots.countP (· ∈ tridiagPrecondI₃) = Fintype.card n₃ - k) ∧
      ∀ (μ : ℝ) (v : (n₁ ⊕ n₂) ⊕ n₃ → ℝ), v ≠ 0 → K *ᵥ v = μ • v →
        μ = 1 ∨ μ = (1 - Real.sqrt 5) / 2 ∨ μ = (1 + Real.sqrt 5) / 2 ∨
          μ ∈ tridiagPrecondI₁ ∪ tridiagPrecondI₂ ∪ tridiagPrecondI₃ := by
  classical
  dsimp only
  set P := tridiagDiagPrecond A₁ (0 : Matrix n₂ n₂ ℝ) A₃ B₁ B₂
  set K := P⁻¹ * tridiagMatrix A₁ (0 : Matrix n₂ n₂ ℝ) A₃ B₁ B₂
  let k := rowRankDeficiency B₂
  set φ₁ := (1 - Real.sqrt 5) / 2
  set φ₂ := (1 + Real.sqrt 5) / 2
  have hP := posDef_tridiagDiagPrecond hA₁ PosSemidef.zero hA₃ hB₁ hT
  have hTsym := isSymm_tridiagMatrix hA₁.1.isSymm isSymm_zero hA₃.1.isSymm B₁ B₂
  obtain ⟨hS, hMsym, hconj⟩ := posDef_conj_hermitian hP hTsym
  have hmult := rootMultiplicity_charpoly_eq_finrank_of_conj_hermitian hS hMsym hconj
  obtain ⟨m, μs, hm, hμs, hchar⟩ := charpoly_tridiagDiagPrecond_inv_mul_zero₂ hA₁ hA₃ hB₁ hT
  let e₁ := Fintype.card n₁ - Fintype.card n₂ + k
  let e₂ := Fintype.card n₂ + k - Fintype.card n₃
  have hp1_ne : (X - 1 : ℝ[X]) ^ e₁ ≠ 0 := ((Polynomial.monic_X_sub_C 1).pow e₁).ne_zero
  have hp2_ne : (X ^ 2 - X - 1 : ℝ[X]) ^ e₂ ≠ 0 := by
    rw [golden_poly_eq_prod]
    exact (((Polynomial.monic_X_sub_C φ₁).mul (Polynomial.monic_X_sub_C φ₂)).pow e₂).ne_zero
  have hprod_ne : (∏ j : Fin m, tridiagPrecondCubic (μs j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ (tridiagPrecondCubic_monic (μs j)).ne_zero
  have hroots : K.charpoly.roots = e₁ • {(1 : ℝ)} + e₂ • {φ₁, φ₂} +
      Finset.univ.val.bind (fun j : Fin m ↦ (tridiagPrecondCubic (μs j)).roots) := by
    rw [hchar, Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hp1_ne hp2_ne) hprod_ne),
      Polynomial.roots_mul (mul_ne_zero hp1_ne hp2_ne), Polynomial.roots_pow,
      Polynomial.roots_pow, show (X - 1 : ℝ[X]) = X - C 1 by simp, Polynomial.roots_X_sub_C,
      golden_poly_eq_prod, Polynomial.roots_mul (mul_ne_zero (Polynomial.monic_X_sub_C φ₁).ne_zero
        (Polynomial.monic_X_sub_C φ₂).ne_zero),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
      Polynomial.roots_prod _ Finset.univ hprod_ne]
    simp [Multiset.insert_eq_cons, e₁, e₂, k]
  have hord := heptagonCubic_roots_strict_order
  have h1_nφ₁ : (1 : ℝ) ≠ φ₁ := by dsimp [φ₁]; linarith
  have h1_nφ₂ : (1 : ℝ) ≠ φ₂ := by dsimp [φ₂]; linarith
  have hφ₁_nφ₂ : φ₁ ≠ φ₂ := by dsimp [φ₁, φ₂]; linarith
  have hnot_bind : ∀ x : ℝ, (x = 1 ∨ x = φ₁ ∨ x = φ₂) →
      x ∉ Finset.univ.val.bind (fun j : Fin m ↦ (tridiagPrecondCubic (μs j)).roots) := by
    intro x hx hmem
    rw [Multiset.mem_bind] at hmem; obtain ⟨j, _, hj⟩ := hmem
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hloc⟩ :=
      tridiagPrecondCubic_roots_in_intervals (hμs j).1 (hμs j).2
    rcases hx with rfl | rfl | rfl <;>
      rcases hloc _ hj with (h1 | h2) | h3
    · rw [mem_tridiagPrecondI₁_iff] at h1; linarith
    · rw [mem_tridiagPrecondI₂_iff] at h2; linarith
    · rw [mem_tridiagPrecondI₃_iff] at h3; linarith
    · rw [mem_tridiagPrecondI₁_iff] at h1; dsimp [φ₁] at *; linarith
    · rw [mem_tridiagPrecondI₂_iff] at h2; dsimp [φ₁] at *; linarith
    · rw [mem_tridiagPrecondI₃_iff] at h3; dsimp [φ₁] at *; linarith
    · rw [mem_tridiagPrecondI₁_iff] at h1; dsimp [φ₂] at *; linarith
    · rw [mem_tridiagPrecondI₂_iff] at h2; dsimp [φ₂] at *; linarith
    · rw [mem_tridiagPrecondI₃_iff] at h3; dsimp [φ₂] at *; linarith
  have hcnt_pt (x : ℝ) (hx0 : x ∉ Finset.univ.val.bind fun j ↦ (tridiagPrecondCubic (μs j)).roots) :
      K.charpoly.rootMultiplicity x =
        e₁ * (if x = 1 then 1 else 0) +
          e₂ * ((if x = φ₁ then 1 else 0) + (if x = φ₂ then 1 else 0)) := by
    rw [← Polynomial.count_roots, hroots, Multiset.count_add, Multiset.count_add,
      Multiset.count_nsmul, Multiset.count_nsmul, Multiset.count_eq_zero.mpr hx0, add_zero,
      Multiset.count_singleton, Multiset.insert_eq_cons, Multiset.count_cons,
      Multiset.count_singleton]
    simp [add_comm]
  have hm1 : K.charpoly.rootMultiplicity 1 = e₁ := by
    rw [hcnt_pt 1 (hnot_bind 1 (Or.inl rfl)), ite_eq_left rfl, ite_eq_right h1_nφ₁,
      ite_eq_right h1_nφ₂]; ring
  have hmφ₁ : K.charpoly.rootMultiplicity φ₁ = e₂ := by
    rw [hcnt_pt φ₁ (hnot_bind φ₁ (Or.inr (Or.inl rfl))), ite_eq_right h1_nφ₁.symm, ite_eq_left rfl,
      ite_eq_right hφ₁_nφ₂]; ring
  have hmφ₂ : K.charpoly.rootMultiplicity φ₂ = e₂ := by
    rw [hcnt_pt φ₂ (hnot_bind φ₂ (Or.inr (Or.inr rfl))), ite_eq_right h1_nφ₂.symm,
      ite_eq_right hφ₁_nφ₂.symm, ite_eq_left rfl]; ring
  have hcount_bind : ∀ (I : Set ℝ) [DecidablePred (· ∈ I)],
      (1 ∉ I) → (φ₁ ∉ I) → (φ₂ ∉ I) →
      (∀ j : Fin m, (tridiagPrecondCubic (μs j)).roots.countP (· ∈ I) = 1) →
      K.charpoly.roots.countP (· ∈ I) = Fintype.card n₃ - k := by
    intro I _ h1I hφ1I hφ2I hjI
    rw [hroots, Multiset.countP_add, Multiset.countP_add, Multiset.countP_nsmul,
      Multiset.countP_nsmul]
    have hc1 : ({(1 : ℝ)} : Multiset ℝ).countP (· ∈ I) = 0 := by
      rw [← Multiset.cons_zero, Multiset.countP_cons_of_neg _ h1I, Multiset.countP_zero]
    have hc2 : ({φ₁, φ₂} : Multiset ℝ).countP (· ∈ I) = 0 := by
      rw [Multiset.insert_eq_cons, ← Multiset.cons_zero, Multiset.countP_cons_of_neg _ hφ1I,
        Multiset.countP_cons_of_neg _ hφ2I, Multiset.countP_zero]
    rw [hc1, hc2, mul_zero, mul_zero, zero_add, zero_add, countP_bind_finset,
      Finset.sum_congr rfl (fun j _ ↦ hjI j), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one, hm]
  have hcub (j : Fin m) :
      (∀ [DecidablePred (· ∈ tridiagPrecondI₁)],
        (tridiagPrecondCubic (μs j)).roots.countP (· ∈ tridiagPrecondI₁) = 1) ∧
      (∀ [DecidablePred (· ∈ tridiagPrecondI₂)],
        (tridiagPrecondCubic (μs j)).roots.countP (· ∈ tridiagPrecondI₂) = 1) ∧
      (∀ [DecidablePred (· ∈ tridiagPrecondI₃)],
        (tridiagPrecondCubic (μs j)).roots.countP (· ∈ tridiagPrecondI₃) = 1) ∧
      ∀ x ∈ (tridiagPrecondCubic (μs j)).roots,
        x ∈ tridiagPrecondI₁ ∪ tridiagPrecondI₂ ∪ tridiagPrecondI₃ := by
    obtain ⟨_, _, _, _, _, _, _, h1, h2, h3, hloc⟩ :=
      tridiagPrecondCubic_roots_in_intervals (hμs j).1 (hμs j).2
    exact ⟨h1, h2, h3, hloc⟩
  have hc1 : ∀ [DecidablePred (· ∈ tridiagPrecondI₁)],
      K.charpoly.roots.countP (· ∈ tridiagPrecondI₁) = Fintype.card n₃ - k := fun [_] ↦
    hcount_bind tridiagPrecondI₁
      (by rw [mem_tridiagPrecondI₁_iff]; rintro ⟨_, h⟩; linarith)
      (by rw [mem_tridiagPrecondI₁_iff]; dsimp [φ₁]; rintro ⟨_, h⟩; linarith)
      (by rw [mem_tridiagPrecondI₁_iff]; dsimp [φ₂]; rintro ⟨_, h⟩; linarith)
      fun j ↦ (hcub j).1
  have hc2 : ∀ [DecidablePred (· ∈ tridiagPrecondI₂)],
      K.charpoly.roots.countP (· ∈ tridiagPrecondI₂) = Fintype.card n₃ - k := fun [_] ↦
    hcount_bind tridiagPrecondI₂
      (by rw [mem_tridiagPrecondI₂_iff]; rintro ⟨_, h⟩; linarith)
      (by rw [mem_tridiagPrecondI₂_iff]; dsimp [φ₁]; rintro ⟨h, _⟩; linarith)
      (by rw [mem_tridiagPrecondI₂_iff]; dsimp [φ₂]; rintro ⟨_, h⟩; linarith)
      fun j ↦ (hcub j).2.1
  have hc3 : ∀ [DecidablePred (· ∈ tridiagPrecondI₃)],
      K.charpoly.roots.countP (· ∈ tridiagPrecondI₃) = Fintype.card n₃ - k := fun [_] ↦
    hcount_bind tridiagPrecondI₃
      (by rw [mem_tridiagPrecondI₃_iff]; rintro ⟨h, _⟩; linarith)
      (by rw [mem_tridiagPrecondI₃_iff]; dsimp [φ₁]; rintro ⟨h, _⟩; linarith)
      (by rw [mem_tridiagPrecondI₃_iff]; dsimp [φ₂]; rintro ⟨h, _⟩; linarith)
      fun j ↦ (hcub j).2.2.1
  refine ⟨hm1, (hmult 1).symm.trans hm1, hmφ₁, (hmult φ₁).symm.trans hmφ₁, hmφ₂,
    (hmult φ₂).symm.trans hmφ₂, hc1, hc2, hc3, fun μ v hv heig ↦ ?_⟩
  have hmem := mem_roots_of_mulVec_eq_smul hv heig
  rw [hroots, Multiset.mem_add, Multiset.mem_add] at hmem
  rcases hmem with (h1 | h2) | h3
  · left; simpa using Multiset.mem_of_mem_nsmul h1
  · right
    have hmem2 := Multiset.mem_of_mem_nsmul h2
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem2
    rcases hmem2 with rfl | rfl
    exacts [Or.inl rfl, Or.inr (Or.inl rfl)]
  · right; right; right
    rw [Multiset.mem_bind] at h3; obtain ⟨j, _, hj⟩ := h3
    exact (hcub j).2.2.2 μ hj

/-- Corollary of Theorem 12 when $n_3 \le n_2$, writing the $(1 \pm \sqrt{5})/2$ multiplicity in
the paper's form $n_2 - n_3 + k$. -/
theorem tridiagDiagPrecond_zero₂_multiplicities_of_card_le
    (hA₁ : A₁.PosDef) (hA₃ : A₃.PosSemidef) (hB₁ : B₁.HasFullRowRank)
    (hT : IsUnit (tridiagMatrix A₁ (0 : Matrix n₂ n₂ ℝ) A₃ B₁ B₂))
    (h23 : Fintype.card n₃ ≤ Fintype.card n₂) :
    let K := (tridiagDiagPrecond A₁ 0 A₃ B₁ B₂)⁻¹ * tridiagMatrix A₁ 0 A₃ B₁ B₂
    let k := rowRankDeficiency B₂
    K.charpoly.rootMultiplicity ((1 - Real.sqrt 5) / 2) = Fintype.card n₂ - Fintype.card n₃ + k ∧
      K.charpoly.rootMultiplicity ((1 + Real.sqrt 5) / 2) =
        Fintype.card n₂ - Fintype.card n₃ + k := by
  have h := tridiagDiagPrecond_zero₂_multiplicities hA₁ hA₃ hB₁ hT
  have heq : Fintype.card n₂ + rowRankDeficiency B₂ - Fintype.card n₃ =
      Fintype.card n₂ - Fintype.card n₃ + rowRankDeficiency B₂ := by omega
  exact ⟨h.2.2.1.trans heq, h.2.2.2.2.1.trans heq⟩

/-- Complex spectrum localization for $(\mathcal{P}_D^t)^{-1}\mathcal{T}$ when $A_2 = 0$ and
$A_3 \succeq 0$. -/
theorem spectrum_complex_tridiagDiagPrecond_inv_mul_zero₂
    (hA₁ : A₁.PosDef) (hA₃ : A₃.PosSemidef) (hB₁ : B₁.HasFullRowRank)
    (hT : IsUnit (tridiagMatrix A₁ (0 : Matrix n₂ n₂ ℝ) A₃ B₁ B₂))
    {z : ℂ} (hz : z ∈ spectrum ℂ
      (((tridiagDiagPrecond A₁ 0 A₃ B₁ B₂)⁻¹ * tridiagMatrix A₁ 0 A₃ B₁ B₂).map
        Complex.ofReal)) :
    ∃ μ : ℝ, z = (μ : ℂ) ∧
      (μ = 1 ∨ μ = (1 - Real.sqrt 5) / 2 ∨ μ = (1 + Real.sqrt 5) / 2 ∨
        μ ∈ tridiagPrecondI₁ ∪ tridiagPrecondI₂ ∪ tridiagPrecondI₃) := by
  have hP := posDef_tridiagDiagPrecond hA₁ PosSemidef.zero hA₃ hB₁ hT
  have hTsym := isSymm_tridiagMatrix hA₁.1.isSymm isSymm_zero hA₃.1.isSymm B₁ B₂
  obtain ⟨hS, hMsym, hconj⟩ := posDef_conj_hermitian hP hTsym
  obtain ⟨μ, rfl, _, hv, heig⟩ := mem_spectrum_real_of_conj_hermitian hS hMsym hconj hz
  exact ⟨μ, rfl,
    (tridiagDiagPrecond_zero₂_multiplicities hA₁ hA₃ hB₁ hT).2.2.2.2.2.2.2.2.2 μ _ hv heig⟩

/-- **Erratum witness for TeX line 1924 / Theorem 12**: taking $n_1 = 2, n_2 = 2, n_3 = 1$,
$A_1 = I_2, A_2 = 0, A_3 = I_1, B_1 = I_2, B_2 = 0$, we have $n_3 \le n_2$, full row rank of
$B_1$, invertible $\mathcal{T}$, nullity $\dim\ker B_2 = 2$, and row-rank deficiency
$\dim\ker B_2^T = 1$, yet $\lambda = 1$ has multiplicity $1 = n_1 - n_2 + 1 \ne n_1 - n_2 + 2$
and $(1 \pm \sqrt{5})/2$ have multiplicity $2 = n_2 - n_3 + 1 \ne n_2 - n_3 + 2$. -/
theorem thm12_nullity_erratum_counterexample :
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let A₃ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B₂ : Matrix (Fin 1) (Fin 2) ℝ := 0
    let K := (tridiagDiagPrecond A₁ 0 A₃ B₁ B₂)⁻¹ * tridiagMatrix A₁ 0 A₃ B₁ B₂
    A₁.PosDef ∧ A₃.PosSemidef ∧ B₁.HasFullRowRank ∧
      IsUnit (tridiagMatrix A₁ (0 : Matrix (Fin 2) (Fin 2) ℝ) A₃ B₁ B₂) ∧
      Module.finrank ℝ (LinearMap.ker B₂.mulVecLin) = 2 ∧
      rowRankDeficiency B₂ = 1 ∧
      K.charpoly.rootMultiplicity 1 = 1 ∧
      K.charpoly.rootMultiplicity 1 ≠
        Fintype.card (Fin 2) - Fintype.card (Fin 2) +
          Module.finrank ℝ (LinearMap.ker B₂.mulVecLin) ∧
      K.charpoly.rootMultiplicity ((1 - Real.sqrt 5) / 2) = 2 ∧
      K.charpoly.rootMultiplicity ((1 - Real.sqrt 5) / 2) ≠
        Fintype.card (Fin 2) - Fintype.card (Fin 1) +
          Module.finrank ℝ (LinearMap.ker B₂.mulVecLin) := by
  dsimp only
  let A₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let A₃ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let B₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let B₂ : Matrix (Fin 1) (Fin 2) ℝ := 0
  have hA₁ : A₁.PosDef := Matrix.PosDef.one
  have hA₃ : A₃.PosSemidef := Matrix.PosSemidef.one
  have hB₁ : B₁.HasFullRowRank :=
    hasFullRowRank_iff_transpose_mulVec_zero.mpr fun y hy ↦ by simpa [B₁] using hy
  have hS₂ : (tridiagSchur₂ A₁ (0 : Matrix (Fin 2) (Fin 2) ℝ) A₃ B₁ B₂).PosDef := by
    simpa [tridiagSchur₂_def, A₃, B₂] using Matrix.PosDef.one (n := Fin 1) (R := ℝ)
  have hT := (posDef_tridiagSchur₂_iff_isUnit_tridiagMatrix hA₁ PosSemidef.zero hA₃ hB₁).mp hS₂
  have hnull : Module.finrank ℝ (LinearMap.ker B₂.mulVecLin) = 2 := by
    rw [show LinearMap.ker B₂.mulVecLin = ⊤ from Submodule.eq_top_iff'.mpr fun _ ↦ by simp [B₂],
      finrank_top, Module.finrank_pi, Fintype.card_fin]
  have hrank : rowRankDeficiency B₂ = 1 := by
    rw [rowRankDeficiency_def, show B₂.rank = 0 from by
      rw [← finrank_range_mulVecLin, show LinearMap.range B₂.mulVecLin = ⊥ from
        (Submodule.eq_bot_iff _).mpr fun _ ⟨_, h⟩ ↦ by simpa [B₂] using h.symm, finrank_bot]]
    simp
  have hm := tridiagDiagPrecond_zero₂_multiplicities hA₁ hA₃ hB₁ hT
  have hm1 : ((tridiagDiagPrecond A₁ 0 A₃ B₁ B₂)⁻¹ *
      tridiagMatrix A₁ (0 : Matrix (Fin 2) (Fin 2) ℝ) A₃ B₁ B₂).charpoly.rootMultiplicity 1 =
      1 := by rw [hm.1, hrank]; simp
  have hmφ₁ : ((tridiagDiagPrecond A₁ 0 A₃ B₁ B₂)⁻¹ *
      tridiagMatrix A₁ (0 : Matrix (Fin 2) (Fin 2) ℝ) A₃ B₁ B₂).charpoly.rootMultiplicity
        ((1 - Real.sqrt 5) / 2) = 2 := by rw [hm.2.2.1, hrank]; simp
  refine ⟨hA₁, hA₃, hB₁, hT, hnull, hrank, hm1, ?_, hmφ₁, ?_⟩ <;>
    [rw [hm1, hnull]; rw [hmφ₁, hnull]] <;> norm_num

/-- **Theorem 11 (characteristic polynomial)**: when $A_2 = 0$, $A_3 = 0$, and $B_1, B_2$ have full
row rank, $(\mathcal{P}_D^t)^{-1}\mathcal{T}$ has characteristic polynomial
$(\lambda - 1)^{n_1 - n_2}(\lambda^2 - \lambda - 1)^{n_2 - n_3}
(\lambda^3 - \lambda^2 - 2\lambda + 1)^{n_3}$. -/
theorem charpoly_tridiagDiagPrecond_inv_mul_zero₂₃
    (hA₁ : A₁.PosDef) (hB₁ : B₁.HasFullRowRank) (hB₂ : B₂.HasFullRowRank) :
    ((tridiagDiagPrecond A₁ 0 (0 : Matrix n₃ n₃ ℝ) B₁ B₂)⁻¹ *
        tridiagMatrix A₁ 0 0 B₁ B₂).charpoly =
      (X - 1) ^ (Fintype.card n₁ - Fintype.card n₂) *
        (X ^ 2 - X - 1) ^ (Fintype.card n₂ - Fintype.card n₃) *
        heptagonCubic ^ Fintype.card n₃ := by
  have hT := isUnit_tridiagMatrix_of_hasFullRowRank hA₁ PosSemidef.zero PosSemidef.zero hB₁ hB₂
  have haux := charpoly_tridiagDiagPrecond_inv_mul_zero₂_aux hA₁ PosSemidef.zero hB₁ hT
  rcases haux with ⟨_, hNpos_card, _, hchar⟩
  have hS₁ : (tridiagSchur₁ A₁ (0 : Matrix n₂ n₂ ℝ) B₁).PosDef :=
    posDef_tridiagSchur₁ hA₁ PosSemidef.zero hB₁
  have hS₂ : (tridiagSchur₂ A₁ (0 : Matrix n₂ n₂ ℝ) (0 : Matrix n₃ n₃ ℝ) B₁ B₂).PosDef :=
    (posDef_tridiagSchur₂_iff_isUnit_tridiagMatrix hA₁ PosSemidef.zero PosSemidef.zero hB₁).mpr hT
  have hG1 : normB₂ A₁ (0 : Matrix n₂ n₂ ℝ) 0 B₁ B₂ *
      (normB₂ A₁ (0 : Matrix n₂ n₂ ℝ) 0 B₁ B₂)ᵀ = 1 := by
    have hS₂' : ((0 : Matrix n₃ n₃ ℝ) +
        B₂ * (tridiagSchur₁ A₁ (0 : Matrix n₂ n₂ ℝ) B₁)⁻¹ * B₂ᵀ).PosDef := by
      simpa only [tridiagSchur₂_def] using hS₂
    simpa [normB₂_def, tridiagSchur₂_def] using inv_cfcSqrt_schur_identity hS₁ hS₂'
  set G := normB₂ A₁ (0 : Matrix n₂ n₂ ℝ) 0 B₁ B₂ * (normB₂ A₁ (0 : Matrix n₂ n₂ ℝ) 0 B₁ B₂)ᵀ
  have hG : G.IsHermitian := (posSemidef_self_mul_conjTranspose _).isHermitian
  have hμ1 : ∀ i : n₃, hG.eigenvalues i = 1 := fun i ↦ by
    have hev : (hG.eigenvectorBasis i).ofLp =
        hG.eigenvalues i • (hG.eigenvectorBasis i).ofLp := by
      have h0 := hG.mulVec_eigenvectorBasis i
      rwa [(congrArg (· *ᵥ (hG.eigenvectorBasis i).ofLp) hG1).trans (one_mulVec _)] at h0
    have hne : (hG.eigenvectorBasis i).ofLp ≠ 0 := fun h0 ↦
      hG.eigenvectorBasis.orthonormal.ne_zero i (by ext r; exact congr_fun h0 r)
    exact smul_left_injective ℝ hne (hev.symm.trans (one_smul ℝ _).symm)
  have hk0 : rowRankDeficiency B₂ = 0 := by
    rw [rowRankDeficiency_def]
    have hr := LinearMap.finrank_range_add_finrank_ker B₂ᵀ.mulVecLin
    have hker : Module.finrank ℝ (LinearMap.ker B₂ᵀ.mulVecLin) = 0 := by
      rw [Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
      exact hasFullRowRank_iff_transpose_mulVec_zero.mp hB₂
    rw [finrank_range_mulVecLin, Matrix.rank_transpose, hker, add_zero, Module.finrank_pi] at hr
    omega
  rw [hk0, add_zero, add_zero] at hchar; rw [hchar]; congr 1
  have heq : ∏ i : {i : n₃ // 0 < hG.eigenvalues i}, tridiagPrecondCubic (hG.eigenvalues i.1) =
      ∏ _ : {i : n₃ // 0 < hG.eigenvalues i}, heptagonCubic :=
    Finset.prod_congr rfl fun i _ ↦ by rw [hμ1 i.1, tridiagPrecondCubic_one]
  rw [heq, Finset.prod_const, Finset.card_univ, hNpos_card, hk0, Nat.sub_zero]

/-- **Theorem 11**: when $A_2 = 0$, $A_3 = 0$, and $B_1, B_2$ have full row rank,
$(\mathcal{P}_D^t)^{-1}\mathcal{T}$ has six exact eigenvalues
$1$, $(1 \pm \sqrt{5})/2$, and $2\cos(5\pi/7), 2\cos(3\pi/7), 2\cos(\pi/7)$ with geometric and
algebraic multiplicities $n_1 - n_2$, $n_2 - n_3$, and $n_3$, respectively. -/
theorem tridiagDiagPrecond_zero₂₃_multiplicities
    (hA₁ : A₁.PosDef) (hB₁ : B₁.HasFullRowRank) (hB₂ : B₂.HasFullRowRank) :
    let K := (tridiagDiagPrecond A₁ 0 (0 : Matrix n₃ n₃ ℝ) B₁ B₂)⁻¹ *
      tridiagMatrix A₁ 0 0 B₁ B₂
    K.charpoly.rootMultiplicity 1 = Fintype.card n₁ - Fintype.card n₂ ∧
      Module.finrank ℝ (Module.End.eigenspace K.mulVecLin 1) = Fintype.card n₁ - Fintype.card n₂ ∧
      K.charpoly.rootMultiplicity ((1 - Real.sqrt 5) / 2) = Fintype.card n₂ - Fintype.card n₃ ∧
      Module.finrank ℝ (Module.End.eigenspace K.mulVecLin ((1 - Real.sqrt 5) / 2)) =
        Fintype.card n₂ - Fintype.card n₃ ∧
      K.charpoly.rootMultiplicity ((1 + Real.sqrt 5) / 2) = Fintype.card n₂ - Fintype.card n₃ ∧
      Module.finrank ℝ (Module.End.eigenspace K.mulVecLin ((1 + Real.sqrt 5) / 2)) =
        Fintype.card n₂ - Fintype.card n₃ ∧
      K.charpoly.rootMultiplicity (2 * Real.cos (5 * Real.pi / 7)) = Fintype.card n₃ ∧
      Module.finrank ℝ (Module.End.eigenspace K.mulVecLin (2 * Real.cos (5 * Real.pi / 7))) =
        Fintype.card n₃ ∧
      K.charpoly.rootMultiplicity (2 * Real.cos (3 * Real.pi / 7)) = Fintype.card n₃ ∧
      Module.finrank ℝ (Module.End.eigenspace K.mulVecLin (2 * Real.cos (3 * Real.pi / 7))) =
        Fintype.card n₃ ∧
      K.charpoly.rootMultiplicity (2 * Real.cos (Real.pi / 7)) = Fintype.card n₃ ∧
      Module.finrank ℝ (Module.End.eigenspace K.mulVecLin (2 * Real.cos (Real.pi / 7))) =
        Fintype.card n₃ ∧
      ∀ (μ : ℝ) (v : (n₁ ⊕ n₂) ⊕ n₃ → ℝ), v ≠ 0 → K *ᵥ v = μ • v →
        μ = 1 ∨ μ = (1 - Real.sqrt 5) / 2 ∨ μ = (1 + Real.sqrt 5) / 2 ∨
          μ = 2 * Real.cos (5 * Real.pi / 7) ∨ μ = 2 * Real.cos (3 * Real.pi / 7) ∨
          μ = 2 * Real.cos (Real.pi / 7) := by
  dsimp only
  set P := tridiagDiagPrecond A₁ (0 : Matrix n₂ n₂ ℝ) 0 B₁ B₂
  set K := P⁻¹ * tridiagMatrix A₁ (0 : Matrix n₂ n₂ ℝ) 0 B₁ B₂
  have hT := isUnit_tridiagMatrix_of_hasFullRowRank hA₁ PosSemidef.zero PosSemidef.zero hB₁ hB₂
  have hP := posDef_tridiagDiagPrecond hA₁ PosSemidef.zero PosSemidef.zero hB₁ hT
  have hTsym := isSymm_tridiagMatrix hA₁.1.isSymm isSymm_zero isSymm_zero B₁ B₂
  obtain ⟨hS, hMsym, hconj⟩ := posDef_conj_hermitian hP hTsym
  have hmult := rootMultiplicity_charpoly_eq_finrank_of_conj_hermitian hS hMsym hconj
  set φ₁ := (1 - Real.sqrt 5) / 2
  set φ₂ := (1 + Real.sqrt 5) / 2
  set r₁ := 2 * Real.cos (5 * Real.pi / 7)
  set r₂ := 2 * Real.cos (3 * Real.pi / 7)
  set r₃ := 2 * Real.cos (Real.pi / 7)
  let d₁ := Fintype.card n₁ - Fintype.card n₂
  let d₂ := Fintype.card n₂ - Fintype.card n₃
  let d₃ := Fintype.card n₃
  have hchar := charpoly_tridiagDiagPrecond_inv_mul_zero₂₃ hA₁ hB₁ hB₂
  have hp1_ne : (X - 1 : ℝ[X]) ^ d₁ ≠ 0 := ((Polynomial.monic_X_sub_C 1).pow d₁).ne_zero
  have hp2_ne : (X ^ 2 - X - 1 : ℝ[X]) ^ d₂ ≠ 0 := by
    rw [golden_poly_eq_prod]
    exact (((Polynomial.monic_X_sub_C φ₁).mul (Polynomial.monic_X_sub_C φ₂)).pow d₂).ne_zero
  have hp3_ne : heptagonCubic ^ d₃ ≠ 0 := (heptagonCubic_monic.pow d₃).ne_zero
  have hroots : K.charpoly.roots =
      d₁ • {(1 : ℝ)} + d₂ • {φ₁, φ₂} + d₃ • {r₁, r₂, r₃} := by
    rw [hchar, Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hp1_ne hp2_ne) hp3_ne),
      Polynomial.roots_mul (mul_ne_zero hp1_ne hp2_ne), Polynomial.roots_pow,
      Polynomial.roots_pow, Polynomial.roots_pow, show (X - 1 : ℝ[X]) = X - C 1 by simp,
      Polynomial.roots_X_sub_C, golden_poly_eq_prod,
      Polynomial.roots_mul (mul_ne_zero (Polynomial.monic_X_sub_C φ₁).ne_zero
        (Polynomial.monic_X_sub_C φ₂).ne_zero),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, heptagonCubic_roots_eq]
    simp [Multiset.insert_eq_cons, d₁, d₂, d₃, r₁, r₂, r₃]
  have hord := heptagonCubic_roots_strict_order
  have hcnt (x : ℝ) : K.charpoly.rootMultiplicity x =
      d₁ * (if 1 = x then 1 else 0) +
        d₂ * ((if φ₁ = x then 1 else 0) + (if φ₂ = x then 1 else 0)) +
        d₃ * ((if r₁ = x then 1 else 0) + (if r₂ = x then 1 else 0) +
          (if r₃ = x then 1 else 0)) := by
    rw [← Polynomial.count_roots, hroots, Multiset.count_add, Multiset.count_add,
      Multiset.count_nsmul, Multiset.count_nsmul, Multiset.count_nsmul, Multiset.count_singleton,
      Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton,
      Multiset.insert_eq_cons, Multiset.insert_eq_cons, Multiset.count_cons,
      Multiset.count_cons, Multiset.count_singleton]
    simp only [@eq_comm ℝ x]
    ring
  have hm1 : K.charpoly.rootMultiplicity 1 = d₁ := by
    rw [hcnt, ite_eq_left rfl, ite_eq_right (by dsimp [φ₁]; linarith),
      ite_eq_right (by dsimp [φ₂]; linarith), ite_eq_right (by dsimp [r₁]; linarith),
      ite_eq_right (by dsimp [r₂]; linarith), ite_eq_right (by dsimp [r₃]; linarith)]; ring
  have hmφ₁ : K.charpoly.rootMultiplicity φ₁ = d₂ := by
    rw [hcnt, ite_eq_right (by dsimp [φ₁]; linarith), ite_eq_left rfl,
      ite_eq_right (by dsimp [φ₁, φ₂]; linarith), ite_eq_right (by dsimp [φ₁, r₁]; linarith),
      ite_eq_right (by dsimp [φ₁, r₂]; linarith), ite_eq_right (by dsimp [φ₁, r₃]; linarith)]
    ring
  have hmφ₂ : K.charpoly.rootMultiplicity φ₂ = d₂ := by
    rw [hcnt, ite_eq_right (by dsimp [φ₂]; linarith), ite_eq_right (by dsimp [φ₁, φ₂]; linarith),
      ite_eq_left rfl, ite_eq_right (by dsimp [φ₂, r₁]; linarith),
      ite_eq_right (by dsimp [φ₂, r₂]; linarith), ite_eq_right (by dsimp [φ₂, r₃]; linarith)]
    ring
  have hmr₁ : K.charpoly.rootMultiplicity r₁ = d₃ := by
    rw [hcnt, ite_eq_right (by dsimp [r₁]; linarith), ite_eq_right (by dsimp [φ₁, r₁]; linarith),
      ite_eq_right (by dsimp [φ₂, r₁]; linarith), ite_eq_left rfl,
      ite_eq_right (by dsimp [r₁, r₂]; linarith), ite_eq_right (by dsimp [r₁, r₃]; linarith)]
    ring
  have hmr₂ : K.charpoly.rootMultiplicity r₂ = d₃ := by
    rw [hcnt, ite_eq_right (by dsimp [r₂]; linarith), ite_eq_right (by dsimp [φ₁, r₂]; linarith),
      ite_eq_right (by dsimp [φ₂, r₂]; linarith), ite_eq_right (by dsimp [r₁, r₂]; linarith),
      ite_eq_left rfl, ite_eq_right (by dsimp [r₂, r₃]; linarith)]; ring
  have hmr₃ : K.charpoly.rootMultiplicity r₃ = d₃ := by
    rw [hcnt, ite_eq_right (by dsimp [r₃]; linarith), ite_eq_right (by dsimp [φ₁, r₃]; linarith),
      ite_eq_right (by dsimp [φ₂, r₃]; linarith), ite_eq_right (by dsimp [r₁, r₃]; linarith),
      ite_eq_right (by dsimp [r₂, r₃]; linarith), ite_eq_left rfl]; ring
  refine ⟨hm1, (hmult 1).symm.trans hm1, hmφ₁, (hmult φ₁).symm.trans hmφ₁, hmφ₂,
    (hmult φ₂).symm.trans hmφ₂, hmr₁, (hmult r₁).symm.trans hmr₁, hmr₂,
    (hmult r₂).symm.trans hmr₂, hmr₃, (hmult r₃).symm.trans hmr₃, fun μ v hv heig ↦ ?_⟩
  have hmem := mem_roots_of_mulVec_eq_smul hv heig
  rw [hroots, Multiset.mem_add, Multiset.mem_add] at hmem
  rcases hmem with (h1 | h2) | h3
  · left; simpa using Multiset.mem_of_mem_nsmul h1
  · right
    have hmem2 := Multiset.mem_of_mem_nsmul h2
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem2
    rcases hmem2 with rfl | rfl; exacts [Or.inl rfl, Or.inr (Or.inl rfl)]
  · right; right; right
    have hmem3 := Multiset.mem_of_mem_nsmul h3
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem3
    rcases hmem3 with rfl | rfl | rfl; exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]

/-- Complex spectrum localization for $(\mathcal{P}_D^t)^{-1}\mathcal{T}$ when $A_2 = 0$,
$A_3 = 0$, and $B_1, B_2$ have full row rank. -/
theorem spectrum_complex_tridiagDiagPrecond_inv_mul_zero₂₃
    (hA₁ : A₁.PosDef) (hB₁ : B₁.HasFullRowRank) (hB₂ : B₂.HasFullRowRank)
    {z : ℂ} (hz : z ∈ spectrum ℂ
      (((tridiagDiagPrecond A₁ 0 (0 : Matrix n₃ n₃ ℝ) B₁ B₂)⁻¹ *
        tridiagMatrix A₁ 0 0 B₁ B₂).map Complex.ofReal)) :
    ∃ μ : ℝ, z = (μ : ℂ) ∧
      (μ = 1 ∨ μ = (1 - Real.sqrt 5) / 2 ∨ μ = (1 + Real.sqrt 5) / 2 ∨
        μ = 2 * Real.cos (5 * Real.pi / 7) ∨ μ = 2 * Real.cos (3 * Real.pi / 7) ∨
        μ = 2 * Real.cos (Real.pi / 7)) := by
  have hT := isUnit_tridiagMatrix_of_hasFullRowRank hA₁ PosSemidef.zero PosSemidef.zero hB₁ hB₂
  have hP := posDef_tridiagDiagPrecond hA₁ PosSemidef.zero PosSemidef.zero hB₁ hT
  have hTsym := isSymm_tridiagMatrix hA₁.1.isSymm isSymm_zero isSymm_zero B₁ B₂
  obtain ⟨hS, hMsym, hconj⟩ := posDef_conj_hermitian hP hTsym
  obtain ⟨μ, rfl, _, hv, heig⟩ := mem_spectrum_real_of_conj_hermitian hS hMsym hconj hz
  exact ⟨μ, rfl, (tridiagDiagPrecond_zero₂₃_multiplicities hA₁ hB₁ hB₂).2.2.2.2.2.2.2.2.2.2.2.2
    μ _ hv heig⟩

end ZeroA2Proofs

end Papers.arxiv_2605_14157
