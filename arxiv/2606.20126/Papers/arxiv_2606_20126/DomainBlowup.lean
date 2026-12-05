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

public import Papers.arxiv_2606_20126.MobiusMap
public import Papers.arxiv_2606_20126.DomainChainsAndGrassmann

import Mathlib.Analysis.Normed.Module.Convex

/-!
# Boundary Blow-Up of the Möbius Map on `W_A` and `U_A`

Formalization of Lemma `\ref{diverge}` (`\cite[Lemma 4.2]{MoS}`) and Corollary `\ref{kdjeno}`
in Section 3 of Peter Šemrl's paper, proved under standard Lean axioms. Whenever a sequence
`(X_k)` in `W_A` (respectively `U_A`) converges to a matrix `X` outside `W_A` (respectively
outside `U_A`), the L2 operator norm `‖ψ_A(X_k)‖` diverges to `∞` (and similarly for
`ψ_{T,A}(X_k) = T ψ_A(X_k) Tᵀ` when `T` is invertible).

## Main declarations

* `lemma_diverge`: if `(X_k) ⊂ W_A` converges to `X ∉ W_A`, then `‖ψ_A(X_k)‖ → ∞`.
* `tendsto_norm_psiSymm_atTop_of_domainW`, `tendsto_norm_coe_psiSymm_atTop_of_domainW`:
  `SymmetricMatrix` and coerced-matrix norm variants of `lemma_diverge`.
* `mem_domainU_of_mem_domainW_of_tendsto`, `closure_domainU_inter_domainW_eq`,
  `frontier_domainU_disjoint_domainW`: `U_A` is relatively closed in `W_A`, so no sequence in
  `U_A` can converge to a point of `W_A \ U_A`.
* `corollary_kdjeno`: if `(X_k) ⊂ U_A` converges to `X ∉ U_A`, then `‖ψ_A(X_k)‖ → ∞`.
* `tendsto_norm_psiSymm_atTop_of_domainU`, `tendsto_norm_psiSymmDomainU_atTop`,
  `tendsto_norm_mobiusMat_atTop_of_domainW`, `tendsto_norm_mobiusMat_atTop_of_domainU`:
  `psiSymm`, `psiSymmDomainU`, and invertible-congruence `mobiusMat` blow-up corollaries.

## Source correspondence

Citing `orderembedreal.tex` (`arXiv:2606.20126`, Section 3):
* Lemma `\ref{diverge}` (`\cite[Lemma 4.2]{MoS}`, lines 1133–1137): `lemma_diverge`,
  `tendsto_norm_psiSymm_atTop_of_domainW`, `tendsto_norm_coe_psiSymm_atTop_of_domainW`.
* Corollary `\ref{kdjeno}` (lines 1141–1145): `mem_domainU_of_mem_domainW_of_tendsto`,
  `corollary_kdjeno`, `tendsto_norm_psiSymm_atTop_of_domainU`,
  `tendsto_norm_psiSymmDomainU_atTop`.
* Section 4 usage (line 1175): `tendsto_norm_mobiusMat_atTop_of_domainW`,
  `tendsto_norm_mobiusMat_atTop_of_domainU`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_20126

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

section OperatorNormAux

private lemma l2_opNorm_mulVec_toLp_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) :
    ‖WithLp.toLp 2 (M *ᵥ w)‖ ≤ ‖M‖ * ‖WithLp.toLp 2 w‖ := by
  rw [← Matrix.toEuclideanCLM_toLp (𝕜 := ℝ) M w, ← Matrix.l2_opNorm_toEuclideanCLM (𝕜 := ℝ) M]
  exact (Matrix.toEuclideanCLM (𝕜 := ℝ) M).le_opNorm (WithLp.toLp 2 w)

private lemma exists_unit_mulVec_eq_zero_of_not_isUnit {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : ¬ IsUnit M) :
    ∃ v : Fin n → ℝ, v ≠ 0 ∧ ‖WithLp.toLp 2 v‖ = 1 ∧ M *ᵥ v = 0 := by
  have hdet : M.det = 0 := by
    simpa [Matrix.isUnit_iff_isUnit_det] using hM
  obtain ⟨v₀, hv₀_ne, hMv₀⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let u₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v₀
  have hu₀_pos : 0 < ‖u₀‖ :=
    norm_pos_iff.mpr fun h0 ↦ hv₀_ne (congrArg WithLp.ofLp h0)
  let v : Fin n → ℝ := ‖u₀‖⁻¹ • v₀
  have hv_norm : ‖WithLp.toLp 2 v‖ = 1 := by
    have hv_toLp : WithLp.toLp 2 v = ‖u₀‖⁻¹ • u₀ := rfl
    rw [hv_toLp, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hu₀_pos.le),
      inv_mul_cancel₀ hu₀_pos.ne']
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have h1 : (1 : ℝ) = 0 := by
      rw [← hv_norm, show WithLp.toLp 2 v = 0 from by rw [h0]; rfl, norm_zero]
    norm_num at h1
  exact ⟨v, hv_ne, hv_norm, by dsimp only [v]; rw [Matrix.mulVec_smul, hMv₀, smul_zero]⟩

private lemma nonsing_inv_mulVec_cancel {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : IsUnit B) (v : Fin n → ℝ) :
    B⁻¹ *ᵥ (B *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hB),
    Matrix.one_mulVec]

private lemma psiMat_mul_eq_one_sub_inv {n : ℕ} (A : SymmetricMatrix n)
    {X : SymmetricMatrix n} (hX : X ∈ domainW A) :
    psiMat A X * (A : Matrix (Fin n) (Fin n) ℝ) =
      1 - ((X : Matrix (Fin n) (Fin n) ℝ) * A + 1)⁻¹ := by
  have hdet : IsUnit ((X : Matrix (Fin n) (Fin n) ℝ) * A + 1).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ((mem_domainW_iff).mp hX)
  let B : Matrix (Fin n) (Fin n) ℝ := (X : Matrix (Fin n) (Fin n) ℝ) * A + 1
  calc psiMat A X * (A : Matrix (Fin n) (Fin n) ℝ)
    _ = B⁻¹ * ((X : Matrix (Fin n) (Fin n) ℝ) * A) := by rw [psiMat_def, Matrix.mul_assoc]
    _ = B⁻¹ * (B - 1) := by simp [B]
    _ = 1 - B⁻¹ := by
        rw [Matrix.mul_sub, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]

private lemma tendsto_atTop_of_tendsto_zero_pos_mul {c d : ℕ → ℝ}
    (hc_pos : ∀ k : ℕ, 0 < c k)
    (hc_tend : Filter.Tendsto c Filter.atTop (nhds 0))
    (hcd : ∀ k : ℕ, 1 ≤ d k * c k) :
    Filter.Tendsto d Filter.atTop Filter.atTop := by
  have hinv_le : ∀ k : ℕ, (c k)⁻¹ ≤ d k := fun k ↦ by
    rw [← one_div]
    exact (div_le_iff₀ (hc_pos k)).mpr (by simpa only [one_mul] using hcd k)
  have hc_nhds : Filter.Tendsto c Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hc_tend, Filter.Eventually.of_forall hc_pos⟩
  exact Filter.tendsto_atTop_mono hinv_le (tendsto_inv_nhdsGT_zero.comp hc_nhds)

end OperatorNormAux

section LemmaDiverge

/-- **Lemma `diverge`** (real symmetric case of Mori–Šemrl): if `A ∈ S_n` and a sequence
`(X_k)` in `W_A` converges to `X ∉ W_A`, then `‖ψ_A(X_k)‖ → ∞`. -/
theorem lemma_diverge {n : ℕ} (A : SymmetricMatrix n)
    {Xseq : ℕ → SymmetricMatrix n} {X : SymmetricMatrix n}
    (hW : ∀ k : ℕ, Xseq k ∈ domainW A) (hX : X ∉ domainW A)
    (htend : Filter.Tendsto Xseq Filter.atTop (nhds X)) :
    Filter.Tendsto (fun k ↦ ‖psiMat A (Xseq k)‖) Filter.atTop Filter.atTop := by
  have hA_ne : A ≠ 0 := fun h0 ↦ hX (by rw [h0, domainW_zero]; exact Set.mem_univ X)
  have hA_norm_pos : 0 < ‖(A : Matrix (Fin n) (Fin n) ℝ)‖ :=
    norm_pos_iff.mpr fun h0 ↦ hA_ne (ext_symm (by simpa using h0))
  let M : Matrix (Fin n) (Fin n) ℝ := (X : Matrix (Fin n) (Fin n) ℝ) * A + 1
  obtain ⟨v, hv_ne, hv_norm, hMv⟩ := exists_unit_mulVec_eq_zero_of_not_isUnit
    (by simpa [M, mem_domainW_iff] using hX : ¬ IsUnit M)
  let B : ℕ → Matrix (Fin n) (Fin n) ℝ := fun k ↦ (Xseq k : Matrix (Fin n) (Fin n) ℝ) * A + 1
  have hB_unit : ∀ k : ℕ, IsUnit (B k) := fun k ↦ (mem_domainW_iff).mp (hW k)
  let c : ℕ → ℝ := fun k ↦ ‖WithLp.toLp 2 (B k *ᵥ v)‖
  have hc_pos : ∀ k : ℕ, 0 < c k := fun k ↦ norm_pos_iff.mpr fun h0 ↦ hv_ne <| by
    have hmul0 : B k *ᵥ v = 0 := congrArg WithLp.ofLp h0
    calc v = (B k)⁻¹ *ᵥ (B k *ᵥ v) := (nonsing_inv_mulVec_cancel (hB_unit k) v).symm
      _ = 0 := by rw [hmul0, Matrix.mulVec_zero]
  have hcd : ∀ k : ℕ, 1 ≤ ‖(B k)⁻¹‖ * c k := fun k ↦ by
    calc (1 : ℝ) = ‖WithLp.toLp 2 v‖ := hv_norm.symm
      _ = ‖WithLp.toLp 2 ((B k)⁻¹ *ᵥ (B k *ᵥ v))‖ := by
          rw [nonsing_inv_mulVec_cancel (hB_unit k) v]
      _ ≤ ‖(B k)⁻¹‖ * c k := l2_opNorm_mulVec_toLp_le (B k)⁻¹ (B k *ᵥ v)
  have hc_le : ∀ k : ℕ, c k ≤ dist (Xseq k) X * ‖(A : Matrix (Fin n) (Fin n) ℝ)‖ := fun k ↦ by
    have hdiff : B k *ᵥ v = (B k - M) *ᵥ v := by rw [Matrix.sub_mulVec, hMv, sub_zero]
    have hBM : B k - M = ((Xseq k : Matrix (Fin n) (Fin n) ℝ) - X) * A := by
      dsimp only [B, M]; noncomm_ring
    calc c k = ‖WithLp.toLp 2 ((B k - M) *ᵥ v)‖ := by dsimp only [c]; rw [hdiff]
      _ ≤ ‖B k - M‖ * ‖WithLp.toLp 2 v‖ := l2_opNorm_mulVec_toLp_le (B k - M) v
      _ = ‖((Xseq k : Matrix (Fin n) (Fin n) ℝ) - X) * A‖ := by rw [hv_norm, mul_one, hBM]
      _ ≤ ‖(Xseq k : Matrix (Fin n) (Fin n) ℝ) - X‖ * ‖(A : Matrix (Fin n) (Fin n) ℝ)‖ :=
          Matrix.l2_opNorm_mul _ _
      _ = dist (Xseq k) X * ‖(A : Matrix (Fin n) (Fin n) ℝ)‖ := by
          rw [Subtype.dist_eq, dist_eq_norm]
  have hbound_tend :
      Filter.Tendsto (fun k ↦ dist (Xseq k) X * ‖(A : Matrix (Fin n) (Fin n) ℝ)‖)
        Filter.atTop (nhds 0) := by
    simpa using
      (tendsto_iff_dist_tendsto_zero.mp htend).mul_const ‖(A : Matrix (Fin n) (Fin n) ℝ)‖
  have hc_tend : Filter.Tendsto c Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound_tend
      (fun k ↦ (hc_pos k).le) hc_le
  have hinv_tend : Filter.Tendsto (fun k ↦ ‖(B k)⁻¹‖) Filter.atTop Filter.atTop :=
    tendsto_atTop_of_tendsto_zero_pos_mul hc_pos hc_tend hcd
  have hle_psi : ∀ k : ℕ,
      (‖(B k)⁻¹‖ - ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖) /
          ‖(A : Matrix (Fin n) (Fin n) ℝ)‖ ≤ ‖psiMat A (Xseq k)‖ := fun k ↦ by
    have h1 : ‖(B k)⁻¹‖ - ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ ‖(1 : Matrix _ _ ℝ) - (B k)⁻¹‖ := by
      have htri := norm_sub_norm_le (B k)⁻¹ (1 : Matrix (Fin n) (Fin n) ℝ)
      rwa [norm_sub_rev] at htri
    have h2 : ‖(1 : Matrix (Fin n) (Fin n) ℝ) - (B k)⁻¹‖ =
        ‖psiMat A (Xseq k) * (A : Matrix (Fin n) (Fin n) ℝ)‖ := by
      rw [psiMat_mul_eq_one_sub_inv A (hW k)]
    exact div_le_of_le_mul₀ hA_norm_pos.le (norm_nonneg _)
      (h1.trans (h2 ▸ Matrix.l2_opNorm_mul _ _))
  have hsub_tend :
      Filter.Tendsto (fun k ↦ ‖(B k)⁻¹‖ - ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖)
        Filter.atTop Filter.atTop := by
    simpa only [sub_eq_add_neg] using
      hinv_tend.atTop_add (tendsto_const_nhds (x := -‖(1 : Matrix (Fin n) (Fin n) ℝ)‖))
  have hdiv_tend :
      Filter.Tendsto
        (fun k ↦ (‖(B k)⁻¹‖ - ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖) /
          ‖(A : Matrix (Fin n) (Fin n) ℝ)‖)
        Filter.atTop Filter.atTop := by
    simp_rw [div_eq_mul_inv]
    exact Filter.Tendsto.atTop_mul_const (inv_pos.mpr hA_norm_pos) hsub_tend
  exact Filter.tendsto_atTop_mono hle_psi hdiv_tend

/-- Coerced-matrix `psiSymm` norm variant of Lemma `diverge`. -/
theorem tendsto_norm_coe_psiSymm_atTop_of_domainW {n : ℕ} (A : SymmetricMatrix n)
    {Xseq : ℕ → SymmetricMatrix n} {X : SymmetricMatrix n}
    (hW : ∀ k : ℕ, Xseq k ∈ domainW A) (hX : X ∉ domainW A)
    (htend : Filter.Tendsto Xseq Filter.atTop (nhds X)) :
    Filter.Tendsto
      (fun k ↦ ‖(psiSymm A ⟨Xseq k, hW k⟩ : Matrix (Fin n) (Fin n) ℝ)‖)
      Filter.atTop Filter.atTop := by
  simpa only [coe_psiSymm] using lemma_diverge A hW hX htend

/-- `SymmetricMatrix` norm variant of Lemma `diverge`. -/
theorem tendsto_norm_psiSymm_atTop_of_domainW {n : ℕ} (A : SymmetricMatrix n)
    {Xseq : ℕ → SymmetricMatrix n} {X : SymmetricMatrix n}
    (hW : ∀ k : ℕ, Xseq k ∈ domainW A) (hX : X ∉ domainW A)
    (htend : Filter.Tendsto Xseq Filter.atTop (nhds X)) :
    Filter.Tendsto (fun k ↦ ‖psiSymm A ⟨Xseq k, hW k⟩‖) Filter.atTop Filter.atTop :=
  tendsto_norm_coe_psiSymm_atTop_of_domainW A hW hX htend

end LemmaDiverge

section CorollaryKdjeno

/-- `U_A` is relatively closed in `W_A`: if `(X_k) ⊂ U_A` converges to `X ∈ W_A`, then
`X ∈ U_A`. -/
theorem mem_domainU_of_mem_domainW_of_tendsto {n : ℕ} (A : SymmetricMatrix n)
    {Xseq : ℕ → SymmetricMatrix n} {X : SymmetricMatrix n}
    (hU : ∀ k : ℕ, Xseq k ∈ domainU A) (hXW : X ∈ domainW A)
    (htend : Filter.Tendsto Xseq Filter.atTop (nhds X)) :
    X ∈ domainU A := by
  obtain ⟨r, hr, hball_sub⟩ := Metric.isOpen_iff.mp (isOpen_domainW A) X hXW
  have hev : ∀ᶠ k in Filter.atTop, Xseq k ∈ Metric.ball X r :=
    htend (Metric.ball_mem_nhds X hr)
  obtain ⟨k, hk_ball⟩ := hev.exists
  have hball_pre : IsPreconnected (Metric.ball X r) := (convex_ball X r).isPreconnected
  have hball_comp : Metric.ball X r ⊆ connectedComponentIn (domainW A) (Xseq k) :=
    hball_pre.subset_connectedComponentIn hk_ball hball_sub
  have hcomp_eq : connectedComponentIn (domainW A) (Xseq k) = domainU A := by
    rw [domainU_def]
    exact (connectedComponentIn_eq (by simpa only [domainU_def] using hU k)).symm
  rw [← hcomp_eq]
  exact hball_comp (Metric.mem_ball_self hr)

/-- Every point of `closure (domainU A) ∩ domainW A` lies in `domainU A`. -/
theorem closure_domainU_inter_domainW_eq {n : ℕ} (A : SymmetricMatrix n) :
    closure (domainU A) ∩ domainW A = domainU A := by
  refine le_antisymm ?_ (Set.subset_inter subset_closure (domainU_subset_domainW A))
  rintro X ⟨hXcl, hXW⟩
  rw [mem_closure_iff_seq_limit] at hXcl
  obtain ⟨Xseq, hU, htend⟩ := hXcl
  exact mem_domainU_of_mem_domainW_of_tendsto A hU hXW htend

/-- The topological frontier of `U_A` is disjoint from `W_A`. -/
theorem frontier_domainU_disjoint_domainW {n : ℕ} (A : SymmetricMatrix n) :
    Disjoint (frontier (domainU A)) (domainW A) := by
  rw [Set.disjoint_iff]
  rintro X ⟨⟨hXcl, hXnot⟩, hXW⟩
  have hXU : X ∈ domainU A := by
    rw [← closure_domainU_inter_domainW_eq A]
    exact ⟨hXcl, hXW⟩
  rw [(isOpen_domainU A).interior_eq] at hXnot
  exact hXnot hXU

/-- **Corollary `kdjeno`**: if `A ∈ S_n` and a sequence `(X_k)` in `U_A` converges to `X ∉ U_A`,
then `‖ψ_A(X_k)‖ → ∞`. -/
theorem corollary_kdjeno {n : ℕ} (A : SymmetricMatrix n)
    {Xseq : ℕ → SymmetricMatrix n} {X : SymmetricMatrix n}
    (hU : ∀ k : ℕ, Xseq k ∈ domainU A) (hX : X ∉ domainU A)
    (htend : Filter.Tendsto Xseq Filter.atTop (nhds X)) :
    Filter.Tendsto (fun k ↦ ‖psiMat A (Xseq k)‖) Filter.atTop Filter.atTop := by
  have hW : ∀ k : ℕ, Xseq k ∈ domainW A := fun k ↦ domainU_subset_domainW A (hU k)
  have hXW : X ∉ domainW A := fun hmem ↦
    hX (mem_domainU_of_mem_domainW_of_tendsto A hU hmem htend)
  exact lemma_diverge A hW hXW htend

/-- Coerced-matrix `psiSymm` norm variant of Corollary `kdjeno`. -/
theorem tendsto_norm_coe_psiSymm_atTop_of_domainU {n : ℕ} (A : SymmetricMatrix n)
    {Xseq : ℕ → SymmetricMatrix n} {X : SymmetricMatrix n}
    (hU : ∀ k : ℕ, Xseq k ∈ domainU A) (hX : X ∉ domainU A)
    (htend : Filter.Tendsto Xseq Filter.atTop (nhds X)) :
    Filter.Tendsto
      (fun k ↦ ‖(psiSymm A ⟨Xseq k, domainU_subset_domainW A (hU k)⟩ : Matrix (Fin n) (Fin n) ℝ)‖)
      Filter.atTop Filter.atTop := by
  simpa only [coe_psiSymm] using corollary_kdjeno A hU hX htend

/-- `psiSymm` norm variant of Corollary `kdjeno`. -/
theorem tendsto_norm_psiSymm_atTop_of_domainU {n : ℕ} (A : SymmetricMatrix n)
    {Xseq : ℕ → SymmetricMatrix n} {X : SymmetricMatrix n}
    (hU : ∀ k : ℕ, Xseq k ∈ domainU A) (hX : X ∉ domainU A)
    (htend : Filter.Tendsto Xseq Filter.atTop (nhds X)) :
    Filter.Tendsto (fun k ↦ ‖psiSymm A ⟨Xseq k, domainU_subset_domainW A (hU k)⟩‖)
      Filter.atTop Filter.atTop :=
  tendsto_norm_coe_psiSymm_atTop_of_domainU A hU hX htend

/-- `psiSymmDomainU` norm variant of Corollary `kdjeno`. -/
theorem tendsto_norm_psiSymmDomainU_atTop {n : ℕ} (A : SymmetricMatrix n)
    {Xseq : ℕ → SymmetricMatrix n} {X : SymmetricMatrix n}
    (hU : ∀ k : ℕ, Xseq k ∈ domainU A) (hX : X ∉ domainU A)
    (htend : Filter.Tendsto Xseq Filter.atTop (nhds X)) :
    Filter.Tendsto (fun k ↦ ‖(psiSymmDomainU A ⟨Xseq k, hU k⟩ : SymmetricMatrix n)‖)
      Filter.atTop Filter.atTop := by
  simpa only [coe_psiSymmDomainU] using tendsto_norm_psiSymm_atTop_of_domainU A hU hX htend

/-- Invertible-congruence Möbius blow-up on `W_A`: if `T` is invertible and `(X_k) ⊂ W_A`
converges to `X ∉ W_A`, then `‖mobiusMat T A (X_k)‖ → ∞`. -/
theorem tendsto_norm_mobiusMat_atTop_of_domainW {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : IsUnit T) (A : SymmetricMatrix n)
    {Xseq : ℕ → SymmetricMatrix n} {X : SymmetricMatrix n}
    (hW : ∀ k : ℕ, Xseq k ∈ domainW A) (hX : X ∉ domainW A)
    (htend : Filter.Tendsto Xseq Filter.atTop (nhds X)) :
    Filter.Tendsto (fun k ↦ ‖mobiusMat T A (Xseq k)‖) Filter.atTop Filter.atTop := by
  by_cases hn : n = 0
  · subst hn
    exfalso
    exact hX (by
      rw [mem_domainW_iff]
      exact ⟨1, Subsingleton.elim _ _⟩)
  · have hpos_n : 0 < n := Nat.pos_of_ne_zero hn
    let _ : Nonempty (Fin n) := ⟨⟨0, hpos_n⟩⟩
    have hT_det : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det _).mp hT
    have hTt_det : IsUnit Tᵀ.det := by simpa only [Matrix.det_transpose] using hT_det
    have hTinv_ne : T⁻¹ ≠ 0 := by
      intro h0
      have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
        calc (1 : Matrix (Fin n) (Fin n) ℝ) = T * T⁻¹ := (Matrix.mul_nonsing_inv _ hT_det).symm
          _ = 0 := by rw [h0, Matrix.mul_zero]
      exact one_ne_zero h1
    have hTtinv_ne : Tᵀ⁻¹ ≠ 0 := by
      intro h0
      have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
        calc (1 : Matrix (Fin n) (Fin n) ℝ) = Tᵀ * Tᵀ⁻¹ := (Matrix.mul_nonsing_inv _ hTt_det).symm
          _ = 0 := by rw [h0, Matrix.mul_zero]
      exact one_ne_zero h1
    have hc_pos : 0 < ‖T⁻¹‖ * ‖Tᵀ⁻¹‖ :=
      mul_pos (norm_pos_iff.mpr hTinv_ne) (norm_pos_iff.mpr hTtinv_ne)
    have hpsi_le : ∀ k : ℕ,
        ‖psiMat A (Xseq k)‖ / (‖T⁻¹‖ * ‖Tᵀ⁻¹‖) ≤ ‖mobiusMat T A (Xseq k)‖ := by
      intro k
      have heq : psiMat A (Xseq k) = T⁻¹ * mobiusMat T A (Xseq k) * Tᵀ⁻¹ := by
        rw [mobiusMat_def, psiMat_def]
        let Xk : Matrix (Fin n) (Fin n) ℝ := Xseq k
        let AM : Matrix (Fin n) (Fin n) ℝ := A
        calc (Xk * AM + 1)⁻¹ * Xk
          _ = (T⁻¹ * T) * ((Xk * AM + 1)⁻¹ * Xk) * (Tᵀ * Tᵀ⁻¹) := by
              rw [Matrix.nonsing_inv_mul _ hT_det, Matrix.mul_nonsing_inv _ hTt_det,
                Matrix.one_mul, Matrix.mul_one]
          _ = T⁻¹ * (T * (Xk * AM + 1)⁻¹ * Xk * Tᵀ) * Tᵀ⁻¹ := by
              simp only [Matrix.mul_assoc]
      have hbound : ‖psiMat A (Xseq k)‖ ≤ (‖T⁻¹‖ * ‖Tᵀ⁻¹‖) * ‖mobiusMat T A (Xseq k)‖ := by
        calc ‖psiMat A (Xseq k)‖
          _ = ‖T⁻¹ * mobiusMat T A (Xseq k) * Tᵀ⁻¹‖ := by rw [heq]
          _ ≤ ‖T⁻¹ * mobiusMat T A (Xseq k)‖ * ‖Tᵀ⁻¹‖ := Matrix.l2_opNorm_mul _ _
          _ ≤ (‖T⁻¹‖ * ‖mobiusMat T A (Xseq k)‖) * ‖Tᵀ⁻¹‖ :=
              mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
          _ = (‖T⁻¹‖ * ‖Tᵀ⁻¹‖) * ‖mobiusMat T A (Xseq k)‖ := by ring
      exact div_le_of_le_mul₀ hc_pos.le (norm_nonneg _) (by simpa only [mul_comm] using hbound)
    have hpsi_tend : Filter.Tendsto (fun k ↦ ‖psiMat A (Xseq k)‖) Filter.atTop Filter.atTop :=
      lemma_diverge A hW hX htend
    have hdiv_tend :
        Filter.Tendsto (fun k ↦ ‖psiMat A (Xseq k)‖ / (‖T⁻¹‖ * ‖Tᵀ⁻¹‖))
          Filter.atTop Filter.atTop := by
      simp_rw [div_eq_mul_inv]
      exact Filter.Tendsto.atTop_mul_const (inv_pos.mpr hc_pos) hpsi_tend
    exact Filter.tendsto_atTop_mono hpsi_le hdiv_tend

/-- Invertible-congruence Möbius blow-up on `U_A`: if `T` is invertible and `(X_k) ⊂ U_A`
converges to `X ∉ U_A`, then `‖mobiusMat T A (X_k)‖ → ∞`. -/
theorem tendsto_norm_mobiusMat_atTop_of_domainU {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : IsUnit T) (A : SymmetricMatrix n)
    {Xseq : ℕ → SymmetricMatrix n} {X : SymmetricMatrix n}
    (hU : ∀ k : ℕ, Xseq k ∈ domainU A) (hX : X ∉ domainU A)
    (htend : Filter.Tendsto Xseq Filter.atTop (nhds X)) :
    Filter.Tendsto (fun k ↦ ‖mobiusMat T A (Xseq k)‖) Filter.atTop Filter.atTop := by
  have hW : ∀ k : ℕ, Xseq k ∈ domainW A := fun k ↦ domainU_subset_domainW A (hU k)
  have hXW : X ∉ domainW A := fun hmem ↦
    hX (mem_domainU_of_mem_domainW_of_tendsto A hU hmem htend)
  exact tendsto_norm_mobiusMat_atTop_of_domainW hT A hW hXW htend

end CorollaryKdjeno

end Papers.arxiv_2606_20126
