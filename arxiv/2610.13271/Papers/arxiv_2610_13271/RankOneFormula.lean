module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenwen Zhang, Qi Liu, "On Surjective
   Max-Phase Isometries of Schatten p-Classes (0<p<1)", arXiv:2610.13271v1,
   https://arxiv.org/abs/2610.13271v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13271.RankOneProfiles

import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.BlockSum
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.FiniteDiagonal
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Isometry
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Modulus

/-!
# Symmetrized Rank-One Spectral Formula and Profile Inversion

This module proves the exact rank-one Schatten $p$-power formula
`tsum_singularValue_rankOne_sub_rpow`, the symmetrized rank-one max-phase formula
`max_tsum_singularValue_rankOne_rpow`, and recovery of `rankOneD` and `‖rankOneZ‖` from the
unit-circle profile `eq_and_norm_eq_of_rankOneProfilePhi_eq` (Lemma 2.6) in Lean with standard
axioms.
-/

public section

noncomputable section

open Filter Set Topology InnerProductSpace
open scoped ComplexOrder MatrixOrder InnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2610_13271
/-! ### Section 1c: Rank-One Spectral Formula on Hilbert Space (Lemma 2.6) -/

section RankOneFormula

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- On a 2-dimensional source space `U`, the two squared singular values of `A : U →ₗ[ℂ] V` satisfy
`σ₀² + σ₁² = Tr(A† A)` and `σ₀² * σ₁² = det(A† A)`, matching `(s ± √(s² - 4D)) / 2`. -/
private lemma singularValues_two_dim_gram_roots {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (hdim : Module.finrank ℂ U = 2)
    (A : U →ₗ[ℂ] V) {s D : ℝ}
    (htr : (LinearMap.adjoint A ∘ₗ A).trace ℂ U = (s : ℂ))
    (hdet : (LinearMap.adjoint A ∘ₗ A).det = (D : ℂ)) :
    A.singularValues 0 ^ 2 = (s + √(s ^ 2 - 4 * D)) / 2 ∧
      A.singularValues 1 ^ 2 = (s - √(s ^ 2 - 4 * D)) / 2 := by
  have hsymm := A.isSymmetric_adjoint_comp_self
  set r₀ := A.singularValues 0 ^ 2
  set r₁ := A.singularValues 1 ^ 2
  have hr₀_eq : r₀ = hsymm.eigenvalues hdim 0 :=
    A.sq_singularValues_of_lt hdim (by omega)
  have hr₁_eq : r₁ = hsymm.eigenvalues hdim 1 :=
    A.sq_singularValues_of_lt hdim (by omega)
  have hge : r₁ ≤ r₀ := by
    rw [hr₀_eq, hr₁_eq]
    exact hsymm.eigenvalues_antitone hdim (Fin.zero_le 1)
  let b := hsymm.eigenvectorBasis hdim
  have hb_apply (i : Fin 2) :
      (LinearMap.adjoint A ∘ₗ A) (b i) = (hsymm.eigenvalues hdim i : ℂ) • b i :=
    hsymm.apply_eigenvectorBasis hdim i
  have hsum_c : ((r₀ + r₁ : ℝ) : ℂ) = (s : ℂ) := by
    rw [← htr, LinearMap.trace_eq_sum_inner _ b, Fin.sum_univ_two,
      hb_apply 0, hb_apply 1, inner_smul_right, inner_smul_right,
      b.inner_eq_one 0, b.inner_eq_one 1, mul_one, mul_one, hr₀_eq, hr₁_eq]
    push_cast; rfl
  have hsum : r₀ + r₁ = s := Complex.ofReal_injective hsum_c
  have hmat_diag :
      LinearMap.toMatrix b.toBasis b.toBasis (LinearMap.adjoint A ∘ₗ A) =
        Matrix.diagonal fun i : Fin 2 ↦ (hsymm.eigenvalues hdim i : ℂ) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    simp only [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
      b.repr_apply_apply, hb_apply j, inner_smul_right, b.inner_eq_ite, Matrix.diagonal_apply]
    split_ifs with hij
    · subst hij; simp
    · simp
  have hprod_c : ((r₀ * r₁ : ℝ) : ℂ) = (D : ℂ) := by
    rw [← hdet, ← LinearMap.det_toMatrix b.toBasis, hmat_diag, Matrix.det_diagonal,
      Fin.prod_univ_two, hr₀_eq, hr₁_eq]
    push_cast; rfl
  have hprod : r₀ * r₁ = D := Complex.ofReal_injective hprod_c
  have hdiff_sq : (r₀ - r₁) ^ 2 = s ^ 2 - 4 * D := by
    rw [← hsum, ← hprod]; ring
  have hdiff_nn : 0 ≤ r₀ - r₁ := sub_nonneg.mpr hge
  have hdiff : r₀ - r₁ = √(s ^ 2 - 4 * D) := by
    rw [← hdiff_sq, Real.sqrt_sq hdiff_nn]
  exact ⟨by linarith, by linarith⟩

/-- Exact rank-one Schatten `p`-power formula: for unit vectors `ξ, η, ζ, θ ∈ H`,
`e = ξ ⊗ η`, `v = ζ ⊗ θ`, `p > 0`, and `λ ∈ ℂ` with `‖λ‖ = 1`,
`∑' n, ((λ • e - v).singularValue n : ℝ) ^ p = Φ_{p, D(e, v)}(2 - 2 * Re(λ * conj(z(e, v))))`. -/
theorem tsum_singularValue_rankOne_sub_rpow {ξ η ζ θ : H}
    (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) (hζ : ‖ζ‖ = 1) (hθ : ‖θ‖ = 1)
    {p : ℝ} (hp : 0 < p) {lam : ℂ} (hlam : ‖lam‖ = 1) :
    (∑' n : ℕ, ((lam • rankOne ℂ ξ η - rankOne ℂ ζ θ).singularValue n : ℝ) ^ p) =
      rankOneProfilePhi p (rankOneD (rankOne ℂ ξ η) (rankOne ℂ ζ θ))
        (2 - 2 * (lam * star (rankOneZ (rankOne ℂ ξ η) (rankOne ℂ ζ θ))).re) := by
  set e := rankOne ℂ ξ η
  set v := rankOne ℂ ζ θ
  set T := lam • e - v
  set s := 2 - 2 * (lam * star (rankOneZ e v)).re
  set D := rankOneD e v
  by_cases hdim1 : Subsingleton (Submodule.span ℂ ({η, θ} : Set H))ᗮ ∧
      Module.finrank ℂ (Submodule.span ℂ ({η, θ} : Set H)) ≤ 1
  · have hη_ne : η ≠ 0 := norm_ne_zero_iff.mp (hη.symm ▸ one_ne_zero)
    set K := Submodule.span ℂ ({η, θ} : Set H)
    have : FiniteDimensional ℂ K := FiniteDimensional.span_of_finite ℂ (by simp)
    have : Subsingleton Kᗮ := hdim1.1
    have hK_orth : Kᗮ = ⊥ := Submodule.eq_bot_of_subsingleton
    have hK_top : K = ⊤ := by
      have hc : K.topologicalClosure = ⊤ := (Submodule.topologicalClosure_eq_top_iff).mpr hK_orth
      have hcl : K.topologicalClosure = K :=
        K.isClosed_of_finiteDimensional.submodule_topologicalClosure_eq
      exact hcl.symm.trans hc
    have : FiniteDimensional ℂ H :=
      Module.Finite.equiv (LinearEquiv.ofTop K hK_top)
    have hfinH : Module.finrank ℂ H = 1 := by
      have hle : Module.finrank ℂ H ≤ 1 := by
        rw [← LinearEquiv.finrank_eq (LinearEquiv.ofTop K hK_top)]
        exact hdim1.2
      have : Nontrivial H := ⟨⟨η, 0, hη_ne⟩⟩
      have hpos : 0 < Module.finrank ℂ H := Module.finrank_pos
      omega
    have hspanξ : (ℂ ∙ ξ) = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        ((finrank_span_singleton (norm_ne_zero_iff.mp (hξ.symm ▸ one_ne_zero))).trans hfinH.symm)
    obtain ⟨cζ, hcζ⟩ := Submodule.mem_span_singleton.mp
      (hspanξ.symm ▸ Submodule.mem_top : ζ ∈ ℂ ∙ ξ)
    obtain ⟨cη, hcη⟩ := Submodule.mem_span_singleton.mp
      (hspanξ.symm ▸ Submodule.mem_top : η ∈ ℂ ∙ ξ)
    obtain ⟨cθ, hcθ⟩ := Submodule.mem_span_singleton.mp
      (hspanξ.symm ▸ Submodule.mem_top : θ ∈ ℂ ∙ ξ)
    have hcζ_n : ‖cζ‖ = 1 := by
      have h1 := congrArg norm hcζ
      rw [norm_smul, hξ, mul_one, hζ] at h1
      exact h1
    have hcη_n : ‖cη‖ = 1 := by
      have h1 := congrArg norm hcη
      rw [norm_smul, hξ, mul_one, hη] at h1
      exact h1
    have hcθ_n : ‖cθ‖ = 1 := by
      have h1 := congrArg norm hcθ
      rw [norm_smul, hξ, mul_one, hθ] at h1
      exact h1
    have hD_zero : D = 0 := by
      change rankOneD (rankOne ℂ ξ η) (rankOne ℂ ζ θ) = 0
      rw [rankOneD_rankOne hξ hη hζ hθ, ← hcζ, inner_smul_right, inner_self_eq_norm_sq_to_K,
        hξ, norm_mul, hcζ_n]
      simp
    have hT_eq : T = (lam * star cη - cζ * star cθ) • rankOne ℂ ξ ξ := by
      ext x
      simp only [T, e, v, sub_apply, smul_apply, rankOne_apply,
        ← hcζ, ← hcη, ← hcθ, inner_smul_left, smul_smul, ← sub_smul, Complex.star_def]
      congr 1
      ring
    have hz_eq : rankOneZ e v = cζ * star cθ * cη := by
      change rankOneZ (rankOne ℂ ξ η) (rankOne ℂ ζ θ) = _
      rw [rankOneZ_rankOne, ← hcζ, ← hcη, ← hcθ, inner_smul_right, inner_smul_left,
        inner_smul_right, inner_self_eq_norm_sq_to_K, hξ]
      push_cast
      simp only [Complex.star_def]
      ring
    set α : ℂ := lam * star cη - cζ * star cθ
    have hα_sq : ‖α‖ ^ 2 = s := by
      have h1 : ‖lam * star cη‖ = 1 := by simp [hlam, hcη_n]
      have h2 : ‖cζ * star cθ‖ = 1 := by simp [hcζ_n, hcθ_n]
      have hsub := norm_sub_sq (𝕜 := ℂ) (lam * star cη) (cζ * star cθ)
      rw [h1, h2] at hsub
      have hre_eq :
          RCLike.re ⟪lam * star cη, cζ * star cθ⟫_ℂ = (lam * star (rankOneZ e v)).re := by
        rw [hz_eq]
        have hid : ⟪lam * star cη, cζ * star cθ⟫_ℂ = star (lam * star (cζ * star cθ * cη)) := by
          simp only [RCLike.inner_apply, Complex.star_def, map_mul, RingHomCompTriple.comp_apply,
            RingHom.id_apply]
          ring
        rw [hid, RCLike.re_to_complex, Complex.star_def, Complex.conj_re]
      linarith
    have hs_nn : 0 ≤ s := by rw [← hα_sq]; positivity
    have hval0 : (T.singularValue 0 : ℝ) = ‖α‖ := by
      rw [ContinuousLinearMap.singularValue_zero, coe_nnNorm, hT_eq, norm_smul, norm_rankOne, hξ,
        mul_one, mul_one]
    have hval_ge (n : ℕ) (hn : 1 ≤ n) : T.singularValue n = 0 := by
      apply ContinuousLinearMap.singularValue_eq_zero_of_rank_domain_le
      rw [← Module.finrank_eq_rank, hfinH]
      exact_mod_cast hn
    have htsum : (∑' n : ℕ, (T.singularValue n : ℝ) ^ p) = ‖α‖ ^ p := by
      rw [tsum_eq_single 0]
      · rw [hval0]
      · intro n hn
        rw [hval_ge n (Nat.one_le_iff_ne_zero.mpr hn), NNReal.coe_zero, Real.zero_rpow hp.ne']
    rw [htsum, hD_zero, rankOneProfilePhi_def]
    have hsqrt_s : √(s ^ 2 - 4 * 0) = s := by simp [Real.sqrt_sq hs_nn]
    rw [hsqrt_s, sub_self, zero_div, Real.zero_rpow (half_pos hp).ne', add_zero,
      show (s + s) / 2 = s by ring, ← hα_sq, ← Real.rpow_natCast ‖α‖ 2,
      ← Real.rpow_mul (norm_nonneg α)]
    congr 1; push_cast; ring
  · classical
    have hexists_U : ∃ U : Submodule ℂ H, Module.finrank ℂ U = 2 ∧ η ∈ U ∧ θ ∈ U := by
      set K := Submodule.span ℂ ({η, θ} : Set H)
      have : FiniteDimensional ℂ K := FiniteDimensional.span_of_finite ℂ (by simp)
      have hK_le : Module.finrank ℂ K ≤ 2 := by
        have hK_eq : K = Submodule.span ℂ (({η, θ} : Finset H) : Set H) := by simp [K]
        rw [hK_eq]
        exact (finrank_span_finset_le_card ({η, θ} : Finset H)).trans Finset.card_le_two
      have hη_ne : η ≠ 0 := norm_ne_zero_iff.mp (hη.symm ▸ one_ne_zero)
      have hK_pos : 1 ≤ Module.finrank ℂ K := by
        have hsub : (ℂ ∙ η) ≤ K := Submodule.span_mono (by simp)
        calc 1 = Module.finrank ℂ (ℂ ∙ η) := (finrank_span_singleton hη_ne).symm
          _ ≤ Module.finrank ℂ K := Submodule.finrank_mono hsub
      rcases eq_or_lt_of_le hK_le with hK2 | hK1
      · exact ⟨K, hK2, Submodule.subset_span (by simp), Submodule.subset_span (by simp)⟩
      · have hK_eq1 : Module.finrank ℂ K = 1 := by omega
        have hnot_sub : ¬Subsingleton Kᗮ := fun hsub ↦ hdim1 ⟨hsub, hK_eq1.le⟩
        rw [not_subsingleton_iff_nontrivial] at hnot_sub
        obtain ⟨w, hw0⟩ := exists_ne (0 : Kᗮ)
        have hw_ne : (w : H) ≠ 0 := fun h ↦ hw0 (Subtype.ext h)
        set U := K ⊔ (ℂ ∙ (w : H))
        have hdisj : Disjoint K (ℂ ∙ (w : H)) := by
          refine Submodule.disjoint_def.mpr fun x hxK hxw ↦ ?_
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxw
          have hmem : c • (w : H) ∈ K ⊓ Kᗮ := ⟨hxK, Submodule.smul_mem Kᗮ c w.2⟩
          rwa [K.inf_orthogonal_eq_bot, Submodule.mem_bot] at hmem
        have hU_dim : Module.finrank ℂ U = 2 := by
          have hadd := Submodule.finrank_sup_add_finrank_inf_eq K (ℂ ∙ (w : H))
          rw [hdisj.eq_bot, finrank_bot, add_zero, hK_eq1, finrank_span_singleton hw_ne] at hadd
          exact hadd
        exact ⟨U, hU_dim, Submodule.mem_sup_left (Submodule.subset_span (by simp)),
          Submodule.mem_sup_left (Submodule.subset_span (by simp))⟩
    obtain ⟨U, hU_dim, hηU, hθU⟩ := hexists_U
    have : FiniteDimensional ℂ U :=
      Module.finite_of_finrank_pos (by omega : 0 < Module.finrank ℂ U)
    set V_out := Submodule.span ℂ ({ξ, ζ} : Set H)
    have : FiniteDimensional ℂ V_out := FiniteDimensional.span_of_finite ℂ (by simp)
    have hT_orth (x : H) (hx : x ∈ Uᗮ) : T x = 0 := by
      have h1 : ⟪η, x⟫_ℂ = 0 := (Submodule.mem_orthogonal U x).mp hx η hηU
      have h2 : ⟪θ, x⟫_ℂ = 0 := (Submodule.mem_orthogonal U x).mp hx θ hθU
      simp [T, e, v, h1, h2]
    have hT_mem (x : H) : T x ∈ V_out := by
      simp only [T, e, v, sub_apply, smul_apply, rankOne_apply]
      exact V_out.sub_mem
        (V_out.smul_mem _ (V_out.smul_mem _ (Submodule.subset_span (by simp))))
        (V_out.smul_mem _ (Submodule.subset_span (by simp)))
    let A_clm : U →L[ℂ] V_out := V_out.orthogonalProjectionOnto ∘L T ∘L U.subtypeL
    have hT_fac : T = V_out.subtypeL ∘L A_clm ∘L U.orthogonalProjectionOnto := by
      ext x
      have hx_decomp : x = U.starProjection x + Uᗮ.starProjection x := by
        simp [Submodule.starProjection_orthogonal_val]
      have h1 : T x = T (U.starProjection x) := by
        conv_lhs => rw [hx_decomp]
        rw [map_add, hT_orth _ (Submodule.starProjection_apply_mem Uᗮ x), add_zero]
      have h2 : V_out.starProjection (T (U.starProjection x)) = T (U.starProjection x) :=
        Submodule.starProjection_eq_self_iff.mpr (hT_mem _)
      change T x = V_out.starProjection (T (U.starProjection x))
      rw [h2, h1]
    have hsing_eq (n : ℕ) : T.singularValue n = A_clm.singularValue n := by
      apply le_antisymm
      · rw [hT_fac]
        calc (V_out.subtypeL ∘L A_clm ∘L U.orthogonalProjectionOnto).singularValue n
            ≤ ‖V_out.subtypeL‖₊ * A_clm.singularValue n * ‖U.orthogonalProjectionOnto‖₊ :=
              ContinuousLinearMap.singularValue_comp_comp_le _ _ _ n
          _ ≤ 1 * A_clm.singularValue n * 1 := by
              gcongr
              · exact V_out.norm_subtypeL_le
              · exact U.orthogonalProjectionOnto_norm_le
          _ = A_clm.singularValue n := by simp
      · calc A_clm.singularValue n
            ≤ ‖V_out.orthogonalProjectionOnto‖₊ * T.singularValue n * ‖U.subtypeL‖₊ :=
              ContinuousLinearMap.singularValue_comp_comp_le _ _ _ n
          _ ≤ 1 * T.singularValue n * 1 := by
              gcongr
              · exact V_out.orthogonalProjectionOnto_norm_le
              · exact U.norm_subtypeL_le
          _ = T.singularValue n := by simp
    set A_lin : U →ₗ[ℂ] V_out := A_clm.toLinearMap
    have hA_apply (u : U) : (A_lin u : H) = T u := by
      change (V_out.starProjection (T u) : H) = T u
      exact Submodule.starProjection_eq_self_iff.mpr (hT_mem u)
    have hGram_inner (u₁ u₂ : U) :
        ⟪u₁, (LinearMap.adjoint A_lin ∘ₗ A_lin) u₂⟫_ℂ = ⟪T u₁, T u₂⟫_ℂ := by
      rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, Submodule.coe_inner,
        hA_apply, hA_apply]
    let ηU : U := ⟨η, hηU⟩
    let θU : U := ⟨θ, hθU⟩
    have hηU_norm : ‖ηU‖ = 1 := hη
    have hηU_ne : ηU ≠ 0 := norm_ne_zero_iff.mp (hηU_norm.symm ▸ one_ne_zero)
    have : Fact (Module.finrank ℂ U = 1 + 1) := ⟨hU_dim⟩
    let b_orth : OrthonormalBasis (Fin 1) ℂ (ℂ ∙ ηU)ᗮ :=
      OrthonormalBasis.fromOrthogonalSpanSingleton 1 hηU_ne
    let wU : U := (b_orth 0 : U)
    have hwU_norm : ‖wU‖ = 1 := by
      change ‖(b_orth 0 : U)‖ = 1
      rw [Submodule.norm_coe, b_orth.norm_eq_one 0]
    have hηw_orth : ⟪ηU, wU⟫_ℂ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b_orth 0).2
    have hwη_orth : ⟪wU, ηU⟫_ℂ = 0 := by
      rw [← inner_conj_symm, hηw_orth, map_zero]
    have hbU_on : Orthonormal ℂ ![ηU, wU] := by
      rw [orthonormal_iff_ite]
      intro i j
      fin_cases i <;> fin_cases j
      · simp [hηU_norm]
      · simpa using hηw_orth
      · simpa using hwη_orth
      · simp [hwU_norm]
    let bU : OrthonormalBasis (Fin 2) ℂ U :=
      (basisOfLinearIndependentOfCardEqFinrank hbU_on.linearIndependent
        (by simp [hU_dim])).toOrthonormalBasis
        (by simpa [coe_basisOfLinearIndependentOfCardEqFinrank] using hbU_on)
    have hbU0 : bU 0 = ηU := by simp [bU]
    have hbU1 : bU 1 = wU := by simp [bU]
    have hθ_pyth : ‖⟪η, θ⟫_ℂ‖ ^ 2 + ‖⟪(wU : H), θ⟫_ℂ‖ ^ 2 = 1 := by
      have h := bU.sum_sq_norm_inner_right θU
      rw [Fin.sum_univ_two, hbU0, hbU1] at h
      simpa [θU, hθ] using h
    have hT_b0 : T (bU 0) = lam • ξ - ⟪θ, η⟫_ℂ • ζ := by
      rw [hbU0]
      simp [T, e, v, ηU, hη]
    have hT_b1 : T (bU 1) = -(⟪θ, (wU : H)⟫_ℂ • ζ) := by
      rw [hbU1]
      have hηw0 : ⟪η, (wU : H)⟫_ℂ = 0 := hηw_orth
      simp [T, e, v, hηw0]
    set G := LinearMap.adjoint A_lin ∘ₗ A_lin
    have hG_entry (i j : Fin 2) :
        LinearMap.toMatrix bU.toBasis bU.toBasis G i j = ⟪T (bU i), T (bU j)⟫_ℂ := by
      rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        bU.repr_apply_apply, OrthonormalBasis.coe_toBasis, hGram_inner]
    have hlam_mul : star lam * lam = 1 := by
      rw [Complex.star_def, Complex.conj_mul', hlam, Complex.ofReal_one, one_pow]
    have hz : rankOneZ e v = ⟪ξ, ζ⟫_ℂ * ⟪θ, η⟫_ℂ := rankOneZ_rankOne ξ η ζ θ
    have hG00 : ⟪T (bU 0), T (bU 0)⟫_ℂ =
        ((1 + ‖⟪η, θ⟫_ℂ‖ ^ 2 - 2 * (lam * star (rankOneZ e v)).re : ℝ) : ℂ) := by
      rw [hT_b0, inner_sub_left, inner_sub_right, inner_sub_right,
        inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
        norm_smul, hlam, one_mul, hξ, norm_smul, hζ, mul_one, norm_inner_symm θ η]
      rw [inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
      have h3 : starRingEnd ℂ lam * (⟪θ, η⟫_ℂ * ⟪ξ, ζ⟫_ℂ) +
          starRingEnd ℂ ⟪θ, η⟫_ℂ * (lam * ⟪ζ, ξ⟫_ℂ) =
            ((2 * (lam * star (rankOneZ e v)).re : ℝ) : ℂ) := by
        rw [hz]
        set w : ℂ := lam * star (⟪ξ, ζ⟫_ℂ * ⟪θ, η⟫_ℂ)
        have hterm1 : starRingEnd ℂ lam * (⟪θ, η⟫_ℂ * ⟪ξ, ζ⟫_ℂ) = star w := by
          simp only [w, Complex.star_def, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
          ring
        have hterm2 : starRingEnd ℂ ⟪θ, η⟫_ℂ * (lam * ⟪ζ, ξ⟫_ℂ) = w := by
          have hconj : ⟪ζ, ξ⟫_ℂ = starRingEnd ℂ ⟪ξ, ζ⟫_ℂ := (inner_conj_symm ζ ξ).symm
          rw [hconj]
          simp only [w, Complex.star_def, map_mul]
          ring
        rw [hterm1, hterm2]
        apply Complex.ext
        · simp; ring
        · simp
      push_cast at h3 ⊢
      linear_combination -h3
    have hG11 : ⟪T (bU 1), T (bU 1)⟫_ℂ = ((‖⟪(wU : H), θ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [hT_b1, inner_neg_left, inner_neg_right, neg_neg, inner_smul_left, inner_smul_right,
        inner_self_eq_norm_sq_to_K, hζ]
      push_cast
      rw [one_pow, mul_one, Complex.conj_mul', norm_inner_symm]
    have hG01 : ⟪T (bU 0), T (bU 1)⟫_ℂ =
        -⟪θ, (wU : H)⟫_ℂ * (starRingEnd ℂ lam * ⟪ξ, ζ⟫_ℂ - starRingEnd ℂ ⟪θ, η⟫_ℂ) := by
      rw [hT_b0, hT_b1, inner_sub_left, inner_neg_right, inner_neg_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_self_eq_norm_sq_to_K, hζ]
      push_cast
      ring
    have hG10 : ⟪T (bU 1), T (bU 0)⟫_ℂ = star ⟪T (bU 0), T (bU 1)⟫_ℂ := by
      rw [Complex.star_def, inner_conj_symm]
    have htrG : G.trace ℂ U = (s : ℂ) := by
      rw [LinearMap.trace_eq_matrix_trace ℂ bU.toBasis, Matrix.trace_fin_two,
        hG_entry 0 0, hG_entry 1 1, hG00, hG11, ← Complex.ofReal_add]
      refine congrArg Complex.ofReal ?_
      simp only [s]; linarith [hθ_pyth]
    have hdetG : G.det = (D : ℂ) := by
      rw [← LinearMap.det_toMatrix bU.toBasis, Matrix.det_fin_two,
        hG_entry 0 0, hG_entry 0 1, hG_entry 1 0, hG_entry 1 1, hG10, hG00, hG11]
      have h01_direct :
          ⟪T (bU 0), T (bU 1)⟫_ℂ * star ⟪T (bU 0), T (bU 1)⟫_ℂ =
            ((‖⟪(wU : H), θ⟫_ℂ‖ ^ 2 *
              (‖⟪ξ, ζ⟫_ℂ‖ ^ 2 + ‖⟪η, θ⟫_ℂ‖ ^ 2 -
                2 * (lam * star (rankOneZ e v)).re) : ℝ) : ℂ) := by
        rw [mul_comm _ (star _), Complex.star_def, Complex.conj_mul']
        norm_cast
        rw [hG01, norm_mul, norm_neg, norm_inner_symm, mul_pow]
        congr 1
        set u₁ : ℂ := starRingEnd ℂ lam * ⟪ξ, ζ⟫_ℂ
        set u₂ : ℂ := starRingEnd ℂ ⟪θ, η⟫_ℂ
        have hu1_sq : ‖u₁‖ ^ 2 = ‖⟪ξ, ζ⟫_ℂ‖ ^ 2 := by simp [u₁, hlam]
        have hu2_sq : ‖u₂‖ ^ 2 = ‖⟪η, θ⟫_ℂ‖ ^ 2 := by
          change ‖starRingEnd ℂ ⟪θ, η⟫_ℂ‖ ^ 2 = ‖⟪η, θ⟫_ℂ‖ ^ 2
          rw [RingHomIsometric.norm_map, norm_inner_symm]
        have hdiff_u := norm_sub_sq (𝕜 := ℂ) u₁ u₂
        have hre_u : RCLike.re ⟪u₁, u₂⟫_ℂ = (lam * star (rankOneZ e v)).re := by
          rw [hz]
          have hid : ⟪u₁, u₂⟫_ℂ = lam * star (⟪ξ, ζ⟫_ℂ * ⟪θ, η⟫_ℂ) := by
            simp only [u₁, u₂, RCLike.inner_apply, Complex.star_def, map_mul,
              RingHomCompTriple.comp_apply, RingHom.id_apply]
            ring
          rw [hid, RCLike.re_to_complex]
        rw [hdiff_u, hu1_sq, hu2_sq, hre_u]
        simp only [Complex.star_def]
        ring
      rw [h01_direct]
      have hD_val : D = (1 - ‖⟪ξ, ζ⟫_ℂ‖ ^ 2) * (1 - ‖⟪η, θ⟫_ℂ‖ ^ 2) :=
        rankOneD_rankOne hξ hη hζ hθ
      have hw_sq : ‖⟪(wU : H), θ⟫_ℂ‖ ^ 2 = 1 - ‖⟪η, θ⟫_ℂ‖ ^ 2 := by linarith [hθ_pyth]
      push_cast [hD_val, hw_sq]
      ring
    obtain ⟨hroot0, hroot1⟩ := singularValues_two_dim_gram_roots hU_dim A_lin htrG hdetG
    have hσ0 : (T.singularValue 0 : ℝ) ^ p = ((s + √(s ^ 2 - 4 * D)) / 2) ^ (p / 2) := by
      have hval : (T.singularValue 0 : ℝ) = A_lin.singularValues 0 := by
        rw [hsing_eq 0, ContinuousLinearMap.singularValue_eq_linearMap_singularValues]
      rw [hval, ← hroot0, ← Real.rpow_natCast (A_lin.singularValues 0) 2,
        ← Real.rpow_mul (A_lin.singularValues_nonneg 0)]
      congr 1; push_cast; ring
    have hσ1 : (T.singularValue 1 : ℝ) ^ p = ((s - √(s ^ 2 - 4 * D)) / 2) ^ (p / 2) := by
      have hval : (T.singularValue 1 : ℝ) = A_lin.singularValues 1 := by
        rw [hsing_eq 1, ContinuousLinearMap.singularValue_eq_linearMap_singularValues]
      rw [hval, ← hroot1, ← Real.rpow_natCast (A_lin.singularValues 1) 2,
        ← Real.rpow_mul (A_lin.singularValues_nonneg 1)]
      congr 1; push_cast; ring
    have hσ_tail (n : ℕ) (hn : 2 ≤ n) : T.singularValue n = 0 := by
      rw [hsing_eq n]
      apply ContinuousLinearMap.singularValue_eq_zero_of_rank_domain_le
      rw [← Module.finrank_eq_rank, hU_dim]
      exact_mod_cast hn
    have htsum :
        (∑' n : ℕ, (T.singularValue n : ℝ) ^ p) =
          (T.singularValue 0 : ℝ) ^ p + (T.singularValue 1 : ℝ) ^ p := by
      rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
      · simp
      · intro n hn
        have hn2 : 2 ≤ n := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
          omega
        rw [hσ_tail n hn2, NNReal.coe_zero, Real.zero_rpow hp.ne']
    rw [htsum, hσ0, hσ1, rankOneProfilePhi_def]

/-- Symmetrized rank-one max-phase formula: for unit vectors `ξ, η, ζ, θ ∈ H`,
`e = ξ ⊗ η`, `v = ζ ⊗ θ`, `p > 0`, and `λ ∈ ℂ` with `‖λ‖ = 1`,
`max (∑' n, ((λ • e + v).singularValue n : ℝ) ^ p) (∑' n, ((λ • e - v).singularValue n : ℝ) ^ p)`
equals `rankOneProfilePhi p (rankOneD e v) (2 + 2 * |(λ * star (rankOneZ e v)).re|)`. -/
theorem max_tsum_singularValue_rankOne_rpow {ξ η ζ θ : H}
    (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) (hζ : ‖ζ‖ = 1) (hθ : ‖θ‖ = 1)
    {p : ℝ} (hp : 0 < p) {lam : ℂ} (hlam : ‖lam‖ = 1) :
    max (∑' n : ℕ, ((lam • rankOne ℂ ξ η + rankOne ℂ ζ θ).singularValue n : ℝ) ^ p)
        (∑' n : ℕ, ((lam • rankOne ℂ ξ η - rankOne ℂ ζ θ).singularValue n : ℝ) ^ p) =
      rankOneProfilePhi p (rankOneD (rankOne ℂ ξ η) (rankOne ℂ ζ θ))
        (2 + 2 * |(lam * star (rankOneZ (rankOne ℂ ξ η) (rankOne ℂ ζ θ))).re|) := by
  have hsub := tsum_singularValue_rankOne_sub_rpow hξ hη hζ hθ hp hlam
  have hadd_op :
      lam • rankOne ℂ ξ η + rankOne ℂ ζ θ = lam • rankOne ℂ ξ η - rankOne ℂ (-ζ) θ := by
    ext x; simp [sub_eq_add_neg]
  have hnegζ : ‖-ζ‖ = 1 := by simp [hζ]
  have hadd := tsum_singularValue_rankOne_sub_rpow hξ hη hnegζ hθ hp hlam
  have hD_neg :
      rankOneD (rankOne ℂ ξ η) (rankOne ℂ (-ζ) θ) =
        rankOneD (rankOne ℂ ξ η) (rankOne ℂ ζ θ) := by
    rw [rankOneD_rankOne hξ hη hnegζ hθ, rankOneD_rankOne hξ hη hζ hθ, inner_neg_right, norm_neg]
  have hz_neg :
      rankOneZ (rankOne ℂ ξ η) (rankOne ℂ (-ζ) θ) =
        -rankOneZ (rankOne ℂ ξ η) (rankOne ℂ ζ θ) := by
    rw [rankOneZ_rankOne, rankOneZ_rankOne, inner_neg_right, neg_mul]
  rw [hadd_op, hadd, hsub, hD_neg, hz_neg, star_neg, mul_neg, Complex.neg_re]
  set D := rankOneD (rankOne ℂ ξ η) (rankOne ℂ ζ θ)
  set r := (lam * star (rankOneZ (rankOne ℂ ξ η) (rankOne ℂ ζ θ))).re
  have hD_nn : 0 ≤ D := (rankOneD_mem_Icc hξ hη hζ hθ).1
  have hbound : 2 * √D ≤ 2 - 2 * |r| := two_mul_sqrt_rankOneD_le hξ hη hζ hθ hlam
  have hmono := (strictMonoOn_rankOneProfilePhi_right hp hD_nn).monotoneOn
  have hm1 : 2 - 2 * |r| ∈ Set.Ici (2 * √D) := Set.mem_Ici.mpr hbound
  have hm2 : 2 + 2 * |r| ∈ Set.Ici (2 * √D) :=
    Set.mem_Ici.mpr (by linarith [hbound, abs_nonneg r])
  have hle_phi : rankOneProfilePhi p D (2 - 2 * |r|) ≤ rankOneProfilePhi p D (2 + 2 * |r|) :=
    hmono hm1 hm2 (by linarith [abs_nonneg r])
  rcases le_total 0 r with hr | hr
  · have habs : |r| = r := abs_of_nonneg hr
    have hs1 : 2 - 2 * (-r) = 2 + 2 * |r| := by rw [habs]; ring
    have hs2 : 2 - 2 * r = 2 - 2 * |r| := by rw [habs]
    rw [hs1, hs2, max_eq_left hle_phi]
  · have habs : |r| = -r := abs_of_nonpos hr
    have hs1 : 2 - 2 * (-r) = 2 - 2 * |r| := by rw [habs]
    have hs2 : 2 - 2 * r = 2 + 2 * |r| := by rw [habs]; ring
    rw [hs1, hs2, max_eq_right hle_phi]

/-- Recovery of `D` and `|z|` from the unit-circle profile: if `p > 0`, `p ≠ 2`,
`D₁, D₂ ∈ [0, 1]`, `2 * √D₁ ≤ 2 - 2 * ‖z₁‖`, `2 * √D₂ ≤ 2 - 2 * ‖z₂‖`, and
`Φ_{p, D₁}(2 + 2 * |(λ * star z₁).re|) = Φ_{p, D₂}(2 + 2 * |(λ * star z₂).re|)` for all unit
scalars `λ ∈ ℂ`, then `D₁ = D₂` and `‖z₁‖ = ‖z₂‖`. -/
theorem eq_and_norm_eq_of_rankOneProfilePhi_eq {p D₁ D₂ : ℝ} {z₁ z₂ : ℂ}
    (hp : 0 < p) (hp2 : p ≠ 2)
    (hD₁ : D₁ ∈ Set.Icc 0 1) (hD₂ : D₂ ∈ Set.Icc 0 1)
    (hb₁ : 2 * √D₁ ≤ 2 - 2 * ‖z₁‖) (hb₂ : 2 * √D₂ ≤ 2 - 2 * ‖z₂‖)
    (heq : ∀ lam : ℂ, ‖lam‖ = 1 →
      rankOneProfilePhi p D₁ (2 + 2 * |(lam * star z₁).re|) =
        rankOneProfilePhi p D₂ (2 + 2 * |(lam * star z₂).re|)) :
    D₁ = D₂ ∧ ‖z₁‖ = ‖z₂‖ := by
  have hex_min (z : ℂ) : ∃ lam : ℂ, ‖lam‖ = 1 ∧ (lam * star z).re = 0 := by
    rcases eq_or_ne z 0 with rfl | hz
    · exact ⟨1, norm_one, by simp⟩
    · refine ⟨Complex.I * (z / ‖z‖), ?_, ?_⟩
      · rw [norm_mul, Complex.norm_I, one_mul, norm_div, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hz)]
      · have hprod : Complex.I * (z / ‖z‖) * star z = ((‖z‖ : ℝ) : ℂ) * Complex.I := by
          rw [mul_assoc, div_mul_eq_mul_div, Complex.star_def, mul_comm z, Complex.conj_mul']
          have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
          field_simp [hn]
        rw [hprod]
        simp
  have hex_max (z : ℂ) : ∃ lam : ℂ, ‖lam‖ = 1 ∧ |(lam * star z).re| = ‖z‖ := by
    rcases eq_or_ne z 0 with rfl | hz
    · exact ⟨1, norm_one, by simp⟩
    · refine ⟨z / ‖z‖, ?_, ?_⟩
      · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr hz)]
      · have hprod : z / ‖z‖ * star z = ((‖z‖ : ℝ) : ℂ) := by
          rw [div_mul_eq_mul_div, Complex.star_def, mul_comm z, Complex.conj_mul']
          have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
          field_simp [hn]
        rw [hprod, Complex.ofReal_re, abs_norm]
  obtain ⟨lam₁, hlam₁, hmin₁⟩ := hex_min z₁
  obtain ⟨lam₂, hlam₂, hmin₂⟩ := hex_min z₂
  have hle12 : rankOneProfilePhi p D₂ 2 ≤ rankOneProfilePhi p D₁ 2 := by
    have h := heq lam₁ hlam₁
    rw [hmin₁, abs_zero, mul_zero, add_zero] at h
    rw [h]
    refine (strictMonoOn_rankOneProfilePhi_right hp hD₂.1).monotoneOn ?_ ?_ ?_
    · exact Set.mem_Ici.mpr (by linarith [hb₂, norm_nonneg z₂])
    · exact Set.mem_Ici.mpr (by linarith [hb₂, norm_nonneg z₂, abs_nonneg ((lam₁ * star z₂).re)])
    · linarith [abs_nonneg ((lam₁ * star z₂).re)]
  have hle21 : rankOneProfilePhi p D₁ 2 ≤ rankOneProfilePhi p D₂ 2 := by
    have h := (heq lam₂ hlam₂).symm
    rw [hmin₂, abs_zero, mul_zero, add_zero] at h
    rw [h]
    refine (strictMonoOn_rankOneProfilePhi_right hp hD₁.1).monotoneOn ?_ ?_ ?_
    · exact Set.mem_Ici.mpr (by linarith [hb₁, norm_nonneg z₁])
    · exact Set.mem_Ici.mpr (by linarith [hb₁, norm_nonneg z₁, abs_nonneg ((lam₂ * star z₁).re)])
    · linarith [abs_nonneg ((lam₂ * star z₁).re)]
  have hPhi2_eq : rankOneProfilePhi p D₁ 2 = rankOneProfilePhi p D₂ 2 := le_antisymm hle21 hle12
  have hD_eq : D₁ = D₂ := by
    rcases strictMonoOn_or_strictAntiOn_rankOneProfilePhi_two hp hp2 with hmono | hanti
    · exact hmono.injOn hD₁ hD₂ hPhi2_eq
    · exact hanti.injOn hD₁ hD₂ hPhi2_eq
  subst hD_eq
  obtain ⟨μ₁, hμ₁, hmax₁⟩ := hex_max z₁
  obtain ⟨μ₂, hμ₂, hmax₂⟩ := hex_max z₂
  have hmax_le12 :
      rankOneProfilePhi p D₁ (2 + 2 * ‖z₁‖) ≤ rankOneProfilePhi p D₁ (2 + 2 * ‖z₂‖) := by
    have h := heq μ₁ hμ₁
    rw [hmax₁] at h
    rw [h]
    have hcs : |(μ₁ * star z₂).re| ≤ ‖z₂‖ := by
      calc |(μ₁ * star z₂).re| ≤ ‖μ₁ * star z₂‖ := Complex.abs_re_le_norm _
        _ = ‖z₂‖ := by rw [norm_mul, hμ₁, one_mul, norm_star]
    refine (strictMonoOn_rankOneProfilePhi_right hp hD₁.1).monotoneOn ?_ ?_ (by linarith)
    · exact Set.mem_Ici.mpr (by linarith [hb₂, norm_nonneg z₂, abs_nonneg ((μ₁ * star z₂).re)])
    · exact Set.mem_Ici.mpr (by linarith [hb₂, norm_nonneg z₂])
  have hmax_le21 :
      rankOneProfilePhi p D₁ (2 + 2 * ‖z₂‖) ≤ rankOneProfilePhi p D₁ (2 + 2 * ‖z₁‖) := by
    have h := (heq μ₂ hμ₂).symm
    rw [hmax₂] at h
    rw [h]
    have hcs : |(μ₂ * star z₁).re| ≤ ‖z₁‖ := by
      calc |(μ₂ * star z₁).re| ≤ ‖μ₂ * star z₁‖ := Complex.abs_re_le_norm _
        _ = ‖z₁‖ := by rw [norm_mul, hμ₂, one_mul, norm_star]
    refine (strictMonoOn_rankOneProfilePhi_right hp hD₁.1).monotoneOn ?_ ?_ (by linarith)
    · exact Set.mem_Ici.mpr (by linarith [hb₁, norm_nonneg z₁, abs_nonneg ((μ₂ * star z₁).re)])
    · exact Set.mem_Ici.mpr (by linarith [hb₁, norm_nonneg z₁])
  have hPhi_max_eq := le_antisymm hmax_le12 hmax_le21
  have hs_eq : 2 + 2 * ‖z₁‖ = 2 + 2 * ‖z₂‖ :=
    (strictMonoOn_rankOneProfilePhi_right hp hD₁.1).injOn
      (Set.mem_Ici.mpr (by linarith [hb₁, norm_nonneg z₁]))
      (Set.mem_Ici.mpr (by linarith [hb₂, norm_nonneg z₂])) hPhi_max_eq
  exact ⟨rfl, by linarith⟩

end RankOneFormula


end Papers.arxiv_2610_13271
