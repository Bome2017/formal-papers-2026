module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miao Lu, Zeyu Bian, Kaiyue Wen, Beining Wu,
   Siyu Chen, Tianhao Wang, Zhiyuan Li, "Towards Understanding Momentum Acceleration in
   River-Valley Loss Landscape", arXiv:2609.30957 (v1), https://arxiv.org/abs/2609.30957.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30957.Errata3DODE

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# Case-1 Source Discrepancy Disproofs and Non-Vacuity for arXiv:2609.30957v1

This module proves the non-vacuity of the explicit 3D `landscape3D` construction and formally
disproves four literal statements in arXiv:2609.30957v1 under standard Lean axioms only:

1. `landscape3D_nonempty`: explicit river witness `0 ∈ (landscape3D μ hμ).M`.
2. `ass_regularity_literal_unsatisfiable` (`tex/preliminaries.tex:44`): literal
   `ass: regularity` item 1 is unsatisfiable whenever `2 ≤ d` and `M.Nonempty`.
3. `lem_existence_of_projection_item3_literal_false` (`tex/appendix/technical.tex:371`): literal
   `lem: existence of projection` item 3 omits the square on the RHS
   `‖P_s(w) ∇L(w)‖₂`.
4. `lem_change_of_projection_to_river_literal_false` (`tex/appendix/technical.tex:497`): literal
   `lem: change of projection to the river` replaces `5 κ ‖u‖₂` by `5 κ ‖P_f(w) u‖₂`, which fails
   for `u ∈ ker(P_f(w)) \ {0}` in our explicit 3D landscape.
5. `i4_discriminant_and_qBar_literal_false` (`tex/appendix/momentum_lemmas.tex:21, 2480-2523`):
   literal `β ≤ min{0.99, 1 - ς(β)}` permits `polyR (1 / ς) β < 0` and `1 / ς < qBarTerm β η λ`
   for all `η, λ`, requiring the tightened condition `4 * ς ≤ 1 - β`.
-/

public section

namespace Papers.arxiv_2609_30957

open Filter Metric Set
open scoped ContDiff RealInnerProductSpace Topology

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 1. Non-Vacuity of `landscape3D` -/

/-- The explicit 3-dimensional landscape `landscape3D μ hμ` has a nonempty river manifold,
witnessed by the origin `0 ∈ river3D`. -/
theorem landscape3D_nonempty (μ : ℝ) (hμ : |μ| ≤ (200 : ℝ)⁻¹ ^ 40) :
    (landscape3D μ hμ).M.Nonempty :=
  ⟨0, by simp [landscape3D_M, mem_river3D_iff]⟩

/-! ### 2. Disproof #1: Literal `ass: regularity` Item 1 (`tex/preliminaries.tex:44`) -/

private lemma assLiteral_κ_le {d : ℕ} (A : AssumptionsLiteral d) {w : Euc d} (hw : w ∈ A.U) :
    A.κ ≤ (200 : ℝ)⁻¹ ^ 32 := by
  have hgf : 0 < A.γ_flat := lt_of_le_of_lt (abs_nonneg _) (A.item2_eigs w hw).2.2
  have hgmax : 0 < A.γ_max := by
    by_contra h; have h0 := le_antisymm (not_lt.mp h) A.γ_max_nonneg
    have h1 := A.item2_scales.2.1; rw [h0, mul_zero] at h1; linarith
  have hpow : A.κ ^ (1 / 32 : ℝ) ≤ (200 : ℝ)⁻¹ :=
    le_of_mul_le_mul_right (by linarith [A.item2_scales.2.2.1, A.item2_scales.2.2.2]) hgmax
  have hlhs : (A.κ ^ (1 / 32 : ℝ)) ^ 32 = A.κ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul A.κ_nonneg]; norm_num
  exact hlhs ▸ pow_le_pow_left₀ (Real.rpow_nonneg A.κ_nonneg _) hpow 32

private lemma assLiteral_fin_le {d : ℕ} (hd : 2 ≤ d) (i : Fin d)
    (hi : i ≠ ⟨d - 1, by omega⟩) : i ≤ ⟨d - 2, by omega⟩ := by
  have : (i : ℕ) ≠ d - 1 := fun h ↦ hi (Fin.ext h)
  change (i : ℕ) ≤ d - 2; have := i.isLt; omega

private lemma assLiteral_v_d_inner_eig_eq_zero {d : ℕ} (A : AssumptionsLiteral d) {w : Euc d}
    (hw : w ∈ A.U) (i : Fin d) (hi : i ≠ ⟨d - 1, by have := A.hd; omega⟩) :
    ⟪((hessianOp_isSymmetric (A.L_smooth.of_le (by simp)) w).eigenvectorBasis
        finrank_euclideanSpace_fin) i, A.v_d w⟫ = 0 := by
  have hT := hessianOp_isSymmetric (A.L_smooth.of_le (by simp)) w
  set hn : Module.finrank ℝ (Euc d) = d := finrank_euclideanSpace_fin
  set b := hT.eigenvectorBasis hn; set lam := hT.eigenvalues hn
  set m : Fin d := ⟨d - 1, by have := A.hd; omega⟩
  have hmul : lam i * ⟪b i, A.v_d w⟫ = lam m * ⟪b i, A.v_d w⟫ := by
    have hv_eig : hessianOp A.L w (A.v_d w) = lam m • A.v_d w := by
      simpa only [hessianEigenvalue_def] using A.v_d_eig w hw
    have hs := hT (b i) (A.v_d w)
    change ⟪(hessianOp A.L w : Euc d →ₗ[ℝ] _) (b i), A.v_d w⟫ =
      ⟪b i, hessianOp A.L w (A.v_d w)⟫ at hs
    rwa [hT.apply_eigenvectorBasis hn i, hv_eig, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real] at hs
  have hle_i := hT.eigenvalues_antitone hn (assLiteral_fin_le A.hd i hi)
  have heigs := A.item2_eigs w hw; simp only [hessianEigenvalue_def] at heigs
  exact (mul_eq_zero.mp (by linarith : (lam i - lam m) * ⟪b i, A.v_d w⟫ = 0)).resolve_left
    (by linarith [(abs_lt.mp heigs.2.2).2, heigs.2.1, A.γ_pos, A.γ_flat_nonneg])

private lemma assLiteral_inner_eig_last_eq_zero {d : ℕ} (A : AssumptionsLiteral d)
    {w x : Euc d} (hw : w ∈ A.U) (hx : ⟪A.v_d w, x⟫ = 0) :
    ⟪((hessianOp_isSymmetric (A.L_smooth.of_le (by simp)) w).eigenvectorBasis
        finrank_euclideanSpace_fin) ⟨d - 1, by have := A.hd; omega⟩, x⟫ = 0 := by
  classical
  have hT := hessianOp_isSymmetric (A.L_smooth.of_le (by simp)) w
  set b := hT.eigenvectorBasis finrank_euclideanSpace_fin
  set m : Fin d := ⟨d - 1, by have := A.hd; omega⟩
  have hv_single : A.v_d w = ⟪b m, A.v_d w⟫ • b m := by
    nth_rw 1 [(b.sum_repr (A.v_d w)).symm]
    rw [Finset.sum_eq_single m (fun i _ hi ↦ by
        rw [b.repr_apply_apply, assLiteral_v_d_inner_eig_eq_zero A hw i hi, zero_smul])
      (fun hm ↦ absurd (Finset.mem_univ m) hm), b.repr_apply_apply]
  have hcoef_ne : ⟪b m, A.v_d w⟫ ≠ 0 := fun h0 ↦ by
    have hv0 : A.v_d w = 0 := by rw [hv_single, h0, zero_smul]
    linarith [A.v_d_unit w hw, show ‖A.v_d w‖ = 0 by rw [hv0, norm_zero]]
  rw [hv_single, inner_smul_left, RCLike.conj_to_real] at hx
  exact (mul_eq_zero.mp hx).resolve_left hcoef_ne

private lemma hessianOp_inner_ge_of_sharp {d : ℕ} (A : AssumptionsLiteral d) {w : Euc d}
    (hw : w ∈ A.U) (u : Euc d) :
    (A.γ + 4 * A.γ_flat) * ‖sharpProj A.v_d w u‖ ^ 2 -
        A.γ_flat * ‖flatProj A.v_d w u‖ ^ 2 ≤ ⟪u, hessianOp A.L w u⟫ := by
  have hT := hessianOp_isSymmetric (A.L_smooth.of_le (by simp)) w
  set hn : Module.finrank ℝ (Euc d) = d := finrank_euclideanSpace_fin
  let b := hT.eigenvectorBasis hn; let xs := sharpProj A.v_d w u; let xf := flatProj A.v_d w u
  let m : Fin d := ⟨d - 1, by have := A.hd; omega⟩
  have hperp_xs : ⟪A.v_d w, xs⟫ = 0 := by
    dsimp only [xs]
    rw [sharpProj_apply_of_norm_eq_one (A.v_d_unit w hw), inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq, A.v_d_unit w hw, one_pow, mul_one, sub_self]
  have hxs_m : b.repr xs m = 0 :=
    (b.repr_apply_apply xs m).trans (assLiteral_inner_eig_last_eq_zero A hw hperp_xs)
  have hsharp_ge : (A.γ + 4 * A.γ_flat) * ‖xs‖ ^ 2 ≤ ⟪xs, hessianOp A.L w xs⟫ := by
    rw [real_inner_comm]
    change (A.γ + 4 * A.γ_flat) * ‖xs‖ ^ 2 ≤ RCLike.re ⟪(hessianOp A.L w : Euc d →ₗ[ℝ] _) xs, xs⟫
    rw [hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq hn xs,
      show ‖xs‖ ^ 2 = ∑ i : Fin d, ‖b.repr xs i‖ ^ 2 by
        symm; simp_rw [OrthonormalBasis.repr_apply_apply]; exact b.sum_sq_norm_inner_right xs,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases him : i = m
    · subst him; dsimp only [b] at *; simp [hxs_m]
    · have heigs := (A.item2_eigs w hw).2.1.le; rw [hessianEigenvalue_def] at heigs
      exact mul_le_mul_of_nonneg_right
        (heigs.trans (hT.eigenvalues_antitone hn (assLiteral_fin_le A.hd i him))) (sq_nonneg _)
  have hflat_eq : hessianOp A.L w xf =
      hessianEigenvalue A.L (A.L_smooth.of_le (by simp)) w m • xf := by
    have hvu := A.v_d_unit w hw; change hessianOp A.L w (flatProj A.v_d w u) = _
    rw [flatProj_apply_of_norm_eq_one hvu u, map_smul, A.v_d_eig w hw, smul_comm,
      ← flatProj_apply_of_norm_eq_one hvu u]
  have hsymm : ⟪hessianOp A.L w xf, xs⟫ = ⟪xf, hessianOp A.L w xs⟫ := hT xf xs
  have hcomm : ⟪xf, hessianOp A.L w xs⟫ = 0 := by
    rw [← hsymm, hflat_eq, inner_smul_left, RCLike.conj_to_real, inner_flatProj_sharpProj, mul_zero]
  have hcomm' : ⟪xs, hessianOp A.L w xf⟫ = 0 := by rw [real_inner_comm, hsymm, hcomm]
  have hsplit : ⟪u, hessianOp A.L w u⟫ = ⟪xs, hessianOp A.L w xs⟫ + ⟪xf, hessianOp A.L w xf⟫ := by
    conv_lhs => rw [(flatProj_add_sharpProj A.v_d w u).symm]
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hcomm, hcomm']; ring
  have hflat_bd : -(A.γ_flat * ‖xf‖ ^ 2) ≤ ⟪xf, hessianOp A.L w xf⟫ := by
    rw [hflat_eq, inner_smul_right, real_inner_self_eq_norm_sq]
    have hlam : -(A.γ_flat) ≤ hessianEigenvalue A.L (A.L_smooth.of_le (by simp)) w m :=
      (abs_lt.mp (A.item2_eigs w hw).2.2).1.le
    nlinarith [sq_nonneg ‖xf‖]
  linarith

/-- Literal `ass: regularity` item 1 (`tex/preliminaries.tex:44`) is unsatisfiable whenever
`2 ≤ d` and `A.M.Nonempty`: integrating the gradient along a unit sharp direction from `w₀ ∈ A.M`
out to distance `5 * A.g_max / A.γ` forces `‖∇L‖ ≥ 2.5 * A.g_max`, contradicting `A.item1_grad`.
-/
theorem ass_regularity_literal_unsatisfiable {d : ℕ} (A : AssumptionsLiteral d)
    (hM : A.M.Nonempty) : False := by
  classical
  obtain ⟨w₀, hw₀⟩ := hM; have hw₀U : w₀ ∈ A.U := A.M_subset_U hw₀
  have hκ_le : A.κ ≤ 1 / 2500 := (assLiteral_κ_le A hw₀U).trans <|
    (pow_le_pow_of_le_one (by positivity) (by norm_num) (by norm_num : 2 ≤ 32)).trans
      (by norm_num)
  let S : Submodule ℝ (Euc d) := Submodule.span ℝ {A.v_d w₀}
  have hfin_perp : 0 < Module.finrank ℝ Sᗮ := by
    have h1 : Module.finrank ℝ S ≤ 1 := (finrank_span_singleton fun h ↦ by
      have hu := A.v_d_unit w₀ hw₀U; simp [h] at hu).le
    have h2 := Submodule.finrank_add_finrank_orthogonal S
    rw [finrank_euclideanSpace_fin] at h2; have := A.hd; omega
  obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show Sᗮ ≠ ⊥ from fun h ↦ by rw [h, finrank_bot] at hfin_perp; omega)
  let u : Euc d := ‖v₀‖⁻¹ • v₀; have hu_norm : ‖u‖ = 1 := norm_smul_inv_norm hv₀_ne
  have hu_perp : ⟪u, A.v_d w₀⟫ = 0 := by
    rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm,
      (Submodule.mem_orthogonal S v₀).mp hv₀_mem _ (Submodule.subset_span (Set.mem_singleton _)),
      mul_zero]
  let T : ℝ := 5 * A.g_max / A.γ
  have hT_pos : 0 < T := div_pos (mul_pos (by norm_num) A.g_max_pos) A.γ_pos
  have hseg_ball : ∀ t ∈ Icc (0 : ℝ) T, w₀ + t • u ∈ Metric.ball w₀ (6 * A.g_max / A.γ) :=
    fun t ht ↦ by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht.1, hu_norm, mul_one]
      exact ht.2.trans_lt
        (by dsimp [T]; rw [div_lt_div_iff_of_pos_right A.γ_pos]; linarith [A.g_max_pos])
  have hball_U : Metric.ball w₀ (6 * A.g_max / A.γ) ⊆ A.U := A.item1_ball w₀ hw₀
  have hvd_lip : ∀ t ∈ Icc (0 : ℝ) T, ‖A.v_d (w₀ + t • u) - A.v_d w₀‖ ≤ 1 / 1000 := fun t ht ↦ by
    have hmvt := (convex_ball w₀ (6 * A.g_max / A.γ)).norm_image_sub_le_of_norm_fderivWithin_le
      (fun x hx ↦ ((A.v_d_smooth.differentiableOn one_ne_zero) x (hball_U hx)).mono hball_U)
      (fun x hx ↦ by
        rw [fderivWithin_of_isOpen Metric.isOpen_ball hx]; exact (A.item3_spin x (hball_U hx)).1)
      (Metric.mem_ball_self (div_pos (mul_pos (by norm_num) A.g_max_pos) A.γ_pos))
      (hseg_ball t ht)
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, hu_norm, mul_one]
      at hmvt
    have ht_le : (A.κ * A.γ / (2 * A.g_max)) * t ≤ (A.κ * A.γ / (2 * A.g_max)) * T :=
      mul_le_mul_of_nonneg_left ht.2 (by positivity [A.κ_nonneg, A.γ_pos.le, A.g_max_pos.le])
    have hcalc : (A.κ * A.γ / (2 * A.g_max)) * T = 5 / 2 * A.κ := by
      dsimp [T]; field_simp [A.g_max_pos.ne', A.γ_pos.ne']
    linarith
  let φ : ℝ → ℝ := fun t ↦ ⟪u, gradient A.L (w₀ + t • u)⟫
  have hgrad_cd : ContDiff ℝ 2 (gradient A.L) :=
    ((InnerProductSpace.toDual ℝ (Euc d)).symm.toContinuousLinearEquiv.toContinuousLinearMap
      |>.contDiff).comp (contDiff_succ_iff_fderiv.mp
        ((A.L_smooth.of_le (by simp) : ContDiff ℝ ((2 : ℕ) + 1) A.L))).2.2
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ ⟪u, hessianOp A.L (w₀ + t • u) u⟫ t := fun t ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ w₀ + s • u) u t := by
      simpa using ((hasDerivAt_id' t).smul_const u).const_add w₀
    have hg : HasFDerivAt (gradient A.L) (hessianOp A.L (w₀ + t • u)) (w₀ + t • u) := by
      rw [hessianOp_def]; exact ((hgrad_cd.differentiable (by norm_num)) _).hasFDerivAt
    exact ((innerSL ℝ u).hasFDerivAt.comp (w₀ + t • u) hg).comp_hasDerivAt t hline
  have hφ_ge : ∀ t ∈ Icc (0 : ℝ) T, A.γ / 2 ≤ ⟪u, hessianOp A.L (w₀ + t • u) u⟫ := fun t ht ↦ by
    set y := w₀ + t • u; have hyU := hball_U (hseg_ball t ht); have hvu := A.v_d_unit y hyU
    have hinner : |⟪A.v_d y, u⟫| ≤ 1 / 1000 := by
      rw [real_inner_comm, show ⟪u, A.v_d y⟫ = ⟪u, A.v_d y - A.v_d w₀⟫ by
        rw [inner_sub_right, hu_perp, sub_zero]]
      exact (abs_real_inner_le_norm u _).trans (by rw [hu_norm, one_mul]; exact hvd_lip t ht)
    have hflat_sq : ‖flatProj A.v_d y u‖ ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := by
      rw [flatProj_apply_of_norm_eq_one hvu u, norm_smul, hvu, mul_one, Real.norm_eq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr hinner
    have hsharp_sq : (99 / 100 : ℝ) ≤ ‖sharpProj A.v_d y u‖ ^ 2 := by
      have htot := norm_sq_eq_flatProj_add_sharpProj A.v_d y u
      rw [hu_norm, one_pow] at htot; nlinarith
    have hhess := hessianOp_inner_ge_of_sharp A hyU u
    nlinarith [A.γ_pos, A.γ_flat_nonneg]
  have hφ0 : φ 0 = 0 := by
    dsimp [φ]; rw [zero_smul, add_zero]
    obtain ⟨hgnz, halign⟩ := A.exists_align w₀ hw₀
    have hg_eq : gradient A.L w₀ = ‖gradient A.L w₀‖ • A.v_d w₀ := by
      calc gradient A.L w₀ = ‖gradient A.L w₀‖ • (‖gradient A.L w₀‖⁻¹ • gradient A.L w₀) := by
              rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hgnz), one_smul]
        _ = ‖gradient A.L w₀‖ • A.v_d w₀ := by rw [halign]
    rw [hg_eq, inner_smul_right, hu_perp, mul_zero]
  have hanti : AntitoneOn (fun t ↦ A.γ / 2 * t - φ t) (Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun t ↦ A.γ / 2 - ⟪u, hessianOp A.L (w₀ + t • u) u⟫) (convex_Icc 0 T)
      (fun t _ ↦ ((((hasDerivAt_id' t).const_mul (A.γ / 2)).congr_deriv
        (mul_one (A.γ / 2))).sub (hφ_deriv t)).continuousAt.continuousWithinAt)
      (fun t _ ↦ ((((hasDerivAt_id' t).const_mul (A.γ / 2)).congr_deriv
        (mul_one (A.γ / 2))).sub (hφ_deriv t)).hasDerivWithinAt)
      fun t ht ↦ sub_nonpos.mpr (hφ_ge t (interior_subset ht))
  have hmvt := hanti ⟨le_rfl, hT_pos.le⟩ ⟨hT_pos.le, le_rfl⟩ hT_pos.le
  dsimp only at hmvt; rw [mul_zero, hφ0, sub_zero] at hmvt
  have hlow : (5 / 2 : ℝ) * A.g_max ≤ φ T := by
    have hval : (A.γ / 2) * T = 5 / 2 * A.g_max := by dsimp [T]; field_simp [A.γ_pos.ne']
    linarith
  have hup : φ T ≤ A.g_max := by
    have h1 := real_inner_le_norm u (gradient A.L (w₀ + T • u))
    rw [hu_norm, one_mul] at h1
    exact h1.trans (A.item1_grad _ (hball_U (hseg_ball T ⟨hT_pos.le, le_rfl⟩)))
  linarith [A.g_max_pos]

/-! ### 3. Disproof #2: Literal `lem: existence of projection` Item 3 (`technical.tex:371`) -/

/-- Literal `lem: existence of projection` item 3 (`tex/appendix/technical.tex:371`) fails on
`landscape3D` at `w = (3/4, 0, 0)` and `t = 0`: the RHS omits the square on
`‖P_s(w) ∇L(w)‖₂`. -/
theorem lem_existence_of_projection_item3_literal_false :
    ∃ (d : ℕ) (R : RiverValleyLandscape d) (w : EuclideanSpace ℝ (Fin d)) (t : ℝ),
      Metric.ball w (2 * R.g_max / R.γ) ⊆ R.U ∧
        ‖sharpProj R.v_d w (gradient R.L w)‖ < R.g_max ∧ 0 ≤ t ∧
        ¬ (‖sharpProj R.v_d (projFlow R w t) (gradient R.L (projFlow R w t))‖ ^ 2 ≤
          Real.exp (-R.γ * t / 2) * ‖sharpProj R.v_d w (gradient R.L w)‖) := by
  let μ : ℝ := (200 : ℝ)⁻¹ ^ 40
  have hμ : |μ| ≤ (200 : ℝ)⁻¹ ^ 40 := by rw [abs_of_nonneg (by positivity)]
  let R := landscape3D μ hμ; let w : Euc 3 := WithLp.toLp 2 ![(3 / 4 : ℝ), 0, 0]
  have hw_norm : ‖w‖ = 3 / 4 := by
    have hsq : ‖w‖ ^ 2 = (3 / 4 : ℝ) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp [w]
    nlinarith [norm_nonneg w]
  have hwB : Metric.ball w (2 * R.g_max / R.γ) ⊆ R.U := fun y hy ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hy
    simp only [R, landscape3D_g_max, landscape3D_γ, landscape3D_U, mem_valley3D_iff] at hy ⊢
    have hy_norm : ‖y‖ < 9 := by linarith [norm_le_norm_sub_add y w, hy, hw_norm]
    have hsq : y 0 ^ 2 + y 1 ^ 2 ≤ ‖y‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; nlinarith [sq_nonneg (y 2)]
    nlinarith [norm_nonneg y]
  have hwU : w ∈ R.U := hwB (Metric.mem_ball_self (by
    simp only [R, landscape3D_g_max, landscape3D_γ]; norm_num))
  have hgrad_w : gradient R.L w = WithLp.toLp 2 ![(3 : ℝ), 0, -1] := by
    rw [show R.L = loss3D μ from landscape3D_L μ hμ, gradient_loss3D]
    ext i; fin_cases i <;> simp [w]; norm_num
  have hgrad_sq : ‖gradient R.L w‖ ^ 2 = 10 := by
    rw [hgrad_w, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp; norm_num
  have hws : ‖sharpProj R.v_d w (gradient R.L w)‖ < R.g_max := by
    have hlt4 : ‖gradient R.L w‖ < 4 := by nlinarith [norm_nonneg (gradient R.L w)]
    simpa [R, landscape3D_g_max] using
      (norm_sharpProj_apply_le R.v_d w (gradient R.L w)).trans_lt hlt4
  have hsharp_gt : 8 < ‖sharpProj R.v_d w (gradient R.L w)‖ ^ 2 := by
    have htot := norm_sq_eq_flatProj_add_sharpProj R.v_d w (gradient R.L w)
    have hflat : ‖flatProj R.v_d w (gradient R.L w)‖ ≤ 4 / 3 := by
      simpa [R, landscape3D_g_max] using R.item1_flatGrad w hwU
    linarith [pow_le_pow_left₀ (norm_nonneg _) hflat 2]
  refine ⟨3, R, w, 0, hwB, hws, le_rfl, fun hfalse ↦ ?_⟩
  rw [projFlow_zero, mul_zero, zero_div, Real.exp_zero, one_mul] at hfalse
  set x := ‖sharpProj R.v_d w (gradient R.L w)‖
  nlinarith [sq_nonneg (x - 1), norm_nonneg (sharpProj R.v_d w (gradient R.L w))]

/-! ### 4. Disproof #3: Literal `lem: change of projection to the river` (`technical.tex:497`) -/

/-- Literal `lem: change of projection to the river` (`tex/appendix/technical.tex:497`) fails on
`landscape3D` at `w₀ = (0, 1/10, 0)` along a sharp direction `u ∈ ker(flatProj R.v_d w₀)`
with `u ≠ 0`: `‖fderiv ℝ (riverProj R) w₀ u - flatProj R.v_d w₀ u‖ ≥ μ / 200 > 0 =
5 * R.κ * ‖flatProj R.v_d w₀ u‖`. -/
theorem lem_change_of_projection_to_river_literal_false :
    ∃ (d : ℕ) (R : RiverValleyLandscape d) (w u : EuclideanSpace ℝ (Fin d)),
      Metric.ball w (2 * R.g_max / R.γ) ⊆ R.U ∧
        ‖sharpProj R.v_d w (gradient R.L w)‖ < R.g_max ∧
        u ≠ 0 ∧
        ¬ (‖fderiv ℝ (riverProj R) w u - flatProj R.v_d w u‖ ≤
          5 * R.κ * ‖flatProj R.v_d w u‖) := by
  let μ : ℝ := (200 : ℝ)⁻¹ ^ 40
  have hμ : |μ| ≤ (200 : ℝ)⁻¹ ^ 40 := by rw [abs_of_nonneg (by positivity)]
  let R := landscape3D μ hμ
  let w₀ : Euc 3 := WithLp.toLp 2 ![(0 : ℝ), 1 / 10, 0]
  let e₀ : Euc 3 := WithLp.toLp 2 ![(1 : ℝ), 0, 0]
  let u : Euc 3 := sharpProj R.v_d w₀ e₀
  obtain ⟨hw₀B, hw₀s, hflat_u, hu_ne, hdiff_le⟩ := disproof3_riverProj_diff_coord2_le
  refine ⟨3, R, w₀, u, hw₀B, hw₀s, hu_ne, fun hfalse ↦ ?_⟩
  have hdiff : DifferentiableAt ℝ (riverProj R) w₀ := differentiableAt_riverProj R hw₀B hw₀s
  have hline : HasDerivAt (fun t : ℝ ↦ w₀ + t • u) u 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add w₀
  have hcomp : HasDerivAt (fun t : ℝ ↦ riverProj R (w₀ + t • u))
      (fderiv ℝ (riverProj R) w₀ u) 0 :=
    (show HasFDerivAt (riverProj R) (fderiv ℝ (riverProj R) w₀) (w₀ + (0 : ℝ) • u) by
      simpa using hdiff.hasFDerivAt).comp_hasDerivAt 0 hline
  have hcoord : HasDerivAt (fun t : ℝ ↦ riverProj R (w₀ + t • u) 2)
      (fderiv ℝ (riverProj R) w₀ u 2) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt 0 hcomp
  have hslope_tend : Tendsto (slope (fun t : ℝ ↦ riverProj R (w₀ + t • u) 2) 0) (𝓝[>] 0)
      (𝓝 (fderiv ℝ (riverProj R) w₀ u 2)) :=
    (hasDerivAt_iff_tendsto_slope.mp hcoord).mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
  have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      slope (fun t : ℝ ↦ riverProj R (w₀ + t • u) 2) 0 ε ≤ -(μ / 200) := by
    refine mem_of_superset (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 1000)) fun ε hε ↦ ?_
    have hε0 : 0 < ε := hε.1
    have hε1 : ε ≤ 1 / 1000 := hε.2.le
    change slope (fun t : ℝ ↦ riverProj R (w₀ + t • u) 2) 0 ε ≤ -(μ / 200)
    rw [slope_def_field, sub_zero, zero_smul, add_zero]
    exact (div_le_iff₀ hε0).mpr <| by
      simpa only [PiLp.sub_apply] using hdiff_le ε hε0 hε1
  have hfderiv2_le : fderiv ℝ (riverProj R) w₀ u 2 ≤ -(μ / 200) :=
    le_of_tendsto hslope_tend hbound
  have hnorm_ge : μ / 200 ≤ ‖fderiv ℝ (riverProj R) w₀ u‖ := by
    have h1 := coord3D_abs_le_norm (fderiv ℝ (riverProj R) w₀ u) 2
    have h2 : μ / 200 ≤ |fderiv ℝ (riverProj R) w₀ u 2| := by
      linarith [neg_le_abs (fderiv ℝ (riverProj R) w₀ u 2), hfderiv2_le]
    exact h2.trans h1
  rw [hflat_u, sub_zero, norm_zero, mul_zero] at hfalse
  have hμ0 : 0 < μ := by positivity
  linarith

/-! ### 5. Disproof #4: Literal `β ≤ min{0.99, 1 - ς(β)}` Discriminant & `qBarTerm` Bound -/

/-- Under the literal parameter condition `β ≤ min{0.99, 1 - ς(β)}`
(`tex/appendix/momentum_lemmas.tex:21`), there exists `(R, β)` satisfying all landscape and
parameter assumptions (`R := landscape3D`, `β ∈ (1/2, 99/100)`, `paramS = (1 - β) / 2 < 1 - β`)
for which the quadratic discriminant `polyR (1 / ς) β` is strictly negative (`eq: cI 4 upper`,
lines 2508–2521) and `1 / ς < qBarTerm β η λ` for every admissible `η * λ` (line 2480). -/
theorem i4_discriminant_and_qBar_literal_false :
    ∃ (d : ℕ) (R : RiverValleyLandscape d) (β : ℝ),
      0 < β ∧ β ≤ 99 / 100 ∧ β ≤ 1 - paramS β R.κ R.γ_flat R.γ_max ∧
        polyR (1 / paramS β R.κ R.γ_flat R.γ_max) β < 0 ∧
        ∀ {η lam : ℝ}, 0 < η → R.γ ≤ lam → lam ≤ R.γ_max →
          η * lam < 2 * (1 + β) / (1 - β) →
          1 / paramS β R.κ R.γ_flat R.γ_max < qBarTerm β η lam := by
  let μ : ℝ := (200 : ℝ)⁻¹ ^ 40
  have hμ : |μ| ≤ (200 : ℝ)⁻¹ ^ 40 := by rw [abs_of_nonneg (by positivity)]
  let R := landscape3D μ hμ
  let f : ℝ → ℝ := fun β ↦ paramS β R.κ R.γ_flat R.γ_max - (1 - β) / 2
  have hf_cont : ContinuousOn f (Icc (1 / 2 : ℝ) (99 / 100)) := by
    have hne : ∀ β ∈ Icc (1 / 2 : ℝ) (99 / 100), (1 - β : ℝ) ≠ 0 :=
      fun β hβ ↦ by linarith [hβ.2]
    have hne3 : ∀ β ∈ Icc (1 / 2 : ℝ) (99 / 100), ((1 - β) ^ 3 : ℝ) ≠ 0 :=
      fun β hβ ↦ pow_ne_zero 3 (hne β hβ)
    have hne2 : ∀ β ∈ Icc (1 / 2 : ℝ) (99 / 100), ((1 - β) ^ 2 : ℝ) ≠ 0 :=
      fun β hβ ↦ pow_ne_zero 2 (hne β hβ)
    have hf_eq : f = fun β ↦
        2 * (1 +
          16 * (1 + β) / (1 - β) * (2 + 5 * (1 + β) / (1 - β)) *
            (8 / (1 - β) ^ 3 + 3) ^ 2 *
            (2 + 4 * (1 + β) / (1 - β) + 5 * (1 + β) ^ 2 / (1 - β) ^ 2) +
          2 * Real.sqrt (16 / (1 - β) ^ 3 + 6) * (10 / (1 - β) + 1) * (2 / (1 - β))) *
          R.κ ^ (3 / 16 : ℝ) +
        8 * (1 + 6 * (1 + 5 * (1 + β) / (1 - β))) * (1 + β) / (1 - β) *
          (R.γ_flat / R.γ_max) - (1 - β) / 2 := by
      ext β
      simp only [f, paramS_def, paramD1_def, paramD2_def, paramA_def, paramB_def, paramC_def]
    rw [hf_eq]
    have hc_id : ContinuousOn (fun β : ℝ ↦ β) (Icc (1 / 2) (99 / 100)) := continuousOn_id
    have hc_1mb : ContinuousOn (fun β : ℝ ↦ 1 - β) (Icc (1 / 2) (99 / 100)) :=
      continuousOn_const.sub hc_id
    have hc_1pb : ContinuousOn (fun β : ℝ ↦ 1 + β) (Icc (1 / 2) (99 / 100)) :=
      continuousOn_const.add hc_id
    have hc_A : ContinuousOn (fun β : ℝ ↦
        16 * (1 + β) / (1 - β) * (2 + 5 * (1 + β) / (1 - β)) *
          (8 / (1 - β) ^ 3 + 3) ^ 2 *
          (2 + 4 * (1 + β) / (1 - β) + 5 * (1 + β) ^ 2 / (1 - β) ^ 2))
        (Icc (1 / 2) (99 / 100)) := by
      have hc1 : ContinuousOn (fun β : ℝ ↦ 16 * (1 + β) / (1 - β)) (Icc (1 / 2) (99 / 100)) :=
        (continuousOn_const.mul hc_1pb).div hc_1mb hne
      have hc2 : ContinuousOn (fun β : ℝ ↦ 2 + 5 * (1 + β) / (1 - β))
          (Icc (1 / 2) (99 / 100)) :=
        continuousOn_const.add ((continuousOn_const.mul hc_1pb).div hc_1mb hne)
      have hc3 : ContinuousOn (fun β : ℝ ↦ (8 / (1 - β) ^ 3 + 3) ^ 2)
          (Icc (1 / 2) (99 / 100)) :=
        ((continuousOn_const.div (hc_1mb.pow 3) hne3).add continuousOn_const).pow 2
      have hc4 : ContinuousOn (fun β : ℝ ↦
          2 + 4 * (1 + β) / (1 - β) + 5 * (1 + β) ^ 2 / (1 - β) ^ 2)
          (Icc (1 / 2) (99 / 100)) :=
        (continuousOn_const.add ((continuousOn_const.mul hc_1pb).div hc_1mb hne)).add
          ((continuousOn_const.mul (hc_1pb.pow 2)).div (hc_1mb.pow 2) hne2)
      exact ((hc1.mul hc2).mul hc3).mul hc4
    have hc_B : ContinuousOn (fun β : ℝ ↦
        2 * Real.sqrt (16 / (1 - β) ^ 3 + 6) * (10 / (1 - β) + 1) * (2 / (1 - β)))
        (Icc (1 / 2) (99 / 100)) :=
      (((continuousOn_const.mul
        ((continuousOn_const.div (hc_1mb.pow 3) hne3).add continuousOn_const).sqrt).mul
        ((continuousOn_const.div hc_1mb hne).add continuousOn_const)).mul
        (continuousOn_const.div hc_1mb hne))
    have hc_D2 : ContinuousOn (fun β : ℝ ↦
        8 * (1 + 6 * (1 + 5 * (1 + β) / (1 - β))) * (1 + β) / (1 - β) *
          (R.γ_flat / R.γ_max)) (Icc (1 / 2) (99 / 100)) :=
      (((continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul
        (continuousOn_const.add ((continuousOn_const.mul hc_1pb).div hc_1mb hne))))).mul
        hc_1pb).div hc_1mb hne).mul continuousOn_const
    exact (((continuousOn_const.mul ((continuousOn_const.add hc_A).add hc_B)).mul
      continuousOn_const).add hc_D2).sub (hc_1mb.div continuousOn_const fun _ _ ↦ by norm_num)
  have hκ_rpow16 : R.κ ^ (3 / 16 : ℝ) = (200 : ℝ)⁻¹ ^ 6 := by
    rw [landscape3D_κ, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hf_lo : f (1 / 2) < 0 := by
    dsimp only [f]; rw [paramS_def, paramD1_def, paramD2_def, paramA_def, paramB_def, paramC_def,
      hκ_rpow16, landscape3D_γ_flat, landscape3D_γ_max]
    have hsqrt : Real.sqrt (16 / (1 - (1 / 2 : ℝ)) ^ 3 + 6) ≤ 12 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hB : 2 * Real.sqrt (16 / (1 - (1 / 2 : ℝ)) ^ 3 + 6) *
        (10 / (1 - (1 / 2 : ℝ)) + 1) * (2 / (1 - (1 / 2 : ℝ))) ≤ 2016 := by nlinarith
    norm_num at hB ⊢; linarith
  have hf_hi : 0 < f (99 / 100) := by
    dsimp only [f]; rw [paramS_def, paramD1_def, paramD2_def, paramA_def, paramB_def, paramC_def,
      hκ_rpow16, landscape3D_γ_flat, landscape3D_γ_max]
    have h1mb' : (0 : ℝ) < 1 - 99 / 100 := by norm_num
    have hB_nn : 0 ≤ 2 * (2 * Real.sqrt (16 / (1 - (99 / 100 : ℝ)) ^ 3 + 6) *
        (10 / (1 - (99 / 100 : ℝ)) + 1) * (2 / (1 - (99 / 100 : ℝ)))) *
        (200 : ℝ)⁻¹ ^ 6 := by positivity
    have hD2_nn : (0 : ℝ) ≤
        8 * (1 + 6 * (1 + 5 * (1 + 99 / 100) / (1 - 99 / 100))) * (1 + 99 / 100) /
          (1 - 99 / 100) * ((200 : ℝ)⁻¹ ^ 20 / 200) := by positivity
    have hA_gt : (1 - 99 / 100 : ℝ) / 2 < 2 * (1 +
        16 * (1 + 99 / 100) / (1 - 99 / 100) *
          (2 + 5 * (1 + 99 / 100) / (1 - 99 / 100)) *
          (8 / (1 - 99 / 100) ^ 3 + 3) ^ 2 *
          (2 + 4 * (1 + 99 / 100) / (1 - 99 / 100) +
            5 * (1 + 99 / 100) ^ 2 / (1 - 99 / 100) ^ 2)) * (200 : ℝ)⁻¹ ^ 6 := by
      norm_num
    linarith
  obtain ⟨β, hβ_mem, hfβ⟩ :=
    intermediate_value_Ioo (by norm_num : (1 / 2 : ℝ) ≤ 99 / 100) hf_cont ⟨hf_lo, hf_hi⟩
  have hβ_lo : 1 / 2 < β := hβ_mem.1
  have hβ_hi : β ≤ 99 / 100 := hβ_mem.2.le
  have hβ0 : 0 < β := by linarith
  have hβ1 : β < 1 := by linarith
  have h1mb : 0 < 1 - β := sub_pos.mpr hβ1
  have hs_eq : paramS β R.κ R.γ_flat R.γ_max = (1 - β) / 2 := by dsimp only [f] at hfβ; linarith
  have ha_eq : 1 / paramS β R.κ R.γ_flat R.γ_max = 2 / (1 - β) := by
    rw [hs_eq, one_div_div]
  refine ⟨3, R, β, hβ0, hβ_hi, by linarith, ?_, fun {η lam} hη hlam_lo hlam_hi hx_lt ↦ ?_⟩
  · rw [ha_eq, polyR_def]
    have hid : ((2 / (1 - β)) ^ 2 + 2 * (2 / (1 - β)) - 4) * β ^ 3 -
        ((2 / (1 - β)) ^ 2 + 4 * (2 / (1 - β)) - 4) * β ^ 2 +
        (-(2 / (1 - β)) ^ 2 + 6 * (2 / (1 - β)) - 5) * β +
        ((2 / (1 - β)) ^ 2 - 4 * (2 / (1 - β)) + 3) = -(β + 1) * (2 * β - 1) ^ 2 := by
      field_simp [h1mb.ne']; ring
    rw [hid]
    exact mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos (by linarith))
  · rw [ha_eq, qBarTerm_def]
    have hlam_pos : 0 < lam := lt_of_lt_of_le (by simp [R, landscape3D_γ]) hlam_lo
    have hx_pos : 0 < η * lam := mul_pos hη hlam_pos
    have hD : 0 < 2 * (1 + β) - (1 - β) * (η * lam) := by
      have := (lt_div_iff₀ h1mb).mp hx_lt; linarith
    have hden_pos : 0 < η * lam * (1 - β) ^ 2 * (2 * (1 + β) - (1 - β) * (η * lam)) := by
      positivity
    rw [lt_div_iff₀ hden_pos]
    set x := η * lam
    have hdiff : ((2 * β ^ 3 - 2 * β ^ 2 + 3 * β - 1) * x ^ 2 + 2 * (1 - β ^ 2) * x +
        2 * (1 - β) ^ 2 * (1 + β)) * (1 - β) -
        2 * (x * (1 - β) ^ 2 * (2 * (1 + β) - (1 - β) * x)) =
        (1 - β) * ((2 * β ^ 3 - β + 1) * x ^ 2 - 2 * (1 + β) * (1 - β) * x +
          2 * (1 + β) * (1 - β) ^ 2) := by ring
    have hc2_pos : 0 < 2 * β ^ 3 - β + 1 := by
      have : 0 < 2 * β ^ 3 := by positivity
      linarith
    have hquad_pos : 0 < (2 * β ^ 3 - β + 1) * x ^ 2 - 2 * (1 + β) * (1 - β) * x +
        2 * (1 + β) * (1 - β) ^ 2 := by
      have hcomp : (2 * β ^ 3 - β + 1) * ((2 * β ^ 3 - β + 1) * x ^ 2 -
          2 * (1 + β) * (1 - β) * x + 2 * (1 + β) * (1 - β) ^ 2) =
          ((2 * β ^ 3 - β + 1) * x - (1 + β) * (1 - β)) ^ 2 +
          (1 + β) * (1 - β) ^ 2 * (2 * β - 1) ^ 2 * (β + 1) := by ring
      have hrem : 0 < (1 + β) * (1 - β) ^ 2 * (2 * β - 1) ^ 2 * (β + 1) := by
        have : 0 < 2 * β - 1 := by linarith
        positivity
      have hrhs : 0 < ((2 * β ^ 3 - β + 1) * x - (1 + β) * (1 - β)) ^ 2 +
          (1 + β) * (1 - β) ^ 2 * (2 * β - 1) ^ 2 * (β + 1) := by positivity
      nlinarith
    have hprod_pos : 0 < (1 - β) * ((2 * β ^ 3 - β + 1) * x ^ 2 - 2 * (1 + β) * (1 - β) * x +
        2 * (1 + β) * (1 - β) ^ 2) := mul_pos h1mb hquad_pos
    have h1 : 2 * (x * (1 - β) ^ 2 * (2 * (1 + β) - (1 - β) * x)) <
        ((2 * β ^ 3 - 2 * β ^ 2 + 3 * β - 1) * x ^ 2 + 2 * (1 - β ^ 2) * x +
          2 * (1 - β) ^ 2 * (1 + β)) * (1 - β) := by linarith
    nlinarith [show 2 / (1 - β) * (x * (1 - β) ^ 2 * (2 * (1 + β) - (1 - β) * x)) * (1 - β) =
      2 * (x * (1 - β) ^ 2 * (2 * (1 + β) - (1 - β) * x)) by field_simp [h1mb.ne']]

end Papers.arxiv_2609_30957
