module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Beata Deregowska, Barbara Lewandowska, "Projection Constants and Banach-Mazur Distance in
Codimension Two", arXiv:2610.06141, https://arxiv.org/abs/2610.06141. Original paper copyright (c)
2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2610_06141.Defs

import PaperLib.LinearAlgebra.HalfDiagDominant
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic

/-!
# Four-Dimensional Subspace Geometry and Column-Block Extraction

This module formalizes the diagonal-entry rank bound for small-norm projections, the
four-dimensional `ℓ_∞^4` geometry of two-dimensional subspaces
(`Papers.arxiv_2610_06141.IsGoodSet`), and the
resulting column-block extraction theorem
`Papers.arxiv_2610_06141.hasColumnBlockBound_of_codim_two_proj` for
projections onto codimension-two subspaces of `ℓ_∞^N(ℝ)` from Beata Deregowska and Barbara
Lewandowska, *Projection Constants and Banach-Mazur Distance in Codimension Two*
(`arXiv:2610.06141`).

## Main declarations

- **Diagonal entry bounds for small-norm projections**:
  - `Papers.arxiv_2610_06141.card_diag_lt_one_sub_eps_le_of_proj`: at most `2 * m` diagonal
    entries of a
    projection onto a codimension-`m` subspace with norm `≤ 1 + ε` have absolute value `< 1 - ε`.
  - `Papers.arxiv_2610_06141.card_diag_ge_one_sub_eps_of_proj`: at least `N - 2 * m` diagonal
    entries satisfy
    `|p_{ii}| ≥ 1 - ε`.
- **Two-dimensional `ℓ_∞^4` geometry**:
  - `Papers.arxiv_2610_06141.exists_mem_ker_abs_eq_one_of_three_mul_abs_lt`: singleton good set
    extraction when
    `3 |Δ_{lk}| < ‖Δ_l‖_1` for all `l ≠ k`.
  - `Papers.arxiv_2610_06141.exists_mem_ker_norm_eq_one_pair_of_three_mul_abs_le`: pair good set
    extraction when
    `3 |Δ_{ij}| ≤ ‖Δ_j‖_1` for `i ≠ j`.
  - `Papers.arxiv_2610_06141.exists_disjoint_isGoodSet`,
    `Papers.arxiv_2610_06141.exists_disjoint_isGoodSet_of_finrank_eq_two`: existence of two
    disjoint good sets for
    every two-dimensional subspace of `ℓ_∞^4(ℝ)`.
- **Column-block extraction for codimension-two projections**:
  - `Papers.arxiv_2610_06141.exists_mem_block_sum_ge_of_proj`: extracting a row `k ∈ A` with
    `∑ l ∈ A, |p_{kl}| ≥ 1 - ε` from any witness vector `v ∈ V` with `‖v‖ = 1` and `|v_l| ≤ 1/2`
    outside `A`.
  - `Papers.arxiv_2610_06141.hasColumnBlockBound_of_codim_two_proj`: every projection onto a
    codimension-two
    subspace of `ℓ_∞^N(ℝ)` (`N ≥ 4`) of norm `≤ 1 + ε` satisfies `HasColumnBlockBound P (N - 2) ε`.

## Source correspondence

Corresponds to `main.tex`, Section 2:
- `\label{conajmniej}`: `Papers.arxiv_2610_06141.card_diag_lt_one_sub_eps_le_of_proj`,
  `Papers.arxiv_2610_06141.card_diag_ge_one_sub_eps_of_proj`.
- `\label{lem1}`: `Papers.arxiv_2610_06141.exists_mem_ker_abs_eq_one_of_three_mul_abs_lt`.
- `\label{godorbed}`:
  `Papers.arxiv_2610_06141.exists_mem_ker_norm_eq_one_pair_of_three_mul_abs_le`.
- `\label{beechandwitch}`: `Papers.arxiv_2610_06141.exists_disjoint_isGoodSet`,
  `Papers.arxiv_2610_06141.exists_disjoint_isGoodSet_of_finrank_eq_two`.
- `\label{base}`: `Papers.arxiv_2610_06141.exists_mem_block_sum_ge_of_proj`,
  `Papers.arxiv_2610_06141.hasColumnBlockBound_of_codim_two_proj`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_06141

open Module
open scoped ENNReal

/-! ### Diagonal entry count bounds for small-norm projections -/

section DiagBounds

private lemma matrix_rank_toPiLpTopMatrix_eq_finrank_range {N : ℕ}
    (T : PiLp ∞ (fun _ : Fin N ↦ ℝ) →L[ℝ] PiLp ∞ (fun _ : Fin N ↦ ℝ)) :
    T.toPiLpTopMatrix.rank = Module.finrank ℝ (LinearMap.range T.toLinearMap) := by
  let e : PiLp ∞ (fun _ : Fin N ↦ ℝ) ≃ₗ[ℝ] (Fin N → ℝ) := WithLp.linearEquiv ∞ ℝ (Fin N → ℝ)
  have hcomp : T.toLinearMap =
      e.symm.toLinearMap ∘ₗ T.toPiLpTopMatrix.mulVecLin ∘ₗ e.toLinearMap := by
    ext x i
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      ContinuousLinearMap.coe_coe]
    rw [T.apply_eq_sum_toPiLpTopMatrix x i]
    rfl
  rw [Matrix.rank, hcomp, LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range,
    Submodule.map_top, (Submodule.equivMapOfInjective e.symm.toLinearMap
      e.symm.injective _).finrank_eq]

/-- **Complementary diagonal count bound for small-norm projections**: for a projection `P` onto
a subspace `V ⊆ ℓ_∞^N(ℝ)` of codimension `m` satisfying `‖P‖ ≤ 1 + ε` (`ε ≥ 0`), at most `2 * m`
diagonal entries of `P.toPiLpTopMatrix` have absolute value strictly less than `1 - ε`. -/
theorem card_diag_lt_one_sub_eps_le_of_proj
    {N m : ℕ} (V : Submodule ℝ (PiLp ∞ (fun _ : Fin N ↦ ℝ)))
    (hV : Module.finrank ℝ V + m = N)
    (P : PiLp ∞ (fun _ : Fin N ↦ ℝ) →L[ℝ] PiLp ∞ (fun _ : Fin N ↦ ℝ))
    (hP_idem : IsIdempotentElem P)
    (hP_range : LinearMap.range P.toLinearMap = V)
    {ε : ℝ} (hε : 0 ≤ ε) (hP_norm : ‖P‖ ≤ 1 + ε) :
    (Finset.univ.filter fun i : Fin N ↦ |P.toPiLpTopMatrix i i| < 1 - ε).card ≤ 2 * m := by
  classical
  let Q : PiLp ∞ (fun _ : Fin N ↦ ℝ) →L[ℝ] PiLp ∞ (fun _ : Fin N ↦ ℝ) :=
    ContinuousLinearMap.id ℝ _ - P
  have hQ_mat : Q.toPiLpTopMatrix = 1 - P.toPiLpTopMatrix := by
    ext i j
    rw [Matrix.sub_apply, ContinuousLinearMap.toPiLpTopMatrix_apply,
      sub_apply, ContinuousLinearMap.id_apply, PiLp.sub_apply,
      ← ContinuousLinearMap.toPiLpTopMatrix_id (𝕜 := ℝ) (ι := Fin N),
      ContinuousLinearMap.toPiLpTopMatrix_apply, ContinuousLinearMap.toPiLpTopMatrix_apply,
      ContinuousLinearMap.id_apply]
  have hQ_range : LinearMap.range Q.toLinearMap = LinearMap.ker P.toLinearMap := by
    ext x
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, LinearMap.mem_ker]
    constructor
    · rintro ⟨y, rfl⟩
      have hPy : P (P y) = P y := by
        change (P * P) y = P y
        rw [hP_idem]
      change P (y - P y) = 0
      rw [map_sub, hPy, sub_self]
    · intro hx
      refine ⟨x, ?_⟩
      change x - P x = x
      rw [hx, sub_zero]
  have hP_ker_dim : Module.finrank ℝ (LinearMap.ker P.toLinearMap) = m := by
    have hsum := LinearMap.finrank_range_add_finrank_ker P.toLinearMap
    rw [hP_range, LinearEquiv.finrank_eq (WithLp.linearEquiv ∞ ℝ (Fin N → ℝ)),
      Module.finrank_fin_fun] at hsum
    omega
  have hQ_rank : Q.toPiLpTopMatrix.rank = m := by
    rw [matrix_rank_toPiLpTopMatrix_eq_finrank_range Q, hQ_range, hP_ker_dim]
  let I : Finset (Fin N) :=
    Finset.univ.filter fun i : Fin N ↦ |P.toPiLpTopMatrix i i| < 1 - ε
  let Qsub : Matrix I I ℝ := Q.toPiLpTopMatrix.submatrix Subtype.val Subtype.val
  have hQsub_dom : Qsub.IsHalfRowDiagDominant := by
    rw [Matrix.isHalfRowDiagDominant_iff]
    intro i
    let i₀ : Fin N := i.1
    have hi₀ : |P.toPiLpTopMatrix i₀ i₀| < 1 - ε := (Finset.mem_filter.1 i.2).2
    have hrow_norm : ∑ j : Fin N, |P.toPiLpTopMatrix i₀ j| ≤ 1 + ε := by
      have hP0 : 0 ≤ 1 + ε := by linarith
      simpa [Real.norm_eq_abs] using (P.opNorm_piLp_top_le_iff hP0).1 hP_norm i₀
    have hQ_off_le : Qsub.offDiagRowSum i ≤ Q.toPiLpTopMatrix.offDiagRowSum i₀ := by
      rw [Matrix.offDiagRowSum_def, Matrix.offDiagRowSum_def]
      have himg : (∑ j ∈ Finset.univ.erase i, ‖Qsub i j‖) =
          ∑ k ∈ (Finset.univ.erase i).map ⟨Subtype.val, Subtype.val_injective⟩,
            ‖Q.toPiLpTopMatrix i₀ k‖ := by
        rw [Finset.sum_map]
        rfl
      rw [himg]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ norm_nonneg _)
      intro k hk
      rw [Finset.mem_map] at hk
      obtain ⟨j, hj, rfl⟩ := hk
      exact Finset.mem_erase.2 ⟨Subtype.coe_ne_coe.2 (Finset.mem_erase.1 hj).1, Finset.mem_univ _⟩
    have hQ_off_eq : Q.toPiLpTopMatrix.offDiagRowSum i₀ =
        ∑ k ∈ Finset.univ.erase i₀, |P.toPiLpTopMatrix i₀ k| := by
      rw [Matrix.offDiagRowSum_def]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hne : i₀ ≠ k := (Finset.mem_erase.1 hk).1.symm
      rw [hQ_mat, Matrix.sub_apply, Matrix.one_apply_ne hne, zero_sub, Real.norm_eq_abs, abs_neg]
    have hP_split : |P.toPiLpTopMatrix i₀ i₀| + Q.toPiLpTopMatrix.offDiagRowSum i₀ ≤ 1 + ε := by
      rw [hQ_off_eq, Finset.add_sum_erase Finset.univ (fun k ↦ |P.toPiLpTopMatrix i₀ k|)
        (Finset.mem_univ i₀)]
      exact hrow_norm
    have htri : (1 : ℝ) ≤ |P.toPiLpTopMatrix i₀ i₀| + |Q.toPiLpTopMatrix i₀ i₀| := by
      have h1 : (1 : ℝ) = P.toPiLpTopMatrix i₀ i₀ + Q.toPiLpTopMatrix i₀ i₀ := by
        rw [hQ_mat, Matrix.sub_apply, Matrix.one_apply_eq]
        ring
      calc (1 : ℝ) = |1| := by norm_num
        _ = |P.toPiLpTopMatrix i₀ i₀ + Q.toPiLpTopMatrix i₀ i₀| := by rw [h1]
        _ ≤ |P.toPiLpTopMatrix i₀ i₀| + |Q.toPiLpTopMatrix i₀ i₀| := abs_add_le _ _
    have hQii : ‖Qsub i i‖ = |Q.toPiLpTopMatrix i₀ i₀| := Real.norm_eq_abs _
    linarith
  have hcard_le : I.card ≤ 2 * Qsub.rank := by
    simpa only [Fintype.card_coe] using hQsub_dom.card_le_two_mul_rank
  have hrank_le : Qsub.rank ≤ Q.toPiLpTopMatrix.rank :=
    Matrix.rank_submatrix_le Q.toPiLpTopMatrix Subtype.val Subtype.val
  have hI_le : I.card ≤ 2 * m := by omega
  exact hI_le

/-- **Large diagonal count bound for small-norm projections**: for a projection `P` onto a
subspace `V ⊆ ℓ_∞^N(ℝ)` of codimension `m` satisfying `‖P‖ ≤ 1 + ε` (`ε ≥ 0`), at least `N - 2 * m`
diagonal entries of `P.toPiLpTopMatrix` satisfy `1 - ε ≤ |P.toPiLpTopMatrix i i|`. -/
theorem card_diag_ge_one_sub_eps_of_proj
    {N m : ℕ} (V : Submodule ℝ (PiLp ∞ (fun _ : Fin N ↦ ℝ)))
    (hV : Module.finrank ℝ V + m = N)
    (P : PiLp ∞ (fun _ : Fin N ↦ ℝ) →L[ℝ] PiLp ∞ (fun _ : Fin N ↦ ℝ))
    (hP_idem : IsIdempotentElem P)
    (hP_range : LinearMap.range P.toLinearMap = V)
    {ε : ℝ} (hε : 0 ≤ ε) (hP_norm : ‖P‖ ≤ 1 + ε) :
    N - 2 * m ≤ (Finset.univ.filter fun i : Fin N ↦ 1 - ε ≤ |P.toPiLpTopMatrix i i|).card := by
  classical
  let Slt : Finset (Fin N) :=
    Finset.univ.filter fun i : Fin N ↦ |P.toPiLpTopMatrix i i| < 1 - ε
  let Sge : Finset (Fin N) :=
    Finset.univ.filter fun i : Fin N ↦ 1 - ε ≤ |P.toPiLpTopMatrix i i|
  have hlt : Slt.card ≤ 2 * m :=
    card_diag_lt_one_sub_eps_le_of_proj V hV P hP_idem hP_range hε hP_norm
  have hge_eq : Sge = Sltᶜ := by
    ext i
    simp [Sge, Slt, not_lt]
  have hpart : Sge.card = N - Slt.card := by
    rw [hge_eq, Finset.card_compl, Fintype.card_fin]
  change N - 2 * m ≤ Sge.card
  omega

end DiagBounds

/-! ### Four-dimensional `ℓ_∞^4(ℝ)` geometry of two-dimensional subspaces -/

section FourDimGeometry

private lemma finrank_span_pair_eq_two {E : Type*} [AddCommGroup E] [Module ℝ E]
    {u v : E} (huv : LinearIndependent ℝ ![u, v]) :
    Module.finrank ℝ (Submodule.span ℝ {u, v}) = 2 := by
  have hrange : Set.range ![u, v] = {u, v} := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [← hrange, finrank_span_eq_card huv, Fintype.card_fin]

private lemma mem_span_pair_of_forall_l1Pairing_eq_zero
    {f g : PiLp 1 (fun _ : Fin 4 ↦ ℝ)} (hfg : LinearIndependent ℝ ![f, g])
    {h : PiLp 1 (fun _ : Fin 4 ↦ ℝ)}
    (hh : ∀ x ∈ dualAnnihilatorKer f g, l1Pairing h x = 0) :
    h ∈ Submodule.span ℝ {f, g} := by
  let V := dualAnnihilatorKer f g
  let Φ : PiLp 1 (fun _ : Fin 4 ↦ ℝ) →ₗ[ℝ] Module.Dual ℝ V :=
    { toFun := fun k ↦ (l1Pairing k).toLinearMap.domRestrict V
      map_add' := fun k₁ k₂ ↦ by
        ext x
        simp [l1Pairing_add]
      map_smul' := fun c k ↦ by
        ext x
        simp [l1Pairing_smul] }
  have hΦ_surj : Function.Surjective Φ := by
    intro φ
    obtain ⟨Ψ, hΨ⟩ := LinearMap.exists_extend φ
    let Ψc : StrongDual ℝ (PiLp ∞ (fun _ : Fin 4 ↦ ℝ)) := Ψ.toContinuousLinearMap
    refine ⟨(l1StrongDualEquiv 4).symm Ψc, ?_⟩
    ext x
    change l1Pairing ((l1StrongDualEquiv 4).symm Ψc) x.1 = φ x
    have happ := DFunLike.congr_fun ((l1StrongDualEquiv 4).apply_symm_apply Ψc) x.1
    rw [l1StrongDualEquiv_apply] at happ
    rw [happ]
    exact LinearMap.congr_fun hΨ x
  have hrange_dim : Module.finrank ℝ (LinearMap.range Φ) = 2 := by
    rw [LinearMap.range_eq_top.2 hΦ_surj, finrank_top, Subspace.dual_finrank_eq,
      finrank_dualAnnihilatorKer_of_linearIndependent hfg]
  have hker_dim : Module.finrank ℝ (LinearMap.ker Φ) = 2 := by
    have hsum := LinearMap.finrank_range_add_finrank_ker Φ
    have hdom : Module.finrank ℝ (PiLp 1 (fun _ : Fin 4 ↦ ℝ)) = 4 := by
      rw [LinearEquiv.finrank_eq (WithLp.linearEquiv 1 ℝ (Fin 4 → ℝ)), Module.finrank_fin_fun]
    rw [hrange_dim, hdom] at hsum
    omega
  have hspan_le : Submodule.span ℝ {f, g} ≤ LinearMap.ker Φ := by
    refine Submodule.span_le.2 ?_
    rintro y (hy | hy)
    · rw [hy]
      ext x
      exact ((mem_dualAnnihilatorKer_iff f g x.1).1 x.2).1
    · rw [hy]
      ext x
      exact ((mem_dualAnnihilatorKer_iff f g x.1).1 x.2).2
  have heq : Submodule.span ℝ {f, g} = LinearMap.ker Φ :=
    Submodule.eq_of_le_of_finrank_eq hspan_le (by rw [finrank_span_pair_eq_two hfg, hker_dim])
  rw [heq, LinearMap.mem_ker]
  ext x
  exact hh x.1 x.2

private lemma linear_three_l1_min_breakpoint (c α : Fin 3 → ℝ)
    (hα : ∃ m : Fin 3, α m ≠ 0) :
    ∃ l : Fin 3, α l ≠ 0 ∧ ∑ m : Fin 3, |c m + (-c l / α l) * α m| ≤ ∑ m : Fin 3, |c m| := by
  let g : ℝ → ℝ := fun s ↦ ∑ m : Fin 3, |c m + s * α m|
  obtain ⟨m₀, hm₀⟩ := hα
  have hm₀_pos : 0 < |α m₀| := abs_pos.2 hm₀
  let R : ℝ := (g 0 + |c m₀| + 1) / |α m₀|
  have hR_pos : 0 < R := by
    have hg0 : 0 ≤ g 0 := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    positivity
  have hcomp : IsCompact (Set.Icc (-R) R) := isCompact_Icc
  have hne : (Set.Icc (-R) R).Nonempty := ⟨0, by linarith, by linarith⟩
  have hg_cont : Continuous g := by fun_prop
  obtain ⟨s₀, _, hs₀_min⟩ := hcomp.exists_isMinOn hne hg_cont.continuousOn
  have hs₀_global : ∀ s : ℝ, g s₀ ≤ g s := by
    intro s
    by_cases hs : s ∈ Set.Icc (-R) R
    · exact hs₀_min hs
    · have hgt : R < |s| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs
        rcases hs with hs | hs
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; exact hs
      have hterm : |c m₀ + s * α m₀| ≤ g s :=
        Finset.single_le_sum (fun m _ ↦ abs_nonneg (c m + s * α m)) (Finset.mem_univ m₀)
      have hlow : |s| * |α m₀| ≤ |c m₀ + s * α m₀| + |c m₀| := by
        calc |s| * |α m₀| = |s * α m₀| := (abs_mul s (α m₀)).symm
          _ = |(c m₀ + s * α m₀) - c m₀| := by ring_nf
          _ ≤ |c m₀ + s * α m₀| + |c m₀| := abs_sub _ _
      have hR_mul : R * |α m₀| = g 0 + |c m₀| + 1 := div_mul_cancel₀ _ hm₀_pos.ne'
      have h0_mem : (0 : ℝ) ∈ Set.Icc (-R) R := ⟨by linarith, by linarith⟩
      have hs₀_le0 : g s₀ ≤ g 0 := hs₀_min h0_mem
      have hmul_lt : R * |α m₀| < |s| * |α m₀| := mul_lt_mul_of_pos_right hgt hm₀_pos
      linarith
  by_cases hbreak : ∃ l : Fin 3, α l ≠ 0 ∧ c l + s₀ * α l = 0
  · obtain ⟨l, hl_ne, hl_zero⟩ := hbreak
    refine ⟨l, hl_ne, ?_⟩
    have hs₀_eq : -c l / α l = s₀ := by
      field_simp [hl_ne]
      linarith
    simpa [g, hs₀_eq] using hs₀_global 0
  · push Not at hbreak
    let T : Finset (Fin 3) := Finset.univ.filter fun m : Fin 3 ↦ α m ≠ 0
    have hm₀T : m₀ ∈ T := Finset.mem_filter.2 ⟨Finset.mem_univ m₀, hm₀⟩
    let d : Fin 3 → ℝ := fun m ↦ |s₀ + c m / α m|
    obtain ⟨l, hlT, hl_min⟩ := Finset.exists_min_image T d ⟨m₀, hm₀T⟩
    have hl_ne : α l ≠ 0 := (Finset.mem_filter.1 hlT).2
    let δ : ℝ := d l
    have hδ_pos : 0 < δ := by
      rw [show δ = |s₀ + c l / α l| from rfl, abs_pos]
      intro h0
      have : c l + s₀ * α l = α l * (s₀ + c l / α l) := by
        field_simp [hl_ne]
        ring
      rw [h0, mul_zero] at this
      exact hbreak l hl_ne this
    let σ : Fin 3 → ℝ := fun m ↦ if 0 ≤ c m + s₀ * α m then 1 else -1
    have haff : ∀ s ∈ Set.Icc (s₀ - δ) (s₀ + δ),
        g s = (∑ m : Fin 3, σ m * c m) + s * (∑ m : Fin 3, σ m * α m) := by
      intro s hs
      have hterm : ∀ m : Fin 3, |c m + s * α m| = σ m * (c m + s * α m) := by
        intro m
        by_cases hm : α m = 0
        · dsimp only [σ]
          split_ifs with h0
          · simpa [hm] using abs_of_nonneg h0
          · simpa [hm] using abs_of_neg (lt_of_not_ge h0)
        · have hmT : m ∈ T := Finset.mem_filter.2 ⟨Finset.mem_univ m, hm⟩
          have hdm : δ ≤ |s₀ + c m / α m| := hl_min m hmT
          have hdiff_s : |s - s₀| ≤ δ := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
          have hmul_le : |(s - s₀) * α m| ≤ |c m + s₀ * α m| := by
            calc |(s - s₀) * α m| = |s - s₀| * |α m| := abs_mul _ _
              _ ≤ |s₀ + c m / α m| * |α m| :=
                  mul_le_mul_of_nonneg_right (hdiff_s.trans hdm) (abs_nonneg _)
              _ = |(s₀ + c m / α m) * α m| := (abs_mul _ _).symm
              _ = |c m + s₀ * α m| := by
                  congr 1
                  field_simp [hm]
                  ring
          have hid : c m + s * α m = (c m + s₀ * α m) + (s - s₀) * α m := by ring
          dsimp only [σ]
          split_ifs with h0
          · have hle : -((s - s₀) * α m) ≤ c m + s₀ * α m :=
              (neg_le_abs _).trans (hmul_le.trans (le_of_eq (abs_of_nonneg h0)))
            rw [abs_of_nonneg (by linarith [hid, hle]), one_mul]
          · have hlt0 : c m + s₀ * α m < 0 := lt_of_not_ge h0
            have hle : (s - s₀) * α m ≤ -(c m + s₀ * α m) :=
              (le_abs_self _).trans (hmul_le.trans (le_of_eq (abs_of_neg hlt0)))
            rw [abs_of_nonpos (by linarith [hid, hle])]
            ring
      calc g s = ∑ m : Fin 3, σ m * (c m + s * α m) := Finset.sum_congr rfl fun m _ ↦ hterm m
        _ = (∑ m : Fin 3, σ m * c m) + s * (∑ m : Fin 3, σ m * α m) := by
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun m _ ↦ by ring
    let A : ℝ := ∑ m : Fin 3, σ m * c m
    let B : ℝ := ∑ m : Fin 3, σ m * α m
    have hs0_mem : s₀ ∈ Set.Icc (s₀ - δ) (s₀ + δ) := ⟨by linarith, by linarith⟩
    have hplus_mem : s₀ + δ ∈ Set.Icc (s₀ - δ) (s₀ + δ) := ⟨by linarith, le_rfl⟩
    have hminus_mem : s₀ - δ ∈ Set.Icc (s₀ - δ) (s₀ + δ) := ⟨le_rfl, by linarith⟩
    have hB_nonneg : 0 ≤ δ * B := by
      have := hs₀_global (s₀ + δ)
      rw [haff s₀ hs0_mem, haff (s₀ + δ) hplus_mem] at this
      linarith
    have hB_nonpos : δ * B ≤ 0 := by
      have := hs₀_global (s₀ - δ)
      rw [haff s₀ hs0_mem, haff (s₀ - δ) hminus_mem] at this
      linarith
    have hδB : δ * B = 0 := le_antisymm hB_nonpos hB_nonneg
    have hB0 : B = 0 := (mul_eq_zero.1 hδB).resolve_left hδ_pos.ne'
    refine ⟨l, hl_ne, ?_⟩
    rcases (abs_eq hδ_pos.le).1 (rfl : |s₀ + c l / α l| = δ) with hpos | hneg
    · have hs_eq : -c l / α l = s₀ - δ := by rw [neg_div]; linarith
      have hge : g (s₀ - δ) = g s₀ := by
        rw [haff (s₀ - δ) hminus_mem, haff s₀ hs0_mem]
        simp [B, hB0]
      simpa [g, hs_eq, hge] using hs₀_global 0
    · have hs_eq : -c l / α l = s₀ + δ := by rw [neg_div]; linarith
      have hge : g (s₀ + δ) = g s₀ := by
        rw [haff (s₀ + δ) hplus_mem, haff s₀ hs0_mem]
        simp [B, hB0]
      simpa [g, hs_eq, hge] using hs₀_global 0

private lemma convexHull_pm_two_repr {E : Type*} [AddCommGroup E] [Module ℝ E]
    (e : Fin 3 → E) {x : E}
    (hx : x ∈ convexHull ℝ (Set.range fun p : Fin 3 × Bool ↦
      if p.2 then (2 : ℝ) • e p.1 else -((2 : ℝ) • e p.1))) :
    ∃ c : Fin 3 → ℝ, ∑ m : Fin 3, |c m| ≤ 1 ∧ ∑ m : Fin 3, (2 * c m) • e m = x := by
  obtain ⟨ι, _, w, z, hw0, hw1, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.1 hx
  choose p hp using hz
  let c : Fin 3 → ℝ := fun m ↦ ∑ i : ι with (p i).1 = m, if (p i).2 then w i else -w i
  refine ⟨c, ?_, ?_⟩
  · calc ∑ m : Fin 3, |c m|
        ≤ ∑ m : Fin 3, ∑ i : ι with (p i).1 = m, |(if (p i).2 then w i else -w i)| :=
            Finset.sum_le_sum fun m _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ = ∑ m : Fin 3, ∑ i : ι with (p i).1 = m, w i := by
            refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            split_ifs <;> simp [abs_of_nonneg (hw0 i)]
      _ = ∑ i : ι, w i :=
            Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
              (t := (Finset.univ : Finset (Fin 3))) (g := fun i ↦ (p i).1)
              (fun _ _ ↦ Finset.mem_univ _) w
      _ = 1 := hw1
  · have hterm : ∀ m : Fin 3, (2 * c m) • e m = ∑ i : ι with (p i).1 = m, w i • z i := by
      intro m
      have h2c : (2 * c m) • e m = c m • ((2 : ℝ) • e m) := by rw [mul_comm, mul_smul]
      rw [h2c, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hpm : (p i).1 = m := (Finset.mem_filter.1 hi).2
      rw [← hp i]
      dsimp only
      rw [hpm]
      split_ifs <;> simp [neg_smul, smul_neg]
    simp_rw [hterm]
    rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (t := (Finset.univ : Finset (Fin 3))) (g := fun i ↦ (p i).1)
      (fun _ _ ↦ Finset.mem_univ _)]
    exact hsum

private lemma eRestr_three_notMem_convexHull
    {f g : PiLp 1 (fun _ : Fin 4 ↦ ℝ)} (hfg : LinearIndependent ℝ ![f, g])
    (hk : ∀ l : Fin 4, l ≠ 3 → 3 * |deltaEntry f g l 3| < ‖deltaVec f g l‖) :
    let V := dualAnnihilatorKer f g
    let eRestr : Fin 4 → StrongDual ℝ V :=
      fun i ↦ (PiLp.proj ∞ (fun _ : Fin 4 ↦ ℝ) i).comp V.subtypeL
    let Spts : Set (StrongDual ℝ V) :=
      Set.range fun p : Fin 3 × Bool ↦
        if p.2 then (2 : ℝ) • eRestr p.1.castSucc else -((2 : ℝ) • eRestr p.1.castSucc)
    eRestr 3 ∉ convexHull ℝ Spts := by
  intro V eRestr Spts hmem
  have hV_dim : Module.finrank ℝ V = 2 := finrank_dualAnnihilatorKer_of_linearIndependent hfg
  have heRestr_apply : ∀ (i : Fin 4) (x : V), eRestr i x = x.1 i := fun _ _ ↦ rfl
  obtain ⟨c, hc_abs, he3_eq⟩ := convexHull_pm_two_repr (fun m : Fin 3 ↦ eRestr m.castSucc) hmem
  have hnot_lin : ¬ LinearIndependent ℝ (fun m : Fin 3 ↦ eRestr m.castSucc) := by
    intro hlin
    have hcard := hlin.fintype_card_le_finrank
    have hdual_dim : Module.finrank ℝ (StrongDual ℝ V) = 2 := by
      rw [(LinearMap.toContinuousLinearMap : Module.Dual ℝ V ≃ₗ[ℝ] StrongDual ℝ V).symm.finrank_eq,
        Subspace.dual_finrank_eq, hV_dim]
    rw [hdual_dim, Fintype.card_fin] at hcard
    omega
  rw [Fintype.not_linearIndependent_iff] at hnot_lin
  obtain ⟨α, hα_sum, hα_ne⟩ := hnot_lin
  obtain ⟨l, hl_ne, hc'_le⟩ := linear_three_l1_min_breakpoint c α hα_ne
  let sstar : ℝ := -c l / α l
  let c' : Fin 3 → ℝ := fun m ↦ c m + sstar * α m
  have hc'l : c' l = 0 := by
    dsimp [c', sstar]
    field_simp [hl_ne]
    ring
  have hc'_sum : ∑ m : Fin 3, |c' m| ≤ 1 := hc'_le.trans hc_abs
  have he3_eq' : ∑ m : Fin 3, (2 * c' m) • eRestr m.castSucc = eRestr 3 := by
    have hzero : ∑ m : Fin 3, (2 * sstar * α m) • eRestr m.castSucc = 0 := by
      have : ∑ m : Fin 3, (2 * sstar * α m) • eRestr m.castSucc =
          (2 * sstar) • ∑ m : Fin 3, α m • eRestr m.castSucc := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [smul_smul]
      rw [this, hα_sum, smul_zero]
    calc ∑ m : Fin 3, (2 * c' m) • eRestr m.castSucc
        = ∑ m : Fin 3, ((2 * c m) • eRestr m.castSucc +
            (2 * sstar * α m) • eRestr m.castSucc) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [← add_smul]
          congr 1
          dsimp [c']
          ring
      _ = (∑ m : Fin 3, (2 * c m) • eRestr m.castSucc) +
            (∑ m : Fin 3, (2 * sstar * α m) • eRestr m.castSucc) := Finset.sum_add_distrib
      _ = eRestr 3 := by rw [he3_eq, hzero, add_zero]
  let h : PiLp 1 (fun _ : Fin 4 ↦ ℝ) := WithLp.toLp 1 fun r : Fin 4 ↦
    if hr : r.1 < 3 then -(2 * c' ⟨r.1, hr⟩) else 1
  have hh_ann : ∀ x ∈ V, l1Pairing h x = 0 := by
    intro x hx
    rw [l1Pairing_apply, Fin.sum_univ_four]
    have h0 : h 0 = -(2 * c' 0) := by simp [h]
    have h1 : h 1 = -(2 * c' 1) := by simp [h]
    have h2 : h 2 = -(2 * c' 2) := by simp [h]
    have h3 : h 3 = 1 := by simp [h]
    have hev := DFunLike.congr_fun he3_eq' ⟨x, hx⟩
    rw [sum_apply, Fin.sum_univ_three] at hev
    simp only [smul_apply, smul_eq_mul, heRestr_apply] at hev
    change 2 * c' 0 * x 0 + 2 * c' 1 * x 1 + 2 * c' 2 * x 2 = x 3 at hev
    rw [h0, h1, h2, h3]
    change -(2 * c' 0) * x 0 + -(2 * c' 1) * x 1 + -(2 * c' 2) * x 2 + 1 * x 3 = 0
    linarith
  have hh_span : h ∈ Submodule.span ℝ {f, g} :=
    mem_span_pair_of_forall_l1Pairing_eq_zero hfg hh_ann
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 hh_span
  have hl4_ne : l.castSucc ≠ 3 := Fin.ne_of_lt l.isLt
  have hdl_ne : deltaVec f g l.castSucc ≠ 0 := by
    have hpos : 0 < ‖deltaVec f g l.castSucc‖ :=
      lt_of_le_of_lt (mul_nonneg (by norm_num) (abs_nonneg _)) (hk l.castSucc hl4_ne)
    exact norm_ne_zero_iff.1 hpos.ne'
  have hhl : h l.castSucc = 0 := by
    have hl3 : (l.castSucc : Fin 4).1 < 3 := l.isLt
    change (if hr : (l.castSucc : Fin 4).1 < 3 then
      -(2 * c' ⟨(l.castSucc : Fin 4).1, hr⟩) else 1) = 0
    split_ifs
    have heq_l : (⟨(l.castSucc : Fin 4).1, hl3⟩ : Fin 3) = l := Fin.ext rfl
    rw [heq_l, hc'l, mul_zero, neg_zero]
  have hab_l : a * f l.castSucc + b * g l.castSucc = 0 := by
    have := congrArg (fun z : PiLp 1 (fun _ : Fin 4 ↦ ℝ) ↦ z l.castSucc) hab
    simpa [hhl] using this
  have hfl_or : f l.castSucc ≠ 0 ∨ g l.castSucc ≠ 0 := by
    by_contra hboth
    push Not at hboth
    have hdz : deltaVec f g l.castSucc = 0 := by
      ext j
      simp [hboth.1, hboth.2]
    exact hdl_ne hdz
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, h = μ • deltaVec f g l.castSucc := by
    rcases hfl_or with hfl | hgl
    · refine ⟨b / f l.castSucc, ?_⟩
      rw [← hab]
      ext j
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, deltaVec_apply]
      field_simp [hfl]
      linear_combination f j * hab_l
    · refine ⟨-a / g l.castSucc, ?_⟩
      rw [← hab]
      ext j
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, deltaVec_apply]
      field_simp [hgl]
      linear_combination g j * hab_l
  have h3_eq : μ * deltaEntry f g l.castSucc 3 = 1 := by
    have h3 := congrArg (fun z : PiLp 1 (fun _ : Fin 4 ↦ ℝ) ↦ z 3) hμ
    have hh3 : h 3 = 1 := by simp [h]
    rw [hh3, PiLp.smul_apply, smul_eq_mul, ← deltaEntry_eq_deltaVec_apply] at h3
    exact h3.symm
  have hμ_abs : |μ| * |deltaEntry f g l.castSucc 3| = 1 := by
    rw [← abs_mul, h3_eq, abs_one]
  have hμ_pos : 0 < |μ| := by
    by_contra hle
    have h0 : |μ| = 0 := le_antisymm (not_lt.1 hle) (abs_nonneg μ)
    rw [h0, zero_mul] at hμ_abs
    norm_num at hμ_abs
  have hh_norm_le : ‖h‖ ≤ 3 := by
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_four]
    have h0 : |h 0| = 2 * |c' 0| := by simp [h, abs_mul]
    have h1 : |h 1| = 2 * |c' 1| := by simp [h, abs_mul]
    have h2 : |h 2| = 2 * |c' 2| := by simp [h, abs_mul]
    have h3 : |h 3| = 1 := by simp [h]
    simp only [Real.norm_eq_abs, h0, h1, h2, h3]
    rw [Fin.sum_univ_three] at hc'_sum
    linarith
  have hh_norm_gt : 3 < ‖h‖ := by
    rw [hμ, norm_smul, Real.norm_eq_abs]
    calc (3 : ℝ) = |μ| * (3 * |deltaEntry f g l.castSucc 3|) := by
          rw [← mul_assoc, mul_comm |μ| 3, mul_assoc, hμ_abs, mul_one]
      _ < |μ| * ‖deltaVec f g l.castSucc‖ :=
          mul_lt_mul_of_pos_left (hk l.castSucc hl4_ne) hμ_pos
  linarith

private lemma lem1_at_three {f g : PiLp 1 (fun _ : Fin 4 ↦ ℝ)}
    (hfg : LinearIndependent ℝ ![f, g])
    (hk : ∀ l : Fin 4, l ≠ 3 → 3 * |deltaEntry f g l 3| < ‖deltaVec f g l‖) :
    ∃ v ∈ dualAnnihilatorKer f g, |v 3| = 1 ∧ ∀ i : Fin 4, i ≠ 3 → |v i| ≤ 1 / 2 := by
  let V := dualAnnihilatorKer f g
  let eRestr : Fin 4 → StrongDual ℝ V := fun i ↦
    (PiLp.proj ∞ (fun _ : Fin 4 ↦ ℝ) i).comp V.subtypeL
  have heRestr_apply : ∀ (i : Fin 4) (x : V), eRestr i x = x.1 i := fun _ _ ↦ rfl
  let W : Submodule ℝ (StrongDual ℝ V) :=
    Submodule.span ℝ {eRestr 0, eRestr 1, eRestr 2}
  by_cases hW : W = ⊤
  · let Spts : Set (StrongDual ℝ V) :=
      Set.range fun p : Fin 3 × Bool ↦
        if p.2 then (2 : ℝ) • eRestr p.1.castSucc else -((2 : ℝ) • eRestr p.1.castSucc)
    let C : Set (StrongDual ℝ V) := convexHull ℝ Spts
    have hnot_mem : eRestr 3 ∉ C := eRestr_three_notMem_convexHull hfg hk
    have hC_conv : Convex ℝ C := convex_convexHull ℝ Spts
    have hC_closed : IsClosed C := (Set.finite_range _).isClosed_convexHull ℝ
    obtain ⟨φ, u, hφ_lt, hC_gt⟩ := geometric_hahn_banach_point_closed hC_conv hC_closed hnot_mem
    obtain ⟨x, hx⟩ :=
      TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional (𝕜 := ℝ) (E := V) (-φ)
    have hx_sep : ∀ y ∈ C, y x < eRestr 3 x := by
      intro y hy
      rw [show y x = (-φ) y from by rw [← hx]; rfl,
        show eRestr 3 x = (-φ) (eRestr 3) from by rw [← hx]; rfl]
      simp only [neg_apply]
      linarith [hφ_lt, hC_gt y hy]
    have hcoord_lt : ∀ m : Fin 3, 2 * |x.1 m.castSucc| < x.1 3 := by
      intro m
      have hpos_mem : (2 : ℝ) • eRestr m.castSucc ∈ C := by
        simpa using subset_convexHull ℝ Spts ⟨(m, true), rfl⟩
      have hneg_mem : -((2 : ℝ) • eRestr m.castSucc) ∈ C := by
        simpa using subset_convexHull ℝ Spts ⟨(m, false), rfl⟩
      have hpos_lt := hx_sep _ hpos_mem
      have hneg_lt := hx_sep _ hneg_mem
      simp only [smul_apply, neg_apply, smul_eq_mul, heRestr_apply] at hpos_lt hneg_lt
      rcases abs_choice (x.1 m.castSucc) with hpos | hneg
      · rw [hpos]; exact hpos_lt
      · rw [hneg]; linarith
    have hx3_pos : 0 < x.1 3 := by
      linarith [hcoord_lt 0, abs_nonneg (x.1 (0 : Fin 3).castSucc)]
    refine ⟨(x.1 3)⁻¹ • x.1, V.smul_mem (x.1 3)⁻¹ x.2, ?_, ?_⟩
    · rw [PiLp.smul_apply, smul_eq_mul, inv_mul_cancel₀ hx3_pos.ne', abs_one]
    · intro i hi3
      have hi_lt : i.1 < 3 := by omega
      have hcm := hcoord_lt ⟨i.1, hi_lt⟩
      rw [show (⟨i.1, hi_lt⟩ : Fin 3).castSucc = i from Fin.ext rfl] at hcm
      rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hx3_pos),
        inv_mul_le_iff₀ hx3_pos]
      linarith
  · let W_dual : Submodule ℝ (StrongDual ℝ V) := W
    have hann_ne : W_dual.dualAnnihilator ≠ ⊥ := by
      intro hbot
      have hsum := Subspace.finrank_add_finrank_dualAnnihilator_eq W_dual
      rw [hbot, finrank_bot, add_zero] at hsum
      exact hW (Submodule.eq_top_of_finrank_eq hsum)
    obtain ⟨χ, hχ_mem, hχ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hann_ne
    let χc : StrongDual ℝ (StrongDual ℝ V) := χ.toContinuousLinearMap
    obtain ⟨x, hx⟩ :=
      TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional (𝕜 := ℝ) (E := V) χc
    have hx_zero : ∀ m : Fin 3, x.1 m.castSucc = 0 := by
      intro m
      have hm_mem : eRestr m.castSucc ∈ W_dual := Submodule.subset_span (by fin_cases m <;> simp)
      have heval : χ (eRestr m.castSucc) = 0 := (Submodule.mem_dualAnnihilator χ).1 hχ_mem _ hm_mem
      have hx_app : χc (eRestr m.castSucc) = eRestr m.castSucc x := by rw [← hx]; rfl
      rw [← heRestr_apply m.castSucc x, ← hx_app]
      exact heval
    have hx_ne : x ≠ 0 := fun h0 ↦ hχ_ne <| by
      ext φ
      have hx_app : χc φ = φ x := by rw [← hx]; rfl
      change χc φ = 0
      rw [hx_app, h0, map_zero]
    have hx3_ne : x.1 3 ≠ 0 := fun h3 ↦ hx_ne <| Subtype.ext <| by
      ext i; fin_cases i <;> first | exact hx_zero 0 | exact hx_zero 1 | exact hx_zero 2 | exact h3
    refine ⟨(|x.1 3|)⁻¹ • x.1, V.smul_mem (|x.1 3|)⁻¹ x.2, ?_, ?_⟩
    · rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 (abs_pos.2 hx3_ne)),
        inv_mul_cancel₀ (abs_ne_zero.2 hx3_ne)]
    · intro i hi3
      have hi_lt : i.1 < 3 := by omega
      have hxi : x.1 i = 0 := by simpa [Fin.ext_iff] using hx_zero ⟨i.1, hi_lt⟩
      rw [PiLp.smul_apply, smul_eq_mul, hxi, mul_zero, abs_zero]
      norm_num

/-- **Singleton good set extraction**: if `f, g ∈ ℓ_1^4(ℝ)` are linearly independent and
`k : Fin 4` satisfies `3 * |deltaEntry f g l k| < ‖deltaVec f g l‖` for every `l ≠ k`, then there
exists `v ∈ dualAnnihilatorKer f g` with `|v k| = 1` and `|v i| ≤ 1 / 2` for all `i ≠ k`. -/
theorem exists_mem_ker_abs_eq_one_of_three_mul_abs_lt
    {f g : PiLp 1 (fun _ : Fin 4 ↦ ℝ)} (hfg : LinearIndependent ℝ ![f, g]) (k : Fin 4)
    (hk : ∀ l : Fin 4, l ≠ k → 3 * |deltaEntry f g l k| < ‖deltaVec f g l‖) :
    ∃ v ∈ dualAnnihilatorKer f g, |v k| = 1 ∧ ∀ i : Fin 4, i ≠ k → |v i| ≤ 1 / 2 := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap k 3
  let T : PiLp 1 (fun _ : Fin 4 ↦ ℝ) ≃ₗᵢ[ℝ] PiLp 1 (fun _ : Fin 4 ↦ ℝ) :=
    LinearIsometryEquiv.piLpCongrLeft 1 ℝ ℝ σ
  let f' : PiLp 1 (fun _ : Fin 4 ↦ ℝ) := T f
  let g' : PiLp 1 (fun _ : Fin 4 ↦ ℝ) := T g
  have hT_apply : ∀ (u : PiLp 1 (fun _ : Fin 4 ↦ ℝ)) (i : Fin 4), T u i = u (σ i) := by
    intro u i
    change u (σ.symm i) = u (σ i)
    rw [Equiv.symm_swap]
  have hfg' : LinearIndependent ℝ ![f', g'] := by
    have hcomp : ![f', g'] = T.toLinearMap ∘ ![f, g] := by
      ext i j
      fin_cases i <;> rfl
    rw [hcomp]
    exact hfg.map' T.toLinearMap (LinearMap.ker_eq_bot.2 T.injective)
  have hk' : ∀ l : Fin 4, l ≠ 3 → 3 * |deltaEntry f' g' l 3| < ‖deltaVec f' g' l‖ := by
    intro l hl3
    have hσl : σ l ≠ k := by
      intro h
      apply hl3
      have := congrArg σ h
      simpa [σ] using this
    have hentry : deltaEntry f' g' l 3 = deltaEntry f g (σ l) k := by
      simp only [deltaEntry_def, f', g', hT_apply, σ, Equiv.swap_apply_right]
    have hnorm : ‖deltaVec f' g' l‖ = ‖deltaVec f g (σ l)‖ := by
      rw [norm_deltaVec_eq_sum, norm_deltaVec_eq_sum]
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
        (Equiv.sum_comp σ fun j ↦ |deltaEntry f g (σ l) j|)
      simp only [deltaEntry_def, f', g', hT_apply]
    rw [hentry, hnorm]
    exact hk (σ l) hσl
  obtain ⟨v', hv'_mem, hv'3, hv'_out⟩ := lem1_at_three hfg' hk'
  let v : PiLp ∞ (fun _ : Fin 4 ↦ ℝ) := WithLp.toLp ∞ fun i ↦ v' (σ i)
  have hv_mem : v ∈ dualAnnihilatorKer f g := by
    rw [mem_dualAnnihilatorKer_iff] at hv'_mem ⊢
    constructor
    · rw [l1Pairing_apply]
      have hs : ∑ i : Fin 4, f i * v i = ∑ j : Fin 4, f' j * v' j := by
        refine (Equiv.sum_comp σ fun i ↦ f i * v i).symm.trans ?_
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hσj : σ (σ j) = j := Equiv.swap_apply_self k 3 j
        simp only [f', hT_apply, v, hσj]
      rw [hs, ← l1Pairing_apply f' v']
      exact hv'_mem.1
    · rw [l1Pairing_apply]
      have hs : ∑ i : Fin 4, g i * v i = ∑ j : Fin 4, g' j * v' j := by
        refine (Equiv.sum_comp σ fun i ↦ g i * v i).symm.trans ?_
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hσj : σ (σ j) = j := Equiv.swap_apply_self k 3 j
        simp only [g', hT_apply, v, hσj]
      rw [hs, ← l1Pairing_apply g' v']
      exact hv'_mem.2
  refine ⟨v, hv_mem, ?_, ?_⟩
  · simpa [v, σ] using hv'3
  · intro i hik
    have hσi : σ i ≠ 3 := by
      intro h
      apply hik
      have := congrArg σ h
      simpa [σ] using this
    simpa [v] using hv'_out (σ i) hσi

private lemma pair_zero_case_of_deltaEntry_eq_zero
    {f g : PiLp 1 (fun _ : Fin 4 ↦ ℝ)} {i j : Fin 4} (hij : i ≠ j)
    (h0 : deltaEntry f g i j = 0) :
    ∃ v ∈ dualAnnihilatorKer f g, ‖v‖ = 1 ∧
      ∀ l : Fin 4, l ∉ ({i, j} : Finset (Fin 4)) → |v l| ≤ 1 / 2 := by
  classical
  rw [deltaEntry_def] at h0
  have hfg_eq : f i * g j = g i * f j := sub_eq_zero.1 h0
  obtain ⟨v₀, hv₀_mem, hv₀_ne, hv₀_out⟩ :
      ∃ v₀ ∈ dualAnnihilatorKer f g, v₀ ≠ 0 ∧
        ∀ l : Fin 4, l ∉ ({i, j} : Finset (Fin 4)) → v₀ l = 0 := by
    by_cases hfi : f i = 0 ∧ f j = 0
    · by_cases hgi : g i = 0 ∧ g j = 0
      · refine ⟨PiLp.single ∞ i (1 : ℝ), ?_, ?_, ?_⟩
        · simp [mem_dualAnnihilatorKer_iff, hfi.1, hgi.1]
        · intro hz
          have := congrArg (fun x : PiLp ∞ (fun _ : Fin 4 ↦ ℝ) ↦ x i) hz
          simp at this
        · intro l hl
          have hli : l ≠ i := fun h ↦ hl (by simp [h])
          simp [hli]
      · let v₀ : PiLp ∞ (fun _ : Fin 4 ↦ ℝ) :=
          g j • PiLp.single ∞ i (1 : ℝ) - g i • PiLp.single ∞ j (1 : ℝ)
        refine ⟨v₀, ?_, ?_, ?_⟩
        · rw [mem_dualAnnihilatorKer_iff]
          constructor
          · rw [map_sub, map_smul, map_smul, l1Pairing_single, l1Pairing_single, hfi.1, hfi.2]
            ring
          · rw [map_sub, map_smul, map_smul, l1Pairing_single, l1Pairing_single]
            ring
        · intro hz
          apply hgi
          have hi := congrArg (fun x : PiLp ∞ (fun _ : Fin 4 ↦ ℝ) ↦ x i) hz
          have hj := congrArg (fun x : PiLp ∞ (fun _ : Fin 4 ↦ ℝ) ↦ x j) hz
          simp only [v₀, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
            PiLp.zero_apply, hij, hij.symm, ↓reduceIte, mul_one, mul_zero, sub_zero,
            zero_sub, neg_eq_zero] at hi hj
          exact ⟨hj, hi⟩
        · intro l hl
          have hli : l ≠ i := fun h ↦ hl (by simp [h])
          have hlj : l ≠ j := fun h ↦ hl (by simp [h])
          simp [v₀, hli, hlj]
    · let v₀ : PiLp ∞ (fun _ : Fin 4 ↦ ℝ) :=
        f j • PiLp.single ∞ i (1 : ℝ) - f i • PiLp.single ∞ j (1 : ℝ)
      refine ⟨v₀, ?_, ?_, ?_⟩
      · rw [mem_dualAnnihilatorKer_iff]
        constructor
        · rw [map_sub, map_smul, map_smul, l1Pairing_single, l1Pairing_single]
          ring
        · rw [map_sub, map_smul, map_smul, l1Pairing_single, l1Pairing_single]
          dsimp [smul_eq_mul]
          linarith
      · intro hz
        apply hfi
        have hi := congrArg (fun x : PiLp ∞ (fun _ : Fin 4 ↦ ℝ) ↦ x i) hz
        have hj := congrArg (fun x : PiLp ∞ (fun _ : Fin 4 ↦ ℝ) ↦ x j) hz
        simp only [v₀, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
          PiLp.zero_apply, hij, hij.symm, ↓reduceIte, mul_one, mul_zero, sub_zero,
          zero_sub, neg_eq_zero] at hi hj
        exact ⟨hj, hi⟩
      · intro l hl
        have hli : l ≠ i := fun h ↦ hl (by simp [h])
        have hlj : l ≠ j := fun h ↦ hl (by simp [h])
        simp [v₀, hli, hlj]
  have hv₀_norm : ‖v₀‖ ≠ 0 := norm_ne_zero_iff.2 hv₀_ne
  refine ⟨‖v₀‖⁻¹ • v₀, (dualAnnihilatorKer f g).smul_mem ‖v₀‖⁻¹ hv₀_mem, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (norm_pos_iff.2 hv₀_ne)),
      inv_mul_cancel₀ hv₀_norm]
  · intro l hl
    rw [PiLp.smul_apply, smul_eq_mul, hv₀_out l hl, mul_zero, abs_zero]
    norm_num

private lemma span_delta_eq_of_deltaEntry_ne_zero
    {f g : PiLp 1 (fun _ : Fin 4 ↦ ℝ)} (hfg : LinearIndependent ℝ ![f, g])
    {i j : Fin 4} (h0 : deltaEntry f g i j ≠ 0) :
    Submodule.span ℝ {deltaVec f g i, deltaVec f g j} = Submodule.span ℝ {f, g} := by
  have hle : Submodule.span ℝ {deltaVec f g i, deltaVec f g j} ≤ Submodule.span ℝ {f, g} := by
    refine Submodule.span_le.2 ?_
    rintro _ (rfl | rfl)
    · exact deltaVec_mem_span f g i
    · exact deltaVec_mem_span f g j
  have hlin_delta : LinearIndependent ℝ ![deltaVec f g i, deltaVec f g j] := by
    refine Fintype.linearIndependent_iff.2 fun c hc m ↦ ?_
    have hc' : c 0 • deltaVec f g i + c 1 • deltaVec f g j = 0 := by
      simpa [Fin.sum_univ_two] using hc
    have hcj : c 0 = 0 := by
      have hv := congrArg (fun z : PiLp 1 (fun _ : Fin 4 ↦ ℝ) ↦ z j) hc'
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
        ← deltaEntry_eq_deltaVec_apply, deltaEntry_self, mul_zero, add_zero] at hv
      exact (mul_eq_zero.1 hv).resolve_right h0
    have hci : c 1 = 0 := by
      have hv := congrArg (fun z : PiLp 1 (fun _ : Fin 4 ↦ ℝ) ↦ z i) hc'
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
        ← deltaEntry_eq_deltaVec_apply, deltaEntry_self, mul_zero, zero_add] at hv
      have hji : deltaEntry f g j i ≠ 0 := by
        rw [deltaEntry_skew]
        exact neg_ne_zero.2 h0
      exact (mul_eq_zero.1 hv).resolve_right hji
    fin_cases m
    · exact hcj
    · exact hci
  exact Submodule.eq_of_le_of_finrank_eq hle
    (by rw [finrank_span_pair_eq_two hlin_delta, finrank_span_pair_eq_two hfg])

/-- **Pair good set extraction**: if `f, g ∈ ℓ_1^4(ℝ)` are linearly independent and distinct
indices `i ≠ j` satisfy `3 * |deltaEntry f g i j| ≤ ‖deltaVec f g j‖`, then there exists a unit
vector `v ∈ dualAnnihilatorKer f g` with `|v l| ≤ 1 / 2` for all `l ∉ ({i, j} : Finset (Fin 4))`. -/
theorem exists_mem_ker_norm_eq_one_pair_of_three_mul_abs_le
    {f g : PiLp 1 (fun _ : Fin 4 ↦ ℝ)} (hfg : LinearIndependent ℝ ![f, g])
    {i j : Fin 4} (hij : i ≠ j)
    (hbound : 3 * |deltaEntry f g i j| ≤ ‖deltaVec f g j‖) :
    ∃ v ∈ dualAnnihilatorKer f g, ‖v‖ = 1 ∧
      ∀ l : Fin 4, l ∉ ({i, j} : Finset (Fin 4)) → |v l| ≤ 1 / 2 := by
  classical
  by_cases h0 : deltaEntry f g i j = 0
  · exact pair_zero_case_of_deltaEntry_eq_zero hij h0
  · let S_rem : Finset (Fin 4) := Finset.univ \ ({i, j} : Finset (Fin 4))
    have hS_card : S_rem.card = 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_pair hij]
    obtain ⟨k₁, k₂, hk₁₂, hS_eq⟩ := Finset.card_eq_two.1 hS_card
    have hk₁_not : k₁ ∉ ({i, j} : Finset (Fin 4)) := by
      have hk1 : k₁ ∈ S_rem := by rw [hS_eq]; simp
      exact (Finset.mem_sdiff.1 hk1).2
    have hk₂_not : k₂ ∉ ({i, j} : Finset (Fin 4)) := by
      have hk2 : k₂ ∈ S_rem := by rw [hS_eq]; simp
      exact (Finset.mem_sdiff.1 hk2).2
    have hk₁i : k₁ ≠ i := fun h ↦ hk₁_not (by simp [h])
    have hk₁j : k₁ ≠ j := fun h ↦ hk₁_not (by simp [h])
    have hk₂i : k₂ ≠ i := fun h ↦ hk₂_not (by simp [h])
    have hk₂j : k₂ ≠ j := fun h ↦ hk₂_not (by simp [h])
    have hspan_delta_eq := span_delta_eq_of_deltaEntry_ne_zero hfg h0
    have hmem_of_delta : ∀ x : PiLp ∞ (fun _ : Fin 4 ↦ ℝ),
        l1Pairing (deltaVec f g i) x = 0 → l1Pairing (deltaVec f g j) x = 0 →
        x ∈ dualAnnihilatorKer f g := by
      intro x hxi hxj
      have hpair : ∀ y ∈ Submodule.span ℝ {deltaVec f g i, deltaVec f g j},
          l1Pairing y x = 0 := by
        intro y hy
        obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hy
        rw [l1Pairing_add, l1Pairing_smul, l1Pairing_smul]
        simp [hxi, hxj]
      have hf_mem : f ∈ Submodule.span ℝ {deltaVec f g i, deltaVec f g j} := by
        rw [hspan_delta_eq]; exact Submodule.subset_span (Set.mem_insert _ _)
      have hg_mem : g ∈ Submodule.span ℝ {deltaVec f g i, deltaVec f g j} := by
        rw [hspan_delta_eq]; exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
      exact (mem_dualAnnihilatorKer_iff f g x).2 ⟨hpair f hf_mem, hpair g hg_mem⟩
    let U : Fin 4 → PiLp ∞ (fun _ : Fin 4 ↦ ℝ) := fun k ↦
      deltaEntry f g j k • PiLp.single ∞ i (1 : ℝ) -
        deltaEntry f g i k • PiLp.single ∞ j (1 : ℝ) +
        deltaEntry f g i j • PiLp.single ∞ k (1 : ℝ)
    have hU_mem : ∀ k : Fin 4, U k ∈ dualAnnihilatorKer f g := by
      intro k
      refine hmem_of_delta (U k) ?_ ?_
      · simp only [U, map_add, map_sub, map_smul, l1Pairing_single, smul_eq_mul,
          ← deltaEntry_eq_deltaVec_apply, deltaEntry_self]
        ring
      · simp only [U, map_add, map_sub, map_smul, l1Pairing_single, smul_eq_mul,
          ← deltaEntry_eq_deltaVec_apply, deltaEntry_self]
        rw [deltaEntry_skew f g i j]
        ring
    let s₁ : ℝ := if 0 ≤ deltaEntry f g j k₁ then 1 else -1
    let s₂ : ℝ := if 0 ≤ deltaEntry f g j k₂ then 1 else -1
    let v₀ : PiLp ∞ (fun _ : Fin 4 ↦ ℝ) := s₁ • U k₁ + s₂ • U k₂
    have hv₀_mem : v₀ ∈ dualAnnihilatorKer f g :=
      (dualAnnihilatorKer f g).add_mem
        ((dualAnnihilatorKer f g).smul_mem s₁ (hU_mem k₁))
        ((dualAnnihilatorKer f g).smul_mem s₂ (hU_mem k₂))
    have hv₀_i : v₀ i = |deltaEntry f g j k₁| + |deltaEntry f g j k₂| := by
      have hU1i : U k₁ i = deltaEntry f g j k₁ := by simp [U, hij.symm, hk₁i]
      have hU2i : U k₂ i = deltaEntry f g j k₂ := by simp [U, hij.symm, hk₂i]
      simp only [v₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hU1i, hU2i]
      have ha1 : s₁ * deltaEntry f g j k₁ = |deltaEntry f g j k₁| := by
        dsimp [s₁]; split_ifs with h
        · rw [one_mul, abs_of_nonneg h]
        · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
      have ha2 : s₂ * deltaEntry f g j k₂ = |deltaEntry f g j k₂| := by
        dsimp [s₂]; split_ifs with h
        · rw [one_mul, abs_of_nonneg h]
        · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
      rw [ha1, ha2]
    have hnorm_split : ‖deltaVec f g j‖ =
        |deltaEntry f g i j| + |deltaEntry f g j k₁| + |deltaEntry f g j k₂| := by
      rw [norm_deltaVec_eq_sum]
      have huniv : (Finset.univ : Finset (Fin 4)) = {i, j} ∪ S_rem := by
        ext l; simp [S_rem]
      have hdisj : Disjoint ({i, j} : Finset (Fin 4)) S_rem := by
        rw [Finset.disjoint_left]; exact fun l hl hS ↦ (Finset.mem_sdiff.1 hS).2 hl
      rw [huniv, Finset.sum_union hdisj, hS_eq, Finset.sum_pair hij, Finset.sum_pair hk₁₂,
        deltaEntry_self, abs_zero, add_zero, deltaEntry_skew f g j i, abs_neg]
      ring
    have hv₀_i_ge : 2 * |deltaEntry f g i j| ≤ v₀ i := by rw [hv₀_i]; linarith [hbound, hnorm_split]
    have hv₀_norm_ge : 2 * |deltaEntry f g i j| ≤ ‖v₀‖ := by
      calc 2 * |deltaEntry f g i j| ≤ v₀ i := hv₀_i_ge
        _ ≤ |v₀ i| := le_abs_self _
        _ = ‖v₀ i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖v₀‖ := PiLp.norm_apply_le v₀ i
    have hv₀_pos : 0 < ‖v₀‖ := by have := abs_pos.2 h0; linarith
    refine ⟨‖v₀‖⁻¹ • v₀, (dualAnnihilatorKer f g).smul_mem ‖v₀‖⁻¹ hv₀_mem, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hv₀_pos), inv_mul_cancel₀ hv₀_pos.ne']
    · intro l hl
      have hl_mem : l ∈ S_rem := Finset.mem_sdiff.2 ⟨Finset.mem_univ l, hl⟩
      rw [hS_eq] at hl_mem
      have hv₀_l : |v₀ l| = |deltaEntry f g i j| := by
        rcases Finset.mem_insert.1 hl_mem with hl1 | hl2
        · rw [hl1]
          have h1 : U k₁ k₁ = deltaEntry f g i j := by simp [U, hk₁i, hk₁j]
          have h2 : U k₂ k₁ = 0 := by simp [U, hk₁i, hk₁j, hk₁₂]
          rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
            h1, h2, mul_zero, add_zero, abs_mul]
          have hs1 : |s₁| = 1 := by dsimp [s₁]; split_ifs <;> norm_num
          rw [hs1, one_mul]
        · rw [Finset.mem_singleton] at hl2; rw [hl2]
          have h1 : U k₁ k₂ = 0 := by simp [U, hk₂i, hk₂j, hk₁₂.symm]
          have h2 : U k₂ k₂ = deltaEntry f g i j := by simp [U, hk₂i, hk₂j]
          rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
            h1, h2, mul_zero, zero_add, abs_mul]
          have hs2 : |s₂| = 1 := by dsimp [s₂]; split_ifs <;> norm_num
          rw [hs2, one_mul]
      rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hv₀_pos), hv₀_l,
        inv_mul_le_iff₀ hv₀_pos]
      linarith

private lemma fin_four_bad_pairs_dichotomy (P : Finset (Fin 4) → Prop)
    (h : ∀ I J : Finset (Fin 4), Disjoint I J → ¬ P I ∨ ¬ P J) :
    (∃ l : Fin 4, ∀ a b : Fin 4, a ≠ l → b ≠ l → a ≠ b → ¬ P {a, b}) ∨
      (∃ i : Fin 4, ∀ k : Fin 4, k ≠ i → ¬ P {i, k}) := by
  by_contra hcon
  push Not at hcon
  rcases hcon with ⟨h1, h2⟩
  have h01_23 : ¬ P {0, 1} ∨ ¬ P {2, 3} := h {0, 1} {2, 3} (by decide)
  have h02_13 : ¬ P {0, 2} ∨ ¬ P {1, 3} := h {0, 2} {1, 3} (by decide)
  have h03_12 : ¬ P {0, 3} ∨ ¬ P {1, 2} := h {0, 3} {1, 2} (by decide)
  have hsymm : ∀ {a b : Fin 4}, ¬ P {a, b} → ¬ P {b, a} := fun h1 h2 ↦
    h1 (by rwa [Finset.pair_comm])
  rcases h01_23 with n01 | n23 <;> rcases h02_13 with n02 | n13 <;>
      rcases h03_12 with n03 | n12
  · obtain ⟨k, hki, hkP⟩ := h2 0
    fin_cases k <;> (first | exact hki rfl | exact n01 hkP | exact n02 hkP | exact n03 hkP)
  · obtain ⟨a, b, ha, hb, hab, hP⟩ := h1 3
    fin_cases a <;> fin_cases b <;> (first
      | exact ha rfl | exact hb rfl | exact hab rfl
      | exact absurd hP n01 | exact absurd hP (hsymm n01) | exact absurd hP n02
      | exact absurd hP (hsymm n02) | exact absurd hP n12 | exact absurd hP (hsymm n12))
  · obtain ⟨a, b, ha, hb, hab, hP⟩ := h1 2
    fin_cases a <;> fin_cases b <;> (first
      | exact ha rfl | exact hb rfl | exact hab rfl
      | exact absurd hP n01 | exact absurd hP (hsymm n01) | exact absurd hP n13
      | exact absurd hP (hsymm n13) | exact absurd hP n03 | exact absurd hP (hsymm n03))
  · obtain ⟨k, hki, hkP⟩ := h2 1
    fin_cases k <;> (first | exact hsymm n01 hkP | exact hki rfl | exact n12 hkP | exact n13 hkP)
  · obtain ⟨a, b, ha, hb, hab, hP⟩ := h1 1
    fin_cases a <;> fin_cases b <;> (first
      | exact ha rfl | exact hb rfl | exact hab rfl
      | exact absurd hP n23 | exact absurd hP (hsymm n23) | exact absurd hP n02
      | exact absurd hP (hsymm n02) | exact absurd hP n03 | exact absurd hP (hsymm n03))
  · obtain ⟨k, hki, hkP⟩ := h2 2
    fin_cases k <;>
      (first | exact hsymm n02 hkP | exact hsymm n12 hkP | exact hki rfl | exact n23 hkP)
  · obtain ⟨k, hki, hkP⟩ := h2 3
    fin_cases k <;>
      (first | exact hsymm n03 hkP | exact hsymm n13 hkP | exact hsymm n23 hkP | exact hki rfl)
  · obtain ⟨a, b, ha, hb, hab, hP⟩ := h1 0
    fin_cases a <;> fin_cases b <;> (first
      | exact ha rfl | exact hb rfl | exact hab rfl
      | exact absurd hP n23 | exact absurd hP (hsymm n23) | exact absurd hP n13
      | exact absurd hP (hsymm n13) | exact absurd hP n12 | exact absurd hP (hsymm n12))

/-- **Existence of two disjoint good sets for annihilator kernels in `ℓ_∞^4(ℝ)`**: for any
linearly independent `f, g : ℓ_1^4(ℝ)`, there exist disjoint `I, J : Finset (Fin 4)` that are both
good for `dualAnnihilatorKer f g`. -/
theorem exists_disjoint_isGoodSet
    {f g : PiLp 1 (fun _ : Fin 4 ↦ ℝ)} (hfg : LinearIndependent ℝ ![f, g]) :
    ∃ I J : Finset (Fin 4), Disjoint I J ∧
      IsGoodSet (dualAnnihilatorKer f g) I ∧ IsGoodSet (dualAnnihilatorKer f g) J := by
  classical
  let V := dualAnnihilatorKer f g
  by_contra hnone
  have hdisj : ∀ I J : Finset (Fin 4), Disjoint I J → ¬ IsGoodSet V I ∨ ¬ IsGoodSet V J := by
    intro I J hIJ
    by_contra hboth
    push Not at hboth
    exact hnone ⟨I, J, hIJ, hboth.1, hboth.2⟩
  have hbad_pair : ∀ {a b : Fin 4}, a ≠ b → ¬ IsGoodSet V {a, b} →
      ‖deltaVec f g b‖ < 3 * |deltaEntry f g a b| := by
    intro a b hab hbad
    by_contra hle
    push Not at hle
    obtain ⟨v, hv_mem, hv_norm, hv_out⟩ :=
      exists_mem_ker_norm_eq_one_pair_of_three_mul_abs_le hfg hab hle
    exact hbad ((isGoodSet_iff V {a, b}).2 ⟨v, hv_mem, hv_norm, hv_out⟩)
  rcases fin_four_bad_pairs_dichotomy (IsGoodSet V) hdisj with
    ⟨l, hl⟩ | ⟨i, hi⟩
  · have hlt_l : ∀ a : Fin 4, a ≠ l → 3 * |deltaEntry f g a l| < ‖deltaVec f g a‖ := by
      intro a hal
      let S : Finset (Fin 4) := Finset.univ.erase l |>.erase a
      have hS_card : S.card = 2 := by
        have hal' : a ∈ Finset.univ.erase l := Finset.mem_erase.2 ⟨hal, Finset.mem_univ a⟩
        rw [Finset.card_erase_of_mem hal', Finset.card_erase_of_mem (Finset.mem_univ l),
          Finset.card_univ, Fintype.card_fin]
      obtain ⟨b, c, hbc, hS_eq⟩ := Finset.card_eq_two.1 hS_card
      have hb_mem : b ∈ S := by rw [hS_eq]; simp
      have hc_mem : c ∈ S := by rw [hS_eq]; simp
      have hba : b ≠ a := (Finset.mem_erase.1 hb_mem).1
      have hca : c ≠ a := (Finset.mem_erase.1 hc_mem).1
      have hbl : b ≠ l := (Finset.mem_erase.1 (Finset.mem_erase.1 hb_mem).2).1
      have hcl : c ≠ l := (Finset.mem_erase.1 (Finset.mem_erase.1 hc_mem).2).1
      have hbad_ba := hl b a hbl hal hba
      have hbad_ca := hl c a hcl hal hca
      have h1 : ‖deltaVec f g a‖ < 3 * |deltaEntry f g a b| := by
        have h := hbad_pair hba hbad_ba
        rw [deltaEntry_skew f g a b, abs_neg] at h
        exact h
      have h2 : ‖deltaVec f g a‖ < 3 * |deltaEntry f g a c| := by
        have h := hbad_pair hca hbad_ca
        rw [deltaEntry_skew f g a c, abs_neg] at h
        exact h
      have huniv : (Finset.univ : Finset (Fin 4)) = {l, a, b, c} := by
        ext x
        by_cases hxl : x = l
        · simp [hxl]
        · by_cases hxa : x = a
          · simp [hxa]
          · have hxS : x ∈ S :=
              Finset.mem_erase.2 ⟨hxa, Finset.mem_erase.2 ⟨hxl, Finset.mem_univ x⟩⟩
            rw [hS_eq] at hxS
            rcases Finset.mem_insert.1 hxS with rfl | hxc <;> simp_all
      have hsum : ‖deltaVec f g a‖ =
          |deltaEntry f g a l| + |deltaEntry f g a b| + |deltaEntry f g a c| := by
        rw [norm_deltaVec_eq_sum]
        have hnot_l : l ∉ ({a, b, c} : Finset (Fin 4)) := by simp [hal.symm, hbl.symm, hcl.symm]
        have hnot_a : a ∉ ({b, c} : Finset (Fin 4)) := by simp [hba.symm, hca.symm]
        rw [huniv, Finset.sum_insert hnot_l, Finset.sum_insert hnot_a, Finset.sum_pair hbc,
          deltaEntry_self, abs_zero, zero_add]
        ring
      linarith
    obtain ⟨v, hv_mem, hvl, hv_out⟩ := exists_mem_ker_abs_eq_one_of_three_mul_abs_lt hfg l hlt_l
    have hv_norm : ‖v‖ = 1 := by
      refine le_antisymm ?_ ?_
      · rw [PiLp.norm_eq_ciSup]
        refine ciSup_le fun r ↦ ?_
        rw [Real.norm_eq_abs]
        by_cases hrl : r = l
        · rw [hrl, hvl]
        · exact (hv_out r hrl).trans (by norm_num)
      · calc (1 : ℝ) = |v l| := hvl.symm
          _ = ‖v l‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖v‖ := PiLp.norm_apply_le v l
    have hgood_l : IsGoodSet V {l} :=
      (isGoodSet_iff V {l}).2 ⟨v, hv_mem, hv_norm, fun r hr ↦ hv_out r (by simpa using hr)⟩
    let φ : V →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ x.1 l, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hker_ne : LinearMap.ker φ ≠ ⊥ := by
      intro hbot
      have hsum := LinearMap.finrank_range_add_finrank_ker φ
      rw [hbot, finrank_bot, add_zero, finrank_dualAnnihilatorKer_of_linearIndependent hfg] at hsum
      have hle : Module.finrank ℝ (LinearMap.range φ) ≤ 1 := by
        simpa [Module.finrank_self] using (LinearMap.range φ).finrank_le
      omega
    obtain ⟨w₀, hw₀_ker, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hw₀_norm_pos : 0 < ‖w₀.1‖ := norm_pos_iff.2 fun h ↦ hw₀_ne (Subtype.ext h)
    let w : PiLp ∞ (fun _ : Fin 4 ↦ ℝ) := ‖w₀.1‖⁻¹ • w₀.1
    have hw_mem : w ∈ V := V.smul_mem ‖w₀.1‖⁻¹ w₀.2
    have hw_norm : ‖w‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hw₀_norm_pos),
        inv_mul_cancel₀ hw₀_norm_pos.ne']
    have hw_l : w l = 0 := by
      have hl0 : w₀.1 l = 0 := hw₀_ker
      rw [PiLp.smul_apply, smul_eq_mul, hl0, mul_zero]
    have hgood_compl : IsGoodSet V (Finset.univ.erase l) := by
      refine (isGoodSet_iff V _).2 ⟨w, hw_mem, hw_norm, fun r hr ↦ ?_⟩
      have hrl : r = l := by by_contra hne; exact hr (Finset.mem_erase.2 ⟨hne, Finset.mem_univ r⟩)
      rw [hrl, hw_l, abs_zero]; norm_num
    have hdisj_l : Disjoint ({l} : Finset (Fin 4)) (Finset.univ.erase l) :=
      Finset.disjoint_singleton_left.2 (Finset.notMem_erase l Finset.univ)
    exact (hdisj {l} (Finset.univ.erase l) hdisj_l).elim (· hgood_l) (· hgood_compl)
  · have hlt_all : ∀ k : Fin 4, k ≠ i → ‖deltaVec f g i‖ < 3 * |deltaEntry f g i k| := by
      intro k hki
      have hbad_ki : ¬ IsGoodSet V {k, i} := by
        simpa [Finset.pair_comm k i] using hi k hki
      have h := hbad_pair hki hbad_ki
      rw [deltaEntry_skew f g i k, abs_neg] at h
      exact h
    have hsum_lt : ∑ k ∈ Finset.univ.erase i, ‖deltaVec f g i‖ <
        ∑ k ∈ Finset.univ.erase i, 3 * |deltaEntry f g i k| :=
      Finset.sum_lt_sum_of_nonempty (by
        have hcard : (Finset.univ.erase i : Finset (Fin 4)).card = 3 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        exact Finset.card_pos.1 (by omega)) fun k hk ↦ hlt_all k (Finset.mem_erase.1 hk).1
    have hcard_erase : (Finset.univ.erase i : Finset (Fin 4)).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have hLHS : ∑ _k ∈ Finset.univ.erase i, ‖deltaVec f g i‖ = 3 * ‖deltaVec f g i‖ := by
      rw [Finset.sum_const, hcard_erase, nsmul_eq_mul]
      norm_num
    have hRHS : ∑ k ∈ Finset.univ.erase i, 3 * |deltaEntry f g i k| = 3 * ‖deltaVec f g i‖ := by
      rw [← Finset.mul_sum, norm_deltaVec_eq_sum]
      congr 1
      have h := Finset.add_sum_erase Finset.univ (fun k ↦ |deltaEntry f g i k|) (Finset.mem_univ i)
      rw [deltaEntry_self, abs_zero, zero_add] at h
      exact h
    linarith

/-- **Existence of two disjoint good sets for any two-dimensional subspace of `ℓ_∞^4(ℝ)`**:
for any `V : Submodule ℝ (PiLp ∞ (fun _ : Fin 4 ↦ ℝ))` with `Module.finrank ℝ V = 2`, there exist
disjoint `I, J : Finset (Fin 4)` that are both good for `V`. -/
theorem exists_disjoint_isGoodSet_of_finrank_eq_two
    (V : Submodule ℝ (PiLp ∞ (fun _ : Fin 4 ↦ ℝ))) (hV : Module.finrank ℝ V = 2) :
    ∃ I J : Finset (Fin 4), Disjoint I J ∧ IsGoodSet V I ∧ IsGoodSet V J := by
  obtain ⟨f, g, hfg, rfl⟩ := exists_linearIndependent_dualAnnihilatorKer_eq V hV
  exact exists_disjoint_isGoodSet hfg

end FourDimGeometry

/-! ### Column-block extraction for codimension-two projections -/

section CodimTwoBlockBound

/-- **Block-sum lower bound from a good witness vector**: if `P` is a projection onto `V` of
norm at most `1 + ε` (`ε ≥ 0`), and `v ∈ V` satisfies `‖v‖ = 1` and `|v l| ≤ 1 / 2` for all
`l ∉ A`, then some row `k ∈ A` satisfies `1 - ε ≤ ∑ l ∈ A, |P.toPiLpTopMatrix k l|`. -/
theorem exists_mem_block_sum_ge_of_proj
    {N : ℕ} {V : Submodule ℝ (PiLp ∞ (fun _ : Fin N ↦ ℝ))}
    {P : PiLp ∞ (fun _ : Fin N ↦ ℝ) →L[ℝ] PiLp ∞ (fun _ : Fin N ↦ ℝ)}
    (hP_idem : IsIdempotentElem P)
    (hP_range : LinearMap.range P.toLinearMap = V)
    {ε : ℝ} (hε : 0 ≤ ε) (hP_norm : ‖P‖ ≤ 1 + ε)
    {A : Finset (Fin N)} {v : PiLp ∞ (fun _ : Fin N ↦ ℝ)}
    (hv_mem : v ∈ V) (hv_norm : ‖v‖ = 1)
    (hv_out : ∀ l ∉ A, |v l| ≤ 1 / 2) :
    ∃ k ∈ A, 1 - ε ≤ ∑ l ∈ A, |P.toPiLpTopMatrix k l| := by
  classical
  have hN_ne : Nonempty (Fin N) := by
    by_contra hE
    rw [not_nonempty_iff] at hE
    have hv0 : v = 0 := Subsingleton.elim v 0
    rw [hv0, norm_zero] at hv_norm
    norm_num at hv_norm
  obtain ⟨k, hk_norm⟩ : ∃ k : Fin N, ‖v k‖ = ‖v‖ := by
    rw [PiLp.norm_eq_ciSup]
    exact exists_eq_ciSup_of_finite
  have hvk : |v k| = 1 := by
    rw [← Real.norm_eq_abs, hk_norm, hv_norm]
  have hkA : k ∈ A := by
    by_contra hk_not
    linarith [hv_out k hk_not]
  have hPv : P v = v := by
    rw [← hP_range, LinearMap.mem_range] at hv_mem
    obtain ⟨x, hx⟩ := hv_mem
    change P x = v at hx
    rw [← hx]
    change (P * P) x = P x
    rw [hP_idem]
  have hrow_all : ∑ l : Fin N, |P.toPiLpTopMatrix k l| ≤ 1 + ε := by
    have hP0 : 0 ≤ 1 + ε := by linarith
    simpa [Real.norm_eq_abs] using (P.opNorm_piLp_top_le_iff hP0).1 hP_norm k
  have hv_le1 : ∀ l : Fin N, |v l| ≤ 1 := fun l ↦ by
    rw [← Real.norm_eq_abs, ← hv_norm]
    exact PiLp.norm_apply_le v l
  have hsplit : (∑ l : Fin N, |P.toPiLpTopMatrix k l| * |v l|) =
      (∑ l ∈ A, |P.toPiLpTopMatrix k l| * |v l|) +
        (∑ l ∈ Aᶜ, |P.toPiLpTopMatrix k l| * |v l|) :=
    (Finset.sum_add_sum_compl A (fun l ↦ |P.toPiLpTopMatrix k l| * |v l|)).symm
  have hsplit_all : (∑ l : Fin N, |P.toPiLpTopMatrix k l|) =
      (∑ l ∈ A, |P.toPiLpTopMatrix k l|) + (∑ l ∈ Aᶜ, |P.toPiLpTopMatrix k l|) :=
    (Finset.sum_add_sum_compl A (fun l ↦ |P.toPiLpTopMatrix k l|)).symm
  have h1 : 1 ≤ (∑ l ∈ A, |P.toPiLpTopMatrix k l|) +
      (1 / 2 : ℝ) * (∑ l ∈ Aᶜ, |P.toPiLpTopMatrix k l|) := by
    calc (1 : ℝ) = |v k| := hvk.symm
      _ = |P v k| := by rw [hPv]
      _ = |∑ l : Fin N, P.toPiLpTopMatrix k l * v l| := by
          rw [P.apply_eq_sum_toPiLpTopMatrix v k]
      _ ≤ ∑ l : Fin N, |P.toPiLpTopMatrix k l * v l| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ l : Fin N, |P.toPiLpTopMatrix k l| * |v l| := by simp_rw [abs_mul]
      _ = (∑ l ∈ A, |P.toPiLpTopMatrix k l| * |v l|) +
            (∑ l ∈ Aᶜ, |P.toPiLpTopMatrix k l| * |v l|) := hsplit
      _ ≤ (∑ l ∈ A, |P.toPiLpTopMatrix k l| * 1) +
            (∑ l ∈ Aᶜ, |P.toPiLpTopMatrix k l| * (1 / 2 : ℝ)) := by
          gcongr with l hl l hl
          · exact hv_le1 l
          · exact hv_out l (Finset.mem_compl.1 hl)
      _ = (∑ l ∈ A, |P.toPiLpTopMatrix k l|) +
            (1 / 2 : ℝ) * (∑ l ∈ Aᶜ, |P.toPiLpTopMatrix k l|) := by
          simp_rw [mul_one, ← Finset.sum_mul]
          ring
  refine ⟨k, hkA, ?_⟩
  linarith

private lemma exists_two_dim_subspace_of_two_le_finrank
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M : Submodule ℝ E) (hM : 2 ≤ Module.finrank ℝ M) :
    ∃ W : Submodule ℝ E, W ≤ M ∧ Module.finrank ℝ W = 2 := by
  have hM_ne_bot : M ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hM
    omega
  obtain ⟨u₁, hu₁_mem, hu₁_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM_ne_bot
  have hspan1_ne : Submodule.span ℝ {u₁} ≠ M := by
    intro heq
    have h1 : Module.finrank ℝ (Submodule.span ℝ {u₁}) = 1 := finrank_span_singleton hu₁_ne
    rw [heq] at h1
    omega
  have hspan1_le : Submodule.span ℝ {u₁} ≤ M :=
    Submodule.span_le.2 (Set.singleton_subset_iff.2 hu₁_mem)
  obtain ⟨u₂, hu₂_mem, hu₂_not⟩ : ∃ u₂ ∈ M, u₂ ∉ Submodule.span ℝ {u₁} := by
    by_contra hnone
    push Not at hnone
    exact hspan1_ne (le_antisymm hspan1_le fun z hz ↦ hnone z hz)
  refine ⟨Submodule.span ℝ {u₁, u₂}, ?_, ?_⟩
  · refine Submodule.span_le.2 ?_
    rintro z (hz | hz) <;> rw [hz]
    · exact hu₁_mem
    · exact hu₂_mem
  · exact finrank_span_pair_eq_two <| Fintype.linearIndependent_iff.2 fun c hc m ↦ by
      have hc' : c 0 • u₁ + c 1 • u₂ = 0 := by simpa [Fin.sum_univ_two] using hc
      have hc1 : c 1 = 0 := by
        by_contra h1
        apply hu₂_not
        rw [Submodule.mem_span_singleton]
        refine ⟨-(c 1)⁻¹ * c 0, ?_⟩
        have hmul : c 1 • u₂ = -(c 0 • u₁) := eq_neg_of_add_eq_zero_right hc'
        calc (-(c 1)⁻¹ * c 0) • u₁
            = (c 1)⁻¹ • (-(c 0 • u₁)) := by rw [neg_mul, neg_smul, smul_neg, smul_smul]
          _ = (c 1)⁻¹ • (c 1 • u₂) := by rw [hmul]
          _ = u₂ := inv_smul_smul₀ h1 u₂
      have hc0 : c 0 = 0 := by
        have hc0' : c 0 • u₁ = 0 := by simpa [hc1] using hc'
        exact (smul_eq_zero.1 hc0').resolve_right hu₁_ne
      fin_cases m
      · exact hc0
      · exact hc1

private lemma lift_goodSet_to_block {N : ℕ} (hN : 4 ≤ N)
    {V : Submodule ℝ (PiLp ∞ (fun _ : Fin N ↦ ℝ))}
    {P : PiLp ∞ (fun _ : Fin N ↦ ℝ) →L[ℝ] PiLp ∞ (fun _ : Fin N ↦ ℝ)}
    (hP_idem : IsIdempotentElem P) (hP_range : LinearMap.range P.toLinearMap = V)
    {ε : ℝ} (hε : 0 ≤ ε) (hP_norm : ‖P‖ ≤ 1 + ε)
    {G : Finset (Fin N)} (eC : Fin 4 ≃ (Finset.univ \ G : Finset (Fin N)))
    (embC : Fin 4 ↪ Fin N) (hembC : ∀ a : Fin 4, embC a = (eC a).1)
    (π : PiLp ∞ (fun _ : Fin N ↦ ℝ) →ₗ[ℝ] PiLp ∞ (fun _ : Fin 4 ↦ ℝ))
    (hπ : ∀ (x : PiLp ∞ (fun _ : Fin N ↦ ℝ)) (a : Fin 4), π x a = x (eC a).1)
    {W_tilde : Submodule ℝ (PiLp ∞ (fun _ : Fin N ↦ ℝ))} (hW_tilde_le : W_tilde ≤ V)
    (hW_zero : ∀ x ∈ W_tilde, ∀ j ∈ G, x j = 0)
    {W : Submodule ℝ (PiLp ∞ (fun _ : Fin 4 ↦ ℝ))} (hW_le : W ≤ Submodule.map π W_tilde)
    {B₄ : Finset (Fin 4)} (hB₄ : IsGoodSet W B₄) :
    ∃ k ∈ B₄.map embC, 1 - ε ≤ ∑ l ∈ B₄.map embC, |P.toPiLpTopMatrix k l| := by
  classical
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  let Gc : Finset (Fin N) := Finset.univ \ G
  obtain ⟨v₄, hv₄_mem, hv₄_norm, hv₄_out⟩ := (isGoodSet_iff W B₄).1 hB₄
  obtain ⟨v, hv_tilde, hv_eq⟩ := Submodule.mem_map.1 (hW_le hv₄_mem)
  have hv_V : v ∈ V := hW_tilde_le hv_tilde
  have hv_zero_G : ∀ j ∈ G, v j = 0 := hW_zero v hv_tilde
  have hv_compl : ∀ j ∉ G, ∃ a : Fin 4, (eC a).1 = j ∧ v j = v₄ a := by
    intro j hj
    have hjc : j ∈ Gc := Finset.mem_sdiff.2 ⟨Finset.mem_univ j, hj⟩
    let a : Fin 4 := eC.symm ⟨j, hjc⟩
    have ha : (eC a).1 = j := congrArg Subtype.val (eC.apply_symm_apply ⟨j, hjc⟩)
    exact ⟨a, ha, by rw [← ha, ← hπ v a, hv_eq]⟩
  have hv_norm : ‖v‖ = 1 := by
    have hle : ‖v‖ ≤ 1 := by
      rw [PiLp.norm_eq_ciSup]
      refine ciSup_le fun j ↦ ?_
      rw [Real.norm_eq_abs]
      by_cases hj : j ∈ G
      · rw [hv_zero_G j hj, abs_zero]; norm_num
      · obtain ⟨a, _, hval⟩ := hv_compl j hj
        rw [hval, ← Real.norm_eq_abs, ← hv₄_norm]
        exact PiLp.norm_apply_le v₄ a
    have hge : 1 ≤ ‖v‖ := by
      obtain ⟨a, _, hva⟩ := IsGoodSet.exists_index_abs_eq_one hv₄_norm hv₄_out
      have hval : v (eC a).1 = v₄ a := by rw [← hπ v a, hv_eq]
      calc (1 : ℝ) = |v₄ a| := hva.symm
        _ = ‖v (eC a).1‖ := by rw [← hval, Real.norm_eq_abs]
        _ ≤ ‖v‖ := PiLp.norm_apply_le v (eC a).1
    exact le_antisymm hle hge
  have hv_out : ∀ l ∉ B₄.map embC, |v l| ≤ 1 / 2 := by
    intro l hl
    by_cases hlG : l ∈ G
    · rw [hv_zero_G l hlG, abs_zero]; norm_num
    · obtain ⟨a, ha, hval⟩ := hv_compl l hlG
      have ha_not : a ∉ B₄ := fun haB ↦ hl (Finset.mem_map.2 ⟨a, haB, by rw [hembC, ha]⟩)
      rw [hval]
      exact hv₄_out a ha_not
  exact exists_mem_block_sum_ge_of_proj hP_idem hP_range hε hP_norm hv_V hv_norm hv_out

/-- **Column-block bound for codimension-two projections**: for `4 ≤ N`, any codimension-two
subspace `V ⊆ ℓ_∞^N(ℝ)`, and any projection `P` onto `V` with `‖P‖ ≤ 1 + ε` (`ε ≥ 0`),
`P` satisfies `HasColumnBlockBound P (N - 2) ε`. -/
theorem hasColumnBlockBound_of_codim_two_proj
    {N : ℕ} (hN : 4 ≤ N) (V : Submodule ℝ (PiLp ∞ (fun _ : Fin N ↦ ℝ)))
    (hV : Module.finrank ℝ V + 2 = N)
    (P : PiLp ∞ (fun _ : Fin N ↦ ℝ) →L[ℝ] PiLp ∞ (fun _ : Fin N ↦ ℝ))
    (hP_idem : IsIdempotentElem P)
    (hP_range : LinearMap.range P.toLinearMap = V)
    {ε : ℝ} (hε : 0 ≤ ε) (hP_norm : ‖P‖ ≤ 1 + ε) :
    HasColumnBlockBound P (N - 2) ε := by
  classical
  let Sgood : Finset (Fin N) :=
    Finset.univ.filter fun i : Fin N ↦ 1 - ε ≤ |P.toPiLpTopMatrix i i|
  have hcard_ge : N - 4 ≤ Sgood.card := by
    simpa [Sgood] using card_diag_ge_one_sub_eps_of_proj V hV P hP_idem hP_range hε hP_norm
  obtain ⟨G, hGS, hG_card⟩ := Finset.exists_subset_card_eq hcard_ge
  let Gc : Finset (Fin N) := Finset.univ \ G
  have hGc_card : Gc.card = 4 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ G), Finset.card_univ,
      Fintype.card_fin, hG_card]
    omega
  let eG : Fin (N - 4) ≃ G := ((Finset.equivFin G).trans (finCongr hG_card)).symm
  let eC : Fin 4 ≃ Gc := ((Finset.equivFin Gc).trans (finCongr hGc_card)).symm
  let Φ_G : V →ₗ[ℝ] (G → ℝ) :=
    { toFun := fun x i ↦ x.1 i.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let W_tilde : Submodule ℝ (PiLp ∞ (fun _ : Fin N ↦ ℝ)) :=
    Submodule.map V.subtype (LinearMap.ker Φ_G)
  have hW_tilde_le : W_tilde ≤ V := Submodule.map_subtype_le V (LinearMap.ker Φ_G)
  have hW_zero : ∀ x ∈ W_tilde, ∀ j ∈ G, x j = 0 := by
    rintro x hx j hj
    obtain ⟨y, hy_ker, rfl⟩ := Submodule.mem_map.1 hx
    exact congrArg (fun u : G → ℝ ↦ u ⟨j, hj⟩) (LinearMap.mem_ker.1 hy_ker)
  have hW_tilde_dim : 2 ≤ Module.finrank ℝ W_tilde := by
    have hsum := LinearMap.finrank_range_add_finrank_ker Φ_G
    have hV_dim : Module.finrank ℝ V = N - 2 := by omega
    have hrange_le : Module.finrank ℝ (LinearMap.range Φ_G) ≤ N - 4 := by
      calc Module.finrank ℝ (LinearMap.range Φ_G)
          ≤ Module.finrank ℝ (G → ℝ) := (LinearMap.range Φ_G).finrank_le
        _ = Fintype.card G := Module.finrank_fintype_fun_eq_card ℝ
        _ = N - 4 := by rw [Fintype.card_coe, hG_card]
    have hker_ge : 2 ≤ Module.finrank ℝ (LinearMap.ker Φ_G) := by omega
    rwa [show Module.finrank ℝ W_tilde = Module.finrank ℝ (LinearMap.ker Φ_G) from
      (Submodule.equivMapOfInjective V.subtype V.injective_subtype _).finrank_eq.symm]
  let π : PiLp ∞ (fun _ : Fin N ↦ ℝ) →ₗ[ℝ] PiLp ∞ (fun _ : Fin 4 ↦ ℝ) :=
    { toFun := fun x ↦ WithLp.toLp ∞ fun a : Fin 4 ↦ x (eC a).1
      map_add' := fun _ _ ↦ by ext a; rfl
      map_smul' := fun _ _ ↦ by ext a; rfl }
  have hπ_injOn : ∀ x ∈ W_tilde, π x = 0 → x = 0 := by
    intro x hx hπ0
    ext j
    by_cases hj : j ∈ G
    · exact hW_zero x hx j hj
    · have hjc : j ∈ Gc := Finset.mem_sdiff.2 ⟨Finset.mem_univ j, hj⟩
      let a : Fin 4 := eC.symm ⟨j, hjc⟩
      have ha : (eC a).1 = j := congrArg Subtype.val (eC.apply_symm_apply ⟨j, hjc⟩)
      simpa [π, ha] using congrArg (fun z : PiLp ∞ (fun _ : Fin 4 ↦ ℝ) ↦ z a) hπ0
  let W4_all : Submodule ℝ (PiLp ∞ (fun _ : Fin 4 ↦ ℝ)) := Submodule.map π W_tilde
  have hW4_all_dim : 2 ≤ Module.finrank ℝ W4_all := by
    let π_res : W_tilde →ₗ[ℝ] PiLp ∞ (fun _ : Fin 4 ↦ ℝ) := π.comp W_tilde.subtype
    have hπ_inj : Function.Injective π_res := by
      rw [injective_iff_map_eq_zero]; exact fun x hx ↦ Subtype.ext (hπ_injOn x.1 x.2 hx)
    have hrange_eq : LinearMap.range π_res = W4_all := by
      ext y; exact ⟨fun ⟨⟨x, hx⟩, h⟩ ↦ ⟨x, hx, h⟩, fun ⟨x, hx, h⟩ ↦ ⟨⟨x, hx⟩, h⟩⟩
    rw [← hrange_eq, LinearMap.finrank_range_of_inj hπ_inj]
    exact hW_tilde_dim
  obtain ⟨W, hW_le, hW_dim⟩ := exists_two_dim_subspace_of_two_le_finrank W4_all hW4_all_dim
  obtain ⟨I₄, J₄, hIJ₄, hI₄_good, hJ₄_good⟩ := exists_disjoint_isGoodSet_of_finrank_eq_two W hW_dim
  let embC : Fin 4 ↪ Fin N :=
    ⟨fun a ↦ (eC a).1, fun a b hab ↦ eC.injective (Subtype.ext hab)⟩
  let I : Finset (Fin N) := I₄.map embC
  let J : Finset (Fin N) := J₄.map embC
  have hI_sub : I ⊆ Gc := fun l hl ↦ by obtain ⟨a, _, rfl⟩ := Finset.mem_map.1 hl; exact (eC a).2
  have hJ_sub : J ⊆ Gc := fun l hl ↦ by obtain ⟨a, _, rfl⟩ := Finset.mem_map.1 hl; exact (eC a).2
  have hIJ : Disjoint I J := (Finset.disjoint_map embC).2 hIJ₄
  obtain ⟨k₁, hk₁_mem, hk₁_sum⟩ := lift_goodSet_to_block hN hP_idem hP_range hε hP_norm
    eC embC (fun _ ↦ rfl) π (fun _ _ ↦ rfl) hW_tilde_le hW_zero hW_le hI₄_good
  obtain ⟨k₂, hk₂_mem, hk₂_sum⟩ := lift_goodSet_to_block hN hP_idem hP_range hε hP_norm
    eC embC (fun _ ↦ rfl) π (fun _ _ ↦ rfl) hW_tilde_le hW_zero hW_le hJ₄_good
  let A : Fin (N - 2) → Finset (Fin N) := fun r ↦
    if hr : r.1 < N - 4 then {(eG ⟨r.1, hr⟩).1} else if r.1 = N - 4 then I else J
  let k : Fin (N - 2) → Fin N := fun r ↦
    if hr : r.1 < N - 4 then (eG ⟨r.1, hr⟩).1 else if r.1 = N - 4 then k₁ else k₂
  have hA_lt : ∀ {r : Fin (N - 2)} (hr : r.1 < N - 4), A r = {(eG ⟨r.1, hr⟩).1} :=
    fun hr ↦ by dsimp only [A]; split_ifs; rfl
  have hA_eq : ∀ {r : Fin (N - 2)}, ¬ r.1 < N - 4 → r.1 = N - 4 → A r = I :=
    fun _ _ ↦ by dsimp only [A]; split_ifs; rfl
  have hA_gt : ∀ {r : Fin (N - 2)}, ¬ r.1 < N - 4 → r.1 ≠ N - 4 → A r = J :=
    fun _ _ ↦ by dsimp only [A]; split_ifs; rfl
  have hk_lt : ∀ {r : Fin (N - 2)} (hr : r.1 < N - 4), k r = (eG ⟨r.1, hr⟩).1 :=
    fun hr ↦ by dsimp only [k]; split_ifs; rfl
  have hk_eq : ∀ {r : Fin (N - 2)}, ¬ r.1 < N - 4 → r.1 = N - 4 → k r = k₁ :=
    fun _ _ ↦ by dsimp only [k]; split_ifs; rfl
  have hk_gt : ∀ {r : Fin (N - 2)}, ¬ r.1 < N - 4 → r.1 ≠ N - 4 → k r = k₂ :=
    fun _ _ ↦ by dsimp only [k]; split_ifs; rfl
  refine (hasColumnBlockBound_iff P (N - 2) ε).2 ⟨A, k, ?_, ?_, ?_⟩
  · intro r₁ r₂ hr_ne
    by_cases h1 : r₁.1 < N - 4 <;> by_cases h2 : r₂.1 < N - 4
    · rw [hA_lt h1, hA_lt h2, Finset.disjoint_singleton]
      intro heq
      apply hr_ne
      exact Fin.ext (congrArg (fun x : Fin (N - 4) ↦ x.1) (eG.injective (Subtype.ext heq)))
    · have heG_mem : (eG ⟨r₁.1, h1⟩).1 ∈ G := (eG ⟨r₁.1, h1⟩).2
      by_cases h2' : r₂.1 = N - 4
      · rw [hA_lt h1, hA_eq h2 h2', Finset.disjoint_singleton_left]
        exact fun hmem ↦ (Finset.mem_sdiff.1 (hI_sub hmem)).2 heG_mem
      · rw [hA_lt h1, hA_gt h2 h2', Finset.disjoint_singleton_left]
        exact fun hmem ↦ (Finset.mem_sdiff.1 (hJ_sub hmem)).2 heG_mem
    · have heG_mem : (eG ⟨r₂.1, h2⟩).1 ∈ G := (eG ⟨r₂.1, h2⟩).2
      by_cases h1' : r₁.1 = N - 4
      · rw [hA_eq h1 h1', hA_lt h2, Finset.disjoint_singleton_right]
        exact fun hmem ↦ (Finset.mem_sdiff.1 (hI_sub hmem)).2 heG_mem
      · rw [hA_gt h1 h1', hA_lt h2, Finset.disjoint_singleton_right]
        exact fun hmem ↦ (Finset.mem_sdiff.1 (hJ_sub hmem)).2 heG_mem
    · by_cases h1' : r₁.1 = N - 4 <;> by_cases h2' : r₂.1 = N - 4
      · exfalso; exact hr_ne (Fin.ext (h1'.trans h2'.symm))
      · rw [hA_eq h1 h1', hA_gt h2 h2']; exact hIJ
      · rw [hA_gt h1 h1', hA_eq h2 h2']; exact hIJ.symm
      · exfalso; exact hr_ne (Fin.ext (by omega))
  · intro r
    by_cases hr : r.1 < N - 4
    · rw [hA_lt hr, hk_lt hr]; exact ⟨Finset.singleton_nonempty _, Finset.mem_singleton_self _⟩
    · by_cases hr' : r.1 = N - 4
      · rw [hA_eq hr hr', hk_eq hr hr']; exact ⟨⟨k₁, hk₁_mem⟩, hk₁_mem⟩
      · rw [hA_gt hr hr', hk_gt hr hr']; exact ⟨⟨k₂, hk₂_mem⟩, hk₂_mem⟩
  · intro r
    by_cases hr : r.1 < N - 4
    · rw [hA_lt hr, hk_lt hr, Finset.sum_singleton]
      exact (Finset.mem_filter.1 (hGS (eG ⟨r.1, hr⟩).2)).2
    · by_cases hr' : r.1 = N - 4
      · rw [hA_eq hr hr', hk_eq hr hr']; exact hk₁_sum
      · rw [hA_gt hr hr', hk_gt hr hr']; exact hk₂_sum

end CodimTwoBlockBound

end Papers.arxiv_2610_06141
