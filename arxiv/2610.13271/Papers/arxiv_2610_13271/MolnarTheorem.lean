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

public import Papers.arxiv_2610_13271.RankOneFormula

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.l2Space
import TauCeti.Analysis.InnerProductSpace.PartialIsometry

/-!
# Molnár's Rank-One Partial-Isometry Rigidity Theorem

This module defines the set `Umin H` of rank-one partial isometries on an arbitrary complex
Hilbert space `H` and formalizes Molnár's characterization of surjective maps on `Umin H`
preserving the transition trace `rankOneZ` (`exists_unitary_or_antiunitary_of_trace_rankOne_eq`)
or its complex conjugate (`exists_unitary_or_antiunitary_of_trace_rankOne_eq_star`) in Lean with
standard axioms.

## Main declarations

* `Umin`, `Umin_def`, `mem_Umin_iff`: the set of rank-one partial isometries on a complex Hilbert
  space `H` and its characterization as `{ rankOne ℂ ξ η | ‖ξ‖ = 1 ∧ ‖η‖ = 1 }`.
* `exists_unitary_or_antiunitary_of_trace_rankOne_eq`: Molnár's rank-one partial-isometry theorem
  for surjective maps preserving `rankOneZ (g e) (g v) = rankOneZ e v` on `Umin H` (`2 ≤ rank H`).
* `exists_unitary_or_antiunitary_of_trace_rankOne_eq_star`: conjugate-trace counterpart for
  surjective maps satisfying `rankOneZ (g e) (g v) = star (rankOneZ e v)` on `Umin H`.

## Source correspondence

* Wenwen Zhang, Qi Liu,
  *On Surjective Max-Phase Isometries of Schatten $p$-Classes ($0 < p < 1$)*,
  Proposition 2.8 (citing L. Molnár, *On isometries of standard operator algebras*, Studia Math.
  152 (2002), no. 1, 79–97, Theorem 2).
-/

public section

noncomputable section

open Filter Set Topology InnerProductSpace
open scoped ComplexOrder InnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2610_13271

/-! ### Section 1: Rank-One Partial Isometries `Umin H` -/

section RankOnePartialIsometries

/-- The set of rank-one partial isometries on a complex Hilbert space `H`. -/
@[expose] def Umin (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : Set (H →L[ℂ] H) :=
  { e : H →L[ℂ] H |
    e.IsPartialIsometry ∧ Module.rank ℂ (LinearMap.range (e : H →ₗ[ℂ] H)) = 1 }

/-- Definitional expansion of `Umin`. -/
theorem Umin_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    Umin H =
      { e : H →L[ℂ] H |
        e.IsPartialIsometry ∧ Module.rank ℂ (LinearMap.range (e : H →ₗ[ℂ] H)) = 1 } :=
  rfl

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma eq_one_of_sq_eq_one {a : ℝ} (ha : 0 ≤ a) (h : a ^ 2 = 1) : a = 1 :=
  (sq_eq_one_iff.mp h).resolve_right (by linarith)

private lemma rankOne_isPartialIsometry {ξ η : H} (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) :
    (rankOne ℂ ξ η).IsPartialIsometry := by
  rw [ContinuousLinearMap.isPartialIsometry_iff, InnerProductSpace.adjoint_rankOne]
  have h1 : rankOne ℂ η ξ ∘L rankOne ℂ ξ η = rankOne ℂ η η := by
    rw [InnerProductSpace.rankOne_comp_rankOne, inner_self_eq_norm_sq_to_K, hξ]
    simp
  rw [← ContinuousLinearMap.comp_assoc]
  have h2 : rankOne ℂ ξ η ∘L rankOne ℂ η ξ = rankOne ℂ ξ ξ := by
    rw [InnerProductSpace.rankOne_comp_rankOne, inner_self_eq_norm_sq_to_K, hη]
    simp
  rw [h2, InnerProductSpace.rankOne_comp_rankOne, inner_self_eq_norm_sq_to_K, hξ]
  simp

omit [CompleteSpace H] in
private lemma range_rankOne_eq_span_singleton {ξ η : H} (hη : ‖η‖ = 1) :
    LinearMap.range ((rankOne ℂ ξ η : H →L[ℂ] H) : H →ₗ[ℂ] H) = ℂ ∙ ξ := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    change rankOne ℂ ξ η x ∈ ℂ ∙ ξ
    rw [rankOne_apply]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self ξ)
  · intro y hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    refine ⟨c • η, ?_⟩
    change rankOne ℂ ξ η (c • η) = c • ξ
    rw [rankOne_apply, inner_smul_right, inner_self_eq_norm_sq_to_K, hη]
    simp

omit [CompleteSpace H] in
private lemma rank_range_rankOne {ξ η : H} (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) :
    Module.rank ℂ (LinearMap.range ((rankOne ℂ ξ η : H →L[ℂ] H) : H →ₗ[ℂ] H)) = 1 := by
  rw [range_rankOne_eq_span_singleton hη]
  have hξ_ne : ξ ≠ 0 := norm_ne_zero_iff.mp (hξ.symm ▸ one_ne_zero)
  have hfd : FiniteDimensional ℂ (ℂ ∙ ξ) := FiniteDimensional.span_of_finite ℂ (by simp)
  rw [← Module.finrank_eq_rank, finrank_span_singleton hξ_ne]
  norm_num

/-- Characterization of `Umin H` as the set of outer products `rankOne ℂ ξ η` of unit vectors. -/
@[simp, grind =]
theorem mem_Umin_iff {e : H →L[ℂ] H} :
    e ∈ Umin H ↔ ∃ ξ η : H, ‖ξ‖ = 1 ∧ ‖η‖ = 1 ∧ e = rankOne ℂ ξ η := by
  rw [Umin_def, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hpi, hrank⟩
    have hnt : Nontrivial (LinearMap.range (e : H →ₗ[ℂ] H)) := by
      rw [← rank_pos_iff_nontrivial (R := ℂ), hrank]
      exact zero_lt_one
    obtain ⟨y₀, hy₀⟩ := exists_ne (0 : LinearMap.range (e : H →ₗ[ℂ] H))
    have hy₀_ne : (y₀ : H) ≠ 0 := fun h ↦ hy₀ (Subtype.ext h)
    let ξ : H := (‖(y₀ : H)‖⁻¹ : ℂ) • (y₀ : H)
    have hξ : ‖ξ‖ = 1 := by
      simp [ξ, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy₀_ne)]
    have hξ_ne : ξ ≠ 0 := norm_ne_zero_iff.mp (hξ.symm ▸ one_ne_zero)
    have hξ_mem : ξ ∈ LinearMap.range (e : H →ₗ[ℂ] H) :=
      Submodule.smul_mem _ (‖(y₀ : H)‖⁻¹ : ℂ) y₀.2
    have hrange_fin : FiniteDimensional ℂ (LinearMap.range (e : H →ₗ[ℂ] H)) :=
      Module.finite_of_rank_eq_one hrank
    have hrange_eq : LinearMap.range (e : H →ₗ[ℂ] H) = ℂ ∙ ξ := by
      refine (Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hξ_mem)) ?_).symm
      have h2 : Module.finrank ℂ (LinearMap.range (e : H →ₗ[ℂ] H)) = 1 := by
        have hcast : (Module.finrank ℂ (LinearMap.range (e : H →ₗ[ℂ] H)) : Cardinal) = 1 := by
          rw [Module.finrank_eq_rank, hrank]
        exact_mod_cast hcast
      rw [finrank_span_singleton hξ_ne, h2]
    let η : H := ContinuousLinearMap.adjoint e ξ
    have he_eq : e = rankOne ℂ ξ η := by
      ext x
      obtain ⟨c, hc⟩ :=
        Submodule.mem_span_singleton.mp (hrange_eq ▸ LinearMap.mem_range_self (e : H →ₗ[ℂ] H) x)
      have hc_eq : c = ⟪η, x⟫_ℂ := by
        have h1 : ⟪ξ, e x⟫_ℂ = c := by
          change ⟪ξ, (e : H →ₗ[ℂ] H) x⟫_ℂ = c
          rw [← hc, inner_smul_right, inner_self_eq_norm_sq_to_K, hξ]
          simp
        have h2 : ⟪x, η⟫_ℂ = ⟪e x, ξ⟫_ℂ := ContinuousLinearMap.adjoint_inner_right e x ξ
        calc c = ⟪ξ, e x⟫_ℂ := h1.symm
          _ = starRingEnd ℂ ⟪e x, ξ⟫_ℂ := (inner_conj_symm ξ (e x)).symm
          _ = starRingEnd ℂ ⟪x, η⟫_ℂ := by rw [h2]
          _ = ⟪η, x⟫_ℂ := inner_conj_symm η x
      change (e : H →ₗ[ℂ] H) x = rankOne ℂ ξ η x
      rw [← hc, hc_eq, rankOne_apply]
    have hη_sq : ⟪η, η⟫_ℂ = 1 := by
      have heη : e η = ξ := hpi.apply_adjoint_apply_of_mem_range hξ_mem
      have h1 : ⟪η, η⟫_ℂ • ξ = (1 : ℂ) • ξ := by simpa [he_eq, rankOne_apply] using heη
      exact smul_left_injective ℂ hξ_ne h1
    have hη : ‖η‖ = 1 := by
      have h1 : (‖η‖ ^ 2 : ℂ) = 1 := by simpa [inner_self_eq_norm_sq_to_K] using hη_sq
      exact eq_one_of_sq_eq_one (norm_nonneg η) (by exact_mod_cast h1)
    exact ⟨ξ, η, hξ, hη, he_eq⟩
  · rintro ⟨ξ, η, hξ, hη, rfl⟩
    exact ⟨rankOne_isPartialIsometry hξ hη, rank_range_rankOne hξ hη⟩

private lemma rankOne_mem_Umin {ξ η : H} (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) :
    rankOne ℂ ξ η ∈ Umin H :=
  mem_Umin_iff.mpr ⟨ξ, η, hξ, hη, rfl⟩

end
end RankOnePartialIsometries

/-! ### Section 2: Elementary Rank-One, Bessel, and Isometry Helpers -/

section ElementaryHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma rankOne_smul_left (α : ℂ) (ξ η : H) :
    rankOne ℂ (α • ξ) η = α • rankOne ℂ ξ η := by
  ext x
  simp [rankOne_apply, smul_smul]

private lemma rankOne_smul_right (α : ℂ) (ξ η : H) :
    rankOne ℂ ξ (α • η) = star α • rankOne ℂ ξ η := by
  ext x
  simp [rankOne_apply, smul_smul]

private lemma rankOne_unit_smul_both {α : ℂ} (hα : ‖α‖ = 1) (ξ η : H) :
    rankOne ℂ (α • ξ) (α • η) = rankOne ℂ ξ η := by
  rw [rankOne_smul_left, rankOne_smul_right, smul_smul]
  have hmul : α * star α = 1 := by
    rw [Complex.star_def, Complex.mul_conj', hα]
    norm_num
  rw [hmul, one_smul]

private lemma sq_norm_inner_le_one {x y : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖⟪x, y⟫_ℂ‖ ^ 2 ≤ 1 := by
  have h := norm_inner_le_norm (𝕜 := ℂ) x y
  rw [hx, hy, mul_one] at h
  exact pow_le_one₀ (norm_nonneg _) h

private lemma norm_inner_eq_one_iff_exists_smul {x y : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖⟪x, y⟫_ℂ‖ = 1 ↔ ∃ α : ℂ, ‖α‖ = 1 ∧ y = α • x := by
  constructor
  · intro h
    have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (hx.symm ▸ one_ne_zero)
    have hy0 : y ≠ 0 := norm_ne_zero_iff.mp (hy.symm ▸ one_ne_zero)
    obtain ⟨α, _, rfl⟩ := (norm_inner_eq_norm_iff hx0 hy0).mp (by rw [h, hx, hy, mul_one])
    refine ⟨α, ?_, rfl⟩
    simpa [norm_smul, hx] using hy
  · rintro ⟨α, hα, rfl⟩
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hx, norm_mul, hα]
    simp

private lemma eq_of_inner_eq_one_of_unit {x y : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxy : ⟪x, y⟫_ℂ = 1) : y = x :=
  ((inner_eq_one_iff_of_norm_eq_one hx hy).mp hxy).symm

private lemma exists_unit_orthogonal [CompleteSpace H] (hrank : 2 ≤ Module.rank ℂ H)
    {u₀ : H} (hu₀ : ‖u₀‖ = 1) :
    ∃ u₁ : H, ‖u₁‖ = 1 ∧ ⟪u₀, u₁⟫_ℂ = 0 := by
  have hu₀_ne : u₀ ≠ 0 := norm_ne_zero_iff.mp (hu₀.symm ▸ one_ne_zero)
  have horth_ne : (ℂ ∙ u₀)ᗮ ≠ ⊥ := by
    intro hbot
    have htop : (ℂ ∙ u₀) = ⊤ :=
      (ℂ ∙ u₀).isClosed_of_finiteDimensional.submodule_topologicalClosure_eq.symm.trans
        ((Submodule.topologicalClosure_eq_top_iff).mpr hbot)
    have hfd : FiniteDimensional ℂ (ℂ ∙ u₀) := FiniteDimensional.span_of_finite ℂ (by simp)
    have hr1 : Module.rank ℂ H = 1 := by
      rw [← rank_top ℂ H, ← htop, ← Module.finrank_eq_rank, finrank_span_singleton hu₀_ne]
      norm_num
    rw [hr1] at hrank
    norm_num at hrank
  obtain ⟨y, hy_mem, hy_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
  let u₁ : H := ‖y‖⁻¹ • y
  have hu₁ : ‖u₁‖ = 1 := by
    simp [u₁, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy_ne)]
  have horth : ⟪u₀, u₁⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal_singleton_iff_inner_right).mp (Submodule.smul_mem _ _ hy_mem)
  exact ⟨u₁, hu₁, horth⟩

private lemma exists_orthonormal_pair [CompleteSpace H] (hrank : 2 ≤ Module.rank ℂ H) :
    ∃ u₀ u₁ : H, ‖u₀‖ = 1 ∧ ‖u₁‖ = 1 ∧ ⟪u₀, u₁⟫_ℂ = 0 := by
  have hnt : Nontrivial H := by
    rw [← rank_pos_iff_nontrivial (R := ℂ)]
    exact lt_of_lt_of_le (by norm_num) hrank
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  let u₀ : H := ‖x₀‖⁻¹ • x₀
  have hu₀ : ‖u₀‖ = 1 := by
    simp [u₀, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx₀)]
  obtain ⟨u₁, hu₁, horth⟩ := exists_unit_orthogonal hrank hu₀
  exact ⟨u₀, u₁, hu₀, hu₁, horth⟩

private lemma norm_sub_orthonormal_pair_sq {e₀ e₁ : H} (he₀ : ‖e₀‖ = 1) (he₁ : ‖e₁‖ = 1)
    (h01 : ⟪e₀, e₁⟫_ℂ = 0) (v : H) :
    ‖v - ⟪e₀, v⟫_ℂ • e₀ - ⟪e₁, v⟫_ℂ • e₁‖ ^ 2 =
      ‖v‖ ^ 2 - (‖⟪e₀, v⟫_ℂ‖ ^ 2 + ‖⟪e₁, v⟫_ℂ‖ ^ 2) := by
  have h10 : ⟪e₁, e₀⟫_ℂ = 0 := by rw [← inner_conj_symm, h01, map_zero]
  set c₀ := ⟪e₀, v⟫_ℂ
  set c₁ := ⟪e₁, v⟫_ℂ
  set r := v - c₀ • e₀ - c₁ • e₁
  have hr₀ : ⟪e₀, r⟫_ℂ = 0 := by
    simp [r, c₀, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, he₀, h01]
  have hr₁ : ⟪e₁, r⟫_ℂ = 0 := by
    simp [r, c₁, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, he₁, h10]
  have hr₀' : ⟪r, e₀⟫_ℂ = 0 := by rw [← inner_conj_symm, hr₀, map_zero]
  have hr₁' : ⟪r, e₁⟫_ℂ = 0 := by rw [← inner_conj_symm, hr₁, map_zero]
  have hv_eq : v = c₀ • e₀ + c₁ • e₁ + r := by simp [r]
  have hpyth : ((‖v‖ : ℂ) ^ 2) = ((‖c₀‖ ^ 2 + ‖c₁‖ ^ 2 + ‖r‖ ^ 2 : ℝ) : ℂ) := by
    calc ((‖v‖ : ℂ) ^ 2)
        = ⟪v, v⟫_ℂ := (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v).symm
      _ = ⟪c₀ • e₀ + c₁ • e₁ + r, c₀ • e₀ + c₁ • e₁ + r⟫_ℂ := by rw [← hv_eq]
      _ = ((‖c₀‖ ^ 2 + ‖c₁‖ ^ 2 + ‖r‖ ^ 2 : ℝ) : ℂ) := by
          simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
            h01, h10, hr₀, hr₁, hr₀', hr₁', inner_self_eq_norm_sq_to_K e₀,
            inner_self_eq_norm_sq_to_K e₁, inner_self_eq_norm_sq_to_K r, he₀, he₁,
            RCLike.ofReal_one, one_pow, mul_one, mul_zero, add_zero, zero_add]
          rw [Complex.mul_conj', Complex.mul_conj']
          simp only [Complex.coe_algebraMap]
          push_cast
          ring
  have hreal : ‖v‖ ^ 2 = ‖c₀‖ ^ 2 + ‖c₁‖ ^ 2 + ‖r‖ ^ 2 := by exact_mod_cast hpyth
  linarith

private lemma bessel_two {e₀ e₁ : H} (he₀ : ‖e₀‖ = 1) (he₁ : ‖e₁‖ = 1)
    (h01 : ⟪e₀, e₁⟫_ℂ = 0) (v : H) :
    ‖⟪e₀, v⟫_ℂ‖ ^ 2 + ‖⟪e₁, v⟫_ℂ‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  linarith [sq_nonneg ‖v - ⟪e₀, v⟫_ℂ • e₀ - ⟪e₁, v⟫_ℂ • e₁‖,
    norm_sub_orthonormal_pair_sq he₀ he₁ h01 v]

private lemma eq_lin_comb_of_orthonormal_two {e₀ e₁ v : H} (he₀ : ‖e₀‖ = 1) (he₁ : ‖e₁‖ = 1)
    (h01 : ⟪e₀, e₁⟫_ℂ = 0) (hv : ‖⟪e₀, v⟫_ℂ‖ ^ 2 + ‖⟪e₁, v⟫_ℂ‖ ^ 2 = ‖v‖ ^ 2) :
    v = ⟪e₀, v⟫_ℂ • e₀ + ⟪e₁, v⟫_ℂ • e₁ := by
  have hsq : ‖v - ⟪e₀, v⟫_ℂ • e₀ - ⟪e₁, v⟫_ℂ • e₁‖ ^ 2 = 0 := by
    linarith [norm_sub_orthonormal_pair_sq he₀ he₁ h01 v]
  have h0 : v - ⟪e₀, v⟫_ℂ • e₀ - ⟪e₁, v⟫_ℂ • e₁ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  rw [sub_eq_zero] at h0
  rw [← h0]
  abel

private lemma bessel_three {e₀ e₁ e₂ : H} (he₀ : ‖e₀‖ = 1) (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (h01 : ⟪e₀, e₁⟫_ℂ = 0) (h02 : ⟪e₀, e₂⟫_ℂ = 0) (h12 : ⟪e₁, e₂⟫_ℂ = 0) (v : H) :
    ‖⟪e₀, v⟫_ℂ‖ ^ 2 + ‖⟪e₁, v⟫_ℂ‖ ^ 2 + ‖⟪e₂, v⟫_ℂ‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  set r := v - ⟪e₀, v⟫_ℂ • e₀ - ⟪e₁, v⟫_ℂ • e₁
  have hr2 : ⟪e₂, r⟫_ℂ = ⟪e₂, v⟫_ℂ := by
    have h20 : ⟪e₂, e₀⟫_ℂ = 0 := by rw [← inner_conj_symm, h02, map_zero]
    have h21 : ⟪e₂, e₁⟫_ℂ = 0 := by rw [← inner_conj_symm, h12, map_zero]
    simp [r, inner_sub_right, inner_smul_right, h20, h21]
  have hcs : ‖⟪e₂, v⟫_ℂ‖ ^ 2 ≤ ‖r‖ ^ 2 := by
    have h := norm_inner_le_norm (𝕜 := ℂ) e₂ r
    rw [hr2, he₂, one_mul] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  linarith [norm_sub_orthonormal_pair_sq he₀ he₁ h01 v]

private lemma split_half_orthonormal_two {e₀ e₁ v : H} {s₀ s₁ : ℂ}
    (he₀ : ‖e₀‖ = 1) (he₁ : ‖e₁‖ = 1) (h01 : ⟪e₀, e₁⟫_ℂ = 0) (hv : ‖v‖ = 1)
    (hs₀ : ‖s₀‖ ≤ 1) (hs₁ : ‖s₁‖ ≤ 1)
    (h0 : ‖⟪e₀, v⟫_ℂ‖ ^ 2 * ‖s₀‖ ^ 2 = 1 / 2)
    (h1 : ‖⟪e₁, v⟫_ℂ‖ ^ 2 * ‖s₁‖ ^ 2 = 1 / 2) :
    ‖⟪e₀, v⟫_ℂ‖ ^ 2 = 1 / 2 ∧ ‖⟪e₁, v⟫_ℂ‖ ^ 2 = 1 / 2 ∧
      ‖s₀‖ = 1 ∧ ‖s₁‖ = 1 ∧ v = ⟪e₀, v⟫_ℂ • e₀ + ⟪e₁, v⟫_ℂ • e₁ := by
  have hbes : ‖⟪e₀, v⟫_ℂ‖ ^ 2 + ‖⟪e₁, v⟫_ℂ‖ ^ 2 ≤ 1 := by
    simpa [hv] using bessel_two he₀ he₁ h01 v
  have hle₀ : ‖⟪e₀, v⟫_ℂ‖ ^ 2 * ‖s₀‖ ^ 2 ≤ ‖⟪e₀, v⟫_ℂ‖ ^ 2 :=
    mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hs₀)
  have hle₁ : ‖⟪e₁, v⟫_ℂ‖ ^ 2 * ‖s₁‖ ^ 2 ≤ ‖⟪e₁, v⟫_ℂ‖ ^ 2 :=
    mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hs₁)
  have ha₀ : ‖⟪e₀, v⟫_ℂ‖ ^ 2 = 1 / 2 := by linarith
  have ha₁ : ‖⟪e₁, v⟫_ℂ‖ ^ 2 = 1 / 2 := by linarith
  have hb₀ : ‖s₀‖ ^ 2 = 1 := by rw [ha₀] at h0; linarith
  have hb₁ : ‖s₁‖ ^ 2 = 1 := by rw [ha₁] at h1; linarith
  exact ⟨ha₀, ha₁, eq_one_of_sq_eq_one (norm_nonneg _) hb₀,
    eq_one_of_sq_eq_one (norm_nonneg _) hb₁,
    eq_lin_comb_of_orthonormal_two he₀ he₁ h01 (by rw [hv, one_pow]; linarith)⟩

private lemma eq_mul_of_unit_mul_star_eq {ω y d : ℂ} (hω : ‖ω‖ = 1)
    (h : ω * star y = d) : y = star d * ω := by
  have hω_mul : ω * star ω = 1 := by
    rw [Complex.star_def, Complex.mul_conj', hω]
    norm_num
  have h2 := congrArg star h
  simp only [star_mul, star_star] at h2
  calc y = (ω * star ω) * y := by rw [hω_mul, one_mul]
    _ = ω * (star ω * y) := by ring
    _ = star d * ω := by rw [mul_comm (star ω) y, h2]; ring

private def halfC : ℂ := ((1 / √2 : ℝ) : ℂ)

private lemma halfC_star : star halfC = halfC := by simp [halfC]

private lemma halfC_ne_zero : halfC ≠ 0 := by
  simp only [halfC, ne_eq, Complex.ofReal_eq_zero, one_div, inv_eq_zero]
  exact Real.sqrt_ne_zero'.mpr (by norm_num)

private lemma halfC_sq : ‖halfC‖ ^ 2 = 1 / 2 := by
  simp only [halfC, Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / √2)]
  rw [one_div_pow, Real.sq_sqrt (by norm_num)]

private lemma halfC_mul_self : halfC * halfC = 1 / 2 := by
  rw [halfC, ← Complex.ofReal_mul]
  have h : (1 / √2 : ℝ) * (1 / √2) = 1 / 2 := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
  rw [h]
  norm_num

private lemma norm_halfAdd_eq_one {u v : H} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (horth : ⟪u, v⟫_ℂ = 0) : ‖halfC • (u + v)‖ = 1 := by
  have horth' : ⟪v, u⟫_ℂ = 0 := by rw [← inner_conj_symm, horth, map_zero]
  have hsum_sq : ((‖u + v‖ : ℂ) ^ 2) = 2 := by
    calc ((‖u + v‖ : ℂ) ^ 2)
        = ⟪u + v, u + v⟫_ℂ := (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (u + v)).symm
      _ = ⟪u, u⟫_ℂ + ⟪u, v⟫_ℂ + ⟪v, u⟫_ℂ + ⟪v, v⟫_ℂ := by
          simp only [inner_add_left, inner_add_right]; ring
      _ = 2 := by
          rw [inner_self_eq_norm_sq_to_K u, inner_self_eq_norm_sq_to_K v, hu, hv, horth, horth']
          norm_num
  have hsum_norm : ‖u + v‖ = √2 := by
    rw [← show ‖u + v‖ ^ 2 = 2 from by exact_mod_cast hsum_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [norm_smul, halfC, Complex.norm_real, Real.norm_of_nonneg (by positivity), hsum_norm]
  exact one_div_mul_cancel (Real.sqrt_ne_zero'.mpr (by norm_num))

private lemma norm_halfSub_eq_one {u v : H} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (horth : ⟪u, v⟫_ℂ = 0) : ‖halfC • (u - v)‖ = 1 := by
  rw [sub_eq_add_neg]
  exact norm_halfAdd_eq_one hu (by rw [norm_neg, hv]) (by rw [inner_neg_right, horth, neg_zero])

private lemma inner_halfAdd_halfSub {u v : H} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (horth : ⟪u, v⟫_ℂ = 0) : ⟪halfC • (u + v), halfC • (u - v)⟫_ℂ = 0 := by
  have horth' : ⟪v, u⟫_ℂ = 0 := by rw [← inner_conj_symm, horth, map_zero]
  simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_sub_right,
    inner_self_eq_norm_sq_to_K u, inner_self_eq_norm_sq_to_K v, hu, hv, horth, horth']
  ring

private def linearIsometryOfInnerEq (f : H → H)
    (hinner : ∀ x y : H, ⟪f x, f y⟫_ℂ = ⟪x, y⟫_ℂ) : H →ₗᵢ[ℂ] H where
  toFun := f
  map_add' x y := by
    rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ)]
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, hinner]
    ring
  map_smul' c x := by
    rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ)]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hinner,
      RingHom.id_apply]
    ring
  norm_map' x := by
    have hsq : RCLike.re ⟪f x, f x⟫_ℂ = RCLike.re ⟪x, x⟫_ℂ := by rw [hinner]
    rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at hsq
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma exists_linearIsometry_of_sphere_inner_eq (f₀ : H → H)
    (hinner : ∀ x y : H, ‖x‖ = 1 → ‖y‖ = 1 → ⟪f₀ x, f₀ y⟫_ℂ = ⟪x, y⟫_ℂ) :
    ∃ U : H →ₗᵢ[ℂ] H, ∀ x : H, ‖x‖ = 1 → U x = f₀ x := by
  classical
  let f : H → H := fun x ↦ if x = 0 then 0 else (‖x‖ : ℂ) • f₀ (‖x‖⁻¹ • x)
  have hf_inner (x y : H) : ⟪f x, f y⟫_ℂ = ⟪x, y⟫_ℂ := by
    by_cases hx : x = 0
    · simp [f, hx]
    · by_cases hy : y = 0
      · simp [f, hy]
      · have hx_unit : ‖‖x‖⁻¹ • x‖ = 1 := by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
        have hy_unit : ‖‖y‖⁻¹ • y‖ = 1 := by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
        simp only [f, hx, hy, ↓reduceIte, inner_smul_left, inner_smul_right]
        rw [hinner _ _ hx_unit hy_unit]
        simp only [← Complex.coe_smul, inner_smul_left, inner_smul_right, Complex.ofReal_inv,
          map_inv₀, Complex.conj_ofReal]
        have hx_ne : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
        have hy_ne : (‖y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hy)
        field_simp [hx_ne, hy_ne]
  refine ⟨linearIsometryOfInnerEq f hf_inner, fun x hx ↦ ?_⟩
  have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (hx.symm ▸ one_ne_zero)
  change f x = f₀ x
  simp [f, hx_ne, hx]

end ElementaryHelpers

/-! ### Section 3: Coordinate Conjugation and Adjoint Symmetries -/

section ConjugationAndAdjoint

private lemma antiunitary_inner_map_map {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (J : H ≃ₗᵢ⋆[ℂ] H) (x y : H) :
    ⟪J x, J y⟫_ℂ = starRingEnd ℂ ⟪x, y⟫_ℂ := by
  have h1 := inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) (J x) (J y)
  have h2 := congrArg (starRingEnd ℂ) (inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) x y)
  have hn1 : ‖J x + J y‖ = ‖x + y‖ := by rw [← J.map_add, J.norm_map]
  have hn2 : ‖J x - J y‖ = ‖x - y‖ := by rw [← J.map_sub, J.norm_map]
  have hn3 : ‖J x - Complex.I • J y‖ = ‖x + Complex.I • y‖ := by
    have hI : J (x + Complex.I • y) = J x - Complex.I • J y := by
      rw [J.map_add, J.map_smulₛₗ]
      simp [sub_eq_add_neg]
    rw [← hI, J.norm_map]
  have hn4 : ‖J x + Complex.I • J y‖ = ‖x - Complex.I • y‖ := by
    have hI : J (x - Complex.I • y) = J x + Complex.I • J y := by
      rw [J.map_sub, J.map_smulₛₗ]
      simp [sub_eq_add_neg]
    rw [← hI, J.norm_map]
  rw [h1, h2]
  simp only [RCLike.I_to_complex, Complex.coe_algebraMap, map_div₀, map_add, map_sub, map_mul,
    map_pow, map_ofNat, Complex.conj_I, Complex.conj_ofReal, hn1, hn2, hn3, hn4]
  ring

private def conjOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (J : H ≃ₗᵢ⋆[ℂ] H) (e : H →L[ℂ] H) : H →L[ℂ] H where
  toFun x := J (e (J.symm x))
  map_add' x y := by simp
  map_smul' c x := by simp [J.map_smulₛₗ, J.symm.map_smulₛₗ]
  cont := J.continuous.comp (e.continuous.comp J.symm.continuous)

private lemma conjOp_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (J : H ≃ₗᵢ⋆[ℂ] H) (e : H →L[ℂ] H) (x : H) :
    conjOp J e x = J (e (J.symm x)) :=
  rfl

private lemma conjOp_rankOne {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (J : H ≃ₗᵢ⋆[ℂ] H) (ξ η : H) :
    conjOp J (rankOne ℂ ξ η) = rankOne ℂ (J ξ) (J η) := by
  ext x
  rw [conjOp_apply, rankOne_apply, rankOne_apply, J.map_smulₛₗ]
  congr 1
  calc starRingEnd ℂ ⟪η, J.symm x⟫_ℂ
      = ⟪J η, J (J.symm x)⟫_ℂ := (antiunitary_inner_map_map J η (J.symm x)).symm
    _ = ⟪J η, x⟫_ℂ := by simp

private lemma rankOne_of_conjOp_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (J : H ≃ₗᵢ⋆[ℂ] H) {e : H →L[ℂ] H} {a b : H}
    (h : conjOp J e = rankOne ℂ a b) : e = rankOne ℂ (J.symm a) (J.symm b) := by
  have h1 := congrArg (conjOp J.symm) h
  have hinv : conjOp J.symm (conjOp J e) = e := by ext x; simp [conjOp_apply]
  rwa [hinv, conjOp_rankOne] at h1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def conjLp {ι : Type*} (f : lp (fun _ : ι ↦ ℂ) 2) : lp (fun _ : ι ↦ ℂ) 2 :=
  ⟨fun i ↦ star (f i), by
    have hmem : Memℓp (fun i ↦ ‖star (f i)‖) 2 := by simpa using (lp.memℓp f).norm
    exact hmem.of_norm⟩

private lemma conjLp_apply {ι : Type*} (f : lp (fun _ : ι ↦ ℂ) 2) (i : ι) :
    conjLp f i = star (f i) :=
  rfl

private def conjLpEquiv (ι : Type*) : lp (fun _ : ι ↦ ℂ) 2 ≃ₗᵢ⋆[ℂ] lp (fun _ : ι ↦ ℂ) 2 :=
  LinearIsometryEquiv.ofLinearIsometry
    { toFun := conjLp
      map_add' := fun f g ↦ by ext i; simp [conjLp_apply]
      map_smul' := fun c f ↦ by ext i; simp [conjLp_apply]
      norm_map' := fun f ↦ by
        have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
        have h1 := lp.norm_rpow_eq_tsum hpos (conjLp f)
        have h2 := lp.norm_rpow_eq_tsum hpos f
        have hsum : (∑' i, ‖conjLp f i‖ ^ (2 : ℝ≥0∞).toReal) =
            ∑' i, ‖f i‖ ^ (2 : ℝ≥0∞).toReal := by
          congr 1; ext i; simp [conjLp_apply]
        rw [hsum, ← h2] at h1
        exact Real.rpow_left_injOn hpos.ne' (Set.mem_Ici.mpr (norm_nonneg _))
          (Set.mem_Ici.mpr (norm_nonneg _)) h1 }
    { toFun := conjLp
      map_add' := fun f g ↦ by ext i; simp [conjLp_apply]
      map_smul' := fun c f ↦ by ext i; simp [conjLp_apply] }
    (by ext f i; simp [conjLp_apply])
    (by ext f i; simp [conjLp_apply])

private lemma exists_antiunitary_involution :
    ∃ J : H ≃ₗᵢ⋆[ℂ] H, ∀ x : H, J (J x) = x := by
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℂ H
  let J : H ≃ₗᵢ⋆[ℂ] H := (b.repr.trans (conjLpEquiv w)).trans b.repr.symm
  refine ⟨J, fun x ↦ ?_⟩
  have hinv (y : lp (fun _ : w ↦ ℂ) 2) : conjLpEquiv w (conjLpEquiv w y) = y := by
    ext i; simp [conjLpEquiv, conjLp_apply]
  simp [J, hinv]

private lemma conjOp_mem_Umin_iff (J : H ≃ₗᵢ⋆[ℂ] H) {e : H →L[ℂ] H} :
    conjOp J e ∈ Umin H ↔ e ∈ Umin H := by
  constructor
  · intro h
    obtain ⟨ξ', η', hξ', hη', heq⟩ := mem_Umin_iff.mp h
    exact mem_Umin_iff.mpr
      ⟨J.symm ξ', J.symm η', by simp [hξ'], by simp [hη'], rankOne_of_conjOp_eq J heq⟩
  · intro h
    obtain ⟨ξ, η, hξ, hη, rfl⟩ := mem_Umin_iff.mp h
    rw [conjOp_rankOne]
    exact rankOne_mem_Umin (by simp [hξ]) (by simp [hη])

private lemma rankOneZ_conjOp (J : H ≃ₗᵢ⋆[ℂ] H) {e v : H →L[ℂ] H}
    (he : e ∈ Umin H) (hv : v ∈ Umin H) :
    rankOneZ (conjOp J e) (conjOp J v) = star (rankOneZ e v) := by
  obtain ⟨ξ, η, _, _, rfl⟩ := mem_Umin_iff.mp he
  obtain ⟨ζ, θ, _, _, rfl⟩ := mem_Umin_iff.mp hv
  rw [conjOp_rankOne, conjOp_rankOne, rankOneZ_rankOne, rankOneZ_rankOne,
    antiunitary_inner_map_map, antiunitary_inner_map_map]
  simp

private lemma adjoint_mem_Umin_iff {e : H →L[ℂ] H} :
    ContinuousLinearMap.adjoint e ∈ Umin H ↔ e ∈ Umin H := by
  constructor
  · intro h
    obtain ⟨ξ, η, hξ, hη, heq⟩ := mem_Umin_iff.mp h
    refine mem_Umin_iff.mpr ⟨η, ξ, hη, hξ, ?_⟩
    rw [← ContinuousLinearMap.adjoint_adjoint e, heq, InnerProductSpace.adjoint_rankOne]
  · intro h
    obtain ⟨ξ, η, hξ, hη, rfl⟩ := mem_Umin_iff.mp h
    rw [InnerProductSpace.adjoint_rankOne]
    exact rankOne_mem_Umin hη hξ

private lemma rankOneZ_adjoint {e v : H →L[ℂ] H} (he : e ∈ Umin H) (hv : v ∈ Umin H) :
    rankOneZ (ContinuousLinearMap.adjoint e) (ContinuousLinearMap.adjoint v) = rankOneZ v e := by
  obtain ⟨ξ, η, _, _, rfl⟩ := mem_Umin_iff.mp he
  obtain ⟨ζ, θ, _, _, rfl⟩ := mem_Umin_iff.mp hv
  rw [InnerProductSpace.adjoint_rankOne, InnerProductSpace.adjoint_rankOne,
    rankOneZ_rankOne, rankOneZ_rankOne, mul_comm]

end ConjugationAndAdjoint

/-! ### Section 4: Right-Fiber Rigidity Analysis -/

section RightFiberAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma orthonormal_pair_dichotomy {g : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (hmaps : Set.MapsTo g (Umin H) (Umin H))
    (htr : ∀ e ∈ Umin H, ∀ v ∈ Umin H, rankOneZ (g e) (g v) = rankOneZ e v)
    {u₀ u₁ v₀ ξ₀ η₀ ξ₁ η₁ : H}
    (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1) (horth : ⟪u₀, u₁⟫_ℂ = 0) (hv₀ : ‖v₀‖ = 1)
    (hξ₀ : ‖ξ₀‖ = 1) (hη₀ : ‖η₀‖ = 1) (hξ₁ : ‖ξ₁‖ = 1) (hη₁ : ‖η₁‖ = 1)
    (hg₀ : g (rankOne ℂ u₀ v₀) = rankOne ℂ ξ₀ η₀)
    (hg₁ : g (rankOne ℂ u₁ v₀) = rankOne ℂ ξ₁ η₁) :
    ‖⟪η₀, η₁⟫_ℂ‖ = 1 ∨ ‖⟪ξ₀, ξ₁⟫_ℂ‖ = 1 := by
  have hz01 : ⟪ξ₀, ξ₁⟫_ℂ * ⟪η₁, η₀⟫_ℂ = 0 := by
    have h := htr _ (rankOne_mem_Umin hu₀ hv₀) _ (rankOne_mem_Umin hu₁ hv₀)
    rw [hg₀, hg₁, rankOneZ_rankOne, rankOneZ_rankOne, horth, zero_mul] at h
    exact h
  let w : H := halfC • (u₀ + u₁)
  have hw : ‖w‖ = 1 := norm_halfAdd_eq_one hu₀ hu₁ horth
  have horth' : ⟪u₁, u₀⟫_ℂ = 0 := by rw [← inner_conj_symm, horth, map_zero]
  have hu₀w : ⟪u₀, w⟫_ℂ = halfC := by
    simp [w, inner_smul_right, inner_add_right, inner_self_eq_norm_sq_to_K, hu₀, horth]
  have hu₁w : ⟪u₁, w⟫_ℂ = halfC := by
    simp [w, inner_smul_right, inner_add_right, inner_self_eq_norm_sq_to_K, hu₁, horth']
  obtain ⟨ξw, ηw, hξw, hηw, hgw⟩ := mem_Umin_iff.mp (hmaps (rankOne_mem_Umin hw hv₀))
  have hprod0 : ‖⟪ξ₀, ξw⟫_ℂ‖ ^ 2 * ‖⟪ηw, η₀⟫_ℂ‖ ^ 2 = 1 / 2 := by
    have h := htr _ (rankOne_mem_Umin hu₀ hv₀) _ (rankOne_mem_Umin hw hv₀)
    rw [hg₀, hgw, rankOneZ_rankOne, rankOneZ_rankOne, hu₀w,
      inner_self_eq_norm_sq_to_K, hv₀] at h
    have hn := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) h
    simp only [norm_mul, mul_pow, map_one, one_pow, mul_one] at hn
    exact hn.trans halfC_sq
  have hprod1 : ‖⟪ξ₁, ξw⟫_ℂ‖ ^ 2 * ‖⟪ηw, η₁⟫_ℂ‖ ^ 2 = 1 / 2 := by
    have h := htr _ (rankOne_mem_Umin hu₁ hv₀) _ (rankOne_mem_Umin hw hv₀)
    rw [hg₁, hgw, rankOneZ_rankOne, rankOneZ_rankOne, hu₁w,
      inner_self_eq_norm_sq_to_K, hv₀] at h
    have hn := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) h
    simp only [norm_mul, mul_pow, map_one, one_pow, mul_one] at hn
    exact hn.trans halfC_sq
  rcases mul_eq_zero.mp hz01 with hξ01 | hη10
  · left
    have hcs0 : ‖⟪ηw, η₀⟫_ℂ‖ ≤ 1 := by simpa [hηw, hη₀] using norm_inner_le_norm ηw η₀
    have hcs1 : ‖⟪ηw, η₁⟫_ℂ‖ ≤ 1 := by simpa [hηw, hη₁] using norm_inner_le_norm ηw η₁
    obtain ⟨_, _, hn0, hn1, _⟩ :=
      split_half_orthonormal_two hξ₀ hξ₁ hξ01 hξw hcs0 hcs1 hprod0 hprod1
    obtain ⟨α₀, hα₀, hη₀_eq⟩ := (norm_inner_eq_one_iff_exists_smul hηw hη₀).mp hn0
    obtain ⟨α₁, hα₁, hη₁_eq⟩ := (norm_inner_eq_one_iff_exists_smul hηw hη₁).mp hn1
    rw [hη₀_eq, hη₁_eq, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hηw]
    simp [hα₀, hα₁]
  · right
    have hη01 : ⟪η₀, η₁⟫_ℂ = 0 := by rw [← inner_conj_symm, hη10, map_zero]
    rw [norm_inner_symm ηw η₀, mul_comm] at hprod0
    rw [norm_inner_symm ηw η₁, mul_comm] at hprod1
    have hcs0 : ‖⟪ξ₀, ξw⟫_ℂ‖ ≤ 1 := by simpa [hξ₀, hξw] using norm_inner_le_norm ξ₀ ξw
    have hcs1 : ‖⟪ξ₁, ξw⟫_ℂ‖ ≤ 1 := by simpa [hξ₁, hξw] using norm_inner_le_norm ξ₁ ξw
    obtain ⟨_, _, hn0, hn1, _⟩ :=
      split_half_orthonormal_two hη₀ hη₁ hη01 hηw hcs0 hcs1 hprod0 hprod1
    obtain ⟨α₀, hα₀, hξ₀_eq⟩ := (norm_inner_eq_one_iff_exists_smul hξ₀ hξw).mp hn0
    obtain ⟨α₁, hα₁, hξ₁_eq⟩ := (norm_inner_eq_one_iff_exists_smul hξ₁ hξw).mp hn1
    have hξw_eq : ξ₁ = (α₁⁻¹ * α₀) • ξ₀ := by
      have hα₁_ne : α₁ ≠ 0 := norm_ne_zero_iff.mp (hα₁.symm ▸ one_ne_zero)
      calc ξ₁ = α₁⁻¹ • (α₁ • ξ₁) := by rw [smul_smul, inv_mul_cancel₀ hα₁_ne, one_smul]
        _ = α₁⁻¹ • (α₀ • ξ₀) := by rw [← hξ₁_eq, hξ₀_eq]
        _ = (α₁⁻¹ * α₀) • ξ₀ := smul_smul _ _ _
    rw [hξw_eq, inner_smul_right, inner_self_eq_norm_sq_to_K, hξ₀]
    simp [hα₀, hα₁]

private lemma right_fiber_isometry {g : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (hmaps : Set.MapsTo g (Umin H) (Umin H))
    (htr : ∀ e ∈ Umin H, ∀ v ∈ Umin H, rankOneZ (g e) (g v) = rankOneZ e v)
    {u₀ u₁ v₀ ξ₀ ξ₁ η₀ : H}
    (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1) (horth : ⟪u₀, u₁⟫_ℂ = 0) (hv₀ : ‖v₀‖ = 1)
    (hξ₀ : ‖ξ₀‖ = 1) (hξ₁ : ‖ξ₁‖ = 1) (hη₀ : ‖η₀‖ = 1)
    (hg₀ : g (rankOne ℂ u₀ v₀) = rankOne ℂ ξ₀ η₀)
    (hg₁ : g (rankOne ℂ u₁ v₀) = rankOne ℂ ξ₁ η₀) :
    ∃ U : H →ₗᵢ[ℂ] H, ∀ ξ : H, ‖ξ‖ = 1 → g (rankOne ℂ ξ v₀) = rankOne ℂ (U ξ) η₀ := by
  have hξ01 : ⟪ξ₀, ξ₁⟫_ℂ = 0 := by
    have h := htr _ (rankOne_mem_Umin hu₀ hv₀) _ (rankOne_mem_Umin hu₁ hv₀)
    rw [hg₀, hg₁, rankOneZ_rankOne, rankOneZ_rankOne, horth, zero_mul,
      inner_self_eq_norm_sq_to_K η₀, hη₀] at h
    simpa using h
  have hξ10 : ⟪ξ₁, ξ₀⟫_ℂ = 0 := by rw [← inner_conj_symm, hξ01, map_zero]
  have horth' : ⟪u₁, u₀⟫_ℂ = 0 := by rw [← inner_conj_symm, horth, map_zero]
  have hfiber (ξ : H) (hξ : ‖ξ‖ = 1) :
      ∃ ζ : H, ‖ζ‖ = 1 ∧ g (rankOne ℂ ξ v₀) = rankOne ℂ ζ η₀ := by
    obtain ⟨ζ, θ, hζ, hθ, hgξ⟩ := mem_Umin_iff.mp (hmaps (rankOne_mem_Umin hξ hv₀))
    have hz0 : ⟪ξ₀, ζ⟫_ℂ * ⟪θ, η₀⟫_ℂ = ⟪u₀, ξ⟫_ℂ := by
      have h := htr _ (rankOne_mem_Umin hu₀ hv₀) _ (rankOne_mem_Umin hξ hv₀)
      rw [hg₀, hgξ, rankOneZ_rankOne, rankOneZ_rankOne, inner_self_eq_norm_sq_to_K, hv₀] at h
      simpa using h
    have hz1 : ⟪ξ₁, ζ⟫_ℂ * ⟪θ, η₀⟫_ℂ = ⟪u₁, ξ⟫_ℂ := by
      have h := htr _ (rankOne_mem_Umin hu₁ hv₀) _ (rankOne_mem_Umin hξ hv₀)
      rw [hg₁, hgξ, rankOneZ_rankOne, rankOneZ_rankOne, inner_self_eq_norm_sq_to_K, hv₀] at h
      simpa using h
    have hθ_le : ‖⟪θ, η₀⟫_ℂ‖ ^ 2 ≤ 1 := sq_norm_inner_le_one hθ hη₀
    set r : H := ξ - ⟪u₀, ξ⟫_ℂ • u₀ - ⟪u₁, ξ⟫_ℂ • u₁
    have hpyth2 : ‖ξ‖ ^ 2 = ‖⟪u₀, ξ⟫_ℂ‖ ^ 2 + ‖⟪u₁, ξ⟫_ℂ‖ ^ 2 + ‖r‖ ^ 2 := by
      linarith [norm_sub_orthonormal_pair_sq hu₀ hu₁ horth ξ]
    have hθ_norm1 : ‖⟪θ, η₀⟫_ℂ‖ = 1 := by
      by_cases hr_zero : r = 0
      · have hsum1 : ‖⟪u₀, ξ⟫_ℂ‖ ^ 2 + ‖⟪u₁, ξ⟫_ℂ‖ ^ 2 = 1 := by
          rw [hr_zero, norm_zero, hξ] at hpyth2; linarith
        have hbessel : ‖⟪ξ₀, ζ⟫_ℂ‖ ^ 2 + ‖⟪ξ₁, ζ⟫_ℂ‖ ^ 2 ≤ 1 := by
          simpa [hζ] using bessel_two hξ₀ hξ₁ hξ01 ζ
        have hn0 := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hz0
        have hn1 := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hz1
        simp only [norm_mul, mul_pow] at hn0 hn1
        exact eq_one_of_sq_eq_one (norm_nonneg _) (by nlinarith [sq_nonneg ‖⟪θ, η₀⟫_ℂ‖])
      · let u₂ : H := ‖r‖⁻¹ • r
        have hu₂ : ‖u₂‖ = 1 := by
          simp [u₂, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hr_zero)]
        have hr0 : ⟪u₀, r⟫_ℂ = 0 := by
          simp [r, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hu₀, horth]
        have hr1 : ⟪u₁, r⟫_ℂ = 0 := by
          simp [r, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hu₁, horth']
        have h02 : ⟪u₀, u₂⟫_ℂ = 0 := by
          rw [show u₂ = (‖r‖ : ℂ)⁻¹ • r from by rw [← Complex.ofReal_inv, Complex.coe_smul],
            inner_smul_right, hr0, mul_zero]
        have h12 : ⟪u₁, u₂⟫_ℂ = 0 := by
          rw [show u₂ = (‖r‖ : ℂ)⁻¹ • r from by rw [← Complex.ofReal_inv, Complex.coe_smul],
            inner_smul_right, hr1, mul_zero]
        have h20 : ⟪u₂, u₀⟫_ℂ = 0 := by rw [← inner_conj_symm, h02, map_zero]
        have h21 : ⟪u₂, u₁⟫_ℂ = 0 := by rw [← inner_conj_symm, h12, map_zero]
        obtain ⟨ξ₂_raw, η₂, hξ₂_raw, hη₂, hgu₂⟩ :=
          mem_Umin_iff.mp (hmaps (rankOne_mem_Umin hu₂ hv₀))
        have hη₀₂ : ‖⟪η₀, η₂⟫_ℂ‖ = 1 := by
          rcases orthonormal_pair_dichotomy hmaps htr hu₀ hu₂ h02 hv₀ hξ₀ hη₀ hξ₂_raw hη₂
              hg₀ hgu₂ with h | h0
          · exact h
          · rcases orthonormal_pair_dichotomy hmaps htr hu₁ hu₂ h12 hv₀ hξ₁ hη₀ hξ₂_raw hη₂
                hg₁ hgu₂ with h | h1
            · exact h
            · obtain ⟨β, _, hξ₂_eq⟩ := (norm_inner_eq_one_iff_exists_smul hξ₀ hξ₂_raw).mp h0
              have horth_bad : ⟪ξ₁, ξ₂_raw⟫_ℂ = 0 := by
                rw [hξ₂_eq, inner_smul_right, hξ10, mul_zero]
              rw [horth_bad, norm_zero] at h1
              norm_num at h1
        obtain ⟨α₂, hα₂, hη₂_eq⟩ := (norm_inner_eq_one_iff_exists_smul hη₀ hη₂).mp hη₀₂
        let ξ₂ : H := star α₂ • ξ₂_raw
        have hξ₂ : ‖ξ₂‖ = 1 := by simp [ξ₂, norm_smul, hα₂, hξ₂_raw]
        have hgu₂' : g (rankOne ℂ u₂ v₀) = rankOne ℂ ξ₂ η₀ := by
          rw [hgu₂, hη₂_eq, rankOne_smul_right, ← rankOne_smul_left]
        have hξ02 : ⟪ξ₀, ξ₂⟫_ℂ = 0 := by
          have h := htr _ (rankOne_mem_Umin hu₀ hv₀) _ (rankOne_mem_Umin hu₂ hv₀)
          rw [hg₀, hgu₂', rankOneZ_rankOne, rankOneZ_rankOne, h02, zero_mul,
            inner_self_eq_norm_sq_to_K, hη₀] at h
          simpa using h
        have hξ12 : ⟪ξ₁, ξ₂⟫_ℂ = 0 := by
          have h := htr _ (rankOne_mem_Umin hu₁ hv₀) _ (rankOne_mem_Umin hu₂ hv₀)
          rw [hg₁, hgu₂', rankOneZ_rankOne, rankOneZ_rankOne, h12, zero_mul,
            inner_self_eq_norm_sq_to_K, hη₀] at h
          simpa using h
        have hz2 : ⟪ξ₂, ζ⟫_ℂ * ⟪θ, η₀⟫_ℂ = ⟪u₂, ξ⟫_ℂ := by
          have h := htr _ (rankOne_mem_Umin hu₂ hv₀) _ (rankOne_mem_Umin hξ hv₀)
          rw [hgu₂', hgξ, rankOneZ_rankOne, rankOneZ_rankOne,
            inner_self_eq_norm_sq_to_K, hv₀] at h
          simpa using h
        have hu₂ξ_norm : ‖⟪u₂, ξ⟫_ℂ‖ ^ 2 = ‖r‖ ^ 2 := by
          have hr_ne : (‖r‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hr_zero)
          have h1 : ⟪u₂, ξ⟫_ℂ = ⟪u₂, r⟫_ℂ := by
            simp [r, inner_sub_right, inner_smul_right, h20, h21]
          rw [h1]
          have h2 : ⟪u₂, r⟫_ℂ = (‖r‖ : ℂ) := by
            rw [show u₂ = (‖r‖ : ℂ)⁻¹ • r from by rw [← Complex.ofReal_inv, Complex.coe_smul],
              inner_smul_left, inner_self_eq_norm_sq_to_K (𝕜 := ℂ) r, map_inv₀,
              Complex.conj_ofReal]
            field_simp [hr_ne]
            norm_cast
          rw [h2, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
        have hsum1 : (‖⟪u₀, ξ⟫_ℂ‖ ^ 2 + ‖⟪u₁, ξ⟫_ℂ‖ ^ 2) + ‖⟪u₂, ξ⟫_ℂ‖ ^ 2 = 1 := by
          rw [hu₂ξ_norm, ← hpyth2, hξ, one_pow]
        have hbessel : (‖⟪ξ₀, ζ⟫_ℂ‖ ^ 2 + ‖⟪ξ₁, ζ⟫_ℂ‖ ^ 2) + ‖⟪ξ₂, ζ⟫_ℂ‖ ^ 2 ≤ 1 := by
          simpa [hζ] using bessel_three hξ₀ hξ₁ hξ₂ hξ01 hξ02 hξ12 ζ
        have hn0 := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hz0
        have hn1 := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hz1
        have hn2 := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hz2
        simp only [norm_mul, mul_pow] at hn0 hn1 hn2
        exact eq_one_of_sq_eq_one (norm_nonneg _) (by nlinarith [sq_nonneg ‖⟪θ, η₀⟫_ℂ‖])
    obtain ⟨β, hβ, hθ_eq⟩ := (norm_inner_eq_one_iff_exists_smul hη₀ hθ).mp
      (by rwa [norm_inner_symm])
    refine ⟨star β • ζ, by simp [norm_smul, hβ, hζ], ?_⟩
    rw [hgξ, hθ_eq, rankOne_smul_right, ← rankOne_smul_left]
  let U₀ : H → H := fun ξ ↦ g (rankOne ℂ ξ v₀) η₀
  have hU₀_spec (ξ : H) (hξ : ‖ξ‖ = 1) :
      ‖U₀ ξ‖ = 1 ∧ g (rankOne ℂ ξ v₀) = rankOne ℂ (U₀ ξ) η₀ := by
    obtain ⟨ζ, hζ, heq⟩ := hfiber ξ hξ
    have hval : U₀ ξ = ζ := by simp [U₀, heq, rankOne_apply, inner_self_eq_norm_sq_to_K, hη₀]
    rw [hval]
    exact ⟨hζ, heq⟩
  have hU₀_inner (ξ ζ : H) (hξ : ‖ξ‖ = 1) (hζ : ‖ζ‖ = 1) :
      ⟪U₀ ξ, U₀ ζ⟫_ℂ = ⟪ξ, ζ⟫_ℂ := by
    have h := htr _ (rankOne_mem_Umin hξ hv₀) _ (rankOne_mem_Umin hζ hv₀)
    rw [(hU₀_spec ξ hξ).2, (hU₀_spec ζ hζ).2, rankOneZ_rankOne, rankOneZ_rankOne,
      inner_self_eq_norm_sq_to_K η₀, inner_self_eq_norm_sq_to_K v₀, hη₀, hv₀] at h
    simpa using h
  obtain ⟨U, hU⟩ := exists_linearIsometry_of_sphere_inner_eq U₀ hU₀_inner
  refine ⟨U, fun ξ hξ ↦ ?_⟩
  rw [hU ξ hξ, (hU₀_spec ξ hξ).2]

private lemma left_fiber_isometry {g : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (hmaps : Set.MapsTo g (Umin H) (Umin H))
    (htr : ∀ e ∈ Umin H, ∀ v ∈ Umin H, rankOneZ (g e) (g v) = rankOneZ e v)
    {u₀ v₀ v₁ ξ₀ η₀ η₁ : H}
    (hu₀ : ‖u₀‖ = 1) (hv₀ : ‖v₀‖ = 1) (hv₁ : ‖v₁‖ = 1) (horth : ⟪v₀, v₁⟫_ℂ = 0)
    (hξ₀ : ‖ξ₀‖ = 1) (hη₀ : ‖η₀‖ = 1) (hη₁ : ‖η₁‖ = 1)
    (hg₀ : g (rankOne ℂ u₀ v₀) = rankOne ℂ ξ₀ η₀)
    (hg₁ : g (rankOne ℂ u₀ v₁) = rankOne ℂ ξ₀ η₁) :
    ∃ V : H →ₗᵢ[ℂ] H, ∀ η : H, ‖η‖ = 1 → g (rankOne ℂ u₀ η) = rankOne ℂ ξ₀ (V η) := by
  let g_adj : (H →L[ℂ] H) → (H →L[ℂ] H) :=
    fun e ↦ ContinuousLinearMap.adjoint (g (ContinuousLinearMap.adjoint e))
  have hg_adj_maps : Set.MapsTo g_adj (Umin H) (Umin H) := fun e he ↦
    adjoint_mem_Umin_iff.mpr (hmaps (adjoint_mem_Umin_iff.mpr he))
  have hg_adj_tr : ∀ e ∈ Umin H, ∀ v ∈ Umin H, rankOneZ (g_adj e) (g_adj v) = rankOneZ e v := by
    intro e he v hv
    have he' : ContinuousLinearMap.adjoint e ∈ Umin H := adjoint_mem_Umin_iff.mpr he
    have hv' : ContinuousLinearMap.adjoint v ∈ Umin H := adjoint_mem_Umin_iff.mpr hv
    rw [rankOneZ_adjoint (hmaps he') (hmaps hv'), htr _ hv' _ he', rankOneZ_adjoint hv he]
  obtain ⟨V, hV⟩ := right_fiber_isometry hg_adj_maps hg_adj_tr hv₀ hv₁ horth hu₀ hη₀ hη₁ hξ₀
    (by simp [g_adj, InnerProductSpace.adjoint_rankOne, hg₀])
    (by simp [g_adj, InnerProductSpace.adjoint_rankOne, hg₁])
  refine ⟨V, fun η hη ↦ ?_⟩
  simpa [g_adj, InnerProductSpace.adjoint_rankOne] using congrArg ContinuousLinearMap.adjoint
    (hV η hη)

private lemma right_fiber_no_orthogonal_offdiag
    (hrank : 2 ≤ Module.rank ℂ H)
    {g : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (hmaps : Set.MapsTo g (Umin H) (Umin H))
    (hsurj : Set.SurjOn g (Umin H) (Umin H))
    (htr : ∀ e ∈ Umin H, ∀ v ∈ Umin H, rankOneZ (g e) (g v) = rankOneZ e v)
    (U_li : H →ₗᵢ[ℂ] H)
    {u₀ u₁ η₀ a₁' : H}
    (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1) (horth : ⟪u₀, u₁⟫_ℂ = 0)
    (hη₀ : ‖η₀‖ = 1) (ha₁' : ‖a₁'‖ = 1)
    (hU_li : ∀ ξ : H, ‖ξ‖ = 1 → g (rankOne ℂ ξ u₀) = rankOne ℂ (U_li ξ) η₀)
    (hgu₀u₁' : g (rankOne ℂ u₀ u₁) = rankOne ℂ a₁' η₀) : False := by
  have horth' : ⟪u₁, u₀⟫_ℂ = 0 := by rw [← inner_conj_symm, horth, map_zero]
  obtain ⟨η₁', hη₁', hη₀η₁'⟩ := exists_unit_orthogonal hrank hη₀
  obtain ⟨e', he'_mem, hge'⟩ := hsurj (rankOne_mem_Umin ha₁' hη₁')
  obtain ⟨x, y, hx, hy, rfl⟩ := mem_Umin_iff.mp he'_mem
  have hu₀y : ⟪u₀, y⟫_ℂ = 0 := by
    have h := htr _ (rankOne_mem_Umin hx hy) _ (rankOne_mem_Umin hx hu₀)
    rw [hge', hU_li x hx, rankOneZ_rankOne, rankOneZ_rankOne, hη₀η₁', mul_zero,
      inner_self_eq_norm_sq_to_K x, hx] at h
    simpa using h.symm
  have hUx_a₁' : ⟪U_li x, a₁'⟫_ℂ = 0 := by
    have h := htr _ (rankOne_mem_Umin hx hu₀) _ (rankOne_mem_Umin hu₀ hu₁)
    rw [hU_li x hx, hgu₀u₁', rankOneZ_rankOne, rankOneZ_rankOne, horth', mul_zero,
      inner_self_eq_norm_sq_to_K η₀, hη₀] at h
    simpa using h
  let z₁ : H := halfC • (u₀ + y)
  have hz₁ : ‖z₁‖ = 1 := norm_halfAdd_eq_one hu₀ hy hu₀y
  obtain ⟨p₁, q₁, hp₁, hq₁, hgz₁⟩ := mem_Umin_iff.mp (hmaps (rankOne_mem_Umin hx hz₁))
  have hUx_norm : ‖U_li x‖ = 1 := by rw [U_li.norm_map, hx]
  have hyu₀ : ⟪y, u₀⟫_ℂ = 0 := by rw [← inner_conj_symm, hu₀y, map_zero]
  have htr_u₀ : ⟪U_li x, p₁⟫_ℂ * ⟪q₁, η₀⟫_ℂ = halfC := by
    have ha := htr _ (rankOne_mem_Umin hx hu₀) _ (rankOne_mem_Umin hx hz₁)
    rw [hU_li x hx, hgz₁, rankOneZ_rankOne, rankOneZ_rankOne, inner_self_eq_norm_sq_to_K x, hx,
      RCLike.ofReal_one, one_pow, one_mul] at ha
    have hu₀z₁ : ⟪z₁, u₀⟫_ℂ = halfC := by
      rw [show z₁ = halfC • (u₀ + y) from rfl, inner_smul_left, inner_add_left,
        inner_self_eq_norm_sq_to_K, hu₀, hyu₀, RCLike.ofReal_one, one_pow, add_zero,
        show starRingEnd ℂ halfC = halfC from halfC_star, mul_one]
    rwa [hu₀z₁] at ha
  have htr_y : ⟪a₁', p₁⟫_ℂ * ⟪q₁, η₁'⟫_ℂ = halfC := by
    have hb := htr _ (rankOne_mem_Umin hx hy) _ (rankOne_mem_Umin hx hz₁)
    rw [hge', hgz₁, rankOneZ_rankOne, rankOneZ_rankOne, inner_self_eq_norm_sq_to_K x, hx,
      RCLike.ofReal_one, one_pow, one_mul] at hb
    have hyz₁ : ⟪z₁, y⟫_ℂ = halfC := by
      rw [show z₁ = halfC • (u₀ + y) from rfl, inner_smul_left, inner_add_left,
        inner_self_eq_norm_sq_to_K, hy, hu₀y, RCLike.ofReal_one, one_pow, zero_add,
        show starRingEnd ℂ halfC = halfC from halfC_star, mul_one]
    rwa [hyz₁] at hb
  have hn1 := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) htr_u₀
  have hn2 := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) htr_y
  simp only [norm_mul, mul_pow, halfC_sq] at hn1 hn2
  obtain ⟨_, _, hq10, hq11, _⟩ := split_half_orthonormal_two hUx_norm ha₁' hUx_a₁' hp₁
    (by simpa [hq₁, hη₀] using norm_inner_le_norm (𝕜 := ℂ) q₁ η₀)
    (by simpa [hq₁, hη₁'] using norm_inner_le_norm (𝕜 := ℂ) q₁ η₁') hn1 hn2
  have hbes : ‖⟪η₀, q₁⟫_ℂ‖ ^ 2 + ‖⟪η₁', q₁⟫_ℂ‖ ^ 2 ≤ ‖q₁‖ ^ 2 :=
    bessel_two hη₀ hη₁' hη₀η₁' q₁
  rw [norm_inner_symm η₀ q₁, norm_inner_symm η₁' q₁, hq10, hq11, hq₁] at hbes
  norm_num at hbes

private lemma right_fiber_implies_unitary_pair
    (hrank : 2 ≤ Module.rank ℂ H)
    {g : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (hmaps : Set.MapsTo g (Umin H) (Umin H))
    (hsurj : Set.SurjOn g (Umin H) (Umin H))
    (htr : ∀ e ∈ Umin H, ∀ v ∈ Umin H, rankOneZ (g e) (g v) = rankOneZ e v)
    {u₀ u₁ ξ₀ ξ₁ η₀ : H}
    (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1) (horth : ⟪u₀, u₁⟫_ℂ = 0)
    (hξ₀ : ‖ξ₀‖ = 1) (hξ₁ : ‖ξ₁‖ = 1) (hη₀ : ‖η₀‖ = 1)
    (hg₀ : g (rankOne ℂ u₀ u₀) = rankOne ℂ ξ₀ η₀)
    (hg₁ : g (rankOne ℂ u₁ u₀) = rankOne ℂ ξ₁ η₀) :
    ∃ U V : H ≃ₗᵢ[ℂ] H,
      ∀ ξ η : H, ‖ξ‖ = 1 → ‖η‖ = 1 → g (rankOne ℂ ξ η) = rankOne ℂ (U ξ) (V η) := by
  obtain ⟨U_li, hU_li⟩ := right_fiber_isometry hmaps htr hu₀ hu₁ horth hu₀ hξ₀ hξ₁ hη₀ hg₀ hg₁
  let g_adj : (H →L[ℂ] H) → (H →L[ℂ] H) :=
    fun e ↦ ContinuousLinearMap.adjoint (g (ContinuousLinearMap.adjoint e))
  have hg_adj_maps : Set.MapsTo g_adj (Umin H) (Umin H) := fun e he ↦
    adjoint_mem_Umin_iff.mpr (hmaps (adjoint_mem_Umin_iff.mpr he))
  have hg_adj_tr : ∀ e ∈ Umin H, ∀ v ∈ Umin H, rankOneZ (g_adj e) (g_adj v) = rankOneZ e v := by
    intro e he v hv
    have he' : ContinuousLinearMap.adjoint e ∈ Umin H := adjoint_mem_Umin_iff.mpr he
    have hv' : ContinuousLinearMap.adjoint v ∈ Umin H := adjoint_mem_Umin_iff.mpr hv
    rw [rankOneZ_adjoint (hmaps he') (hmaps hv'), htr _ hv' _ he', rankOneZ_adjoint hv he]
  obtain ⟨a₁, b₁, ha₁, hb₁, hgu₀u₁⟩ := mem_Umin_iff.mp (hmaps (rankOne_mem_Umin hu₀ hu₁))
  have hdich := orthonormal_pair_dichotomy hg_adj_maps hg_adj_tr hu₀ hu₁ horth hu₀ hη₀ hξ₀ hb₁ ha₁
    (by simp [g_adj, InnerProductSpace.adjoint_rankOne, hg₀])
    (by simp [g_adj, InnerProductSpace.adjoint_rankOne, hgu₀u₁])
  have hξ₀_a₁ : ‖⟪ξ₀, a₁⟫_ℂ‖ = 1 := by
    rcases hdich with h | hη_b₁
    · exact h
    · exfalso
      obtain ⟨β, hβ, hb₁_eq⟩ := (norm_inner_eq_one_iff_exists_smul hη₀ hb₁).mp hη_b₁
      let a₁' : H := star β • a₁
      have hgu₀u₁' : g (rankOne ℂ u₀ u₁) = rankOne ℂ a₁' η₀ := by
        rw [hgu₀u₁, hb₁_eq, rankOne_smul_right, ← rankOne_smul_left]
      exact right_fiber_no_orthogonal_offdiag hrank hmaps hsurj htr U_li hu₀ hu₁ horth hη₀
        (by simp [a₁', norm_smul, hβ, ha₁]) hU_li hgu₀u₁'
  obtain ⟨α, hα, ha₁_eq⟩ := (norm_inner_eq_one_iff_exists_smul hξ₀ ha₁).mp hξ₀_a₁
  let η₁ : H := star α • b₁
  have hη₁ : ‖η₁‖ = 1 := by simp [η₁, norm_smul, hα, hb₁]
  have hgu₀u₁' : g (rankOne ℂ u₀ u₁) = rankOne ℂ ξ₀ η₁ := by
    rw [hgu₀u₁, ha₁_eq, rankOne_smul_left]
    dsimp only [η₁]
    rw [rankOne_smul_right, star_star]
  obtain ⟨V_li, hV_li⟩ := left_fiber_isometry hmaps htr hu₀ hu₀ hu₁ horth hξ₀ hη₀ hη₁ hg₀ hgu₀u₁'
  have hV_u₀ : V_li u₀ = η₀ := by
    have h := hV_li u₀ hu₀
    rw [hg₀] at h
    have happ := DFunLike.congr_fun h η₀
    have h1 : (1 : ℂ) • ξ₀ = ⟪V_li u₀, η₀⟫_ℂ • ξ₀ := by
      simpa [rankOne_apply, inner_self_eq_norm_sq_to_K, hη₀] using happ
    have hξ₀_ne : ξ₀ ≠ 0 := norm_ne_zero_iff.mp (hξ₀.symm ▸ one_ne_zero)
    exact (eq_of_inner_eq_one_of_unit (by rw [V_li.norm_map, hu₀]) hη₀
      (smul_left_injective ℂ hξ₀_ne h1.symm)).symm
  have hcaseA {ξ η : H} (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1)
      (hu₀ξ : ⟪u₀, ξ⟫_ℂ ≠ 0) (hηu₀ : ⟪η, u₀⟫_ℂ ≠ 0) :
      g (rankOne ℂ ξ η) = rankOne ℂ (U_li ξ) (V_li η) := by
    obtain ⟨a, b, ha, hb, hgξη⟩ := mem_Umin_iff.mp (hmaps (rankOne_mem_Umin hξ hη))
    have h1 : ⟪U_li ξ, a⟫_ℂ * ⟪b, η₀⟫_ℂ = ⟪η, u₀⟫_ℂ := by
      have h := htr _ (rankOne_mem_Umin hξ hu₀) _ (rankOne_mem_Umin hξ hη)
      rw [hU_li ξ hξ, hgξη, rankOneZ_rankOne, rankOneZ_rankOne, inner_self_eq_norm_sq_to_K ξ,
        hξ] at h
      simpa using h
    have h2 : ⟪ξ₀, a⟫_ℂ * ⟪b, V_li η⟫_ℂ = ⟪u₀, ξ⟫_ℂ := by
      have h := htr _ (rankOne_mem_Umin hu₀ hη) _ (rankOne_mem_Umin hξ hη)
      rw [hV_li η hη, hgξη, rankOneZ_rankOne, rankOneZ_rankOne, inner_self_eq_norm_sq_to_K η,
        hη] at h
      simpa using h
    have h3 : ⟪ξ₀, a⟫_ℂ * ⟪b, η₀⟫_ℂ = ⟪u₀, ξ⟫_ℂ * ⟪η, u₀⟫_ℂ := by
      have h := htr _ (rankOne_mem_Umin hu₀ hu₀) _ (rankOne_mem_Umin hξ hη)
      rwa [hg₀, hgξη, rankOneZ_rankOne, rankOneZ_rankOne] at h
    have hprod_one : ⟪U_li ξ, a⟫_ℂ * ⟪b, V_li η⟫_ℂ = 1 := by
      have hmul : (⟪ξ₀, a⟫_ℂ * ⟪b, η₀⟫_ℂ) * (⟪U_li ξ, a⟫_ℂ * ⟪b, V_li η⟫_ℂ) =
          (⟪ξ₀, a⟫_ℂ * ⟪b, η₀⟫_ℂ) * 1 := by
        calc (⟪ξ₀, a⟫_ℂ * ⟪b, η₀⟫_ℂ) * (⟪U_li ξ, a⟫_ℂ * ⟪b, V_li η⟫_ℂ)
            = (⟪U_li ξ, a⟫_ℂ * ⟪b, η₀⟫_ℂ) * (⟪ξ₀, a⟫_ℂ * ⟪b, V_li η⟫_ℂ) := by ring
          _ = ⟪η, u₀⟫_ℂ * ⟪u₀, ξ⟫_ℂ := by rw [h1, h2]
          _ = (⟪ξ₀, a⟫_ℂ * ⟪b, η₀⟫_ℂ) * 1 := by rw [h3]; ring
      exact mul_left_cancel₀ (by rw [h3]; exact mul_ne_zero hu₀ξ hηu₀) hmul
    have hUξ_norm : ‖U_li ξ‖ = 1 := by rw [U_li.norm_map, hξ]
    have hVη_norm : ‖V_li η‖ = 1 := by rw [V_li.norm_map, hη]
    have hcs1 : ‖⟪U_li ξ, a⟫_ℂ‖ ≤ 1 := by simpa [hUξ_norm, ha] using norm_inner_le_norm (U_li ξ) a
    have hcs2 : ‖⟪b, V_li η⟫_ℂ‖ ≤ 1 := by simpa [hb, hVη_norm] using norm_inner_le_norm b (V_li η)
    have hnorm_prod : ‖⟪U_li ξ, a⟫_ℂ‖ * ‖⟪b, V_li η⟫_ℂ‖ = 1 := by
      simpa [norm_mul] using congrArg norm hprod_one
    have hn1 : ‖⟪U_li ξ, a⟫_ℂ‖ = 1 := by
      nlinarith [norm_nonneg ⟪U_li ξ, a⟫_ℂ, norm_nonneg ⟪b, V_li η⟫_ℂ]
    have hn2 : ‖⟪b, V_li η⟫_ℂ‖ = 1 := by
      nlinarith [norm_nonneg ⟪U_li ξ, a⟫_ℂ, norm_nonneg ⟪b, V_li η⟫_ℂ]
    obtain ⟨ω₁, hω₁, ha_eq⟩ := (norm_inner_eq_one_iff_exists_smul hUξ_norm ha).mp hn1
    obtain ⟨ω₂, hω₂, hVη_eq⟩ := (norm_inner_eq_one_iff_exists_smul hb hVη_norm).mp hn2
    have hω_prod : ω₁ * ω₂ = 1 := by
      have h := hprod_one
      rw [ha_eq, hVη_eq, inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
        inner_self_eq_norm_sq_to_K, hUξ_norm, hb] at h
      simpa using h
    have hb_eq : b = ω₁ • V_li η := by
      have hω₂_mul : star ω₂ * ω₂ = 1 := by
        rw [Complex.star_def, Complex.conj_mul', hω₂]; norm_num
      have hω₁_eq : ω₁ = star ω₂ := by
        calc ω₁ = (ω₁ * ω₂) * star ω₂ := by rw [mul_assoc, mul_comm ω₂, hω₂_mul, mul_one]
          _ = star ω₂ := by rw [hω_prod, one_mul]
      calc b = (star ω₂ * ω₂) • b := by rw [hω₂_mul, one_smul]
        _ = star ω₂ • (ω₂ • b) := (smul_smul _ _ _).symm
        _ = ω₁ • V_li η := by rw [← hω₁_eq, ← hVη_eq]
    rw [hgξη, ha_eq, hb_eq, rankOne_unit_smul_both hω₁]
  have hhop {η : H} (hη : ‖η‖ = 1) (hu₀η : ⟪u₀, η⟫_ℂ ≠ 0) :
      ∀ ξ : H, ‖ξ‖ = 1 → g (rankOne ℂ ξ η) = rankOne ℂ (U_li ξ) (V_li η) := by
    let ζ₀ : H := halfC • (u₀ + u₁)
    let ζ₁ : H := halfC • (u₀ - u₁)
    have hζ₀ : ‖ζ₀‖ = 1 := norm_halfAdd_eq_one hu₀ hu₁ horth
    have hζ₁ : ‖ζ₁‖ = 1 := norm_halfSub_eq_one hu₀ hu₁ horth
    have hζ_orth : ⟪ζ₀, ζ₁⟫_ℂ = 0 := inner_halfAdd_halfSub hu₀ hu₁ horth
    have hηu₀ : ⟪η, u₀⟫_ℂ ≠ 0 := fun h0 ↦ hu₀η (by rw [← inner_conj_symm, h0, map_zero])
    have hu₀ζ₀ : ⟪u₀, ζ₀⟫_ℂ ≠ 0 := by
      rw [show ⟪u₀, ζ₀⟫_ℂ = halfC by
        simp [ζ₀, inner_smul_right, inner_add_right, inner_self_eq_norm_sq_to_K, hu₀, horth]]
      exact halfC_ne_zero
    have hu₀ζ₁ : ⟪u₀, ζ₁⟫_ℂ ≠ 0 := by
      rw [show ⟪u₀, ζ₁⟫_ℂ = halfC by
        simp [ζ₁, inner_smul_right, inner_sub_right, inner_self_eq_norm_sq_to_K, hu₀, horth]]
      exact halfC_ne_zero
    obtain ⟨U', hU'⟩ := right_fiber_isometry hmaps htr hζ₀ hζ₁ hζ_orth hη
      (by rw [U_li.norm_map, hζ₀]) (by rw [U_li.norm_map, hζ₁]) (by rw [V_li.norm_map, hη])
      (hcaseA hζ₀ hη hu₀ζ₀ hηu₀) (hcaseA hζ₁ hη hu₀ζ₁ hηu₀)
    intro ξ hξ
    have hinner1 : ⟪U_li ξ, U' ξ⟫_ℂ = 1 := by
      have h := htr _ (rankOne_mem_Umin hξ hu₀) _ (rankOne_mem_Umin hξ hη)
      rw [hU_li ξ hξ, hU' ξ hξ, rankOneZ_rankOne, rankOneZ_rankOne, inner_self_eq_norm_sq_to_K ξ,
        hξ, ← hV_u₀, V_li.inner_map_map] at h
      rw [RCLike.ofReal_one, one_pow, one_mul] at h
      exact mul_right_cancel₀ hηu₀ (h.trans (one_mul _).symm)
    rw [hU' ξ hξ, eq_of_inner_eq_one_of_unit (by rw [U_li.norm_map, hξ])
      (by rw [U'.norm_map, hξ]) hinner1]
  have hall_pairs (ξ η : H) (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) :
      g (rankOne ℂ ξ η) = rankOne ℂ (U_li ξ) (V_li η) := by
    by_cases hu₀η : ⟪u₀, η⟫_ℂ = 0
    · let w₁ : H := halfC • (u₀ + η)
      let w₂ : H := halfC • (u₀ - η)
      have hw₁ : ‖w₁‖ = 1 := norm_halfAdd_eq_one hu₀ hη hu₀η
      have hw₂ : ‖w₂‖ = 1 := norm_halfSub_eq_one hu₀ hη hu₀η
      have hu₀w₁ : ⟪u₀, w₁⟫_ℂ ≠ 0 := by
        rw [show ⟪u₀, w₁⟫_ℂ = halfC by
          simp [w₁, inner_smul_right, inner_add_right, inner_self_eq_norm_sq_to_K, hu₀, hu₀η]]
        exact halfC_ne_zero
      have hu₀w₂ : ⟪u₀, w₂⟫_ℂ ≠ 0 := by
        rw [show ⟪u₀, w₂⟫_ℂ = halfC by
          simp [w₂, inner_smul_right, inner_sub_right, inner_self_eq_norm_sq_to_K, hu₀, hu₀η]]
        exact halfC_ne_zero
      have hgw₁ := hhop hw₁ hu₀w₁ ξ hξ
      have hgw₂ := hhop hw₂ hu₀w₂ ξ hξ
      obtain ⟨a, b, ha, hb, hgξη⟩ := mem_Umin_iff.mp (hmaps (rankOne_mem_Umin hξ hη))
      have hVw_orth : ⟪V_li w₁, V_li w₂⟫_ℂ = 0 := by
        rw [V_li.inner_map_map, inner_halfAdd_halfSub hu₀ hη hu₀η]
      have hVw₁_norm : ‖V_li w₁‖ = 1 := by rw [V_li.norm_map, hw₁]
      have hVw₂_norm : ‖V_li w₂‖ = 1 := by rw [V_li.norm_map, hw₂]
      have hz1 : ⟪U_li ξ, a⟫_ℂ * ⟪b, V_li w₁⟫_ℂ = halfC := by
        have h := htr _ (rankOne_mem_Umin hξ hw₁) _ (rankOne_mem_Umin hξ hη)
        rw [hgw₁, hgξη, rankOneZ_rankOne, rankOneZ_rankOne, inner_self_eq_norm_sq_to_K ξ, hξ] at h
        have hηw₁ : ⟪η, w₁⟫_ℂ = halfC := by
          rw [show w₁ = halfC • (u₀ + η) from rfl, inner_smul_right, inner_add_right,
            ← inner_conj_symm η u₀, hu₀η, map_zero, zero_add,
            inner_self_eq_norm_sq_to_K, hη, RCLike.ofReal_one, one_pow, mul_one]
        rw [hηw₁, RCLike.ofReal_one, one_pow, one_mul] at h
        exact h
      have hz2 : ⟪U_li ξ, a⟫_ℂ * ⟪b, V_li w₂⟫_ℂ = -halfC := by
        have h := htr _ (rankOne_mem_Umin hξ hw₂) _ (rankOne_mem_Umin hξ hη)
        rw [hgw₂, hgξη, rankOneZ_rankOne, rankOneZ_rankOne, inner_self_eq_norm_sq_to_K ξ, hξ] at h
        have hηw₂ : ⟪η, w₂⟫_ℂ = -halfC := by
          rw [show w₂ = halfC • (u₀ - η) from rfl, inner_smul_right, inner_sub_right,
            ← inner_conj_symm η u₀, hu₀η, map_zero, zero_sub,
            inner_self_eq_norm_sq_to_K, hη, RCLike.ofReal_one, one_pow, mul_neg_one]
        rw [hηw₂, RCLike.ofReal_one, one_pow, one_mul] at h
        exact h
      have hn1 := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hz1
      have hn2 := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hz2
      simp only [norm_mul, norm_neg, mul_pow, halfC_sq] at hn1 hn2
      rw [norm_inner_symm b (V_li w₁), mul_comm] at hn1
      rw [norm_inner_symm b (V_li w₂), mul_comm] at hn2
      have hUξ_norm : ‖U_li ξ‖ = 1 := by rw [U_li.norm_map, hξ]
      have ha_le : ‖⟪U_li ξ, a⟫_ℂ‖ ≤ 1 := by
        simpa [hUξ_norm, ha] using norm_inner_le_norm (U_li ξ) a
      obtain ⟨hb1_sq, hb2_sq, ha_norm1, _, hb_decomp⟩ :=
        split_half_orthonormal_two hVw₁_norm hVw₂_norm hVw_orth hb ha_le ha_le hn1 hn2
      obtain ⟨ω, hω, ha_eq⟩ := (norm_inner_eq_one_iff_exists_smul hUξ_norm ha).mp ha_norm1
      have hUξa : ⟪U_li ξ, a⟫_ℂ = ω := by
        simp [ha_eq, inner_smul_right, inner_self_eq_norm_sq_to_K, hUξ_norm]
      have hb_Vw1 : ⟪V_li w₁, b⟫_ℂ = halfC * ω := by
        have h1 : ω * star ⟪V_li w₁, b⟫_ℂ = halfC := by
          rw [Complex.star_def, inner_conj_symm, ← hUξa]; exact hz1
        have h2 := eq_mul_of_unit_mul_star_eq hω h1
        simpa [halfC_star] using h2
      have hb_Vw2 : ⟪V_li w₂, b⟫_ℂ = -halfC * ω := by
        have h1 : ω * star ⟪V_li w₂, b⟫_ℂ = -halfC := by
          rw [Complex.star_def, inner_conj_symm, ← hUξa]; exact hz2
        have h2 := eq_mul_of_unit_mul_star_eq hω h1
        simpa [halfC_star] using h2
      have hb_eq : b = ω • V_li η := by
        have hη_lin : halfC • (w₁ - w₂) = η := by
          calc halfC • (w₁ - w₂)
              = (halfC * halfC * 2) • η := by simp [w₁, w₂]; module
            _ = η := by rw [halfC_mul_self]; norm_num
        calc b = (halfC * ω) • V_li w₁ + (-halfC * ω) • V_li w₂ := by
              rw [hb_decomp, hb_Vw1, hb_Vw2]
          _ = ω • V_li (halfC • (w₁ - w₂)) := by
              rw [V_li.map_smul halfC (w₁ - w₂), V_li.map_sub w₁ w₂]
              module
          _ = ω • V_li η := by rw [hη_lin]
      rw [hgξη, ha_eq, hb_eq, rankOne_unit_smul_both hω]
    · exact hhop hη hu₀η ξ hξ
  have hU_surj : Function.Surjective U_li := by
    intro y
    by_cases hy : y = 0
    · exact ⟨0, by simp [hy]⟩
    · let y_unit : H := ‖y‖⁻¹ • y
      have hy_unit : ‖y_unit‖ = 1 := by
        simp [y_unit, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
      obtain ⟨e, he_mem, hge⟩ := hsurj (rankOne_mem_Umin hy_unit hη₀)
      obtain ⟨ξ, η, hξ, hη, rfl⟩ := mem_Umin_iff.mp he_mem
      have h1 := hall_pairs ξ η hξ hη
      rw [hge] at h1
      have happ := DFunLike.congr_fun h1 η₀
      have hy_eq : y_unit = ⟪V_li η, η₀⟫_ℂ • U_li ξ := by
        rw [rankOne_apply, rankOne_apply, inner_self_eq_norm_sq_to_K, hη₀,
          RCLike.ofReal_one, one_pow, one_smul] at happ
        exact happ
      refine ⟨(‖y‖ : ℂ) • (⟪V_li η, η₀⟫_ℂ • ξ), ?_⟩
      rw [map_smul, map_smul, ← hy_eq]
      simp only [y_unit, ← Complex.coe_smul, smul_smul]
      have hy_ne : (‖y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hy)
      rw [Complex.ofReal_inv, mul_inv_cancel₀ hy_ne, one_smul]
  have hV_surj : Function.Surjective V_li := by
    intro z
    by_cases hz : z = 0
    · exact ⟨0, by simp [hz]⟩
    · let z_unit : H := ‖z‖⁻¹ • z
      have hz_unit : ‖z_unit‖ = 1 := by
        simp [z_unit, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
      obtain ⟨e, he_mem, hge⟩ := hsurj (rankOne_mem_Umin hξ₀ hz_unit)
      obtain ⟨ξ, η, hξ, hη, rfl⟩ := mem_Umin_iff.mp he_mem
      have h1 := congrArg ContinuousLinearMap.adjoint (hall_pairs ξ η hξ hη)
      rw [hge, InnerProductSpace.adjoint_rankOne, InnerProductSpace.adjoint_rankOne] at h1
      have happ := DFunLike.congr_fun h1 ξ₀
      have hz_eq : z_unit = ⟪U_li ξ, ξ₀⟫_ℂ • V_li η := by
        rw [rankOne_apply, rankOne_apply, inner_self_eq_norm_sq_to_K, hξ₀,
          RCLike.ofReal_one, one_pow, one_smul] at happ
        exact happ
      refine ⟨(‖z‖ : ℂ) • (⟪U_li ξ, ξ₀⟫_ℂ • η), ?_⟩
      rw [map_smul, map_smul, ← hz_eq]
      simp only [z_unit, ← Complex.coe_smul, smul_smul]
      have hz_ne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
      rw [Complex.ofReal_inv, mul_inv_cancel₀ hz_ne, one_smul]
  let U : H ≃ₗᵢ[ℂ] H := LinearIsometryEquiv.ofSurjective U_li hU_surj
  let V : H ≃ₗᵢ[ℂ] H := LinearIsometryEquiv.ofSurjective V_li hV_surj
  refine ⟨U, V, fun ξ η hξ hη ↦ ?_⟩
  simp only [U, V, LinearIsometryEquiv.coe_ofSurjective]
  exact hall_pairs ξ η hξ hη

end RightFiberAnalysis

/-! ### Section 5: Molnár's Rank-One Partial-Isometry Rigidity Theorems -/

section MainTheorems

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma rankOne_comp_linearIsometryEquiv (U V : H ≃ₗᵢ[ℂ] H) (ξ η : H) :
    (U : H →L[ℂ] H) ∘L rankOne ℂ ξ η ∘L (V.symm : H →L[ℂ] H) =
      rankOne ℂ (U ξ) (V η) := by
  ext x
  simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_coe'', rankOne_apply,
    map_smul]
  congr 1
  calc ⟪η, V.symm x⟫_ℂ
      = ⟪V η, V (V.symm x)⟫_ℂ := (V.inner_map_map η (V.symm x)).symm
    _ = ⟪V η, x⟫_ℂ := by simp

private lemma rankOne_comp_antiunitary (U V : H ≃ₗᵢ⋆[ℂ] H) (ξ η : H) :
    (U : H →L⋆[ℂ] H) ∘SL ContinuousLinearMap.adjoint (rankOne ℂ ξ η) ∘SL (V.symm : H →L⋆[ℂ] H) =
      rankOne ℂ (U η) (V ξ) := by
  ext x
  rw [InnerProductSpace.adjoint_rankOne]
  simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_coe'', rankOne_apply,
    map_smulₛₗ]
  congr 1
  calc starRingEnd ℂ ⟪ξ, V.symm x⟫_ℂ
      = ⟪V ξ, V (V.symm x)⟫_ℂ := (antiunitary_inner_map_map V ξ (V.symm x)).symm
    _ = ⟪V ξ, x⟫_ℂ := by simp

omit [CompleteSpace H] in
private lemma rankOne_comp_antiunitary_noAdj (U V : H ≃ₗᵢ⋆[ℂ] H) (ξ η : H) :
    (U : H →L⋆[ℂ] H) ∘SL rankOne ℂ ξ η ∘SL (V.symm : H →L⋆[ℂ] H) =
      rankOne ℂ (U ξ) (V η) := by
  ext x
  simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_coe'', rankOne_apply,
    map_smulₛₗ]
  congr 1
  calc starRingEnd ℂ ⟪η, V.symm x⟫_ℂ
      = ⟪V η, V (V.symm x)⟫_ℂ := (antiunitary_inner_map_map V η (V.symm x)).symm
    _ = ⟪V η, x⟫_ℂ := by simp

omit [CompleteSpace H] in
private lemma conjOp_eq_rankOne_rev {J : H ≃ₗᵢ⋆[ℂ] H} {U' V' : H ≃ₗᵢ[ℂ] H}
    {g : (H →L[ℂ] H) → (H →L[ℂ] H)} (ξ η : H)
    (h1 : conjOp J (g (rankOne ℂ ξ η)) = rankOne ℂ (U' ξ) (V' η)) :
    g (rankOne ℂ ξ η) = rankOne ℂ ((U'.trans J.symm) ξ) ((V'.trans J.symm) η) := by
  ext x
  have happ := DFunLike.congr_fun h1 (J x)
  simp only [conjOp_apply, J.symm_apply_apply] at happ
  have hinv := congrArg J.symm happ
  rw [J.symm_apply_apply] at hinv
  rw [hinv, rankOne_apply, rankOne_apply, map_smulₛₗ]
  simp only [LinearIsometryEquiv.trans_apply]
  congr 1
  calc starRingEnd ℂ ⟪V' η, J x⟫_ℂ
      = ⟪J.symm (V' η), J.symm (J x)⟫_ℂ := (antiunitary_inner_map_map J.symm (V' η) (J x)).symm
    _ = ⟪J.symm (V' η), x⟫_ℂ := by simp

/-- **Molnár's rank-one partial-isometry theorem** (`[Molnar2002, Theorem 2]`): on a complex
Hilbert space `H` of dimension at least `2`, any surjective map `g : (H →L[ℂ] H) → (H →L[ℂ] H)`
preserving `Umin H` and `rankOneZ (g e) (g v) = rankOneZ e v` is implemented either by a pair of
unitary operators `U, V : H ≃ₗᵢ[ℂ] H` as `e ↦ U ∘L e ∘L V⁻¹`, or by a pair of antiunitary
operators `U, V : H ≃ₗᵢ⋆[ℂ] H` as `e ↦ U ∘SL e† ∘SL V⁻¹`. -/
theorem exists_unitary_or_antiunitary_of_trace_rankOne_eq
    (hrank : 2 ≤ Module.rank ℂ H)
    {g : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (hmaps : Set.MapsTo g (Umin H) (Umin H))
    (hsurj : Set.SurjOn g (Umin H) (Umin H))
    (htr : ∀ e ∈ Umin H, ∀ v ∈ Umin H, rankOneZ (g e) (g v) = rankOneZ e v) :
    (∃ U V : H ≃ₗᵢ[ℂ] H,
      (∀ ξ η : H, ‖ξ‖ = 1 → ‖η‖ = 1 → g (rankOne ℂ ξ η) = rankOne ℂ (U ξ) (V η)) ∧
      ∀ e ∈ Umin H, g e = (U : H →L[ℂ] H) ∘L e ∘L (V.symm : H →L[ℂ] H)) ∨
    (∃ U V : H ≃ₗᵢ⋆[ℂ] H,
      (∀ ξ η : H, ‖ξ‖ = 1 → ‖η‖ = 1 → g (rankOne ℂ ξ η) = rankOne ℂ (U η) (V ξ)) ∧
      ∀ e ∈ Umin H,
        g e = (U : H →L⋆[ℂ] H) ∘SL ContinuousLinearMap.adjoint e ∘SL (V.symm : H →L⋆[ℂ] H)) := by
  obtain ⟨u₀, u₁, hu₀, hu₁, horth⟩ := exists_orthonormal_pair hrank
  obtain ⟨ξ₀, η₀, hξ₀, hη₀, hg₀⟩ := mem_Umin_iff.mp (hmaps (rankOne_mem_Umin hu₀ hu₀))
  obtain ⟨ξ₁_raw, η₁_raw, hξ₁_raw, hη₁_raw, hg₁⟩ :=
    mem_Umin_iff.mp (hmaps (rankOne_mem_Umin hu₁ hu₀))
  rcases orthonormal_pair_dichotomy hmaps htr hu₀ hu₁ horth hu₀ hξ₀ hη₀ hξ₁_raw hη₁_raw
    hg₀ hg₁ with hη01 | hξ01
  · left
    obtain ⟨α, hα, hη₁_eq⟩ := (norm_inner_eq_one_iff_exists_smul hη₀ hη₁_raw).mp hη01
    let ξ₁ : H := star α • ξ₁_raw
    have hg₁' : g (rankOne ℂ u₁ u₀) = rankOne ℂ ξ₁ η₀ := by
      rw [hg₁, hη₁_eq, rankOne_smul_right, ← rankOne_smul_left]
    obtain ⟨U, V, hvec⟩ := right_fiber_implies_unitary_pair hrank hmaps hsurj htr hu₀ hu₁ horth
      hξ₀ (by simp [ξ₁, norm_smul, hα, hξ₁_raw]) hη₀ hg₀ hg₁'
    refine ⟨U, V, hvec, fun e he ↦ ?_⟩
    obtain ⟨ξ, η, hξ, hη, rfl⟩ := mem_Umin_iff.mp he
    rw [hvec ξ η hξ hη, rankOne_comp_linearIsometryEquiv]
  · right
    obtain ⟨J, _⟩ := exists_antiunitary_involution (H := H)
    let g' : (H →L[ℂ] H) → (H →L[ℂ] H) := fun e ↦ conjOp J (ContinuousLinearMap.adjoint (g e))
    have hg'_maps : Set.MapsTo g' (Umin H) (Umin H) := fun e he ↦
      (conjOp_mem_Umin_iff J).mpr (adjoint_mem_Umin_iff.mpr (hmaps he))
    have hg'_surj : Set.SurjOn g' (Umin H) (Umin H) := by
      intro w hw
      obtain ⟨e, he, hge⟩ :=
        hsurj (adjoint_mem_Umin_iff.mpr ((conjOp_mem_Umin_iff J.symm).mpr hw))
      refine ⟨e, he, ?_⟩
      simp only [g', hge, ContinuousLinearMap.adjoint_adjoint]
      ext x; simp [conjOp_apply]
    have hg'_tr : ∀ e ∈ Umin H, ∀ v ∈ Umin H, rankOneZ (g' e) (g' v) = rankOneZ e v := by
      intro e he v hv
      rw [rankOneZ_conjOp J (adjoint_mem_Umin_iff.mpr (hmaps he))
        (adjoint_mem_Umin_iff.mpr (hmaps hv)), rankOneZ_adjoint (hmaps he) (hmaps hv),
        htr v hv e he]
      obtain ⟨ξ, η, _, _, rfl⟩ := mem_Umin_iff.mp he
      obtain ⟨ζ, θ, _, _, rfl⟩ := mem_Umin_iff.mp hv
      simp [rankOneZ_rankOne, mul_comm]
    have hg'₀ : g' (rankOne ℂ u₀ u₀) = rankOne ℂ (J η₀) (J ξ₀) := by
      simp [g', hg₀, InnerProductSpace.adjoint_rankOne, conjOp_rankOne]
    have hg'₁ : g' (rankOne ℂ u₁ u₀) = rankOne ℂ (J η₁_raw) (J ξ₁_raw) := by
      simp [g', hg₁, InnerProductSpace.adjoint_rankOne, conjOp_rankOne]
    have hJξ01 : ‖⟪J ξ₀, J ξ₁_raw⟫_ℂ‖ = 1 := by
      rwa [antiunitary_inner_map_map, RingHomIsometric.norm_map]
    obtain ⟨α, hα, hJξ₁_eq⟩ :=
      (norm_inner_eq_one_iff_exists_smul (by simp [hξ₀]) (by simp [hξ₁_raw])).mp hJξ01
    let ξ'₁ : H := star α • J η₁_raw
    have hg'₁' : g' (rankOne ℂ u₁ u₀) = rankOne ℂ ξ'₁ (J ξ₀) := by
      rw [hg'₁, hJξ₁_eq, rankOne_smul_right, ← rankOne_smul_left]
    obtain ⟨U', V', hvec'⟩ := right_fiber_implies_unitary_pair hrank hg'_maps hg'_surj hg'_tr
      hu₀ hu₁ horth (by simp [hη₀]) (by simp [ξ'₁, norm_smul, hα, hη₁_raw]) (by simp [hξ₀])
      hg'₀ hg'₁'
    let U : H ≃ₗᵢ⋆[ℂ] H := V'.trans J.symm
    let V : H ≃ₗᵢ⋆[ℂ] H := U'.trans J.symm
    have hvec : ∀ ξ η : H, ‖ξ‖ = 1 → ‖η‖ = 1 → g (rankOne ℂ ξ η) = rankOne ℂ (U η) (V ξ) := by
      intro ξ η hξ hη
      have h2 := conjOp_eq_rankOne_rev (U' := U') (V' := V')
        (g := fun e ↦ ContinuousLinearMap.adjoint (g e)) ξ η (hvec' ξ η hξ hη)
      simpa [ContinuousLinearMap.adjoint_adjoint, InnerProductSpace.adjoint_rankOne, U, V] using
        congrArg ContinuousLinearMap.adjoint h2
    refine ⟨U, V, hvec, fun e he ↦ ?_⟩
    obtain ⟨ξ, η, hξ, hη, rfl⟩ := mem_Umin_iff.mp he
    rw [hvec ξ η hξ hη, rankOne_comp_antiunitary]

/-- Conjugate-trace version of Molnár's rank-one partial-isometry theorem: when `g` satisfies
`rankOneZ (g e) (g v) = star (rankOneZ e v)` on `Umin H`, either `g (ξ ⊗ η) = (U ξ) ⊗ (V η)` for
antiunitaries `U, V : H ≃ₗᵢ⋆[ℂ] H`, or `g (ξ ⊗ η) = (U η) ⊗ (V ξ)` for unitaries
`U, V : H ≃ₗᵢ[ℂ] H`. -/
theorem exists_unitary_or_antiunitary_of_trace_rankOne_eq_star
    (hrank : 2 ≤ Module.rank ℂ H)
    {g : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (hmaps : Set.MapsTo g (Umin H) (Umin H))
    (hsurj : Set.SurjOn g (Umin H) (Umin H))
    (htr : ∀ e ∈ Umin H, ∀ v ∈ Umin H, rankOneZ (g e) (g v) = star (rankOneZ e v)) :
    (∃ U V : H ≃ₗᵢ⋆[ℂ] H,
      (∀ ξ η : H, ‖ξ‖ = 1 → ‖η‖ = 1 → g (rankOne ℂ ξ η) = rankOne ℂ (U ξ) (V η)) ∧
      ∀ e ∈ Umin H, g e = (U : H →L⋆[ℂ] H) ∘SL e ∘SL (V.symm : H →L⋆[ℂ] H)) ∨
    (∃ U V : H ≃ₗᵢ[ℂ] H,
      (∀ ξ η : H, ‖ξ‖ = 1 → ‖η‖ = 1 → g (rankOne ℂ ξ η) = rankOne ℂ (U η) (V ξ)) ∧
      ∀ e ∈ Umin H,
        g e = (U : H →L[ℂ] H) ∘L ContinuousLinearMap.adjoint e ∘L (V.symm : H →L[ℂ] H)) := by
  obtain ⟨J, _⟩ := exists_antiunitary_involution (H := H)
  let g' : (H →L[ℂ] H) → (H →L[ℂ] H) := fun e ↦ conjOp J (g e)
  have hg'_maps : Set.MapsTo g' (Umin H) (Umin H) := fun e he ↦
    (conjOp_mem_Umin_iff J).mpr (hmaps he)
  have hg'_surj : Set.SurjOn g' (Umin H) (Umin H) := by
    intro w hw
    obtain ⟨e, he, hge⟩ := hsurj ((conjOp_mem_Umin_iff J.symm).mpr hw)
    refine ⟨e, he, ?_⟩
    simp only [g', hge]
    ext x; simp [conjOp_apply]
  have hg'_tr : ∀ e ∈ Umin H, ∀ v ∈ Umin H, rankOneZ (g' e) (g' v) = rankOneZ e v := by
    intro e he v hv
    rw [rankOneZ_conjOp J (hmaps he) (hmaps hv), htr e he v hv, star_star]
  rcases exists_unitary_or_antiunitary_of_trace_rankOne_eq hrank hg'_maps hg'_surj hg'_tr with
    ⟨U', V', hvec', _⟩ | ⟨U', V', hvec', _⟩
  · left
    let U : H ≃ₗᵢ⋆[ℂ] H := U'.trans J.symm
    let V : H ≃ₗᵢ⋆[ℂ] H := V'.trans J.symm
    have hvec : ∀ ξ η : H, ‖ξ‖ = 1 → ‖η‖ = 1 → g (rankOne ℂ ξ η) = rankOne ℂ (U ξ) (V η) :=
      fun ξ η hξ hη ↦ conjOp_eq_rankOne_rev ξ η (hvec' ξ η hξ hη)
    refine ⟨U, V, hvec, fun e he ↦ ?_⟩
    obtain ⟨ξ, η, hξ, hη, rfl⟩ := mem_Umin_iff.mp he
    rw [hvec ξ η hξ hη, rankOne_comp_antiunitary_noAdj]
  · right
    let U : H ≃ₗᵢ[ℂ] H := U'.trans J.symm
    let V : H ≃ₗᵢ[ℂ] H := V'.trans J.symm
    have hvec : ∀ ξ η : H, ‖ξ‖ = 1 → ‖η‖ = 1 → g (rankOne ℂ ξ η) = rankOne ℂ (U η) (V ξ) := by
      intro ξ η hξ hη
      ext x
      have happ := DFunLike.congr_fun (hvec' ξ η hξ hη) (J x)
      simp only [g', conjOp_apply, J.symm_apply_apply] at happ
      have hinv := congrArg J.symm happ
      rw [J.symm_apply_apply] at hinv
      rw [hinv, rankOne_apply, rankOne_apply, map_smulₛₗ]
      simp only [U, V, LinearIsometryEquiv.trans_apply]
      congr 1
      calc starRingEnd ℂ ⟪V' ξ, J x⟫_ℂ
          = ⟪J.symm (V' ξ), J.symm (J x)⟫_ℂ :=
              (antiunitary_inner_map_map J.symm (V' ξ) (J x)).symm
        _ = ⟪J.symm (V' ξ), x⟫_ℂ := by simp
    refine ⟨U, V, hvec, fun e he ↦ ?_⟩
    obtain ⟨ξ, η, hξ, hη, rfl⟩ := mem_Umin_iff.mp he
    rw [hvec ξ η hξ hη, InnerProductSpace.adjoint_rankOne, rankOne_comp_linearIsometryEquiv]

end MainTheorems

end Papers.arxiv_2610_13271
