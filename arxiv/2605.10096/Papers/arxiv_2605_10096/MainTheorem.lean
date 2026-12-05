module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Korsky, "Randomly Shifted Steinhaus
   Longimeters and Buffon Discrepancy", arXiv:2605.10096, https://arxiv.org/abs/2605.10096.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10096.Defs

import PaperLib.Geometry.Integral.DirectionalProjection
import PaperLib.Geometry.Integral.KinematicMeasure
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Data.Set.Card.Arithmetic
import Papers.arxiv_2605_10096.DiscrepancyBound
import Papers.arxiv_2605_10096.KinematicGeneric
import Papers.arxiv_2605_10096.LengthConcentration

/-!
# Optimization and Exact Length Adjustment for Buffon Discrepancy

Formalization of Section 1 (`thm:main`) and Section 7 (Optimization and Exact Length) of Samuel
Korsky's paper *Randomly Shifted Steinhaus Longimeters and Buffon Discrepancy*
(`arXiv:2605.10096`):

1. **Transverse segment adjustment inside an interior disk**: given a compact convex body
   `Ω ⊂ ℝ²` containing a closed disk `closedBall x₀ ρ ⊆ Ω`, we place `m ≤ 2 * Δ / ρ + 1`
   pairwise disjoint parallel segments in `closedBall x₀ ρ` along the angle `π / (4 * n)`, which
   is nowhere parallel or orthogonal to the Steinhaus directions `π * k / n`. Hence the added
   segments meet the Steinhaus set in only finitely many points (`μH[1]`-measure zero), adjust the
   total length upward from `μH[1].real S_{n, ε, U}` to `L`, and add at most `m` generic-line
   intersections plus the corresponding Crofton normalization shift.
2. **Asymptotic parameter optimization**: choosing `M = L - K₀ * L^(1/5) * (log L)^(2/5)`,
   `n = ⌊M^(2/5) * (log M)^(-1/5)⌋`, and `ε = n * volume.real Ω / M` yields
   `buffonDiscrepancy Ω S ≤ C_Ω * L^(1/5) * (log L)^(2/5)` and `μH[1].real S = L` for all
   sufficiently large `L`.

## Main declarations

* `Papers.arxiv_2605_10096.buffon_discrepancy_upper_bound`

## Source correspondence

* `Buffon_Discrepancy.tex` (`arXiv:2605.10096`):
  - Section 1 (Introduction, lines 89–100, Theorem `\label{thm:main}`) and Section 7
    (Optimization and Exact Length, lines 833–986): `buffon_discrepancy_upper_bound`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2605_10096

/-! ### 1. Transverse direction and finite generic-line intersections -/

private lemma inner_polarUnitVec_eq_cos (α β : ℝ) :
    ⟪polarUnitVec α, polarUnitVec β⟫_ℝ = Real.cos (β - α) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [polarUnitVec_apply_zero, polarUnitVec_apply_one, RCLike.inner_apply,
    conj_trivial]
  rw [Real.cos_sub]

private lemma inner_transverse_dirVec_ne_zero {n : ℕ} (hn : 1 ≤ n) (k : Fin n) :
    ⟪polarUnitVec (Real.pi / (4 * (n : ℝ))), dirVec n k⟫_ℝ ≠ 0 := by
  rw [dirVec_def, inner_polarUnitVec_eq_cos]
  intro hcos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hdiff : Real.pi * (k : ℝ) / n - Real.pi / (4 * (n : ℝ)) =
      (((4 * (k : ℤ) - 1 : ℤ) : ℝ) * Real.pi) / (4 * (n : ℝ)) := by
    push_cast
    field_simp [hn_pos.ne']
  rw [hdiff] at hcos
  obtain ⟨m, hm⟩ := Real.cos_eq_zero_iff.mp hcos
  have hm_int : ((4 * (k : ℤ) - 1 : ℤ) : ℝ) = (((2 * m + 1) * (2 * (n : ℤ)) : ℤ) : ℝ) := by
    have hmul := congrArg (fun z : ℝ ↦ z * (4 * (n : ℝ)) / Real.pi) hm
    have h1 : (((4 * (k : ℤ) - 1 : ℤ) : ℝ) * Real.pi / (4 * (n : ℝ))) *
        (4 * (n : ℝ)) / Real.pi = ((4 * (k : ℤ) - 1 : ℤ) : ℝ) := by
      field_simp [hn_pos.ne', Real.pi_ne_zero]
    have h2 : ((2 * (m : ℝ) + 1) * Real.pi / 2) * (4 * (n : ℝ)) / Real.pi =
        (((2 * m + 1) * (2 * (n : ℤ)) : ℤ) : ℝ) := by
      push_cast
      field_simp [Real.pi_ne_zero]
      ring
    rw [h1, h2] at hmul
    exact hmul
  have hint : 4 * (k : ℤ) - 1 = (2 * m + 1) * (2 * (n : ℤ)) := by exact_mod_cast hm_int
  have hmul_even : (2 * m + 1) * (2 * (n : ℤ)) = 2 * ((2 * m + 1) * (n : ℤ)) := by ring
  omega

private lemma mem_span_singleton_unit_aux {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {t : ℝ} (ht : t ≠ 0) (htv : t • v ∈ ℝ ∙ u) :
    u = v ∨ u = -v := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp htv
  have hvu : v = (c / t) • u := by
    calc
      v = t⁻¹ • (t • v) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
      _ = t⁻¹ • (c • u) := by rw [← hc]
      _ = (c / t) • u := by rw [smul_smul, div_eq_inv_mul]
  have hsq : (c / t) ^ 2 = 1 := by
    have hn : ‖(c / t) • u‖ = 1 := by rw [← hvu, hv]
    rw [norm_smul, hu, mul_one, Real.norm_eq_abs] at hn
    have h2 := congrArg (· ^ 2) hn
    simpa [sq_abs] using h2
  rcases sq_eq_one_iff.mp hsq with h1 | h1
  · left; rw [hvu, h1, one_smul]
  · right; rw [hvu, h1, neg_one_smul, neg_neg]

private lemma line_inter_segment_subsingleton_aux {ℓ : OrientedLine (EuclideanSpace ℝ (Fin 2))}
    {a b : EuclideanSpace ℝ (Fin 2)}
    (hdir : ℓ.dir.1 ≠ ‖b - a‖⁻¹ • (b - a) ∧ ℓ.dir.1 ≠ -(‖b - a‖⁻¹ • (b - a))) :
    (ℓ.carrier ∩ segment ℝ a b).Subsingleton := by
  intro z₁ hz₁ z₂ hz₂
  by_contra hne
  have hab : a ≠ b := by
    rintro rfl
    simp only [segment_same, mem_inter_iff, mem_singleton_iff] at hz₁ hz₂
    exact hne (hz₁.2.trans hz₂.2.symm)
  have hnorm_ab : ‖b - a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab.symm)
  let w : EuclideanSpace ℝ (Fin 2) := ‖b - a‖⁻¹ • (b - a)
  have hw : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ hnorm_ab]
  obtain ⟨t₁, rfl⟩ := hz₁.1
  obtain ⟨t₂, rfl⟩ := hz₂.1
  have ht_ne : t₁ - t₂ ≠ 0 := sub_ne_zero.mpr fun h ↦ hne (by rw [h])
  have hmem_seg₁ := hz₁.2
  have hmem_seg₂ := hz₂.2
  rw [segment_eq_image'] at hmem_seg₁ hmem_seg₂
  obtain ⟨θ₁, -, hθ₁⟩ := hmem_seg₁
  obtain ⟨θ₂, -, hθ₂⟩ := hmem_seg₂
  dsimp only at hθ₁ hθ₂
  have hdiff1 : ℓ.param t₁ - ℓ.param t₂ = (t₁ - t₂) • (ℓ.dir : EuclideanSpace ℝ (Fin 2)) := by
    simp only [ℓ.param_apply]
    rw [sub_smul]
    abel
  have hdiff2 : ℓ.param t₁ - ℓ.param t₂ = (θ₁ - θ₂) • (b - a) := by
    calc
      ℓ.param t₁ - ℓ.param t₂ = (a + θ₁ • (b - a)) - (a + θ₂ • (b - a)) := by rw [hθ₁, hθ₂]
      _ = (θ₁ - θ₂) • (b - a) := by rw [sub_smul]; abel
  have hθ_ne : θ₁ - θ₂ ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hdiff2
    have hnorm := congrArg norm hdiff1
    rw [hdiff2, norm_zero, norm_smul, mem_sphere_zero_iff_norm.mp ℓ.dir.2, mul_one,
      Real.norm_eq_abs] at hnorm
    exact ht_ne (abs_eq_zero.mp hnorm.symm)
  have hspan : ((θ₁ - θ₂) * ‖b - a‖) • w ∈ ℝ ∙ (ℓ.dir : EuclideanSpace ℝ (Fin 2)) := by
    have hsm : ((θ₁ - θ₂) * ‖b - a‖) • w = (t₁ - t₂) • (ℓ.dir : EuclideanSpace ℝ (Fin 2)) := by
      calc
        ((θ₁ - θ₂) * ‖b - a‖) • w = (θ₁ - θ₂) • (‖b - a‖ • w) := by rw [mul_smul]
        _ = (θ₁ - θ₂) • (b - a) := by
            simp only [w, smul_smul, mul_inv_cancel₀ hnorm_ab, one_smul]
        _ = (t₁ - t₂) • (ℓ.dir : EuclideanSpace ℝ (Fin 2)) := hdiff2.symm.trans hdiff1
    rw [hsm]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hmul_ne : (θ₁ - θ₂) * ‖b - a‖ ≠ 0 := mul_ne_zero hθ_ne hnorm_ab
  rcases mem_span_singleton_unit_aux (mem_sphere_zero_iff_norm.mp ℓ.dir.2) hw hmul_ne hspan with
    h | h
  · exact hdir.1 h
  · exact hdir.2 h

private lemma ae_finite_line_inter_of_isFiniteSegmentUnion
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : IsFiniteSegmentUnion S) :
    ∀ᵐ ℓ ∂(OrientedLine.kinematicMeasure (EuclideanSpace ℝ (Fin 2))),
      (ℓ.carrier ∩ S).Finite := by
  obtain ⟨F, rfl⟩ := (isFiniteSegmentUnion_def S).mp hS
  let badDirs : Finset (EuclideanSpace ℝ (Fin 2)) :=
    F.image (fun p ↦ ‖p.2 - p.1‖⁻¹ • (p.2 - p.1)) ∪
      F.image (fun p ↦ -(‖p.2 - p.1‖⁻¹ • (p.2 - p.1)))
  have hae_dir : ∀ᵐ ℓ ∂(OrientedLine.kinematicMeasure (EuclideanSpace ℝ (Fin 2))),
      ∀ v ∈ badDirs, ℓ.dir.1 ≠ v := by
    rw [ae_iff]
    refine measure_mono_null (fun ℓ hℓ ↦ ?_)
      ((MeasureTheory.measure_biUnion_null_iff badDirs.countable_toSet).mpr
        fun v _ ↦ kinematicMeasure_dir_eq_zero v)
    simp only [mem_ofPred_eq, not_forall, not_not] at hℓ
    rcases hℓ with ⟨v, hv, hdir⟩
    exact Set.mem_biUnion hv hdir
  filter_upwards [hae_dir] with ℓ hℓ
  have heq : ℓ.carrier ∩ (⋃ p ∈ F, segment ℝ p.1 p.2) =
      ⋃ p ∈ F, (ℓ.carrier ∩ segment ℝ p.1 p.2) := by
    ext z
    simp
  rw [heq]
  refine F.finite_toSet.biUnion' fun p hp ↦ ?_
  exact (line_inter_segment_subsingleton_aux
    ⟨hℓ _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)),
     hℓ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))⟩).finite

/-! ### 2. Exact length adjustment via parallel transverse segments in an interior disk -/

private lemma exact_length_adjustment
    (Ω : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (hA_pos : 0 < volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {x₀ : EuclideanSpace ℝ (Fin 2)} {ρ : ℝ} (hρ : 0 < ρ)
    (hball : Metric.closedBall x₀ ρ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (u : Fin n → ℝ)
    {L : ℝ}
    (hLU_le : (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real
      (steinhausSet (Ω : Set (EuclideanSpace ℝ (Fin 2))) n ε u) ≤ L) :
    let S_U := steinhausSet (Ω : Set (EuclideanSpace ℝ (Fin 2))) n ε u
    let Δ := L - (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real S_U
    ∃ E : Set (EuclideanSpace ℝ (Fin 2)),
      IsFiniteSegmentUnion E ∧
      E ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real (S_U ∪ E) = L ∧
      buffonDiscrepancy Ω (S_U ∪ E) ≤
        buffonDiscrepancy Ω S_U + (2 * Δ / ρ + 1) +
          (2 * Δ * Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin 2)))) /
            (Real.pi * volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := by
  dsimp only
  set S_U : Set (EuclideanSpace ℝ (Fin 2)) :=
    steinhausSet (Ω : Set (EuclideanSpace ℝ (Fin 2))) n ε u
  set L_U : ℝ := (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real S_U
  set Δ : ℝ := L - L_U
  have hΔ_nonneg : 0 ≤ Δ := sub_nonneg.mpr hLU_le
  have hSU_fsu : IsFiniteSegmentUnion S_U :=
    steinhausSet_isFiniteSegmentUnion Ω.isCompact Ω.convex hε u
  rcases eq_or_lt_of_le hΔ_nonneg with hΔ0 | hΔ_pos
  · refine ⟨∅, isFiniteSegmentUnion_empty, Set.empty_subset _, ?_, ?_⟩
    · rw [Set.union_empty]
      linarith
    · rw [Set.union_empty, ← hΔ0]
      have h1 : 0 ≤ 2 * (0 : ℝ) / ρ + 1 := by norm_num
      have h2 : 0 ≤ (2 * (0 : ℝ) * Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin 2)))) /
          (Real.pi * volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := by positivity
      linarith
  · set step : ℝ := ρ / 2
    have hstep_pos : 0 < step := half_pos hρ
    set m : ℕ := Nat.ceil (Δ / step)
    have hm_pos : 0 < m := Nat.ceil_pos.mpr (div_pos hΔ_pos hstep_pos)
    have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hm_ge : Δ / step ≤ (m : ℝ) := Nat.le_ceil (Δ / step)
    have hm_lt : (m : ℝ) < Δ / step + 1 := Nat.ceil_lt_add_one (div_nonneg hΔ_nonneg hstep_pos.le)
    have hm_le_bound : (m : ℝ) ≤ 2 * Δ / ρ + 1 := by
      have heq : Δ / step + 1 = 2 * Δ / ρ + 1 := by dsimp [step]; ring
      exact hm_lt.le.trans_eq heq
    set len : ℝ := Δ / (m : ℝ)
    have hlen_pos : 0 < len := div_pos hΔ_pos hm_real_pos
    have hlen_le_step : len ≤ step := by
      dsimp [len]
      rw [div_le_iff₀ hm_real_pos]
      calc
        Δ = (Δ / step) * step := (div_mul_cancel₀ Δ hstep_pos.ne').symm
        _ ≤ (m : ℝ) * step := mul_le_mul_of_nonneg_right hm_ge hstep_pos.le
        _ = step * (m : ℝ) := mul_comm _ _
    set θ_w : ℝ := Real.pi / (4 * (n : ℝ))
    let w : EuclideanSpace ℝ (Fin 2) := polarUnitVec θ_w
    let w_orth : EuclideanSpace ℝ (Fin 2) := polarOrthVec θ_w
    have hw_norm : ‖w‖ = 1 := norm_polarUnitVec θ_w
    have hwo_norm : ‖w_orth‖ = 1 := norm_polarOrthVec θ_w
    have hw_orth_inner : ⟪w_orth, w⟫_ℝ = 0 := inner_polarOrthVec_polarUnitVec θ_w
    have hw_orth_inner' : ⟪w, w_orth⟫_ℝ = 0 := (real_inner_comm _ _).trans hw_orth_inner
    let off : Fin m → ℝ := fun j ↦ ((j : ℝ) / (m : ℝ)) * step
    let p : Fin m → EuclideanSpace ℝ (Fin 2) := fun j ↦ x₀ + (off j) • w_orth
    let seg : Fin m → Set (EuclideanSpace ℝ (Fin 2)) := fun j ↦ segment ℝ (p j) (p j + len • w)
    let E : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ j : Fin m, seg j
    have hseg_param : ∀ j : Fin m, ∀ z ∈ seg j,
        ∃ t ∈ Set.Icc (0 : ℝ) len, z = p j + t • w := by
      intro j z hz
      dsimp only [seg] at hz
      rw [segment_eq_image'] at hz
      rcases hz with ⟨θ, hθ, rfl⟩
      refine ⟨θ * len, ⟨mul_nonneg hθ.1 hlen_pos.le,
        mul_le_of_le_one_left hlen_pos.le hθ.2⟩, ?_⟩
      simp only [add_sub_cancel_left, smul_smul]
    have hE_fsu : IsFiniteSegmentUnion E := by
      have heq : E = ⋃ j ∈ (Finset.univ : Finset (Fin m)), seg j := by simp [E]
      rw [heq]
      exact IsFiniteSegmentUnion.biUnion Finset.univ seg fun j _ ↦
        isFiniteSegmentUnion_segment (p j) (p j + len • w)
    have hE_sub : E ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro z hz
      rw [mem_iUnion] at hz
      rcases hz with ⟨j, hzj⟩
      obtain ⟨t, ht, rfl⟩ := hseg_param j z hzj
      refine hball ?_
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hdiff : (p j + t • w) - x₀ = (off j) • w_orth + t • w := by
        dsimp [p]
        abel
      rw [hdiff]
      have hsq : ‖(off j) • w_orth + t • w‖ ^ 2 = (off j) ^ 2 + t ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hw_norm, hwo_norm,
          hw_orth_inner, hw_orth_inner']
        ring
      have hoff_nonneg : 0 ≤ off j := by
        dsimp [off]
        positivity
      have hoff_le : off j ≤ step := by
        dsimp [off]
        have hj_le : (j : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hm_real_pos).mpr
          (Nat.cast_le.mpr j.isLt.le)
        calc
          ((j : ℝ) / (m : ℝ)) * step ≤ 1 * step := mul_le_mul_of_nonneg_right hj_le hstep_pos.le
          _ = step := one_mul step
      have hnorm_sq : ‖(off j) • w_orth + t • w‖ ^ 2 ≤ ρ ^ 2 := by
        rw [hsq]
        have h1 : (off j) ^ 2 ≤ step ^ 2 := by nlinarith
        have h2 : t ^ 2 ≤ step ^ 2 := by nlinarith [ht.1, ht.2, hlen_le_step]
        have hstep_sq : 2 * step ^ 2 ≤ ρ ^ 2 := by
          dsimp [step]
          nlinarith
        linarith
      nlinarith [norm_nonneg ((off j) • w_orth + t • w)]
    have hdisj : Pairwise fun j₁ j₂ : Fin m ↦ Disjoint (seg j₁) (seg j₂) := by
      intro j₁ j₂ hne
      rw [Set.disjoint_left]
      intro z hz₁ hz₂
      obtain ⟨t₁, -, htz₁⟩ := hseg_param j₁ z hz₁
      obtain ⟨t₂, -, htz₂⟩ := hseg_param j₂ z hz₂
      have hproj : ∀ (j : Fin m) (t : ℝ), ⟪(p j + t • w) - x₀, w_orth⟫_ℝ = off j := fun j t ↦ by
        have hdiff : (p j + t • w) - x₀ = (off j) • w_orth + t • w := by dsimp [p]; abel
        rw [hdiff, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hwo_norm, hw_orth_inner']
        ring
      have hoff_eq : off j₁ = off j₂ := by
        calc
          off j₁ = ⟪z - x₀, w_orth⟫_ℝ := (htz₁ ▸ hproj j₁ t₁).symm
          _ = off j₂ := htz₂ ▸ hproj j₂ t₂
      have hj_real : (j₁ : ℝ) = (j₂ : ℝ) := by
        have h1 := mul_right_cancel₀ hstep_pos.ne' hoff_eq
        exact (div_left_inj₀ hm_real_pos.ne').mp h1
      exact hne (Fin.ext (by exact_mod_cast hj_real))
    have hE_len : (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real E = Δ := by
      have heq : E = ⋃ j ∈ (Finset.univ : Finset (Fin m)), seg j := by simp [E]
      have hmeas : ∀ j ∈ (Finset.univ : Finset (Fin m)), MeasurableSet (seg j) := fun j _ ↦
        (isFiniteSegmentUnion_segment (p j) (p j + len • w)).isCompact.measurableSet
      have hpair : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint seg :=
        fun j₁ _ j₂ _ hne ↦ hdisj hne
      have hmu : (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))) E = ENNReal.ofReal Δ := by
        rw [heq, MeasureTheory.measure_biUnion_finset hpair hmeas]
        have hseg_mu : ∀ j : Fin m, (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))) (seg j) =
            ENNReal.ofReal len := fun j ↦ by
          dsimp [seg]
          rw [MeasureTheory.hausdorffMeasure_segment, edist_dist, dist_eq_norm]
          have hnorm_sub : ‖p j - (p j + len • w)‖ = len := by
            rw [sub_add_cancel_left, norm_neg, norm_smul, hw_norm, mul_one, Real.norm_eq_abs,
              abs_of_pos hlen_pos]
          rw [hnorm_sub]
        simp_rw [hseg_mu, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
        congr 1
        dsimp [len]
        exact mul_div_cancel₀ Δ hm_real_pos.ne'
      rw [MeasureTheory.measureReal_def, hmu, ENNReal.toReal_ofReal hΔ_nonneg]
    have hES_fin : (E ∩ S_U).Finite := by
      have hsub : E ∩ S_U ⊆
          ⋃ j : Fin m, ⋃ k : Fin n, (seg j ∩ shiftedLineFamily n ε (u k) k) := by
        intro z ⟨hzE, hzSU⟩
        rw [mem_iUnion] at hzE
        rcases hzE with ⟨j, hzj⟩
        rw [mem_steinhausSet_iff] at hzSU
        rcases hzSU with ⟨-, k, hzk⟩
        exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨k, hzj, hzk⟩⟩
      refine Set.Finite.subset ?_ hsub
      refine Set.finite_iUnion fun j ↦ Set.finite_iUnion fun k ↦ ?_
      let c : ℝ := ⟪w, dirVec n k⟫_ℝ
      have hc : c ≠ 0 := inner_transverse_dirVec_ne_zero hn k
      let α₀ : ℝ := ⟪p j, dirVec n k⟫_ℝ
      let B : ℝ := |α₀| + len * |c|
      let Q : Finset ℤ := Finset.Icc ⌊-B / ε - u k⌋ ⌈B / ε - u k⌉
      let ψ : ℤ → EuclideanSpace ℝ (Fin 2) := fun q ↦
        p j + ((ε * ((q : ℝ) + u k) - α₀) / c) • w
      refine (Q.finite_toSet.image ψ).subset fun z ⟨hzseg, hzL⟩ ↦ ?_
      obtain ⟨t, ht, rfl⟩ := hseg_param j z hzseg
      obtain ⟨q, hq⟩ := mem_shiftedLineFamily_iff.mp hzL
      have hinner : α₀ + t * c = ε * ((q : ℝ) + u k) := by
        have h1 : ⟪p j + t • w, dirVec n k⟫_ℝ = α₀ + t * c := by
          rw [inner_add_left, real_inner_smul_left]
        exact h1.symm.trans hq
      have hbd : |ε * ((q : ℝ) + u k)| ≤ B := by
        rw [← hinner]
        calc
          |α₀ + t * c| ≤ |α₀| + |t * c| := abs_add_le _ _
          _ = |α₀| + |t| * |c| := by rw [abs_mul]
          _ ≤ |α₀| + len * |c| := by
            have habs_t : |t| ≤ len := by
              rw [abs_of_nonneg ht.1]
              exact ht.2
            gcongr
      have hq_mem : q ∈ Q := by
        have h1 : -B ≤ ε * ((q : ℝ) + u k) := (abs_le.mp hbd).1
        have h2 : ε * ((q : ℝ) + u k) ≤ B := (abs_le.mp hbd).2
        have hq1 : -B / ε - u k ≤ (q : ℝ) := by
          have : -B / ε ≤ (q : ℝ) + u k := (div_le_iff₀ hε).mpr (by linarith)
          linarith
        have hq2 : (q : ℝ) ≤ B / ε - u k := by
          have : (q : ℝ) + u k ≤ B / ε := (le_div_iff₀ hε).mpr (by linarith)
          linarith
        rw [Finset.mem_Icc]
        exact ⟨Int.cast_le.mp ((Int.floor_le _).trans hq1),
          Int.cast_le.mp (hq2.trans (Int.le_ceil _))⟩
      have ht_eq : t = (ε * ((q : ℝ) + u k) - α₀) / c := by
        have hsub : t * c = ε * ((q : ℝ) + u k) - α₀ := by linarith
        exact (eq_div_iff hc).mpr hsub
      exact ⟨q, hq_mem, by simp [ψ, ht_eq]⟩
    have h_len_union : (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real (S_U ∪ E) = L := by
      have : NullSingletonClass (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))) :=
        MeasureTheory.Measure.nullSingletonClass_hausdorff (EuclideanSpace ℝ (Fin 2)) one_pos
      have hinter_zero : (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))) (S_U ∩ E) = 0 :=
        ((Set.inter_comm S_U E).symm ▸ hES_fin).measure_zero _
      have hadd := MeasureTheory.measure_union_add_inter S_U hE_fsu.isCompact.measurableSet
        (μ := (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))))
      rw [hinter_zero, add_zero] at hadd
      rw [MeasureTheory.measureReal_def, hadd,
        ENNReal.toReal_add hSU_fsu.hausdorffMeasure_one_ne_top hE_fsu.hausdorffMeasure_one_ne_top]
      change L_U + (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real E = L
      rw [hE_len]
      dsimp [Δ]
      ring
    have h_disc_union :
        buffonDiscrepancy Ω (S_U ∪ E) ≤
          buffonDiscrepancy Ω S_U + (2 * Δ / ρ + 1) +
            (2 * Δ * Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin 2)))) /
              (Real.pi * volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := by
      refine buffonDiscrepancy_le_of_ae ?_
      have hae_w1 : ∀ᵐ ℓ ∂(OrientedLine.kinematicMeasure (EuclideanSpace ℝ (Fin 2))),
          ℓ.dir.1 ≠ w := by
        rw [ae_iff]
        simpa [not_not] using kinematicMeasure_dir_eq_zero w
      have hae_w2 : ∀ᵐ ℓ ∂(OrientedLine.kinematicMeasure (EuclideanSpace ℝ (Fin 2))),
          ℓ.dir.1 ≠ -w := by
        rw [ae_iff]
        simpa [not_not] using kinematicMeasure_dir_eq_zero (-w)
      filter_upwards [hSU_fsu.ae_discrepancy_le_buffonDiscrepancy Ω,
        ae_finite_line_inter_of_isFiniteSegmentUnion hSU_fsu, hae_w1, hae_w2] with
          ℓ hdiscSU hfinSU hw1 hw2
      set h_ℓ : ℝ := (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real
        (ℓ.carrier ∩ (Ω : Set (EuclideanSpace ℝ (Fin 2))))
      set A : ℝ := volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2)))
      set D : ℝ := Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin 2)))
      have hE_inter_eq : ℓ.carrier ∩ E = ⋃ j : Fin m, (ℓ.carrier ∩ seg j) := by
        ext z
        simp [E]
      have hseg_fin_and_le : ∀ j : Fin m,
          (ℓ.carrier ∩ seg j).Finite ∧ (ℓ.carrier ∩ seg j).ncard ≤ 1 := by
        intro j
        have hnorm_diff : ‖(p j + len • w) - p j‖ = len := by
          rw [add_sub_cancel_left, norm_smul, hw_norm, mul_one, Real.norm_eq_abs,
            abs_of_pos hlen_pos]
        have hunit_diff : ‖(p j + len • w) - p j‖⁻¹ • ((p j + len • w) - p j) = w := by
          rw [hnorm_diff, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hlen_pos.ne', one_smul]
        have hsubsing := line_inter_segment_subsingleton_aux (ℓ := ℓ)
          (a := p j) (b := p j + len • w) ⟨hunit_diff.symm ▸ hw1, hunit_diff.symm ▸ hw2⟩
        exact ⟨hsubsing.finite, (Set.ncard_le_one hsubsing.finite).mpr hsubsing⟩
      have hE_fin : (ℓ.carrier ∩ E).Finite := by
        rw [hE_inter_eq]
        exact Set.finite_iUnion fun j ↦ (hseg_fin_and_le j).1
      have hE_ncard : (ℓ.carrier ∩ E).ncard ≤ m := by
        have hbi : ℓ.carrier ∩ E = ⋃ j ∈ (Finset.univ : Finset (Fin m)), (ℓ.carrier ∩ seg j) := by
          rw [hE_inter_eq]
          simp
        rw [hbi]
        refine (Finset.set_ncard_biUnion_le (Finset.univ : Finset (Fin m)) _).trans ?_
        calc
          ∑ j ∈ (Finset.univ : Finset (Fin m)), (ℓ.carrier ∩ seg j).ncard
              ≤ ∑ _j ∈ (Finset.univ : Finset (Fin m)), 1 :=
                Finset.sum_le_sum fun j _ ↦ (hseg_fin_and_le j).2
          _ = m := by simp
      have hS_inter_eq : ℓ.carrier ∩ (S_U ∪ E) = (ℓ.carrier ∩ S_U) ∪ (ℓ.carrier ∩ E) :=
        Set.inter_union_distrib_left _ _ _
      have hncard_le1 : (ℓ.carrier ∩ S_U).ncard ≤ (ℓ.carrier ∩ (S_U ∪ E)).ncard := by
        rw [hS_inter_eq]
        exact Set.ncard_le_ncard Set.subset_union_left (hfinSU.union hE_fin)
      have hncard_le2 : (ℓ.carrier ∩ (S_U ∪ E)).ncard ≤
          (ℓ.carrier ∩ S_U).ncard + (ℓ.carrier ∩ E).ncard := by
        rw [hS_inter_eq]
        exact Set.ncard_union_le _ _
      have hcard_diff :
          |((ℓ.carrier ∩ (S_U ∪ E)).ncard : ℝ) - ((ℓ.carrier ∩ S_U).ncard : ℝ)| ≤
            2 * Δ / ρ + 1 := by
        have h1 : ((ℓ.carrier ∩ S_U).ncard : ℝ) ≤ ((ℓ.carrier ∩ (S_U ∪ E)).ncard : ℝ) := by
          exact_mod_cast hncard_le1
        have h2 : ((ℓ.carrier ∩ (S_U ∪ E)).ncard : ℝ) ≤
            ((ℓ.carrier ∩ S_U).ncard : ℝ) + (m : ℝ) := by
          have h2' : ((ℓ.carrier ∩ (S_U ∪ E)).ncard : ℝ) ≤
              ((ℓ.carrier ∩ S_U).ncard : ℝ) + ((ℓ.carrier ∩ E).ncard : ℝ) := by
            exact_mod_cast hncard_le2
          have hm' : ((ℓ.carrier ∩ E).ncard : ℝ) ≤ (m : ℝ) := by exact_mod_cast hE_ncard
          linarith
        rw [abs_of_nonneg (sub_nonneg.mpr h1)]
        linarith
      have h_crofton_diff :
          |(2 * L / (Real.pi * A)) * h_ℓ - (2 * L_U / (Real.pi * A)) * h_ℓ| ≤
            (2 * Δ * D) / (Real.pi * A) := by
        have heq : (2 * L / (Real.pi * A)) * h_ℓ - (2 * L_U / (Real.pi * A)) * h_ℓ =
            (2 * Δ / (Real.pi * A)) * h_ℓ := by
          dsimp [Δ]
          ring
        rw [heq, abs_of_nonneg (by positivity)]
        have hdiam := hausdorffMeasure_real_line_inter_convexBody_le_diam Ω ℓ
        have hh_le_D : h_ℓ ≤ D := hdiam
        calc
          (2 * Δ / (Real.pi * A)) * h_ℓ ≤ (2 * Δ / (Real.pi * A)) * D := by gcongr
          _ = (2 * Δ * D) / (Real.pi * A) := by ring
      have hdecomp :
          ((ℓ.carrier ∩ (S_U ∪ E)).ncard : ℝ) - (2 * L / (Real.pi * A)) * h_ℓ =
            (((ℓ.carrier ∩ (S_U ∪ E)).ncard : ℝ) - ((ℓ.carrier ∩ S_U).ncard : ℝ)) +
            (((ℓ.carrier ∩ S_U).ncard : ℝ) - (2 * L_U / (Real.pi * A)) * h_ℓ) -
            ((2 * L / (Real.pi * A)) * h_ℓ - (2 * L_U / (Real.pi * A)) * h_ℓ) := by
        ring
      rw [h_len_union]
      change |((ℓ.carrier ∩ (S_U ∪ E)).ncard : ℝ) - (2 * L / (Real.pi * A)) * h_ℓ| ≤ _
      rw [hdecomp]
      have htri1 := abs_sub
        ((((ℓ.carrier ∩ (S_U ∪ E)).ncard : ℝ) - ((ℓ.carrier ∩ S_U).ncard : ℝ)) +
          (((ℓ.carrier ∩ S_U).ncard : ℝ) - (2 * L_U / (Real.pi * A)) * h_ℓ))
        ((2 * L / (Real.pi * A)) * h_ℓ - (2 * L_U / (Real.pi * A)) * h_ℓ)
      have htri2 := abs_add_le
        (((ℓ.carrier ∩ (S_U ∪ E)).ncard : ℝ) - ((ℓ.carrier ∩ S_U).ncard : ℝ))
        (((ℓ.carrier ∩ S_U).ncard : ℝ) - (2 * L_U / (Real.pi * A)) * h_ℓ)
      linarith
    exact ⟨E, hE_fsu, hE_sub, h_len_union, h_disc_union⟩

/-! ### 3. Asymptotic parameter regime and main theorem (`thm:main`) -/

private lemma asymptotic_parameter_bounds {A C_R K₀ : ℝ} (hA : 0 < A) (hCR : Real.exp 1 ≤ C_R)
    (hK₀ : 0 < K₀) :
    ∃ L₀ : ℝ, Real.exp 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
      let Φ : ℝ := L ^ (1 / 5 : ℝ) * (Real.log L) ^ (2 / 5 : ℝ)
      let M : ℝ := L - K₀ * Φ
      let X : ℝ := M ^ (2 / 5 : ℝ) * (Real.log M) ^ (-1 / 5 : ℝ)
      let n : ℕ := Nat.floor X
      let ε : ℝ := (n : ℝ) * A / M
      let R : ℝ := C_R * (n : ℝ) / ε
      L / 2 ≤ M ∧ M ≤ L ∧ Real.exp 1 ≤ M ∧ 1 ≤ n ∧ 0 < ε ∧ ε ≤ 1 ∧
        M / (n : ℝ) ^ 2 ≤ 4 * Φ ∧
        Real.sqrt ((n : ℝ) * Real.log R) ≤ Real.sqrt 2 * Φ ∧
        Real.log R ≤ 2 * Φ ∧
        1 ≤ Φ := by
  have hlo : Real.log =o[Filter.atTop] fun x : ℝ ↦ x ^ (1 / 3 : ℝ) :=
    isLittleO_log_rpow_atTop (by norm_num)
  obtain ⟨L_log, hL_log⟩ := Filter.eventually_atTop.mp (hlo.bound zero_lt_one)
  have hlog_bd : ∀ x : ℝ, max L_log (Real.exp 1) ≤ x →
      1 ≤ Real.log x ∧ Real.log x ≤ x ^ (1 / 3 : ℝ) := by
    intro x hx
    have hxp : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) ((le_max_right L_log _).trans hx)
    have hlog1 : 1 ≤ Real.log x := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) ((le_max_right _ _).trans hx)
    have hbound := hL_log x ((le_max_left _ _).trans hx)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity)] at hbound
    exact ⟨hlog1, hbound⟩
  let B₀ : ℝ := max (max L_log (Real.exp 1))
    (max (32 : ℝ) (max (A ^ (5 / 3 : ℝ) + 1) (C_R / A)))
  have hB₀_pos : 0 < B₀ := by positivity
  let L_k : ℝ := (max (2 * K₀) 1) ^ (3 / 2 : ℝ)
  let L₀ : ℝ := max (max L_log (Real.exp 1)) (max L_k (2 * B₀))
  have hexp_le_L₀ : Real.exp 1 ≤ L₀ := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨L₀, hexp_le_L₀, fun L hL ↦ ?_⟩
  dsimp only
  set Φ : ℝ := L ^ (1 / 5 : ℝ) * (Real.log L) ^ (2 / 5 : ℝ)
  set M : ℝ := L - K₀ * Φ
  set X : ℝ := M ^ (2 / 5 : ℝ) * (Real.log M) ^ (-1 / 5 : ℝ)
  set n : ℕ := Nat.floor X
  set ε : ℝ := (n : ℝ) * A / M
  set R : ℝ := C_R * (n : ℝ) / ε
  have hL_ge_1 : max L_log (Real.exp 1) ≤ L := (le_max_left _ _).trans hL
  have hL_pos : 0 < L := lt_of_lt_of_le (Real.exp_pos 1) (hexp_le_L₀.trans hL)
  have hL_ge1 : (1 : ℝ) ≤ L :=
    (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)] : (1 : ℝ) ≤ Real.exp 1).trans
      (hexp_le_L₀.trans hL)
  obtain ⟨hlogL_ge1, hlogL_le⟩ := hlog_bd L hL_ge_1
  have hPhi_ge1 : 1 ≤ Φ := by
    have h1 : 1 ≤ L ^ (1 / 5 : ℝ) := Real.one_le_rpow hL_ge1 (by norm_num)
    have h2 : 1 ≤ (Real.log L) ^ (2 / 5 : ℝ) := Real.one_le_rpow hlogL_ge1 (by norm_num)
    nlinarith
  have hPhi_le_L13 : Φ ≤ L ^ (1 / 3 : ℝ) := by
    have hpow : (Real.log L) ^ (2 / 5 : ℝ) ≤ (L ^ (1 / 3 : ℝ)) ^ (2 / 5 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hlogL_le (by norm_num)
    have hmul_exp : (L ^ (1 / 3 : ℝ)) ^ (2 / 5 : ℝ) = L ^ (2 / 15 : ℝ) := by
      rw [← Real.rpow_mul hL_pos.le]
      norm_num
    rw [hmul_exp] at hpow
    calc
      Φ = L ^ (1 / 5 : ℝ) * (Real.log L) ^ (2 / 5 : ℝ) := rfl
      _ ≤ L ^ (1 / 5 : ℝ) * L ^ (2 / 15 : ℝ) := by gcongr
      _ = L ^ (1 / 5 + 2 / 15 : ℝ) := (Real.rpow_add hL_pos _ _).symm
      _ = L ^ (1 / 3 : ℝ) := by norm_num
  have hKPhi_le : K₀ * Φ ≤ L / 2 := by
    have hL_ge_Lk : L_k ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
    have h2K_le : 2 * K₀ ≤ L ^ (2 / 3 : ℝ) := by
      have h1 : (max (2 * K₀) 1) ^ ((3 / 2 : ℝ) * (2 / 3 : ℝ)) ≤ L ^ (2 / 3 : ℝ) := by
        rw [Real.rpow_mul (by positivity)]
        exact Real.rpow_le_rpow (by positivity) hL_ge_Lk (by norm_num)
      have h2 : ((3 / 2 : ℝ) * (2 / 3 : ℝ)) = 1 := by norm_num
      rw [h2, Real.rpow_one] at h1
      exact (le_max_left _ _).trans h1
    have hL_split : L = L ^ (1 / 3 : ℝ) * L ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_add hL_pos]
      norm_num
    calc
      K₀ * Φ ≤ K₀ * L ^ (1 / 3 : ℝ) := by gcongr
      _ = (2 * K₀) * L ^ (1 / 3 : ℝ) / 2 := by ring
      _ ≤ (L ^ (2 / 3 : ℝ) * L ^ (1 / 3 : ℝ)) / 2 := by gcongr
      _ = L / 2 := by rw [mul_comm (L ^ (2 / 3 : ℝ)), ← hL_split]
  have hM_ge_half : L / 2 ≤ M := by dsimp [M]; linarith
  have hM_le_L : M ≤ L := by
    have hnn : 0 ≤ K₀ * Φ := by positivity
    dsimp [M]; linarith
  have hM_ge_B₀ : B₀ ≤ M := by
    have h1 : 2 * B₀ ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
    linarith
  have hM_ge_1 : max L_log (Real.exp 1) ≤ M := (le_max_left _ _).trans hM_ge_B₀
  have hM_exp : Real.exp 1 ≤ M := (le_max_right _ _).trans hM_ge_1
  have hM_pos : 0 < M := lt_of_lt_of_le (Real.exp_pos 1) hM_exp
  have hM_ge32 : (32 : ℝ) ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans hM_ge_B₀)
  have hM_geA : A ^ (5 / 3 : ℝ) + 1 ≤ M :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hM_ge_B₀))
  have hM_geCR : C_R / A ≤ M :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hM_ge_B₀))
  obtain ⟨hlogM_ge1, hlogM_le⟩ := hlog_bd M hM_ge_1
  have hlogM_pos : 0 < Real.log M := by linarith
  have hX_ge2 : 2 ≤ X := by
    have hlogM_lt_M : Real.log M ≤ M := (Real.log_le_sub_one_of_pos hM_pos).trans (by linarith)
    have hrpow_log : M ^ (-1 / 5 : ℝ) ≤ (Real.log M) ^ (-1 / 5 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hlogM_pos hlogM_lt_M (by norm_num)
    have hM15_ge2 : 2 ≤ M ^ (1 / 5 : ℝ) := by
      have h32 : (32 : ℝ) = (2 : ℝ) ^ (5 : ℝ) := by norm_num
      have h2eq : (2 : ℝ) = (32 : ℝ) ^ (1 / 5 : ℝ) := by
        rw [h32, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [h2eq]
      exact Real.rpow_le_rpow (by norm_num) hM_ge32 (by norm_num)
    calc
      (2 : ℝ) ≤ M ^ (1 / 5 : ℝ) := hM15_ge2
      _ = M ^ (2 / 5 + (-1 / 5) : ℝ) := by norm_num
      _ = M ^ (2 / 5 : ℝ) * M ^ (-1 / 5 : ℝ) := Real.rpow_add hM_pos _ _
      _ ≤ M ^ (2 / 5 : ℝ) * (Real.log M) ^ (-1 / 5 : ℝ) := by gcongr
  have hn_ge2 : 2 ≤ n := Nat.le_floor hX_ge2
  have hn_ge1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_le_X : (n : ℝ) ≤ X := Nat.floor_le (by positivity)
  have hX_half_le_n : X / 2 ≤ (n : ℝ) := by
    have h1 : X < (n : ℝ) + 1 := Nat.lt_floor_add_one X
    linarith
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hε_le1 : ε ≤ 1 := by
    have hlog_neg : (Real.log M) ^ (-1 / 5 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hlogM_ge1 (by norm_num)
    have hn_le_M25 : (n : ℝ) ≤ M ^ (2 / 5 : ℝ) := by
      calc
        (n : ℝ) ≤ X := hn_le_X
        _ = M ^ (2 / 5 : ℝ) * (Real.log M) ^ (-1 / 5 : ℝ) := rfl
        _ ≤ M ^ (2 / 5 : ℝ) * 1 := by gcongr
        _ = M ^ (2 / 5 : ℝ) := mul_one _
    have hA_le_M35 : A ≤ M ^ (3 / 5 : ℝ) := by
      have h1 : (A ^ (5 / 3 : ℝ)) ^ (3 / 5 : ℝ) ≤ M ^ (3 / 5 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      rw [← Real.rpow_mul hA.le] at h1
      simpa using h1
    have hprod : (n : ℝ) * A ≤ M := by
      calc
        (n : ℝ) * A ≤ M ^ (2 / 5 : ℝ) * M ^ (3 / 5 : ℝ) := by gcongr
        _ = M ^ (2 / 5 + 3 / 5 : ℝ) := (Real.rpow_add hM_pos _ _).symm
        _ = M := by norm_num
    dsimp [ε]
    exact (div_le_one hM_pos).mpr hprod
  set Φ_M : ℝ := M ^ (1 / 5 : ℝ) * (Real.log M) ^ (2 / 5 : ℝ)
  have hPhi_M_le : Φ_M ≤ Φ := by
    have h1 : M ^ (1 / 5 : ℝ) ≤ L ^ (1 / 5 : ℝ) :=
      Real.rpow_le_rpow hM_pos.le hM_le_L (by norm_num)
    have h2 : (Real.log M) ^ (2 / 5 : ℝ) ≤ (Real.log L) ^ (2 / 5 : ℝ) :=
      Real.rpow_le_rpow hlogM_pos.le (Real.log_le_log hM_pos hM_le_L) (by norm_num)
    dsimp [Φ_M, Φ]
    gcongr
  have hM_div_n2 : M / (n : ℝ) ^ 2 ≤ 4 * Φ := by
    have hX_pos : 0 < X := by positivity
    have hPhi_M_X2 : Φ_M * X ^ 2 = M := by
      have hM_exp : M ^ (1 / 5 : ℝ) * (M ^ (2 / 5 : ℝ) * M ^ (2 / 5 : ℝ)) = M := by
        rw [← Real.rpow_add hM_pos, ← Real.rpow_add hM_pos]
        norm_num
      have hL_exp : (Real.log M) ^ (2 / 5 : ℝ) *
          ((Real.log M) ^ (-1 / 5 : ℝ) * (Real.log M) ^ (-1 / 5 : ℝ)) = 1 := by
        rw [← Real.rpow_add hlogM_pos, ← Real.rpow_add hlogM_pos]
        norm_num
      calc
        Φ_M * X ^ 2 = (M ^ (1 / 5 : ℝ) * (M ^ (2 / 5 : ℝ) * M ^ (2 / 5 : ℝ))) *
            ((Real.log M) ^ (2 / 5 : ℝ) *
              ((Real.log M) ^ (-1 / 5 : ℝ) * (Real.log M) ^ (-1 / 5 : ℝ))) := by
          dsimp [Φ_M, X]
          ring
        _ = M * 1 := by rw [hM_exp, hL_exp]
        _ = M := mul_one M
    have hn2_ge : X ^ 2 / 4 ≤ (n : ℝ) ^ 2 := by nlinarith
    have h1 : M / (n : ℝ) ^ 2 ≤ M / (X ^ 2 / 4) :=
      div_le_div_of_nonneg_left hM_pos.le (by positivity) hn2_ge
    have h2 : M / (X ^ 2 / 4) = 4 * Φ_M := by
      rw [← hPhi_M_X2]
      field_simp [hX_pos.ne']
    linarith [h1, h2, hPhi_M_le]
  have hlogR_le : Real.log R ≤ 2 * Real.log M := by
    have hR_eq : R = (C_R / A) * M := by
      dsimp [R, ε]
      field_simp [hn_pos.ne', hA.ne', hM_pos.ne']
    have hCR_pos : 0 < C_R := lt_of_lt_of_le (Real.exp_pos 1) hCR
    have hR_pos : 0 < R := by dsimp [R]; positivity
    have hR_le_M2 : R ≤ M ^ 2 := by
      rw [hR_eq, sq]
      exact mul_le_mul_of_nonneg_right hM_geCR hM_pos.le
    calc
      Real.log R ≤ Real.log (M ^ 2) := Real.log_le_log hR_pos hR_le_M2
      _ = 2 * Real.log M := by rw [Real.log_pow]; ring
  have hsqrt_le : Real.sqrt ((n : ℝ) * Real.log R) ≤ Real.sqrt 2 * Φ := by
    have hPhi_M_sq : X * Real.log M = Φ_M ^ 2 := by
      have hM_exp : M ^ (2 / 5 : ℝ) = M ^ (1 / 5 : ℝ) * M ^ (1 / 5 : ℝ) := by
        rw [← Real.rpow_add hM_pos]
        norm_num
      have hL_exp : (Real.log M) ^ (-1 / 5 : ℝ) * Real.log M =
          (Real.log M) ^ (2 / 5 : ℝ) * (Real.log M) ^ (2 / 5 : ℝ) := by
        conv_lhs => rhs; rw [← Real.rpow_one (Real.log M)]
        rw [← Real.rpow_add hlogM_pos, ← Real.rpow_add hlogM_pos]
        norm_num
      calc
        X * Real.log M = M ^ (2 / 5 : ℝ) * ((Real.log M) ^ (-1 / 5 : ℝ) * Real.log M) := by
          dsimp [X]; ring
        _ = (M ^ (1 / 5 : ℝ) * M ^ (1 / 5 : ℝ)) *
            ((Real.log M) ^ (2 / 5 : ℝ) * (Real.log M) ^ (2 / 5 : ℝ)) := by rw [hM_exp, hL_exp]
        _ = Φ_M ^ 2 := by dsimp [Φ_M]; ring
    have hprod_le : (n : ℝ) * Real.log R ≤ 2 * Φ_M ^ 2 := by
      calc
        (n : ℝ) * Real.log R ≤ X * (2 * Real.log M) := by
          gcongr
          have hR_ge1 : 1 ≤ R := by
            have h1 : 1 ≤ (n : ℝ) / ε := by
              have : (n : ℝ) / ε = M / A := by
                dsimp [ε]
                field_simp [hn_pos.ne', hA.ne', hM_pos.ne']
              rw [this]
              have hA_le_M : A ≤ M := by
                have h3 : (n : ℝ) * A ≤ M := by
                  dsimp [ε] at hε_le1
                  exact (div_le_one hM_pos).mp hε_le1
                have h4 : (1 : ℝ) * A ≤ (n : ℝ) * A := mul_le_mul_of_nonneg_right
                  (by exact_mod_cast hn_ge1) hA.le
                linarith
              exact (one_le_div hA).mpr hA_le_M
            have hCR_nn : 0 ≤ C_R := (Real.exp_pos 1).le.trans hCR
            have h2 : C_R ≤ C_R * ((n : ℝ) / ε) := le_mul_of_one_le_right hCR_nn h1
            have h3 : 1 ≤ C_R :=
              (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)] :
                (1 : ℝ) ≤ Real.exp 1).trans hCR
            simpa [R, mul_div_assoc] using h3.trans h2
          exact Real.log_nonneg hR_ge1
        _ = 2 * (X * Real.log M) := by ring
        _ = 2 * Φ_M ^ 2 := by rw [hPhi_M_sq]
    have hPhi_M_nn : 0 ≤ Φ_M := by dsimp [Φ_M]; positivity
    calc
      Real.sqrt ((n : ℝ) * Real.log R) ≤ Real.sqrt (2 * Φ_M ^ 2) := Real.sqrt_le_sqrt hprod_le
      _ = Real.sqrt 2 * Real.sqrt (Φ_M ^ 2) := Real.sqrt_mul (by norm_num) _
      _ = Real.sqrt 2 * Φ_M := by rw [Real.sqrt_sq hPhi_M_nn]
      _ ≤ Real.sqrt 2 * Φ := by gcongr
  have hlogR_Phi : Real.log R ≤ 2 * Φ := by
    have hlogM_le_PhiM : Real.log M ≤ Φ_M := by
      have h1 : (Real.log M) ^ (3 / 5 : ℝ) ≤ (M ^ (1 / 3 : ℝ)) ^ (3 / 5 : ℝ) :=
        Real.rpow_le_rpow hlogM_pos.le hlogM_le (by norm_num)
      rw [← Real.rpow_mul hM_pos.le] at h1
      have h1' : (Real.log M) ^ (3 / 5 : ℝ) ≤ M ^ (1 / 5 : ℝ) := by
        rw [show (1 / 3 : ℝ) * (3 / 5 : ℝ) = 1 / 5 by norm_num] at h1
        exact h1
      have hsplit : Real.log M = (Real.log M) ^ (3 / 5 : ℝ) * (Real.log M) ^ (2 / 5 : ℝ) := by
        rw [← Real.rpow_add hlogM_pos]
        norm_num
      calc
        Real.log M = (Real.log M) ^ (3 / 5 : ℝ) * (Real.log M) ^ (2 / 5 : ℝ) := hsplit
        _ ≤ M ^ (1 / 5 : ℝ) * (Real.log M) ^ (2 / 5 : ℝ) := by gcongr
    linarith [hlogR_le, hlogM_le_PhiM, hPhi_M_le]
  exact ⟨hM_ge_half, hM_le_L, hM_exp, hn_ge1, hε_pos, hε_le1, hM_div_n2, hsqrt_le, hlogR_Phi,
    hPhi_ge1⟩

/-- **Main Theorem (`thm:main`, Section 1, lines 89–100)**:
For any compact convex body `Ω ⊂ ℝ²` with nonempty interior, there exists a constant `C > 0`
depending only on `Ω` such that for all sufficiently large `L`, there exists a finite union of
line segments `S ⊆ Ω` with total length `μH[1].real S = L` and Buffon discrepancy
`buffonDiscrepancy Ω S ≤ C * L ^ (1 / 5 : ℝ) * (Real.log L) ^ (2 / 5 : ℝ)`. -/
theorem buffon_discrepancy_upper_bound
    (Ω : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (hΩ : (interior (Ω : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty) :
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
      ∃ S : Set (EuclideanSpace ℝ (Fin 2)),
        IsFiniteSegmentUnion S ∧ S ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
          (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real S = L ∧
          buffonDiscrepancy Ω S ≤ C * L ^ (1 / 5 : ℝ) * (Real.log L) ^ (2 / 5 : ℝ) := by
  have hA_pos : 0 < volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
    volume_real_pos_of_nonempty_interior hΩ
  have ⟨x₀, hx₀⟩ := hΩ
  obtain ⟨ρ, hρ_pos, hρ_ball⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds hx₀)
  have hball : Metric.closedBall x₀ ρ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
    hρ_ball.trans interior_subset
  obtain ⟨C_R, C_P, hCR_exp, hCP_pos, hprop⟩ :=
    random_steinhaus_discrepancy_and_length_exists Ω hΩ
  let A : ℝ := volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  let D : ℝ := Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  let C_opt : ℝ := C_P * (4 + Real.sqrt 2 + 2)
  have hCopt_pos : 0 < C_opt := by positivity
  let K₀ : ℝ := 2 * C_opt
  have hK₀_pos : 0 < K₀ := by positivity
  let C_final : ℝ := C_opt + 6 * C_opt / ρ + 1 + 6 * C_opt * D / (Real.pi * A)
  have hD_nonneg : 0 ≤ D := Metric.diam_nonneg
  have hCfinal_pos : 0 < C_final := by positivity
  obtain ⟨L₀, hL₀_exp, hbounds⟩ := asymptotic_parameter_bounds hA_pos hCR_exp hK₀_pos
  have hL₀_pos : 0 < L₀ := lt_of_lt_of_le (Real.exp_pos 1) hL₀_exp
  refine ⟨C_final, hCfinal_pos, L₀, hL₀_pos, fun L hL ↦ ?_⟩
  obtain ⟨-, -, hM_exp, hn1, hε0, hε1, hM_n2, hsqrt, hlogR, hPhi1⟩ := hbounds L hL
  set Φ : ℝ := L ^ (1 / 5 : ℝ) * (Real.log L) ^ (2 / 5 : ℝ)
  set M : ℝ := L - K₀ * Φ
  set X : ℝ := M ^ (2 / 5 : ℝ) * (Real.log M) ^ (-1 / 5 : ℝ)
  set n : ℕ := Nat.floor X
  set ε : ℝ := (n : ℝ) * A / M
  set R : ℝ := C_R * (n : ℝ) / ε
  have hM_pos : 0 < M := lt_of_lt_of_le (Real.exp_pos 1) hM_exp
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_eq : (n : ℝ) * volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) / ε = M := by
    change (n : ℝ) * A / ε = M
    have hA' : A ≠ 0 := hA_pos.ne'
    dsimp [ε]
    field_simp [hn_pos.ne', hA', hM_pos.ne']
  obtain ⟨u, -, -, -, hdisc_U, hlen_U⟩ := hprop hn1 hε0 hε1
  rw [hM_eq] at hdisc_U hlen_U
  set S_U : Set (EuclideanSpace ℝ (Fin 2)) :=
    steinhausSet (Ω : Set (EuclideanSpace ℝ (Fin 2))) n ε u
  set L_U : ℝ := (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real S_U
  have hdisc_opt : buffonDiscrepancy Ω S_U ≤ C_opt * Φ := by
    calc
      buffonDiscrepancy Ω S_U ≤
          C_P * (M / (n : ℝ) ^ 2 + Real.sqrt ((n : ℝ) * Real.log R) + Real.log R) := hdisc_U
      _ ≤ C_P * (4 * Φ + Real.sqrt 2 * Φ + 2 * Φ) := by gcongr
      _ = C_opt * Φ := by dsimp [C_opt]; ring
  have hlen_opt : |L_U - M| ≤ C_opt * Φ := by
    have hsqrt2_le : Real.sqrt 2 ≤ 4 + Real.sqrt 2 + 2 := by linarith
    have hPhi_nn : 0 ≤ Φ := by linarith
    calc
      |L_U - M| ≤ C_P * Real.sqrt ((n : ℝ) * Real.log R) := hlen_U
      _ ≤ C_P * (Real.sqrt 2 * Φ) := by gcongr
      _ ≤ C_P * ((4 + Real.sqrt 2 + 2) * Φ) := by gcongr
      _ = C_opt * Φ := by dsimp [C_opt]; ring
  have hLU_le_L : L_U ≤ L := by
    have h1 : L_U - M ≤ C_opt * Φ := (abs_le.mp hlen_opt).2
    have h2 : M = L - 2 * C_opt * Φ := by dsimp [M, K₀]
    have hnn : 0 ≤ C_opt * Φ := by linarith [mul_nonneg hCopt_pos.le (by linarith : 0 ≤ Φ)]
    linarith
  have hΔ_le : L - L_U ≤ 3 * C_opt * Φ := by
    have h1 : -(C_opt * Φ) ≤ L_U - M := (abs_le.mp hlen_opt).1
    have h2 : M = L - 2 * C_opt * Φ := by dsimp [M, K₀]
    linarith
  obtain ⟨E, hE_fsu, hE_sub, hS_len, hS_disc⟩ :=
    exact_length_adjustment Ω hA_pos hρ_pos hball hn1 hε0 u hLU_le_L
  have hSU_fsu : IsFiniteSegmentUnion S_U :=
    steinhausSet_isFiniteSegmentUnion Ω.isCompact Ω.convex hε0 u
  have hSU_sub : S_U ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
    fun _ hx ↦ (mem_steinhausSet_iff.mp hx).1
  refine ⟨S_U ∪ E, hSU_fsu.union hE_fsu, Set.union_subset hSU_sub hE_sub, hS_len, ?_⟩
  set Δ : ℝ := L - L_U
  have h_final_bd : buffonDiscrepancy Ω (S_U ∪ E) ≤ C_final * Φ := by
    have h1 : buffonDiscrepancy Ω S_U ≤ C_opt * Φ := hdisc_opt
    have h2 : 2 * Δ / ρ + 1 ≤ (6 * C_opt / ρ + 1) * Φ := by
      have h2a : 2 * Δ / ρ ≤ 2 * (3 * C_opt * Φ) / ρ := by gcongr
      have h2b : 2 * (3 * C_opt * Φ) / ρ = (6 * C_opt / ρ) * Φ := by ring
      linarith
    have h3 : (2 * Δ * D) / (Real.pi * A) ≤ (6 * C_opt * D / (Real.pi * A)) * Φ := by
      have h3a : (2 * Δ * D) / (Real.pi * A) ≤ (2 * (3 * C_opt * Φ) * D) / (Real.pi * A) := by
        gcongr
      have h3b : (2 * (3 * C_opt * Φ) * D) / (Real.pi * A) =
          (6 * C_opt * D / (Real.pi * A)) * Φ := by ring
      linarith
    calc
      buffonDiscrepancy Ω (S_U ∪ E) ≤
          buffonDiscrepancy Ω S_U + (2 * Δ / ρ + 1) + (2 * Δ * D) / (Real.pi * A) := hS_disc
      _ ≤ C_opt * Φ + (6 * C_opt / ρ + 1) * Φ + (6 * C_opt * D / (Real.pi * A)) * Φ := by
        linarith
      _ = C_final * Φ := by dsimp [C_final]; ring
  simpa [Φ, mul_assoc] using h_final_bd

end Papers.arxiv_2605_10096
