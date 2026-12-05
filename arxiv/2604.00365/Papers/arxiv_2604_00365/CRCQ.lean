module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nguyen Huy Chieu, Nguyen Thi Quynh Trang, and Nguyen Thi Hai Yen, "Revisiting the Constant-Rank
Constraint Qualification for Second-Order Cone Programs", arXiv:2604.00365 (v1),
https://arxiv.org/abs/2604.00365. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2604_00365.FCR

import PaperLib.Optimization.Conic.Duality
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Characterization of CRCQ for Affine SOCP Constraints (`arXiv:2604.00365`, Section 4)

Necessary and sufficient characterizations of closedness of the normal-cone image $H(\bar x)$ and of
the constant rank constraint qualification (CRCQ) for affine second-order cone constraints
$g(x) := A x + b \in \mathcal{Q}(E)$ (`\eqref{SOCP}`), formalizing Section 4 of Chieu, Trang, and
Yen, *"Revisiting the Constant-Rank Constraint Qualification for Second-Order Cone Programs"*
(`arXiv:2604.00365`).

## Main declarations

- **Boundary-ray and subspace-intersection geometry**:
  `Papers.«arxiv-2604.00365».isClosed_nonneg_smul`,
  `Papers.«arxiv-2604.00365».secondOrderCone_inter_orth_eq_of_mem_socNonzeroBoundary`
  (`\eqref{cy1510}`),
  `Papers.«arxiv-2604.00365».affine_range_inter_secondOrderCone_trichotomy`.
- **Closedness of $H(\bar x)$ (Theorem `\ref{cy1210}`)**:
  `Papers.«arxiv-2604.00365».isClosed_socNormalConeImage_affine_iff`.
- **Failure of printed Corollary `\ref{cy1610}` and sharp repair**:
  `Papers.«arxiv-2604.00365».ex1Map`,
  `Papers.«arxiv-2604.00365».corollary_cy1610_printed_counterexample`,
  `Papers.«arxiv-2604.00365».not_isClosed_socNormalConeImage_affine_iff`,
  `Papers.«arxiv-2604.00365».example_after_cy1610`.
- **Characterization of CRCQ (Theorem `\ref{cy2010}` and Example)**:
  `Papers.«arxiv-2604.00365».socHasCRCQ_affine_iff`,
  `Papers.«arxiv-2604.00365».ex4Map`,
  `Papers.«arxiv-2604.00365».example_after_cy2010`.

## Source correspondence

- `2CTY_2026Mar29_Submision.tex` Section 4:
  - `\eqref{cy1510}`:
    `Papers.«arxiv-2604.00365».secondOrderCone_inter_orth_eq_of_mem_socNonzeroBoundary`.
  - Theorem `\ref{cy1210}`:
    `Papers.«arxiv-2604.00365».isClosed_socNormalConeImage_affine_iff`.
  - Corollary `\ref{cy1610}` / `\eqref{cy1910}` (see `Formalization Notes` below):
    `Papers.«arxiv-2604.00365».corollary_cy1610_printed_counterexample`,
    `Papers.«arxiv-2604.00365».not_isClosed_socNormalConeImage_affine_iff`.
  - Unlabelled Example after `\ref{cy1610}` (`\cite[Example 1]{andreani23c}`):
    `Papers.«arxiv-2604.00365».ex1Map`, `Papers.«arxiv-2604.00365».example_after_cy1610`.
  - Theorem `\ref{cy2010}`:
    `Papers.«arxiv-2604.00365».socHasCRCQ_affine_iff`.
  - Unlabelled Example after `\ref{cy2010}` (`\cite[Example 4]{andreani23c}`):
    `Papers.«arxiv-2604.00365».ex4Map`, `Papers.«arxiv-2604.00365».example_after_cy2010`.

## Formalization Notes

- Corollary `\ref{cy1610}` (`\eqref{cy1910}`, lines 497–506 of
  `2CTY_2026Mar29_Submision.tex`, `arXiv:2604.00365v1`): the printed equivalence omits the condition
  $g(\bar x) = 0$. Formal disproof on a feasible interior point in
  `Papers.«arxiv-2604.00365».corollary_cy1610_printed_counterexample` and repaired equivalence in
  `Papers.«arxiv-2604.00365».not_isClosed_socNormalConeImage_affine_iff`.
-/

@[expose] public section

open Filter Set
open scoped Topology InnerProductSpace Pointwise

namespace Papers.arxiv_2604_00365

private lemma prodLp_ext {α β : Type*} {x y : WithLp 2 (α × β)}
    (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y :=
  (WithLp.equiv 2 (α × β)).injective (Prod.ext h₁ h₂)

/-! ### 1. Ray Closedness and Image-Cone Trichotomy -/

section RayAndConeGeometry

/-- Every nonnegative ray `{t • w | 0 ≤ t}` in a real inner product space is closed. -/
theorem isClosed_nonneg_smul {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] (w : X) :
    IsClosed {z : X | ∃ t : ℝ, 0 ≤ t ∧ z = t • w} := by
  by_cases hw : w = 0
  · subst hw
    have heq : {z : X | ∃ t : ℝ, 0 ≤ t ∧ z = t • (0 : X)} = {0} := by
      ext z
      simp only [Set.mem_ofPred_eq, smul_zero, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, h0⟩ ↦ h0, fun h0 ↦ ⟨0, le_rfl, h0⟩⟩
    rw [heq]
    exact isClosed_singleton
  · have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
    have heq : {z : X | ∃ t : ℝ, 0 ≤ t ∧ z = t • w} =
        {z : X | z = (⟪z, w⟫_ℝ / ‖w‖ ^ 2) • w} ∩ {z : X | 0 ≤ ⟪z, w⟫_ℝ} := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      constructor
      · rintro ⟨t, ht, rfl⟩
        rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
          mul_div_cancel_right₀ _ hw_pos.ne']
        exact ⟨rfl, mul_nonneg ht hw_pos.le⟩
      · rintro ⟨hz, hnonneg⟩
        exact ⟨⟪z, w⟫_ℝ / ‖w‖ ^ 2, div_nonneg hnonneg hw_pos.le, hz⟩
    rw [heq]
    refine (isClosed_eq continuous_id
      (((continuous_id.inner continuous_const).div_const _).smul continuous_const)).inter ?_
    exact isClosed_le continuous_const (continuous_id.inner continuous_const)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For $v = (v_0, v_r) \in \mathrm{bd}^+(\mathcal{Q}(E))$, the orthogonal intersection
$\mathcal{Q}(E) \cap v^\perp$ equals $\{t \cdot \tilde v \mid t \le 0\}$. -/
theorem secondOrderCone_inter_orth_eq_of_mem_socNonzeroBoundary {v : WithLp 2 (ℝ × E)}
    (hv : v ∈ socNonzeroBoundary E) :
    (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) ∩ {u | ⟪u, v⟫_ℝ = 0} =
      {u | ∃ t : ℝ, t ≤ 0 ∧ u = t • socReflected v} := by
  have hv_norm : ‖v.snd‖ = v.fst := (mem_socNonzeroBoundary_iff.mp hv).2
  have hv_pos : 0 < v.fst := fst_pos_of_mem_socNonzeroBoundary hv
  have hvsnd_pos : 0 < ‖v.snd‖ := hv_norm.symm ▸ hv_pos
  ext u
  simp only [Set.mem_inter_iff, SetLike.mem_coe, ProperCone.mem_secondOrderCone_iff,
    Set.mem_ofPred_eq]
  refine ⟨fun ⟨hu_le, hu_orth⟩ ↦ ?_, ?_⟩
  · simp only [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd, RCLike.inner_apply,
      RCLike.conj_to_real] at hu_orth
    have hdot : u.fst * ‖v.snd‖ + ⟪u.snd, v.snd⟫_ℝ = 0 := by
      rw [hv_norm]
      linarith
    have hcs : -(‖u.snd‖ * ‖v.snd‖) ≤ ⟪u.snd, v.snd⟫_ℝ :=
      (abs_le.mp (abs_real_inner_le_norm u.snd v.snd)).1
    have hu_ge : ‖u.snd‖ ≤ u.fst := hu_le
    have hu_le' : u.fst ≤ ‖u.snd‖ := by
      have hmul : u.fst * ‖v.snd‖ ≤ ‖u.snd‖ * ‖v.snd‖ := by linarith
      exact le_of_mul_le_mul_right hmul hvsnd_pos
    have hu_eq : u.fst = ‖u.snd‖ := le_antisymm hu_le' hu_ge
    have hinner_neg : ⟪u.snd, v.snd⟫_ℝ = -(‖u.snd‖ * ‖v.snd‖) := by
      rw [← hu_eq]
      linarith
    have hsq0 : ‖v.fst • u.snd + u.fst • v.snd‖ ^ 2 = 0 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hv_pos.le,
        Real.norm_of_nonneg ((norm_nonneg u.snd).trans hu_le), inner_smul_left,
        inner_smul_right, RCLike.conj_to_real, hinner_neg, ← hv_norm, ← hu_eq]
      ring
    have hcol : v.fst • u.snd + u.fst • v.snd = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have husnd : u.snd = (-u.fst / v.fst) • v.snd := by
      have h1 : v.fst • u.snd = (-u.fst) • v.snd := by
        rw [neg_smul]
        exact eq_neg_of_add_eq_zero_left hcol
      calc u.snd = (v.fst)⁻¹ • (v.fst • u.snd) := (inv_smul_smul₀ hv_pos.ne' _).symm
        _ = (v.fst)⁻¹ • ((-u.fst) • v.snd) := by rw [h1]
        _ = (-u.fst / v.fst) • v.snd := by rw [smul_smul, div_eq_inv_mul, mul_comm]
    refine ⟨-u.fst / v.fst, div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr ((norm_nonneg u.snd).trans hu_le)) hv_pos.le, prodLp_ext ?_ ?_⟩
    · simp only [WithLp.smul_fst, socReflected_fst, smul_eq_mul]
      field_simp [hv_pos.ne']
    · simpa [WithLp.smul_snd, socReflected_snd] using husnd
  · rintro ⟨t, ht, rfl⟩
    refine ⟨?_, ?_⟩
    · simp only [WithLp.smul_snd, socReflected_snd, WithLp.smul_fst, socReflected_fst,
        smul_eq_mul, norm_smul, Real.norm_of_nonpos ht, hv_norm]
      ring_nf
      exact le_rfl
    · rw [inner_smul_left, inner_socReflected_self_of_mem_socNonzeroBoundary hv, mul_zero]

/-- Exhaustive trichotomy for $\mathrm{Im}(A) \cap \mathcal{Q}(E)$: either $\mathrm{Im}(A)$ meets
$\mathrm{int}(\mathcal{Q}(E))$, or $\mathrm{Im}(A) \cap \mathcal{Q}(E) = \{0\}$, or
$\mathrm{Im}(A) \cap \mathcal{Q}(E) = \mathbb{R}_+ v$ for some
$v \in \mathrm{bd}^+(\mathcal{Q}(E))$. -/
theorem affine_range_inter_secondOrderCone_trichotomy {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (A : X →L[ℝ] WithLp 2 (ℝ × E)) :
    (∃ d : X, A d ∈ interior (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E)))) ∨
    ((LinearMap.range A.toLinearMap : Set (WithLp 2 (ℝ × E))) ∩
      (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) = {0}) ∨
    (∃ v ∈ socNonzeroBoundary E,
      (LinearMap.range A.toLinearMap : Set (WithLp 2 (ℝ × E))) ∩
        (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) =
          {w | ∃ t : ℝ, 0 ≤ t ∧ w = t • v}) := by
  by_cases hint : ∃ d : X, A d ∈ interior (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E)))
  · exact Or.inl hint
  · by_cases hzero : (LinearMap.range A.toLinearMap : Set (WithLp 2 (ℝ × E))) ∩
        (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) = {0}
    · exact Or.inr (Or.inl hzero)
    · refine Or.inr (Or.inr ?_)
      have h0mem : (0 : WithLp 2 (ℝ × E)) ∈
          (LinearMap.range A.toLinearMap : Set (WithLp 2 (ℝ × E))) ∩
            (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) :=
        ⟨Submodule.zero_mem _, (ProperCone.secondOrderCone E).zero_mem⟩
      have hex_ne : ∃ v ∈ (LinearMap.range A.toLinearMap : Set (WithLp 2 (ℝ × E))) ∩
          (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))), v ≠ 0 := by
        by_contra hno
        push Not at hno
        apply hzero
        ext z
        simp only [Set.mem_singleton_iff]
        exact ⟨fun hz ↦ hno z hz, fun hz ↦ hz ▸ h0mem⟩
      obtain ⟨v, ⟨⟨d₁, hd₁⟩, hvQ⟩, hv_ne⟩ := hex_ne
      change A d₁ = v at hd₁
      have hv_not_int : v ∉ interior (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) :=
        fun hvint ↦ hint ⟨d₁, hd₁.symm ▸ hvint⟩
      have hv_bd : v ∈ socNonzeroBoundary E := by
        rcases mem_secondOrderCone_trichotomy hvQ with h0 | hi | hbd
        · exact absurd h0 hv_ne
        · exact absurd hi hv_not_int
        · exact hbd
      have hv_pos : 0 < v.fst := fst_pos_of_mem_socNonzeroBoundary hv_bd
      have hv_norm : ‖v.snd‖ = v.fst := (mem_socNonzeroBoundary_iff.mp hv_bd).2
      refine ⟨v, hv_bd, ?_⟩
      ext w
      simp only [Set.mem_inter_iff, SetLike.mem_coe, LinearMap.mem_range,
        ContinuousLinearMap.coe_coe, ProperCone.mem_secondOrderCone_iff, Set.mem_ofPred_eq]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨d₂, hd₂⟩, hwQ⟩
        by_cases hw0 : w = 0
        · exact ⟨0, le_rfl, by simp [hw0]⟩
        · have hw_not_int :
              w ∉ interior (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) :=
            fun hwint ↦ hint ⟨d₂, hd₂.symm ▸ hwint⟩
          have hw_bd : w ∈ socNonzeroBoundary E := by
            rcases mem_secondOrderCone_trichotomy (ProperCone.mem_secondOrderCone_iff.mpr hwQ)
              with h0 | hi | hbd
            · exact absurd h0 hw0
            · exact absurd hi hw_not_int
            · exact hbd
          have hw_norm : ‖w.snd‖ = w.fst := (mem_socNonzeroBoundary_iff.mp hw_bd).2
          have hw_nonneg : 0 ≤ w.fst := (fst_pos_of_mem_socNonzeroBoundary hw_bd).le
          have hsum_not_int :
              v + w ∉ interior (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) := by
            intro hsum_int
            refine hint ⟨d₁ + d₂, ?_⟩
            rwa [map_add, hd₁, hd₂]
          rw [ProperCone.mem_interior_secondOrderCone_iff, not_lt, WithLp.add_fst,
            WithLp.add_snd] at hsum_not_int
          have htri_eq : ‖v.snd + w.snd‖ = ‖v.snd‖ + ‖w.snd‖ :=
            le_antisymm (norm_add_le _ _) (by linarith [hv_norm, hw_norm])
          have hinner_eq : ⟪v.snd, w.snd⟫_ℝ = ‖v.snd‖ * ‖w.snd‖ := by
            have hsq := norm_add_sq_real v.snd w.snd
            rw [htri_eq] at hsq
            linarith
          have hsq0 : ‖w.fst • v.snd - v.fst • w.snd‖ ^ 2 = 0 := by
            rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hw_nonneg,
              Real.norm_of_nonneg hv_pos.le, inner_smul_left, inner_smul_right,
              RCLike.conj_to_real, hinner_eq, hv_norm, hw_norm]
            ring
          have hcol : w.fst • v.snd = v.fst • w.snd :=
            sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
          refine ⟨w.fst / v.fst, div_nonneg hw_nonneg hv_pos.le, prodLp_ext ?_ ?_⟩
          · simp only [WithLp.smul_fst, smul_eq_mul]
            exact (div_mul_cancel₀ _ hv_pos.ne').symm
          · simp only [WithLp.smul_snd]
            calc w.snd = (v.fst)⁻¹ • (v.fst • w.snd) := (inv_smul_smul₀ hv_pos.ne' _).symm
              _ = (v.fst)⁻¹ • (w.fst • v.snd) := by rw [← hcol]
              _ = (w.fst / v.fst) • v.snd := by rw [smul_smul, div_eq_inv_mul, mul_comm]
      · rintro ⟨t, ht, rfl⟩
        refine ⟨⟨t • d₁, by rw [map_smul, hd₁]⟩, ?_⟩
        exact ProperCone.mem_secondOrderCone_iff.mp
          ((ProperCone.secondOrderCone E).smul_mem hvQ ht)

end RayAndConeGeometry

/-! ### 2. Theorem `\ref{cy1210}`: Closedness of $H(\bar x)$ -/

section TheoremCy1210

variable {X E : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma adj_u0_eq_zero_of_range_inter_eq_ray
    {A : X →L[ℝ] WithLp 2 (ℝ × E)} {v : WithLp 2 (ℝ × E)}
    (hv : v ∈ socNonzeroBoundary E)
    (hinter : (LinearMap.range A.toLinearMap : Set (WithLp 2 (ℝ × E))) ∩
      (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) =
        {w | ∃ t : ℝ, 0 ≤ t ∧ w = t • v}) :
    A.adjoint (-socReflected v) = 0 := by
  have hv_mem : v ∈ (LinearMap.range A.toLinearMap : Set (WithLp 2 (ℝ × E))) ∩
      (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) := by
    rw [hinter]
    exact ⟨1, zero_le_one, (one_smul ℝ v).symm⟩
  obtain ⟨d₀, hd₀⟩ := hv_mem.1
  have hv_norm : ‖v.snd‖ = v.fst := (mem_socNonzeroBoundary_iff.mp hv).2
  have hv_pos : 0 < v.fst := fst_pos_of_mem_socNonzeroBoundary hv
  have hno_int : ∀ y ∈ LinearMap.range A.toLinearMap,
      y ∉ interior (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) := by
    intro y hy hy_int
    have hy_inter : y ∈ (LinearMap.range A.toLinearMap : Set (WithLp 2 (ℝ × E))) ∩
        (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) :=
      ⟨hy, interior_subset hy_int⟩
    rw [hinter] at hy_inter
    obtain ⟨t, ht, rfl⟩ := hy_inter
    rw [ProperCone.mem_interior_secondOrderCone_iff, WithLp.smul_snd, WithLp.smul_fst,
      smul_eq_mul, norm_smul, Real.norm_of_nonneg ht, hv_norm] at hy_int
    exact lt_irrefl _ hy_int
  have horth_all : ∀ x : X, ⟪-socReflected v, A x⟫_ℝ = 0 := by
    intro x
    by_contra hne
    have hex : ∃ x' : X, 0 < ⟪-socReflected v, A x'⟫_ℝ := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨-x, by rw [map_neg, inner_neg_right]; linarith⟩
      · exact ⟨x, hgt⟩
    obtain ⟨x', hx'⟩ := hex
    let α : ℝ := ⟪-socReflected v, A x'⟫_ℝ
    have hα_pos : 0 < α := hx'
    have hα_eq : α = v.fst * (A x').fst - ⟪v.snd, (A x').snd⟫_ℝ := by
      dsimp [α]
      simp only [RCLike.conj_to_real, inner_neg_left]
      ring
    let t : ℝ := max 1 ((|(A x').fst| + |(A x').fst ^ 2 - ‖(A x').snd‖ ^ 2| + 1) /
      min (v.fst) (2 * α))
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hmin_pos : 0 < min (v.fst) (2 * α) := lt_min hv_pos (by positivity)
    have hbd_fst : (|(A x').fst| + |(A x').fst ^ 2 - ‖(A x').snd‖ ^ 2| + 1) /
        min (v.fst) (2 * α) ≤ t := le_max_right _ _
    have htfst : 0 < (t • v + A x').fst := by
      rw [WithLp.add_fst, WithLp.smul_fst, smul_eq_mul]
      have h1 : |(A x').fst| + 1 ≤ t * min (v.fst) (2 * α) := by
        have hmul := (div_le_iff₀ hmin_pos).mp hbd_fst
        linarith [abs_nonneg ((A x').fst ^ 2 - ‖(A x').snd‖ ^ 2)]
      have h2 : t * min (v.fst) (2 * α) ≤ t * v.fst :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) ht_pos.le
      nlinarith [neg_abs_le (A x').fst]
    have hquad : ‖(t • v + A x').snd‖ ^ 2 < (t • v + A x').fst ^ 2 := by
      rw [WithLp.add_snd, WithLp.smul_snd, WithLp.add_fst, WithLp.smul_fst, smul_eq_mul,
        norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht_pos.le, hv_norm]
      have h1 : |(A x').fst ^ 2 - ‖(A x').snd‖ ^ 2| + 1 ≤ t * min (v.fst) (2 * α) := by
        have hmul := (div_le_iff₀ hmin_pos).mp hbd_fst
        linarith [abs_nonneg (A x').fst]
      have h2 : t * min (v.fst) (2 * α) ≤ t * (2 * α) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) ht_pos.le
      have hexp : (t * v.fst + (A x').fst) ^ 2 -
          ((t * v.fst) ^ 2 + 2 * ⟪t • v.snd, (A x').snd⟫_ℝ + ‖(A x').snd‖ ^ 2) =
          t * (2 * α) + ((A x').fst ^ 2 - ‖(A x').snd‖ ^ 2) := by
        rw [inner_smul_left, RCLike.conj_to_real, hα_eq]
        ring
      have hpos_diff : 0 < t * (2 * α) + ((A x').fst ^ 2 - ‖(A x').snd‖ ^ 2) := by
        nlinarith [neg_abs_le ((A x').fst ^ 2 - ‖(A x').snd‖ ^ 2)]
      linarith
    have hint_y : t • v + A x' ∈
        interior (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) :=
      ProperCone.mem_interior_secondOrderCone_iff.mpr
        ((sq_lt_sq₀ (norm_nonneg _) htfst.le).mp hquad)
    have hrange_y : t • v + A x' ∈ LinearMap.range A.toLinearMap :=
      ⟨t • d₀ + x', by simp [map_add, map_smul, hd₀]⟩
    exact hno_int _ hrange_y hint_y
  apply ext_inner_right ℝ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_left, horth_all x, inner_zero_left]

private lemma adjoint_apply_mem_closure_of_inner_eq_zero
    {A : X →L[ℝ] WithLp 2 (ℝ × E)} {v q : WithLp 2 (ℝ × E)}
    (hv : v ∈ socNonzeroBoundary E) (hadj_u0 : A.adjoint (-socReflected v) = 0)
    (hq : ⟪q, v⟫_ℝ = 0) :
    A.adjoint q ∈
      closure (A.adjoint '' (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E)))) := by
  let u₀ : WithLp 2 (ℝ × E) := -socReflected v
  have hv_norm : ‖v.snd‖ = v.fst := (mem_socNonzeroBoundary_iff.mp hv).2
  have hv_pos : 0 < v.fst := fst_pos_of_mem_socNonzeroBoundary hv
  have hqv_split : q.fst * v.fst + ⟪q.snd, v.snd⟫_ℝ = 0 := by
    simp only [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd, RCLike.inner_apply,
      RCLike.conj_to_real] at hq
    linarith
  let C : ℝ := (|q.fst ^ 2 - ‖q.snd‖ ^ 2| + 1) / (2 * v.fst ^ 2) + 1
  have hC_pos : 0 < C := by positivity
  let ySeq : ℕ → WithLp 2 (ℝ × E) := fun k ↦
    ((k : ℝ) + 1) • u₀ + (C / ((k : ℝ) + 1)) • v + q
  have hySeq_mem : ∀ᶠ k in atTop,
      ySeq k ∈ (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) := by
    let M : ℝ := 4 * C * |q.fst| * v.fst + 1
    have hM_pos : 0 < M := by positivity
    have hlim_div : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hbound_pos : (0 : ℝ) < (C * v.fst ^ 2) / M := by positivity
    have hsmall : ∀ᶠ k : ℕ in atTop,
        (1 : ℝ) / ((k : ℝ) + 1) < (C * v.fst ^ 2) / M :=
      hlim_div.eventually (Iio_mem_nhds hbound_pos)
    have hlarge_k : ∀ᶠ k : ℕ in atTop, |q.fst| / v.fst + 1 < (k : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_gt_atTop (|q.fst| / v.fst + 1)
    filter_upwards [hlarge_k, hsmall] with k hk_gt hk_div
    rw [SetLike.mem_coe, ProperCone.mem_secondOrderCone_iff]
    have hy_fst_eq : (ySeq k).fst =
        ((k : ℝ) + 1) * v.fst + (C / ((k : ℝ) + 1)) * v.fst + q.fst := by
      simp [ySeq, u₀]
    have hfst_pos : 0 < (ySeq k).fst := by
      have hterm1 : |q.fst| + v.fst < ((k : ℝ) + 1) * v.fst := by
        have hmul := (div_lt_iff₀ hv_pos).mp (by linarith : |q.fst| / v.fst < (k : ℝ))
        linarith [hv_pos]
      have hterm2 : 0 ≤ (C / ((k : ℝ) + 1)) * v.fst := by positivity
      rw [hy_fst_eq]
      linarith [neg_abs_le q.fst]
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hquad_pos : 0 ≤ (ySeq k).fst ^ 2 - ‖(ySeq k).snd‖ ^ 2 := by
      have hsnd_sq : ‖(ySeq k).snd‖ ^ 2 =
          (-((k : ℝ) + 1) + C / ((k : ℝ) + 1)) ^ 2 * v.fst ^ 2 +
            2 * (-((k : ℝ) + 1) + C / ((k : ℝ) + 1)) * (-(q.fst * v.fst)) + ‖q.snd‖ ^ 2 := by
        have hsnd_eq : (ySeq k).snd =
            (-((k : ℝ) + 1) + C / ((k : ℝ) + 1)) • v.snd + q.snd := by
          simp only [ySeq, u₀, WithLp.add_snd, WithLp.smul_snd, WithLp.neg_snd,
            socReflected_snd]
          module
        rw [hsnd_eq, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hv_norm,
          inner_smul_left, RCLike.conj_to_real]
        have hqv : ⟪v.snd, q.snd⟫_ℝ = -(q.fst * v.fst) := by
          rw [real_inner_comm]; linarith
        rw [hqv]
        ring
      have hdiff_id : (ySeq k).fst ^ 2 - ‖(ySeq k).snd‖ ^ 2 =
          4 * C * v.fst ^ 2 + 4 * C * q.fst * v.fst * ((1 : ℝ) / ((k : ℝ) + 1)) +
            (q.fst ^ 2 - ‖q.snd‖ ^ 2) := by
        rw [hy_fst_eq, hsnd_sq]
        field_simp [hk1_pos.ne']
        ring
      have h1 : |q.fst ^ 2 - ‖q.snd‖ ^ 2| + 1 ≤ 2 * C * v.fst ^ 2 := by
        dsimp [C]
        have h2v : (2 * v.fst ^ 2) ≠ 0 := by positivity
        field_simp [h2v]
        linarith [sq_nonneg v.fst]
      have h2 : |4 * C * q.fst * v.fst * ((1 : ℝ) / ((k : ℝ) + 1))| ≤ C * v.fst ^ 2 := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 : ℝ) / ((k : ℝ) + 1))]
        have habs_le : |4 * C * q.fst * v.fst| ≤ M := by
          have h4C : (0 : ℝ) < 4 * C := by positivity
          have heq : |4 * C * q.fst * v.fst| = 4 * C * |q.fst| * v.fst := by
            rw [abs_mul, abs_mul, abs_of_pos h4C, abs_of_pos hv_pos]
          rw [heq]
          dsimp [M]
          linarith
        calc |4 * C * q.fst * v.fst| * ((1 : ℝ) / ((k : ℝ) + 1))
            ≤ M * ((C * v.fst ^ 2) / M) :=
                mul_le_mul habs_le hk_div.le (by positivity) hM_pos.le
          _ = C * v.fst ^ 2 := by field_simp [hM_pos.ne']
      have h3 : -(C * v.fst ^ 2) ≤ 4 * C * q.fst * v.fst * ((1 : ℝ) / ((k : ℝ) + 1)) := by
        linarith [neg_abs_le (4 * C * q.fst * v.fst * ((1 : ℝ) / ((k : ℝ) + 1)))]
      have h4 : 0 ≤ C * v.fst ^ 2 := by positivity
      linarith [neg_abs_le (q.fst ^ 2 - ‖q.snd‖ ^ 2)]
    exact (sq_le_sq₀ (norm_nonneg _) hfst_pos.le).mp (sub_nonneg.mp hquad_pos)
  have hlim_img : Tendsto (fun k : ℕ ↦ A.adjoint (ySeq k)) atTop (𝓝 (A.adjoint q)) := by
    have heq_img : (fun k : ℕ ↦ A.adjoint (ySeq k)) =
        fun k : ℕ ↦ (C / ((k : ℝ) + 1)) • A.adjoint v + A.adjoint q := by
      funext k
      dsimp [ySeq]
      rw [map_add, map_add, map_smul, map_smul, hadj_u0, smul_zero, zero_add]
    rw [heq_img]
    have ht0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have ht1 : Tendsto (fun k : ℕ ↦ (C / ((k : ℝ) + 1)) • A.adjoint v) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (ht0.const_mul C).smul_const (A.adjoint v)
    simpa using ht1.add_const (A.adjoint q)
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨k, hk_mem, hk_U⟩ := (hySeq_mem.and (hlim_img.eventually hU)).exists
  exact ⟨A.adjoint (ySeq k), hk_U, ySeq k, hk_mem, rfl⟩

/-- At a feasible point `xBar` of an affine second-order cone constraint
$g(x) = A x + b \in \mathcal{Q}(E)$, the normal-cone image
$H(\bar x) = A^* [N_{\mathcal{Q}(E)}(A \bar x + b)]$ is closed if and only if either
$A \bar x + b \in \mathcal{Q}(E) \setminus \{0\}$, or $A \bar x + b = 0$ with
$\mathrm{Im}(A) \cap \mathrm{int}(\mathcal{Q}(E)) \neq \emptyset$, or $A \bar x + b = 0$ with
$\mathrm{Im}(A) \cap \mathcal{Q}(E) = \{0\}$, or $A \bar x + b = 0$ with
$\mathrm{Im}(A) = \mathbb{R}v$ for some $v \in \mathrm{bd}^+(\mathcal{Q}(E))$. -/
theorem isClosed_socNormalConeImage_affine_iff
    {A : X →L[ℝ] WithLp 2 (ℝ × E)} {b : WithLp 2 (ℝ × E)} {xBar : X}
    (hx : xBar ∈ socFeasibleSet fun x ↦ A x + b) :
    IsClosed (socNormalConeImage (fun x ↦ A x + b) xBar) ↔
      (A xBar + b ∈ (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) \ {0}) ∨
      (A xBar + b = 0 ∧
        ((LinearMap.range A.toLinearMap : Set (WithLp 2 (ℝ × E))) ∩
          interior (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E)))).Nonempty) ∨
      (A xBar + b = 0 ∧
        (LinearMap.range A.toLinearMap : Set (WithLp 2 (ℝ × E))) ∩
          (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) = {0}) ∨
      (A xBar + b = 0 ∧ ∃ v ∈ socNonzeroBoundary E,
        LinearMap.range A.toLinearMap = Submodule.span ℝ {v}) := by
  let g : X → WithLp 2 (ℝ × E) := fun x ↦ A x + b
  have hfg : fderiv ℝ g xBar = A := ((A.hasFDerivAt (x := xBar)).add_const b).fderiv
  have hH_eq : socNormalConeImage g xBar =
      A.adjoint '' VariationalAnalysis.innerLimitingNormalCone
        (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) (g xBar) := by
    rw [socNormalConeImage_def, hfg]
  rw [hH_eq]
  rcases mem_secondOrderCone_trichotomy (mem_socFeasibleSet_iff.mp hx) with h0 | hint | hbd
  · have himg_neg : A.adjoint '' VariationalAnalysis.innerLimitingNormalCone
        (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) (g xBar) =
        -(A.adjoint '' (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E)))) := by
      change A.adjoint '' VariationalAnalysis.innerLimitingNormalCone
        (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) (A xBar + b) = _
      rw [h0, innerLimitingNormalCone_secondOrderCone_zero]
      ext z
      simp only [Set.mem_image, Set.mem_neg, SetLike.mem_coe]
      refine ⟨fun ⟨y, hy, hyz⟩ ↦ ⟨-y, hy, by rw [map_neg, hyz]⟩,
        fun ⟨y, hy, hyz⟩ ↦ ⟨-y, by simpa using hy, by rw [map_neg, hyz, neg_neg]⟩⟩
    have hclosed_iff : IsClosed (A.adjoint '' VariationalAnalysis.innerLimitingNormalCone
        (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) (g xBar)) ↔
        IsClosed (A.adjoint '' (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E)))) := by
      rw [himg_neg]
      refine ⟨fun h ↦ ?_, fun h ↦ h.preimage continuous_neg⟩
      rw [show A.adjoint '' (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) =
        -(-(A.adjoint '' (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))))) from
        (neg_neg _).symm]
      exact h.preimage continuous_neg
    rw [hclosed_iff]
    constructor
    · intro hcl
      rcases affine_range_inter_secondOrderCone_trichotomy A with
        ⟨d, hd⟩ | hzero | ⟨v, hv_bd, hinter⟩
      · exact Or.inr (Or.inl ⟨h0, ⟨A d, ⟨d, rfl⟩, hd⟩⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h0, hzero⟩))
      · refine Or.inr (Or.inr (Or.inr ⟨h0, v, hv_bd, ?_⟩))
        have hv_range : v ∈ LinearMap.range A.toLinearMap := by
          have hmem : v ∈ (LinearMap.range A.toLinearMap : Set (WithLp 2 (ℝ × E))) ∩
              (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) := by
            rw [hinter]; exact ⟨1, zero_le_one, (one_smul ℝ v).symm⟩
          exact hmem.1
        have hle : Submodule.span ℝ {v} ≤ LinearMap.range A.toLinearMap :=
          Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_range)
        by_contra hne
        have hadj_u0 : A.adjoint (-socReflected v) = 0 :=
          adj_u0_eq_zero_of_range_inter_eq_ray hv_bd hinter
        have hex_q : ∃ q ∈ (Submodule.span ℝ {v})ᗮ, q ∉ (LinearMap.range A.toLinearMap)ᗮ := by
          by_contra hno
          push Not at hno
          apply hne
          refine le_antisymm ?_ hle
          rw [← Submodule.orthogonal_orthogonal (LinearMap.range A.toLinearMap),
            ← Submodule.orthogonal_orthogonal (Submodule.span ℝ {v})]
          exact Submodule.orthogonal_le hno
        obtain ⟨q, hqv, hq_not_range⟩ := hex_q
        have hqv_inner : ⟪q, v⟫_ℝ = 0 :=
          (Submodule.mem_orthogonal_singleton_iff_inner_left.mp hqv)
        have hq_adj_ne : A.adjoint q ≠ 0 := by
          intro hadj0
          apply hq_not_range
          intro z ⟨d, hd⟩
          rw [real_inner_comm, ← hd]
          change ⟪q, A d⟫_ℝ = 0
          rw [← ContinuousLinearMap.adjoint_inner_left, hadj0, inner_zero_left]
        have hq_mem : A.adjoint q ∈
            A.adjoint '' (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) := by
          rw [← hcl.closure_eq]
          exact adjoint_apply_mem_closure_of_inner_eq_zero hv_bd hadj_u0 hqv_inner
        have hnq_mem : -A.adjoint q ∈
            A.adjoint '' (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) := by
          rw [← hcl.closure_eq, ← map_neg]
          exact adjoint_apply_mem_closure_of_inner_eq_zero hv_bd hadj_u0
            (by rw [inner_neg_left, hqv_inner, neg_zero])
        obtain ⟨w₁, hw₁Q, hw₁_eq⟩ := hq_mem
        obtain ⟨w₂, hw₂Q, hw₂_eq⟩ := hnq_mem
        obtain ⟨d₀, hd₀⟩ := hv_range
        rw [ContinuousLinearMap.coe_coe] at hd₀
        have hsum_inner : ⟪w₁ + w₂, v⟫_ℝ = 0 := by
          calc ⟪w₁ + w₂, v⟫_ℝ = ⟪w₁ + w₂, A d₀⟫_ℝ := by rw [hd₀]
            _ = ⟪A.adjoint (w₁ + w₂), d₀⟫_ℝ := (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
            _ = ⟪A.adjoint w₁ + A.adjoint w₂, d₀⟫_ℝ := by rw [map_add]
            _ = ⟪0, d₀⟫_ℝ := by rw [hw₁_eq, hw₂_eq, add_neg_cancel]
            _ = 0 := inner_zero_left _
        have hw₁_inner_nonneg : 0 ≤ ⟪w₁, v⟫_ℝ := by
          have hmem_dual : v ∈ ProperCone.innerDual
              (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) := by
            rw [ProperCone.innerDual_secondOrderCone]
            exact socNonzeroBoundary_subset hv_bd
          exact hmem_dual hw₁Q
        have hw₂_inner_nonneg : 0 ≤ ⟪w₂, v⟫_ℝ := by
          have hmem_dual : v ∈ ProperCone.innerDual
              (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) := by
            rw [ProperCone.innerDual_secondOrderCone]
            exact socNonzeroBoundary_subset hv_bd
          exact hmem_dual hw₂Q
        have hw₁_orth : ⟪w₁, v⟫_ℝ = 0 := by
          rw [inner_add_left] at hsum_inner
          linarith
        have hw₁_ray : w₁ ∈ {u | ∃ t : ℝ, t ≤ 0 ∧ u = t • socReflected v} := by
          rw [← secondOrderCone_inter_orth_eq_of_mem_socNonzeroBoundary hv_bd]
          exact ⟨hw₁Q, hw₁_orth⟩
        obtain ⟨t, _, rfl⟩ := hw₁_ray
        have h0_q : A.adjoint q = 0 := by
          rw [← hw₁_eq, show t • socReflected v = (-t) • (-socReflected v) by module, map_smul,
            hadj_u0, smul_zero]
        exact hq_adj_ne h0_q
    · rintro (⟨_, hne⟩ | ⟨_, ⟨y, ⟨d, hd⟩, hy_int⟩⟩ | ⟨_, hzero⟩ | ⟨_, v, hv_bd, hspan⟩)
      · exact absurd h0 hne
      · refine ProperCone.isClosed_image_of_adjoint_mem_interior (K := ProperCone.secondOrderCone E)
          (A := A.adjoint) ⟨d, ?_⟩
        rw [ContinuousLinearMap.adjoint_adjoint, ProperCone.innerDual_secondOrderCone]
        exact hd.symm ▸ hy_int
      · have hno : ¬ ∃ y : X, A y ∈ ProperCone.secondOrderCone E ∧ A y ≠ 0 := by
          rintro ⟨y, hyQ, hy0⟩
          have hy_mem : A y ∈ (LinearMap.range A.toLinearMap : Set (WithLp 2 (ℝ × E))) ∩
              (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) := ⟨⟨y, rfl⟩, hyQ⟩
          rw [hzero, Set.mem_singleton_iff] at hy_mem
          exact hy0 hy_mem
        have hstiemke :=
          (ProperCone.isSolid_secondOrderCone (E := E)).exists_mem_interior_apply_eq_zero_iff
            A.adjoint
        rw [ContinuousLinearMap.adjoint_adjoint, ProperCone.innerDual_secondOrderCone] at hstiemke
        obtain ⟨q₀, hq₀_int, hq₀_ker⟩ := hstiemke.mpr hno
        obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hq₀_int)
        have himg_eq : A.adjoint '' (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) =
            (LinearMap.range A.adjoint.toLinearMap : Set X) := by
          ext z
          simp only [Set.mem_image, SetLike.mem_coe, LinearMap.mem_range,
            ContinuousLinearMap.coe_coe]
          refine ⟨fun ⟨w, _, hwz⟩ ↦ ⟨w, hwz⟩, fun ⟨w, hwz⟩ ↦ ?_⟩
          let t : ℝ := r / (2 * (‖w‖ + 1))
          have ht_pos : 0 < t := by positivity
          have hmem_ball : q₀ + t • w ∈ Metric.ball q₀ r := by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg ht_pos.le]
            dsimp [t]
            have hle : (r / (2 * (‖w‖ + 1))) * ‖w‖ ≤ r / 2 := by
              have h1 : (r / (2 * (‖w‖ + 1))) * ‖w‖ ≤ (r / (2 * (‖w‖ + 1))) * (‖w‖ + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
              have h2 : (r / (2 * (‖w‖ + 1))) * (‖w‖ + 1) = r / 2 := by
                field_simp [(by positivity : ‖w‖ + 1 ≠ 0)]
              linarith
            linarith
          have hmem_cone : t⁻¹ • (q₀ + t • w) ∈ ProperCone.secondOrderCone E :=
            (ProperCone.secondOrderCone E).smul_mem (hball hmem_ball) (inv_nonneg.mpr ht_pos.le)
          refine ⟨t⁻¹ • (q₀ + t • w), hmem_cone, ?_⟩
          rw [map_smul, map_add, hq₀_ker, zero_add, map_smul, smul_smul,
            inv_mul_cancel₀ ht_pos.ne', one_smul, hwz]
        rw [himg_eq]
        exact (LinearMap.range A.adjoint.toLinearMap).isClosed_of_finiteDimensional
      · have hv_ne_norm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr (mem_socNonzeroBoundary_iff.mp hv_bd).1
        have hv_norm_pos : 0 < ‖v‖ ^ 2 :=
          sq_pos_of_pos (norm_pos_iff.mpr (mem_socNonzeroBoundary_iff.mp hv_bd).1)
        let a : X := (‖v‖ ^ 2)⁻¹ • A.adjoint v
        have hformula : ∀ u : WithLp 2 (ℝ × E), A.adjoint u = ⟪u, v⟫_ℝ • a := fun u ↦ by
          apply ext_inner_right ℝ
          intro x
          have hAx_span : A x ∈ Submodule.span ℝ {v} := by
            rw [← hspan]
            exact LinearMap.mem_range_self _ x
          obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hAx_span
          rw [ContinuousLinearMap.adjoint_inner_left, ← hc, inner_smul_right,
            inner_smul_left, RCLike.conj_to_real, inner_smul_left, RCLike.conj_to_real,
            ContinuousLinearMap.adjoint_inner_left, ← hc, inner_smul_right,
            real_inner_self_eq_norm_sq]
          field_simp [hv_ne_norm]
        have himg_ray : A.adjoint '' (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) =
            {z : X | ∃ t : ℝ, 0 ≤ t ∧ z = t • a} := by
          ext z
          simp only [Set.mem_image, SetLike.mem_coe, Set.mem_ofPred_eq]
          refine ⟨?_, ?_⟩
          · rintro ⟨u, huQ, rfl⟩
            have hmem_dual : v ∈ ProperCone.innerDual
                (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) := by
              rw [ProperCone.innerDual_secondOrderCone]
              exact socNonzeroBoundary_subset hv_bd
            refine ⟨⟪u, v⟫_ℝ, ?_, hformula u⟩
            exact hmem_dual huQ
          · rintro ⟨t, ht, rfl⟩
            refine ⟨(t / ‖v‖ ^ 2) • v,
              (ProperCone.secondOrderCone E).smul_mem (socNonzeroBoundary_subset hv_bd)
                (div_nonneg ht hv_norm_pos.le), ?_⟩
            rw [hformula, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
              div_mul_cancel₀ _ hv_norm_pos.ne']
        rw [himg_ray]
        exact isClosed_nonneg_smul a
  · have himg0 : A.adjoint '' VariationalAnalysis.innerLimitingNormalCone
        (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) (g xBar) = {0} := by
      rw [innerLimitingNormalCone_secondOrderCone_interior hint]
      ext z
      simp
    rw [himg0]
    refine ⟨fun _ ↦ Or.inl ⟨interior_subset hint, ?_⟩, fun _ ↦ isClosed_singleton⟩
    intro hzero
    rw [hzero, ProperCone.mem_interior_secondOrderCone_iff, WithLp.zero_snd, WithLp.zero_fst,
      norm_zero] at hint
    exact lt_irrefl 0 hint
  · have himg_ray : A.adjoint '' VariationalAnalysis.innerLimitingNormalCone
        (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) (g xBar) =
        {z : X | ∃ t : ℝ, 0 ≤ t ∧ z = t • A.adjoint (socReflected (g xBar))} := by
      rw [innerLimitingNormalCone_secondOrderCone_boundary hbd]
      ext z
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, ⟨t, ht, hwt⟩, hwz⟩ ↦ ⟨t, ht, by rw [← hwz, hwt, map_smul]⟩,
        fun ⟨t, ht, hz⟩ ↦ ⟨t • socReflected (g xBar), ⟨t, ht, rfl⟩, by rw [map_smul, hz]⟩⟩
    rw [himg_ray]
    exact ⟨fun _ ↦ Or.inl ⟨socNonzeroBoundary_subset hbd, (mem_socNonzeroBoundary_iff.mp hbd).1⟩,
      fun _ ↦ isClosed_nonneg_smul _⟩

end TheoremCy1210

/-! ### 3. Non-Closedness Characterization, CRCQ Characterization, and Examples -/

section CorollaryAndTheoremCy2010

/-- Continuous linear map $A(x_1, x_2) = (x_1, (x_1, x_2))$ from $\mathbb{R}^2$ to
$\mathbb{R} \times \mathbb{R}^2$. -/
noncomputable def ex1Map :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (x 0, !₂[x 0, x 1])
      map_add' := fun x y ↦
        (WithLp.equiv 2 (ℝ × EuclideanSpace ℝ (Fin 2))).injective
          (Prod.ext rfl (by ext i; fin_cases i <;> simp))
      map_smul' := fun c x ↦
        (WithLp.equiv 2 (ℝ × EuclideanSpace ℝ (Fin 2))).injective
          (Prod.ext rfl (by ext i; fin_cases i <;> simp)) }

lemma ex1Map_def (x : EuclideanSpace ℝ (Fin 2)) :
    ex1Map x = WithLp.toLp 2 (x 0, !₂[x 0, x 1]) := rfl

@[simp, grind =] lemma ex1Map_apply (x : EuclideanSpace ℝ (Fin 2)) :
    ex1Map x = WithLp.toLp 2 (x 0, !₂[x 0, x 1]) := rfl

private lemma norm_fin_two_pair' (a b : ℝ) :
    ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2))‖ = √(a ^ 2 + b ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma ex1Map_range_properties :
    let v : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) := WithLp.toLp 2 (1, !₂[1, 0])
    v ∈ socNonzeroBoundary (EuclideanSpace ℝ (Fin 2)) ∧
      (LinearMap.range ex1Map.toLinearMap : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))) ∩
        (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) :
          Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))) =
        {w | ∃ t : ℝ, 0 ≤ t ∧ w = t • v} ∧
      LinearMap.range ex1Map.toLinearMap ≠ Submodule.span ℝ {v} := by
  intro v
  have hv_bd : v ∈ socNonzeroBoundary (EuclideanSpace ℝ (Fin 2)) := by
    rw [mem_socNonzeroBoundary_iff]
    refine ⟨?_, ?_⟩
    · intro h0
      have hf := congrArg (fun w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) ↦ w.fst) h0
      simp [v] at hf
    · simp [v, norm_fin_two_pair']
  have hinter : (LinearMap.range ex1Map.toLinearMap :
      Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))) ∩
      (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) :
        Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))) =
      {w | ∃ t : ℝ, 0 ≤ t ∧ w = t • v} := by
    ext w
    simp only [Set.mem_inter_iff, SetLike.mem_coe, LinearMap.mem_range,
      ContinuousLinearMap.coe_coe, ProperCone.mem_secondOrderCone_iff, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, rfl⟩, hxQ⟩
      simp only [ex1Map_apply, WithLp.toLp_snd, WithLp.toLp_fst, norm_fin_two_pair'] at hxQ
      have hx0 : 0 ≤ x 0 := (Real.sqrt_nonneg _).trans hxQ
      have hsq : x 0 ^ 2 + x 1 ^ 2 ≤ x 0 ^ 2 := by
        simpa [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ x 0 ^ 2 + x 1 ^ 2)] using
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hxQ 2
      have hx1 : x 1 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      refine ⟨x 0, hx0, prodLp_ext (by simp [v]) ?_⟩
      ext i
      fin_cases i <;> simp [v, hx1]
    · rintro ⟨t, ht, rfl⟩
      refine ⟨⟨!₂[t, 0], prodLp_ext (by simp [v]) (by ext i; fin_cases i <;> simp [v])⟩, ?_⟩
      simp only [WithLp.smul_snd, WithLp.smul_fst, smul_eq_mul, norm_smul, Real.norm_of_nonneg ht]
      simp [v, norm_fin_two_pair']
  have hne : LinearMap.range ex1Map.toLinearMap ≠ Submodule.span ℝ {v} := by
    intro heq
    have hmem : ex1Map !₂[0, 1] ∈ Submodule.span ℝ {v} := by
      rw [← heq]
      exact LinearMap.mem_range_self _ !₂[0, 1]
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
    have h0 := congrArg (fun w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) ↦ w.fst) ht
    have h1 := congrArg (fun w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) ↦ w.snd 1) ht
    simp [v] at h0 h1
  exact ⟨hv_bd, hinter, hne⟩

/-- On $\mathbb{R}^2$ with $g(x) = (x_1, (x_1, x_2)) + (1, (0, 0))$ and $\bar x = (0, 0)$, the
point $\bar x$ is feasible ($g(\bar x) = (1, (0, 0)) \in \mathrm{int}(\mathcal{Q}_3)$) and there
exists $v = (1, (1, 0)) \in \mathrm{bd}^+(\mathcal{Q}_3)$ with
$\mathrm{Im}(A) \cap \mathcal{Q}_3 = \mathbb{R}_+ v$ and $\mathrm{Im}(A) \neq \mathbb{R} v$, yet
$H(\bar x) = \{0\}$ is closed because $g(\bar x) \neq 0$. -/
theorem corollary_cy1610_printed_counterexample :
    let b : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
      WithLp.toLp 2 (1, (0 : EuclideanSpace ℝ (Fin 2)))
    let g : EuclideanSpace ℝ (Fin 2) → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
      fun x ↦ ex1Map x + b
    let xBar : EuclideanSpace ℝ (Fin 2) := 0
    xBar ∈ socFeasibleSet g ∧
      (∃ v ∈ socNonzeroBoundary (EuclideanSpace ℝ (Fin 2)),
        (LinearMap.range ex1Map.toLinearMap : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))) ∩
          (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) :
            Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))) =
          {w | ∃ t : ℝ, 0 ≤ t ∧ w = t • v} ∧
        LinearMap.range ex1Map.toLinearMap ≠ Submodule.span ℝ {v}) ∧
      IsClosed (socNormalConeImage g xBar) := by
  intro b g xBar
  have hfeas : xBar ∈ socFeasibleSet g := by
    rw [mem_socFeasibleSet_iff, ProperCone.mem_secondOrderCone_iff]
    simp [g, b, xBar, norm_fin_two_pair']
  obtain ⟨hv_bd, hinter, hne⟩ := ex1Map_range_properties
  have hclosed : IsClosed (socNormalConeImage g xBar) := by
    refine (isClosed_socNormalConeImage_affine_iff hfeas).mpr
      (Or.inl ⟨mem_socFeasibleSet_iff.mp hfeas, ?_⟩)
    intro h0
    have hf := congrArg (fun w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) ↦ w.fst) h0
    simp [b, xBar] at hf
  exact ⟨hfeas, ⟨_, hv_bd, hinter, hne⟩, hclosed⟩

/-- At a feasible point `xBar` of an affine second-order cone constraint
$g(x) = A x + b \in \mathcal{Q}(E)$, the normal-cone image $H(\bar x)$ fails to be closed if and
only if $A \bar x + b = 0$ and there exists $v \in \mathrm{bd}^+(\mathcal{Q}(E))$ such that
$\mathrm{Im}(A) \cap \mathcal{Q}(E) = \mathbb{R}_+ v$ and $\mathrm{Im}(A) \neq \mathbb{R}v$. -/
theorem not_isClosed_socNormalConeImage_affine_iff
    {X E : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A : X →L[ℝ] WithLp 2 (ℝ × E)} {b : WithLp 2 (ℝ × E)} {xBar : X}
    (hx : xBar ∈ socFeasibleSet fun x ↦ A x + b) :
    ¬ IsClosed (socNormalConeImage (fun x ↦ A x + b) xBar) ↔
      A xBar + b = 0 ∧ ∃ v ∈ socNonzeroBoundary E,
        (LinearMap.range A.toLinearMap : Set (WithLp 2 (ℝ × E))) ∩
          (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) =
            {w | ∃ t : ℝ, 0 ≤ t ∧ w = t • v} ∧
        LinearMap.range A.toLinearMap ≠ Submodule.span ℝ {v} := by
  rw [isClosed_socNormalConeImage_affine_iff hx]
  have hgx : A xBar + b ∈ ProperCone.secondOrderCone E := mem_socFeasibleSet_iff.mp hx
  constructor
  · intro hnot
    have h0 : A xBar + b = 0 := by
      by_contra hne
      exact hnot (Or.inl ⟨hgx, hne⟩)
    refine ⟨h0, ?_⟩
    rcases affine_range_inter_secondOrderCone_trichotomy A with
      ⟨d, hd⟩ | hzero | ⟨v, hv_bd, hinter⟩
    · exact absurd (Or.inr (Or.inl ⟨h0, ⟨A d, ⟨d, rfl⟩, hd⟩⟩)) hnot
    · exact absurd (Or.inr (Or.inr (Or.inl ⟨h0, hzero⟩))) hnot
    · refine ⟨v, hv_bd, hinter, fun hspan ↦ hnot (Or.inr (Or.inr (Or.inr ⟨h0, v, hv_bd, hspan⟩)))⟩
  · rintro ⟨h0, v, hv_bd, hinter, hne⟩
    rintro (⟨_, hne0⟩ | ⟨_, ⟨y, hy_range, hy_int⟩⟩ | ⟨_, hzero⟩ | ⟨_, v', hv'_bd, hspan⟩)
    · exact hne0 h0
    · have hy_mem : y ∈ (LinearMap.range A.toLinearMap : Set (WithLp 2 (ℝ × E))) ∩
          (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) :=
        ⟨hy_range, interior_subset hy_int⟩
      rw [hinter] at hy_mem
      obtain ⟨t, ht, rfl⟩ := hy_mem
      rw [ProperCone.mem_interior_secondOrderCone_iff, WithLp.smul_snd, WithLp.smul_fst,
        smul_eq_mul, norm_smul, Real.norm_of_nonneg ht,
        (mem_socNonzeroBoundary_iff.mp hv_bd).2] at hy_int
      exact lt_irrefl _ hy_int
    · have hv_mem : v ∈ (LinearMap.range A.toLinearMap : Set (WithLp 2 (ℝ × E))) ∩
          (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) := by
        rw [hinter]; exact ⟨1, zero_le_one, (one_smul ℝ v).symm⟩
      rw [hzero, Set.mem_singleton_iff] at hv_mem
      exact (mem_socNonzeroBoundary_iff.mp hv_bd).1 hv_mem
    · have hv_mem : v ∈ (LinearMap.range A.toLinearMap : Set (WithLp 2 (ℝ × E))) ∩
          (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) := by
        rw [hinter]; exact ⟨1, zero_le_one, (one_smul ℝ v).symm⟩
      have hv_span : v ∈ Submodule.span ℝ {v'} := hspan ▸ hv_mem.1
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv_span
      have hc_ne : c ≠ 0 := by
        rintro rfl
        rw [zero_smul] at hc
        exact (mem_socNonzeroBoundary_iff.mp hv_bd).1 hc.symm
      have hspan_eq : Submodule.span ℝ {v} = Submodule.span ℝ {v'} := by
        refine le_antisymm (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_span))
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
        change v' ∈ Submodule.span ℝ {v}
        rw [Submodule.mem_span_singleton]
        exact ⟨c⁻¹, by rw [← hc, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]⟩
      exact hne (hspan.trans hspan_eq.symm)

/-- For $g(x) = (x_1, (x_1, x_2)) \in \mathcal{Q}_3$ on $\mathbb{R}^2$ at $\bar x = (0, 0)$, the
normal-cone image $H(0)$ is not closed. -/
theorem example_after_cy1610 :
    let g : EuclideanSpace ℝ (Fin 2) → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
      fun x ↦ ex1Map x + 0
    let xBar : EuclideanSpace ℝ (Fin 2) := 0
    xBar ∈ socFeasibleSet g ∧ ¬ IsClosed (socNormalConeImage g xBar) := by
  intro g xBar
  have hfeas : xBar ∈ socFeasibleSet g := by
    rw [mem_socFeasibleSet_iff]; simp [g, xBar]
  obtain ⟨hv_bd, hinter, hne⟩ := ex1Map_range_properties
  refine ⟨hfeas, (not_isClosed_socNormalConeImage_affine_iff hfeas).mpr ?_⟩
  exact ⟨by simp [xBar], _, hv_bd, hinter, hne⟩

/-- At a feasible point `xBar` of an affine second-order cone constraint
$g(x) = A x + b \in \mathcal{Q}(E)$, the constant rank constraint qualification holds at `xBar`
if and only if either $A \bar x + b \in \mathrm{int}(\mathcal{Q}(E))$, or
$A \bar x + b \in \mathrm{bd}^+(\mathcal{Q}(E))$ with nondegeneracy at `xBar`, or
$A \bar x + b \in \mathrm{bd}^+(\mathcal{Q}(E))$ and `ProperCone.socEigenMin (A · + b)` vanishes
near `xBar`, or $A \bar x + b = 0$ with
$\mathrm{Im}(A) \cap \mathrm{int}(\mathcal{Q}(E)) \neq \emptyset$, or $A \bar x + b = 0$ with
$\mathrm{Im}(A) \cap \mathcal{Q}(E) = \{0\}$, or $A \bar x + b = 0$ with
$\mathrm{Im}(A) = \mathbb{R}v$ for some $v \in \mathrm{bd}^+(\mathcal{Q}(E))$. -/
theorem socHasCRCQ_affine_iff
    {X E : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A : X →L[ℝ] WithLp 2 (ℝ × E)} {b : WithLp 2 (ℝ × E)} {xBar : X}
    (hx : xBar ∈ socFeasibleSet fun x ↦ A x + b) :
    socHasCRCQ (fun x ↦ A x + b) xBar ↔
      (A xBar + b ∈ interior (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E)))) ∨
      (A xBar + b ∈ socNonzeroBoundary E ∧ socNonDegenerate (fun x ↦ A x + b) xBar) ∨
      (A xBar + b ∈ socNonzeroBoundary E ∧
        ∃ V ∈ 𝓝 xBar, ∀ x ∈ V, ProperCone.socEigenMin (A x + b) = 0) ∨
      (A xBar + b = 0 ∧
        ((LinearMap.range A.toLinearMap : Set (WithLp 2 (ℝ × E))) ∩
          interior (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E)))).Nonempty) ∨
      (A xBar + b = 0 ∧
        (LinearMap.range A.toLinearMap : Set (WithLp 2 (ℝ × E))) ∩
          (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) = {0}) ∨
      (A xBar + b = 0 ∧ ∃ v ∈ socNonzeroBoundary E,
        LinearMap.range A.toLinearMap = Submodule.span ℝ {v}) := by
  rw [socHasCRCQ_iff, socHasFCR_affine_iff hx, isClosed_socNormalConeImage_affine_iff hx]
  constructor
  · rintro ⟨hfcr, hcl⟩
    rcases hfcr with h0 | hint | ⟨hbd, hnd⟩ | ⟨hbd, V, hV, hvan⟩
    · rcases hcl with ⟨_, hne0⟩ | ⟨_, hne⟩ | ⟨_, hzero⟩ | ⟨_, v, hv_bd, hspan⟩
      · exact absurd h0 hne0
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, hne⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, hzero⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h0, v, hv_bd, hspan⟩))))
    · exact Or.inl hint
    · exact Or.inr (Or.inl ⟨hbd, hnd⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hbd, V, hV, hvan⟩))
  · rintro (hint | ⟨hbd, hnd⟩ | ⟨hbd, V, hV, hvan⟩ | ⟨h0, hne⟩ | ⟨h0, hzero⟩ |
        ⟨h0, v, hv_bd, hspan⟩)
    · refine ⟨Or.inr (Or.inl hint), Or.inl ⟨interior_subset hint, fun h0 ↦ ?_⟩⟩
      rw [h0, ProperCone.mem_interior_secondOrderCone_iff, WithLp.zero_snd, WithLp.zero_fst,
        norm_zero] at hint
      exact lt_irrefl 0 hint
    · exact ⟨Or.inr (Or.inr (Or.inl ⟨hbd, hnd⟩)),
        Or.inl ⟨socNonzeroBoundary_subset hbd, (mem_socNonzeroBoundary_iff.mp hbd).1⟩⟩
    · exact ⟨Or.inr (Or.inr (Or.inr ⟨hbd, V, hV, hvan⟩)),
        Or.inl ⟨socNonzeroBoundary_subset hbd, (mem_socNonzeroBoundary_iff.mp hbd).1⟩⟩
    · exact ⟨Or.inl h0, Or.inr (Or.inl ⟨h0, hne⟩)⟩
    · exact ⟨Or.inl h0, Or.inr (Or.inr (Or.inl ⟨h0, hzero⟩))⟩
    · exact ⟨Or.inl h0, Or.inr (Or.inr (Or.inr ⟨h0, v, hv_bd, hspan⟩))⟩

/-- Continuous linear map $A(x) = (x, (-x, 0))$ from $\mathbb{R}$ to
$\mathbb{R} \times \mathbb{R}^2$. -/
noncomputable def ex4Map :
    EuclideanSpace ℝ (Fin 1) →L[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (x 0, !₂[-x 0, 0])
      map_add' := fun x y ↦
        (WithLp.equiv 2 (ℝ × EuclideanSpace ℝ (Fin 2))).injective
          (Prod.ext rfl (by ext i; fin_cases i <;> simp [add_comm]))
      map_smul' := fun c x ↦
        (WithLp.equiv 2 (ℝ × EuclideanSpace ℝ (Fin 2))).injective
          (Prod.ext rfl (by ext i; fin_cases i <;> simp)) }

lemma ex4Map_def (x : EuclideanSpace ℝ (Fin 1)) :
    ex4Map x = WithLp.toLp 2 (x 0, !₂[-x 0, 0]) := rfl

@[simp, grind =] lemma ex4Map_apply (x : EuclideanSpace ℝ (Fin 1)) :
    ex4Map x = WithLp.toLp 2 (x 0, !₂[-x 0, 0]) := rfl

/-- For $g(x) = (x, (-x, 0)) \in \mathcal{Q}_3$ on $\mathbb{R}$ at $\bar x = 0$, the constant rank
constraint qualification holds at $\bar x$. -/
theorem example_after_cy2010 :
    let g : EuclideanSpace ℝ (Fin 1) → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
      fun x ↦ ex4Map x + 0
    let xBar : EuclideanSpace ℝ (Fin 1) := 0
    xBar ∈ socFeasibleSet g ∧ socHasCRCQ g xBar := by
  intro g xBar
  have hfeas : xBar ∈ socFeasibleSet g := by
    rw [mem_socFeasibleSet_iff]; simp [g, xBar]
  let v : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) := WithLp.toLp 2 (1, !₂[-1, 0])
  have hv_bd : v ∈ socNonzeroBoundary (EuclideanSpace ℝ (Fin 2)) := by
    rw [mem_socNonzeroBoundary_iff]
    refine ⟨?_, ?_⟩
    · intro h0
      have hf := congrArg (fun w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) ↦ w.fst) h0
      simp [v] at hf
    · simp [v, norm_fin_two_pair']
  have hspan : LinearMap.range ex4Map.toLinearMap = Submodule.span ℝ {v} := by
    ext w
    rw [LinearMap.mem_range, ContinuousLinearMap.coe_coe, Submodule.mem_span_singleton]
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨x 0, ?_⟩, fun ⟨t, ht⟩ ↦ ⟨!₂[t], ?_⟩⟩
    · rw [← hx]
      refine prodLp_ext (by simp [v]) ?_
      ext i
      fin_cases i <;> simp [v]
    · rw [← ht]
      refine prodLp_ext (by simp [v]) ?_
      ext i
      fin_cases i <;> simp [v]
  refine ⟨hfeas, (socHasCRCQ_affine_iff hfeas).mpr ?_⟩
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by simp [xBar], v, hv_bd, hspan⟩))))

end CorollaryAndTheoremCy2010

end Papers.arxiv_2604_00365
