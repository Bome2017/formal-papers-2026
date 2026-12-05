module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haibin Ye, Hao Ge, Gong Cheng, "A Note on
   the Point-Clothoid Distance Algorithm", arXiv:2609.10179, https://arxiv.org/abs/2609.10179.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.AnnulusTrilateration
public import Mathlib.Data.Set.Card

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Supporting Lines of Closed Convex Planar Sets (`lem:aux-lemma`)

Formalization of the Appendix A auxiliary lemma (`lem:aux-lemma`): for any nonempty closed
convex subset `C ⊂ ℝ²` and any point `q ∉ C`, at most two supporting lines of `C` pass through
`q`.

## Main declarations

- `IsSupportingLineThrough`, `isSupportingLineThrough_def`: tight supporting line of `C` at `q`.
- `supportingLines_finite`: finiteness of the set of supporting lines of `C` through `q`.
- `supportingLines_ncard_le_two`: upper bound `≤ 2` on supporting lines (`lem:aux-lemma`).

## Source correspondence

Corresponds to `main.tex` (arXiv:2609.10179), Appendix A.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace Real

namespace Papers.arxiv_2609_10179

/-- A line `L` through `q` is a (tight) supporting line of `C ⊂ ℝ²` if `C` lies in one closed
half-plane bounded by `L` and `inf_{x ∈ C} ⟪n, x - q⟫ = 0`. -/
def IsSupportingLineThrough (C : Set (EuclideanSpace ℝ (Fin 2)))
    (q : EuclideanSpace ℝ (Fin 2)) (L : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ n : EuclideanSpace ℝ (Fin 2), ‖n‖ = 1 ∧
    L = {p | ⟪n, p - q⟫_ℝ = 0} ∧
    (∀ x ∈ C, 0 ≤ ⟪n, x - q⟫_ℝ) ∧
    (∀ ε > 0, ∃ x ∈ C, ⟪n, x - q⟫_ℝ < ε)

/-- Definitional unfolding of `IsSupportingLineThrough`. -/
theorem isSupportingLineThrough_def (C : Set (EuclideanSpace ℝ (Fin 2)))
    (q : EuclideanSpace ℝ (Fin 2)) (L : Set (EuclideanSpace ℝ (Fin 2))) :
    IsSupportingLineThrough C q L =
      ∃ n : EuclideanSpace ℝ (Fin 2), ‖n‖ = 1 ∧
        L = {p | ⟪n, p - q⟫_ℝ = 0} ∧
        (∀ x ∈ C, 0 ≤ ⟪n, x - q⟫_ℝ) ∧
        (∀ ε > 0, ∃ x ∈ C, ⟪n, x - q⟫_ℝ < ε) := by rfl

private lemma cos_two_mul_arctan_eq (t : ℝ) :
    Real.cos (2 * Real.arctan t) = (1 - t ^ 2) / (1 + t ^ 2) := by
  rw [two_mul, Real.cos_add, Real.cos_arctan, Real.sin_arctan]
  have hsq : √(1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  rw [div_mul_div_comm, div_mul_div_comm, one_mul, ← sq, ← sq, hsq, sub_div]

private lemma sin_two_mul_arctan_eq (t : ℝ) :
    Real.sin (2 * Real.arctan t) = 2 * t / (1 + t ^ 2) := by
  rw [two_mul, Real.sin_add, Real.cos_arctan, Real.sin_arctan]
  have hsq : √(1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  rw [show t / √(1 + t ^ 2) * (1 / √(1 + t ^ 2)) +
      1 / √(1 + t ^ 2) * (t / √(1 + t ^ 2)) =
      2 * t / (√(1 + t ^ 2) ^ 2) by ring, hsq]

private lemma abs_le_pi_div_two_of_cos_nonneg {u : ℝ}
    (hu_lo : -(3 * Real.pi / 2) < u) (hu_hi : u < 3 * Real.pi / 2)
    (hcos : 0 ≤ Real.cos u) : |u| ≤ Real.pi / 2 := by
  by_contra! hgt
  have hpos_abs : (0 : ℝ) < |u| := lt_trans (by positivity) hgt
  rcases lt_or_gt_of_ne (abs_pos.mp hpos_abs) with hneg | hpos
  · have hu2 : u < -(Real.pi / 2) := by linarith [abs_of_neg hneg]
    have hneg_cos : Real.cos u < 0 := by
      have hsub : Real.cos u = -Real.cos (u + Real.pi) := by rw [Real.cos_add_pi, neg_neg]
      rw [hsub, neg_lt_zero]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    linarith
  · have hu1 : Real.pi / 2 < u := by linarith [abs_of_pos hpos]
    have hneg_cos : Real.cos u < 0 := by
      have hsub : Real.cos u = -Real.cos (u - Real.pi) := by rw [Real.cos_sub_pi, neg_neg]
      rw [hsub, neg_lt_zero]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    linarith

private lemma orthonormal_rot90_norm_sq {v : EuclideanSpace ℝ (Fin 2)}
    (hv : ‖v‖ = 1) (a b : ℝ) :
    ‖a • v + b • EuclideanGeometry.rot90 v‖ ^ 2 = a ^ 2 + b ^ 2 := by
  have hvv : ⟪v, v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have hvpvp : ⟪EuclideanGeometry.rot90 v, EuclideanGeometry.rot90 v⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, EuclideanGeometry.norm_rot90, hv, one_pow]
  have hvvp : ⟪v, EuclideanGeometry.rot90 v⟫_ℝ = 0 := EuclideanGeometry.inner_self_rot90 v
  have hvpv : ⟪EuclideanGeometry.rot90 v, v⟫_ℝ = 0 := EuclideanGeometry.inner_rot90_self v
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    hvv, hvpvp, hvvp, hvpv]
  ring

private lemma orthonormal_rot90_inner {v : EuclideanSpace ℝ (Fin 2)}
    (hv : ‖v‖ = 1) (a b c d : ℝ) :
    ⟪a • v + b • EuclideanGeometry.rot90 v, c • v + d • EuclideanGeometry.rot90 v⟫_ℝ =
      a * c + b * d := by
  have hvv : ⟪v, v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have hvpvp : ⟪EuclideanGeometry.rot90 v, EuclideanGeometry.rot90 v⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, EuclideanGeometry.norm_rot90, hv, one_pow]
  have hvvp : ⟪v, EuclideanGeometry.rot90 v⟫_ℝ = 0 := EuclideanGeometry.inner_self_rot90 v
  have hvpv : ⟪EuclideanGeometry.rot90 v, v⟫_ℝ = 0 := EuclideanGeometry.inner_rot90_self v
  rw [inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    hvv, hvpvp, hvvp, hvpv]
  ring

private lemma supportingLines_finite_and_ncard_le_two {C : Set (EuclideanSpace ℝ (Fin 2))}
    {q : EuclideanSpace ℝ (Fin 2)} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hq : q ∉ C) :
    {L | IsSupportingLineThrough C q L}.Finite ∧
      {L | IsSupportingLineThrough C q L}.ncard ≤ 2 := by
  obtain ⟨g, u, hgq, hgC⟩ := geometric_hahn_banach_point_closed hC_conv hC_closed hq
  let w : EuclideanSpace ℝ (Fin 2) := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm g
  have hw_prop : ∀ x, ⟪w, x⟫_ℝ = g x := fun x ↦ by
    simp [w, InnerProductSpace.toDual_symm_apply]
  have hw_ne : w ≠ 0 := by
    obtain ⟨x₀, hx₀⟩ := hC_ne
    intro h0
    have hgt := hgC x₀ hx₀
    have hgx := hw_prop x₀
    have hgq' := hw_prop q
    rw [h0, inner_zero_left] at hgx hgq'
    linarith
  let c : ℝ := u - g q
  have hc_pos : 0 < c := sub_pos.mpr hgq
  let v : EuclideanSpace ℝ (Fin 2) := ‖w‖⁻¹ • w
  let vPerp : EuclideanSpace ℝ (Fin 2) := EuclideanGeometry.rot90 v
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
  have hv_pos : ∀ x ∈ C, c / ‖w‖ ≤ ⟪v, x - q⟫_ℝ := fun x hx ↦ by
    rw [real_inner_smul_left, inner_sub_right, hw_prop, hw_prop, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (by linarith [hgC x hx]) (inv_nonneg.mpr (norm_nonneg w))
  have hc'_pos : 0 < c / ‖w‖ := div_pos hc_pos (norm_pos_iff.mpr hw_ne)
  let α : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    Real.arctan (⟪vPerp, x - q⟫_ℝ / ⟪v, x - q⟫_ℝ)
  have hα_bdd : BddBelow (α '' C) ∧ BddAbove (α '' C) := by
    refine ⟨⟨-(Real.pi / 2), ?_⟩, ⟨Real.pi / 2, ?_⟩⟩
    · rintro y ⟨x, _, rfl⟩; exact (Real.neg_pi_div_two_lt_arctan _).le
    · rintro y ⟨x, _, rfl⟩; exact (Real.arctan_lt_pi_div_two _).le
  have hα_ne : (α '' C).Nonempty := hC_ne.image α
  let αmin : ℝ := sInf (α '' C)
  let αmax : ℝ := sSup (α '' C)
  let lineOf : ℝ → Set (EuclideanSpace ℝ (Fin 2)) := fun θ ↦
    {p | ⟪Real.cos θ • v + Real.sin θ • vPerp, p - q⟫_ℝ = 0}
  have hsub_two : {L | IsSupportingLineThrough C q L} ⊆
      {lineOf (αmax - Real.pi / 2), lineOf (αmin + Real.pi / 2)} := by
    intro L ⟨n, hn_norm, hL_eq, hn_nonneg, hn_tight⟩
    have hn_exp : n = ⟪n, v⟫_ℝ • v + ⟪n, vPerp⟫_ℝ • vPerp :=
      EuclideanGeometry.eq_inner_smul_add_rot90_of_norm_eq_one hv_norm n
    set a : ℝ := ⟪n, v⟫_ℝ
    set b : ℝ := ⟪n, vPerp⟫_ℝ
    have ha2b2 : a ^ 2 + b ^ 2 = 1 := by
      have hsq := orthonormal_rot90_norm_sq hv_norm a b
      change ‖a • v + b • vPerp‖ ^ 2 = a ^ 2 + b ^ 2 at hsq
      rw [← hn_exp, hn_norm, one_pow] at hsq
      exact hsq.symm
    have ha_ne : a ≠ -1 := by
      intro hneg
      have hb0 : b = 0 := by nlinarith
      have hn_neg : n = -v := by rw [hn_exp, hneg, hb0]; simp
      obtain ⟨x₀, hx₀⟩ := hC_ne
      have h0 := hn_nonneg x₀ hx₀
      rw [hn_neg, inner_neg_left] at h0
      linarith [hv_pos x₀ hx₀]
    have ha1_pos : 0 < 1 + a := by
      by_contra! hle
      have hb0 : b = 0 := by nlinarith
      have hneg1 : a = -1 := by nlinarith
      exact ha_ne hneg1
    let θ : ℝ := 2 * Real.arctan (b / (1 + a))
    have hθ_lo : -Real.pi < θ := by
      have := Real.neg_pi_div_two_lt_arctan (b / (1 + a)); linarith
    have hθ_hi : θ < Real.pi := by
      have := Real.arctan_lt_pi_div_two (b / (1 + a)); linarith
    have hcosθ : Real.cos θ = a := by
      rw [show θ = 2 * Real.arctan (b / (1 + a)) from rfl, cos_two_mul_arctan_eq]
      have hb2 : b ^ 2 = 1 - a ^ 2 := by linarith
      field_simp [ha1_pos.ne']
      rw [hb2]; ring
    have hsinθ : Real.sin θ = b := by
      rw [show θ = 2 * Real.arctan (b / (1 + a)) from rfl, sin_two_mul_arctan_eq]
      have hb2 : b ^ 2 = 1 - a ^ 2 := by linarith
      field_simp [ha1_pos.ne']
      rw [hb2]; ring
    have hL_θ : L = lineOf θ := by rw [hL_eq, hn_exp, ← hcosθ, ← hsinθ]
    have hinner_eq : ∀ x ∈ C, ⟪n, x - q⟫_ℝ = ‖x - q‖ * Real.cos (θ - α x) := fun x hx ↦ by
      have hx_exp : x - q = ⟪v, x - q⟫_ℝ • v + ⟪vPerp, x - q⟫_ℝ • vPerp := by
        simpa only [real_inner_comm] using
          EuclideanGeometry.eq_inner_smul_add_rot90_of_norm_eq_one hv_norm (x - q)
      have hvx_pos : 0 < ⟪v, x - q⟫_ℝ := hc'_pos.trans_le (hv_pos x hx)
      have hx_norm_sq : ‖x - q‖ ^ 2 = ⟪v, x - q⟫_ℝ ^ 2 + ⟪vPerp, x - q⟫_ℝ ^ 2 := by
        calc ‖x - q‖ ^ 2
            = ‖⟪v, x - q⟫_ℝ • v + ⟪vPerp, x - q⟫_ℝ • EuclideanGeometry.rot90 v‖ ^ 2 := by
              conv_lhs => rw [hx_exp]
          _ = ⟪v, x - q⟫_ℝ ^ 2 + ⟪vPerp, x - q⟫_ℝ ^ 2 :=
              orthonormal_rot90_norm_sq hv_norm _ _
      have hden_pos : 0 < √(1 + (⟪vPerp, x - q⟫_ℝ / ⟪v, x - q⟫_ℝ) ^ 2) :=
        Real.sqrt_pos.mpr (by positivity)
      have hnorm_eq : ‖x - q‖ =
          ⟪v, x - q⟫_ℝ * √(1 + (⟪vPerp, x - q⟫_ℝ / ⟪v, x - q⟫_ℝ) ^ 2) := by
        have hsq : ‖x - q‖ ^ 2 =
            (⟪v, x - q⟫_ℝ * √(1 + (⟪vPerp, x - q⟫_ℝ / ⟪v, x - q⟫_ℝ) ^ 2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity), hx_norm_sq]
          field_simp [hvx_pos.ne']
        nlinarith [norm_nonneg (x - q), mul_nonneg hvx_pos.le hden_pos.le]
      have hcos_α : ‖x - q‖ * Real.cos (α x) = ⟪v, x - q⟫_ℝ := by
        rw [hnorm_eq, show α x = Real.arctan (⟪vPerp, x - q⟫_ℝ / ⟪v, x - q⟫_ℝ) from rfl,
          Real.cos_arctan]
        field_simp [hden_pos.ne']
      have hsin_α : ‖x - q‖ * Real.sin (α x) = ⟪vPerp, x - q⟫_ℝ := by
        rw [hnorm_eq, show α x = Real.arctan (⟪vPerp, x - q⟫_ℝ / ⟪v, x - q⟫_ℝ) from rfl,
          Real.sin_arctan]
        field_simp [hden_pos.ne']
      have hdot : ⟪n, x - q⟫_ℝ =
          Real.cos θ * ⟪v, x - q⟫_ℝ + Real.sin θ * ⟪vPerp, x - q⟫_ℝ := by
        calc ⟪n, x - q⟫_ℝ
            = ⟪Real.cos θ • v + Real.sin θ • EuclideanGeometry.rot90 v,
                ⟪v, x - q⟫_ℝ • v + ⟪vPerp, x - q⟫_ℝ • EuclideanGeometry.rot90 v⟫_ℝ := by
              rw [hn_exp, ← hcosθ, ← hsinθ]
              conv_lhs => rw [hx_exp]
          _ = Real.cos θ * ⟪v, x - q⟫_ℝ + Real.sin θ * ⟪vPerp, x - q⟫_ℝ :=
              orthonormal_rot90_inner hv_norm _ _ _ _
      rw [hdot, Real.cos_sub, ← hcos_α, ← hsin_α]; ring
    have hθ_range : αmax - Real.pi / 2 ≤ θ ∧ θ ≤ αmin + Real.pi / 2 := by
      have hall : ∀ x ∈ C, |θ - α x| ≤ Real.pi / 2 := fun x hx ↦ by
        have hnorm_pos : 0 < ‖x - q‖ := by
          have hvx := hc'_pos.trans_le (hv_pos x hx)
          exact norm_pos_iff.mpr fun h0 ↦ by rw [h0, inner_zero_right] at hvx; linarith
        have hcos_nn : 0 ≤ Real.cos (θ - α x) := by
          have := hn_nonneg x hx
          rw [hinner_eq x hx] at this
          exact nonneg_of_mul_nonneg_right this hnorm_pos
        have hlo : -(3 * Real.pi / 2) < θ - α x := by
          linarith [Real.arctan_lt_pi_div_two (⟪vPerp, x - q⟫_ℝ / ⟪v, x - q⟫_ℝ)]
        have hhi : θ - α x < 3 * Real.pi / 2 := by
          linarith [Real.neg_pi_div_two_lt_arctan (⟪vPerp, x - q⟫_ℝ / ⟪v, x - q⟫_ℝ)]
        exact abs_le_pi_div_two_of_cos_nonneg hlo hhi hcos_nn
      refine ⟨?_, ?_⟩
      · have hle : αmax ≤ θ + Real.pi / 2 := csSup_le hα_ne fun y ⟨x, hx, hy⟩ ↦ by
          rw [← hy]; linarith [(abs_le.mp (hall x hx)).1]
        linarith
      · have hge : θ - Real.pi / 2 ≤ αmin := le_csInf hα_ne fun y ⟨x, hx, hy⟩ ↦ by
          rw [← hy]; linarith [(abs_le.mp (hall x hx)).2]
        linarith
    have hθ_eq : θ = αmax - Real.pi / 2 ∨ θ = αmin + Real.pi / 2 := by
      by_contra hneither
      push Not at hneither
      have hgt1 : αmax - Real.pi / 2 < θ := lt_of_le_of_ne hθ_range.1 hneither.1.symm
      have hlt2 : θ < αmin + Real.pi / 2 := lt_of_le_of_ne hθ_range.2 hneither.2
      let δ : ℝ := min (θ - (αmax - Real.pi / 2)) ((αmin + Real.pi / 2) - θ)
      have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hgt1) (sub_pos.mpr hlt2)
      have hδ_le : δ ≤ Real.pi / 2 := by
        have hα_le : αmin ≤ αmax := by
          obtain ⟨x₀, hx₀⟩ := hC_ne
          exact (csInf_le hα_bdd.1 ⟨x₀, hx₀, rfl⟩).trans (le_csSup hα_bdd.2 ⟨x₀, hx₀, rfl⟩)
        linarith [min_le_left (θ - (αmax - Real.pi / 2)) ((αmin + Real.pi / 2) - θ),
          min_le_right (θ - (αmax - Real.pi / 2)) ((αmin + Real.pi / 2) - θ)]
      have hsinδ_pos : 0 < Real.sin δ :=
        Real.sin_pos_of_pos_of_lt_pi hδ_pos (by linarith [Real.pi_pos])
      obtain ⟨x, hx, hlt_eps⟩ := hn_tight (c / ‖w‖ * Real.sin δ) (mul_pos hc'_pos hsinδ_pos)
      have hnorm_ge : c / ‖w‖ ≤ ‖x - q‖ := by
        have h1 : ⟪v, x - q⟫_ℝ ≤ ‖v‖ * ‖x - q‖ := real_inner_le_norm _ _
        rw [hv_norm, one_mul] at h1
        exact (hv_pos x hx).trans h1
      have hαx_ge : αmin ≤ α x := csInf_le hα_bdd.1 ⟨x, hx, rfl⟩
      have hαx_le : α x ≤ αmax := le_csSup hα_bdd.2 ⟨x, hx, rfl⟩
      have habs_le : |θ - α x| ≤ Real.pi / 2 - δ := by
        rw [abs_le]
        exact ⟨by linarith [min_le_left (θ - (αmax - Real.pi / 2)) ((αmin + Real.pi / 2) - θ)],
               by linarith [min_le_right (θ - (αmax - Real.pi / 2)) ((αmin + Real.pi / 2) - θ)]⟩
      have hcos_ge : Real.sin δ ≤ Real.cos (θ - α x) := by
        rw [← Real.cos_pi_div_two_sub, ← Real.cos_abs (θ - α x)]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨abs_nonneg _, by linarith⟩
          ⟨sub_nonneg.mpr hδ_le, by linarith [Real.pi_pos]⟩
          habs_le
      have hinner_ge : c / ‖w‖ * Real.sin δ ≤ ⟪n, x - q⟫_ℝ := by
        rw [hinner_eq x hx]
        exact mul_le_mul hnorm_ge hcos_ge hsinδ_pos.le (norm_nonneg _)
      linarith
    rw [hL_θ]
    rcases hθ_eq with h | h <;> simp [h]
  have hpair : ({lineOf (αmax - Real.pi / 2), lineOf (αmin + Real.pi / 2)} :
      Set (Set (EuclideanSpace ℝ (Fin 2)))).Finite := Set.toFinite _
  have hcard : ({lineOf (αmax - Real.pi / 2), lineOf (αmin + Real.pi / 2)} :
      Set (Set (EuclideanSpace ℝ (Fin 2)))).ncard ≤ 2 :=
    (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])
  exact ⟨hpair.subset hsub_two, (Set.ncard_le_ncard hsub_two hpair).trans hcard⟩

/-- Finiteness of supporting lines of a nonempty closed convex set `C ⊂ ℝ²` through `q ∉ C`. -/
theorem supportingLines_finite {C : Set (EuclideanSpace ℝ (Fin 2))}
    {q : EuclideanSpace ℝ (Fin 2)} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hq : q ∉ C) :
    {L | IsSupportingLineThrough C q L}.Finite :=
  (supportingLines_finite_and_ncard_le_two hC_ne hC_closed hC_conv hq).1

/-- Auxiliary Lemma (`lem:aux-lemma`): for a nonempty closed convex set `C ⊂ ℝ²` and `q ∉ C`,
at most two supporting lines of `C` pass through `q`. -/
theorem supportingLines_ncard_le_two {C : Set (EuclideanSpace ℝ (Fin 2))}
    {q : EuclideanSpace ℝ (Fin 2)} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hq : q ∉ C) :
    {L | IsSupportingLineThrough C q L}.ncard ≤ 2 :=
  (supportingLines_finite_and_ncard_le_two hC_ne hC_closed hC_conv hq).2

end Papers.arxiv_2609_10179
