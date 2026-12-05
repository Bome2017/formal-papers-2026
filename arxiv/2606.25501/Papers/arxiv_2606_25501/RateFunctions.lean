module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "An RDT based approach to
   large deviations of Wishart and Wigner matrices spectral edges", arXiv:2606.25501,
   https://arxiv.org/abs/2606.25501v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrix.GaussianNormLaplace
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# RDT Spectral-Edge Variational Rate Functions and Attainment

Under standard Lean axioms, this module defines the Random Duality Theory (RDT) scalar
variational objectives (`phiWishartMax`, `phiWishartMin`, `phiWignerMax`), their minimax
candidates (`hatC3WishartMax`, `hatC3WishartMin`, `hatC3WignerMax`), and the resulting rate
functions (`zetaWishartMax`, `zetaWishartMin`, `zetaWignerMax`) for the Wishart maximal,
Wishart minimal, and Wigner maximal spectral edges. It establishes their derivatives with
respect to `c3`, global `IsMinOn` attainment on `Set.Ici 0`, exact closed-form expressions,
positivity on exterior spectral regimes, and the unboundedness to `-∞` of `phiWishartMin` when
`u ≤ 0`.

## Main declarations

* Wishart upper edge: `Papers.arxiv_2606_25501.phiWishartMax`,
  `Papers.arxiv_2606_25501.zetaWishartMax`, `Papers.arxiv_2606_25501.hatC3WishartMax`,
  `Papers.arxiv_2606_25501.hasDerivAt_phiWishartMax`,
  `Papers.arxiv_2606_25501.isMinOn_phiWishartMax`,
  `Papers.arxiv_2606_25501.isMinOn_phiWishartMax_zero`,
  `Papers.arxiv_2606_25501.zetaWishartMax_eq_closed`,
  `Papers.arxiv_2606_25501.zetaWishartMax_pos_of_gt`.
* Wishart lower edge: `Papers.arxiv_2606_25501.phiWishartMin`,
  `Papers.arxiv_2606_25501.zetaWishartMin`, `Papers.arxiv_2606_25501.hatC3WishartMin`,
  `Papers.arxiv_2606_25501.hasDerivAt_phiWishartMin`,
  `Papers.arxiv_2606_25501.isMinOn_phiWishartMin`,
  `Papers.arxiv_2606_25501.isMinOn_phiWishartMin_zero`,
  `Papers.arxiv_2606_25501.zetaWishartMin_eq_closed`,
  `Papers.arxiv_2606_25501.zetaWishartMin_pos_of_lt`,
  `Papers.arxiv_2606_25501.tendsto_phiWishartMin_atBot_of_nonpos`,
  `Papers.arxiv_2606_25501.not_bddBelow_phiWishartMin_of_nonpos`.
* Wigner upper edge: `Papers.arxiv_2606_25501.phiWignerMax`,
  `Papers.arxiv_2606_25501.zetaWignerMax`, `Papers.arxiv_2606_25501.hatC3WignerMax`,
  `Papers.arxiv_2606_25501.hasDerivAt_phiWignerMax`,
  `Papers.arxiv_2606_25501.isMinOn_phiWignerMax`,
  `Papers.arxiv_2606_25501.isMinOn_phiWignerMax_zero`,
  `Papers.arxiv_2606_25501.zetaWignerMax_eq_closed`,
  `Papers.arxiv_2606_25501.zetaWignerMax_pos_of_gt`.

## Source correspondence

* Stojnic, M. (2026), *An RDT based approach to large deviations of Wishart and Wigner matrices
  spectral edges*, `arXiv:2606.25501`:
  - Theorem 1 (`\label{thm:thm1}`, `(eq:thm1eq1)`, `(eq:thm1eq2)`):
    `phiWishartMax`, `zetaWishartMax`, `hatC3WishartMax`, `isMinOn_phiWishartMax`,
    `zetaWishartMax_eq_closed`.
  - Theorem 4 (`\label{thm:thm2}`, `(eq:minthm1eq1)`, `(eq:minthm1eq2)`):
    `phiWishartMin`, `zetaWishartMin`, `hatC3WishartMin`, `isMinOn_phiWishartMin`,
    `zetaWishartMin_eq_closed`.
  - Theorem 7 (`\label{thm:wigthm1}`, `(eq:wigthm1eq1)`, `(eq:wigthm1eq2)`):
    `phiWignerMax`, `zetaWignerMax`, `hatC3WignerMax`, `isMinOn_phiWignerMax`,
    `zetaWignerMax_eq_closed`.

## Formalization Notes

* Theorem 4 (`\label{thm:thm2}`, `(eq:minthm1eq2)`) states `u ≤ E ξ^-_sph` without restricting
  `u > 0`; when `1 < α` and `u ≤ 0`, `phiWishartMin α u c3 → -∞` as `c3 → +∞`, so the infimum
  over `c3 ≥ 0` is `-∞` (`tendsto_phiWishartMin_atBot_of_nonpos`,
  `not_bddBelow_phiWishartMin_of_nonpos`).
-/

public section

noncomputable section

open Filter ProbabilityTheory Real Set

namespace Papers.arxiv_2606_25501

/-! ### 1. Envelope helpers for `phiPos` and `phiNeg` -/

section EnvelopeHelpers

private lemma hatGammaPos_pos_of_pos {α : ℝ} (hα : 0 < α) (c : ℝ) : 0 < hatGammaPos c α := by
  rw [hatGammaPos_def]
  have hlt : |c| < √(c ^ 2 + 4 * α) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg c) (by linarith)
  linarith [neg_abs_le c]

private lemma phiPos_hatGammaPos_eq {α : ℝ} (hα : 0 < α) (c : ℝ) :
    phiPos c α (hatGammaPos c α) =
      hatGammaPos c α * c + α * Real.log (2 * hatGammaPos c α) - (α / 2) * Real.log α := by
  let γ := hatGammaPos c α
  have hγ : 0 < γ := hatGammaPos_pos_of_pos hα c
  have hquad := hatGammaPos_quadratic c hα
  have harg : 1 - c / (2 * γ) = α / (2 * γ) ^ 2 := by
    have hα_eq : α = 2 * γ * (2 * γ - c) := by linarith
    rw [hα_eq]; field_simp [hγ.ne']
  rw [phiPos_def]
  change γ * c - (α / 2) * Real.log (1 - c / (2 * γ)) =
    γ * c + α * Real.log (2 * γ) - (α / 2) * Real.log α
  rw [harg, Real.log_div hα.ne' (sq_pos_of_pos (by positivity)).ne', Real.log_pow]
  push_cast; ring

private lemma hasDerivAt_sqrt_sq_add {α : ℝ} (hα : 0 < α) (c : ℝ) :
    HasDerivAt (fun x : ℝ ↦ √(x ^ 2 + 4 * α)) (c / √(c ^ 2 + 4 * α)) c := by
  have hD_pos : 0 < c ^ 2 + 4 * α := by positivity
  have hD : HasDerivAt (fun x : ℝ ↦ x ^ 2 + 4 * α) (2 * c) c := by
    simpa using ((hasDerivAt_pow 2 c).add_const (4 * α))
  refine (hD.sqrt hD_pos.ne').congr_deriv ?_; field_simp [(Real.sqrt_pos.mpr hD_pos).ne']

private lemma hasDerivAt_phiPos_hatGammaPos {α : ℝ} (hα : 0 < α) (c : ℝ) :
    HasDerivAt (fun x : ℝ ↦ phiPos x α (hatGammaPos x α)) (2 * hatGammaPos c α) c := by
  rw [show (fun x : ℝ ↦ phiPos x α (hatGammaPos x α)) =
      fun x : ℝ ↦ hatGammaPos x α * x + α * Real.log (2 * hatGammaPos x α) -
        (α / 2) * Real.log α from funext (phiPos_hatGammaPos_eq hα)]
  have hγ_deriv : HasDerivAt (fun x : ℝ ↦ hatGammaPos x α)
      ((1 + c / √(c ^ 2 + 4 * α)) / 4) c := by
    rw [show (fun x : ℝ ↦ hatGammaPos x α) = fun x : ℝ ↦ (x + √(x ^ 2 + 4 * α)) / 4 from
      funext fun x ↦ hatGammaPos_def x α]
    exact ((hasDerivAt_id' c).add (hasDerivAt_sqrt_sq_add hα c)).div_const 4
  have hγ_pos : 0 < hatGammaPos c α := hatGammaPos_pos_of_pos hα c
  have hlog := ((hγ_deriv.const_mul 2).log (by positivity)).const_mul α
  refine (((hγ_deriv.mul (hasDerivAt_id' c)).add hlog).sub_const
    ((α / 2) * Real.log α)).congr_deriv ?_
  set s := √(c ^ 2 + 4 * α)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = c ^ 2 + 4 * α := Real.sq_sqrt (by positivity)
  have hγ_eq : hatGammaPos c α = (c + s) / 4 := hatGammaPos_def c α
  have hcs_pos : 0 < c + s := by linarith [hγ_eq ▸ hγ_pos]
  change (1 + c / s) / 4 * c + hatGammaPos c α * 1 +
      α * (2 * ((1 + c / s) / 4) / (2 * hatGammaPos c α)) = 2 * hatGammaPos c α
  rw [hγ_eq]
  calc (1 + c / s) / 4 * c + (c + s) / 4 * 1 + α * (2 * ((1 + c / s) / 4) / (2 * ((c + s) / 4)))
      = (c * s + (c ^ 2 + 4 * α)) / (4 * s) + (c + s) / 4 := by
        field_simp [hs_pos.ne', hcs_pos.ne']; ring
    _ = (c * s + s ^ 2) / (4 * s) + (c + s) / 4 := by rw [hs_sq]
    _ = 2 * ((c + s) / 4) := by field_simp [hs_pos.ne']; ring

private lemma phiNeg_hatGammaNeg_eq {α : ℝ} (hα : 0 < α) (c : ℝ) :
    phiNeg c α (hatGammaNeg c α) =
      -(hatGammaNeg c α * c) + α * Real.log (2 * hatGammaNeg c α) - (α / 2) * Real.log α := by
  let γ := hatGammaNeg c α
  have hγ : 0 < γ := hatGammaNeg_pos c hα
  have hquad := hatGammaNeg_quadratic c hα
  have harg : 1 + c / (2 * γ) = α / (2 * γ) ^ 2 := by
    have hα_eq : α = 2 * γ * (2 * γ + c) := by linarith
    rw [hα_eq]; field_simp [hγ.ne']
  rw [phiNeg_def]
  change -γ * c - (α / 2) * Real.log (1 + c / (2 * γ)) =
    -(γ * c) + α * Real.log (2 * γ) - (α / 2) * Real.log α
  rw [harg, Real.log_div hα.ne' (sq_pos_of_pos (by positivity)).ne', Real.log_pow]
  push_cast; ring

private lemma hasDerivAt_phiNeg_hatGammaNeg {α : ℝ} (hα : 0 < α) (c : ℝ) :
    HasDerivAt (fun x : ℝ ↦ phiNeg x α (hatGammaNeg x α)) (-2 * hatGammaNeg c α) c := by
  rw [show (fun x : ℝ ↦ phiNeg x α (hatGammaNeg x α)) =
      fun x : ℝ ↦ -(hatGammaNeg x α * x) + α * Real.log (2 * hatGammaNeg x α) -
        (α / 2) * Real.log α from funext (phiNeg_hatGammaNeg_eq hα)]
  have hγ_deriv : HasDerivAt (fun x : ℝ ↦ hatGammaNeg x α)
      ((-1 + c / √(c ^ 2 + 4 * α)) / 4) c := by
    rw [show (fun x : ℝ ↦ hatGammaNeg x α) = fun x : ℝ ↦ (-x + √(x ^ 2 + 4 * α)) / 4 from
      funext fun x ↦ hatGammaNeg_def x α]
    exact ((hasDerivAt_id' c).neg.add (hasDerivAt_sqrt_sq_add hα c)).div_const 4
  have hγ_pos : 0 < hatGammaNeg c α := hatGammaNeg_pos c hα
  have hlog := ((hγ_deriv.const_mul 2).log (by positivity)).const_mul α
  refine ((((hγ_deriv.mul (hasDerivAt_id' c)).neg).add hlog).sub_const
    ((α / 2) * Real.log α)).congr_deriv ?_
  set s := √(c ^ 2 + 4 * α)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = c ^ 2 + 4 * α := Real.sq_sqrt (by positivity)
  have hγ_eq : hatGammaNeg c α = (-c + s) / 4 := hatGammaNeg_def c α
  have hcs_pos : 0 < -c + s := by linarith [hγ_eq ▸ hγ_pos]
  change -((-1 + c / s) / 4 * c + hatGammaNeg c α * 1) +
      α * (2 * ((-1 + c / s) / 4) / (2 * hatGammaNeg c α)) = -2 * hatGammaNeg c α
  rw [hγ_eq]
  calc -((-1 + c / s) / 4 * c + (-c + s) / 4 * 1) +
        α * (2 * ((-1 + c / s) / 4) / (2 * ((-c + s) / 4)))
      = (c * s - (c ^ 2 + 4 * α)) / (4 * s) - (-c + s) / 4 := by
        field_simp [hs_pos.ne', hcs_pos.ne']; ring
    _ = (c * s - s ^ 2) / (4 * s) - (-c + s) / 4 := by rw [hs_sq]
    _ = -2 * ((-c + s) / 4) := by field_simp [hs_pos.ne']; ring

private lemma isMinOn_Ici_zero_of_deriv_nonneg {f f' : ℝ → ℝ}
    (hf : ∀ c : ℝ, HasDerivAt f (f' c) c) (hnn : ∀ c ∈ Set.Ioi (0 : ℝ), 0 ≤ f' c) :
    IsMinOn f (Set.Ici 0) 0 := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x _ ↦ (hf x).continuousAt.continuousWithinAt) (fun x _ ↦ (hf x).hasDerivWithinAt)
      (fun x hx ↦ hnn x (by simpa only [interior_Ici] using hx))
  exact fun _ hc ↦ hmono le_rfl hc hc

private lemma isMinOn_Ici_of_deriv_sign {f f' : ℝ → ℝ} {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hf : ∀ c : ℝ, HasDerivAt f (f' c) c)
    (hnp : ∀ c ∈ Set.Ioo 0 c₀, f' c ≤ 0) (hnn : ∀ c ∈ Set.Ioi c₀, 0 ≤ f' c) :
    IsMinOn f (Set.Ici 0) c₀ := by
  rcases hc₀.eq_or_lt with rfl | _
  · exact isMinOn_Ici_zero_of_deriv_nonneg hf hnn
  · have hanti : AntitoneOn f (Set.Icc 0 c₀) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 c₀)
        (fun x _ ↦ (hf x).continuousAt.continuousWithinAt) (fun x _ ↦ (hf x).hasDerivWithinAt)
        (fun x hx ↦ hnp x (by simpa only [interior_Icc] using hx))
    have hmono : MonotoneOn f (Set.Ici c₀) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici c₀)
        (fun x _ ↦ (hf x).continuousAt.continuousWithinAt) (fun x _ ↦ (hf x).hasDerivWithinAt)
        (fun x hx ↦ hnn x (by simpa only [interior_Ici] using hx))
    intro c hc
    rcases le_total c c₀ with hle | hge
    · exact hanti ⟨hc, hle⟩ ⟨hc₀, le_rfl⟩ hle
    · exact hmono le_rfl hge hge

private lemma neg_pos_of_deriv_neg {f f' : ℝ → ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀) (hf0 : f 0 = 0)
    (hf : ∀ c : ℝ, HasDerivAt f (f' c) c) (hneg : ∀ c ∈ Set.Ioo 0 c₀, f' c < 0) :
    0 < -f c₀ := by
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hc₀
    (fun x _ ↦ (hf x).continuousAt.continuousWithinAt) (fun x _ ↦ hf x)
  rw [hf0, sub_zero, sub_zero, eq_div_iff hc₀.ne'] at hslope
  linarith [hslope ▸ mul_neg_of_neg_of_pos (hneg c hc) hc₀]

end EnvelopeHelpers

/-! ### 2. Wishart upper spectral edge rate function -/

section WishartMax

/-- Wishart upper spectral edge RDT variational objective in `c3`:
`-(c3 ^ 2 / 2) + phiPos c3 α (hatGammaPos c3 α) + phiPos c3 1 (hatGammaPos c3 1) - c3 * u`. -/
@[expose] def phiWishartMax (α u c3 : ℝ) : ℝ :=
  -(c3 ^ 2 / 2) + phiPos c3 α (hatGammaPos c3 α) + phiPos c3 1 (hatGammaPos c3 1) - c3 * u

/-- Definitional unfolding of `phiWishartMax`. -/
theorem phiWishartMax_def (α u c3 : ℝ) :
    phiWishartMax α u c3 =
      -(c3 ^ 2 / 2) + phiPos c3 α (hatGammaPos c3 α) + phiPos c3 1 (hatGammaPos c3 1) -
        c3 * u := rfl

/-- At `c3 = 0`, `phiWishartMax α u 0 = 0`. -/
@[simp]
theorem phiWishartMax_zero (α u : ℝ) : phiWishartMax α u 0 = 0 := by simp [phiWishartMax_def]

/-- Wishart upper spectral edge RDT rate function `-(inf_{c3 ≥ 0} phiWishartMax α u c3)`. -/
@[expose] def zetaWishartMax (α u : ℝ) : ℝ := -(sInf (phiWishartMax α u '' Set.Ici 0))

/-- Definitional unfolding of `zetaWishartMax`. -/
theorem zetaWishartMax_def (α u : ℝ) :
    zetaWishartMax α u = -(sInf (phiWishartMax α u '' Set.Ici 0)) := rfl

/-- Optimal `c3` parameter for the Wishart upper spectral edge variational problem on
`u ≥ √α + 1`. -/
@[expose] def hatC3WishartMax (α u : ℝ) : ℝ :=
  √((u ^ 2 - (√α + 1) ^ 2) * (u ^ 2 - (√α - 1) ^ 2)) / u

/-- Definitional unfolding of `hatC3WishartMax`. -/
theorem hatC3WishartMax_def (α u : ℝ) :
    hatC3WishartMax α u = √((u ^ 2 - (√α + 1) ^ 2) * (u ^ 2 - (√α - 1) ^ 2)) / u := rfl

/-- `hatC3WishartMax α u` is nonnegative whenever `0 ≤ u`. -/
theorem hatC3WishartMax_nonneg {α u : ℝ} (hu : 0 ≤ u) : 0 ≤ hatC3WishartMax α u := by
  rw [hatC3WishartMax_def]; exact div_nonneg (Real.sqrt_nonneg _) hu

/-- `hatC3WishartMax α u` is strictly positive whenever `√α + 1 < u`. -/
theorem hatC3WishartMax_pos {α u : ℝ} (hu : √α + 1 < u) : 0 < hatC3WishartMax α u := by
  rw [hatC3WishartMax_def]
  have hu_pos : 0 < u := by linarith [Real.sqrt_nonneg α]
  have h1 : 0 < u ^ 2 - (√α + 1) ^ 2 := by nlinarith [Real.sqrt_nonneg α]
  have h2 : (√α - 1) ^ 2 ≤ (√α + 1) ^ 2 := by nlinarith [Real.sqrt_nonneg α]
  exact div_pos (Real.sqrt_pos.mpr (mul_pos h1 (by linarith))) hu_pos

/-- At the spectral edge `u = √α + 1`, `hatC3WishartMax α (√α + 1) = 0`. -/
theorem hatC3WishartMax_eq_zero (α : ℝ) : hatC3WishartMax α (√α + 1) = 0 := by
  simp [hatC3WishartMax_def]

/-- Exact derivative of `phiWishartMax α u` with respect to `c3` for all `0 < α`. -/
theorem hasDerivAt_phiWishartMax {α : ℝ} (hα : 0 < α) (u c3 : ℝ) :
    HasDerivAt (phiWishartMax α u) ((√(c3 ^ 2 + 4 * α) + √(c3 ^ 2 + 4)) / 2 - u) c3 := by
  rw [show phiWishartMax α u = fun x : ℝ ↦
      -(x ^ 2 / 2) + phiPos x α (hatGammaPos x α) + phiPos x 1 (hatGammaPos x 1) - x * u from
    funext (phiWishartMax_def α u)]
  have hsq : HasDerivAt (fun x : ℝ ↦ -(x ^ 2 / 2)) (-c3) c3 :=
    (((hasDerivAt_pow 2 c3).div_const 2).neg).congr_deriv (by ring)
  have hlin : HasDerivAt (fun x : ℝ ↦ x * u) u c3 := by
    simpa only [one_mul] using (hasDerivAt_id' c3).mul_const u
  refine (((hsq.add (hasDerivAt_phiPos_hatGammaPos hα c3)).add
    (hasDerivAt_phiPos_hatGammaPos one_pos c3)).sub hlin).congr_deriv ?_
  rw [hatGammaPos_def c3 α, hatGammaPos_def c3 1, mul_one]; ring

private lemma wishartMax_S_sq {α u : ℝ} (hα : 0 < α) (hu : √α + 1 ≤ u) :
    let S := √((u ^ 2 - (√α + 1) ^ 2) * (u ^ 2 - (√α - 1) ^ 2))
    S ^ 2 + 4 * α * u ^ 2 = (u ^ 2 + α - 1) ^ 2 ∧
      S ^ 2 + 4 * u ^ 2 = (u ^ 2 - α + 1) ^ 2 ∧ 0 < u ^ 2 + α - 1 ∧ 0 < u ^ 2 - α + 1 := by
  have hα_sqrt : 0 ≤ √α := Real.sqrt_nonneg α
  have h1 : 0 ≤ u ^ 2 - (√α + 1) ^ 2 := by nlinarith
  have h2 : (√α - 1) ^ 2 ≤ (√α + 1) ^ 2 := by nlinarith
  have hprod : 0 ≤ (u ^ 2 - (√α + 1) ^ 2) * (u ^ 2 - (√α - 1) ^ 2) := mul_nonneg h1 (by linarith)
  have hsqα : √α ^ 2 = α := Real.sq_sqrt hα.le
  have hp1 : (√α + 1) ^ 2 = α + 1 + 2 * √α := by linear_combination hsqα
  have hp2 : (√α - 1) ^ 2 = α + 1 - 2 * √α := by linear_combination hsqα
  refine ⟨?_, ?_, by nlinarith [hsqα], by nlinarith [hsqα]⟩
  · rw [Real.sq_sqrt hprod, hp1, hp2]; linear_combination -4 * hsqα
  · rw [Real.sq_sqrt hprod, hp1, hp2]; linear_combination -4 * hsqα

private lemma wishartMax_sqrt_at_hatC3 {α u : ℝ} (hα : 0 < α) (hu : √α + 1 ≤ u) :
    let c₀ := hatC3WishartMax α u
    √(c₀ ^ 2 + 4 * α) = (u ^ 2 + α - 1) / u ∧ √(c₀ ^ 2 + 4) = (u ^ 2 - α + 1) / u := by
  have hu_pos : 0 < u := by linarith [Real.sqrt_nonneg α]
  obtain ⟨hSα, hS1, hposα, hpos1⟩ := wishartMax_S_sq hα hu
  rw [hatC3WishartMax_def]
  set S := √((u ^ 2 - (√α + 1) ^ 2) * (u ^ 2 - (√α - 1) ^ 2))
  have hcα : (S / u) ^ 2 + 4 * α = ((u ^ 2 + α - 1) / u) ^ 2 := by
    field_simp [hu_pos.ne']; linarith [hSα]
  have hc1 : (S / u) ^ 2 + 4 = ((u ^ 2 - α + 1) / u) ^ 2 := by
    field_simp [hu_pos.ne']; linarith [hS1]
  exact ⟨by rw [hcα, Real.sqrt_sq (div_nonneg hposα.le hu_pos.le)],
    by rw [hc1, Real.sqrt_sq (div_nonneg hpos1.le hu_pos.le)]⟩

/-- Global minimum attainment for `phiWishartMax α u` on `Set.Ici 0` when `√α + 1 ≤ u`. -/
theorem isMinOn_phiWishartMax {α u : ℝ} (hα : 0 < α) (hu : √α + 1 ≤ u) :
    IsMinOn (phiWishartMax α u) (Set.Ici 0) (hatC3WishartMax α u) := by
  have hu_pos : 0 < u := by linarith [Real.sqrt_nonneg α]
  let c₀ := hatC3WishartMax α u
  have hc₀_nn : 0 ≤ c₀ := hatC3WishartMax_nonneg hu_pos.le
  obtain ⟨hsα, hs1⟩ := wishartMax_sqrt_at_hatC3 hα hu
  have hzero : (√(c₀ ^ 2 + 4 * α) + √(c₀ ^ 2 + 4)) / 2 - u = 0 := by
    rw [hsα, hs1]; field_simp [hu_pos.ne']; ring
  refine isMinOn_Ici_of_deriv_sign hc₀_nn (hasDerivAt_phiWishartMax hα u) ?_ ?_
  · intro c hc
    have hsq : c ^ 2 ≤ c₀ ^ 2 := by nlinarith [hc.1, hc.2]
    linarith [Real.sqrt_le_sqrt (by linarith : c ^ 2 + 4 * α ≤ c₀ ^ 2 + 4 * α),
      Real.sqrt_le_sqrt (by linarith : c ^ 2 + 4 ≤ c₀ ^ 2 + 4)]
  · intro c hc
    have hsq : c₀ ^ 2 ≤ c ^ 2 := by nlinarith [hc₀_nn, le_of_lt hc]
    linarith [Real.sqrt_le_sqrt (by linarith : c₀ ^ 2 + 4 * α ≤ c ^ 2 + 4 * α),
      Real.sqrt_le_sqrt (by linarith : c₀ ^ 2 + 4 ≤ c ^ 2 + 4)]

/-- Global minimum attainment at `0` for `phiWishartMax α u` on `Set.Ici 0` when `u ≤ √α + 1`. -/
theorem isMinOn_phiWishartMax_zero {α u : ℝ} (hα : 0 < α) (hu : u ≤ √α + 1) :
    IsMinOn (phiWishartMax α u) (Set.Ici 0) 0 := by
  refine isMinOn_Ici_zero_of_deriv_nonneg (hasDerivAt_phiWishartMax hα u) fun c _ ↦ ?_
  have h4α : √(4 * α) ≤ √(c ^ 2 + 4 * α) := Real.sqrt_le_sqrt (by linarith [sq_nonneg c])
  have h4 : √4 ≤ √(c ^ 2 + 4) := Real.sqrt_le_sqrt (by linarith [sq_nonneg c])
  have h1 : √(4 * α) = 2 * √α := by
    rw [show (4 : ℝ) * α = 2 ^ 2 * α by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have h2 : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith

/-- `phiWishartMax α u '' Set.Ici 0` is bounded below for all `0 < α` and `u : ℝ`. -/
theorem bddBelow_phiWishartMax {α : ℝ} (hα : 0 < α) (u : ℝ) :
    BddBelow (phiWishartMax α u '' Set.Ici 0) := by
  rcases le_total u (√α + 1) with hu | hu
  · exact ⟨_, by rintro _ ⟨c, hc, rfl⟩; exact isMinOn_phiWishartMax_zero hα hu hc⟩
  · exact ⟨_, by rintro _ ⟨c, hc, rfl⟩; exact isMinOn_phiWishartMax hα hu hc⟩

/-- Characterization of `zetaWishartMax α u` as `-phiWishartMax α u (hatC3WishartMax α u)` for
`√α + 1 ≤ u`. -/
theorem zetaWishartMax_eq_neg_phiWishartMax {α u : ℝ} (hα : 0 < α) (hu : √α + 1 ≤ u) :
    zetaWishartMax α u = -phiWishartMax α u (hatC3WishartMax α u) := by
  have hu_pos : 0 < u := by linarith [Real.sqrt_nonneg α]
  have hleast : IsLeast (phiWishartMax α u '' Set.Ici 0)
      (phiWishartMax α u (hatC3WishartMax α u)) :=
    ⟨⟨hatC3WishartMax α u, hatC3WishartMax_nonneg hu_pos.le, rfl⟩,
      fun _ ⟨c, hc, e⟩ ↦ e ▸ isMinOn_phiWishartMax hα hu hc⟩
  rw [zetaWishartMax_def, hleast.csInf_eq]

/-- Inside the spectral edge (`u ≤ √α + 1`), `zetaWishartMax α u = 0`. -/
theorem zetaWishartMax_eq_zero_of_le {α u : ℝ} (hα : 0 < α) (hu : u ≤ √α + 1) :
    zetaWishartMax α u = 0 := by
  have hleast : IsLeast (phiWishartMax α u '' Set.Ici 0) (phiWishartMax α u 0) :=
    ⟨⟨0, le_rfl, rfl⟩, fun _ ⟨c, hc, e⟩ ↦ e ▸ isMinOn_phiWishartMax_zero hα hu hc⟩
  rw [zetaWishartMax_def, hleast.csInf_eq, phiWishartMax_zero, neg_zero]

/-- `zetaWishartMax α u` is always nonnegative for `0 < α`. -/
theorem zetaWishartMax_nonneg {α : ℝ} (hα : 0 < α) (u : ℝ) : 0 ≤ zetaWishartMax α u := by
  rw [zetaWishartMax_def]
  linarith [csInf_le (bddBelow_phiWishartMax hα u) ⟨0, le_rfl, rfl⟩, phiWishartMax_zero α u]

/-- Closed-form identity for `zetaWishartMax α u` in the exterior regime `√α + 1 ≤ u`. -/
theorem zetaWishartMax_eq_closed {α u : ℝ} (hα : 0 < α) (hu : √α + 1 ≤ u) :
    let S := √((u ^ 2 - (√α + 1) ^ 2) * (u ^ 2 - (√α - 1) ^ 2))
    zetaWishartMax α u =
      S / 2 - α * Real.log ((u ^ 2 + α - 1 + S) / (2 * √α * u)) -
        Real.log ((u ^ 2 - α + 1 + S) / (2 * u)) := by
  intro S
  have hu_pos : 0 < u := by linarith [Real.sqrt_nonneg α]
  have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
  have hsqrtα_pos : 0 < √α := Real.sqrt_pos.mpr hα
  obtain ⟨_, _, hposα, _⟩ := wishartMax_S_sq hα hu
  obtain ⟨hsα, hs1⟩ := wishartMax_sqrt_at_hatC3 hα hu
  let c₀ := hatC3WishartMax α u
  have hc₀_def : c₀ = S / u := hatC3WishartMax_def α u
  have hγ1_eq : 2 * hatGammaPos c₀ α = (u ^ 2 + α - 1 + S) / (2 * u) := by
    rw [hatGammaPos_def, hsα, hc₀_def]; ring
  have hγ2_eq : 2 * hatGammaPos c₀ 1 = (u ^ 2 - α + 1 + S) / (2 * u) := by
    rw [hatGammaPos_def, mul_one, hs1, hc₀_def]; ring
  have hlog1 : α * Real.log (2 * hatGammaPos c₀ α) - (α / 2) * Real.log α =
      α * Real.log ((u ^ 2 + α - 1 + S) / (2 * √α * u)) := by
    have hlogα : Real.log α = 2 * Real.log (√α) := by
      nth_rw 1 [← Real.sq_sqrt hα.le]; rw [Real.log_pow]; norm_num
    have hdiv : (u ^ 2 + α - 1 + S) / (2 * √α * u) = ((u ^ 2 + α - 1 + S) / (2 * u)) / √α := by
      field_simp [hu_pos.ne', hsqrtα_pos.ne']
    rw [hγ1_eq, hdiv, Real.log_div (by positivity) hsqrtα_pos.ne', hlogα]; ring
  have hlin : -(c₀ ^ 2 / 2) + hatGammaPos c₀ α * c₀ + hatGammaPos c₀ 1 * c₀ - c₀ * u =
      -(S / 2) := by
    have hsum : hatGammaPos c₀ α + hatGammaPos c₀ 1 = (c₀ + u) / 2 := by
      have h1 : 2 * hatGammaPos c₀ α + 2 * hatGammaPos c₀ 1 = c₀ + u := by
        rw [hγ1_eq, hγ2_eq, hc₀_def]; field_simp [hu_pos.ne']; ring
      linarith
    calc -(c₀ ^ 2 / 2) + hatGammaPos c₀ α * c₀ + hatGammaPos c₀ 1 * c₀ - c₀ * u
        = -(c₀ ^ 2 / 2) + ((c₀ + u) / 2) * c₀ - c₀ * u := by rw [← hsum]; ring
      _ = -(S / 2) := by rw [hc₀_def]; field_simp [hu_pos.ne']; ring
  rw [zetaWishartMax_eq_neg_phiWishartMax hα hu, phiWishartMax_def,
    phiPos_hatGammaPos_eq hα c₀, phiPos_hatGammaPos_eq one_pos c₀]
  simp only [one_mul, Real.log_one, mul_zero, sub_zero]
  linear_combination -hlin - hlog1 - congrArg Real.log hγ2_eq

/-- Strictly above the upper spectral edge (`√α + 1 < u`), `0 < zetaWishartMax α u`. -/
theorem zetaWishartMax_pos_of_gt {α u : ℝ} (hα : 0 < α) (hu : √α + 1 < u) :
    0 < zetaWishartMax α u := by
  have hu_pos : 0 < u := by linarith [Real.sqrt_nonneg α]
  obtain ⟨hsα, hs1⟩ := wishartMax_sqrt_at_hatC3 hα hu.le
  have hzero : (√(hatC3WishartMax α u ^ 2 + 4 * α) +
      √(hatC3WishartMax α u ^ 2 + 4)) / 2 - u = 0 := by
    rw [hsα, hs1]; field_simp [hu_pos.ne']; ring
  rw [zetaWishartMax_eq_neg_phiWishartMax hα hu.le]
  refine neg_pos_of_deriv_neg (hatC3WishartMax_pos hu) (phiWishartMax_zero α u)
    (hasDerivAt_phiWishartMax hα u) fun c hc ↦ ?_
  have hsq : c ^ 2 < hatC3WishartMax α u ^ 2 := by nlinarith [hc.1, hc.2]
  have h1 : √(c ^ 2 + 4 * α) < √(hatC3WishartMax α u ^ 2 + 4 * α) :=
    Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have h2 : √(c ^ 2 + 4) < √(hatC3WishartMax α u ^ 2 + 4) :=
    Real.sqrt_lt_sqrt (by positivity) (by linarith)
  linarith

end WishartMax

/-! ### 3. Wishart lower spectral edge rate function -/

section WishartMin

/-- Wishart lower spectral edge RDT variational objective in `c3`:
`-(c3 ^ 2 / 2) + phiNeg c3 α (hatGammaNeg c3 α) + phiPos c3 1 (hatGammaPos c3 1) + c3 * u`. -/
@[expose] def phiWishartMin (α u c3 : ℝ) : ℝ :=
  -(c3 ^ 2 / 2) + phiNeg c3 α (hatGammaNeg c3 α) + phiPos c3 1 (hatGammaPos c3 1) + c3 * u

/-- Definitional unfolding of `phiWishartMin`. -/
theorem phiWishartMin_def (α u c3 : ℝ) :
    phiWishartMin α u c3 =
      -(c3 ^ 2 / 2) + phiNeg c3 α (hatGammaNeg c3 α) + phiPos c3 1 (hatGammaPos c3 1) +
        c3 * u := rfl

/-- At `c3 = 0`, `phiWishartMin α u 0 = 0`. -/
@[simp]
theorem phiWishartMin_zero (α u : ℝ) : phiWishartMin α u 0 = 0 := by simp [phiWishartMin_def]

/-- Wishart lower spectral edge RDT rate function `-(inf_{c3 ≥ 0} phiWishartMin α u c3)`. -/
@[expose] def zetaWishartMin (α u : ℝ) : ℝ := -(sInf (phiWishartMin α u '' Set.Ici 0))

/-- Definitional unfolding of `zetaWishartMin`. -/
theorem zetaWishartMin_def (α u : ℝ) :
    zetaWishartMin α u = -(sInf (phiWishartMin α u '' Set.Ici 0)) := rfl

/-- Optimal `c3` parameter for the Wishart lower spectral edge variational problem on
`0 < u ≤ √α - 1`. -/
@[expose] def hatC3WishartMin (α u : ℝ) : ℝ :=
  √(((√α - 1) ^ 2 - u ^ 2) * ((√α + 1) ^ 2 - u ^ 2)) / u

/-- Definitional unfolding of `hatC3WishartMin`. -/
theorem hatC3WishartMin_def (α u : ℝ) :
    hatC3WishartMin α u = √(((√α - 1) ^ 2 - u ^ 2) * ((√α + 1) ^ 2 - u ^ 2)) / u := rfl

/-- `hatC3WishartMin α u` is nonnegative whenever `0 ≤ u`. -/
theorem hatC3WishartMin_nonneg {α u : ℝ} (hu : 0 ≤ u) : 0 ≤ hatC3WishartMin α u := by
  rw [hatC3WishartMin_def]; exact div_nonneg (Real.sqrt_nonneg _) hu

/-- `hatC3WishartMin α u` is strictly positive whenever `1 < α` and `0 < u < √α - 1`. -/
theorem hatC3WishartMin_pos {α u : ℝ} (hα : 1 < α) (hu0 : 0 < u) (hu : u < √α - 1) :
    0 < hatC3WishartMin α u := by
  rw [hatC3WishartMin_def]
  have hsqrt : 1 < √α := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hα
  have h1 : 0 < (√α - 1) ^ 2 - u ^ 2 := by nlinarith [hu0, hu]
  have h2 : (√α - 1) ^ 2 < (√α + 1) ^ 2 := by nlinarith
  exact div_pos (Real.sqrt_pos.mpr (mul_pos h1 (by linarith))) hu0

/-- At the lower spectral edge `u = √α - 1`, `hatC3WishartMin α (√α - 1) = 0`. -/
theorem hatC3WishartMin_eq_zero (α : ℝ) : hatC3WishartMin α (√α - 1) = 0 := by
  simp [hatC3WishartMin_def]

/-- Exact derivative of `phiWishartMin α u` with respect to `c3` for all `0 < α`. -/
theorem hasDerivAt_phiWishartMin {α : ℝ} (hα : 0 < α) (u c3 : ℝ) :
    HasDerivAt (phiWishartMin α u) (u - (√(c3 ^ 2 + 4 * α) - √(c3 ^ 2 + 4)) / 2) c3 := by
  rw [show phiWishartMin α u = fun x : ℝ ↦
      -(x ^ 2 / 2) + phiNeg x α (hatGammaNeg x α) + phiPos x 1 (hatGammaPos x 1) + x * u from
    funext (phiWishartMin_def α u)]
  have hsq : HasDerivAt (fun x : ℝ ↦ -(x ^ 2 / 2)) (-c3) c3 :=
    (((hasDerivAt_pow 2 c3).div_const 2).neg).congr_deriv (by ring)
  have hlin : HasDerivAt (fun x : ℝ ↦ x * u) u c3 := by
    simpa only [one_mul] using (hasDerivAt_id' c3).mul_const u
  refine (((hsq.add (hasDerivAt_phiNeg_hatGammaNeg hα c3)).add
    (hasDerivAt_phiPos_hatGammaPos one_pos c3)).add hlin).congr_deriv ?_
  rw [hatGammaNeg_def c3 α, hatGammaPos_def c3 1, mul_one]; ring

private lemma wishartMin_diff_sqrt_eq_of_pos {α : ℝ} (hα : 0 < α) (c : ℝ) :
    √(c ^ 2 + 4 * α) - √(c ^ 2 + 4) = 4 * (α - 1) / (√(c ^ 2 + 4 * α) + √(c ^ 2 + 4)) := by
  have hpos : 0 < √(c ^ 2 + 4 * α) + √(c ^ 2 + 4) := by positivity
  rw [eq_div_iff hpos.ne']
  calc (√(c ^ 2 + 4 * α) - √(c ^ 2 + 4)) * (√(c ^ 2 + 4 * α) + √(c ^ 2 + 4))
      = √(c ^ 2 + 4 * α) ^ 2 - √(c ^ 2 + 4) ^ 2 := by ring
    _ = 4 * (α - 1) := by rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring

private lemma wishartMin_diff_sqrt_antitone {α a b : ℝ} (hα : 1 < α) (ha : 0 ≤ a) (hab : a ≤ b) :
    √(b ^ 2 + 4 * α) - √(b ^ 2 + 4) ≤ √(a ^ 2 + 4 * α) - √(a ^ 2 + 4) := by
  rw [wishartMin_diff_sqrt_eq_of_pos (by linarith) a,
    wishartMin_diff_sqrt_eq_of_pos (by linarith) b]
  have hsq : a ^ 2 ≤ b ^ 2 := by nlinarith
  have hden := add_le_add (Real.sqrt_le_sqrt (by linarith : a ^ 2 + 4 * α ≤ b ^ 2 + 4 * α))
    (Real.sqrt_le_sqrt (by linarith : a ^ 2 + 4 ≤ b ^ 2 + 4))
  exact div_le_div_of_nonneg_left (by linarith) (by positivity) hden

private lemma wishartMin_diff_sqrt_strictAnti {α a b : ℝ} (hα : 1 < α)
    (ha : 0 ≤ a) (hab : a < b) :
    √(b ^ 2 + 4 * α) - √(b ^ 2 + 4) < √(a ^ 2 + 4 * α) - √(a ^ 2 + 4) := by
  rw [wishartMin_diff_sqrt_eq_of_pos (by linarith) a,
    wishartMin_diff_sqrt_eq_of_pos (by linarith) b]
  have hsq : a ^ 2 < b ^ 2 := by nlinarith
  have h1 : √(a ^ 2 + 4 * α) < √(b ^ 2 + 4 * α) := Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have h2 : √(a ^ 2 + 4) < √(b ^ 2 + 4) := Real.sqrt_lt_sqrt (by positivity) (by linarith)
  exact div_lt_div_of_pos_left (by linarith) (by positivity) (add_lt_add h1 h2)

private lemma wishartMin_S_sq {α u : ℝ} (hα : 1 < α) (hu0 : 0 ≤ u) (hu : u ≤ √α - 1) :
    let S := √(((√α - 1) ^ 2 - u ^ 2) * ((√α + 1) ^ 2 - u ^ 2))
    S ^ 2 + 4 * α * u ^ 2 = (α - 1 + u ^ 2) ^ 2 ∧
      S ^ 2 + 4 * u ^ 2 = (α - 1 - u ^ 2) ^ 2 ∧ 0 < α - 1 + u ^ 2 ∧ 0 < α - 1 - u ^ 2 := by
  have hsqrt : 1 < √α := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hα
  have h1 : 0 ≤ (√α - 1) ^ 2 - u ^ 2 := by nlinarith [hu0, hu]
  have h2 : (√α - 1) ^ 2 ≤ (√α + 1) ^ 2 := by nlinarith
  have hprod : 0 ≤ ((√α - 1) ^ 2 - u ^ 2) * ((√α + 1) ^ 2 - u ^ 2) := mul_nonneg h1 (by linarith)
  have hsqα : √α ^ 2 = α := Real.sq_sqrt (by positivity)
  have hp1 : (√α + 1) ^ 2 = α + 1 + 2 * √α := by linear_combination hsqα
  have hp2 : (√α - 1) ^ 2 = α + 1 - 2 * √α := by linear_combination hsqα
  refine ⟨?_, ?_, by positivity, by nlinarith [hsqα, hu0, hu, hsqrt]⟩
  · rw [Real.sq_sqrt hprod, hp1, hp2]; linear_combination -4 * hsqα
  · rw [Real.sq_sqrt hprod, hp1, hp2]; linear_combination -4 * hsqα

private lemma wishartMin_sqrt_at_hatC3 {α u : ℝ} (hα : 1 < α) (hu0 : 0 < u) (hu : u ≤ √α - 1) :
    let c₀ := hatC3WishartMin α u
    √(c₀ ^ 2 + 4 * α) = (α - 1 + u ^ 2) / u ∧ √(c₀ ^ 2 + 4) = (α - 1 - u ^ 2) / u := by
  obtain ⟨hSα, hS1, hposα, hpos1⟩ := wishartMin_S_sq hα hu0.le hu
  rw [hatC3WishartMin_def]
  set S := √(((√α - 1) ^ 2 - u ^ 2) * ((√α + 1) ^ 2 - u ^ 2))
  have hcα : (S / u) ^ 2 + 4 * α = ((α - 1 + u ^ 2) / u) ^ 2 := by
    field_simp [hu0.ne']; linarith [hSα]
  have hc1 : (S / u) ^ 2 + 4 = ((α - 1 - u ^ 2) / u) ^ 2 := by
    field_simp [hu0.ne']; linarith [hS1]
  exact ⟨by rw [hcα, Real.sqrt_sq (div_nonneg hposα.le hu0.le)],
    by rw [hc1, Real.sqrt_sq (div_nonneg hpos1.le hu0.le)]⟩

/-- Global minimum attainment for `phiWishartMin α u` on `Set.Ici 0` in the exterior regime
`0 < u ≤ √α - 1` (for `1 < α`). -/
theorem isMinOn_phiWishartMin {α u : ℝ} (hα : 1 < α) (hu0 : 0 < u) (hu : u ≤ √α - 1) :
    IsMinOn (phiWishartMin α u) (Set.Ici 0) (hatC3WishartMin α u) := by
  let c₀ := hatC3WishartMin α u
  have hc₀_nn : 0 ≤ c₀ := hatC3WishartMin_nonneg hu0.le
  obtain ⟨hsα, hs1⟩ := wishartMin_sqrt_at_hatC3 hα hu0 hu
  have hzero : u - (√(c₀ ^ 2 + 4 * α) - √(c₀ ^ 2 + 4)) / 2 = 0 := by
    rw [hsα, hs1]; field_simp [hu0.ne']; ring
  refine isMinOn_Ici_of_deriv_sign hc₀_nn (hasDerivAt_phiWishartMin (by linarith) u) ?_ ?_
  · intro c hc; linarith [wishartMin_diff_sqrt_antitone hα hc.1.le hc.2.le]
  · intro c hc; linarith [wishartMin_diff_sqrt_antitone hα hc₀_nn hc.le]

/-- Global minimum attainment at `0` for `phiWishartMin α u` on `Set.Ici 0` when `1 < α` and
`√α - 1 ≤ u`. -/
theorem isMinOn_phiWishartMin_zero {α u : ℝ} (hα : 1 < α) (hu : √α - 1 ≤ u) :
    IsMinOn (phiWishartMin α u) (Set.Ici 0) 0 := by
  refine isMinOn_Ici_zero_of_deriv_nonneg (hasDerivAt_phiWishartMin (by linarith) u) fun c hc ↦ ?_
  have h0 : √((0 : ℝ) ^ 2 + 4 * α) - √((0 : ℝ) ^ 2 + 4) = 2 * (√α - 1) := by
    rw [zero_pow (by norm_num), zero_add, zero_add,
      show (4 : ℝ) * α = 2 ^ 2 * α by ring, Real.sqrt_mul (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by ring, Real.sqrt_sq (by norm_num)]
    ring
  linarith [wishartMin_diff_sqrt_antitone hα le_rfl (le_of_lt hc)]

/-- `phiWishartMin α u '' Set.Ici 0` is bounded below whenever `1 < α` and `0 < u`. -/
theorem bddBelow_phiWishartMin_of_pos {α u : ℝ} (hα : 1 < α) (hu0 : 0 < u) :
    BddBelow (phiWishartMin α u '' Set.Ici 0) := by
  rcases le_total u (√α - 1) with hu | hu
  · exact ⟨_, by rintro _ ⟨c, hc, rfl⟩; exact isMinOn_phiWishartMin hα hu0 hu hc⟩
  · exact ⟨_, by rintro _ ⟨c, hc, rfl⟩; exact isMinOn_phiWishartMin_zero hα hu hc⟩

/-- Characterization of `zetaWishartMin α u` as `-phiWishartMin α u (hatC3WishartMin α u)` for
`1 < α` and `0 < u ≤ √α - 1`. -/
theorem zetaWishartMin_eq_neg_phiWishartMin {α u : ℝ} (hα : 1 < α) (hu0 : 0 < u)
    (hu : u ≤ √α - 1) : zetaWishartMin α u = -phiWishartMin α u (hatC3WishartMin α u) := by
  have hleast : IsLeast (phiWishartMin α u '' Set.Ici 0)
      (phiWishartMin α u (hatC3WishartMin α u)) :=
    ⟨⟨hatC3WishartMin α u, hatC3WishartMin_nonneg hu0.le, rfl⟩,
      fun _ ⟨c, hc, e⟩ ↦ e ▸ isMinOn_phiWishartMin hα hu0 hu hc⟩
  rw [zetaWishartMin_def, hleast.csInf_eq]

/-- Inside the spectral edge (`√α - 1 ≤ u`), `zetaWishartMin α u = 0` for `1 < α`. -/
theorem zetaWishartMin_eq_zero_of_ge {α u : ℝ} (hα : 1 < α) (hu : √α - 1 ≤ u) :
    zetaWishartMin α u = 0 := by
  have hleast : IsLeast (phiWishartMin α u '' Set.Ici 0) (phiWishartMin α u 0) :=
    ⟨⟨0, le_rfl, rfl⟩, fun _ ⟨c, hc, e⟩ ↦ e ▸ isMinOn_phiWishartMin_zero hα hu hc⟩
  rw [zetaWishartMin_def, hleast.csInf_eq, phiWishartMin_zero, neg_zero]

/-- `zetaWishartMin α u` is nonnegative whenever `1 < α` and `0 < u`. -/
theorem zetaWishartMin_nonneg_of_pos {α u : ℝ} (hα : 1 < α) (hu0 : 0 < u) :
    0 ≤ zetaWishartMin α u := by
  rw [zetaWishartMin_def]
  linarith [csInf_le (bddBelow_phiWishartMin_of_pos hα hu0) ⟨0, le_rfl, rfl⟩,
    phiWishartMin_zero α u]

/-- Closed-form identity for `zetaWishartMin α u` in the exterior regime `1 < α`,
`0 < u ≤ √α - 1`. -/
theorem zetaWishartMin_eq_closed {α u : ℝ} (hα : 1 < α) (hu0 : 0 < u) (hu : u ≤ √α - 1) :
    let S := √(((√α - 1) ^ 2 - u ^ 2) * ((√α + 1) ^ 2 - u ^ 2))
    zetaWishartMin α u =
      -(S / 2) + α * Real.log ((α - 1 + u ^ 2 + S) / (2 * √α * u)) +
        Real.log ((α - 1 - u ^ 2 - S) / (2 * u)) := by
  intro S
  have hα_pos : 0 < α := by linarith
  have hsqrtα_pos : 0 < √α := Real.sqrt_pos.mpr hα_pos
  obtain ⟨hSα, hS1, _, _⟩ := wishartMin_S_sq hα hu0.le hu
  obtain ⟨hsα, hs1⟩ := wishartMin_sqrt_at_hatC3 hα hu0 hu
  let c₀ := hatC3WishartMin α u
  have hc₀_def : c₀ = S / u := hatC3WishartMin_def α u
  have hγ1_eq : 2 * hatGammaNeg c₀ α = (α - 1 + u ^ 2 - S) / (2 * u) := by
    rw [hatGammaNeg_def, hsα, hc₀_def]; ring
  have hγ2_eq : 2 * hatGammaPos c₀ 1 = (α - 1 - u ^ 2 + S) / (2 * u) := by
    rw [hatGammaPos_def, mul_one, hs1, hc₀_def]; ring
  have hinv1 : ((α - 1 + u ^ 2 - S) / (2 * u)) / √α =
      ((α - 1 + u ^ 2 + S) / (2 * √α * u))⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    field_simp [hu0.ne', hsqrtα_pos.ne']; nlinarith [hSα, Real.sq_sqrt hα_pos.le]
  have hinv2 : (α - 1 - u ^ 2 + S) / (2 * u) = ((α - 1 - u ^ 2 - S) / (2 * u))⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_; field_simp [hu0.ne']; linarith [hS1]
  have hlog1 : α * Real.log (2 * hatGammaNeg c₀ α) - (α / 2) * Real.log α =
      -(α * Real.log ((α - 1 + u ^ 2 + S) / (2 * √α * u))) := by
    have hlogα : Real.log α = 2 * Real.log (√α) := by
      nth_rw 1 [← Real.sq_sqrt hα_pos.le]; rw [Real.log_pow]; norm_num
    have hpos_num : 0 < (α - 1 + u ^ 2 - S) / (2 * u) :=
      hγ1_eq ▸ mul_pos two_pos (hatGammaNeg_pos c₀ hα_pos)
    have hdiv : α * Real.log ((α - 1 + u ^ 2 - S) / (2 * u)) - (α / 2) * Real.log α =
        α * Real.log (((α - 1 + u ^ 2 - S) / (2 * u)) / √α) := by
      rw [Real.log_div hpos_num.ne' hsqrtα_pos.ne', hlogα]; ring
    rw [hγ1_eq, hdiv, hinv1, Real.log_inv]; ring
  have hlog2 : Real.log (2 * hatGammaPos c₀ 1) = -Real.log ((α - 1 - u ^ 2 - S) / (2 * u)) := by
    rw [hγ2_eq, hinv2, Real.log_inv]
  have hlin : -(c₀ ^ 2 / 2) - hatGammaNeg c₀ α * c₀ + hatGammaPos c₀ 1 * c₀ + c₀ * u =
      S / 2 := by
    have hdiff : -hatGammaNeg c₀ α + hatGammaPos c₀ 1 = (c₀ - u) / 2 := by
      have h1 : -(2 * hatGammaNeg c₀ α) + 2 * hatGammaPos c₀ 1 = c₀ - u := by
        rw [hγ1_eq, hγ2_eq, hc₀_def]; field_simp [hu0.ne']; ring
      linarith
    calc -(c₀ ^ 2 / 2) - hatGammaNeg c₀ α * c₀ + hatGammaPos c₀ 1 * c₀ + c₀ * u
        = -(c₀ ^ 2 / 2) + ((c₀ - u) / 2) * c₀ + c₀ * u := by rw [← hdiff]; ring
      _ = S / 2 := by rw [hc₀_def]; field_simp [hu0.ne']; ring
  rw [zetaWishartMin_eq_neg_phiWishartMin hα hu0 hu, phiWishartMin_def,
    phiNeg_hatGammaNeg_eq hα_pos c₀, phiPos_hatGammaPos_eq one_pos c₀]
  simp only [one_mul, Real.log_one, mul_zero, sub_zero]
  linear_combination -hlin - hlog1 - hlog2

/-- Strictly below the lower spectral edge (`0 < u < √α - 1` for `1 < α`),
`0 < zetaWishartMin α u`. -/
theorem zetaWishartMin_pos_of_lt {α u : ℝ} (hα : 1 < α) (hu0 : 0 < u) (hu : u < √α - 1) :
    0 < zetaWishartMin α u := by
  obtain ⟨hsα, hs1⟩ := wishartMin_sqrt_at_hatC3 hα hu0 hu.le
  have hzero : u - (√(hatC3WishartMin α u ^ 2 + 4 * α) -
      √(hatC3WishartMin α u ^ 2 + 4)) / 2 = 0 := by
    rw [hsα, hs1]; field_simp [hu0.ne']; ring
  rw [zetaWishartMin_eq_neg_phiWishartMin hα hu0 hu.le]
  refine neg_pos_of_deriv_neg (hatC3WishartMin_pos hα hu0 hu) (phiWishartMin_zero α u)
    (hasDerivAt_phiWishartMin (by linarith) u) fun c hc ↦ ?_
  linarith [wishartMin_diff_sqrt_strictAnti hα hc.1.le hc.2]

/-- For `1 < α` and `u ≤ 0`, `phiWishartMin α u c3` diverges to `-∞` as `c3 → +∞`. -/
theorem tendsto_phiWishartMin_atBot_of_nonpos {α u : ℝ} (hα : 1 < α) (hu : u ≤ 0) :
    Tendsto (phiWishartMin α u) atTop atBot := by
  have hα_pos : 0 < α := by linarith
  let K : ℝ := (α / 2) * Real.log α + Real.log 2
  have hbound : ∀ c : ℝ, 1 ≤ c → phiWishartMin α u c ≤ -(α - 1) * Real.log c + K := by
    intro c hc
    have hc_pos : 0 < c := by linarith
    have hdiff_nn : 0 ≤ √(c ^ 2 + 4 * α) - √(c ^ 2 + 4) := by
      rw [wishartMin_diff_sqrt_eq_of_pos hα_pos c]; positivity
    have hlin_le : -(c ^ 2 / 2) - hatGammaNeg c α * c + hatGammaPos c 1 * c + c * u ≤ 0 := by
      have hid : -(c ^ 2 / 2) - hatGammaNeg c α * c + hatGammaPos c 1 * c =
          -(c * (√(c ^ 2 + 4 * α) - √(c ^ 2 + 4)) / 4) := by
        rw [hatGammaNeg_def, hatGammaPos_def, mul_one]; ring
      rw [hid]
      linarith [show 0 ≤ c * (√(c ^ 2 + 4 * α) - √(c ^ 2 + 4)) / 4 by positivity,
        mul_nonpos_of_nonneg_of_nonpos hc_pos.le hu]
    have hγ1_le : 2 * hatGammaNeg c α ≤ α / c := by
      have hprod : (c + √(c ^ 2 + 4 * α)) * (-c + √(c ^ 2 + 4 * α)) = 4 * α := by
        calc (c + √(c ^ 2 + 4 * α)) * (-c + √(c ^ 2 + 4 * α))
            = √(c ^ 2 + 4 * α) ^ 2 - c ^ 2 := by ring
          _ = 4 * α := by rw [Real.sq_sqrt (by positivity)]; ring
      have hsqrt : c ≤ √(c ^ 2 + 4 * α) :=
        (Real.sqrt_sq hc_pos.le).symm.le.trans (Real.sqrt_le_sqrt (by linarith))
      rw [hatGammaNeg_def, le_div_iff₀ hc_pos]
      have hneg_nn : 0 ≤ -c + √(c ^ 2 + 4 * α) := by linarith
      calc 2 * ((-c + √(c ^ 2 + 4 * α)) / 4) * c
          = (2 * c) * (-c + √(c ^ 2 + 4 * α)) / 4 := by ring
        _ ≤ (c + √(c ^ 2 + 4 * α)) * (-c + √(c ^ 2 + 4 * α)) / 4 := by gcongr; linarith
        _ = α := by rw [hprod]; ring
    have hγ2_le : 2 * hatGammaPos c 1 ≤ 2 * c := by
      have hsqrt : √(c ^ 2 + 4) ≤ 3 * c := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [hc]⟩
      rw [hatGammaPos_def, mul_one]; linarith
    have hlog1 : Real.log (2 * hatGammaNeg c α) ≤ Real.log α - Real.log c :=
      (Real.log_le_log (mul_pos two_pos (hatGammaNeg_pos c hα_pos)) hγ1_le).trans_eq
        (Real.log_div hα_pos.ne' hc_pos.ne')
    have hlog2 : Real.log (2 * hatGammaPos c 1) ≤ Real.log 2 + Real.log c :=
      (Real.log_le_log (mul_pos two_pos (hatGammaPos_pos_of_pos one_pos c)) hγ2_le).trans_eq
        (Real.log_mul two_ne_zero hc_pos.ne')
    have hmul_log1 : α * Real.log (2 * hatGammaNeg c α) ≤ α * Real.log α - α * Real.log c := by
      have h := mul_le_mul_of_nonneg_left hlog1 hα_pos.le; rw [mul_sub] at h; exact h
    have hK : -(α - 1) * Real.log c + K =
        -α * Real.log c + Real.log c + (α / 2) * Real.log α + Real.log 2 := by
      dsimp only [K]; ring
    rw [phiWishartMin_def, phiNeg_hatGammaNeg_eq hα_pos c, phiPos_hatGammaPos_eq one_pos c, hK]
    simp only [one_mul, Real.log_one, mul_zero, sub_zero]
    linarith
  rw [Filter.tendsto_atBot]
  intro b
  refine Filter.eventually_atTop.mpr ⟨max 1 (Real.exp ((K - b) / (α - 1))), fun c hc ↦ ?_⟩
  have hlog : (K - b) / (α - 1) ≤ Real.log c :=
    (Real.le_log_iff_exp_le (by linarith [le_max_left 1 (Real.exp ((K - b) / (α - 1)))])).mpr
      ((le_max_right _ _).trans hc)
  have hmul : K - b ≤ Real.log c * (α - 1) := (div_le_iff₀ (by linarith)).mp hlog
  exact (hbound c ((le_max_left _ _).trans hc)).trans (by linarith)

/-- For `1 < α` and `u ≤ 0`, the image `phiWishartMin α u '' Set.Ici 0` is not bounded below. -/
theorem not_bddBelow_phiWishartMin_of_nonpos {α u : ℝ} (hα : 1 < α) (hu : u ≤ 0) :
    ¬ BddBelow (phiWishartMin α u '' Set.Ici 0) := by
  rintro ⟨b, hb⟩
  obtain ⟨C, hC⟩ := Filter.eventually_atTop.mp
    ((tendsto_phiWishartMin_atBot_of_nonpos hα hu).eventually_lt_atBot b)
  linarith [hb ⟨max C 0, le_max_right C 0, rfl⟩, hC (max C 0) (le_max_left C 0)]

end WishartMin

/-! ### 4. Wigner upper spectral edge rate function -/

section WignerMax

/-- Wigner upper spectral edge RDT variational objective in `c3`:
`-(c3 ^ 2 / 2) + phiPos (c3 * √2) 1 (hatGammaPos (c3 * √2) 1) - c3 * u`. -/
@[expose] def phiWignerMax (u c3 : ℝ) : ℝ :=
  -(c3 ^ 2 / 2) + phiPos (c3 * √2) 1 (hatGammaPos (c3 * √2) 1) - c3 * u

/-- Definitional unfolding of `phiWignerMax`. -/
theorem phiWignerMax_def (u c3 : ℝ) :
    phiWignerMax u c3 =
      -(c3 ^ 2 / 2) + phiPos (c3 * √2) 1 (hatGammaPos (c3 * √2) 1) - c3 * u := rfl

/-- At `c3 = 0`, `phiWignerMax u 0 = 0`. -/
@[simp]
theorem phiWignerMax_zero (u : ℝ) : phiWignerMax u 0 = 0 := by simp [phiWignerMax_def]

/-- Wigner upper spectral edge RDT rate function `-(inf_{c3 ≥ 0} phiWignerMax u c3)`. -/
@[expose] def zetaWignerMax (u : ℝ) : ℝ := -(sInf (phiWignerMax u '' Set.Ici 0))

/-- Definitional unfolding of `zetaWignerMax`. -/
theorem zetaWignerMax_def (u : ℝ) : zetaWignerMax u = -(sInf (phiWignerMax u '' Set.Ici 0)) := rfl

/-- Optimal `c3` parameter `√(u ^ 2 - 2)` for the Wigner upper spectral edge variational problem
on `u ≥ √2`. -/
@[expose] def hatC3WignerMax (u : ℝ) : ℝ := √(u ^ 2 - 2)

/-- Definitional unfolding of `hatC3WignerMax`. -/
theorem hatC3WignerMax_def (u : ℝ) : hatC3WignerMax u = √(u ^ 2 - 2) := rfl

/-- `hatC3WignerMax u` is always nonnegative. -/
theorem hatC3WignerMax_nonneg (u : ℝ) : 0 ≤ hatC3WignerMax u := Real.sqrt_nonneg _

/-- `hatC3WignerMax u` is strictly positive whenever `√2 < u`. -/
theorem hatC3WignerMax_pos {u : ℝ} (hu : √2 < u) : 0 < hatC3WignerMax u := by
  rw [hatC3WignerMax_def]
  exact Real.sqrt_pos.mpr
    (by nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)])

/-- At the spectral edge `u = √2`, `hatC3WignerMax (√2) = 0`. -/
theorem hatC3WignerMax_sqrt_two : hatC3WignerMax (√2) = 0 := by simp [hatC3WignerMax_def]

/-- Exact derivative of `phiWignerMax u` with respect to `c3`. -/
theorem hasDerivAt_phiWignerMax (u c3 : ℝ) :
    HasDerivAt (phiWignerMax u) (√(c3 ^ 2 + 2) - u) c3 := by
  rw [show phiWignerMax u = fun x : ℝ ↦
      -(x ^ 2 / 2) + phiPos (x * √2) 1 (hatGammaPos (x * √2) 1) - x * u from
    funext (phiWignerMax_def u)]
  have hsq : HasDerivAt (fun x : ℝ ↦ -(x ^ 2 / 2)) (-c3) c3 :=
    (((hasDerivAt_pow 2 c3).div_const 2).neg).congr_deriv (by ring)
  have hcomp := (hasDerivAt_phiPos_hatGammaPos one_pos (c3 * √2)).comp c3
    (by simpa only [one_mul] using (hasDerivAt_id' c3).mul_const (√2))
  have hlin : HasDerivAt (fun x : ℝ ↦ x * u) u c3 := by
    simpa only [one_mul] using (hasDerivAt_id' c3).mul_const u
  refine ((hsq.add hcomp).sub hlin).congr_deriv ?_
  change -c3 + 2 * hatGammaPos (c3 * √2) 1 * √2 - u = √(c3 ^ 2 + 2) - u
  rw [hatGammaPos_def (c3 * √2) 1]
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_eq : √((c3 * √2) ^ 2 + 4 * 1) * √2 = 2 * √(c3 ^ 2 + 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    have hid : ((c3 * √2) ^ 2 + 4 * 1) * 2 = 2 ^ 2 * (c3 ^ 2 + 2) := by
      linear_combination 2 * c3 ^ 2 * h2
    rw [hid, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hmul2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  linear_combination (1 / 2 : ℝ) * hsqrt_eq + (c3 / 2) * hmul2

private lemma wignerMax_sqrt_at_hatC3 {u : ℝ} (hu : √2 ≤ u) :
    √(hatC3WignerMax u ^ 2 + 2) = u := by
  have hu_pos : 0 < u := lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) hu
  have hdiff : 0 ≤ u ^ 2 - 2 := by
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hatC3WignerMax_def, Real.sq_sqrt hdiff, sub_add_cancel, Real.sqrt_sq hu_pos.le]

/-- Global minimum attainment for `phiWignerMax u` on `Set.Ici 0` when `√2 ≤ u`. -/
theorem isMinOn_phiWignerMax {u : ℝ} (hu : √2 ≤ u) :
    IsMinOn (phiWignerMax u) (Set.Ici 0) (hatC3WignerMax u) := by
  let c₀ := hatC3WignerMax u
  have hs := wignerMax_sqrt_at_hatC3 hu
  refine isMinOn_Ici_of_deriv_sign (hatC3WignerMax_nonneg u) (hasDerivAt_phiWignerMax u) ?_ ?_
  · intro c hc; have hsq : c ^ 2 ≤ c₀ ^ 2 := by nlinarith [hc.1, hc.2]
    linarith [Real.sqrt_le_sqrt (by linarith : c ^ 2 + 2 ≤ c₀ ^ 2 + 2)]
  · intro c hc; have hsq : c₀ ^ 2 ≤ c ^ 2 := by nlinarith [hatC3WignerMax_nonneg u, le_of_lt hc]
    linarith [Real.sqrt_le_sqrt (by linarith : c₀ ^ 2 + 2 ≤ c ^ 2 + 2)]

/-- Global minimum attainment at `0` for `phiWignerMax u` on `Set.Ici 0` when `u ≤ √2`. -/
theorem isMinOn_phiWignerMax_zero {u : ℝ} (hu : u ≤ √2) :
    IsMinOn (phiWignerMax u) (Set.Ici 0) 0 :=
  isMinOn_Ici_zero_of_deriv_nonneg (hasDerivAt_phiWignerMax u) fun c _ ↦ by
    linarith [Real.sqrt_le_sqrt (by linarith [sq_nonneg c] : 2 ≤ c ^ 2 + 2)]

/-- `phiWignerMax u '' Set.Ici 0` is bounded below for every `u : ℝ`. -/
theorem bddBelow_phiWignerMax (u : ℝ) : BddBelow (phiWignerMax u '' Set.Ici 0) := by
  rcases le_total u (√2) with hu | hu
  · exact ⟨_, by rintro _ ⟨c, hc, rfl⟩; exact isMinOn_phiWignerMax_zero hu hc⟩
  · exact ⟨_, by rintro _ ⟨c, hc, rfl⟩; exact isMinOn_phiWignerMax hu hc⟩

/-- Characterization of `zetaWignerMax u` as `-phiWignerMax u (hatC3WignerMax u)` for `√2 ≤ u`. -/
theorem zetaWignerMax_eq_neg_phiWignerMax {u : ℝ} (hu : √2 ≤ u) :
    zetaWignerMax u = -phiWignerMax u (hatC3WignerMax u) := by
  have hleast : IsLeast (phiWignerMax u '' Set.Ici 0) (phiWignerMax u (hatC3WignerMax u)) :=
    ⟨⟨hatC3WignerMax u, hatC3WignerMax_nonneg u, rfl⟩,
      fun _ ⟨c, hc, e⟩ ↦ e ▸ isMinOn_phiWignerMax hu hc⟩
  rw [zetaWignerMax_def, hleast.csInf_eq]

/-- Inside the spectral edge (`u ≤ √2`), `zetaWignerMax u = 0`. -/
theorem zetaWignerMax_eq_zero_of_le {u : ℝ} (hu : u ≤ √2) : zetaWignerMax u = 0 := by
  have hleast : IsLeast (phiWignerMax u '' Set.Ici 0) (phiWignerMax u 0) :=
    ⟨⟨0, le_rfl, rfl⟩, fun _ ⟨c, hc, e⟩ ↦ e ▸ isMinOn_phiWignerMax_zero hu hc⟩
  rw [zetaWignerMax_def, hleast.csInf_eq, phiWignerMax_zero, neg_zero]

/-- `zetaWignerMax u` is always nonnegative. -/
theorem zetaWignerMax_nonneg (u : ℝ) : 0 ≤ zetaWignerMax u := by
  rw [zetaWignerMax_def]
  linarith [csInf_le (bddBelow_phiWignerMax u) ⟨0, le_rfl, rfl⟩, phiWignerMax_zero u]

/-- Closed-form identity for `zetaWignerMax u` in the exterior regime `√2 ≤ u`. -/
theorem zetaWignerMax_eq_closed {u : ℝ} (hu : √2 ≤ u) :
    zetaWignerMax u = u * √(u ^ 2 - 2) / 2 - Real.log ((u + √(u ^ 2 - 2)) / √2) := by
  have hu_pos : 0 < u := lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) hu
  have hsqrt2_pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hdiff : 0 ≤ u ^ 2 - 2 := by nlinarith [Real.sqrt_nonneg 2, h2]
  let c₀ := hatC3WignerMax u
  have hc₀_def : c₀ = √(u ^ 2 - 2) := hatC3WignerMax_def u
  have hs : √((c₀ * √2) ^ 2 + 4 * 1) = u * √2 := by
    have hid : (c₀ * √2) ^ 2 + 4 * 1 = (u * √2) ^ 2 := by
      rw [hc₀_def]; nlinarith [Real.sq_sqrt hdiff, h2]
    rw [hid, Real.sqrt_sq (by positivity)]
  have hγ_eq : 2 * hatGammaPos (c₀ * √2) 1 = (u + √(u ^ 2 - 2)) / √2 := by
    rw [hatGammaPos_def, hs, ← hc₀_def]; field_simp [hsqrt2_pos.ne']; rw [h2]; ring
  have hlin : -(c₀ ^ 2 / 2) + hatGammaPos (c₀ * √2) 1 * (c₀ * √2) - c₀ * u =
      -(u * √(u ^ 2 - 2) / 2) := by
    have hγ_mul : hatGammaPos (c₀ * √2) 1 * (c₀ * √2) = (u + c₀) * c₀ / 2 := by
      rw [hatGammaPos_def, hs]; linear_combination ((c₀ + u) * c₀ / 4) * h2
    rw [hγ_mul, ← hc₀_def]; ring
  rw [zetaWignerMax_eq_neg_phiWignerMax hu, phiWignerMax_def,
    phiPos_hatGammaPos_eq one_pos (c₀ * √2)]
  simp only [one_mul, Real.log_one, mul_zero, sub_zero]
  linear_combination -hlin - congrArg Real.log hγ_eq

/-- Strictly above the upper spectral edge (`√2 < u`), `0 < zetaWignerMax u`. -/
theorem zetaWignerMax_pos_of_gt {u : ℝ} (hu : √2 < u) : 0 < zetaWignerMax u := by
  have hs := wignerMax_sqrt_at_hatC3 hu.le
  rw [zetaWignerMax_eq_neg_phiWignerMax hu.le]
  refine neg_pos_of_deriv_neg (hatC3WignerMax_pos hu) (phiWignerMax_zero u)
    (hasDerivAt_phiWignerMax u) fun c hc ↦ ?_
  have hsq : c ^ 2 < hatC3WignerMax u ^ 2 := by nlinarith [hc.1, hc.2]
  have hlt : √(c ^ 2 + 2) < √(hatC3WignerMax u ^ 2 + 2) :=
    Real.sqrt_lt_sqrt (by positivity) (by linarith)
  linarith

end WignerMax

end Papers.arxiv_2606_25501
