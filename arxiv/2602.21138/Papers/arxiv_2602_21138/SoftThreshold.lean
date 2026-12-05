module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kimon Fountoulakis, David Martínez-Rubio,
   "Complexity of Classical Acceleration for $\ell_1$-Regularized PageRank",
   arXiv:2602.21138 (v2), https://arxiv.org/abs/2602.21138. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.Order.IsLUB
public import PaperLib.Combinatorics.SimpleGraph.SeparationProfile.Defs

/-!
# Scalar Soft-Thresholding and Strong-Convexity Quadratic Growth

Elementary scalar soft-thresholding operator
`softThreshold lam x = max (x - lam) 0 - max (-x - lam) 0` and its proximal characterization,
together with the quadratic-growth inequality for strongly convex functions at a minimizer.
Kept self-contained inside `Papers.arxiv_2602_21138` (introducing no custom carrier types)
because the pre-existing `PaperLib` modules `Statistics.HighDimensional.SoftThresholding` and
`Analysis.Convex.ConjugateSmoothness` currently fail to build transitively on `HEAD` via
`SubgaussianProcess` and `FejerMonotone` under the add-only `PaperLib/` policy.
Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2602_21138.softThreshold`, `softThreshold_def`, `softThreshold_of_ge`,
  `softThreshold_of_le_neg`, `softThreshold_of_abs_le`, `softThreshold_zero_right_of_nonneg`,
  `softThreshold_eq_zero_iff`, `softThreshold_pos_iff`, `monotone_softThreshold`,
  `abs_softThreshold_sub_softThreshold_le`, `proximal_le_forall_iff_eq_softThreshold`.
- `Papers.arxiv_2602_21138.strongConvexOn_half_mul_norm_sub_sq_le_of_isMinOn`.
-/

@[expose] public section

namespace SimpleGraph

/-- Alias for `PaperLib.SimpleGraph.vertexBoundary` for dot-notation compatibility. -/
noncomputable abbrev vertexBoundary {V : Type*} [Fintype V]
    (Γ : SimpleGraph V) (A : Finset V) : Finset V :=
  PaperLib.SimpleGraph.vertexBoundary Γ A

end SimpleGraph

end

namespace Papers.arxiv_2602_21138

public section

/-- Scalar soft-thresholding operator `max (x - lam) 0 - max (-x - lam) 0`. -/
def softThreshold (lam x : ℝ) : ℝ :=
  max (x - lam) 0 - max (-x - lam) 0

/-- Definitional expansion of `softThreshold`. -/
theorem softThreshold_def (lam x : ℝ) :
    softThreshold lam x = max (x - lam) 0 - max (-x - lam) 0 := by rfl

/-- On the upper ray `lam ≤ x` (with `0 ≤ lam`), `softThreshold lam x = x - lam`. -/
theorem softThreshold_of_ge {lam x : ℝ} (hlam : 0 ≤ lam) (hx : lam ≤ x) :
    softThreshold lam x = x - lam := by
  rw [softThreshold_def, max_eq_left (by linarith), max_eq_right (by linarith), sub_zero]

/-- On the lower ray `x ≤ -lam` (with `0 ≤ lam`), `softThreshold lam x = x + lam`. -/
theorem softThreshold_of_le_neg {lam x : ℝ} (hlam : 0 ≤ lam) (hx : x ≤ -lam) :
    softThreshold lam x = x + lam := by
  rw [softThreshold_def, max_eq_right (by linarith), max_eq_left (by linarith)]
  ring

/-- In the deadzone `|x| ≤ lam`, `softThreshold lam x = 0`. -/
theorem softThreshold_of_abs_le {lam x : ℝ} (hx : |x| ≤ lam) :
    softThreshold lam x = 0 := by
  have ⟨h1, h2⟩ := abs_le.mp hx
  rw [softThreshold_def, max_eq_right (by linarith), max_eq_right (by linarith), sub_self]

/-- At `x = 0` with `0 ≤ lam`, `softThreshold lam 0 = 0`. -/
theorem softThreshold_zero_right_of_nonneg {lam : ℝ} (hlam : 0 ≤ lam) :
    softThreshold lam 0 = 0 :=
  softThreshold_of_abs_le (by simpa using hlam)

/-- Zero-set characterization: for `0 ≤ lam`, `softThreshold lam x = 0 ↔ |x| ≤ lam`. -/
theorem softThreshold_eq_zero_iff {lam x : ℝ} (hlam : 0 ≤ lam) :
    softThreshold lam x = 0 ↔ |x| ≤ lam := by
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    have hne : x ≠ 0 := by
      intro h0; subst h0; rw [abs_zero] at hnot; linarith
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · rw [abs_of_neg hneg] at hnot
      rw [softThreshold_of_le_neg hlam (by linarith)] at h
      linarith
    · rw [abs_of_pos hpos] at hnot
      rw [softThreshold_of_ge hlam (by linarith)] at h
      linarith
  · exact softThreshold_of_abs_le

/-- Positivity characterization: for `0 ≤ lam`, `0 < softThreshold lam x ↔ lam < x`. -/
theorem softThreshold_pos_iff {lam x : ℝ} (hlam : 0 ≤ lam) :
    0 < softThreshold lam x ↔ lam < x := by
  constructor
  · intro h
    by_contra hle
    push Not at hle
    rcases le_total (-lam) x with hmid | hlow
    · rw [softThreshold_of_abs_le (abs_le.mpr ⟨hmid, hle⟩)] at h
      exact lt_irrefl 0 h
    · rw [softThreshold_of_le_neg hlam hlow] at h
      linarith
  · intro hx
    rw [softThreshold_of_ge hlam hx.le]
    linarith

/-- Monotonicity of `softThreshold lam` in its second argument. -/
theorem monotone_softThreshold (lam : ℝ) : Monotone (softThreshold lam) := by
  intro x y hxy
  rw [softThreshold_def, softThreshold_def]
  have h1 : max (x - lam) 0 ≤ max (y - lam) 0 := max_le_max_right 0 (by linarith)
  have h2 : max (-y - lam) 0 ≤ max (-x - lam) 0 := max_le_max_right 0 (by linarith)
  linarith

/-- Nonexpansiveness: for `0 ≤ lam`, `|softThreshold lam x - softThreshold lam y| ≤ |x - y|`. -/
theorem abs_softThreshold_sub_softThreshold_le {lam : ℝ} (hlam : 0 ≤ lam) (x y : ℝ) :
    |softThreshold lam x - softThreshold lam y| ≤ |x - y| := by
  have hsub_mono : ∀ a b : ℝ, a ≤ b →
      softThreshold lam b - softThreshold lam a ≤ b - a := by
    intro a b hab
    have hsplit : ∀ t : ℝ, softThreshold lam t =
        if lam ≤ t then t - lam else if t ≤ -lam then t + lam else 0 := by
      intro t
      split_ifs with h1 h2
      · exact softThreshold_of_ge hlam h1
      · exact softThreshold_of_le_neg hlam h2
      · exact softThreshold_of_abs_le (abs_le.mpr ⟨by linarith, by linarith⟩)
    rw [hsplit b, hsplit a]
    split_ifs <;> linarith
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm, abs_sub_comm x y,
      abs_of_nonneg (sub_nonneg.mpr (monotone_softThreshold lam hxy)),
      abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hsub_mono x y hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr (monotone_softThreshold lam hyx)),
      abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hsub_mono y x hyx

/-- Scalar proximal characterization: for `0 ≤ lam`, `u = softThreshold lam w` if and only if
`u` minimizes `z ↦ (1 / 2) * (w - z) ^ 2 + lam * |z|`. -/
theorem proximal_le_forall_iff_eq_softThreshold {lam : ℝ} (hlam : 0 ≤ lam) (w u : ℝ) :
    (∀ z : ℝ, (1 / 2 : ℝ) * (w - u) ^ 2 + lam * |u| ≤
        (1 / 2 : ℝ) * (w - z) ^ 2 + lam * |z|) ↔ u = softThreshold lam w := by
  have hmin : ∀ z : ℝ,
      (1 / 2 : ℝ) * (w - softThreshold lam w) ^ 2 + lam * |softThreshold lam w| ≤
        (1 / 2 : ℝ) * (w - z) ^ 2 + lam * |z| := by
    intro z
    by_cases hhi : lam ≤ w
    · rw [softThreshold_of_ge hlam hhi, abs_of_nonneg (by linarith)]
      have hz : z ≤ |z| := le_abs_self z
      nlinarith [sq_nonneg (z - (w - lam))]
    · by_cases hlo : w ≤ -lam
      · rw [softThreshold_of_le_neg hlam hlo, abs_of_nonpos (by linarith)]
        have hz : -z ≤ |z| := neg_le_abs z
        nlinarith [sq_nonneg (z - (w + lam))]
      · rw [softThreshold_of_abs_le (abs_le.mpr ⟨by linarith, by linarith⟩),
          sub_zero, abs_zero, mul_zero, add_zero]
        have h1 : w * z ≤ |w| * |z| := by rw [← abs_mul]; exact le_abs_self _
        have hw : |w| ≤ lam := abs_le.mpr ⟨by linarith, by linarith⟩
        have h2 : |w| * |z| ≤ lam * |z| := mul_le_mul_of_nonneg_right hw (abs_nonneg z)
        nlinarith [sq_nonneg z]
  constructor
  · intro hu
    have h1 := hu (softThreshold lam w)
    have h2 := hmin u
    set s := softThreshold lam w
    have hmid := hu ((u + s) / 2)
    have hconv_abs : |((u + s) / 2)| ≤ (|u| + |s|) / 2 := by
      have h2abs : |(2 : ℝ)| = 2 := abs_of_pos (by norm_num)
      have htri := abs_add_le (u / 2) (s / 2)
      rw [abs_div, abs_div, h2abs] at htri
      have heq : (u + s) / 2 = u / 2 + s / 2 := by ring
      rw [heq]
      linarith
    have hsq : (w - (u + s) / 2) ^ 2 =
        ((w - u) ^ 2 + (w - s) ^ 2) / 2 - (u - s) ^ 2 / 4 := by ring
    have hmul := mul_le_mul_of_nonneg_left hconv_abs hlam
    have hsq0 : (u - s) ^ 2 ≤ 0 := by linarith
    have hzero : u - s = 0 := by nlinarith
    linarith
  · rintro rfl
    exact hmin

/-- Quadratic growth at a minimizer of a `μ`-strongly convex function on a convex set `D`:
`μ / 2 * ‖x - xStar‖ ^ 2 ≤ φ x - φ xStar`. -/
theorem strongConvexOn_half_mul_norm_sub_sq_le_of_isMinOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {D : Set E} {μ : ℝ} {φ : E → ℝ} (hφ : StrongConvexOn D μ φ)
    {xStar : E} (hxStar : xStar ∈ D) (hmin : IsMinOn φ D xStar) {x : E} (hx : x ∈ D) :
    μ / 2 * ‖x - xStar‖ ^ 2 ≤ φ x - φ xStar := by
  have hsc : ∀ t : ℝ, 0 < t → t < 1 →
      (1 - t) * (μ / 2 * ‖x - xStar‖ ^ 2) ≤ φ x - φ xStar := by
    intro t ht0 ht1
    have hmem : t • x + (1 - t) • xStar ∈ D :=
      hφ.1 hx hxStar ht0.le (sub_nonneg.mpr ht1.le) (add_sub_cancel t 1)
    have hmin_le : φ xStar ≤ φ (t • x + (1 - t) • xStar) := hmin hmem
    have hineq := hφ.2 hx hxStar ht0.le (sub_nonneg.mpr ht1.le) (add_sub_cancel t 1)
    simp only [smul_eq_mul] at hineq
    have h1 : t * (1 - t) * (μ / 2 * ‖x - xStar‖ ^ 2) ≤ t * (φ x - φ xStar) := by linarith
    exact le_of_mul_le_mul_left (by linarith) ht0
  by_contra hlt
  push Not at hlt
  set M := μ / 2 * ‖x - xStar‖ ^ 2
  set δ := M - (φ x - φ xStar)
  have hδ : 0 < δ := sub_pos.mpr hlt
  by_cases hpos : M ≤ 0
  · have hmin0 : φ xStar ≤ φ x := hmin hx
    linarith
  · push Not at hpos
    set t := min (1 / 2 : ℝ) (δ / (2 * M))
    have ht0 : 0 < t := lt_min (by norm_num) (div_pos hδ (by linarith))
    have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have ht_le : t ≤ δ / (2 * M) := min_le_right _ _
    have ht_mul : t * M ≤ δ / 2 := by
      have h := (le_div_iff₀ (by linarith : 0 < 2 * M)).mp ht_le
      linarith
    have hbound : (1 - t) * M ≤ φ x - φ xStar := hsc t ht0 ht1
    have hexp : (1 - t) * M = M - t * M := by ring
    linarith

end

end Papers.arxiv_2602_21138
