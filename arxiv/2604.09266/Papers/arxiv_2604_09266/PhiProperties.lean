module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Shobhit Kumar, "The
   second and third Hankel determinants for starlike MA--Minda subclass associated to quadratic
   polynomials", arXiv:2604.09266, https://arxiv.org/abs/2604.09266. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnivalentFunctions.Starlike

/-!
# Properties of the Quadratic Ma–Minda Symbol $\varphi(z) = 1 + z + \frac{m}{n} z^2$

This module formalizes Section 2 of Allu and Kumar (`arXiv:2604.09266`), establishing the
Ma–Minda properties of the quadratic polynomial $\varphi(z) = 1 + z + a z^2$ (for real
$a \ge 0$, specialized to $a = m / n$ with positive integers $m, n$): normalization, symmetry
with respect to the real axis, univalence on the unit disc `Metric.ball (0 : ℂ) 1` if and only if
`a ≤ 1 / 2` (`2 * m ≤ n`), starlikeness with respect to `1` if and only if `a ≤ 1 / 2`
(`2 * m ≤ n`), and strict positivity of the real part on `Metric.ball (0 : ℂ) 1` if and only if
`a ≤ (2 + Real.sqrt 2) / 4`.

## Main declarations

- `Papers.arxiv_2604_09266.quadPhi`, `Papers.arxiv_2604_09266.ratQuadPhi`: the quadratic
  symbols $z \mapsto 1 + z + a z^2$ and $z \mapsto 1 + z + (m / n) z^2$.
- `Papers.arxiv_2604_09266.quadPhi_zero`, `Papers.arxiv_2604_09266.deriv_quadPhi_zero`,
  `Papers.arxiv_2604_09266.quadPhi_conj`: normalization and real-axis symmetry.
- `Papers.arxiv_2604_09266.injOn_quadPhi_ball_iff`,
  `Papers.arxiv_2604_09266.injOn_ratQuadPhi_ball_iff`: univalence characterization on the open
  unit disc.
- `Papers.arxiv_2604_09266.isStarlikeOfOrder_zero_quadPhi_sub_one_iff`,
  `Papers.arxiv_2604_09266.isStarlikeOfOrder_zero_ratQuadPhi_sub_one_iff`: starlikeness with
  respect to `1` on the open unit disc.
- `Papers.arxiv_2604_09266.forall_ball_re_quadPhi_pos_iff`,
  `Papers.arxiv_2604_09266.forall_ball_re_ratQuadPhi_pos_iff`,
  `Papers.arxiv_2604_09266.isNormalizedCaratheodory_quadPhi`,
  `Papers.arxiv_2604_09266.isNormalizedCaratheodory_ratQuadPhi`: positive-real-part boundary
  characterization and Ma–Minda Carathéodory membership.
- `Papers.arxiv_2604_09266.isStarlikeOfOrder_zero_of_isMaMindaStarlike_ratQuadPhi`,
  `Papers.arxiv_2604_09266.isSchlicht_of_isMaMindaStarlike_ratQuadPhi`: univalence and
  starlikeness of the associated Ma–Minda starlike class $\mathcal{S}^*(\varphi)$.

## Source correspondence

In `Gen_Bern_Starlike.tex`
(`\section{Certain properties of the \varphi(z)}`):
- Lines 246–248: `quadPhi_zero`, `deriv_quadPhi_zero`, `quadPhi_conj`, `mem_image_quadPhi_conj`.
- Lines 248–335: `injOn_quadPhi_ball_iff`, `injOn_ratQuadPhi_ball_iff`.
- Lines 336–422: `isStarlikeOfOrder_zero_quadPhi_sub_one_iff`,
  `isStarlikeOfOrder_zero_ratQuadPhi_sub_one_iff`.
- Lines 423–545: `forall_ball_re_quadPhi_pos_iff`, `forall_ball_re_ratQuadPhi_pos_iff`,
  `isNormalizedCaratheodory_quadPhi`, `isNormalizedCaratheodory_ratQuadPhi`,
  `isStarlikeOfOrder_zero_of_isMaMindaStarlike_ratQuadPhi`,
  `isSchlicht_of_isMaMindaStarlike_ratQuadPhi`.

## Formalization Notes

None.
-/

public section

open Complex Metric Set

namespace Papers.arxiv_2604_09266

/-! ### Definition, normalization, and symmetry -/

/-- The real-parameter quadratic Ma–Minda symbol $\varphi_a(z) = 1 + z + a z^2$. -/
noncomputable def quadPhi (a : ℝ) (z : ℂ) : ℂ :=
  1 + z + (a : ℂ) * z ^ 2

/-- Definitional unfolding of `quadPhi`. -/
theorem quadPhi_def (a : ℝ) : quadPhi a = fun z ↦ 1 + z + (a : ℂ) * z ^ 2 := by
  ext z
  rw [quadPhi]

/-- Pointwise evaluation formula for `quadPhi`. -/
theorem quadPhi_apply (a : ℝ) (z : ℂ) : quadPhi a z = 1 + z + (a : ℂ) * z ^ 2 := by
  rw [quadPhi]

/-- Normalization at the origin: `quadPhi a 0 = 1`. -/
@[simp]
theorem quadPhi_zero (a : ℝ) : quadPhi a 0 = 1 := by
  simp [quadPhi_apply]

/-- Derivative formula for `quadPhi`: `deriv (quadPhi a) z = 1 + 2 * a * z`. -/
theorem deriv_quadPhi (a : ℝ) (z : ℂ) : deriv (quadPhi a) z = 1 + 2 * (a : ℂ) * z := by
  have hd : HasDerivAt (quadPhi a) (1 + 2 * (a : ℂ) * z) z := by
    rw [quadPhi_def]
    have h1 : HasDerivAt (fun w : ℂ ↦ 1 + w) 1 z := by
      simpa using (hasDerivAt_id' z).const_add (1 : ℂ)
    have h2 : HasDerivAt (fun w : ℂ ↦ (a : ℂ) * w ^ 2) ((a : ℂ) * (2 * z)) z := by
      simpa using ((hasDerivAt_id' z).pow 2).const_mul (a : ℂ)
    exact (h1.fun_add h2).congr_deriv (by ring)
  exact hd.deriv

/-- Derivative normalization at the origin: `deriv (quadPhi a) 0 = 1`. -/
@[simp]
theorem deriv_quadPhi_zero (a : ℝ) : deriv (quadPhi a) 0 = 1 := by
  rw [deriv_quadPhi, mul_zero, add_zero]

/-- `quadPhi a` is complex differentiable everywhere on `ℂ`. -/
theorem differentiable_quadPhi (a : ℝ) : Differentiable ℂ (quadPhi a) := by
  rw [quadPhi_def]
  fun_prop

/-- `quadPhi a` is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_quadPhi (a : ℝ) : DifferentiableOn ℂ (quadPhi a) (Metric.ball 0 1) :=
  (differentiable_quadPhi a).differentiableOn

/-- Real-axis symmetry of `quadPhi a`: `quadPhi a (starRingEnd ℂ z) = starRingEnd ℂ (quadPhi a z)`.
-/
theorem quadPhi_conj (a : ℝ) (z : ℂ) :
    quadPhi a (starRingEnd ℂ z) = starRingEnd ℂ (quadPhi a z) := by
  simp [quadPhi_apply, map_add, map_mul, map_pow, conj_ofReal]

/-- The image of `Metric.ball (0 : ℂ) 1` under `quadPhi a` is symmetric with respect to the real
axis. -/
theorem mem_image_quadPhi_conj {a : ℝ} {w : ℂ} (hw : w ∈ quadPhi a '' Metric.ball 0 1) :
    starRingEnd ℂ w ∈ quadPhi a '' Metric.ball 0 1 := by
  obtain ⟨z, hz, rfl⟩ := hw
  refine ⟨starRingEnd ℂ z, ?_, quadPhi_conj a z⟩
  simpa [mem_ball_zero_iff] using hz

/-- The rational quadratic Ma–Minda symbol $\varphi_{m,n}(z) = 1 + z + \frac{m}{n} z^2$. -/
noncomputable def ratQuadPhi (m n : ℕ) (z : ℂ) : ℂ :=
  quadPhi ((m : ℝ) / n) z

/-- Definitional unfolding of `ratQuadPhi`. -/
theorem ratQuadPhi_def (m n : ℕ) : ratQuadPhi m n = quadPhi ((m : ℝ) / n) := by
  ext z
  rw [ratQuadPhi]

/-- Pointwise evaluation formula for `ratQuadPhi`. -/
theorem ratQuadPhi_apply (m n : ℕ) (z : ℂ) :
    ratQuadPhi m n z = 1 + z + (((m : ℝ) / n : ℝ) : ℂ) * z ^ 2 := by
  rw [ratQuadPhi, quadPhi_apply]

/-- Normalization at the origin: `ratQuadPhi m n 0 = 1`. -/
@[simp]
theorem ratQuadPhi_zero (m n : ℕ) : ratQuadPhi m n 0 = 1 := by
  rw [ratQuadPhi_def, quadPhi_zero]

/-- Derivative normalization at the origin: `deriv (ratQuadPhi m n) 0 = 1`. -/
@[simp]
theorem deriv_ratQuadPhi_zero (m n : ℕ) : deriv (ratQuadPhi m n) 0 = 1 := by
  rw [ratQuadPhi_def, deriv_quadPhi_zero]

/-- `ratQuadPhi m n` is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_ratQuadPhi (m n : ℕ) :
    DifferentiableOn ℂ (ratQuadPhi m n) (Metric.ball 0 1) :=
  differentiableOn_quadPhi ((m : ℝ) / n)

/-! ### Univalence on the open unit disc -/

private lemma quadPhi_sub_eq (a : ℝ) (z₁ z₂ : ℂ) :
    quadPhi a z₁ - quadPhi a z₂ = (z₁ - z₂) * (1 + (a : ℂ) * (z₁ + z₂)) := by
  simp only [quadPhi_apply]
  ring

/-- Characterization of univalence of `quadPhi a` on `Metric.ball (0 : ℂ) 1` for real `a ≥ 0`:
`quadPhi a` is injective on the unit disc if and only if `a ≤ 1 / 2`. -/
theorem injOn_quadPhi_ball_iff {a : ℝ} (ha : 0 ≤ a) :
    Set.InjOn (quadPhi a) (Metric.ball 0 1) ↔ a ≤ 1 / 2 := by
  constructor
  · intro hinj
    by_contra hgt
    have ha_gt : 1 / 2 < a := lt_of_not_ge hgt
    have ha_pos : 0 < a := by linarith
    let c : ℝ := -(1 / (2 * a))
    have hc_abs : |c| = 1 / (2 * a) := by
      dsimp only [c]
      rw [abs_neg, abs_of_pos (by positivity)]
    have hc_lt : |c| < 1 := by
      rw [hc_abs, div_lt_one (by positivity)]
      linarith
    let ε : ℝ := (1 - |c|) / 2
    have hε_pos : 0 < ε := by dsimp only [ε]; linarith
    let z₁ : ℂ := ((c + ε : ℝ) : ℂ)
    let z₂ : ℂ := ((c - ε : ℝ) : ℂ)
    have hz₁_mem : z₁ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      have htri : |c + ε| ≤ |c| + |ε| := abs_add_le c ε
      rw [abs_of_pos hε_pos] at htri
      dsimp only [ε] at htri
      linarith
    have hz₂_mem : z₂ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      have htri : |c - ε| ≤ |c| + |ε| := abs_sub c ε
      rw [abs_of_pos hε_pos] at htri
      dsimp only [ε] at htri
      linarith
    have hsum : (1 : ℂ) + (a : ℂ) * (z₁ + z₂) = 0 := by
      dsimp only [z₁, z₂, c]
      push_cast
      field_simp [ha_pos.ne']
      ring
    have heq : quadPhi a z₁ = quadPhi a z₂ := by
      rw [← sub_eq_zero, quadPhi_sub_eq, hsum, mul_zero]
    have hne : z₁ ≠ z₂ := by
      intro hz
      have hre := congrArg Complex.re hz
      dsimp only [z₁, z₂, Complex.ofReal_re] at hre
      linarith
    exact hne (hinj hz₁_mem hz₂_mem heq)
  · intro ha_le z₁ hz₁ z₂ hz₂ heq
    have hmul : (z₁ - z₂) * (1 + (a : ℂ) * (z₁ + z₂)) = 0 := by
      rw [← quadPhi_sub_eq, heq, sub_self]
    rcases mul_eq_zero.mp hmul with hdiff | hfac
    · exact sub_eq_zero.mp hdiff
    · have hnorm_lt : ‖(a : ℂ) * (z₁ + z₂)‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha]
        have hz_sum : ‖z₁ + z₂‖ < 2 := by
          have h1 : ‖z₁‖ < 1 := mem_ball_zero_iff.mp hz₁
          have h2 : ‖z₂‖ < 1 := mem_ball_zero_iff.mp hz₂
          exact (norm_add_le z₁ z₂).trans_lt (by linarith)
        have hnonneg : 0 ≤ ‖z₁ + z₂‖ := norm_nonneg _
        nlinarith
      have hne : (1 : ℂ) + (a : ℂ) * (z₁ + z₂) ≠ 0 := by
        intro h0
        have heq1 : (a : ℂ) * (z₁ + z₂) = -1 := by linear_combination h0
        rw [heq1, norm_neg, norm_one] at hnorm_lt
        exact lt_irrefl (1 : ℝ) hnorm_lt
      exact absurd hfac hne

/-- Univalence of `ratQuadPhi m n` on `Metric.ball (0 : ℂ) 1`: for `0 < n`, `ratQuadPhi m n` is
injective on the open unit disc if and only if `2 * m ≤ n`. -/
theorem injOn_ratQuadPhi_ball_iff {m n : ℕ} (hn : 0 < n) :
    Set.InjOn (ratQuadPhi m n) (Metric.ball 0 1) ↔ 2 * m ≤ n := by
  have hnonneg : (0 : ℝ) ≤ (m : ℝ) / n := by positivity
  rw [ratQuadPhi_def, injOn_quadPhi_ball_iff hnonneg]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [div_le_iff₀ hn_pos]
  constructor <;> intro h
  · have h' : (2 * m : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast h'
  · have h' : (2 * m : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
    linarith

/-! ### Starlikeness with respect to `1` -/

private lemma dslope_quadPhi_sub_one (a : ℝ) (z : ℂ) :
    dslope (fun w ↦ quadPhi a w - 1) 0 z = 1 + (a : ℂ) * z := by
  by_cases hz : z = 0
  · subst hz
    rw [dslope_same]
    have hd : HasDerivAt (fun w ↦ quadPhi a w - 1) 1 0 := by
      rw [show (fun w ↦ quadPhi a w - 1) = fun w ↦ w + (a : ℂ) * w ^ 2 by
        ext w; rw [quadPhi_apply]; ring]
      have h1 : HasDerivAt (fun w : ℂ ↦ w) 1 0 := hasDerivAt_id' 0
      have h2 : HasDerivAt (fun w : ℂ ↦ (a : ℂ) * w ^ 2) 0 0 := by
        simpa using ((hasDerivAt_id' (0 : ℂ)).pow 2).const_mul (a : ℂ)
      simpa using h1.fun_add h2
    rw [hd.deriv, mul_zero, add_zero]
  · rw [dslope_of_ne _ hz, slope_def_field]
    simp only [quadPhi_apply, sub_zero]
    field_simp [hz]
    ring

private lemma logDerivNormalized_quadPhi_sub_one (a : ℝ) {z : ℂ}
    (hden : (1 : ℂ) + (a : ℂ) * z ≠ 0) :
    logDerivNormalized (fun w ↦ quadPhi a w - 1) z =
      (1 + 2 * (a : ℂ) * z) / (1 + (a : ℂ) * z) := by
  have hd_eq : dslope (fun w ↦ quadPhi a w - 1) 0 = fun w ↦ 1 + (a : ℂ) * w :=
    funext (dslope_quadPhi_sub_one a)
  have hderiv : deriv (dslope (fun w ↦ quadPhi a w - 1) 0) z = (a : ℂ) := by
    rw [hd_eq]
    have hd : HasDerivAt (fun w : ℂ ↦ 1 + (a : ℂ) * w) (a : ℂ) z := by
      simpa using ((hasDerivAt_id' z).const_mul (a : ℂ)).const_add 1
    exact hd.deriv
  have hden' : (1 : ℂ) + z * (a : ℂ) ≠ 0 := by
    simpa [mul_comm] using hden
  rw [logDerivNormalized_def, hderiv, hd_eq]
  field_simp [hden, hden']
  ring

/-- Characterization of starlikeness of `quadPhi a` with respect to `quadPhi a 0 = 1`: for real
`a ≥ 0`, `z ↦ quadPhi a z - 1` is starlike of order `0` on `Metric.ball (0 : ℂ) 1` if and only if
`a ≤ 1 / 2`. -/
theorem isStarlikeOfOrder_zero_quadPhi_sub_one_iff {a : ℝ} (ha : 0 ≤ a) :
    IsStarlikeOfOrder 0 (fun z ↦ quadPhi a z - 1) ↔ a ≤ 1 / 2 := by
  have hnorm : IsNormalizedHolomorphicOn (Metric.ball 0 1) (fun z ↦ quadPhi a z - 1) := by
    refine isNormalizedHolomorphicOn_iff.mpr ⟨?_, by simp [quadPhi_zero], ?_⟩
    · exact ((differentiableOn_quadPhi a).sub (differentiableOn_const 1))
    · have hd : HasDerivAt (fun w ↦ quadPhi a w - 1) 1 0 := by
        rw [show (fun w ↦ quadPhi a w - 1) = fun w ↦ w + (a : ℂ) * w ^ 2 by
          ext w; rw [quadPhi_apply]; ring]
        simpa using (hasDerivAt_id' (0 : ℂ)).fun_add
          (((hasDerivAt_id' (0 : ℂ)).pow 2).const_mul (a : ℂ))
      exact hd.deriv
  constructor
  · intro hstar
    by_contra hgt
    have ha_gt : 1 / 2 < a := lt_of_not_ge hgt
    have ha_pos : 0 < a := by linarith
    let r : ℝ := (1 / (2 * a) + min 1 (1 / a)) / 2
    have hlo_lt : 1 / (2 * a) < min 1 (1 / a) := by
      refine lt_min ?_ ?_
      · rw [div_lt_one (by positivity)]; linarith
      · exact div_lt_div_of_pos_left zero_lt_one (by positivity) (by linarith)
    have hr_lo : 1 / (2 * a) < r := by dsimp only [r]; linarith
    have hr_hi : r < min 1 (1 / a) := by dsimp only [r]; linarith
    have hr_pos : 0 < r := lt_trans (by positivity) hr_lo
    have hr_lt_one : r < 1 := hr_hi.trans_le (min_le_left _ _)
    have hr_lt_inv : r < 1 / a := hr_hi.trans_le (min_le_right _ _)
    have hz_mem : ((-r : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_neg,
        abs_of_pos hr_pos]
      exact hr_lt_one
    have hre_pos : 0 < (logDerivNormalized (fun w ↦ quadPhi a w - 1) ((-r : ℝ) : ℂ)).re :=
      (isStarlikeOfOrder_iff.mp hstar).2.2 ((-r : ℝ) : ℂ) hz_mem
    have hden_pos : 0 < 1 - a * r := by
      have : a * r < 1 := (lt_div_iff₀' ha_pos).mp hr_lt_inv
      linarith
    have hden_ne : (1 : ℂ) + (a : ℂ) * ((-r : ℝ) : ℂ) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, zero_re] at hre
      linarith
    have hnum_neg : 1 - 2 * a * r < 0 := by
      have : 1 < 2 * a * r := by
        have h1 := (div_lt_iff₀' (show 0 < 2 * a by positivity)).mp hr_lo
        linarith
      linarith
    have hval : (logDerivNormalized (fun w ↦ quadPhi a w - 1) ((-r : ℝ) : ℂ)).re =
        (1 - 2 * a * r) / (1 - a * r) := by
      rw [logDerivNormalized_quadPhi_sub_one a hden_ne]
      have hcast : ((1 + 2 * (a : ℂ) * ((-r : ℝ) : ℂ)) /
          (1 + (a : ℂ) * ((-r : ℝ) : ℂ))) =
          (((1 - 2 * a * r) / (1 - a * r) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hcast, Complex.ofReal_re]
    rw [hval] at hre_pos
    have hneg : (1 - 2 * a * r) / (1 - a * r) < 0 := div_neg_of_neg_of_pos hnum_neg hden_pos
    linarith
  · intro ha_le
    have hdslope_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1,
        dslope (fun w ↦ quadPhi a w - 1) 0 z ≠ 0 := fun z hz ↦ by
      rw [dslope_quadPhi_sub_one]
      have hw : ‖(a : ℂ) * z‖ < 1 / 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha]
        have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · simp
        · exact (mul_lt_mul_of_pos_left hz1 ha_pos).trans_le (by linarith)
      intro h0
      have heq : (a : ℂ) * z = -1 := by linear_combination h0
      rw [heq, norm_neg, norm_one] at hw
      linarith
    refine isStarlikeOfOrder_iff.mpr ⟨hnorm, hdslope_ne, fun z hz ↦ ?_⟩
    let w : ℂ := (a : ℂ) * z
    have hw_lt : ‖w‖ < 1 / 2 := by
      dsimp only [w]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha]
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · simp
      · exact (mul_lt_mul_of_pos_left hz1 ha_pos).trans_le (by linarith)
    have h1w_pos : 0 < 1 - ‖w‖ := by linarith
    have h1w_norm_pos : 0 < ‖1 + w‖ := by
      have h1 : 1 - ‖w‖ ≤ ‖1 + w‖ := by
        have := norm_sub_norm_le (1 : ℂ) (-w)
        simpa [sub_neg_eq_add, norm_one, norm_neg] using this
      linarith
    have h1w_ne : 1 + w ≠ 0 := norm_pos_iff.mp h1w_norm_pos
    have hden_ne : (1 : ℂ) + (a : ℂ) * z ≠ 0 := by simpa [w] using h1w_ne
    rw [logDerivNormalized_quadPhi_sub_one a hden_ne]
    have hsplit : (1 + 2 * (a : ℂ) * z) / (1 + (a : ℂ) * z) = 1 + w / (1 + w) := by
      rw [show 2 * (a : ℂ) * z = 2 * w by dsimp only [w]; ring,
        show (a : ℂ) * z = w from rfl]
      field_simp [h1w_ne]
      ring
    have hquot_lt : ‖w / (1 + w)‖ < 1 := by
      rw [norm_div, div_lt_one h1w_norm_pos]
      have h1 : 1 - ‖w‖ ≤ ‖1 + w‖ := by
        have := norm_sub_norm_le (1 : ℂ) (-w)
        simpa [sub_neg_eq_add, norm_one, norm_neg] using this
      linarith
    have hre_lt : -(w / (1 + w)).re < 1 := by
      calc
        -(w / (1 + w)).re ≤ |(w / (1 + w)).re| := neg_le_abs _
        _ ≤ ‖w / (1 + w)‖ := Complex.abs_re_le_norm _
        _ < 1 := hquot_lt
    rw [hsplit, add_re, one_re]
    linarith

/-- Characterization of starlikeness of `ratQuadPhi m n` with respect to `1`: for `0 < n`,
`z ↦ ratQuadPhi m n z - 1` is starlike of order `0` on `Metric.ball (0 : ℂ) 1` if and only if
`2 * m ≤ n`. -/
theorem isStarlikeOfOrder_zero_ratQuadPhi_sub_one_iff {m n : ℕ} (hn : 0 < n) :
    IsStarlikeOfOrder 0 (fun z ↦ ratQuadPhi m n z - 1) ↔ 2 * m ≤ n := by
  have hnonneg : (0 : ℝ) ≤ (m : ℝ) / n := by positivity
  rw [show (fun z ↦ ratQuadPhi m n z - 1) = fun z ↦ quadPhi ((m : ℝ) / n) z - 1 from rfl,
    isStarlikeOfOrder_zero_quadPhi_sub_one_iff hnonneg]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [div_le_iff₀ hn_pos]
  constructor <;> intro h
  · have h' : (2 * m : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast h'
  · have h' : (2 * m : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
    linarith

/-! ### Positivity of `Re φ(z)` and Ma–Minda properties -/

private lemma re_quadPhi_eq (a : ℝ) (z : ℂ) :
    (quadPhi a z).re = 1 + z.re + a * (z.re ^ 2 - z.im ^ 2) := by
  simp only [quadPhi_apply, add_re, one_re, mul_re, ofReal_re, ofReal_im, sq, zero_mul, sub_zero,
    mul_im]

private lemma quadPoly_min_ge_zero_iff {a : ℝ} (ha : 0 < a) :
    (∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ 2 * a * x ^ 2 + x + 1 - a) ↔
      a ≤ (2 + Real.sqrt 2) / 4 := by
  have hsqrt_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcrit : ∀ x : ℝ,
      2 * a * x ^ 2 + x + 1 - a =
        2 * a * (x + 1 / (4 * a)) ^ 2 + (1 - a - 1 / (8 * a)) := fun x ↦ by
    field_simp [ha.ne']
    ring
  have hq_quad : 8 * a * (1 - a - 1 / (8 * a)) =
      -(8 * (a - (2 - Real.sqrt 2) / 4) * (a - (2 + Real.sqrt 2) / 4)) := by
    field_simp [ha.ne']
    nlinarith [hsqrt_sq]
  constructor
  · intro hall
    by_contra hgt
    have ha_gt : (2 + Real.sqrt 2) / 4 < a := lt_of_not_ge hgt
    have hsqrt_lo : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    have ha_quarter : 1 / 4 < a := by linarith
    let x₀ : ℝ := -(1 / (4 * a))
    have hx₀_mem : x₀ ∈ Set.Icc (-1 : ℝ) 1 := by
      refine ⟨?_, ?_⟩
      · have : 1 ≤ 4 * a := by linarith
        have : 1 / (4 * a) ≤ 1 := div_le_one_of_le₀ this (by positivity)
        dsimp only [x₀]; linarith
      · dsimp only [x₀]; linarith [show 0 ≤ 1 / (4 * a) by positivity]
    have hx₀_nonneg := hall x₀ hx₀_mem
    have hx₀_val : 2 * a * x₀ ^ 2 + x₀ + 1 - a = 1 - a - 1 / (8 * a) := by
      rw [hcrit x₀]
      have hz : x₀ + 1 / (4 * a) = 0 := by dsimp only [x₀]; ring
      rw [hz, sq, mul_zero, mul_zero, zero_add]
    rw [hx₀_val] at hx₀_nonneg
    have hmul : 0 ≤ 8 * a * (1 - a - 1 / (8 * a)) := mul_nonneg (by positivity) hx₀_nonneg
    rw [hq_quad] at hmul
    have hlo : 0 < a - (2 - Real.sqrt 2) / 4 := by linarith [Real.sqrt_nonneg 2]
    have hhi : 0 < a - (2 + Real.sqrt 2) / 4 := sub_pos.mpr ha_gt
    nlinarith
  · intro ha_le x hx
    rcases le_or_gt a (1 / 4) with ha14 | ha14
    · have hid : 2 * a * x ^ 2 + x + 1 - a =
          2 * a * (x + 1) ^ 2 + (1 - 4 * a) * (x + 1) + a := by ring
      have hx1 : 0 ≤ x + 1 := by linarith [hx.1]
      have h14a : 0 ≤ 1 - 4 * a := by linarith
      rw [hid]
      nlinarith [sq_nonneg (x + 1)]
    · rw [hcrit x]
      have hmin : 0 ≤ 1 - a - 1 / (8 * a) := by
        have hfac : 0 ≤ -(8 * (a - (2 - Real.sqrt 2) / 4) * (a - (2 + Real.sqrt 2) / 4)) := by
          have hsqrt_lo : (1 : ℝ) < Real.sqrt 2 := by
            rw [← Real.sqrt_one]
            exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
          have hlo : 0 ≤ a - (2 - Real.sqrt 2) / 4 := by linarith
          have hhi : a - (2 + Real.sqrt 2) / 4 ≤ 0 := sub_nonpos.mpr ha_le
          nlinarith
        rw [← hq_quad] at hfac
        exact nonneg_of_mul_nonneg_right hfac (by positivity)
      nlinarith [sq_nonneg (x + 1 / (4 * a))]

/-- Positive-real-part characterization of `quadPhi a` on `Metric.ball (0 : ℂ) 1` for `a > 0`:
`(∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (quadPhi a z).re) ↔ a ≤ (2 + Real.sqrt 2) / 4`. -/
theorem forall_ball_re_quadPhi_pos_iff {a : ℝ} (ha : 0 < a) :
    (∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (quadPhi a z).re) ↔ a ≤ (2 + Real.sqrt 2) / 4 := by
  constructor
  · intro hpos
    refine (quadPoly_min_ge_zero_iff ha).mp fun x hx ↦ ?_
    by_contra hlt
    have hx_neg : 2 * a * x ^ 2 + x + 1 - a < 0 := lt_of_not_ge hlt
    have hdiff : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    rcases eq_or_lt_of_le hdiff with h0 | hpos_diff
    · have hsq1 : x ^ 2 = 1 := by linarith
      have hx1 : x = 1 ∨ x = -1 := sq_eq_one_iff.mp hsq1
      rcases hx1 with rfl | rfl
      · linarith
      · linarith
    · let d : ℝ := 2 * a * x ^ 2 + x + 1 - a
      have hd_neg : d < 0 := hx_neg
      let y₀ : ℝ := Real.sqrt (1 - x ^ 2)
      have hy₀_sq : y₀ ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hpos_diff.le
      have hy₀_pos : 0 < y₀ := Real.sqrt_pos.mpr hpos_diff
      let δ : ℝ := min (y₀ / 2) ((-d) / (4 * a * y₀))
      have hδ_pos : 0 < δ := lt_min (by positivity) (div_pos (neg_pos.mpr hd_neg) (by positivity))
      let y : ℝ := y₀ - δ
      have hy_pos : 0 < y := by
        have : δ ≤ y₀ / 2 := min_le_left _ _
        dsimp only [y]; linarith
      have hy_lt : y < y₀ := by dsimp only [y]; linarith
      have hnorm_lt : x ^ 2 + y ^ 2 < 1 := by
        have h1 : y ^ 2 < y₀ ^ 2 := by nlinarith
        linarith
      let z : ℂ := ⟨x, y⟩
      have hz_mem : z ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff]
        have hsq : ‖z‖ ^ 2 < 1 := by
          rw [← normSq_eq_norm_sq, normSq_mk, ← sq, ← sq]
          exact hnorm_lt
        nlinarith [norm_nonneg z]
      have hre_z : 0 < (quadPhi a z).re := hpos z hz_mem
      rw [re_quadPhi_eq] at hre_z
      have hy2 : y ^ 2 = y₀ ^ 2 - 2 * y₀ * δ + δ ^ 2 := by dsimp only [y]; ring
      have hδ_hi : δ ≤ (-d) / (4 * a * y₀) := min_le_right _ _
      have h2ayδ : 2 * a * y₀ * δ ≤ (-d) / 2 := by
        have h1 := mul_le_mul_of_nonneg_left hδ_hi (by positivity : 0 ≤ 2 * a * y₀)
        have hsimp : 2 * a * y₀ * ((-d) / (4 * a * y₀)) = (-d) / 2 := by
          field_simp [ha.ne', hy₀_pos.ne']; ring
        linarith
      have hquad_neg : 1 + x + a * (x ^ 2 - y ^ 2) < 0 := by
        calc
          1 + x + a * (x ^ 2 - y ^ 2)
              = 1 + x + a * (x ^ 2 - (1 - x ^ 2 - 2 * y₀ * δ + δ ^ 2)) := by
                  rw [hy2, hy₀_sq]
          _ = d + 2 * a * y₀ * δ - a * δ ^ 2 := by dsimp only [d]; ring
          _ ≤ d + (-d) / 2 - 0 := by linarith [mul_nonneg ha.le (sq_nonneg δ)]
          _ = d / 2 := by ring
          _ < 0 := by linarith
      change 0 < 1 + x + a * (x ^ 2 - y ^ 2) at hre_z
      linarith
  · intro ha_le z hz
    have hnorm_lt : z.re ^ 2 + z.im ^ 2 < 1 := by
      have h1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      have hsq : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
      rwa [← normSq_eq_norm_sq, normSq_apply, ← sq, ← sq] at hsq
    have hx_mem : z.re ∈ Set.Icc (-1 : ℝ) 1 := by
      have habs : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
      have h1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      exact abs_le.mp (habs.trans h1.le)
    have hq_nonneg : 0 ≤ 2 * a * z.re ^ 2 + z.re + 1 - a :=
      (quadPoly_min_ge_zero_iff ha).mpr ha_le z.re hx_mem
    have hy_strict : z.im ^ 2 < 1 - z.re ^ 2 := by linarith
    rw [re_quadPhi_eq]
    nlinarith

/-- Positive-real-part characterization of `ratQuadPhi m n` on `Metric.ball (0 : ℂ) 1` for
positive integers `m, n`: `(∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (ratQuadPhi m n z).re) ↔
(m : ℝ) / n ≤ (2 + Real.sqrt 2) / 4`. -/
theorem forall_ball_re_ratQuadPhi_pos_iff {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (ratQuadPhi m n z).re) ↔
      (m : ℝ) / n ≤ (2 + Real.sqrt 2) / 4 :=
  forall_ball_re_quadPhi_pos_iff (div_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hn))

/-- For `0 ≤ a ≤ (2 + Real.sqrt 2) / 4` (in particular for `0 ≤ a ≤ 1 / 2`), `quadPhi a` belongs
to the normalized Carathéodory class `Complex.IsNormalizedCaratheodory`. -/
theorem isNormalizedCaratheodory_quadPhi {a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a ≤ (2 + Real.sqrt 2) / 4) : IsNormalizedCaratheodory (quadPhi a) := by
  refine isNormalizedCaratheodory_iff.mpr
    ⟨isCaratheodoryOnDisc_iff.mpr ⟨differentiableOn_quadPhi a, fun z hz ↦ ?_⟩, quadPhi_zero a⟩
  rcases eq_or_lt_of_le ha0 with rfl | ha_pos
  · have hre : |z.re| < 1 := (Complex.abs_re_le_norm z).trans_lt (mem_ball_zero_iff.mp hz)
    have h1 : -1 < z.re := (abs_lt.mp hre).1
    rw [re_quadPhi_eq]
    linarith
  · exact ((forall_ball_re_quadPhi_pos_iff ha_pos).mpr ha1 z hz).le

/-- Whenever `0 < n` and `2 * m ≤ n`, `ratQuadPhi m n` belongs to
`Complex.IsNormalizedCaratheodory`. -/
theorem isNormalizedCaratheodory_ratQuadPhi {m n : ℕ} (hn : 0 < n) (hmn : 2 * m ≤ n) :
    IsNormalizedCaratheodory (ratQuadPhi m n) := by
  have h0 : (0 : ℝ) ≤ (m : ℝ) / n := by positivity
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hhalf : (m : ℝ) / n ≤ 1 / 2 := by
    rw [div_le_iff₀ hn_pos]
    have h' : (2 * m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    linarith
  have hbound : (m : ℝ) / n ≤ (2 + Real.sqrt 2) / 4 := by
    linarith [Real.sqrt_nonneg 2]
  exact isNormalizedCaratheodory_quadPhi h0 hbound

/-- Every function in the Ma–Minda starlike class `IsMaMindaStarlike (ratQuadPhi m n)` with
`0 < n` and `2 * m ≤ n` is starlike of order `0`. -/
theorem isStarlikeOfOrder_zero_of_isMaMindaStarlike_ratQuadPhi {m n : ℕ} (hn : 0 < n)
    (hmn : 2 * m ≤ n) {f : ℂ → ℂ} (hf : IsMaMindaStarlike (ratQuadPhi m n) f) :
    IsStarlikeOfOrder 0 f :=
  hf.isStarlikeOfOrder_zero (isNormalizedCaratheodory_ratQuadPhi hn hmn)

/-- Every function in the Ma–Minda starlike class `IsMaMindaStarlike (ratQuadPhi m n)` with
`0 < n` and `2 * m ≤ n` is univalent (`Complex.IsSchlicht`) on `Metric.ball (0 : ℂ) 1`. -/
theorem isSchlicht_of_isMaMindaStarlike_ratQuadPhi {m n : ℕ} (hn : 0 < n) (hmn : 2 * m ≤ n)
    {f : ℂ → ℂ} (hf : IsMaMindaStarlike (ratQuadPhi m n) f) : IsSchlicht f :=
  hf.isSchlicht (isNormalizedCaratheodory_ratQuadPhi hn hmn)

/-- Real-axis symmetry of `ratQuadPhi m n`. -/
theorem ratQuadPhi_conj (m n : ℕ) (z : ℂ) :
    ratQuadPhi m n (starRingEnd ℂ z) = starRingEnd ℂ (ratQuadPhi m n z) := by
  rw [ratQuadPhi_def, quadPhi_conj]

/-- Symmetry of the image `ratQuadPhi m n '' Metric.ball (0 : ℂ) 1` with respect to the real axis.
-/
theorem mem_image_ratQuadPhi_conj {m n : ℕ} {w : ℂ}
    (hw : w ∈ ratQuadPhi m n '' Metric.ball 0 1) :
    starRingEnd ℂ w ∈ ratQuadPhi m n '' Metric.ball 0 1 := by
  rw [ratQuadPhi_def] at hw ⊢
  exact mem_image_quadPhi_conj hw

/-- Combined Ma–Minda characterization: for positive integers `m, n` with `2 * m ≤ n`,
`ratQuadPhi m n` satisfies `φ(0) = 1`, `φ'(0) > 0`, positive real part on `Metric.ball 0 1`,
univalence, starlikeness with respect to `1`, and real-axis symmetry. -/
theorem ratQuadPhi_maMinda_properties {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : 2 * m ≤ n) :
    ratQuadPhi m n 0 = 1 ∧
      0 < (deriv (ratQuadPhi m n) 0).re ∧
      (deriv (ratQuadPhi m n) 0).im = 0 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (ratQuadPhi m n z).re) ∧
      Set.InjOn (ratQuadPhi m n) (Metric.ball 0 1) ∧
      IsStarlikeOfOrder 0 (fun z ↦ ratQuadPhi m n z - 1) ∧
      (∀ w ∈ ratQuadPhi m n '' Metric.ball 0 1,
        starRingEnd ℂ w ∈ ratQuadPhi m n '' Metric.ball 0 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hle : (m : ℝ) / n ≤ (2 + Real.sqrt 2) / 4 := by
    have hhalf : (m : ℝ) / n ≤ 1 / 2 := by
      rw [div_le_iff₀ hn_pos]
      have h' : (2 * m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
      linarith
    linarith [Real.sqrt_nonneg 2]
  refine ⟨ratQuadPhi_zero m n, ?_, ?_, (forall_ball_re_ratQuadPhi_pos_iff hm hn).mpr hle,
    (injOn_ratQuadPhi_ball_iff hn).mpr hmn,
    (isStarlikeOfOrder_zero_ratQuadPhi_sub_one_iff hn).mpr hmn,
    fun _ hw ↦ mem_image_ratQuadPhi_conj hw⟩
  · rw [deriv_ratQuadPhi_zero]; norm_num
  · rw [deriv_ratQuadPhi_zero]; simp

end Papers.arxiv_2604_09266
