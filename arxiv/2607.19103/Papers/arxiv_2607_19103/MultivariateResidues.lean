module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damir Shamuratov, "Integral representations
   and asymptotic behaviors of the Multivariate Mittag-Leffler function", arXiv:2607.19103,
   https://arxiv.org/abs/2607.19103. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19103.MultivariateIntegral

import PaperLib.Analysis.Complex.HardySpace.HalfPlane
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Complex.SectorBounds

/-!
# Exponential Residue Terms and Mixed / Interior Hankel Representations (Lemma 5.2)

Deforms the Hankel contour $\omega(\varepsilon; \eta)$ past the simple poles
$s_l = z_l^{\beta_l}$ ($l \in S$) via Cauchy's residue theorem on a finite pole-isolating
rectangle grid, deriving the mixed-sector Hankel contour representation and the all-interior
representation **Lemma 5.2** (`\label{l5.2}`, eqs. `\label{5.7}`–`\label{5.9}`).

## Main declarations

- `Papers.arxiv_2607_19103.multivariateResidueTerm`,
  `Papers.arxiv_2607_19103.multivariateResidueTerm_def`: the $l$-th exponential residue term
  $R_l(\alpha, \mu, z)$ in Lemma 5.2.
- `Papers.arxiv_2607_19103.multivariateMittagLeffler_eq_residue_sum_add_hankelLogPolarIntegral`:
  mixed-sector Hankel representation for an arbitrary subset $S \subseteq \{1, \dots, n\}$ of
  interior variables $z_l \in \Omega^{(+)}(\varepsilon_{\alpha_l}; \eta_{\alpha_l})$ and
  remaining exterior variables $z_j \in \Omega^{(-)}(\varepsilon_{\alpha_j}; \eta_{\alpha_j})$.
- `multivariateMittagLeffler_eq_residue_sum_add_hankelLogPolarIntegral_all`
  (**Lemma 5.2**): Hankel representation with $n$ exponential residue terms
  when $z_j \in \Omega^{(+)}(\varepsilon_{\alpha_j}; \eta_{\alpha_j})$ for all $j = 1, \dots, n$.

## Source correspondence

* `main__3_.tex` (`arXiv:2607.19103`):
  - Section 5, Lemma 5.2, eqs. `\label{5.7}`–`\label{5.9}`.

## Formalization Notes

See `README.md#formalization-notes`: Lemma 5.2 requires pairwise distinct transformed poles
$z_l^{\alpha_i / \alpha_l} \ne z_i$ ($i \ne l$) and $\eta \le \pi \min_{1 \le j \le n} \beta_j$
so that each rescaled sector lies in the principal slit plane $\mathbb{C} \setminus (-\infty, 0]$.
-/

@[expose] public section

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_2607_19103

/-- The $l$-th exponential residue term in Lemma 5.2:
$$R_l(\alpha, \mu, z) = \frac{1}{\alpha_l}
  \frac{\mathrm{e}^{z_l^{1/\alpha_l}} z_l^{\frac{\gamma_l + 1 - \mu}{\alpha_l}}}
       {\prod_{i \ne l} (z_l^{\alpha_i / \alpha_l} - z_i)}.$$ -/
noncomputable def multivariateResidueTerm {n : ℕ} (α : Fin n → ℝ) (μ : ℂ)
    (z : Fin n → ℂ) (l : Fin n) : ℂ :=
  (1 / (α l : ℂ)) *
    ((Complex.exp (z l ^ ((1 : ℂ) / (α l : ℂ))) *
        z l ^ ((gammaShift α l + 1 - μ) / (α l : ℂ))) /
      ∏ i ∈ Finset.univ.erase l, (z l ^ ((α i : ℂ) / (α l : ℂ)) - z i))

/-- Definitional unfolding of `multivariateResidueTerm`. -/
lemma multivariateResidueTerm_def {n : ℕ} (α : Fin n → ℝ) (μ : ℂ)
    (z : Fin n → ℂ) (l : Fin n) :
    multivariateResidueTerm α μ z l =
      (1 / (α l : ℂ)) *
        ((Complex.exp (z l ^ ((1 : ℂ) / (α l : ℂ))) *
            z l ^ ((gammaShift α l + 1 - μ) / (α l : ℂ))) /
          ∏ i ∈ Finset.univ.erase l, (z l ^ ((α i : ℂ) / (α l : ℂ)) - z i)) := rfl

private noncomputable def rectBoundaryIntegral (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, f ((x : ℂ) + (c : ℂ) * I)) -
    (∫ x : ℝ in a..b, f ((x : ℂ) + (d : ℂ) * I)) +
    I * (∫ y : ℝ in c..d, f ((b : ℂ) + (y : ℂ) * I)) -
    I * (∫ y : ℝ in c..d, f ((a : ℂ) + (y : ℂ) * I))

private lemma rectBoundaryIntegral_eq_zero_of_differentiableOn {f : ℂ → ℂ} {a b c d : ℝ}
    (hf : DifferentiableOn ℂ f (Set.uIcc a b ×ℂ Set.uIcc c d)) :
    rectBoundaryIntegral f a b c d = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f ⟨a, c⟩ ⟨b, d⟩ hf
  simpa [rectBoundaryIntegral, smul_eq_mul] using h

private lemma rectBoundaryIntegral_div_simple_zero {G H : ℂ → ℂ} {a b c d : ℝ} {w₀ H' : ℂ}
    (ha : a < w₀.re) (hb : w₀.re < b) (hc : c < w₀.im) (hd : w₀.im < d)
    (hG : Differentiable ℂ G) (hH : Differentiable ℂ H)
    (hH0 : H w₀ = 0) (hH' : HasDerivAt H H' w₀) (hH'_ne : H' ≠ 0)
    (hH_ne : ∀ w ∈ Set.Icc a b ×ℂ Set.Icc c d, w ≠ w₀ → H w ≠ 0) :
    rectBoundaryIntegral (fun w ↦ G w / H w) a b c d = (2 * (π : ℂ) * I) * (G w₀ / H') := by
  let R : Set ℂ := Set.Icc a b ×ℂ Set.Icc c d
  have hdslope_diff : Differentiable ℂ (dslope H w₀) :=
    differentiableOn_univ.mp
      ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hH.differentiableOn)
  have hdslope_ne : ∀ w ∈ R, dslope H w₀ w ≠ 0 := by
    intro w hw
    by_cases hww : w = w₀
    · subst hww
      rw [dslope_same, hH'.deriv]
      exact hH'_ne
    · rw [dslope_of_ne _ hww, slope_def_field, hH0, sub_zero]
      exact div_ne_zero (hH_ne w hw hww) (sub_ne_zero.mpr hww)
  let Q : ℂ → ℂ := fun w ↦ G w * (dslope H w₀ w)⁻¹
  have hQ_diff : ∀ w ∈ R, DifferentiableAt ℂ Q w := fun w hw ↦
    (hG w).mul ((hdslope_diff w).inv (hdslope_ne w hw))
  have hcauchy := Complex.integral_boundary_rect_sub_inv_smul (F := Q) ha hb hc hd hQ_diff
  simp only [smul_eq_mul] at hcauchy
  have hQ_w₀ : Q w₀ = G w₀ / H' := by
    dsimp only [Q]
    rw [dslope_same, hH'.deriv, div_eq_mul_inv]
  have hcongr_h : ∀ y₀ : ℝ, y₀ ≠ w₀.im →
      (∫ x : ℝ in a..b, ((x : ℂ) + (y₀ : ℂ) * I - w₀)⁻¹ * Q ((x : ℂ) + (y₀ : ℂ) * I)) =
      ∫ x : ℝ in a..b, G ((x : ℂ) + (y₀ : ℂ) * I) / H ((x : ℂ) + (y₀ : ℂ) * I) := by
    intro y₀ hy₀
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hne : (x : ℂ) + (y₀ : ℂ) * I ≠ w₀ := fun h ↦
      hy₀ (by simpa using congrArg Complex.im h)
    dsimp only [Q]
    rw [dslope_of_ne _ hne, slope_def_field, hH0, sub_zero, inv_div]
    field_simp [sub_ne_zero.mpr hne]
  have hcongr_v : ∀ x₀ : ℝ, x₀ ≠ w₀.re →
      (∫ y : ℝ in c..d, ((x₀ : ℂ) + (y : ℂ) * I - w₀)⁻¹ * Q ((x₀ : ℂ) + (y : ℂ) * I)) =
      ∫ y : ℝ in c..d, G ((x₀ : ℂ) + (y : ℂ) * I) / H ((x₀ : ℂ) + (y : ℂ) * I) := by
    intro x₀ hx₀
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    have hne : (x₀ : ℂ) + (y : ℂ) * I ≠ w₀ := fun h ↦
      hx₀ (by simpa using congrArg Complex.re h)
    dsimp only [Q]
    rw [dslope_of_ne _ hne, slope_def_field, hH0, sub_zero, inv_div]
    field_simp [sub_ne_zero.mpr hne]
  dsimp only [rectBoundaryIntegral]
  rw [← hcongr_h c hc.ne, ← hcongr_h d hd.ne', ← hcongr_v b hb.ne', ← hcongr_v a ha.ne,
    hcauchy, hQ_w₀]

private lemma rectBoundaryIntegral_add_horiz {f : ℂ → ℂ} {a m b c d : ℝ}
    (h1 : IntervalIntegrable (fun x : ℝ ↦ f ((x : ℂ) + (c : ℂ) * I)) volume a m)
    (h2 : IntervalIntegrable (fun x : ℝ ↦ f ((x : ℂ) + (c : ℂ) * I)) volume m b)
    (h3 : IntervalIntegrable (fun x : ℝ ↦ f ((x : ℂ) + (d : ℂ) * I)) volume a m)
    (h4 : IntervalIntegrable (fun x : ℝ ↦ f ((x : ℂ) + (d : ℂ) * I)) volume m b) :
    rectBoundaryIntegral f a m c d + rectBoundaryIntegral f m b c d =
      rectBoundaryIntegral f a b c d := by
  dsimp only [rectBoundaryIntegral]
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    ← intervalIntegral.integral_add_adjacent_intervals h3 h4]
  ring

private lemma rectBoundaryIntegral_add_vert {f : ℂ → ℂ} {a b c m d : ℝ}
    (h1 : IntervalIntegrable (fun y : ℝ ↦ f ((b : ℂ) + (y : ℂ) * I)) volume c m)
    (h2 : IntervalIntegrable (fun y : ℝ ↦ f ((b : ℂ) + (y : ℂ) * I)) volume m d)
    (h3 : IntervalIntegrable (fun y : ℝ ↦ f ((a : ℂ) + (y : ℂ) * I)) volume c m)
    (h4 : IntervalIntegrable (fun y : ℝ ↦ f ((a : ℂ) + (y : ℂ) * I)) volume m d) :
    rectBoundaryIntegral f a b c m + rectBoundaryIntegral f a b m d =
      rectBoundaryIntegral f a b c d := by
  dsimp only [rectBoundaryIntegral]
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    ← intervalIntegral.integral_add_adjacent_intervals h3 h4]
  ring

private lemma intervalIntegrable_fin_chain {g : ℝ → ℂ} {p : ℕ} (xs : Fin (p + 1) → ℝ)
    (hint : ∀ u : Fin p, IntervalIntegrable g volume (xs u.castSucc) (xs u.succ)) :
    IntervalIntegrable g volume (xs 0) (xs (Fin.last p)) := by
  induction p with
  | zero =>
    rw [Fin.last_zero]
  | succ p ih =>
    have h1 := ih (fun u ↦ xs u.castSucc) (fun u ↦ hint u.castSucc)
    exact h1.trans (hint (Fin.last p))

private lemma rectBoundaryIntegral_telescope_x {f : ℂ → ℂ} {p : ℕ} (xs : Fin (p + 1) → ℝ)
    (c d : ℝ) (hint_c : ∀ u : Fin p, IntervalIntegrable
      (fun x : ℝ ↦ f ((x : ℂ) + (c : ℂ) * I)) volume (xs u.castSucc) (xs u.succ))
    (hint_d : ∀ u : Fin p, IntervalIntegrable
      (fun x : ℝ ↦ f ((x : ℂ) + (d : ℂ) * I)) volume (xs u.castSucc) (xs u.succ)) :
    (∑ u : Fin p, rectBoundaryIntegral f (xs u.castSucc) (xs u.succ) c d) =
      rectBoundaryIntegral f (xs 0) (xs (Fin.last p)) c d := by
  induction p with
  | zero =>
    simp [rectBoundaryIntegral]
  | succ p ih =>
    rw [Fin.sum_univ_castSucc]
    have hih := ih (fun u ↦ xs u.castSucc) (fun u ↦ hint_c u.castSucc) (fun u ↦ hint_d u.castSucc)
    have h1 := intervalIntegrable_fin_chain (fun u : Fin (p + 1) ↦ xs u.castSucc)
      (fun u ↦ hint_c u.castSucc)
    have h3 := intervalIntegrable_fin_chain (fun u : Fin (p + 1) ↦ xs u.castSucc)
      (fun u ↦ hint_d u.castSucc)
    simp only [Fin.castSucc_zero, Fin.castSucc_succ] at hih
    simp only [Fin.castSucc_zero] at h1 h3
    rw [hih, rectBoundaryIntegral_add_horiz h1 (hint_c (Fin.last p)) h3 (hint_d (Fin.last p))]
    rfl

private lemma rectBoundaryIntegral_telescope_y {f : ℂ → ℂ} (a b : ℝ) {q : ℕ}
    (ys : Fin (q + 1) → ℝ) (hint_b : ∀ v : Fin q, IntervalIntegrable
      (fun y : ℝ ↦ f ((b : ℂ) + (y : ℂ) * I)) volume (ys v.castSucc) (ys v.succ))
    (hint_a : ∀ v : Fin q, IntervalIntegrable
      (fun y : ℝ ↦ f ((a : ℂ) + (y : ℂ) * I)) volume (ys v.castSucc) (ys v.succ)) :
    (∑ v : Fin q, rectBoundaryIntegral f a b (ys v.castSucc) (ys v.succ)) =
      rectBoundaryIntegral f a b (ys 0) (ys (Fin.last q)) := by
  induction q with
  | zero =>
    simp [rectBoundaryIntegral]
  | succ q ih =>
    rw [Fin.sum_univ_castSucc]
    have hih := ih (fun v ↦ ys v.castSucc) (fun v ↦ hint_b v.castSucc) (fun v ↦ hint_a v.castSucc)
    have h1 := intervalIntegrable_fin_chain (fun v : Fin (q + 1) ↦ ys v.castSucc)
      (fun v ↦ hint_b v.castSucc)
    have h3 := intervalIntegrable_fin_chain (fun v : Fin (q + 1) ↦ ys v.castSucc)
      (fun v ↦ hint_a v.castSucc)
    simp only [Fin.castSucc_zero, Fin.castSucc_succ] at hih
    simp only [Fin.castSucc_zero] at h1 h3
    rw [hih, rectBoundaryIntegral_add_vert h1 (hint_b (Fin.last q)) h3 (hint_a (Fin.last q))]
    rfl

private lemma hankelLogPolarIntegral_sub_eq_rectBoundaryIntegral {a b η : ℝ}
    (hab : a ≤ b) (hη : 0 ≤ η) {f : ℂ → ℂ}
    (hint_pos : IntegrableOn (fun u : ℝ ↦ f ((u : ℂ) + (η : ℂ) * I)) (Set.Ioi a))
    (hint_neg : IntegrableOn (fun u : ℝ ↦ f ((u : ℂ) - (η : ℂ) * I)) (Set.Ioi a)) :
    Complex.hankelLogPolarIntegral a η f - Complex.hankelLogPolarIntegral b η f =
      -rectBoundaryIntegral f a b (-η) η := by
  rw [Complex.hankelLogPolarIntegral_def, Complex.hankelLogPolarIntegral_def]
  have hsplit : ∀ (g : ℝ → ℂ), IntegrableOn g (Set.Ioi a) →
      (∫ u in Set.Ioi a, g u) - (∫ u in Set.Ioi b, g u) = ∫ u in a..b, g u := by
    intro g hg
    have hunion : Set.Ioc a b ∪ Set.Ioi b = Set.Ioi a := Set.Ioc_union_Ioi_eq_Ioi hab
    have hdisj : Disjoint (Set.Ioc a b) (Set.Ioi b) := Set.Ioc_disjoint_Ioi_same
    have h1 : IntegrableOn g (Set.Ioc a b) := hg.mono_set Set.Ioc_subset_Ioi_self
    have h2 : IntegrableOn g (Set.Ioi b) := hg.mono_set (Set.Ioi_subset_Ioi hab)
    rw [← hunion, setIntegral_union hdisj measurableSet_Ioi h1 h2,
      intervalIntegral.integral_of_le hab]
    ring
  have hneg_eq : (∫ u in a..b, f ((u : ℂ) + ((-η : ℝ) : ℂ) * I)) =
      ∫ u in a..b, f ((u : ℂ) - (η : ℂ) * I) := by
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    simp [sub_eq_add_neg]
  have hle : -η ≤ η := by linarith
  dsimp only [rectBoundaryIntegral]
  rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
    hneg_eq, ← hsplit _ hint_pos, ← hsplit _ hint_neg]
  ring

private lemma residue_term_eq_pole_ratio {n : ℕ} {α : Fin n → ℝ}
    (hα : ∀ j : Fin n, 0 < α j) (μ : ℂ) {z : Fin n → ℂ} {l : Fin n}
    (hzl_slit : z l ∈ Complex.slitPlane) :
    (2 * (π : ℂ) * I * ((∏ j : Fin n, α j : ℝ) : ℂ))⁻¹ *
      ((2 * (π : ℂ) * I) *
        (Complex.exp (Complex.exp (((betaScale α l : ℂ) * Complex.log (z l)) /
            ((∏ j : Fin n, α j : ℝ) : ℂ)) +
          (((∑ j : Fin n, α j : ℝ) + 1 - μ) / ((∏ j : Fin n, α j : ℝ) : ℂ)) *
            ((betaScale α l : ℂ) * Complex.log (z l))) /
        ((betaScale α l : ℂ)⁻¹ *
          Complex.exp (((betaScale α l : ℂ) * Complex.log (z l)) / (betaScale α l : ℂ)) *
          ∏ i ∈ Finset.univ.erase l,
            (Complex.exp (((betaScale α l : ℂ) * Complex.log (z l)) / (betaScale α i : ℂ)) -
              z i)))) =
    multivariateResidueTerm α μ z l := by
  let b : ℝ := ∏ j : Fin n, α j
  have hb : 0 < b := Finset.prod_pos fun j _ ↦ hα j
  have hbℂ : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hαlℂ : (α l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hα l).ne'
  have hβl : 0 < betaScale α l := betaScale_pos hα l
  have hβlℂ : (betaScale α l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβl.ne'
  have hzl_ne : z l ≠ 0 := Complex.slitPlane_ne_zero hzl_slit
  have hβ_α : (betaScale α l : ℂ) * (α l : ℂ) = (b : ℂ) := by
    exact_mod_cast betaScale_mul_self α l (hα l).ne'
  have hβ_div_b : (betaScale α l : ℂ) / (b : ℂ) = 1 / (α l : ℂ) := by
    rw [← hβ_α]
    field_simp [hβlℂ, hαlℂ]
  have hnum_arg : ((betaScale α l : ℂ) * Complex.log (z l)) / (b : ℂ) =
      ((1 : ℂ) / (α l : ℂ)) * Complex.log (z l) := by
    rw [mul_div_right_comm, hβ_div_b]
  have hsum_α : (∑ j : Fin n, α j : ℝ) = gammaShift α l + α l := by
    rw [gammaShift_def]; ring
  have hpow_arg : (((∑ j : Fin n, α j : ℝ) + 1 - μ) / (b : ℂ)) *
      ((betaScale α l : ℂ) * Complex.log (z l)) =
      ((gammaShift α l + 1 - μ) / (α l : ℂ)) * Complex.log (z l) + Complex.log (z l) := by
    have h1 : (((∑ j : Fin n, α j : ℝ) + 1 - μ) / (b : ℂ)) * (betaScale α l : ℂ) =
        (gammaShift α l + 1 - μ) / (α l : ℂ) + 1 := by
      rw [hsum_α, ← hβ_α]
      push_cast
      field_simp [hβlℂ, hαlℂ]
      ring
    calc (((∑ j : Fin n, α j : ℝ) + 1 - μ) / (b : ℂ)) *
          ((betaScale α l : ℂ) * Complex.log (z l))
        = ((((∑ j : Fin n, α j : ℝ) + 1 - μ) / (b : ℂ)) * (betaScale α l : ℂ)) *
            Complex.log (z l) := by ring
      _ = ((gammaShift α l + 1 - μ) / (α l : ℂ) + 1) * Complex.log (z l) := by rw [h1]
      _ = ((gammaShift α l + 1 - μ) / (α l : ℂ)) * Complex.log (z l) + Complex.log (z l) := by
          ring
  have hden_self : Complex.exp (((betaScale α l : ℂ) * Complex.log (z l)) / (betaScale α l : ℂ)) =
      z l := by
    rw [mul_div_cancel_left₀ _ hβlℂ, Complex.exp_log hzl_ne]
  have hden_other : ∀ i ∈ Finset.univ.erase l,
      Complex.exp (((betaScale α l : ℂ) * Complex.log (z l)) / (betaScale α i : ℂ)) =
        z l ^ ((α i : ℂ) / (α l : ℂ)) := by
    intro i _
    have hβiℂ : (betaScale α i : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (betaScale_pos hα i).ne'
    have hαiℂ : (α i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hα i).ne'
    have hβi_αi : (betaScale α i : ℂ) * (α i : ℂ) = (b : ℂ) := by
      exact_mod_cast betaScale_mul_self α i (hα i).ne'
    have hratio : ((betaScale α l : ℂ) * Complex.log (z l)) / (betaScale α i : ℂ) =
        Complex.log (z l) * ((α i : ℂ) / (α l : ℂ)) := by
      have h1 : (betaScale α l : ℂ) / (betaScale α i : ℂ) = (α i : ℂ) / (α l : ℂ) := by
        apply (div_eq_div_iff hβiℂ hαlℂ).mpr
        calc (betaScale α l : ℂ) * (α l : ℂ) = (b : ℂ) := hβ_α
          _ = (betaScale α i : ℂ) * (α i : ℂ) := hβi_αi.symm
          _ = (α i : ℂ) * (betaScale α i : ℂ) := mul_comm _ _
      rw [mul_div_right_comm, h1, mul_comm]
    rw [hratio, Complex.cpow_def_of_ne_zero hzl_ne]
  dsimp only [b] at hnum_arg hpow_arg
  rw [hnum_arg, hpow_arg, Complex.exp_add, Complex.exp_add, Complex.exp_log hzl_ne, hden_self]
  have hprod_congr : (∏ i ∈ Finset.univ.erase l,
      (Complex.exp (((betaScale α l : ℂ) * Complex.log (z l)) / (betaScale α i : ℂ)) - z i)) =
      ∏ i ∈ Finset.univ.erase l, (z l ^ ((α i : ℂ) / (α l : ℂ)) - z i) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [hden_other i hi]
  rw [hprod_congr, multivariateResidueTerm_def,
    Complex.cpow_def_of_ne_zero hzl_ne, Complex.cpow_def_of_ne_zero hzl_ne,
    mul_comm (Complex.log (z l)) ((1 : ℂ) / (α l : ℂ)),
    mul_comm (Complex.log (z l)) ((gammaShift α l + 1 - μ) / (α l : ℂ))]
  have h2piI : (2 * (π : ℂ) * I) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  rw [← hβ_α]
  field_simp [h2piI, hβlℂ, hαlℂ, hzl_ne]

private lemma exists_strictMono_midpoints {a b : ℝ} (hab : a < b) (X : Finset ℝ)
    (hX : ∀ x ∈ X, a < x ∧ x < b) :
    ∃ (r : ℕ) (xs : Fin (r + 1) → ℝ),
      StrictMono xs ∧ xs 0 = a ∧ xs (Fin.last r) = b ∧
      (∀ u : Fin r, ∀ x ∈ X, x ≠ xs u.castSucc ∧ x ≠ xs u.succ) ∧
      (∀ x ∈ X, ∃ u : Fin r, xs u.castSucc < x ∧ x < xs u.succ) ∧
      (∀ u : Fin r, ∀ x₁ ∈ X, ∀ x₂ ∈ X,
        xs u.castSucc < x₁ → x₁ < xs u.succ → xs u.castSucc < x₂ → x₂ < xs u.succ → x₁ = x₂) := by
  rcases X.eq_empty_or_nonempty with rfl | hne
  · refine ⟨1, ![a, b], ?_, rfl, rfl, ?_, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro u x hx; exact (Finset.notMem_empty x hx).elim
    · intro x hx; exact (Finset.notMem_empty x hx).elim
    · intro u x₁ hx₁; exact (Finset.notMem_empty x₁ hx₁).elim
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hne).ne'
    let e : Fin (k + 1) ≃o X := X.orderIsoOfFin hk
    let xval : Fin (k + 1) → ℝ := fun m ↦ (e m : ℝ)
    have hx_mono : StrictMono xval := fun i j hij ↦ e.strictMono hij
    have hx_bounds : ∀ m : Fin (k + 1), a < xval m ∧ xval m < b :=
      fun m ↦ hX (xval m) (e m).2
    let xs : Fin (k + 2) → ℝ := fun i ↦
      if h0 : i.val = 0 then a
      else if hlast : i.val = k + 1 then b
      else (xval ⟨i.val - 1, by omega⟩ + xval ⟨i.val, by omega⟩) / 2
    have hxs0 : xs 0 = a := by simp [xs]
    have hxslast : xs (Fin.last (k + 1)) = b := by simp [xs]
    have hxs_between : ∀ m : Fin (k + 1), xs m.castSucc < xval m ∧ xval m < xs m.succ := by
      intro m
      constructor
      · simp only [xs, Fin.val_castSucc]
        split_ifs with h0 hlast
        · exact (hx_bounds m).1
        · omega
        · have hlt : xval ⟨m.val - 1, by omega⟩ < xval m :=
            hx_mono (Fin.mk_lt_mk.mpr (by omega))
          linarith
      · simp only [xs, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
        split_ifs with hlast
        · exact (hx_bounds m).2
        · simp only [Nat.add_sub_cancel]
          have hlt : xval m < xval ⟨m.val + 1, by omega⟩ :=
            hx_mono (Fin.mk_lt_mk.mpr (by omega))
          linarith
    have hxs_mono : StrictMono xs :=
      Fin.strictMono_iff_lt_succ.mpr fun i ↦ (hxs_between i).1.trans (hxs_between i).2
    have hunique_m : ∀ (u : Fin (k + 1)) (m : Fin (k + 1)),
        xs u.castSucc < xval m → xval m < xs u.succ → m = u := by
      intro u m hlo hhi
      ext
      by_contra hne_val
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · have h1 : xs m.succ ≤ xs u.castSucc :=
          hxs_mono.monotone (Fin.mk_le_mk.mpr (by omega))
        linarith [(hxs_between m).2]
      · have h1 : xs u.succ ≤ xs m.castSucc :=
          hxs_mono.monotone (Fin.mk_le_mk.mpr (by omega))
        linarith [(hxs_between m).1]
    refine ⟨k + 1, xs, hxs_mono, hxs0, hxslast, ?_, ?_, ?_⟩
    · intro u x hx
      obtain ⟨m, hm⟩ := e.surjective ⟨x, hx⟩
      have hxm : xval m = x := congrArg Subtype.val hm
      rw [← hxm]
      constructor
      · intro heq
        rcases lt_trichotomy u.val m.val with hlt | hEq | hgt
        · have h1 : xs u.succ ≤ xs m.castSucc :=
            hxs_mono.monotone (Fin.mk_le_mk.mpr (by omega))
          have hu_lt := hxs_mono (Fin.castSucc_lt_succ (i := u))
          linarith [(hxs_between m).1]
        · have hum : u.castSucc = m.castSucc := congrArg Fin.castSucc (Fin.ext hEq)
          rw [hum] at heq
          linarith [(hxs_between m).1]
        · have h1 : xs m.succ ≤ xs u.castSucc :=
            hxs_mono.monotone (Fin.mk_le_mk.mpr (by omega))
          linarith [(hxs_between m).2]
      · intro heq
        rcases lt_trichotomy (u.val + 1) m.val with hlt | hEq | hgt
        · have h1 : xs u.succ ≤ xs m.castSucc :=
            hxs_mono.monotone (Fin.mk_le_mk.mpr (by omega))
          linarith [(hxs_between m).1]
        · have hum : u.succ = m.castSucc := Fin.ext hEq
          rw [hum] at heq
          linarith [(hxs_between m).1]
        · have h1 : xs m.succ ≤ xs u.succ :=
            hxs_mono.monotone (Fin.mk_le_mk.mpr (by omega))
          linarith [(hxs_between m).2]
    · intro x hx
      obtain ⟨m, hm⟩ := e.surjective ⟨x, hx⟩
      have hxm : xval m = x := congrArg Subtype.val hm
      rw [← hxm]
      exact ⟨m, hxs_between m⟩
    · intro u x₁ hx₁ x₂ hx₂ h1_lo h1_hi h2_lo h2_hi
      obtain ⟨m₁, hm₁⟩ := e.surjective ⟨x₁, hx₁⟩
      obtain ⟨m₂, hm₂⟩ := e.surjective ⟨x₂, hx₂⟩
      have hxm₁ : xval m₁ = x₁ := congrArg Subtype.val hm₁
      have hxm₂ : xval m₂ = x₂ := congrArg Subtype.val hm₂
      rw [← hxm₁] at h1_lo h1_hi ⊢
      rw [← hxm₂] at h2_lo h2_hi ⊢
      rw [hunique_m u m₁ h1_lo h1_hi, hunique_m u m₂ h2_lo h2_hi]

private lemma norm_exp_div_sub_ge_of_abs_arg_lt {b η : ℝ} {z w : ℂ}
    (hb : 0 < b) (hηb : η / b ≤ π) (hz : |z.arg| < η / b) (hw_im : |w.im| = η) :
    ((1 - Real.cos (η / b - |z.arg|)) / 2) * ‖z‖ ≤ ‖Complex.exp (w / (b : ℂ)) - z‖ := by
  let r : ℝ := η / b
  let ψ : ℝ := |z.arg|
  let θ : ℝ := w.im / b
  have hθ_abs : |θ| = r := by
    dsimp only [θ, r]
    rw [abs_div, abs_of_pos hb, hw_im]
  have hdiff_lo : r - ψ ≤ |z.arg - θ| := by
    calc r - ψ = |θ| - |z.arg| := by rw [hθ_abs]
      _ ≤ |θ - z.arg| := abs_sub_abs_le_abs_sub θ z.arg
      _ = |z.arg - θ| := abs_sub_comm θ z.arg
  have hdiff_hi : |z.arg - θ| ≤ 2 * π - (r - ψ) := by
    have h1 : |z.arg - θ| ≤ |z.arg| + |θ| := abs_sub _ _
    have h2 : |z.arg| + |θ| = ψ + r := by rw [hθ_abs]
    linarith [show r ≤ π from hηb]
  have hcos_le : Real.cos (z.arg - θ) ≤ Real.cos (r - ψ) := by
    rw [← Real.cos_abs (z.arg - θ)]
    rcases le_total |z.arg - θ| π with hle_pi | hge_pi
    · exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) hle_pi hdiff_lo
    · have h1 : Real.cos |z.arg - θ| = Real.cos (2 * π - |z.arg - θ|) := by
        rw [Real.cos_two_pi_sub]
      rw [h1]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  let c : ℝ := (1 - Real.cos (r - ψ)) / 2
  let t : ℝ := Real.exp (w.re / b)
  let s : ℂ := -z * Complex.exp (-(θ : ℂ) * I)
  have hnorm_s : ‖s‖ = ‖z‖ := by
    dsimp only [s]
    rw [norm_mul, norm_neg, show -(θ : ℂ) * I = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hnorm_eq : ‖Complex.exp (w / (b : ℂ)) - z‖ = ‖s + (t : ℂ)‖ := by
    have hexp : Complex.exp (w / (b : ℂ)) = (t : ℂ) * Complex.exp ((θ : ℂ) * I) := by
      dsimp only [t, θ]
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; apply Complex.ext <;> simp [Complex.div_ofReal_re, Complex.div_ofReal_im]
    rw [hexp]
    have hfac : (t : ℂ) * Complex.exp ((θ : ℂ) * I) - z =
        Complex.exp ((θ : ℂ) * I) * (s + (t : ℂ)) := by
      dsimp only [s]
      have hmul : Complex.exp ((θ : ℂ) * I) * Complex.exp (-(θ : ℂ) * I) = 1 := by
        rw [← Complex.exp_add]; simp
      calc (t : ℂ) * Complex.exp ((θ : ℂ) * I) - z
          = (t : ℂ) * Complex.exp ((θ : ℂ) * I) -
              z * (Complex.exp ((θ : ℂ) * I) * Complex.exp (-(θ : ℂ) * I)) := by rw [hmul, mul_one]
        _ = Complex.exp ((θ : ℂ) * I) * (s + (t : ℂ)) := by ring
    rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hc0 : 0 ≤ c := by dsimp only [c]; linarith [Real.cos_le_one (r - ψ)]
  have hc1 : c ≤ 1 := by dsimp only [c]; linarith [Real.neg_one_le_cos (r - ψ)]
  have hs_re : (2 * c - 1) * ‖s‖ ≤ s.re := by
    have hre_calc : s.re = -‖z‖ * Real.cos (z.arg - θ) := by
      have hz_pol : z = (‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * I) :=
        (Complex.norm_mul_exp_arg_mul_I z).symm
      have hprod : s = ((-‖z‖ : ℝ) : ℂ) * Complex.exp (((z.arg - θ : ℝ) : ℂ) * I) := by
        dsimp only [s]
        conv_lhs => rw [hz_pol]
        rw [Complex.ofReal_neg, neg_mul, mul_assoc, ← Complex.exp_add]
        push_cast; ring_nf
      rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
    rw [hre_calc, hnorm_s]
    have h2c : 2 * c - 1 = -Real.cos (r - ψ) := by dsimp only [c]; ring
    rw [h2c]
    nlinarith [norm_nonneg z]
  have hbd := Complex.mul_norm_add_le_norm_add_ofReal hc0 hc1 (Real.exp_pos (w.re / b)).le hs_re
  rw [hnorm_eq, ← hnorm_s]
  calc c * ‖s‖ ≤ c * (‖s‖ + Real.exp (w.re / b)) := by
        nlinarith [norm_nonneg s, Real.exp_pos (w.re / b)]
    _ ≤ ‖s + ((Real.exp (w.re / b) : ℝ) : ℂ)‖ := hbd

private lemma rectBoundaryIntegral_finset_poles {G H : ℂ → ℂ} {a b c d : ℝ}
    (hab : a < b) (hcd : c < d)
    (hG : Differentiable ℂ G) (hH : Differentiable ℂ H)
    {ι : Type*} (S : Finset ι) (p : ι → ℂ)
    (hp_inj : Set.InjOn p S)
    (hp_re : ∀ i ∈ S, a < (p i).re ∧ (p i).re < b)
    (hp_im : ∀ i ∈ S, c < (p i).im ∧ (p i).im < d)
    (hH0 : ∀ i ∈ S, H (p i) = 0)
    (hH_zeros : ∀ w ∈ Set.Icc a b ×ℂ Set.Icc c d, H w = 0 → ∃ i ∈ S, w = p i)
    (H' : ι → ℂ)
    (hH' : ∀ i ∈ S, HasDerivAt H (H' i) (p i))
    (hH'_ne : ∀ i ∈ S, H' i ≠ 0) :
    rectBoundaryIntegral (fun w ↦ G w / H w) a b c d =
      (2 * (π : ℂ) * I) * ∑ i ∈ S, G (p i) / H' i := by
  classical
  let f : ℂ → ℂ := fun w ↦ G w / H w
  obtain ⟨r, xs, hxs_mono, hxs0, hxslast, hxs_avoid, hxs_cover, hxs_uniq⟩ :=
    exists_strictMono_midpoints hab (S.image fun i ↦ (p i).re) fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      exact hp_re i hi
  obtain ⟨s, ys, hys_mono, hys0, hyslast, hys_avoid, hys_cover, hys_uniq⟩ :=
    exists_strictMono_midpoints hcd (S.image fun i ↦ (p i).im) fun y hy ↦ by
      rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
      exact hp_im i hi
  have hxs_mem : ∀ u : Fin (r + 1), xs u ∈ Set.Icc a b := fun u ↦ by
    rw [← hxs0, ← hxslast]
    exact ⟨hxs_mono.monotone (Fin.zero_le u), hxs_mono.monotone (Fin.le_last u)⟩
  have hys_mem : ∀ v : Fin (s + 1), ys v ∈ Set.Icc c d := fun v ↦ by
    rw [← hys0, ← hyslast]
    exact ⟨hys_mono.monotone (Fin.zero_le v), hys_mono.monotone (Fin.le_last v)⟩
  have hys_no_zero : ∀ (v : Fin (s + 1)) (x : ℝ), x ∈ Set.Icc a b →
      H ((x : ℂ) + (ys v : ℂ) * I) ≠ 0 := by
    intro v x hx hzero
    obtain ⟨i, hi, heq⟩ := hH_zeros _ ⟨by simpa using hx, by simpa using hys_mem v⟩ hzero
    have hy_eq : ys v = (p i).im := by simpa using congrArg Complex.im heq
    have him_mem : (p i).im ∈ S.image fun k ↦ (p k).im := Finset.mem_image.mpr ⟨i, hi, rfl⟩
    by_cases hv : v = Fin.last s
    · subst hv
      rcases Nat.eq_zero_or_pos s with rfl | hs_pos
      · rw [Fin.last_zero] at hyslast
        linarith [hys0, hyslast]
      · let v0 : Fin s := ⟨s - 1, by omega⟩
        have hv0 : v0.succ = Fin.last s := Fin.ext (by simp [v0]; omega)
        exact (hys_avoid v0 (p i).im him_mem).2 (hv0 ▸ hy_eq.symm)
    · have hv_lt : v.val < s :=
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp v.isLt) fun h ↦ hv (Fin.ext h)
      let v' : Fin s := ⟨v.val, hv_lt⟩
      have hv' : v'.castSucc = v := Fin.ext rfl
      exact (hys_avoid v' (p i).im him_mem).1 (hv' ▸ hy_eq.symm)
  have hxs_no_zero : ∀ (u : Fin (r + 1)) (y : ℝ), y ∈ Set.Icc c d →
      H ((xs u : ℂ) + (y : ℂ) * I) ≠ 0 := by
    intro u y hy hzero
    obtain ⟨i, hi, heq⟩ := hH_zeros _ ⟨by simpa using hxs_mem u, by simpa using hy⟩ hzero
    have hx_eq : xs u = (p i).re := by simpa using congrArg Complex.re heq
    have hre_mem : (p i).re ∈ S.image fun k ↦ (p k).re := Finset.mem_image.mpr ⟨i, hi, rfl⟩
    by_cases hu : u = Fin.last r
    · subst hu
      rcases Nat.eq_zero_or_pos r with rfl | hr_pos
      · rw [Fin.last_zero] at hxslast
        linarith [hxs0, hxslast]
      · let u0 : Fin r := ⟨r - 1, by omega⟩
        have hu0 : u0.succ = Fin.last r := Fin.ext (by simp [u0]; omega)
        exact (hxs_avoid u0 (p i).re hre_mem).2 (hu0 ▸ hx_eq.symm)
    · have hu_lt : u.val < r :=
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp u.isLt) fun h ↦ hu (Fin.ext h)
      let u' : Fin r := ⟨u.val, hu_lt⟩
      have hu' : u'.castSucc = u := Fin.ext rfl
      exact (hxs_avoid u' (p i).re hre_mem).1 (hu' ▸ hx_eq.symm)
  have hint_h : ∀ (v : Fin (s + 1)) (u : Fin r),
      IntervalIntegrable (fun x : ℝ ↦ f ((x : ℂ) + (ys v : ℂ) * I)) volume
        (xs u.castSucc) (xs u.succ) := by
    intro v u
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (hxs_mono.monotone (Fin.castSucc_le_succ u))]
    refine (hG.continuous.comp (by fun_prop)).continuousOn.div
      (hH.continuous.comp (by fun_prop)).continuousOn fun x hx ↦ ?_
    exact hys_no_zero v x ⟨le_trans (hxs_mem u.castSucc).1 hx.1,
      le_trans hx.2 (hxs_mem u.succ).2⟩
  have hint_v : ∀ (u : Fin (r + 1)) (v : Fin s),
      IntervalIntegrable (fun y : ℝ ↦ f ((xs u : ℂ) + (y : ℂ) * I)) volume
        (ys v.castSucc) (ys v.succ) := by
    intro u v
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (hys_mono.monotone (Fin.castSucc_le_succ v))]
    refine (hG.continuous.comp (by fun_prop)).continuousOn.div
      (hH.continuous.comp (by fun_prop)).continuousOn fun y hy ↦ ?_
    exact hxs_no_zero u y ⟨le_trans (hys_mem v.castSucc).1 hy.1,
      le_trans hy.2 (hys_mem v.succ).2⟩
  have hgrid : rectBoundaryIntegral f a b c d =
      ∑ u : Fin r, ∑ v : Fin s,
        rectBoundaryIntegral f (xs u.castSucc) (xs u.succ) (ys v.castSucc) (ys v.succ) := by
    calc rectBoundaryIntegral f a b c d
        = rectBoundaryIntegral f (xs 0) (xs (Fin.last r)) (ys 0) (ys (Fin.last s)) := by
            rw [hxs0, hxslast, hys0, hyslast]
      _ = ∑ u : Fin r,
            rectBoundaryIntegral f (xs u.castSucc) (xs u.succ) (ys 0) (ys (Fin.last s)) :=
            (rectBoundaryIntegral_telescope_x xs (ys 0) (ys (Fin.last s))
              (hint_h 0) (hint_h (Fin.last s))).symm
      _ = ∑ u : Fin r, ∑ v : Fin s,
            rectBoundaryIntegral f (xs u.castSucc) (xs u.succ) (ys v.castSucc) (ys v.succ) := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            exact (rectBoundaryIntegral_telescope_y (xs u.castSucc) (xs u.succ) ys
              (hint_v u.succ) (hint_v u.castSucc)).symm
  let cell_spec : ∀ i : ι, i ∈ S → {cell_idx : Fin r × Fin s //
      xs cell_idx.1.castSucc < (p i).re ∧ (p i).re < xs cell_idx.1.succ ∧
      ys cell_idx.2.castSucc < (p i).im ∧ (p i).im < ys cell_idx.2.succ} := fun i hi ↦
    ⟨(Classical.choose (hxs_cover (p i).re (Finset.mem_image.mpr ⟨i, hi, rfl⟩)),
      Classical.choose (hys_cover (p i).im (Finset.mem_image.mpr ⟨i, hi, rfl⟩))),
     ⟨(Classical.choose_spec (hxs_cover (p i).re (Finset.mem_image.mpr ⟨i, hi, rfl⟩))).1,
      (Classical.choose_spec (hxs_cover (p i).re (Finset.mem_image.mpr ⟨i, hi, rfl⟩))).2,
      (Classical.choose_spec (hys_cover (p i).im (Finset.mem_image.mpr ⟨i, hi, rfl⟩))).1,
      (Classical.choose_spec (hys_cover (p i).im (Finset.mem_image.mpr ⟨i, hi, rfl⟩))).2⟩⟩
  let cell : ι → Fin r × Fin s := fun i ↦
    if hi : i ∈ S then (cell_spec i hi).1 else (⟨0, by
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · rw [Fin.last_zero] at hxslast; linarith [hxs0, hxslast]
      · exact hr⟩, ⟨0, by
      rcases Nat.eq_zero_or_pos s with rfl | hs
      · rw [Fin.last_zero] at hyslast; linarith [hys0, hyslast]
      · exact hs⟩)
  have hcell_prop : ∀ i ∈ S,
      xs (cell i).1.castSucc < (p i).re ∧ (p i).re < xs (cell i).1.succ ∧
      ys (cell i).2.castSucc < (p i).im ∧ (p i).im < ys (cell i).2.succ := by
    intro i hi
    simp only [cell, hi, ↓reduceDIte]
    exact (cell_spec i hi).2
  have hcell_unique_zero : ∀ i ∈ S, ∀ w ∈
      Set.Icc (xs (cell i).1.castSucc) (xs (cell i).1.succ) ×ℂ
      Set.Icc (ys (cell i).2.castSucc) (ys (cell i).2.succ),
      w ≠ p i → H w ≠ 0 := by
    intro i hi w hw hne hzero
    have hw_big : w ∈ Set.Icc a b ×ℂ Set.Icc c d :=
      ⟨⟨le_trans (hxs_mem (cell i).1.castSucc).1 hw.1.1,
        le_trans hw.1.2 (hxs_mem (cell i).1.succ).2⟩,
       ⟨le_trans (hys_mem (cell i).2.castSucc).1 hw.2.1,
        le_trans hw.2.2 (hys_mem (cell i).2.succ).2⟩⟩
    obtain ⟨j, hj, rfl⟩ := hH_zeros w hw_big hzero
    have hre_ne := hxs_avoid (cell i).1 (p j).re (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
    have him_ne := hys_avoid (cell i).2 (p j).im (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
    have hre_eq : (p j).re = (p i).re := hxs_uniq (cell i).1
      (p j).re (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
      (p i).re (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
      (lt_of_le_of_ne hw.1.1 hre_ne.1.symm) (lt_of_le_of_ne hw.1.2 hre_ne.2)
      (hcell_prop i hi).1 (hcell_prop i hi).2.1
    have him_eq : (p j).im = (p i).im := hys_uniq (cell i).2
      (p j).im (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
      (p i).im (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
      (lt_of_le_of_ne hw.2.1 him_ne.1.symm) (lt_of_le_of_ne hw.2.2 him_ne.2)
      (hcell_prop i hi).2.2.1 (hcell_prop i hi).2.2.2
    exact hne (Complex.ext hre_eq him_eq)
  have hcell_inj : Set.InjOn cell S := by
    intro i₁ hi₁ i₂ hi₂ hceq
    have h1 := hcell_prop i₁ hi₁
    have h2 := hcell_prop i₂ hi₂
    rw [hceq] at h1
    have hre_eq : (p i₁).re = (p i₂).re := hxs_uniq (cell i₂).1
      (p i₁).re (Finset.mem_image.mpr ⟨i₁, hi₁, rfl⟩)
      (p i₂).re (Finset.mem_image.mpr ⟨i₂, hi₂, rfl⟩)
      h1.1 h1.2.1 h2.1 h2.2.1
    have him_eq : (p i₁).im = (p i₂).im := hys_uniq (cell i₂).2
      (p i₁).im (Finset.mem_image.mpr ⟨i₁, hi₁, rfl⟩)
      (p i₂).im (Finset.mem_image.mpr ⟨i₂, hi₂, rfl⟩)
      h1.2.2.1 h1.2.2.2 h2.2.2.1 h2.2.2.2
    exact hp_inj hi₁ hi₂ (Complex.ext hre_eq him_eq)
  rw [hgrid, ← Fintype.sum_prod_type']
  have hsum_cells : (∑ cell_idx : Fin r × Fin s,
      rectBoundaryIntegral f (xs cell_idx.1.castSucc) (xs cell_idx.1.succ)
        (ys cell_idx.2.castSucc) (ys cell_idx.2.succ)) =
      ∑ cell_idx ∈ S.image cell,
        rectBoundaryIntegral f (xs cell_idx.1.castSucc) (xs cell_idx.1.succ)
          (ys cell_idx.2.castSucc) (ys cell_idx.2.succ) := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun cell_idx _ hc_not_mem ↦ ?_).symm
    refine rectBoundaryIntegral_eq_zero_of_differentiableOn ?_
    rw [Set.uIcc_of_le (hxs_mono.monotone (Fin.castSucc_le_succ cell_idx.1)),
      Set.uIcc_of_le (hys_mono.monotone (Fin.castSucc_le_succ cell_idx.2))]
    refine hG.differentiableOn.div hH.differentiableOn fun w hw hzero ↦ ?_
    have hw_big : w ∈ Set.Icc a b ×ℂ Set.Icc c d :=
      ⟨⟨le_trans (hxs_mem cell_idx.1.castSucc).1 hw.1.1,
        le_trans hw.1.2 (hxs_mem cell_idx.1.succ).2⟩,
       ⟨le_trans (hys_mem cell_idx.2.castSucc).1 hw.2.1,
        le_trans hw.2.2 (hys_mem cell_idx.2.succ).2⟩⟩
    obtain ⟨i, hi, rfl⟩ := hH_zeros w hw_big hzero
    have hci : cell i = cell_idx := by
      ext
      · by_contra hne_u
        rcases lt_or_gt_of_ne hne_u with hlt | hgt
        · have h1 : xs (cell i).1.succ ≤ xs cell_idx.1.castSucc :=
            hxs_mono.monotone (Fin.mk_le_mk.mpr (by simp; omega))
          linarith [(hcell_prop i hi).2.1, hw.1.1]
        · have h1 : xs cell_idx.1.succ ≤ xs (cell i).1.castSucc :=
            hxs_mono.monotone (Fin.mk_le_mk.mpr (by simp; omega))
          linarith [(hcell_prop i hi).1, hw.1.2]
      · by_contra hne_v
        rcases lt_or_gt_of_ne hne_v with hlt | hgt
        · have h1 : ys (cell i).2.succ ≤ ys cell_idx.2.castSucc :=
            hys_mono.monotone (Fin.mk_le_mk.mpr (by simp; omega))
          linarith [(hcell_prop i hi).2.2.2, hw.2.1]
        · have h1 : ys cell_idx.2.succ ≤ ys (cell i).2.castSucc :=
            hys_mono.monotone (Fin.mk_le_mk.mpr (by simp; omega))
          linarith [(hcell_prop i hi).2.2.1, hw.2.2]
    exact hc_not_mem (Finset.mem_image.mpr ⟨i, hi, hci⟩)
  rw [hsum_cells, Finset.sum_image hcell_inj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hp := hcell_prop i hi
  exact rectBoundaryIntegral_div_simple_zero hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
    hG hH (hH0 i hi) (hH' i hi) (hH'_ne i hi) (hcell_unique_zero i hi)

/-- Mixed-sector Hankel contour integral representation of $E_{\alpha_1, \dots, \alpha_n}$
when the variables in $S \subseteq \{1, \dots, n\}$ lie in the interior sector
$\Omega^{(+)}(\varepsilon_{\alpha_j}; \eta_{\alpha_j})$ (with pairwise distinct transformed poles
$z_l^{\alpha_i / \alpha_l} \ne z_i$) and the remaining variables $j \notin S$ lie in the
exterior region $\Omega^{(-)}(\varepsilon_{\alpha_j}; \eta_{\alpha_j})$, with
$\frac{\pi}{2}\prod_{j=1}^n \alpha_j < \eta \le \min(\pi, \pi \prod_{j=1}^n \alpha_j)$ and
$\eta \le \pi \min_{1 \le j \le n} \beta_j$. -/
theorem multivariateMittagLeffler_eq_residue_sum_add_hankelLogPolarIntegral
    {n : ℕ} {α : Fin n → ℝ} (hα : ∀ j : Fin n, 0 < α j)
    (hα₂ : ∀ j : Fin n, α j < 2) (hprod : (∏ j : Fin n, α j) < 2)
    (μ : ℂ) {ε η : ℝ} (hε : 0 < ε)
    (hη₁ : π * (∏ j : Fin n, α j) / 2 < η)
    (hη₂ : η ≤ min π (π * (∏ j : Fin n, α j)))
    (hη_min : ∀ j : Fin n, η ≤ π * betaScale α j)
    (S : Finset (Fin n)) {z : Fin n → ℂ}
    (hz_right : ∀ l ∈ S, z l ∈ hankelRightRegion (rescaledRadius ε (betaScale α l))
      (rescaledAngle η (betaScale α l)))
    (hz_left : ∀ j : Fin n, j ∉ S → z j ∈ hankelLeftRegion (rescaledRadius ε (betaScale α j))
      (rescaledAngle η (betaScale α j)))
    (hpoles : ∀ l ∈ S, ∀ i : Fin n, i ≠ l →
      z l ^ ((α i : ℂ) / (α l : ℂ)) ≠ z i) :
    multivariateMittagLeffler (fun j : Fin n ↦ (α j : ℂ)) μ z =
      (∑ l ∈ S, multivariateResidueTerm α μ z l) +
        (2 * (π : ℂ) * I * ((∏ j : Fin n, α j : ℝ) : ℂ))⁻¹ *
          Complex.hankelLogPolarIntegral (Real.log ε) η (multivariateHankelKernel α μ z) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp only [Finset.sum_empty, zero_add]
    exact multivariateMittagLeffler_eq_hankelLogPolarIntegral hα hα₂ hprod μ hε hη₁ hη₂
      fun j ↦ hz_left j (Finset.notMem_empty j)
  · let b : ℝ := ∏ j : Fin n, α j
    have hb : 0 < b := Finset.prod_pos fun j _ ↦ hα j
    have hη₀ : 0 < η := lt_trans (by positivity) hη₁
    have hη_b : η ≤ π * b := le_trans hη₂ (min_le_right _ _)
    let a : ℝ := Real.log ε
    let a' : ℝ := 1 + S.sup' hS fun i ↦ betaScale α i * Real.log ‖z i‖
    let ε' : ℝ := Real.exp a'
    have hε' : 0 < ε' := Real.exp_pos a'
    have ha'_log : Real.log ε' = a' := Real.log_exp a'
    have hz_pos : ∀ l ∈ S, 0 < ‖z l‖ := fun l hl ↦
      lt_trans (rescaledRadius_pos hε _) (mem_hankelRightRegion_iff.mp (hz_right l hl)).1
    have hz_ne : ∀ l ∈ S, z l ≠ 0 := fun l hl ↦ norm_pos_iff.mp (hz_pos l hl)
    have hz_arg_lt : ∀ l ∈ S, |(z l).arg| < rescaledAngle η (betaScale α l) := fun l hl ↦
      (mem_hankelRightRegion_iff.mp (hz_right l hl)).2
    have hη_β_pi : ∀ j : Fin n, rescaledAngle η (betaScale α j) ≤ π := fun j ↦ by
      rw [rescaledAngle_def]
      exact (div_le_iff₀ (betaScale_pos hα j)).mpr (hη_min j)
    have hz_slit : ∀ l ∈ S, z l ∈ Complex.slitPlane := by
      intro l hl
      rw [Complex.mem_slitPlane_iff]
      by_cases him : (z l).im = 0
      · left
        by_contra hre_le
        push Not at hre_le
        have hre_lt : (z l).re < 0 := lt_of_le_of_ne hre_le fun hre0 ↦
          hz_ne l hl (Complex.ext hre0 him)
        have harg_pi : (z l).arg = π := by
          have hzq : z l = ((z l).re : ℂ) := Complex.ext rfl him
          rw [hzq, Complex.arg_ofReal_of_neg hre_lt]
        have hlt := lt_of_lt_of_le (hz_arg_lt l hl) (hη_β_pi l)
        rw [harg_pi, abs_of_pos Real.pi_pos] at hlt
        exact lt_irrefl π hlt
      · exact Or.inr him
    have ha_lt_re : ∀ l ∈ S, a < betaScale α l * Real.log ‖z l‖ := by
      intro l hl
      have hr_lt : rescaledRadius ε (betaScale α l) < ‖z l‖ :=
        (mem_hankelRightRegion_iff.mp (hz_right l hl)).1
      rw [rescaledRadius_def, Real.rpow_def_of_pos hε] at hr_lt
      have hlog := Real.log_lt_log (Real.exp_pos _) hr_lt
      rw [Real.log_exp, mul_one_div] at hlog
      rw [mul_comm]
      exact (div_lt_iff₀ (betaScale_pos hα l)).mp hlog
    have ha_lt_a' : a < a' := by
      rcases hS with ⟨l₀, hl₀⟩
      have hS' : S.Nonempty := ⟨l₀, hl₀⟩
      have h1 : a < betaScale α l₀ * Real.log ‖z l₀‖ := ha_lt_re l₀ hl₀
      have h2 : betaScale α l₀ * Real.log ‖z l₀‖ ≤
          S.sup' hS' fun i ↦ betaScale α i * Real.log ‖z i‖ :=
        Finset.le_sup' (fun i ↦ betaScale α i * Real.log ‖z i‖) hl₀
      dsimp only [a']
      linarith
    have hz_all_left' : ∀ j : Fin n,
        z j ∈ hankelLeftRegion (rescaledRadius ε' (betaScale α j))
          (rescaledAngle η (betaScale α j)) := by
      intro j
      by_cases hjS : j ∈ S
      · refine mem_hankelLeftRegion_of_norm_lt ?_
        have hsup : betaScale α j * Real.log ‖z j‖ < a' := by
          have h1 := Finset.le_sup' (fun i ↦ betaScale α i * Real.log ‖z i‖) hjS
          dsimp only [a']
          linarith
        have hdiv : Real.log ‖z j‖ < a' / betaScale α j :=
          (lt_div_iff₀ (betaScale_pos hα j)).mpr (by linarith)
        calc ‖z j‖ = Real.exp (Real.log ‖z j‖) := (Real.exp_log (hz_pos j hjS)).symm
          _ < Real.exp (a' / betaScale α j) := Real.exp_lt_exp.mpr hdiv
          _ = rescaledRadius ε' (betaScale α j) := by
              rw [rescaledRadius_def, Real.rpow_def_of_pos hε', ha'_log, mul_one_div]
      · have hε_lt : rescaledRadius ε (betaScale α j) ≤ rescaledRadius ε' (betaScale α j) := by
          rw [rescaledRadius_def, rescaledRadius_def]
          exact Real.rpow_le_rpow hε.le (by
            have : ε ≤ ε' := by
              rw [← Real.exp_log hε]
              exact Real.exp_le_exp.mpr ha_lt_a'.le
            exact this) (one_div_nonneg.mpr (betaScale_pos hα j).le)
        rcases mem_hankelLeftRegion_iff.mp (hz_left j hjS) with hlt | harg
        · exact mem_hankelLeftRegion_iff.mpr (Or.inl (lt_of_lt_of_le hlt hε_lt))
        · exact mem_hankelLeftRegion_iff.mpr (Or.inr harg)
    have hML_a' := multivariateMittagLeffler_eq_hankelLogPolarIntegral hα hα₂ hprod μ hε' hη₁ hη₂
      hz_all_left'
    rw [ha'_log] at hML_a'
    have hray_int : ∀ (s : ℝ), s = η ∨ s = -η →
        IntegrableOn (fun u : ℝ ↦
          multivariateHankelKernel α μ z ((u : ℂ) + (s : ℂ) * I)) (Set.Ioi a) := by
      intro s hs
      have hden_lb : ∀ j : Fin n, ∃ m_j > 0, ∀ u ∈ Set.Ioi a,
          m_j ≤ ‖Complex.exp (((u : ℂ) + (s : ℂ) * I) / (betaScale α j : ℂ)) - z j‖ := by
        intro j
        by_cases hjS : j ∈ S
        · let m_j : ℝ := ((1 - Real.cos (rescaledAngle η (betaScale α j) - |(z j).arg|)) / 2) *
            ‖z j‖
          have hm_j : 0 < m_j := by
            have hdiff_pos : 0 < rescaledAngle η (betaScale α j) - |(z j).arg| :=
              sub_pos.mpr (hz_arg_lt j hjS)
            have hdiff_le : rescaledAngle η (betaScale α j) - |(z j).arg| ≤ π := by
              have h1 := hη_β_pi j
              have h2 := abs_nonneg (z j).arg
              linarith
            have hcos_lt : Real.cos (rescaledAngle η (betaScale α j) - |(z j).arg|) < 1 := by
              calc Real.cos (rescaledAngle η (betaScale α j) - |(z j).arg|) < Real.cos 0 :=
                    Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
                      ⟨hdiff_pos.le, hdiff_le⟩ hdiff_pos
                _ = 1 := Real.cos_zero
            exact mul_pos (by linarith) (hz_pos j hjS)
          refine ⟨m_j, hm_j, fun u _ ↦ ?_⟩
          have hw_im : |((u : ℂ) + (s : ℂ) * I).im| = η := by
            rcases hs with rfl | rfl <;> simp [abs_of_pos hη₀]
          simpa [m_j, rescaledAngle_def] using norm_exp_div_sub_ge_of_abs_arg_lt
            (betaScale_pos hα j) (hη_β_pi j) (by simpa [rescaledAngle_def] using hz_arg_lt j hjS)
            hw_im
        · obtain ⟨_, _, m_j, hm_j, hlb_j⟩ :=
            exists_local_hankelDenom_lb (betaScale_pos hα j) hε hη₀ (hz_left j hjS)
          refine ⟨m_j, hm_j, fun u hu ↦ hlb_j (z j) (Metric.mem_ball_self (by positivity))
            ((u : ℂ) + (s : ℂ) * I) (by simpa using hu.le) ?_⟩
          rcases hs with rfl | rfl <;> simp [abs_of_pos hη₀]
      choose m_j hm_j hlb_j using hden_lb
      let M : ℝ := ∏ j : Fin n, (m_j j)⁻¹
      have hM_nn : 0 ≤ M := Finset.prod_nonneg fun j _ ↦ inv_nonneg.mpr (hm_j j).le
      have hbase := integrableOn_hankelPower_ray hb hη₁ hη_b a
        (((∑ j : Fin n, α j : ℝ) + 1 - μ) / (b : ℂ)) s hs
      have hker_cont : ContinuousOn (fun u : ℝ ↦
          multivariateHankelKernel α μ z ((u : ℂ) + (s : ℂ) * I)) (Set.Ioi a) := by
        simp only [multivariateHankelKernel_def]
        refine (Continuous.continuousOn (by fun_prop)).div
          (Continuous.continuousOn (by fun_prop)) fun u hu hzero ↦ ?_
        obtain ⟨j, _, hj0⟩ := Finset.prod_eq_zero_iff.mp hzero
        have hpos_norm : 0 < ‖Complex.exp (((u : ℂ) + (s : ℂ) * I) / (betaScale α j : ℂ)) - z j‖ :=
          lt_of_lt_of_le (hm_j j) (hlb_j j u hu)
        rw [hj0, norm_zero] at hpos_norm
        exact lt_irrefl 0 hpos_norm
      refine (hbase.norm.mul_const M).mono' (hker_cont.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [multivariateHankelKernel_def]
      dsimp only [b, M]
      rw [norm_div, norm_prod, div_eq_mul_inv, ← Finset.prod_inv_distrib]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact Finset.prod_le_prod₀ (fun _ _ ↦ inv_nonneg.mpr (norm_nonneg _))
        fun j _ ↦ inv_anti₀ (hm_j j) (hlb_j j u hu)
    have hsub : multivariateMittagLeffler (fun j : Fin n ↦ (α j : ℂ)) μ z -
        (2 * (π : ℂ) * I * (b : ℂ))⁻¹ *
          Complex.hankelLogPolarIntegral a η (multivariateHankelKernel α μ z) =
        (2 * (π : ℂ) * I * (b : ℂ))⁻¹ *
          rectBoundaryIntegral (multivariateHankelKernel α μ z) a a' (-η) η := by
      have hML_b : multivariateMittagLeffler (fun j : Fin n ↦ (α j : ℂ)) μ z =
          (2 * (π : ℂ) * I * (b : ℂ))⁻¹ *
            Complex.hankelLogPolarIntegral a' η (multivariateHankelKernel α μ z) := hML_a'
      rw [hML_b, ← mul_sub]
      congr 1
      have hneg_ray : IntegrableOn (fun u : ℝ ↦
          multivariateHankelKernel α μ z ((u : ℂ) - (η : ℂ) * I)) (Set.Ioi a) := by
        refine (hray_int (-η) (Or.inr rfl)).congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
        simp [sub_eq_add_neg]
      rw [← neg_sub, hankelLogPolarIntegral_sub_eq_rectBoundaryIntegral ha_lt_a'.le hη₀.le
        (hray_int η (Or.inl rfl)) hneg_ray, neg_neg]
    let G : ℂ → ℂ := fun w ↦
      Complex.exp (Complex.exp (w / (b : ℂ)) +
        (((∑ j : Fin n, α j : ℝ) + 1 - μ) / (b : ℂ)) * w)
    let H : ℂ → ℂ := fun w ↦
      ∏ j : Fin n, (Complex.exp (w / (betaScale α j : ℂ)) - z j)
    let p : Fin n → ℂ := fun l ↦ (betaScale α l : ℂ) * Complex.log (z l)
    let H' : Fin n → ℂ := fun l ↦
      (betaScale α l : ℂ)⁻¹ * Complex.exp (p l / (betaScale α l : ℂ)) *
        ∏ i ∈ Finset.univ.erase l, (Complex.exp (p l / (betaScale α i : ℂ)) - z i)
    have hG_diff : Differentiable ℂ G := by dsimp only [G]; fun_prop
    have hH_diff : Differentiable ℂ H := by dsimp only [H]; fun_prop
    have hp_re : ∀ l ∈ S, a < (p l).re ∧ (p l).re < a' := by
      intro l hl
      have hre : (p l).re = betaScale α l * Real.log ‖z l‖ := by
        dsimp only [p]
        rw [Complex.re_ofReal_mul, Complex.log_re]
      rw [hre]
      refine ⟨ha_lt_re l hl, ?_⟩
      have hsup := Finset.le_sup' (fun i ↦ betaScale α i * Real.log ‖z i‖) hl
      dsimp only [a']
      linarith
    have hp_im : ∀ l ∈ S, -η < (p l).im ∧ (p l).im < η := by
      intro l hl
      have him : (p l).im = betaScale α l * (z l).arg := by
        dsimp only [p]
        rw [Complex.im_ofReal_mul, Complex.log_im]
      rw [him]
      have harg_lt : |(z l).arg| < η / betaScale α l := by
        simpa [rescaledAngle_def] using hz_arg_lt l hl
      have habs_lt : |betaScale α l * (z l).arg| < η := by
        rw [abs_mul, abs_of_pos (betaScale_pos hα l)]
        exact (lt_div_iff₀' (betaScale_pos hα l)).mp harg_lt
      exact abs_lt.mp habs_lt
    have hp_exp_other : ∀ l ∈ S, ∀ i : Fin n, i ≠ l →
        Complex.exp (p l / (betaScale α i : ℂ)) = z l ^ ((α i : ℂ) / (α l : ℂ)) := by
      intro l hl i _
      have hβlℂ : (betaScale α l : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (betaScale_pos hα l).ne'
      have hβiℂ : (betaScale α i : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (betaScale_pos hα i).ne'
      have hαlℂ : (α l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hα l).ne'
      have hβl_αl : (betaScale α l : ℂ) * (α l : ℂ) = (b : ℂ) := by
        exact_mod_cast betaScale_mul_self α l (hα l).ne'
      have hβi_αi : (betaScale α i : ℂ) * (α i : ℂ) = (b : ℂ) := by
        exact_mod_cast betaScale_mul_self α i (hα i).ne'
      have hratio : p l / (betaScale α i : ℂ) =
          Complex.log (z l) * ((α i : ℂ) / (α l : ℂ)) := by
        dsimp only [p]
        have h1 : (betaScale α l : ℂ) / (betaScale α i : ℂ) = (α i : ℂ) / (α l : ℂ) := by
          apply (div_eq_div_iff hβiℂ hαlℂ).mpr
          calc (betaScale α l : ℂ) * (α l : ℂ) = (b : ℂ) := hβl_αl
            _ = (betaScale α i : ℂ) * (α i : ℂ) := hβi_αi.symm
            _ = (α i : ℂ) * (betaScale α i : ℂ) := mul_comm _ _
        rw [mul_div_right_comm, h1, mul_comm]
      rw [hratio, Complex.cpow_def_of_ne_zero (hz_ne l hl)]
    have hp_inj : Set.InjOn p S := by
      intro l₁ hl₁ l₂ hl₂ heq
      by_contra hne
      have h1 := hp_exp_other l₁ hl₁ l₂ (Ne.symm hne)
      have hβ2ℂ : (betaScale α l₂ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (betaScale_pos hα l₂).ne'
      have h2 : Complex.exp (p l₂ / (betaScale α l₂ : ℂ)) = z l₂ := by
        dsimp only [p]
        rw [mul_div_cancel_left₀ _ hβ2ℂ, Complex.exp_log (hz_ne l₂ hl₂)]
      rw [heq, h2] at h1
      exact hpoles l₁ hl₁ l₂ (Ne.symm hne) h1.symm
    have hH0 : ∀ l ∈ S, H (p l) = 0 := by
      intro l hl
      dsimp only [H]
      refine Finset.prod_eq_zero (Finset.mem_univ l) ?_
      have hβlℂ : (betaScale α l : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (betaScale_pos hα l).ne'
      dsimp only [p]
      rw [mul_div_cancel_left₀ _ hβlℂ, Complex.exp_log (hz_ne l hl), sub_self]
    have hH_zeros : ∀ w ∈ Set.Icc a a' ×ℂ Set.Icc (-η) η, H w = 0 → ∃ l ∈ S, w = p l := by
      intro w hw hzero
      dsimp only [H] at hzero
      obtain ⟨l, _, hl_eq⟩ := Finset.prod_eq_zero_iff.mp hzero
      rw [sub_eq_zero] at hl_eq
      have hβl : 0 < betaScale α l := betaScale_pos hα l
      have hβlℂ : (betaScale α l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβl.ne'
      have him_abs : |(w / (betaScale α l : ℂ)).im| ≤ rescaledAngle η (betaScale α l) := by
        rw [Complex.div_ofReal_im, abs_div, abs_of_pos hβl, rescaledAngle_def]
        exact div_le_div_of_nonneg_right (abs_le.mpr hw.2) hβl.le
      have hlS : l ∈ S := by
        by_contra hnotS
        rcases mem_hankelLeftRegion_iff.mp (hz_left l hnotS) with hnorm_lt | harg_gt
        · have hexp_ge : rescaledRadius ε (betaScale α l) ≤ ‖z l‖ := by
            rw [← hl_eq, Complex.norm_exp, Complex.div_ofReal_re, rescaledRadius_def,
              Real.rpow_def_of_pos hε]
            exact Real.exp_le_exp.mpr
              (by rw [mul_one_div]; exact div_le_div_of_nonneg_right hw.1.1 hβl.le)
          linarith
        · rcases eq_or_lt_of_le (hη_β_pi l) with heq_pi | hlt_pi
          · linarith [Complex.abs_arg_le_pi (z l)]
          · have him_Ioc : (w / (betaScale α l : ℂ)).im ∈ Set.Ioc (-π) π := by
              have hlt := lt_of_le_of_lt him_abs hlt_pi
              exact ⟨(abs_lt.mp hlt).1, (abs_lt.mp hlt).2.le⟩
            have harg_eq : (z l).arg = (w / (betaScale α l : ℂ)).im := by
              rw [← hl_eq, Complex.arg_exp]
              exact (toIocMod_eq_self Real.two_pi_pos).mpr
                (by simpa [sub_neg_eq_add, two_mul] using him_Ioc)
            have habs_le : |(z l).arg| ≤ rescaledAngle η (betaScale α l) := by
              rwa [harg_eq]
            linarith
      refine ⟨l, hlS, ?_⟩
      have him_ne_pi : (w / (betaScale α l : ℂ)).im ≠ π := by
        intro hpi
        have hre_neg : (z l).re < 0 := by
          rw [← hl_eq, Complex.exp_re, hpi, Real.cos_pi, mul_neg_one, neg_lt_zero]
          exact Real.exp_pos _
        have him_zero : (z l).im = 0 := by
          rw [← hl_eq, Complex.exp_im, hpi, Real.sin_pi, mul_zero]
        rcases Complex.mem_slitPlane_iff.mp (hz_slit l hlS) with hpos | him
        · linarith
        · exact him him_zero
      have him_Ioc : (w / (betaScale α l : ℂ)).im ∈ Set.Ioc (-π) π := by
        have hle := le_trans him_abs (hη_β_pi l)
        exact ⟨lt_of_le_of_ne (abs_le.mp hle).1 (by
          intro hneg_pi
          have hre_neg : (z l).re < 0 := by
            rw [← hl_eq, Complex.exp_re, ← hneg_pi, Real.cos_neg, Real.cos_pi, mul_neg_one,
              neg_lt_zero]
            exact Real.exp_pos _
          have him_zero : (z l).im = 0 := by
            rw [← hl_eq, Complex.exp_im, ← hneg_pi, Real.sin_neg, Real.sin_pi, neg_zero, mul_zero]
          rcases Complex.mem_slitPlane_iff.mp (hz_slit l hlS) with hpos | him
          · linarith
          · exact him him_zero), (abs_le.mp hle).2⟩
      have hlog_eq : Complex.log (z l) = w / (betaScale α l : ℂ) := by
        rw [← hl_eq]
        exact Complex.log_exp him_Ioc.1 him_Ioc.2
      dsimp only [p]
      rw [hlog_eq, mul_div_cancel₀ _ hβlℂ]
    have hH' : ∀ l ∈ S, HasDerivAt H (H' l) (p l) := by
      intro l hl
      let f₁ : ℂ → ℂ := fun w ↦ Complex.exp (w / (betaScale α l : ℂ)) - z l
      let f₂ : ℂ → ℂ := fun w ↦
        ∏ i ∈ Finset.univ.erase l, (Complex.exp (w / (betaScale α i : ℂ)) - z i)
      have hHeq : H = fun w ↦ f₁ w * f₂ w := by
        ext w; dsimp only [H, f₁, f₂]
        exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)).symm
      have hf₁0 : f₁ (p l) = 0 := by
        have hβlℂ : (betaScale α l : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (betaScale_pos hα l).ne'
        dsimp only [f₁, p]
        rw [mul_div_cancel_left₀ _ hβlℂ, Complex.exp_log (hz_ne l hl), sub_self]
      have hd1 : HasDerivAt f₁
          ((betaScale α l : ℂ)⁻¹ * Complex.exp (p l / (betaScale α l : ℂ))) (p l) := by
        have hd_div : HasDerivAt (fun w : ℂ ↦ w / (betaScale α l : ℂ))
            ((betaScale α l : ℂ)⁻¹) (p l) := by
          simpa using (hasDerivAt_id (p l)).div_const (betaScale α l : ℂ)
        simpa [f₁, mul_comm] using (Complex.hasDerivAt_exp _).comp (p l) hd_div |>.sub_const (z l)
      have hd2 : HasDerivAt f₂ (deriv f₂ (p l)) (p l) :=
        ((by dsimp only [f₂]; fun_prop : Differentiable ℂ f₂) (p l)).hasDerivAt
      rw [hHeq]
      convert hd1.mul hd2 using 1
      dsimp only [H', f₂]
      rw [hf₁0, zero_mul, add_zero]
    have hH'_ne : ∀ l ∈ S, H' l ≠ 0 := by
      intro l hl
      dsimp only [H']
      have hβlℂ : (betaScale α l : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (betaScale_pos hα l).ne'
      refine mul_ne_zero (mul_ne_zero (inv_ne_zero hβlℂ) (Complex.exp_ne_zero _)) ?_
      rw [Finset.prod_ne_zero_iff]
      intro i hi
      rw [hp_exp_other l hl i (Finset.ne_of_mem_erase hi)]
      exact sub_ne_zero.mpr (hpoles l hl i (Finset.ne_of_mem_erase hi))
    have hrect := rectBoundaryIntegral_finset_poles ha_lt_a' (by linarith : -η < η)
      hG_diff hH_diff S p hp_inj hp_re hp_im hH0 hH_zeros H' hH' hH'_ne
    have hker_eq : (fun w : ℂ ↦ G w / H w) = multivariateHankelKernel α μ z := rfl
    rw [hker_eq] at hrect
    rw [sub_eq_iff_eq_add] at hsub
    change multivariateMittagLeffler (fun j : Fin n ↦ (α j : ℂ)) μ z =
      (2 * (π : ℂ) * I * (b : ℂ))⁻¹ *
        rectBoundaryIntegral (multivariateHankelKernel α μ z) a a' (-η) η +
      (2 * (π : ℂ) * I * (b : ℂ))⁻¹ *
        Complex.hankelLogPolarIntegral a η (multivariateHankelKernel α μ z) at hsub
    rw [hsub, hrect]
    congr 1
    dsimp only [b]
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [mul_assoc]
    exact residue_term_eq_pole_ratio hα μ (hz_slit l hl)

/-- **Lemma 5.2 (`\label{l5.2}`, eqs. `\label{5.7}`–`\label{5.9}`)**:
Hankel contour integral representation of $E_{\alpha_1, \dots, \alpha_n}(z_1, \dots, z_n; \mu)$
when $z_j \in \Omega^{(+)}(\varepsilon_{\alpha_j}; \eta_{\alpha_j})$ for all $j = 1, \dots, n$,
with pairwise distinct transformed poles $z_l^{\alpha_i / \alpha_l} \ne z_i$ ($i \ne l$) and
$\frac{\pi}{2}\prod_{j=1}^n \alpha_j < \eta \le \min(\pi, \pi \prod_{j=1}^n \alpha_j)$,
$\eta \le \pi \min_{1 \le j \le n} \beta_j$. -/
theorem multivariateMittagLeffler_eq_residue_sum_add_hankelLogPolarIntegral_all
    {n : ℕ} {α : Fin n → ℝ} (hα : ∀ j : Fin n, 0 < α j)
    (hα₂ : ∀ j : Fin n, α j < 2) (hprod : (∏ j : Fin n, α j) < 2)
    (μ : ℂ) {ε η : ℝ} (hε : 0 < ε)
    (hη₁ : π * (∏ j : Fin n, α j) / 2 < η)
    (hη₂ : η ≤ min π (π * (∏ j : Fin n, α j)))
    (hη_min : ∀ j : Fin n, η ≤ π * betaScale α j)
    {z : Fin n → ℂ}
    (hz : ∀ j : Fin n, z j ∈ hankelRightRegion (rescaledRadius ε (betaScale α j))
      (rescaledAngle η (betaScale α j)))
    (hpoles : ∀ l i : Fin n, i ≠ l → z l ^ ((α i : ℂ) / (α l : ℂ)) ≠ z i) :
    multivariateMittagLeffler (fun j : Fin n ↦ (α j : ℂ)) μ z =
      (∑ l : Fin n, multivariateResidueTerm α μ z l) +
        (2 * (π : ℂ) * I * ((∏ j : Fin n, α j : ℝ) : ℂ))⁻¹ *
          Complex.hankelLogPolarIntegral (Real.log ε) η (multivariateHankelKernel α μ z) :=
  multivariateMittagLeffler_eq_residue_sum_add_hankelLogPolarIntegral hα hα₂ hprod μ hε hη₁ hη₂
    hη_min Finset.univ (fun l _ ↦ hz l) (fun j hj ↦ (hj (Finset.mem_univ j)).elim)
    (fun l _ i hil ↦ hpoles l i hil)

end Papers.arxiv_2607_19103
