module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamidreza Abin, Amin Gohari, "On the
   Subadditivity of Mutual f-Information", arXiv:2610.21231 (v1),
   https://arxiv.org/abs/2610.21231. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Papers.arxiv_2610_21231.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Convex.Deriv

/-!
# Generalized Variance Functional and Concavity

This module formalizes the generalized variance functional $\mathcal{L}_{u, p}$ and its
concavity on the positive probability simplex under both the second-order differential condition
of Theorem 1 and the affine regime $g(x) = a x + b$ ($b \le a$) recovering $x \log x$ and
$(x - 1) \log x$, for *On the Subadditivity of Mutual $f$-Information* (`arXiv:2610.21231v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_21231.genVarianceFunctional`,
  `Papers.arxiv_2610_21231.concaveOn_genVarianceFunctional_of_diff_cond`,
  `Papers.arxiv_2610_21231.concaveOn_genVarianceFunctional_of_eqOn_affine`:
  generalized variance functional
  $\mathcal{L}_{u, p}(q) = \mathbb{E}_p[g(q/p)(u - \mathbb{E}_q u)^2]$ and its concavity on the
  positive probability simplex.

## Source correspondence

* `For_ITW2_cleanedup.tex` (`arXiv:2610.21231v1`):
  Appendix `\label{app:mutual-f-subadditivity}`, `\label{iu:1}`.

## Formalization Notes

None.
-/

public section

universe u

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2610_21231

/-! ### Generalized variance functional $\mathcal{L}_{u, p}(q)$ and concavity -/

section GenVarianceFunctional

/-- Generalized variance functional
$\mathcal{L}_{u, p}(q) = \sum_x p(x)\,g(q(x)/p(x))\,(u(x) - \sum_{x'} q(x') u(x'))^2$ on a finite
alphabet `α`. -/
noncomputable def genVarianceFunctional (g : ℝ → ℝ) {α : Type*} [Fintype α]
    (u p q : α → ℝ) : ℝ :=
  ∑ x : α, p x * g (q x / p x) * (u x - ∑ x' : α, q x' * u x') ^ 2

/-- Unapplied definitional unfolding of `genVarianceFunctional`. -/
theorem genVarianceFunctional_def (g : ℝ → ℝ) {α : Type*} [Fintype α] (u p : α → ℝ) :
    genVarianceFunctional g u p =
      fun q ↦ ∑ x : α, p x * g (q x / p x) * (u x - ∑ x' : α, q x' * u x') ^ 2 := by
  rfl

/-- Pointwise evaluation of `genVarianceFunctional`. -/
@[simp]
theorem genVarianceFunctional_apply (g : ℝ → ℝ) {α : Type*} [Fintype α] (u p q : α → ℝ) :
    genVarianceFunctional g u p q =
      ∑ x : α, p x * g (q x / p x) * (u x - ∑ x' : α, q x' * u x') ^ 2 := by
  rfl

private lemma convex_posSimplex (α : Type*) [Fintype α] :
    Convex ℝ {q : α → ℝ | (∀ x, 0 < q x) ∧ ∑ x, q x = 1} := by
  rintro q₀ ⟨hq₀_pos, hq₀_sum⟩ q₁ ⟨hq₁_pos, hq₁_sum⟩ a b ha hb hab
  refine ⟨fun x ↦ ?_, by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hq₀_sum, hq₁_sum, hab]⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_mul, zero_add] at hab ⊢; rw [hab, one_mul]; exact hq₁_pos x
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hq₀_pos x)) (mul_nonneg hb (hq₁_pos x).le)

private lemma contDiffOn_two_hasDerivAt {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Set.Ioi 0))
    {y : ℝ} (hy : 0 < y) :
    HasDerivAt g (deriv g y) y ∧ HasDerivAt (deriv g) (deriv (deriv g) y) y :=
  ⟨((hg.differentiableOn (by norm_num) y hy).differentiableAt
      (isOpen_Ioi.mem_nhds hy)).hasDerivAt,
    (((hg.deriv_of_isOpen isOpen_Ioi (m := 1) (by norm_num)).differentiableOn
      (by norm_num) y hy).differentiableAt (isOpen_Ioi.mem_nhds hy)).hasDerivAt⟩

private lemma hasDerivAt_affine_div {a b c t : ℝ} :
    HasDerivAt (fun s ↦ (a + s * b) / c) (b / c) t :=
  (((hasDerivAt_id t).mul_const b).const_add a).congr_deriv (by simp) |>.div_const c

private lemma hasDerivAt_sub_mul_sq {μ' u : ℝ} {μ : ℝ → ℝ} {t : ℝ} (hμ : HasDerivAt μ μ' t) :
    HasDerivAt (fun s ↦ u - μ s) (-μ') t ∧
      HasDerivAt (fun s ↦ (u - μ s) ^ 2) (-2 * μ' * (u - μ t)) t := by
  have hsub : HasDerivAt (fun s ↦ u - μ s) (-μ') t := by
    simpa using (hasDerivAt_const t u).fun_sub hμ
  exact ⟨hsub, (hsub.fun_pow 2).congr_deriv (by ring)⟩

/-- Concavity of `genVarianceFunctional g u p` on the positive probability simplex under the
second-order differential condition on `g`. -/
theorem concaveOn_genVarianceFunctional_of_diff_cond {g : ℝ → ℝ} {α : Type*} [Fintype α]
    (u p : α → ℝ) (hp_pos : ∀ x, 0 < p x) (hp_sum : ∑ x, p x = 1)
    (hg_c2 : ContDiffOn ℝ 2 g (Set.Ioi 0))
    (hg_neg : ∀ x > 0, deriv (deriv g) x < 0)
    (hbound : ∃ η_g > 0, ∃ ℓ_g : ℝ, ∀ x > 0,
      g x + 2 * (deriv g x - η_g) ^ 2 / (-deriv (deriv g) x) ≤ 2 * η_g + (x - 1) * ℓ_g) :
    ConcaveOn ℝ {q : α → ℝ | (∀ x, 0 < q x) ∧ ∑ x, q x = 1}
      (genVarianceFunctional g u p) := by
  obtain ⟨η_g, -, ℓ_g, h_ineq⟩ := hbound
  refine ⟨convex_posSimplex α, ?_⟩
  rintro q₀ hq₀ q₁ hq₁ a b ha hb hab
  let k : α → ℝ := fun x ↦ q₁ x - q₀ x
  let qt : ℝ → α → ℝ := fun t x ↦ (1 - t) * q₀ x + t * q₁ x
  have hqt_eq : ∀ t x, qt t x = q₀ x + t * k x := fun t x ↦ by dsimp [qt, k]; ring
  have hqt_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      qt t ∈ {q : α → ℝ | (∀ x, 0 < q x) ∧ ∑ x, q x = 1} := fun t ht ↦
    convex_posSimplex α hq₀ hq₁ (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hk_sum : ∑ x : α, k x = 0 := by simp [k, Finset.sum_sub_distrib, hq₁.2, hq₀.2]
  let γ_tilde : ℝ := ∑ x : α, k x * u x
  let μt : ℝ → ℝ := fun t ↦ ∑ x' : α, qt t x' * u x'
  have hμt_deriv : ∀ t : ℝ, HasDerivAt μt γ_tilde t := fun t ↦
    HasDerivAt.fun_sum fun x' _ ↦ by
      simp_rw [hqt_eq]
      exact (by simpa using ((hasDerivAt_id t).mul_const (k x')).const_add (q₀ x') :
        HasDerivAt (fun s ↦ q₀ x' + s * k x') (k x') t).mul_const (u x')
  let φ : ℝ → ℝ := fun t ↦ genVarianceFunctional g u p (qt t)
  let φ1 : ℝ → ℝ := fun t ↦ ∑ x : α, (k x * deriv g (qt t x / p x) * (u x - μt t) ^ 2 -
    2 * γ_tilde * p x * g (qt t x / p x) * (u x - μt t))
  let φ2 : ℝ → ℝ := fun t ↦ ∑ x : α, p x * ((((u x - μt t) * k x / p x) ^ 2 *
    deriv (deriv g) (qt t x / p x)) -
      4 * ((u x - μt t) * k x / p x) * γ_tilde * deriv g (qt t x / p x) +
      2 * γ_tilde ^ 2 * g (qt t x / p x))
  have hφ_cont : ContinuousOn φ (Set.Icc 0 1) := continuousOn_finsetSum Finset.univ fun x _ ↦
    (continuousOn_const.mul (hg_c2.continuousOn.comp (by dsimp only [qt]; fun_prop)
      fun t ht ↦ div_pos ((hqt_mem t ht).1 x) (hp_pos x))).mul (by dsimp only [μt, qt]; fun_prop)
  have hφ_d1 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ (φ1 t) t := fun t ht ↦
    HasDerivAt.fun_sum fun x _ ↦ by
      have hpx := hp_pos x
      obtain ⟨hdg, -⟩ := contDiffOn_two_hasDerivAt hg_c2
        (div_pos ((hqt_mem t ⟨ht.1.le, ht.2.le⟩).1 x) hpx)
      have hlin : HasDerivAt (fun s ↦ qt s x / p x) (k x / p x) t := by
        simp_rw [hqt_eq]; exact hasDerivAt_affine_div
      have hpg : HasDerivAt (fun s ↦ p x * g (qt s x / p x)) (k x * deriv g (qt t x / p x)) t :=
        ((hdg.comp t hlin).const_mul (p x)).congr_deriv (by field_simp [hpx.ne'])
      exact (hpg.fun_mul (hasDerivAt_sub_mul_sq (hμt_deriv t)).2).congr_deriv (by ring)
  have hφ_d2 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ1 (φ2 t) t := fun t ht ↦
    HasDerivAt.fun_sum fun x _ ↦ by
      have hpx := hp_pos x
      obtain ⟨hdg, hddg⟩ := contDiffOn_two_hasDerivAt hg_c2
        (div_pos ((hqt_mem t ⟨ht.1.le, ht.2.le⟩).1 x) hpx)
      have hlin : HasDerivAt (fun s ↦ qt s x / p x) (k x / p x) t := by
        simp_rw [hqt_eq]; exact hasDerivAt_affine_div
      obtain ⟨hsub, hsq⟩ := hasDerivAt_sub_mul_sq (u := u x) (hμt_deriv t)
      have hdg_comp : HasDerivAt (fun s ↦ deriv g (qt s x / p x))
          (deriv (deriv g) (qt t x / p x) * (k x / p x)) t := hddg.comp (h₂ := deriv g) t hlin
      have hg_comp : HasDerivAt (fun s ↦ g (qt s x / p x))
          (deriv g (qt t x / p x) * (k x / p x)) t := hdg.comp t hlin
      refine (((hdg_comp.const_mul (k x)).fun_mul hsq).fun_sub
        ((hg_comp.const_mul (2 * γ_tilde * p x)).fun_mul hsub)).congr_deriv ?_
      field_simp [hpx.ne']; ring
  have hφ2_nonpos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, φ2 t ≤ 0 := by
    intro t ht; have ht_cc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    let ω : α → ℝ := fun x ↦ (u x - μt t) * k x / p x
    have hω_sum : ∑ x : α, p x * ω x = γ_tilde := by
      have hcongr : ∀ x : α, p x * ω x = k x * u x - μt t * k x := fun x ↦ by
        dsimp [ω]; field_simp [(hp_pos x).ne']
      simp_rw [hcongr, Finset.sum_sub_distrib, ← Finset.mul_sum, hk_sum, mul_zero, sub_zero]; rfl
    have hterm : ∀ x : α, p x * (ω x ^ 2 * deriv (deriv g) (qt t x / p x) -
          4 * ω x * γ_tilde * deriv g (qt t x / p x) + 2 * γ_tilde ^ 2 * g (qt t x / p x)) =
        p x * ((ω x * deriv (deriv g) (qt t x / p x) -
            2 * γ_tilde * (deriv g (qt t x / p x) - η_g)) ^ 2 / deriv (deriv g) (qt t x / p x) +
          2 * γ_tilde ^ 2 * (g (qt t x / p x) +
            2 * (deriv g (qt t x / p x) - η_g) ^ 2 / (-deriv (deriv g) (qt t x / p x)))) -
        4 * γ_tilde * η_g * (p x * ω x) := fun x ↦ by
      have hne := (hg_neg _ (div_pos ((hqt_mem t ht_cc).1 x) (hp_pos x))).ne
      field_simp [hne, neg_ne_zero.mpr hne]; ring
    have hsplit : φ2 t = (∑ x : α, p x * ((ω x * deriv (deriv g) (qt t x / p x) -
          2 * γ_tilde * (deriv g (qt t x / p x) - η_g)) ^ 2 / deriv (deriv g) (qt t x / p x) +
        2 * γ_tilde ^ 2 * (g (qt t x / p x) +
          2 * (deriv g (qt t x / p x) - η_g) ^ 2 / (-deriv (deriv g) (qt t x / p x))))) -
      4 * γ_tilde ^ 2 * η_g := by
      dsimp only [φ2]
      simp_rw [show ∀ x : α, (u x - μt t) * k x / p x = ω x from fun _ ↦ rfl]
      rw [Finset.sum_congr rfl fun x _ ↦ hterm x, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hω_sum]; ring
    have hsum_le : (∑ x : α, p x * ((ω x * deriv (deriv g) (qt t x / p x) -
            2 * γ_tilde * (deriv g (qt t x / p x) - η_g)) ^ 2 / deriv (deriv g) (qt t x / p x) +
          2 * γ_tilde ^ 2 * (g (qt t x / p x) +
            2 * (deriv g (qt t x / p x) - η_g) ^ 2 / (-deriv (deriv g) (qt t x / p x))))) ≤
        ∑ x : α, p x * (2 * γ_tilde ^ 2 * (2 * η_g + (qt t x / p x - 1) * ℓ_g)) :=
      Finset.sum_le_sum fun x _ ↦ by
        have hr_pos := div_pos ((hqt_mem t ht_cc).1 x) (hp_pos x)
        have hA1 := div_nonpos_of_nonneg_of_nonpos (sq_nonneg
          (ω x * deriv (deriv g) (qt t x / p x) - 2 * γ_tilde * (deriv g (qt t x / p x) - η_g)))
          (hg_neg _ hr_pos).le
        have hA2 := mul_le_mul_of_nonneg_left (h_ineq _ hr_pos)
          (by positivity : 0 ≤ 2 * γ_tilde ^ 2)
        exact mul_le_mul_of_nonneg_left (by linarith) (hp_pos x).le
    have hrhs_eq : (∑ x : α, p x * (2 * γ_tilde ^ 2 * (2 * η_g + (qt t x / p x - 1) * ℓ_g))) =
        4 * γ_tilde ^ 2 * η_g := by
      have hlin : ∀ x : α, p x * (2 * γ_tilde ^ 2 * (2 * η_g + (qt t x / p x - 1) * ℓ_g)) =
          4 * γ_tilde ^ 2 * η_g * p x + 2 * γ_tilde ^ 2 * ℓ_g * (qt t x - p x) := fun x ↦ by
        field_simp [(hp_pos x).ne']; ring
      rw [Finset.sum_congr rfl fun x _ ↦ hlin x, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, Finset.sum_sub_distrib, hp_sum, (hqt_mem t ht_cc).2, sub_self,
        mul_zero, add_zero, mul_one]
    linarith
  have hi : interior (Set.Icc (0 : ℝ) 1) = Set.Ioo 0 1 := interior_Icc
  have h1d := (concaveOn_of_hasDerivWithinAt2_nonpos (f' := φ1) (f'' := φ2) (convex_Icc 0 1)
    hφ_cont (fun t ht ↦ (hφ_d1 t (hi ▸ ht)).hasDerivWithinAt)
    (fun t ht ↦ (hφ_d2 t (hi ▸ ht)).hasDerivWithinAt)
    (fun t ht ↦ hφ2_nonpos t (hi ▸ ht))).2
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) ha hb hab
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at h1d
  have hφ0 : φ 0 = genVarianceFunctional g u p q₀ := by dsimp [φ, qt]; congr 1; ext x; ring
  have hφ1 : φ 1 = genVarianceFunctional g u p q₁ := by dsimp [φ, qt]; congr 1; ext x; ring
  have hφb : φ b = genVarianceFunctional g u p (a • q₀ + b • q₁) := by
    dsimp [φ, qt]; congr 1; ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -q₀ x * hab
  rwa [hφ0, hφ1, hφb] at h1d

/-- Concavity of `genVarianceFunctional g u p` on the positive probability simplex when
`g x = a * x + b` on `(0, ∞)` with `b ≤ a` (covering both $g(x) = x$ and $g(x) = x + 1$). -/
theorem concaveOn_genVarianceFunctional_of_eqOn_affine {g : ℝ → ℝ} {a b : ℝ} (hba : b ≤ a)
    (hg : ∀ x > 0, g x = a * x + b) {α : Type*} [Fintype α]
    (u p : α → ℝ) (hp_pos : ∀ x, 0 < p x) (hp_sum : ∑ x, p x = 1) :
    ConcaveOn ℝ {q : α → ℝ | (∀ x, 0 < q x) ∧ ∑ x, q x = 1}
      (genVarianceFunctional g u p) := by
  have heval : ∀ q ∈ {q : α → ℝ | (∀ x, 0 < q x) ∧ ∑ x, q x = 1},
      genVarianceFunctional g u p q = a * (∑ x, q x * u x ^ 2) + b * (∑ x, p x * u x ^ 2) -
        2 * b * (∑ x, p x * u x) * (∑ x, q x * u x) - (a - b) * (∑ x, q x * u x) ^ 2 := by
    rintro q ⟨hq_pos, hq_sum⟩; rw [genVarianceFunctional_apply]; set μq : ℝ := ∑ x', q x' * u x'
    have hterm : ∀ x : α, p x * g (q x / p x) * (u x - μq) ^ 2 =
        a * (q x * u x ^ 2 - 2 * μq * (q x * u x) + μq ^ 2 * q x) +
        b * (p x * u x ^ 2 - 2 * μq * (p x * u x) + μq ^ 2 * p x) := fun x ↦ by
      rw [hg (q x / p x) (div_pos (hq_pos x) (hp_pos x))]; field_simp [(hp_pos x).ne']; ring
    rw [Finset.sum_congr rfl fun x _ ↦ hterm x, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, hq_sum, hp_sum]; ring
  refine ⟨convex_posSimplex α, ?_⟩
  rintro q₀ hq₀ q₁ hq₁ t₀ t₁ ht₀ ht₁ ht₀₁
  simp only [smul_eq_mul]
  rw [heval q₀ hq₀, heval q₁ hq₁,
    heval (t₀ • q₀ + t₁ • q₁) (convex_posSimplex α hq₀ hq₁ ht₀ ht₁ ht₀₁)]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hlin (w : α → ℝ) : ∑ x, (t₀ * q₀ x + t₁ * q₁ x) * w x =
      t₀ * (∑ x, q₀ x * w x) + t₁ * (∑ x, q₁ x * w x) := by
    simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hlin (fun x ↦ u x ^ 2), hlin u]
  set μ₀ := ∑ x, q₀ x * u x; set μ₁ := ∑ x, q₁ x * u x
  have hsq : (t₀ * μ₀ + t₁ * μ₁) ^ 2 ≤ t₀ * μ₀ ^ 2 + t₁ * μ₁ ^ 2 := by
    have hdiff : (t₀ * μ₀ ^ 2 + t₁ * μ₁ ^ 2) - (t₀ * μ₀ + t₁ * μ₁) ^ 2 =
        t₀ * t₁ * (μ₀ - μ₁) ^ 2 + (1 - (t₀ + t₁)) * (t₀ * μ₀ ^ 2 + t₁ * μ₁ ^ 2) := by ring
    rw [ht₀₁, sub_self, zero_mul, add_zero] at hdiff
    linarith [mul_nonneg (mul_nonneg ht₀ ht₁) (sq_nonneg (μ₀ - μ₁))]
  have hquad := mul_le_mul_of_nonneg_left hsq (sub_nonneg.mpr hba)
  have hconst : (t₀ + t₁) * (b * ∑ x, p x * u x ^ 2) = b * ∑ x, p x * u x ^ 2 := by
    rw [ht₀₁, one_mul]
  linarith

end GenVarianceFunctional

end Papers.arxiv_2610_21231
