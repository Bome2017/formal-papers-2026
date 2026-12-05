module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc Ramsès Talla Waffo, "Asymptotic zero
   distribution of the polynomials $\widetildeΞ_n$", arXiv:2602.20192 (v1),
   https://arxiv.org/abs/2602.20192. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_20192.LimitLaw

import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Compiling Counterexamples for Source Discrepancies

This module formalizes Lean 4 counterexamples on $\mathbb{C} \setminus [0, 1]$ for two statement
discrepancies in `arXiv:2602.20192v1`:

1. **Analytic branch of $\sqrt{z}$ and $|u(z)| < 1$ on $\mathbb{C} \setminus [0, 1]$**:
   No continuous (hence no analytic) square-root branch $f : \mathbb{C} \setminus [0, 1] \to
   \mathbb{C}$ with $f(z)^2 = z$ exists, because analytic continuation around the circle $|z| = 2$
   changes the sign of $\sqrt{z}$. Moreover, for every negative real $z = -t \in (-\infty, 0)
   \subset \mathbb{C} \setminus [0, 1]$ and every square root $w$ with $w^2 = -t$, the Cayley
   transform $u = (w - 1)/(w + 1)$ lies on the unit circle $|u| = 1$ rather than inside the open
   unit disk $|u| < 1$.
2. **Leading-term factor in the limiting Stieltjes transform formula**:
   The displayed equation `\label{eq:s-limit}` in the proof of `\label{thm:limiting-density}`
   contains a factor of $1 / (2\sqrt{z}(1 + \sqrt{z}))$ in place of $1 / (\sqrt{z}(1 + \sqrt{z}))$,
   which differs from the true limiting Stieltjes transform `limitStieltjesExplicit` on
   $\mathbb{C} \setminus [0, 1]$ (for example, at $z = 4$, the difference equals $1/12$).

## Main declarations

* `Papers.«arxiv-2602.20192».neg_one_mem_slitDomain`: $-1 \in \mathbb{C} \setminus [0, 1]$.
* `Papers.«arxiv-2602.20192».forall_neg_real_norm_mobius_eq_one` &
  `Papers.«arxiv-2602.20192».forall_sq_eq_neg_one_norm_mobius_eq_one`: $|(w - 1)/(w + 1)| = 1$
  whenever $w^2 = -t$ ($t > 0$), and in particular when $w^2 = -1$.
* `Papers.«arxiv-2602.20192».not_exists_continuous_sqrt_on_slitDomain`: non-existence of a
  continuous square root on $\mathbb{C} \setminus [0, 1]$.
* `Papers.«arxiv-2602.20192».limitStieltjesTypo`: the expression displayed in `\label{eq:s-limit}`.
* `Papers.«arxiv-2602.20192».four_mem_slitDomain`,
  `Papers.«arxiv-2602.20192».limitStieltjesExplicit_sub_limitStieltjesTypo_at_four`, &
  `Papers.«arxiv-2602.20192».limitStieltjesTypo_ne_limitStieltjesExplicit_at_four`: evaluation at
  $z = 4 \in \mathbb{C} \setminus [0, 1]$ showing `limitStieltjesTypo 4 ≠ limitStieltjesExplicit 4`.

## Source correspondence

* `arXiv:2602.20192v1`, `article3.tex`, `\label{lem:s-n-limit}` (lines 410–414) and
  `\label{eq:s-limit}` inside the proof of `\label{thm:limiting-density}` (lines 547–556).
-/

@[expose] public section

open Filter Metric Set Topology

namespace Papers.arxiv_2602_20192

/-! ### Discrepancy 1: Square-root monodromy and unit-circle boundary on $(-\infty, 0)$ -/

/-- The point $-1$ lies in the slit domain $\mathbb{C} \setminus [0, 1]$. -/
theorem neg_one_mem_slitDomain :
    (-1 : ℂ) ∈ {z : ℂ | z ∉ Complex.ofReal '' Set.Icc (0 : ℝ) 1} := by
  rintro ⟨x, ⟨hx0, _⟩, hx⟩
  have hre := congrArg Complex.re hx
  simp at hre
  linarith

private lemma mem_slitDomain_of_one_lt_norm {z : ℂ} (hz : 1 < ‖z‖) :
    z ∈ {z : ℂ | z ∉ Complex.ofReal '' Set.Icc (0 : ℝ) 1} := by
  rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
  rw [Complex.norm_real, Real.norm_of_nonneg hx0] at hz
  linarith

/-- For every positive real $t > 0$ and every complex square root $w$ of $-t \in (-\infty, 0)$,
$w$ is purely imaginary and the Möbius image $(w - 1)/(w + 1)$ has modulus $1$. -/
theorem forall_neg_real_norm_mobius_eq_one {t : ℝ} (ht : 0 < t) {w : ℂ} (hw : w ^ 2 = -(t : ℂ)) :
    ‖(w - 1) / (w + 1)‖ = 1 := by
  have hre : w.re ^ 2 - w.im ^ 2 = -t := by
    have h := congrArg Complex.re hw
    simpa [sq, Complex.mul_re] using h
  have him : 2 * w.re * w.im = 0 := by
    have h := congrArg Complex.im hw
    simp only [sq, Complex.mul_im, Complex.neg_im, Complex.ofReal_im, neg_zero] at h
    linarith
  have hw_im_ne : w.im ≠ 0 := by
    intro h0
    rw [h0] at hre
    nlinarith [sq_nonneg w.re]
  have hw_re : w.re = 0 := by
    rcases mul_eq_zero.mp him with h2re | _
    · linarith
    · exact False.elim (hw_im_ne ‹w.im = 0›)
  have hw_add_ne : w + 1 ≠ 0 := by
    intro h0
    have h := congrArg Complex.re h0
    simp [hw_re] at h
  have hnormSq : Complex.normSq (w - 1) = Complex.normSq (w + 1) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
      Complex.one_im, Complex.add_re, Complex.add_im, hw_re]
    ring
  have hnorm_eq : ‖w - 1‖ = ‖w + 1‖ := by
    have hsq : ‖w - 1‖ ^ 2 = ‖w + 1‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, hnormSq]
    nlinarith [norm_nonneg (w - 1), norm_nonneg (w + 1)]
  rw [norm_div, hnorm_eq, div_self (norm_ne_zero_iff.mpr hw_add_ne)]

/-- For either square root $w \in \{i, -i\}$ of $-1 \in \mathbb{C} \setminus [0, 1]$,
$\|(w - 1)/(w + 1)\| = 1$, refuting $|u(-1)| < 1$. -/
theorem forall_sq_eq_neg_one_norm_mobius_eq_one :
    ∀ w : ℂ, w ^ 2 = -1 → ‖(w - 1) / (w + 1)‖ = 1 := by
  intro w hw
  have hw' : w ^ 2 = -((1 : ℝ) : ℂ) := by simpa using hw
  exact forall_neg_real_norm_mobius_eq_one zero_lt_one hw'

/-- No continuous (and hence no analytic) branch of $\sqrt{z}$ exists on
$\mathbb{C} \setminus [0, 1]$, as shown by monodromy along the circle $|z| = 2$. -/
theorem not_exists_continuous_sqrt_on_slitDomain :
    ¬ ∃ f : {z : ℂ // z ∉ Complex.ofReal '' Set.Icc (0 : ℝ) 1} → ℂ,
      Continuous f ∧ ∀ z, (f z) ^ 2 = z.1 := by
  rintro ⟨f, hf_cont, hf_sq⟩
  let γ : ℝ → ℂ := fun t ↦ (2 : ℂ) * Complex.exp (2 * Real.pi * (t : ℂ) * Complex.I)
  have hγ_norm : ∀ t : ℝ, ‖γ t‖ = 2 := by
    intro t
    have harg : (2 : ℂ) * Real.pi * (t : ℂ) * Complex.I =
        ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    dsimp [γ]
    rw [harg, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    norm_num
  let γSub : ℝ → {z : ℂ // z ∉ Complex.ofReal '' Set.Icc (0 : ℝ) 1} := fun t ↦
    ⟨γ t, mem_slitDomain_of_one_lt_norm (by rw [hγ_norm t]; norm_num)⟩
  have hγ_cont : Continuous γ := by
    dsimp [γ]
    fun_prop
  have hγSub_cont : Continuous γSub := hγ_cont.subtype_mk _
  let r : ℝ → ℂ := fun t ↦ (Real.sqrt 2 : ℂ) * Complex.exp (Real.pi * (t : ℂ) * Complex.I)
  have hr_cont : Continuous r := by
    dsimp [r]
    fun_prop
  have hr_ne : ∀ t : ℝ, r t ≠ 0 := by
    intro t
    dsimp [r]
    refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
  have hr_sq : ∀ t : ℝ, (r t) ^ 2 = γ t := by
    intro t
    dsimp [r, γ]
    rw [mul_pow, ← Complex.exp_nat_mul]
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hexp : (2 : ℕ) * (Real.pi * (t : ℂ) * Complex.I) =
        2 * Real.pi * (t : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h2, hexp]
  let g : ℝ → ℂ := fun t ↦ f (γSub t) / r t
  have hg_cont : Continuous g := (hf_cont.comp hγSub_cont).div hr_cont hr_ne
  have hg_sq : ∀ t : ℝ, (g t) ^ 2 = 1 := by
    intro t
    dsimp [g]
    rw [div_pow, hf_sq (γSub t), hr_sq t]
    have hγ_ne : γ t ≠ 0 := by
      intro h0
      have hn := hγ_norm t
      rw [h0, norm_zero] at hn
      norm_num at hn
    exact div_self hγ_ne
  have hg_sign : ∀ t : ℝ, g t = 1 ∨ g t = -1 := fun t ↦ sq_eq_one_iff.mp (hg_sq t)
  have hdisj : Disjoint (Metric.ball (1 : ℂ) 1) (Metric.ball (-1 : ℂ) 1) := by
    apply Metric.ball_disjoint_ball
    rw [Complex.dist_eq]
    norm_num
  have hcover : range g ⊆ Metric.ball (1 : ℂ) 1 ∪ Metric.ball (-1 : ℂ) 1 := by
    rintro _ ⟨t, rfl⟩
    rcases hg_sign t with h1 | hm1
    · exact Or.inl (by simp [h1])
    · exact Or.inr (by simp [hm1])
  have hpre : IsPreconnected (range g) := by
    simpa [image_univ] using isPreconnected_univ.image g hg_cont.continuousOn
  have hconst : g 1 = g 0 := by
    rcases hpre.subset_or_subset Metric.isOpen_ball Metric.isOpen_ball hdisj hcover with
      hpos | hneg
    · have h0 : g 0 = 1 := by
        rcases hg_sign 0 with h | h
        · exact h
        · have hm := hpos ⟨0, rfl⟩
          rw [h, Metric.mem_ball, Complex.dist_eq] at hm
          norm_num at hm
      have h1 : g 1 = 1 := by
        rcases hg_sign 1 with h | h
        · exact h
        · have hm := hpos ⟨1, rfl⟩
          rw [h, Metric.mem_ball, Complex.dist_eq] at hm
          norm_num at hm
      rw [h1, h0]
    · have h0 : g 0 = -1 := by
        rcases hg_sign 0 with h | h
        · have hm := hneg ⟨0, rfl⟩
          rw [h, Metric.mem_ball, Complex.dist_eq] at hm
          norm_num at hm
        · exact h
      have h1 : g 1 = -1 := by
        rcases hg_sign 1 with h | h
        · have hm := hneg ⟨1, rfl⟩
          rw [h, Metric.mem_ball, Complex.dist_eq] at hm
          norm_num at hm
        · exact h
      rw [h1, h0]
  have hγ_end : γ 1 = γ 0 := by
    dsimp [γ]
    simp [Complex.exp_two_pi_mul_I]
  have hγSub_end : γSub 1 = γSub 0 := Subtype.ext hγ_end
  have hr_end : r 1 = -r 0 := by
    dsimp [r]
    simp [Complex.exp_pi_mul_I]
  have hneg_end : g 1 = -g 0 := by
    dsimp [g]
    rw [hγSub_end, hr_end, div_neg]
  have hg0_zero : g 0 = 0 := by
    have h : g 0 + g 0 = 0 := add_eq_zero_iff_eq_neg.mpr (hconst.symm.trans hneg_end)
    have h2 : (2 : ℂ) * g 0 = 0 := by
      calc (2 : ℂ) * g 0 = g 0 + g 0 := two_mul (g 0)
        _ = 0 := h
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hsq0 := hg_sq 0
  rw [hg0_zero] at hsq0
  norm_num at hsq0

/-! ### Discrepancy 2: Factor of $1/2$ in the displayed Stieltjes formula `\label{eq:s-limit}` -/

/-- The limiting Stieltjes transform formula displayed in `\label{eq:s-limit}` of
`arXiv:2602.20192v1`, with $1 / (2\sqrt{z}(1 + \sqrt{z}))$ as its leading term. -/
noncomputable def limitStieltjesTypo (z : ℂ) : ℂ :=
  1 / (2 * Complex.sqrt z * (1 + Complex.sqrt z)) +
    (1 / (Complex.sqrt z * (1 - Complex.sqrt z))) *
      ((Complex.sqrt z - 1) / (Complex.sqrt z + 1) +
        (1 - (Complex.sqrt z - 1) / (Complex.sqrt z + 1)) /
          Complex.log ((Complex.sqrt z - 1) / (Complex.sqrt z + 1)))

/-- Unfolding identity for `limitStieltjesTypo`. -/
theorem limitStieltjesTypo_def (z : ℂ) :
    limitStieltjesTypo z =
      1 / (2 * Complex.sqrt z * (1 + Complex.sqrt z)) +
        (1 / (Complex.sqrt z * (1 - Complex.sqrt z))) *
          ((Complex.sqrt z - 1) / (Complex.sqrt z + 1) +
            (1 - (Complex.sqrt z - 1) / (Complex.sqrt z + 1)) /
              Complex.log ((Complex.sqrt z - 1) / (Complex.sqrt z + 1))) :=
  rfl

/-- The point $4$ lies in the slit domain $\mathbb{C} \setminus [0, 1]$. -/
theorem four_mem_slitDomain :
    (4 : ℂ) ∈ {z : ℂ | z ∉ Complex.ofReal '' Set.Icc (0 : ℝ) 1} := by
  rintro ⟨x, ⟨_, hx1⟩, hx⟩
  have hre := congrArg Complex.re hx
  simp at hre
  linarith

private lemma complex_sqrt_four : Complex.sqrt (4 : ℂ) = 2 := by
  have h4 : (4 : ℂ) = ((4 : ℝ) : ℂ) := by norm_num
  rw [h4, Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr (by norm_num : (0 : ℝ) ≤ 4))]
  have hs : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [Complex.ofReal_re, hs]
  norm_num

/-- At $z = 4 \in \mathbb{C} \setminus [0, 1]$, the true limiting Stieltjes transform exceeds the
displayed formula `limitStieltjesTypo 4` by $1/12$. -/
theorem limitStieltjesExplicit_sub_limitStieltjesTypo_at_four :
    limitStieltjesExplicit 4 - limitStieltjesTypo 4 = 1 / 12 := by
  rw [limitStieltjesExplicit_def, limitStieltjesTypo_def, complex_sqrt_four]
  have hmob : ((2 : ℂ) - 1) / ((2 : ℂ) + 1) = (1 / 3 : ℂ) := by norm_num
  rw [hmob]
  have hlog : Complex.log (1 / 3 : ℂ) ≠ 0 := by
    intro h0
    have hexp := congrArg Complex.exp h0
    rw [Complex.exp_log (by norm_num), Complex.exp_zero] at hexp
    norm_num at hexp
  field_simp [hlog]
  ring

/-- The displayed formula `limitStieltjesTypo` differs from `limitStieltjesExplicit` on
$\mathbb{C} \setminus [0, 1]$, as witnessed at $z = 4$. -/
theorem limitStieltjesTypo_ne_limitStieltjesExplicit_at_four :
    limitStieltjesTypo 4 ≠ limitStieltjesExplicit 4 := by
  intro h
  have hdiff := limitStieltjesExplicit_sub_limitStieltjesTypo_at_four
  rw [h, sub_self] at hdiff
  norm_num at hdiff

end Papers.arxiv_2602_20192
