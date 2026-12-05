module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Payman Eskandari, "On two families of
   period integrals related to Catalan's constant", arXiv:2609.26308,
   https://arxiv.org/abs/2609.26308v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26308.DefsGamma

import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Recurrences for the Motivic Period Integral Family

This module establishes the linear recurrence relations satisfied by the motivic period integral
family $I_\varepsilon(s, m, n)$ and its special-plane restriction $I_\varepsilon(m, n) =
I_\varepsilon(0, m, n)$ on the standard 2-simplex $\Delta$:

* the 2-dimensional Pascal recurrence $I_\varepsilon(s, m, n) = I_\varepsilon(s + 1, m, n) +
  I_\varepsilon(s, m + 1, n)$ induced by the partition identity $4f / g^2 + h / g^2 = 1$;
* a Fubini and one-dimensional fundamental-theorem-of-calculus divergence formula on $\Delta$,
  avoiding corner-cutting singular boundary limits at $(1, 0)$ and $(0, 1)$ since
  $g(x, y) = 1 - x^2 - y^2 \ge 2 y (1 - y) > 0$ on $x \in [0, 1 - y]$ for every $y \in (0, 1)$;
* the homogeneous pole-reduction recurrences for $I_1(s, m, n)$ and $I_0(s, m, n)$ when $m \ge 1$,
  $n \ge 0$, and $s + n \ge 0$, together with their specializations to the $s = 0$ plane;
* the non-homogeneous Beta-function relations at $m = 0$ and the deduced $m = 1$ identity for
  $I_0(1, n)$.

## Main declarations

* `Papers.arxiv_2609_26308.motivicIntegral_pascal`: the Pascal recurrence
  $I_\varepsilon(s, m, n) = I_\varepsilon(s + 1, m, n) + I_\varepsilon(s, m + 1, n)$.
* `Papers.arxiv_2609_26308.motivicIntegral_pole_reduction_one`,
  `Papers.arxiv_2609_26308.motivicIntegral_pole_reduction_zero`: the homogeneous pole-reduction
  recurrences for the 3-parameter motivic family.
* `Papers.arxiv_2609_26308.motivicIntegral_zero_pole_reduction_first`,
  `Papers.arxiv_2609_26308.motivicIntegral_zero_pole_reduction_second`,
  `Papers.arxiv_2609_26308.motivicPlaneIntegral_pole_reduction_first`,
  `Papers.arxiv_2609_26308.motivicPlaneIntegral_pole_reduction_second`: the $s = 0$ plane
  pole-reduction recurrences in both `motivicIntegral` and `motivicPlaneIntegral` forms.
* `Papers.arxiv_2609_26308.motivicIntegral_zero_one_zero_add_eight_mul`,
  `Papers.arxiv_2609_26308.two_mul_add_one_motivicIntegral_add_zero_one_zero`,
  `Papers.arxiv_2609_26308.motivicPlaneIntegral_zero_one_eq`: the non-homogeneous motivic
  Beta-function identities at $m = 0$ and $m = 1$.

## Source correspondence

* `main-v1.tex`: Section 3, Subsection 3.1,
  Proposition 3.1, Corollary 3.3, Subsection 5.2 (`\label{eq13}` and
  line 855), and Subsection 5.3 (`\label{eq17}` for $I$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_26308

open MeasureTheory Set

/-! ### Pascal relation -/

/-- For `ε ∈ {0, 1}` and integers `s, m, n` in the convergence range `0 ≤ m`, `0 ≤ n`, and
`0 ≤ s + n`, the motivic period integrals satisfy the Pascal relation
`I_ε(s, m, n) = I_ε(s + 1, m, n) + I_ε(s, m + 1, n)`. -/
theorem motivicIntegral_pascal {ε s m n : ℤ} (hε : ε = 0 ∨ ε = 1)
    (hm : 0 ≤ m) (hn : 0 ≤ n) (hsn : 0 ≤ s + n) :
    motivicIntegral ε s m n =
      motivicIntegral ε (s + 1) m n + motivicIntegral ε s (m + 1) n := by
  have h1 : IntegrableOn (motivicIntegrand ε (s + 1) m n) motivicSimplex :=
    (integrableOn_motivicIntegrand_iff hε (s + 1) m n).2 ⟨hm, hn, by omega⟩
  have h2 : IntegrableOn (motivicIntegrand ε s (m + 1) n) motivicSimplex :=
    (integrableOn_motivicIntegrand_iff hε s (m + 1) n).2 ⟨by omega, hn, hsn⟩
  rw [motivicIntegral_def, motivicIntegral_def, motivicIntegral_def, ← integral_add h1 h2,
    setIntegral_congr_set motivicSimplexInterior_ae_eq_motivicSimplex.symm,
    setIntegral_congr_set motivicSimplexInterior_ae_eq_motivicSimplex.symm]
  refine setIntegral_congr_fun measurableSet_motivicSimplexInterior fun p hp ↦ ?_
  have hF_ne : 4 * motivicF p / motivicG p ^ 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero four_ne_zero (motivicF_pos hp).ne')
      (pow_ne_zero 2 (motivicG_pos hp).ne')
  have hH_ne : motivicH p / motivicG p ^ 2 ≠ 0 :=
    div_ne_zero (motivicH_pos hp).ne' (pow_ne_zero 2 (motivicG_pos hp).ne')
  have hpart := four_mul_motivicF_div_motivicG_sq_add_motivicH_div_motivicG_sq hp
  simp only [motivicIntegrand_def]
  rw [zpow_add_one₀ hF_ne s, zpow_add_one₀ hH_ne m]
  calc (4 * motivicF p / motivicG p ^ 2) ^ s * (motivicH p / motivicG p ^ 2) ^ m *
          motivicF p ^ n / motivicG p ^ ε
      = (4 * motivicF p / motivicG p ^ 2) ^ s * (motivicH p / motivicG p ^ 2) ^ m *
          motivicF p ^ n / motivicG p ^ ε *
          (4 * motivicF p / motivicG p ^ 2 + motivicH p / motivicG p ^ 2) := by
        rw [hpart, mul_one]
    _ = (4 * motivicF p / motivicG p ^ 2) ^ s * (4 * motivicF p / motivicG p ^ 2) *
          (motivicH p / motivicG p ^ 2) ^ m * motivicF p ^ n / motivicG p ^ ε +
        (4 * motivicF p / motivicG p ^ 2) ^ s *
          ((motivicH p / motivicG p ^ 2) ^ m * (motivicH p / motivicG p ^ 2)) *
          motivicF p ^ n / motivicG p ^ ε := by ring

/-! ### Fubini + 1D FTC divergence lemma on the motivic simplex -/

private lemma integrableOn_motivicSimplex_swap {f : ℝ × ℝ → ℝ}
    (hf : IntegrableOn f motivicSimplex) :
    IntegrableOn (fun p ↦ f p.swap) motivicSimplex := by
  rw [← integrable_indicator_iff measurableSet_motivicSimplex] at hf ⊢
  rw [Measure.volume_eq_prod] at hf ⊢
  have heq : motivicSimplex.indicator (fun p : ℝ × ℝ ↦ f p.swap) =
      fun p : ℝ × ℝ ↦ motivicSimplex.indicator f p.swap := by
    ext p
    by_cases hp : p ∈ motivicSimplex
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem ((swap_mem_motivicSimplex_iff p).2 hp)]
    · rw [Set.indicator_of_notMem hp,
        Set.indicator_of_notMem (mt (swap_mem_motivicSimplex_iff p).1 hp)]
  rw [heq]
  exact hf.swap

private lemma setIntegral_motivicSimplex_swap (f : ℝ × ℝ → ℝ) :
    (∫ p in motivicSimplex, f p.swap) = ∫ p in motivicSimplex, f p := by
  rw [← integral_indicator measurableSet_motivicSimplex,
    ← integral_indicator measurableSet_motivicSimplex, Measure.volume_eq_prod]
  have heq : motivicSimplex.indicator (fun p : ℝ × ℝ ↦ f p.swap) =
      fun p : ℝ × ℝ ↦ motivicSimplex.indicator f p.swap := by
    ext p
    by_cases hp : p ∈ motivicSimplex
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem ((swap_mem_motivicSimplex_iff p).2 hp)]
    · rw [Set.indicator_of_notMem hp,
        Set.indicator_of_notMem (mt (swap_mem_motivicSimplex_iff p).1 hp)]
  rw [heq, integral_prod_swap]

private lemma setIntegral_motivicSimplex_deriv_fst_eq {U Ux : ℝ × ℝ → ℝ}
    (hU_cont : ∀ y ∈ Set.Ioo (0 : ℝ) 1, ContinuousOn (fun x ↦ U (x, y)) (Set.Icc 0 (1 - y)))
    (hU_deriv : ∀ y ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ Set.Ioo (0 : ℝ) (1 - y),
      HasDerivAt (fun x ↦ U (x, y)) (Ux (x, y)) x)
    (hU_zero : ∀ y ∈ Set.Ioo (0 : ℝ) 1, U (0, y) = 0)
    (hUx_int : IntegrableOn Ux motivicSimplex) :
    IntegrableOn (fun y ↦ U (1 - y, y)) (Set.Ioo (0 : ℝ) 1) ∧
      (∫ p in motivicSimplex, Ux p) = ∫ y in Set.Ioo (0 : ℝ) 1, U (1 - y, y) := by
  let F : ℝ × ℝ → ℝ := motivicSimplexInterior.indicator Ux
  have hF_vol : Integrable F volume :=
    (integrable_indicator_iff measurableSet_motivicSimplexInterior).2
      (hUx_int.mono_set motivicSimplexInterior_subset_motivicSimplex)
  have hF : Integrable F (volume.prod volume) := by rwa [← Measure.volume_eq_prod]
  have hF_int_y : Integrable (fun y : ℝ ↦ ∫ x : ℝ, F (x, y)) volume := hF.integral_prod_right
  have hF_slice : ∀ᵐ y : ℝ ∂volume, Integrable (fun x : ℝ ↦ F (x, y)) volume :=
    hF.swap.prod_right_ae
  have hae : (fun y : ℝ ↦ ∫ x : ℝ, F (x, y)) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun y : ℝ ↦ U (1 - y, y) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hF_slice] with y hy hslice
    have h1y : 0 ≤ 1 - y := by linarith [hy.2]
    have hF_eq : (fun x : ℝ ↦ F (x, y)) =
        (Set.Ioo (0 : ℝ) (1 - y)).indicator (fun x : ℝ ↦ Ux (x, y)) := by
      ext x
      have hmem : (x, y) ∈ motivicSimplexInterior ↔ x ∈ Set.Ioo (0 : ℝ) (1 - y) := by
        simp only [mem_motivicSimplexInterior_iff, Set.mem_Ioo]
        exact ⟨fun h ↦ ⟨h.1, by linarith [h.2.2]⟩,
          fun h ↦ ⟨h.1, hy.1, by linarith [h.2]⟩⟩
      by_cases hx : x ∈ Set.Ioo (0 : ℝ) (1 - y)
      · rw [Set.indicator_of_mem hx]
        exact Set.indicator_of_mem (hmem.2 hx) Ux
      · rw [Set.indicator_of_notMem hx]
        exact Set.indicator_of_notMem (mt hmem.1 hx) Ux
    have hint_Ioo : IntegrableOn (fun x : ℝ ↦ Ux (x, y)) (Set.Ioo (0 : ℝ) (1 - y)) := by
      rw [← integrable_indicator_iff measurableSet_Ioo, ← hF_eq]
      exact hslice
    have hint_iv : IntervalIntegrable (fun x : ℝ ↦ Ux (x, y)) volume 0 (1 - y) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le h1y).2 hint_Ioo
    calc (∫ x : ℝ, F (x, y))
        = ∫ x in Set.Ioo (0 : ℝ) (1 - y), Ux (x, y) := by
          rw [hF_eq, integral_indicator measurableSet_Ioo]
      _ = ∫ x in (0 : ℝ)..(1 - y), Ux (x, y) := by
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h1y]
      _ = U (1 - y, y) - U (0, y) :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h1y (hU_cont y hy)
            (hU_deriv y hy) hint_iv
      _ = U (1 - y, y) := by rw [hU_zero y hy, sub_zero]
  have hU_bd_int : IntegrableOn (fun y ↦ U (1 - y, y)) (Set.Ioo (0 : ℝ) 1) :=
    hF_int_y.integrableOn.congr_fun_ae hae
  refine ⟨hU_bd_int, ?_⟩
  have hcompl : ∀ y ∉ Set.Ioo (0 : ℝ) 1, (∫ x : ℝ, F (x, y)) = 0 := by
    intro y hy
    have hzero : (fun x : ℝ ↦ F (x, y)) = 0 := by
      ext x
      refine Set.indicator_of_notMem (fun hmem ↦ hy ?_) Ux
      rw [mem_motivicSimplexInterior_iff] at hmem
      exact ⟨hmem.2.1, by linarith [hmem.1, hmem.2.2]⟩
    rw [hzero, Pi.zero_def, integral_zero]
  calc (∫ p in motivicSimplex, Ux p)
      = ∫ p in motivicSimplexInterior, Ux p :=
        setIntegral_congr_set motivicSimplexInterior_ae_eq_motivicSimplex.symm
    _ = ∫ p : ℝ × ℝ, F p := (integral_indicator measurableSet_motivicSimplexInterior).symm
    _ = ∫ y : ℝ, ∫ x : ℝ, F (x, y) := by rw [Measure.volume_eq_prod, integral_prod_symm F hF]
    _ = ∫ y in Set.Ioo (0 : ℝ) 1, ∫ x : ℝ, F (x, y) :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero hcompl).symm
    _ = ∫ y in Set.Ioo (0 : ℝ) 1, U (1 - y, y) := integral_congr_ae hae

private lemma setIntegral_motivicSimplex_add_deriv_eq {U V Ux Vy : ℝ × ℝ → ℝ}
    (hU_cont : ∀ y ∈ Set.Ioo (0 : ℝ) 1, ContinuousOn (fun x ↦ U (x, y)) (Set.Icc 0 (1 - y)))
    (hU_deriv : ∀ y ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ Set.Ioo (0 : ℝ) (1 - y),
      HasDerivAt (fun x ↦ U (x, y)) (Ux (x, y)) x)
    (hU_zero : ∀ y ∈ Set.Ioo (0 : ℝ) 1, U (0, y) = 0)
    (hV_cont : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ContinuousOn (fun y ↦ V (x, y)) (Set.Icc 0 (1 - x)))
    (hV_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) (1 - x),
      HasDerivAt (fun y ↦ V (x, y)) (Vy (x, y)) y)
    (hV_zero : ∀ x ∈ Set.Ioo (0 : ℝ) 1, V (x, 0) = 0)
    (hUx_int : IntegrableOn Ux motivicSimplex)
    (hVy_int : IntegrableOn Vy motivicSimplex) :
    (∫ p in motivicSimplex, (Ux p + Vy p)) =
      ∫ y in Set.Ioo (0 : ℝ) 1, (U (1 - y, y) + V (1 - y, y)) := by
  obtain ⟨hU_bd_int, hUx_eq⟩ :=
    setIntegral_motivicSimplex_deriv_fst_eq hU_cont hU_deriv hU_zero hUx_int
  obtain ⟨hV_bd_int', hVy_eq'⟩ :=
    setIntegral_motivicSimplex_deriv_fst_eq (U := fun p ↦ V p.swap) (Ux := fun p ↦ Vy p.swap)
      hV_cont hV_deriv hV_zero (integrableOn_motivicSimplex_swap hVy_int)
  dsimp only [Prod.swap_prod_mk] at hV_bd_int' hVy_eq'
  rw [setIntegral_motivicSimplex_swap] at hVy_eq'
  have hV_iv : IntervalIntegrable (fun y : ℝ ↦ V (1 - y, y)) volume 0 1 := by
    have hiv := ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
      hV_bd_int').comp_sub_left 1
    simpa only [sub_self, sub_zero, sub_sub_cancel] using hiv.symm
  have hV_bd_int : IntegrableOn (fun y : ℝ ↦ V (1 - y, y)) (Set.Ioo (0 : ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 hV_iv
  have hVy_refl : (∫ x in Set.Ioo (0 : ℝ) 1, V (x, 1 - x)) =
      ∫ y in Set.Ioo (0 : ℝ) 1, V (1 - y, y) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_of_le zero_le_one]
    have hc :=
      intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ V (x, 1 - x)) 1 (a := 0) (b := 1)
    simpa only [sub_self, sub_zero, sub_sub_cancel] using hc.symm
  rw [integral_add hUx_int hVy_int, hUx_eq, hVy_eq', hVy_refl,
    ← integral_add hU_bd_int hV_bd_int]

private lemma setIntegral_motivicSimplex_symm_deriv_eq {U Ux : ℝ × ℝ → ℝ}
    (hU_deriv : ∀ y ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ Set.Icc (0 : ℝ) (1 - y),
      HasDerivAt (fun x ↦ U (x, y)) (Ux (x, y)) x)
    (hU_zero : ∀ y ∈ Set.Ioo (0 : ℝ) 1, U (0, y) = 0)
    (hUx_int : IntegrableOn Ux motivicSimplex) :
    (∫ p in motivicSimplex, (Ux p + Ux p.swap)) =
      ∫ y in Set.Ioo (0 : ℝ) 1, (U (1 - y, y) + U (y, 1 - y)) := by
  have hU_cont : ∀ y ∈ Set.Ioo (0 : ℝ) 1, ContinuousOn (fun x ↦ U (x, y)) (Set.Icc 0 (1 - y)) :=
    fun y hy x hx ↦ (hU_deriv y hy x hx).continuousAt.continuousWithinAt
  have hU_Ioo : ∀ y ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ Set.Ioo (0 : ℝ) (1 - y),
      HasDerivAt (fun x ↦ U (x, y)) (Ux (x, y)) x :=
    fun y hy x hx ↦ hU_deriv y hy x (Set.Ioo_subset_Icc_self hx)
  exact setIntegral_motivicSimplex_add_deriv_eq (U := U) (V := fun p ↦ U p.swap)
    (Ux := Ux) (Vy := fun p ↦ Ux p.swap) hU_cont hU_Ioo hU_zero hU_cont hU_Ioo hU_zero
    hUx_int (integrableOn_motivicSimplex_swap hUx_int)

/-! ### Partial derivatives and Euler differential form Stokes identity -/

private lemma motivicG_pos_of_mem_Icc_one_sub {x y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1)
    (hx : x ∈ Set.Icc (0 : ℝ) (1 - y)) : 0 < motivicG (x, y) := by
  rw [motivicG_def]
  have hsq : x ^ 2 ≤ (1 - y) ^ 2 := by nlinarith [hx.1, hx.2]
  nlinarith [hy.1, hy.2]

private lemma hasDerivAt_motivicF_fst (x y : ℝ) :
    HasDerivAt (fun t ↦ motivicF (t, y)) (2 * x * y ^ 2) x := by
  have heq : (fun t ↦ motivicF (t, y)) = fun t ↦ t ^ 2 * y ^ 2 :=
    funext fun t ↦ motivicF_def (t, y)
  rw [heq]
  exact ((hasDerivAt_pow 2 x).mul_const (y ^ 2)).congr_deriv (by ring)

private lemma hasDerivAt_motivicG_fst (x y : ℝ) :
    HasDerivAt (fun t ↦ motivicG (t, y)) (-2 * x) x := by
  have heq : (fun t ↦ motivicG (t, y)) = fun t ↦ 1 - t ^ 2 - y ^ 2 :=
    funext fun t ↦ motivicG_def (t, y)
  rw [heq]
  exact (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x)).sub_const (y ^ 2)).congr_deriv
    (by ring)

private lemma hasDerivAt_motivicH_fst (x y : ℝ) :
    HasDerivAt (fun t ↦ motivicH (t, y)) (-4 * x * motivicG (x, y) - 8 * x * y ^ 2) x := by
  have heq : (fun t ↦ motivicH (t, y)) = fun t ↦ motivicG (t, y) ^ 2 - 4 * motivicF (t, y) :=
    funext fun t ↦ motivicH_eq_motivicG_sq_sub_four_motivicF (t, y)
  rw [heq]
  refine (((hasDerivAt_pow 2 (motivicG (x, y))).comp x (hasDerivAt_motivicG_fst x y)).sub
    ((hasDerivAt_motivicF_fst x y).const_mul 4)).congr_deriv ?_
  ring

private lemma hasDerivAt_motivicF_pow_mul_fst (k : ℕ) (x y : ℝ) :
    HasDerivAt (fun t ↦ motivicF (t, y) ^ k * t) ((2 * (k : ℝ) + 1) * motivicF (x, y) ^ k) x := by
  have heq : (fun t : ℝ ↦ motivicF (t, y) ^ k * t) = fun t : ℝ ↦ t ^ (2 * k + 1) * y ^ (2 * k) := by
    ext t
    rw [motivicF_def, mul_pow, ← pow_mul, ← pow_mul]
    ring
  rw [heq]
  refine ((hasDerivAt_pow (2 * k + 1) x).mul_const (y ^ (2 * k))).congr_deriv ?_
  rw [Nat.add_sub_cancel, pow_mul, pow_mul, mul_assoc, ← mul_pow, motivicF_def]
  push_cast
  ring

private noncomputable def eulerField (k b : ℕ) (c : ℤ) (p : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((motivicF p ^ k * p.1) * motivicH p ^ b * motivicG p ^ (-c))

private noncomputable def eulerFieldDeriv (k b : ℕ) (c : ℤ) (p : ℝ × ℝ) : ℝ :=
  ((k : ℝ) + 1 / 2) * origMotivicIntegrand k b (c - 1) p -
    2 * (b : ℝ) * p.1 ^ 2 * origMotivicIntegrand k (b - 1 : ℕ) (c - 2) p -
    4 * (b : ℝ) * origMotivicIntegrand (k + 1 : ℕ) (b - 1 : ℕ) (c - 1) p +
    (c : ℝ) * p.1 ^ 2 * origMotivicIntegrand k b c p

private lemma hasDerivAt_eulerField (k b : ℕ) (c : ℤ) {x y : ℝ} (hG : motivicG (x, y) ≠ 0) :
    HasDerivAt (fun t ↦ eulerField k b c (t, y)) (eulerFieldDeriv k b c (x, y)) x := by
  have h1 := hasDerivAt_motivicF_pow_mul_fst k x y
  have h2 := (hasDerivAt_pow b (motivicH (x, y))).comp x (hasDerivAt_motivicH_fst x y)
  have h3 := (hasDerivAt_zpow (-c) (motivicG (x, y)) (Or.inl hG)).comp x
    (hasDerivAt_motivicG_fst x y)
  refine (((h1.mul h2).mul h3).const_mul (1 / 2 : ℝ)).congr_deriv ?_
  simp only [Function.comp_apply, Pi.mul_apply, eulerFieldDeriv, origMotivicIntegrand_def,
    zpow_natCast, sub_add_cancel]
  have hgc1 : motivicG (x, y) ^ (-c) = (motivicG (x, y) ^ c)⁻¹ := zpow_neg _ c
  have hgc2 : motivicG (x, y) * (motivicG (x, y) ^ c)⁻¹ = (motivicG (x, y) ^ (c - 1))⁻¹ := by
    rw [← zpow_neg, ← zpow_one_add₀ hG, ← zpow_neg]
    congr 1; ring
  have hgc3 : motivicG (x, y) ^ (-c - 1) = (motivicG (x, y) ^ (c + 1))⁻¹ := by
    rw [← zpow_neg]; congr 1; ring
  have hf_succ : motivicF (x, y) ^ (k + 1) = motivicF (x, y) ^ k * (x ^ 2 * y ^ 2) := by
    rw [pow_succ, motivicF_def]
  rw [hgc1, hgc3, hf_succ]
  simp only [div_eq_mul_inv, show c - 2 + 1 = c - 1 by ring, Int.cast_neg]
  linear_combination -2 * (b : ℝ) * x ^ 2 * motivicF (x, y) ^ k * motivicH (x, y) ^ (b - 1) * hgc2

private lemma integrableOn_eulerFieldDeriv {k b : ℕ} {c : ℤ}
    (hc : c ≤ 2 * (k : ℤ) + 2 * (b : ℤ)) :
    IntegrableOn (eulerFieldDeriv k b c) motivicSimplex := by
  have hA : IntegrableOn (origMotivicIntegrand k b (c - 1)) motivicSimplex :=
    (integrableOn_origMotivicIntegrand_iff k b (c - 1)).2 ⟨by omega, by omega, by omega⟩
  have hB : IntegrableOn (origMotivicIntegrand k (b - 1 : ℕ) (c - 2)) motivicSimplex :=
    (integrableOn_origMotivicIntegrand_iff k (b - 1 : ℕ) (c - 2)).2 ⟨by omega, by omega, by omega⟩
  have hD : IntegrableOn (origMotivicIntegrand k b c) motivicSimplex :=
    (integrableOn_origMotivicIntegrand_iff k b c).2 ⟨by omega, by omega, hc⟩
  have hC : IntegrableOn (fun p ↦ 4 * (b : ℝ) *
      origMotivicIntegrand (k + 1 : ℕ) (b - 1 : ℕ) (c - 1) p) motivicSimplex := by
    rcases eq_or_ne b 0 with rfl | hb0
    · simp only [Nat.cast_zero, mul_zero, zero_mul]
      exact integrableOn_zero
    · exact ((integrableOn_origMotivicIntegrand_iff (k + 1 : ℕ) (b - 1 : ℕ) (c - 1)).2
        ⟨by omega, by omega, by omega⟩).const_mul (4 * (b : ℝ))
  have hB' : IntegrableOn (fun p : ℝ × ℝ ↦
      (2 * (b : ℝ) * p.1 ^ 2) * origMotivicIntegrand k (b - 1 : ℕ) (c - 2) p) motivicSimplex :=
    hB.continuousOn_mul (continuous_const.mul (continuous_fst.pow 2)).continuousOn
      isCompact_motivicSimplex
  have hD' : IntegrableOn (fun p : ℝ × ℝ ↦
      ((c : ℝ) * p.1 ^ 2) * origMotivicIntegrand k b c p) motivicSimplex :=
    hD.continuousOn_mul (continuous_const.mul (continuous_fst.pow 2)).continuousOn
      isCompact_motivicSimplex
  exact (((hA.const_mul ((k : ℝ) + 1 / 2)).sub hB').sub hC).add hD'

private lemma eulerFieldDeriv_add_swap {k b : ℕ} {c : ℤ} {p : ℝ × ℝ}
    (hp : p ∈ motivicSimplexInterior) :
    eulerFieldDeriv k b c p + eulerFieldDeriv k b c p.swap =
      (c : ℝ) * origMotivicIntegrand k b c p +
        (2 * (k : ℝ) + 2 * (b : ℝ) - (c : ℝ) + 1) * origMotivicIntegrand k b (c - 1) p -
        2 * (b : ℝ) * origMotivicIntegrand k (b - 1 : ℕ) (c - 2) p := by
  have hG : motivicG p ≠ 0 := (motivicG_pos hp).ne'
  have hGc2 : motivicG p ^ (c - 2 + 1) = motivicG p ^ (c - 1) := by congr 1; ring
  have hGc1 : motivicG p ^ c = motivicG p ^ (c - 1) * motivicG p := by
    rw [← zpow_add_one₀ hG]; congr 1; ring
  have hGc0 : motivicG p ^ (c + 1) = motivicG p ^ (c - 1) * motivicG p ^ 2 := by
    rw [← zpow_natCast (motivicG p) 2, ← zpow_add₀ hG]; congr 1; ring
  have hp2 : p.2 ^ 2 = 1 - p.1 ^ 2 - motivicG p := by rw [motivicG_def]; ring
  have hGc_ne : motivicG p ^ (c - 1) ≠ 0 := zpow_ne_zero _ hG
  simp only [eulerFieldDeriv, origMotivicIntegrand_def, motivicF_swap, motivicG_swap,
    motivicH_swap, Prod.fst_swap, zpow_natCast, sub_add_cancel, hGc2, hGc1, hGc0]
  rw [hp2]
  rcases b with _ | a
  · simp only [Nat.cast_zero, zero_mul, mul_zero, sub_zero, add_zero]
    field_simp
    ring
  · simp only [Nat.add_sub_cancel, pow_succ (motivicF p) k]
    have hHb : motivicH p ^ (a + 1) = motivicH p ^ a * (motivicG p ^ 2 - 4 * motivicF p) := by
      rw [pow_succ, motivicH_eq_motivicG_sq_sub_four_motivicF]
    rw [hHb]
    field_simp
    ring

private lemma euler_stokes_origMotivicIntegral {k b : ℕ} {c : ℤ}
    (hc : c ≤ 2 * (k : ℤ) + 2 * (b : ℤ)) :
    (c : ℝ) * origMotivicIntegral k b c +
      (2 * (k : ℝ) + 2 * (b : ℝ) - (c : ℝ) + 1) * origMotivicIntegral k b (c - 1) -
      2 * (b : ℝ) * origMotivicIntegral k (b - 1 : ℕ) (c - 2) =
      ∫ y in Set.Ioo (0 : ℝ) 1,
        (1 / 2 : ℝ) * (motivicF (1 - y, y) ^ k * motivicH (1 - y, y) ^ b /
          motivicG (1 - y, y) ^ c) := by
  have hstokes := setIntegral_motivicSimplex_symm_deriv_eq
    (U := eulerField k b c) (Ux := eulerFieldDeriv k b c)
    (fun y hy x hx ↦ hasDerivAt_eulerField k b c (motivicG_pos_of_mem_Icc_one_sub hy hx).ne')
    (fun y _ ↦ by simp [eulerField])
    (integrableOn_eulerFieldDeriv hc)
  have h1 : IntegrableOn (origMotivicIntegrand k b c) motivicSimplex :=
    (integrableOn_origMotivicIntegrand_iff k b c).2 ⟨by omega, by omega, hc⟩
  have h2 : IntegrableOn (origMotivicIntegrand k b (c - 1)) motivicSimplex :=
    (integrableOn_origMotivicIntegrand_iff k b (c - 1)).2 ⟨by omega, by omega, by omega⟩
  have h3 : IntegrableOn (origMotivicIntegrand k (b - 1 : ℕ) (c - 2)) motivicSimplex :=
    (integrableOn_origMotivicIntegrand_iff k (b - 1 : ℕ) (c - 2)).2 ⟨by omega, by omega, by omega⟩
  have h12 : IntegrableOn (fun p ↦ (c : ℝ) * origMotivicIntegrand k b c p +
      (2 * (k : ℝ) + 2 * (b : ℝ) - (c : ℝ) + 1) * origMotivicIntegrand k b (c - 1) p)
      motivicSimplex := (h1.const_mul _).add (h2.const_mul _)
  have hlhs : (∫ p in motivicSimplex, (eulerFieldDeriv k b c p + eulerFieldDeriv k b c p.swap)) =
      (c : ℝ) * origMotivicIntegral k b c +
        (2 * (k : ℝ) + 2 * (b : ℝ) - (c : ℝ) + 1) * origMotivicIntegral k b (c - 1) -
        2 * (b : ℝ) * origMotivicIntegral k (b - 1 : ℕ) (c - 2) := by
    rw [setIntegral_congr_set motivicSimplexInterior_ae_eq_motivicSimplex.symm,
      setIntegral_congr_fun measurableSet_motivicSimplexInterior
        (fun p hp ↦ eulerFieldDeriv_add_swap hp),
      ← setIntegral_congr_set motivicSimplexInterior_ae_eq_motivicSimplex.symm,
      integral_sub h12 (h3.const_mul _),
      integral_add (h1.const_mul _) (h2.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul,
      ← origMotivicIntegral_def, ← origMotivicIntegral_def, ← origMotivicIntegral_def]
  have hrhs : (∫ y in Set.Ioo (0 : ℝ) 1,
        (eulerField k b c (1 - y, y) + eulerField k b c (y, 1 - y))) =
      ∫ y in Set.Ioo (0 : ℝ) 1,
        (1 / 2 : ℝ) * (motivicF (1 - y, y) ^ k * motivicH (1 - y, y) ^ b /
          motivicG (1 - y, y) ^ c) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_
    have hswap : (y, 1 - y) = (1 - y, y).swap := rfl
    rw [hswap, eulerField, eulerField, motivicF_swap, motivicG_swap, motivicH_swap,
      Prod.fst_swap, zpow_neg, div_eq_mul_inv]
    ring
  rw [← hlhs, hstokes, hrhs]

private lemma motivicH_one_sub (y : ℝ) : motivicH (1 - y, y) = 0 := by
  rw [motivicH_eq_four_factors]; ring

private lemma motivicG_one_sub (y : ℝ) : motivicG (1 - y, y) = 2 * y * (1 - y) := by
  rw [motivicG_def]; ring

/-! ### Pole-reduction recurrences for the motivic family -/

/-- First homogeneous pole-reduction recurrence for the 3-parameter motivic period integral family:
for integers `s, m, n` with `1 ≤ m`, `0 ≤ n`, and `0 ≤ s + n`,
`2 * (s + m) * I_1(s, m, n) + (2 * n + 1) * I_0(s, m, n) - 2 * m * I_1(s, m - 1, n) = 0`. -/
theorem motivicIntegral_pole_reduction_one {s m n : ℤ}
    (hm : 1 ≤ m) (hn : 0 ≤ n) (hsn : 0 ≤ s + n) :
    2 * ((s : ℝ) + m) * motivicIntegral 1 s m n +
      (2 * (n : ℝ) + 1) * motivicIntegral 0 s m n -
      2 * (m : ℝ) * motivicIntegral 1 s (m - 1) n = 0 := by
  lift s + n to ℕ using hsn with k hk
  lift m to ℕ using (by omega : 0 ≤ m) with b
  have hb1 : 1 ≤ b := by omega
  have hstokes := euler_stokes_origMotivicIntegral (k := k) (b := b) (c := 2 * s + 2 * (b : ℤ))
    (by omega)
  have hrhs : (∫ y in Set.Ioo (0 : ℝ) 1,
      (1 / 2 : ℝ) * (motivicF (1 - y, y) ^ k * motivicH (1 - y, y) ^ b /
        motivicG (1 - y, y) ^ (2 * s + 2 * (b : ℤ)))) = 0 := by
    simp [motivicH_one_sub, zero_pow (by omega : b ≠ 0)]
  rw [hrhs] at hstokes
  have hI1 : motivicIntegral 1 s b n =
      (4 : ℝ) ^ s * origMotivicIntegral k b (2 * s + 2 * (b : ℤ)) := by
    rw [motivicIntegral_eq_zpow_mul_origMotivicIntegral, ← hk]
    congr 2; ring
  have hI0 : motivicIntegral 0 s b n =
      (4 : ℝ) ^ s * origMotivicIntegral k b (2 * s + 2 * (b : ℤ) - 1) := by
    rw [motivicIntegral_eq_zpow_mul_origMotivicIntegral, ← hk]
    congr 2; ring
  have hIm1 : motivicIntegral 1 s ((b : ℤ) - 1) n =
      (4 : ℝ) ^ s * origMotivicIntegral k (b - 1 : ℕ) (2 * s + 2 * (b : ℤ) - 2) := by
    rw [motivicIntegral_eq_zpow_mul_origMotivicIntegral, ← hk]
    congr 2 <;> omega
  have hcoeff : 2 * (k : ℝ) + 2 * (b : ℝ) - ((2 * s + 2 * (b : ℤ) : ℤ) : ℝ) + 1 =
      2 * (n : ℝ) + 1 := by
    have hk' : (k : ℝ) = (s : ℝ) + (n : ℝ) := by exact_mod_cast hk
    push_cast; linarith
  rw [hI1, hI0, hIm1]
  rw [hcoeff] at hstokes
  push_cast at hstokes ⊢
  linear_combination (4 : ℝ) ^ s * hstokes

/-- Second homogeneous pole-reduction recurrence for the 3-parameter motivic period integral family:
for integers `s, m, n` with `1 ≤ m`, `0 ≤ n`, and `0 ≤ s + n`,
`(2 * s + 2 * m - 1) * I_0(s, m, n) + 8 * (n + 1) * I_1(s - 1, m, n + 1) -
  2 * m * I_0(s, m - 1, n) = 0`. -/
theorem motivicIntegral_pole_reduction_zero {s m n : ℤ}
    (hm : 1 ≤ m) (hn : 0 ≤ n) (hsn : 0 ≤ s + n) :
    (2 * (s : ℝ) + 2 * m - 1) * motivicIntegral 0 s m n +
      8 * ((n : ℝ) + 1) * motivicIntegral 1 (s - 1) m (n + 1) -
      2 * (m : ℝ) * motivicIntegral 0 s (m - 1) n = 0 := by
  lift s + n to ℕ using hsn with k hk
  lift m to ℕ using (by omega : 0 ≤ m) with b
  have hb1 : 1 ≤ b := by omega
  have hstokes := euler_stokes_origMotivicIntegral (k := k) (b := b)
    (c := 2 * s + 2 * (b : ℤ) - 1) (by omega)
  have hrhs : (∫ y in Set.Ioo (0 : ℝ) 1,
      (1 / 2 : ℝ) * (motivicF (1 - y, y) ^ k * motivicH (1 - y, y) ^ b /
        motivicG (1 - y, y) ^ (2 * s + 2 * (b : ℤ) - 1))) = 0 := by
    simp [motivicH_one_sub, zero_pow (by omega : b ≠ 0)]
  rw [hrhs] at hstokes
  have hI0 : motivicIntegral 0 s b n =
      (4 : ℝ) ^ s * origMotivicIntegral k b (2 * s + 2 * (b : ℤ) - 1) := by
    rw [motivicIntegral_eq_zpow_mul_origMotivicIntegral, ← hk]
    congr 2; ring
  have hI1 : motivicIntegral 1 (s - 1) b (n + 1) =
      (4 : ℝ) ^ s * (4 : ℝ)⁻¹ * origMotivicIntegral k b (2 * s + 2 * (b : ℤ) - 2) := by
    rw [motivicIntegral_eq_zpow_mul_origMotivicIntegral, zpow_sub_one₀ (by norm_num : (4 : ℝ) ≠ 0)]
    congr 2 <;> omega
  have hIm1 : motivicIntegral 0 s ((b : ℤ) - 1) n =
      (4 : ℝ) ^ s * origMotivicIntegral k (b - 1 : ℕ) (2 * s + 2 * (b : ℤ) - 3) := by
    rw [motivicIntegral_eq_zpow_mul_origMotivicIntegral, ← hk]
    congr 2 <;> omega
  have hcoeff : 2 * (k : ℝ) + 2 * (b : ℝ) - ((2 * s + 2 * (b : ℤ) - 1 : ℤ) : ℝ) + 1 =
      2 * ((n : ℝ) + 1) := by
    have hk' : (k : ℝ) = (s : ℝ) + (n : ℝ) := by exact_mod_cast hk
    push_cast; linarith
  rw [hI0, hI1, hIm1]
  rw [show (2 * s + 2 * (b : ℤ) - 1 - 1 : ℤ) = 2 * s + 2 * (b : ℤ) - 2 by ring,
    show (2 * s + 2 * (b : ℤ) - 1 - 2 : ℤ) = 2 * s + 2 * (b : ℤ) - 3 by ring, hcoeff] at hstokes
  push_cast at hstokes ⊢
  linear_combination (4 : ℝ) ^ s * hstokes

/-! ### Special-plane (`s = 0`) pole-reduction recurrences -/

/-- First pole-reduction recurrence on the `s = 0` parameter plane: for `1 ≤ m` and `0 ≤ n`,
`(2 * n + 1) * I_0(0, m, n) = 2 * m * I_1(0, m - 1, n) - 2 * m * I_1(0, m, n)`. -/
theorem motivicIntegral_zero_pole_reduction_first {m n : ℤ} (hm : 1 ≤ m) (hn : 0 ≤ n) :
    (2 * (n : ℝ) + 1) * motivicIntegral 0 0 m n =
      2 * (m : ℝ) * motivicIntegral 1 0 (m - 1) n - 2 * (m : ℝ) * motivicIntegral 1 0 m n := by
  have h := motivicIntegral_pole_reduction_one (s := 0) hm hn (by omega)
  simp only [Int.cast_zero, zero_add] at h
  linarith

/-- Second pole-reduction recurrence on the `s = 0` parameter plane: for `1 ≤ m` and `0 ≤ n`,
`(2 * m + 1) * I_0(0, m + 1, n) = (4 * m + 1) * I_0(0, m, n) - 2 * m * I_0(0, m - 1, n) +
  8 * (n + 1) * I_1(0, m, n + 1)`. -/
theorem motivicIntegral_zero_pole_reduction_second {m n : ℤ} (hm : 1 ≤ m) (hn : 0 ≤ n) :
    (2 * (m : ℝ) + 1) * motivicIntegral 0 0 (m + 1) n =
      (4 * (m : ℝ) + 1) * motivicIntegral 0 0 m n -
        2 * (m : ℝ) * motivicIntegral 0 0 (m - 1) n +
        8 * ((n : ℝ) + 1) * motivicIntegral 1 0 m (n + 1) := by
  have hred := motivicIntegral_pole_reduction_zero (s := 1) hm hn (by omega)
  have hpas1 := motivicIntegral_pascal (ε := 0) (s := 0) (m := m) (n := n)
    (Or.inl rfl) (by omega) hn (by omega)
  have hpas2 := motivicIntegral_pascal (ε := 0) (s := 0) (m := m - 1) (n := n)
    (Or.inl rfl) (by omega) hn (by omega)
  simp only [zero_add, sub_self, Int.cast_one, sub_add_cancel] at hred hpas1 hpas2
  linear_combination -hred - (2 * (m : ℝ) + 1) * hpas1 + 2 * (m : ℝ) * hpas2

/-- First pole-reduction recurrence for the 2-parameter motivic plane family `I_ε(m, n)`:
for `1 ≤ m` and `0 ≤ n`,
`(2 * n + 1) * I_0(m, n) = 2 * m * I_1(m - 1, n) - 2 * m * I_1(m, n)`. -/
theorem motivicPlaneIntegral_pole_reduction_first {m n : ℤ} (hm : 1 ≤ m) (hn : 0 ≤ n) :
    (2 * (n : ℝ) + 1) * motivicPlaneIntegral 0 m n =
      2 * (m : ℝ) * motivicPlaneIntegral 1 (m - 1) n -
        2 * (m : ℝ) * motivicPlaneIntegral 1 m n := by
  simp only [motivicPlaneIntegral_def]
  exact motivicIntegral_zero_pole_reduction_first hm hn

/-- Second pole-reduction recurrence for the 2-parameter motivic plane family `I_ε(m, n)`:
for `1 ≤ m` and `0 ≤ n`,
`(2 * m + 1) * I_0(m + 1, n) = (4 * m + 1) * I_0(m, n) - 2 * m * I_0(m - 1, n) +
  8 * (n + 1) * I_1(m, n + 1)`. -/
theorem motivicPlaneIntegral_pole_reduction_second {m n : ℤ} (hm : 1 ≤ m) (hn : 0 ≤ n) :
    (2 * (m : ℝ) + 1) * motivicPlaneIntegral 0 (m + 1) n =
      (4 * (m : ℝ) + 1) * motivicPlaneIntegral 0 m n -
        2 * (m : ℝ) * motivicPlaneIntegral 0 (m - 1) n +
        8 * ((n : ℝ) + 1) * motivicPlaneIntegral 1 m (n + 1) := by
  simp only [motivicPlaneIntegral_def]
  exact motivicIntegral_zero_pole_reduction_second hm hn

/-! ### Non-homogeneous Beta-function relations at `m = 0` and `m = 1` -/

private lemma setIntegral_Ioo_pow_mul_one_sub_pow (m : ℕ) :
    (∫ y in Set.Ioo (0 : ℝ) 1, y ^ m * (1 - y) ^ m) =
      ProbabilityTheory.beta ((m : ℝ) + 1) ((m : ℝ) + 1) := by
  have hcongr : Set.EqOn (fun y : ℝ ↦ y ^ m * (1 - y) ^ m)
      (fun y : ℝ ↦ y ^ (((m : ℝ) + 1) - 1) * (1 - y) ^ (((m : ℝ) + 1) - 1))
      (Set.Ioo (0 : ℝ) 1) := fun y _ ↦ by
    simp only [add_sub_cancel_right, Real.rpow_natCast]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_rpow_mul_one_sub_rpow (by positivity) (by positivity)]

/-- Non-homogeneous Stokes identity at `m = 0`, `s = 1`, `ε = 1`: for `0 ≤ n`,
`I_0(1, 0, n) + 8 * (n + 1) * I_1(0, 0, n + 1) = B(2 * n + 2, 2 * n + 2)`. -/
theorem motivicIntegral_zero_one_zero_add_eight_mul {n : ℤ} (hn : 0 ≤ n) :
    motivicIntegral 0 1 0 n + 8 * ((n : ℝ) + 1) * motivicIntegral 1 0 0 (n + 1) =
      ProbabilityTheory.beta (2 * (n : ℝ) + 2) (2 * (n : ℝ) + 2) := by
  lift n to ℕ using hn with k
  have hstokes := euler_stokes_origMotivicIntegral (k := k + 1) (b := 0) (c := 1) (by omega)
  have hI0 : motivicIntegral 0 1 0 k = 4 * origMotivicIntegral (k + 1 : ℕ) 0 1 := by
    rw [motivicIntegral_eq_zpow_mul_origMotivicIntegral, zpow_one, add_comm 1 (k : ℤ)]
    congr 2
  have hI1 : motivicIntegral 1 0 0 ((k : ℤ) + 1) = origMotivicIntegral (k + 1 : ℕ) 0 0 := by
    rw [motivicIntegral_eq_zpow_mul_origMotivicIntegral, zpow_zero, one_mul, zero_add]
    congr 2
  have hrhs : 4 * (∫ y in Set.Ioo (0 : ℝ) 1,
      (1 / 2 : ℝ) * (motivicF (1 - y, y) ^ (k + 1) * motivicH (1 - y, y) ^ 0 /
        motivicG (1 - y, y) ^ (1 : ℤ))) =
      ProbabilityTheory.beta (2 * (k : ℝ) + 2) (2 * (k : ℝ) + 2) := by
    rw [← integral_const_mul]
    have hcongr : Set.EqOn
        (fun y : ℝ ↦ 4 * ((1 / 2 : ℝ) * (motivicF (1 - y, y) ^ (k + 1) *
          motivicH (1 - y, y) ^ 0 / motivicG (1 - y, y) ^ (1 : ℤ))))
        (fun y : ℝ ↦ y ^ (2 * k + 1) * (1 - y) ^ (2 * k + 1)) (Set.Ioo (0 : ℝ) 1) := by
      intro y hy
      have hy0 : y ≠ 0 := hy.1.ne'
      have hy1 : 1 - y ≠ 0 := (sub_pos.2 hy.2).ne'
      simp only [pow_zero, mul_one, zpow_one, motivicF_def, motivicG_one_sub]
      rw [mul_pow, ← pow_mul, ← pow_mul, show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
        pow_succ (1 - y), pow_succ y]
      field_simp
      ring
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
      setIntegral_Ioo_pow_mul_one_sub_pow (2 * k + 1)]
    congr 1 <;> (push_cast; ring)
  have hmul := congrArg ((4 : ℝ) * ·) hstokes
  rw [hrhs] at hmul
  rw [hI0, hI1]
  simp only [Nat.cast_zero, mul_zero, add_zero, zero_mul, sub_zero, Int.cast_one,
    sub_self] at hmul
  push_cast at hmul ⊢
  linarith

private noncomputable def auxBetaField (k : ℕ) (p : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * (motivicF p ^ k * p.1) + p.2 ^ 2 * ((motivicF p ^ k * p.1) * (motivicG p)⁻¹)

private noncomputable def auxBetaFieldDeriv (k : ℕ) (p : ℝ × ℝ) : ℝ :=
  ((k : ℝ) + 1 / 2) * motivicF p ^ k +
    (2 * (k : ℝ) + 1) * p.2 ^ 2 * origMotivicIntegrand k 0 0 p +
    2 * origMotivicIntegrand (k + 1 : ℕ) 0 1 p

private lemma hasDerivAt_auxBetaField (k : ℕ) {x y : ℝ} (hG : motivicG (x, y) ≠ 0) :
    HasDerivAt (fun t ↦ auxBetaField k (t, y)) (auxBetaFieldDeriv k (x, y)) x := by
  have h1 := hasDerivAt_motivicF_pow_mul_fst k x y
  have h2 := (hasDerivAt_motivicG_fst x y).inv hG
  refine (((h1.const_mul (1 / 2 : ℝ)).add
    ((h1.mul h2).const_mul (y ^ 2)))).congr_deriv ?_
  simp only [Pi.inv_apply, auxBetaFieldDeriv, origMotivicIntegrand_def, zpow_zero, mul_one,
    zero_add, zpow_one, zpow_natCast, show (1 + 1 : ℤ) = ((2 : ℕ) : ℤ) by rfl]
  rw [pow_succ (motivicF (x, y)) k, motivicF_def (x, y), div_eq_mul_inv, div_eq_mul_inv,
    div_eq_mul_inv]
  ring

private lemma integrableOn_auxBetaFieldDeriv (k : ℕ) :
    IntegrableOn (auxBetaFieldDeriv k) motivicSimplex := by
  have h1 : IntegrableOn (fun p : ℝ × ℝ ↦ ((k : ℝ) + 1 / 2) * motivicF p ^ k) motivicSimplex := by
    have hcont : Continuous (fun p : ℝ × ℝ ↦ ((k : ℝ) + 1 / 2) * motivicF p ^ k) := by
      have hF : Continuous motivicF := by
        rw [funext motivicF_def]
        exact (continuous_fst.pow 2).mul (continuous_snd.pow 2)
      exact continuous_const.mul (hF.pow k)
    exact hcont.continuousOn.integrableOn_compact isCompact_motivicSimplex
  have h2 : IntegrableOn (fun p : ℝ × ℝ ↦
      ((2 * (k : ℝ) + 1) * p.2 ^ 2) * origMotivicIntegrand k 0 0 p) motivicSimplex :=
    ((integrableOn_origMotivicIntegrand_iff k 0 0).2 ⟨by omega, le_rfl, by omega⟩).continuousOn_mul
      (continuous_const.mul (continuous_snd.pow 2)).continuousOn isCompact_motivicSimplex
  have h3 : IntegrableOn (fun p : ℝ × ℝ ↦
      2 * origMotivicIntegrand (k + 1 : ℕ) 0 1 p) motivicSimplex :=
    ((integrableOn_origMotivicIntegrand_iff (k + 1 : ℕ) 0 1).2
      ⟨by omega, le_rfl, by omega⟩).const_mul 2
  exact (h1.add h2).add h3

/-- Second non-homogeneous Stokes identity at `m = 0`: for `0 ≤ n`,
`(2 * n + 1) * I_1(0, 0, n) + I_0(1, 0, n) = B(2 * n + 1, 2 * n + 1)`. -/
theorem two_mul_add_one_motivicIntegral_add_zero_one_zero {n : ℤ} (hn : 0 ≤ n) :
    (2 * (n : ℝ) + 1) * motivicIntegral 1 0 0 n + motivicIntegral 0 1 0 n =
      ProbabilityTheory.beta (2 * (n : ℝ) + 1) (2 * (n : ℝ) + 1) := by
  lift n to ℕ using hn with k
  have hstokes := setIntegral_motivicSimplex_symm_deriv_eq
    (U := auxBetaField k) (Ux := auxBetaFieldDeriv k)
    (fun y hy x hx ↦ hasDerivAt_auxBetaField k (motivicG_pos_of_mem_Icc_one_sub hy hx).ne')
    (fun y _ ↦ by simp [auxBetaField])
    (integrableOn_auxBetaFieldDeriv k)
  have h1 : IntegrableOn (origMotivicIntegrand k 0 0) motivicSimplex :=
    (integrableOn_origMotivicIntegrand_iff k 0 0).2 ⟨by omega, le_rfl, by omega⟩
  have h2 : IntegrableOn (origMotivicIntegrand (k + 1 : ℕ) 0 1) motivicSimplex :=
    (integrableOn_origMotivicIntegrand_iff (k + 1 : ℕ) 0 1).2 ⟨by omega, le_rfl, by omega⟩
  have hsum : ∀ p ∈ motivicSimplexInterior,
      auxBetaFieldDeriv k p + auxBetaFieldDeriv k p.swap =
        (2 * (k : ℝ) + 1) * origMotivicIntegrand k 0 0 p +
          4 * origMotivicIntegrand (k + 1 : ℕ) 0 1 p := by
    intro p hp
    have hG : motivicG p ≠ 0 := (motivicG_pos hp).ne'
    have hp2 : p.2 ^ 2 = 1 - p.1 ^ 2 - motivicG p := by rw [motivicG_def]; ring
    simp only [auxBetaFieldDeriv, origMotivicIntegrand_def, motivicF_swap, motivicG_swap,
      Prod.snd_swap, zpow_zero, mul_one, zero_add, zpow_one, zpow_natCast,
      show (1 + 1 : ℤ) = ((2 : ℕ) : ℤ) by rfl]
    rw [hp2]
    field_simp
    ring
  have hlhs : (∫ p in motivicSimplex, (auxBetaFieldDeriv k p + auxBetaFieldDeriv k p.swap)) =
      (2 * (k : ℝ) + 1) * motivicIntegral 1 0 0 k + motivicIntegral 0 1 0 k := by
    have hI1 : motivicIntegral 1 0 0 k = origMotivicIntegral k 0 0 := by
      rw [motivicIntegral_eq_zpow_mul_origMotivicIntegral, zpow_zero, one_mul, zero_add]
      congr 1
    have hI0 : motivicIntegral 0 1 0 k = 4 * origMotivicIntegral (k + 1 : ℕ) 0 1 := by
      rw [motivicIntegral_eq_zpow_mul_origMotivicIntegral, zpow_one, add_comm 1 (k : ℤ)]
      congr 2
    rw [setIntegral_congr_set motivicSimplexInterior_ae_eq_motivicSimplex.symm,
      setIntegral_congr_fun measurableSet_motivicSimplexInterior hsum,
      ← setIntegral_congr_set motivicSimplexInterior_ae_eq_motivicSimplex.symm,
      integral_add (h1.const_mul _) (h2.const_mul _), integral_const_mul, integral_const_mul,
      ← origMotivicIntegral_def, ← origMotivicIntegral_def, hI1, hI0]
  have hrhs : (∫ y in Set.Ioo (0 : ℝ) 1,
      (auxBetaField k (1 - y, y) + auxBetaField k (y, 1 - y))) =
      ProbabilityTheory.beta (2 * (k : ℝ) + 1) (2 * (k : ℝ) + 1) := by
    have hcongr : Set.EqOn
        (fun y : ℝ ↦ auxBetaField k (1 - y, y) + auxBetaField k (y, 1 - y))
        (fun y : ℝ ↦ y ^ (2 * k) * (1 - y) ^ (2 * k)) (Set.Ioo (0 : ℝ) 1) := by
      intro y hy
      dsimp only
      have hy0 : y ≠ 0 := hy.1.ne'
      have hy1 : 1 - y ≠ 0 := (sub_pos.2 hy.2).ne'
      have hswap : (y, 1 - y) = (1 - y, y).swap := rfl
      rw [hswap, auxBetaField, auxBetaField, motivicF_swap, motivicG_swap, Prod.fst_swap,
        Prod.snd_swap, motivicG_one_sub]
      have hf_pow : motivicF (1 - y, y) ^ k = y ^ (2 * k) * (1 - y) ^ (2 * k) := by
        rw [motivicF_def, mul_pow, ← pow_mul, ← pow_mul, mul_comm]
      rw [hf_pow]
      field_simp
      ring
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
      setIntegral_Ioo_pow_mul_one_sub_pow (2 * k)]
    congr 1 <;> (push_cast; ring)
  simp only [Int.cast_natCast]
  rw [← hlhs, hstokes, hrhs]

/-- Non-homogeneous relation expressing `I_0(1, n)` in terms of `I_0(0, n)`, `I_1(0, n + 1)`, and
an Euler Beta value: for `0 ≤ n`,
`I_0(1, n) = I_0(0, n) + 8 * (n + 1) * I_1(0, n + 1) - B(2 * n + 2, 2 * n + 2)`. -/
theorem motivicPlaneIntegral_zero_one_eq {n : ℤ} (hn : 0 ≤ n) :
    motivicPlaneIntegral 0 1 n =
      motivicPlaneIntegral 0 0 n + 8 * ((n : ℝ) + 1) * motivicPlaneIntegral 1 0 (n + 1) -
        ProbabilityTheory.beta (2 * (n : ℝ) + 2) (2 * (n : ℝ) + 2) := by
  simp only [motivicPlaneIntegral_def]
  have h13 := motivicIntegral_zero_one_zero_add_eight_mul hn
  have hpas := motivicIntegral_pascal (ε := 0) (s := 0) (m := 0) (n := n)
    (Or.inl rfl) le_rfl hn (by omega)
  simp only [zero_add] at hpas
  linarith

end Papers.arxiv_2609_26308
