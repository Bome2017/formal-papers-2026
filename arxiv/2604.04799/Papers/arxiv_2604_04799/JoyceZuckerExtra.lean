module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cetin Hakimoglu-Brown, "On a
   $_2F_1\big(\frac{1}{4}\big)$-identity due to Gosper", arXiv:2604.04799,
   https://arxiv.org/abs/2604.04799. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ClassicalValues
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Connection
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ModularTransform
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Transform
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2604_04799.JoyceZuckerWronskian

/-!
# Joyce–Zucker `1323/1331` Hypergeometric Evaluation

This module formalizes the Joyce–Zucker algebraic evaluation
${}_2F_1(1/12, 5/12; 1/2; 1323/1331) = \frac{3}{4} 11^{1/4}$ quoted in Section 2 of
Hakimoglu-Brown (`arXiv:2604.04799v2`, lines 253–257) via the Zucker–Joyce transformation,
Bailey's summation, the quadratic $4x(1 - x)$ reduction, the Klein–Ramanujan degree-6
transformation, Gauss's boundary limit at $1^-$, and a Wronskian comparison on $(0, 1/2]$ under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2604.04799».joyce_zucker_1323_div_1331`

## Source correspondence

* `main.tex` (`arXiv:2604.04799v2`, Subsection 2.1, `\label{subsecJZ}`):
  - Display at L253–257: `joyce_zucker_1323_div_1331`.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_04799

open Filter Set
open scoped Real Topology

/-! ### Evaluation of ${}_2F_1(1/12, 5/12; 1/2; 1323/1331)$ -/

private lemma hgHalf_half_eq :
    ₂F₁ (1 / 2 : ℝ) (1 / 2) 1 (1 / 2) =
      2 * Real.sqrt 2 * (Real.sqrt 2 - 1) *
        ₂F₁ (1 / 2 : ℝ) (1 / 2) 1 (17 - 12 * Real.sqrt 2) := by
  set s2 : ℝ := Real.sqrt 2
  set s3 : ℝ := Real.sqrt 3
  have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3_sq : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_pos : 0 < s3 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_gt1 : 1 < s2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hq2 := Real.ordinaryHypergeometric_quad_two_mul (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (fun n ↦ by rw [show 2 * (1 / 2 : ℝ) = 1 by ring]; positivity)
    (fun n ↦ by rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by ring]; positivity)
    (by norm_num : |(1 / 2 : ℝ)| < 1)
  rw [show 2 * (1 / 2 : ℝ) = 1 by ring, show (1 / 2 : ℝ) - 1 / 2 = 0 by ring,
    show (1 / 2 : ℝ) - 1 = -(1 / 2) by ring, show (1 / 2 : ℝ) - (1 / 2) / 2 = 1 / 4 by ring,
    show (1 / 2 : ℝ) + (1 - 1 / 2) / 2 = 3 / 4 by ring, show (1 / 2 : ℝ) + 1 / 2 = 1 by ring,
    Real.rpow_zero, one_mul, show (1 : ℝ) - (1 / 2) / 2 = 3 / 4 by ring,
    show (1 / 2 : ℝ) ^ 2 / (2 - 1 / 2) ^ 2 = 1 / 9 by norm_num] at hq2
  have h34_rpow : (3 / 4 : ℝ) ^ (-(1 / 2 : ℝ)) = 2 / s3 := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    change (s3 / 2)⁻¹ = 2 / s3
    field_simp [hs3_pos.ne']
  have hqq := Real.ordinaryHypergeometric_quarter_three_quarters_one_eq_half_half
    (u := 1 / 9) ⟨by norm_num, by norm_num⟩
  have hs89 : Real.sqrt (1 - 1 / 9 : ℝ) = 2 * s2 / 3 := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * s2 / 3)]
    congr 1; field_simp; rw [hs2_sq]; norm_num
  have harg : (1 - 2 * s2 / 3) / (1 + 2 * s2 / 3) = 17 - 12 * s2 := by
    field_simp [show 3 + 2 * s2 ≠ 0 by positivity]
    ring_nf; rw [hs2_sq]; ring
  have hpref : Real.sqrt (2 / (1 + 2 * s2 / 3)) = s2 * s3 * (s2 - 1) := by
    rw [← Real.sqrt_sq (by nlinarith [hs2_gt1] : 0 ≤ s2 * s3 * (s2 - 1))]
    congr 1; field_simp [show 3 + 2 * s2 ≠ 0 by positivity]
    rw [hs2_sq, hs3_sq, show (s2 - 1) ^ 2 = s2 ^ 2 - 2 * s2 + 1 by ring, hs2_sq]
    ring_nf; rw [hs2_sq]; ring
  rw [hs89, harg, hpref] at hqq
  rw [hq2, h34_rpow, hqq]
  change 2 / s3 * (s2 * s3 * (s2 - 1) * ₂F₁ (1 / 2 : ℝ) (1 / 2) 1 (17 - 12 * s2)) =
    2 * s2 * (s2 - 1) * ₂F₁ (1 / 2 : ℝ) (1 / 2) 1 (17 - 12 * s2)
  field_simp [hs3_pos.ne']

private lemma hgSixth_half_eq :
    ₂F₁ (1 / 6 : ℝ) (5 / 6) 1 (1 / 2) =
      (3 / 4 : ℝ) ^ (1 / 4 : ℝ) * ₂F₁ (1 / 2 : ℝ) (1 / 2) 1 (1 / 2) := by
  let r : ℝ → ℝ := fun t ↦ 27 * t ^ 2 * (1 - t) ^ 2 / (4 * (1 - t + t ^ 2) ^ 3)
  have hr_lim : Tendsto r (𝓝[<] (1 / 2 : ℝ)) (𝓝[<] (1 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : ContinuousAt r (1 / 2) := by
        refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
        norm_num
      exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).trans_eq (by dsimp [r]; norm_num)
    · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
      change r t < 1
      have hpoly : 0 < 1 - t + t ^ 2 := by nlinarith [sq_nonneg (t - 1 / 2)]
      rw [div_lt_one (by positivity)]
      have hdiff : 4 * (1 - t + t ^ 2) ^ 3 - 27 * t ^ 2 * (1 - t) ^ 2 =
          ((1 - 2 * t) * (2 + t - t ^ 2)) ^ 2 := by ring
      have hpos : 0 < (1 - 2 * t) * (2 + t - t ^ 2) :=
        mul_pos (by linarith [ht.2]) (by nlinarith [ht.1, ht.2])
      linarith [sq_pos_of_pos hpos]
  have h1 := (Real.tendsto_ordinaryHypergeometric_one_left (a := 1 / 12) (b := 5 / 12) (c := 1)
    (fun n ↦ by positivity) (by norm_num)).comp hr_lim
  have hgs := Real.ordinaryHypergeometric_gauss_second (1 / 6 : ℝ) (5 / 6)
    (fun n ↦ by rw [show (1 / 6 + 5 / 6 + 1 : ℝ) / 2 = 1 by ring]; positivity)
  rw [show (1 / 6 + 5 / 6 + 1 : ℝ) / 2 = 1 by ring, show (1 / 6 + 1 : ℝ) / 2 = 7 / 12 by ring,
    show (5 / 6 + 1 : ℝ) / 2 = 11 / 12 by ring] at hgs
  have hgam_eq : Real.Gamma 1 * Real.Gamma (1 - 1 / 12 - 5 / 12) /
        (Real.Gamma (1 - 1 / 12) * Real.Gamma (1 - 5 / 12)) =
      ₂F₁ (1 / 6 : ℝ) (5 / 6) 1 (1 / 2) := by
    rw [hgs, show (1 : ℝ) - 1 / 12 - 5 / 12 = 1 / 2 by ring,
      show (1 : ℝ) - 1 / 12 = 11 / 12 by ring, show (1 : ℝ) - 5 / 12 = 7 / 12 by ring]
    ring
  rw [hgam_eq] at h1
  have h2 : Tendsto (fun t : ℝ ↦ (1 - t + t ^ 2) ^ (1 / 4 : ℝ) * ₂F₁ (1 / 2 : ℝ) (1 / 2) 1 t)
      (𝓝[<] (1 / 2 : ℝ))
      (𝓝 ((3 / 4 : ℝ) ^ (1 / 4 : ℝ) * ₂F₁ (1 / 2 : ℝ) (1 / 2) 1 (1 / 2))) := by
    have hct_poly : ContinuousAt (fun t : ℝ ↦ (1 - t + t ^ 2) ^ (1 / 4 : ℝ)) (1 / 2) :=
      ((by fun_prop : ContinuousAt (fun t : ℝ ↦ 1 - t + t ^ 2) (1 / 2)).rpow_const
        (Or.inl (by norm_num)))
    have hct_hg : ContinuousAt (₂F₁ (1 / 2 : ℝ) (1 / 2) (1 : ℝ) : ℝ → ℝ) (1 / 2) :=
      (hasDerivAt_ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) (c := (1 : ℝ))
        (fun n ↦ by positivity) (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).continuousAt
    exact ((hct_poly.mul hct_hg).tendsto.mono_left nhdsWithin_le_nhds).trans_eq
      (by norm_num)
  have heq : (fun t : ℝ ↦ ₂F₁ (1 / 12 : ℝ) (5 / 12) 1 (r t)) =ᶠ[𝓝[<] (1 / 2 : ℝ)]
      fun t : ℝ ↦ (1 - t + t ^ 2) ^ (1 / 4 : ℝ) * ₂F₁ (1 / 2 : ℝ) (1 / 2) 1 t := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    exact Real.ordinaryHypergeometric_one_twelfth_five_twelfths_one_deg6 ⟨ht.1.le, ht.2⟩
  exact tendsto_nhds_unique (h1.congr' heq) h2

private lemma hgSixth_v1_eq :
    ₂F₁ (1 / 6 : ℝ) (5 / 6) 1 ((121 - 21 * Real.sqrt 33) / 242) =
      (11 : ℝ) ^ (1 / 4 : ℝ) / 2 * ₂F₁ (1 / 6 : ℝ) (5 / 6) 1 (1 / 2) := by
  set s2 : ℝ := Real.sqrt 2
  set s33 : ℝ := Real.sqrt 33
  have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs33_sq : s33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  have hs2_gt1 : 1 < s2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h21s33_lt : 21 * s33 < 121 := by nlinarith
  set v1 : ℝ := (121 - 21 * s33) / 242
  have hv1_pos : 0 < v1 := by dsimp [v1]; linarith
  have hv1_mem : v1 ∈ Set.Ioo ((1 - s2) / 2) (1 / 2) :=
    ⟨by linarith, by dsimp [v1]; linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 33)]⟩
  have hquad := Real.ordinaryHypergeometric_quad_four_mul (a := (1 / 6 : ℝ)) (b := (5 / 6 : ℝ))
    (x := v1) (fun n ↦ by rw [show (1 / 6 + 5 / 6 + 1 : ℝ) / 2 = 1 by ring]; positivity) hv1_mem
  rw [show (1 / 6 + 5 / 6 + 1 : ℝ) / 2 = 1 by ring, show (1 / 6 : ℝ) / 2 = 1 / 12 by ring,
    show (5 / 6 : ℝ) / 2 = 5 / 12 by ring] at hquad
  have hv1_prod : 4 * v1 * (1 - v1) = 8 / 1331 := by
    dsimp [v1]
    rw [show 4 * ((121 - 21 * s33) / 242) * (1 - (121 - 21 * s33) / 242) =
      (121 ^ 2 - 441 * s33 ^ 2) / 14641 by ring, hs33_sq]
    norm_num
  set lam0 : ℝ := 17 - 12 * s2
  have h12s2_lt : 12 * s2 < 17 := by nlinarith
  have h33_lt_24s2 : 33 < 24 * s2 := by nlinarith
  have hlam0_mem : lam0 ∈ Set.Ico (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
  have hdeg6 := Real.ordinaryHypergeometric_one_twelfth_five_twelfths_one_deg6 hlam0_mem
  have hQ_lam0 : 1 - lam0 + lam0 ^ 2 = 33 * (s2 - 1) ^ 4 := by
    dsimp [lam0]; ring_nf
    rw [show s2 ^ 4 = (s2 ^ 2) ^ 2 by ring, show s2 ^ 3 = s2 * s2 ^ 2 by ring, hs2_sq]; ring
  have hlam0_eq_p4 : lam0 = (s2 - 1) ^ 4 := by
    dsimp [lam0]; ring_nf
    rw [show s2 ^ 4 = (s2 ^ 2) ^ 2 by ring, show s2 ^ 3 = s2 * s2 ^ 2 by ring, hs2_sq]; ring
  have harg_lam0 : 27 * lam0 ^ 2 * (1 - lam0) ^ 2 / (4 * (1 - lam0 + lam0 ^ 2) ^ 3) =
      8 / 1331 := by
    have hlam0_pos : 0 < lam0 := by linarith
    have h1 : 1 - lam0 + lam0 ^ 2 = 33 * lam0 := by rw [hQ_lam0, hlam0_eq_p4]
    have h2 : (1 - lam0) ^ 2 = 32 * lam0 := by
      dsimp [lam0]; ring_nf; linear_combination 144 * hs2_sq
    rw [h1, h2]
    field_simp [hlam0_pos.ne']
    ring
  rw [hv1_prod] at hquad
  rw [harg_lam0, hQ_lam0] at hdeg6
  have h33_pow : (33 * (s2 - 1) ^ 4) ^ (1 / 4 : ℝ) = (33 : ℝ) ^ (1 / 4 : ℝ) * (s2 - 1) := by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast (s2 - 1) 4,
      ← Real.rpow_mul (by linarith), show (4 : ℕ) * (1 / 4 : ℝ) = 1 by push_cast; ring,
      Real.rpow_one]
  rw [hquad, hdeg6, h33_pow, hgSixth_half_eq, hgHalf_half_eq]
  have hrpow_33 : (33 : ℝ) ^ (1 / 4 : ℝ) = (11 : ℝ) ^ (1 / 4 : ℝ) * (3 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [show (33 : ℝ) = 11 * 3 by norm_num, Real.mul_rpow (by norm_num) (by norm_num)]
  have hrpow_34 : (3 / 4 : ℝ) ^ (1 / 4 : ℝ) * s2 = (3 : ℝ) ^ (1 / 4 : ℝ) := by
    have h4 : (4 : ℝ) ^ (1 / 4 : ℝ) = s2 := by
      calc (4 : ℝ) ^ (1 / 4 : ℝ) = ((2 : ℝ) ^ (2 : ℕ)) ^ (1 / 4 : ℝ) := by norm_num
        _ = (2 : ℝ) ^ ((2 : ℝ) * (1 / 4 : ℝ)) := by
            rw [← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_mul (by norm_num)]; norm_num
        _ = s2 := by rw [show (2 : ℝ) * (1 / 4 : ℝ) = 1 / 2 by ring, ← Real.sqrt_eq_rpow]
    rw [Real.div_rpow (by norm_num) (by norm_num), h4]
    field_simp [hs2_pos.ne']
  rw [hrpow_33]
  have hs2_sub1_ne : s2 - 1 ≠ 0 := by linarith
  have h3_pow_ne : (3 : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  calc (11 : ℝ) ^ (1 / 4 : ℝ) * (3 : ℝ) ^ (1 / 4 : ℝ) * (s2 - 1) *
        ₂F₁ (1 / 2 : ℝ) (1 / 2) 1 (17 - 12 * s2)
      = (11 : ℝ) ^ (1 / 4 : ℝ) / 2 *
          (((3 : ℝ) ^ (1 / 4 : ℝ) / s2) * (2 * s2 * (s2 - 1) *
            ₂F₁ (1 / 2 : ℝ) (1 / 2) 1 (17 - 12 * s2))) := by
        field_simp [hs2_pos.ne']
    _ = _ := by
        have h34' : (3 / 4 : ℝ) ^ (1 / 4 : ℝ) = (3 : ℝ) ^ (1 / 4 : ℝ) / s2 := by
          rw [← hrpow_34]; field_simp [hs2_pos.ne']
        rw [h34']

private def deg6Q (t : ℝ) : ℝ := 1 - t + t ^ 2

private def deg6Vt1 (t : ℝ) : ℝ :=
  (1 - (1 + t) * (2 - t) * (1 - 2 * t) / (2 * deg6Q t ^ (3 / 2 : ℝ))) / 2

private def deg6Vt2 (t : ℝ) : ℝ := 1 - deg6Vt1 t

private lemma deg6Q_pos (t : ℝ) : 0 < deg6Q t := by
  dsimp [deg6Q]; nlinarith [sq_nonneg (t - 1 / 2)]

private lemma deg6Vt1_prod (t : ℝ) :
    4 * deg6Vt1 t * (1 - deg6Vt1 t) = 27 * t ^ 2 * (1 - t) ^ 2 / (4 * deg6Q t ^ 3) := by
  have hQ_pos : 0 < deg6Q t := deg6Q_pos t
  have hQ32_sq : (deg6Q t ^ (3 / 2 : ℝ)) ^ 2 = deg6Q t ^ 3 := by
    rw [← Real.rpow_natCast (deg6Q t ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hQ_pos.le,
      show (3 / 2 : ℝ) * (2 : ℕ) = (3 : ℕ) by push_cast; ring, Real.rpow_natCast]
  have hQ32_ne : deg6Q t ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hQ_pos _).ne'
  dsimp [deg6Vt1]
  have h1 : 4 * ((1 - (1 + t) * (2 - t) * (1 - 2 * t) / (2 * deg6Q t ^ (3 / 2 : ℝ))) / 2) *
      (1 - (1 - (1 + t) * (2 - t) * (1 - 2 * t) / (2 * deg6Q t ^ (3 / 2 : ℝ))) / 2) =
      1 - ((1 + t) * (2 - t) * (1 - 2 * t)) ^ 2 / (4 * (deg6Q t ^ (3 / 2 : ℝ)) ^ 2) := by
    field_simp [hQ32_ne]; ring
  rw [h1, hQ32_sq]
  field_simp [pow_ne_zero 3 hQ_pos.ne']
  dsimp [deg6Q]; ring

private lemma deg6Vt1_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    deg6Vt1 t ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
  have hQ_pos : 0 < deg6Q t := deg6Q_pos t
  have hQ32_pos : 0 < deg6Q t ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hQ_pos _
  have hP_pos : 0 < (1 + t) * (2 - t) * (1 - 2 * t) :=
    mul_pos (mul_pos (by linarith [ht.1]) (by linarith [ht.2])) (by linarith [ht.2])
  have hQ32_sq : (deg6Q t ^ (3 / 2 : ℝ)) ^ 2 = deg6Q t ^ 3 := by
    rw [← Real.rpow_natCast (deg6Q t ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hQ_pos.le,
      show (3 / 2 : ℝ) * (2 : ℕ) = (3 : ℕ) by push_cast; ring, Real.rpow_natCast]
  have hQ2 : (2 * deg6Q t ^ (3 / 2 : ℝ)) ^ 2 = 4 * deg6Q t ^ 3 := by
    rw [mul_pow, hQ32_sq]; norm_num
  have hsq : ((1 + t) * (2 - t) * (1 - 2 * t)) ^ 2 < (2 * deg6Q t ^ (3 / 2 : ℝ)) ^ 2 := by
    rw [hQ2]
    have hdiff : 4 * deg6Q t ^ 3 - ((1 + t) * (2 - t) * (1 - 2 * t)) ^ 2 =
        27 * t ^ 2 * (1 - t) ^ 2 := by dsimp [deg6Q]; ring
    have ht1 : 0 < t * (1 - t) := mul_pos ht.1 (by linarith [ht.2])
    nlinarith [sq_pos_of_pos ht1]
  have hlt : (1 + t) * (2 - t) * (1 - 2 * t) < 2 * deg6Q t ^ (3 / 2 : ℝ) := by nlinarith
  have hdiv_lt : (1 + t) * (2 - t) * (1 - 2 * t) / (2 * deg6Q t ^ (3 / 2 : ℝ)) < 1 :=
    (div_lt_one (by positivity)).mpr hlt
  have hdiv_pos : 0 < (1 + t) * (2 - t) * (1 - 2 * t) / (2 * deg6Q t ^ (3 / 2 : ℝ)) := by
    positivity
  dsimp [deg6Vt1]; exact ⟨by linarith, by linarith⟩

private lemma hasDerivAt_deg6Vt1 (t : ℝ) :
    HasDerivAt deg6Vt1 (27 * t * (1 - t) * Real.sqrt (deg6Q t) / (8 * deg6Q t ^ 3)) t := by
  have hQ_pos : 0 < deg6Q t := deg6Q_pos t
  have hQ_d : HasDerivAt deg6Q (2 * t - 1) t := by
    change HasDerivAt (fun x : ℝ ↦ 1 - x + x ^ 2) (2 * t - 1) t
    refine (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
      (hasDerivAt_pow 2 t)).congr_deriv ?_
    simp only [Nat.cast_ofNat]; ring
  have hQ32_d : HasDerivAt (fun x ↦ 2 * deg6Q x ^ (3 / 2 : ℝ))
      (3 * Real.sqrt (deg6Q t) * (2 * t - 1)) t := by
    have h := (hQ_d.rpow_const (p := (3 / 2 : ℝ)) (Or.inl hQ_pos.ne')).const_mul 2
    refine h.congr_deriv ?_
    rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by ring, ← Real.sqrt_eq_rpow]
    ring
  have hP_d : HasDerivAt (fun x ↦ (1 + x) * (2 - x) * (1 - 2 * x))
      (-3 - 6 * t + 6 * t ^ 2) t := by
    have h1 : HasDerivAt (fun x ↦ (1 + x) * (2 - x)) (1 - 2 * t) t := by
      refine (((hasDerivAt_id t).const_add 1).mul ((hasDerivAt_id t).const_sub 2)).congr_deriv ?_
      simp only [id_eq]; ring
    have h2 : HasDerivAt (fun x ↦ 1 - 2 * x) (-2) t :=
      ((hasDerivAt_id t).const_mul 2).const_sub 1 |>.congr_deriv (by ring)
    exact (h1.mul h2).congr_deriv (by ring)
  have hquot := hP_d.div hQ32_d (by positivity : 2 * deg6Q t ^ (3 / 2 : ℝ) ≠ 0)
  have hfin := ((hquot.const_sub 1).div_const 2)
  refine hfin.congr_deriv ?_
  have hQ32_eq : deg6Q t ^ (3 / 2 : ℝ) = deg6Q t * Real.sqrt (deg6Q t) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by ring, Real.rpow_add hQ_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hQ32_sq : (deg6Q t ^ (3 / 2 : ℝ)) ^ 2 = deg6Q t ^ 3 := by
    rw [← Real.rpow_natCast (deg6Q t ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hQ_pos.le,
      show (3 / 2 : ℝ) * (2 : ℕ) = (3 : ℕ) by push_cast; ring, Real.rpow_natCast]
  have hQ_ne : deg6Q t ≠ 0 := hQ_pos.ne'
  rw [mul_pow, hQ32_sq, hQ32_eq]
  field_simp [hQ_ne]
  dsimp [deg6Q]
  ring

private lemma ascPochhammer_eval_nonneg (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    0 ≤ (ascPochhammer ℝ n).eval a := by
  induction n with
  | zero => simp [ascPochhammer_zero]
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_nonneg ih (by positivity)

private lemma ordinaryHypergeometric_ge_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) : 1 ≤ ₂F₁ a b (1 : ℝ) x := by
  have hx_norm : ‖x‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hx0]; exact hx1
  have hsum := hasSum_ordinaryHypergeometric a b (1 : ℝ) hx_norm
  have h0 :
      ∑ n ∈ Finset.range 1, ordinaryHypergeometricCoefficient a b (1 : ℝ) n * x ^ n = 1 := by
    simp [ordinaryHypergeometricCoefficient]
  have hle : ∑ n ∈ Finset.range 1, ordinaryHypergeometricCoefficient a b (1 : ℝ) n * x ^ n ≤
      ₂F₁ a b (1 : ℝ) x := by
    refine sum_le_hasSum (Finset.range 1) (fun n _ ↦ ?_) hsum
    have hpa : 0 ≤ (ascPochhammer ℝ n).eval a := ascPochhammer_eval_nonneg a ha n
    have hpb : 0 ≤ (ascPochhammer ℝ n).eval b := ascPochhammer_eval_nonneg b hb n
    have hpc : 0 ≤ (ascPochhammer ℝ n).eval (1 : ℝ) := ascPochhammer_eval_nonneg 1 zero_le_one n
    have hfn : 0 ≤ ((n.factorial : ℝ)⁻¹) := by positivity
    dsimp [ordinaryHypergeometricCoefficient]
    positivity
  calc (1 : ℝ) = ∑ n ∈ Finset.range 1, ordinaryHypergeometricCoefficient a b (1 : ℝ) n * x ^ n :=
        h0.symm
    _ ≤ ₂F₁ a b (1 : ℝ) x := hle

private lemma hgSixth_deg6Vt2_eq {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ₂F₁ (1 / 6 : ℝ) (5 / 6) 1 (deg6Vt2 t) =
      deg6Q t ^ (1 / 4 : ℝ) * ₂F₁ (1 / 2 : ℝ) (1 / 2) 1 (1 - t) := by
  let F6 : ℝ → ℝ := ₂F₁ (1 / 6 : ℝ) (5 / 6) (1 : ℝ)
  let F2 : ℝ → ℝ := ₂F₁ (1 / 2 : ℝ) (1 / 2) (1 : ℝ)
  let H : ℝ → ℝ := fun s ↦ F6 (deg6Vt2 s) / F6 (deg6Vt1 s) - F2 (1 - s) / F2 s
  have hc1 : ∀ n : ℕ, (1 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  have hs2_gt1 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hF6_vt1_eq : ∀ s ∈ Set.Ioc (0 : ℝ) (1 / 2),
      F6 (deg6Vt1 s) = deg6Q s ^ (1 / 4 : ℝ) * F2 s := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
    · simp only [deg6Vt1, deg6Q, F6, F2]
      norm_num [hgSixth_half_eq]
    · have hvt1 := deg6Vt1_mem_Ioo ⟨hs.1, hs_lt⟩
      have hvt1_mem : deg6Vt1 s ∈ Set.Ioo ((1 - Real.sqrt 2) / 2) (1 / 2) :=
        ⟨by linarith [hvt1.1], hvt1.2⟩
      have hquad := Real.ordinaryHypergeometric_quad_four_mul (a := (1 / 6 : ℝ))
        (b := (5 / 6 : ℝ)) (x := deg6Vt1 s)
        (fun n ↦ by rw [show (1 / 6 + 5 / 6 + 1 : ℝ) / 2 = 1 by ring]; positivity) hvt1_mem
      rw [show (1 / 6 + 5 / 6 + 1 : ℝ) / 2 = 1 by ring, show (1 / 6 : ℝ) / 2 = 1 / 12 by ring,
        show (5 / 6 : ℝ) / 2 = 5 / 12 by ring, deg6Vt1_prod] at hquad
      have hdeg6 := Real.ordinaryHypergeometric_one_twelfth_five_twelfths_one_deg6
        ⟨hs.1.le, hs_lt⟩
      exact hquad.trans hdeg6
  have hF6_vt1_pos : ∀ s ∈ Set.Ioc (0 : ℝ) (1 / 2), 1 ≤ F6 (deg6Vt1 s) := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
    · have hvt : deg6Vt1 (1 / 2) = 1 / 2 := by simp [deg6Vt1]
      rw [hvt]; exact ordinaryHypergeometric_ge_one (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
    · have hvt := deg6Vt1_mem_Ioo ⟨hs.1, hs_lt⟩
      exact ordinaryHypergeometric_ge_one (by norm_num) (by norm_num) hvt.1.le
        (by linarith [hvt.2])
  have hF2_pos : ∀ s ∈ Set.Ioc (0 : ℝ) (1 / 2), 1 ≤ F2 s := fun s hs ↦
    ordinaryHypergeometric_ge_one (by norm_num) (by norm_num) hs.1.le (by linarith [hs.2])
  have hQ_cont : Continuous deg6Q := by
    change Continuous (fun t : ℝ ↦ 1 - t + t ^ 2); fun_prop
  have hvt1_cont : Continuous deg6Vt1 := by
    change Continuous (fun t : ℝ ↦
      (1 - (1 + t) * (2 - t) * (1 - 2 * t) / (2 * deg6Q t ^ (3 / 2 : ℝ))) / 2)
    refine (continuous_const.sub (Continuous.div (by fun_prop)
      ((hQ_cont.rpow_const (fun x ↦ Or.inl (deg6Q_pos x).ne')).const_mul 2)
      (fun x ↦ by positivity [deg6Q_pos x]))).div_const 2
  have hH_cont : ContinuousOn H (Set.Ioc (0 : ℝ) (1 / 2)) := fun s hs ↦ by
    have hvt1_norm : ‖deg6Vt1 s‖ < 1 := by
      rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
      · norm_num [deg6Vt1]
      · have h := deg6Vt1_mem_Ioo ⟨hs.1, hs_lt⟩
        rw [Real.norm_eq_abs, abs_of_pos h.1]; linarith [h.2]
    have hvt2_norm : ‖deg6Vt2 s‖ < 1 := by
      rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
      · norm_num [deg6Vt2, deg6Vt1]
      · have h := deg6Vt1_mem_Ioo ⟨hs.1, hs_lt⟩
        change ‖1 - deg6Vt1 s‖ < 1
        rw [Real.norm_eq_abs, abs_of_pos (by linarith [h.2])]; linarith [h.1]
    have hs_norm : ‖s‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hs.1]; linarith [hs.2]
    have h1ms_norm : ‖1 - s‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos (by linarith [hs.2])]; linarith [hs.1]
    have hc_f6_1 := ((hasDerivAt_ordinaryHypergeometric (1 / 6 : ℝ) (5 / 6) (c := (1 : ℝ))
      hc1 hvt1_norm).continuousAt).comp hvt1_cont.continuousAt
    have hc_f6_2 := ((hasDerivAt_ordinaryHypergeometric (1 / 6 : ℝ) (5 / 6) (c := (1 : ℝ))
      hc1 hvt2_norm).continuousAt).comp (continuous_const.sub hvt1_cont).continuousAt
    have hc_f2_1 := (hasDerivAt_ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) (c := (1 : ℝ))
      hc1 hs_norm).continuousAt
    have hc_f2_2 := ((hasDerivAt_ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) (c := (1 : ℝ))
      hc1 h1ms_norm).continuousAt).comp (continuous_const.sub continuous_id).continuousAt
    have hdiv1 : ContinuousAt (fun x ↦ F6 (deg6Vt2 x) / F6 (deg6Vt1 x)) s :=
      hc_f6_2.div hc_f6_1 (by linarith [hF6_vt1_pos s hs])
    have hdiv2 : ContinuousAt (fun x ↦ F2 (1 - x) / F2 x) s :=
      hc_f2_2.div hc_f2_1 (by linarith [hF2_pos s hs])
    exact (hdiv1.sub hdiv2).continuousWithinAt
  have hH_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt H 0 s := fun s hs ↦ by
    have hvt1 := deg6Vt1_mem_Ioo hs
    have hvt1_01 : deg6Vt1 s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hvt1.1, by linarith [hvt1.2]⟩
    have hvt1_norm : ‖deg6Vt1 s‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos hvt1.1]; linarith [hvt1.2]
    have hvt2_norm : ‖deg6Vt2 s‖ < 1 := by
      change ‖1 - deg6Vt1 s‖ < 1
      rw [Real.norm_eq_abs, abs_of_pos (by linarith [hvt1.2])]; linarith [hvt1.1]
    have hs_norm : ‖s‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hs.1]; linarith [hs.2]
    have h1ms_norm : ‖1 - s‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos (by linarith [hs.2])]; linarith [hs.1]
    have hd_vt1 := hasDerivAt_deg6Vt1 s
    have hd_vt2 : HasDerivAt deg6Vt2
        (-(27 * s * (1 - s) * Real.sqrt (deg6Q s) / (8 * deg6Q s ^ 3))) s :=
      hd_vt1.const_sub 1
    have hd_f6_1 : HasDerivAt (fun u ↦ F6 (deg6Vt1 u))
        (deriv F6 (deg6Vt1 s) *
          (27 * s * (1 - s) * Real.sqrt (deg6Q s) / (8 * deg6Q s ^ 3))) s := by
      have h :=
        (hasDerivAt_ordinaryHypergeometric (1 / 6 : ℝ) (5 / 6) hc1 hvt1_norm).comp s hd_vt1
      rw [← (hasDerivAt_ordinaryHypergeometric (1 / 6 : ℝ) (5 / 6) hc1 hvt1_norm).deriv] at h
      exact h
    have hd_f6_2 : HasDerivAt (fun u ↦ F6 (deg6Vt2 u))
        (deriv F6 (deg6Vt2 s) *
          -(27 * s * (1 - s) * Real.sqrt (deg6Q s) / (8 * deg6Q s ^ 3))) s := by
      have h :=
        (hasDerivAt_ordinaryHypergeometric (1 / 6 : ℝ) (5 / 6) hc1 hvt2_norm).comp s hd_vt2
      rw [← (hasDerivAt_ordinaryHypergeometric (1 / 6 : ℝ) (5 / 6) hc1 hvt2_norm).deriv] at h
      exact h
    have hd_f2_1 : HasDerivAt F2 (deriv F2 s) s := by
      have h := hasDerivAt_ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) hc1 hs_norm
      rwa [← h.deriv] at h
    have hd_f2_2 : HasDerivAt (fun u ↦ F2 (1 - u)) (-deriv F2 (1 - s)) s := by
      have h := (hasDerivAt_ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) (c := (1 : ℝ))
        hc1 h1ms_norm).comp s ((hasDerivAt_id s).const_sub 1)
      rw [← (hasDerivAt_ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) (c := (1 : ℝ))
        hc1 h1ms_norm).deriv] at h
      change HasDerivAt (fun u ↦ F2 (1 - u)) (deriv F2 (1 - s) * (-1)) s at h
      simpa only [mul_neg_one] using h
    have hF6_ne : F6 (deg6Vt1 s) ≠ 0 := by linarith [hF6_vt1_pos s ⟨hs.1, hs.2.le⟩]
    have hF2_ne : F2 s ≠ 0 := by linarith [hF2_pos s ⟨hs.1, hs.2.le⟩]
    refine ((hd_f6_2.div hd_f6_1 hF6_ne).sub (hd_f2_2.div hd_f2_1 hF2_ne)).congr_deriv ?_
    have hW6 := wronskian_hypergeometric_symm_eq (a := 1 / 6) (by norm_num) (by norm_num) hvt1_01
    have hW2 := wronskian_hypergeometric_symm_eq (a := 1 / 2) (by norm_num) (by norm_num)
      ⟨hs.1, by linarith [hs.2]⟩
    rw [show Real.pi * (1 / 6 : ℝ) = Real.pi / 6 by ring, Real.sin_pi_div_six,
      show (1 - 1 / 6 : ℝ) = 5 / 6 by ring] at hW6
    rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two,
      show (1 - 1 / 2 : ℝ) = 1 / 2 by ring] at hW2
    have hF6_rel := hF6_vt1_eq s ⟨hs.1, hs.2.le⟩
    have hQ_pos : 0 < deg6Q s := deg6Q_pos s
    have hQ14_sq : (deg6Q s ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (deg6Q s) := by
      rw [← Real.rpow_natCast (deg6Q s ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hQ_pos.le,
        show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by push_cast; ring, ← Real.sqrt_eq_rpow]
    have hvt1_ne : deg6Vt1 s ≠ 0 := hvt1.1.ne'
    have h1mvt1_ne : 1 - deg6Vt1 s ≠ 0 := (by linarith [hvt1.2] : 1 - deg6Vt1 s ≠ 0)
    have hvt_prod : deg6Vt1 s * (1 - deg6Vt1 s) =
        27 * s ^ 2 * (1 - s) ^ 2 / (16 * deg6Q s ^ 3) := by
      linear_combination deg6Vt1_prod s / 4
    have hW6' : F6 (deg6Vt1 s) * (-deriv F6 (1 - deg6Vt1 s)) -
          deriv F6 (deg6Vt1 s) * F6 (1 - deg6Vt1 s) =
        -1 / (2 * Real.pi) / (deg6Vt1 s * (1 - deg6Vt1 s)) := by
      change deg6Vt1 s * (1 - deg6Vt1 s) * (F6 (deg6Vt1 s) * (-deriv F6 (1 - deg6Vt1 s)) -
        deriv F6 (deg6Vt1 s) * F6 (1 - deg6Vt1 s)) = -(1 / 2) / Real.pi at hW6
      rw [eq_div_iff (mul_ne_zero hvt1_ne h1mvt1_ne)]
      linear_combination hW6
    have hW2' : F2 s * (-deriv F2 (1 - s)) - deriv F2 s * F2 (1 - s) =
        -1 / Real.pi / (s * (1 - s)) := by
      change s * (1 - s) * (F2 s * (-deriv F2 (1 - s)) -
        deriv F2 s * F2 (1 - s)) = -1 / Real.pi at hW2
      rw [eq_div_iff (mul_ne_zero hs.1.ne' (by linarith [hs.2] : 1 - s ≠ 0))]
      linear_combination hW2
    change (deriv F6 (deg6Vt2 s) *
          -(27 * s * (1 - s) * Real.sqrt (deg6Q s) / (8 * deg6Q s ^ 3)) * F6 (deg6Vt1 s) -
        F6 (deg6Vt2 s) * (deriv F6 (deg6Vt1 s) *
          (27 * s * (1 - s) * Real.sqrt (deg6Q s) / (8 * deg6Q s ^ 3)))) / F6 (deg6Vt1 s) ^ 2 -
      ((-deriv F2 (1 - s) * F2 s - F2 (1 - s) * deriv F2 s) / F2 s ^ 2) = 0
    have hnum1 : deriv F6 (deg6Vt2 s) *
          -(27 * s * (1 - s) * Real.sqrt (deg6Q s) / (8 * deg6Q s ^ 3)) * F6 (deg6Vt1 s) -
        F6 (deg6Vt2 s) * (deriv F6 (deg6Vt1 s) *
          (27 * s * (1 - s) * Real.sqrt (deg6Q s) / (8 * deg6Q s ^ 3))) =
        (27 * s * (1 - s) * Real.sqrt (deg6Q s) / (8 * deg6Q s ^ 3)) *
          (F6 (deg6Vt1 s) * (-deriv F6 (1 - deg6Vt1 s)) -
            deriv F6 (deg6Vt1 s) * F6 (1 - deg6Vt1 s)) := by
      dsimp [deg6Vt2]; ring
    have hnum2 : -deriv F2 (1 - s) * F2 s - F2 (1 - s) * deriv F2 s =
        F2 s * (-deriv F2 (1 - s)) - deriv F2 s * F2 (1 - s) := by ring
    rw [hnum1, hnum2, hW6', hW2', hvt_prod, hF6_rel, mul_pow, hQ14_sq]
    have hs_ne : s ≠ 0 := hs.1.ne'
    have h1s_ne : 1 - s ≠ 0 := by linarith [hs.2]
    have hQ_ne : deg6Q s ≠ 0 := hQ_pos.ne'
    have hsqQ_ne : Real.sqrt (deg6Q s) ≠ 0 := (Real.sqrt_pos.mpr hQ_pos).ne'
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hs_ne, h1s_ne, hQ_ne, hsqQ_ne, hpi_ne, hF2_ne]; ring
  have hH_const : H t = H (1 / 2) := by
    have hcont_t : ContinuousOn H (Set.Icc t (1 / 2)) :=
      hH_cont.mono fun s hs ↦ ⟨ht.1.trans_le hs.1, hs.2⟩
    have hderiv_t : ∀ s ∈ Set.Ioo t (1 / 2), HasDerivAt H 0 s := fun s hs ↦
      hH_deriv s ⟨ht.1.trans hs.1, hs.2⟩
    obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope H (fun _ ↦ 0) ht.2 hcont_t hderiv_t
    have h12t : (1 / 2 : ℝ) - t ≠ 0 := by linarith [ht.2]
    rw [eq_div_iff h12t, zero_mul] at hc
    linarith
  have hH_half : H (1 / 2) = 0 := by
    have hvt1_half : deg6Vt1 (1 / 2) = 1 / 2 := by simp [deg6Vt1]
    have hvt2_half : deg6Vt2 (1 / 2) = 1 / 2 := by simp [deg6Vt2]; linarith [hvt1_half]
    have hF6_ne : F6 (1 / 2) ≠ 0 := by
      have h := hF6_vt1_pos (1 / 2) ⟨by norm_num, le_rfl⟩
      rw [hvt1_half] at h; linarith
    have hF2_ne : F2 (1 / 2) ≠ 0 := by linarith [hF2_pos (1 / 2) ⟨by norm_num, le_rfl⟩]
    dsimp [H]
    rw [hvt1_half, hvt2_half, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, div_self hF6_ne,
      div_self hF2_ne, sub_self]
  rw [hH_half] at hH_const
  dsimp [H] at hH_const
  rw [hF6_vt1_eq t ⟨ht.1, ht.2.le⟩] at hH_const
  have hQ14_ne : deg6Q t ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (deg6Q_pos t) _).ne'
  have hF2_ne : F2 t ≠ 0 := by linarith [hF2_pos t ⟨ht.1, ht.2.le⟩]
  have hdiv := sub_eq_zero.mp hH_const
  have hmul := congrArg (· * (deg6Q t ^ (1 / 4 : ℝ) * F2 t)) hdiv
  change F6 (deg6Vt2 t) / (deg6Q t ^ (1 / 4 : ℝ) * F2 t) * (deg6Q t ^ (1 / 4 : ℝ) * F2 t) =
    F2 (1 - t) / F2 t * (deg6Q t ^ (1 / 4 : ℝ) * F2 t) at hmul
  rw [div_mul_cancel₀ _ (mul_ne_zero hQ14_ne hF2_ne)] at hmul
  dsimp [F6, F2] at hmul hF2_ne
  rw [hmul]
  field_simp [hF2_ne]

private lemma hgHalf_one_sub_lam0_eq :
    ₂F₁ (1 / 2 : ℝ) (1 / 2) 1 (1 - (17 - 12 * Real.sqrt 2)) =
      2 * ₂F₁ (1 / 2 : ℝ) (1 / 2) 1 (17 - 12 * Real.sqrt 2) := by
  set s2 : ℝ := Real.sqrt 2
  set s3 : ℝ := Real.sqrt 3
  have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3_sq : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_pos : 0 < s3 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_gt1 : 1 < s2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  set x : ℝ := 1 - (17 - 12 * s2)
  have hx_abs : |x| < 1 := by
    have h0 : 0 < x := by dsimp [x]; nlinarith
    have h1 : x < 1 := by dsimp [x]; nlinarith
    rw [abs_of_pos h0]; exact h1
  have hq2 := Real.ordinaryHypergeometric_quad_two_mul (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (fun n ↦ by rw [show 2 * (1 / 2 : ℝ) = 1 by ring]; positivity)
    (fun n ↦ by rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by ring]; positivity) hx_abs
  rw [show 2 * (1 / 2 : ℝ) = 1 by ring, show (1 / 2 : ℝ) - 1 / 2 = 0 by ring,
    show (1 / 2 : ℝ) - 1 = -(1 / 2) by ring, show (1 / 2 : ℝ) - (1 / 2) / 2 = 1 / 4 by ring,
    show (1 / 2 : ℝ) + (1 - 1 / 2) / 2 = 3 / 4 by ring, show (1 / 2 : ℝ) + 1 / 2 = 1 by ring,
    Real.rpow_zero, one_mul] at hq2
  have hx_arg : x ^ 2 / (2 - x) ^ 2 = 8 / 9 := by
    dsimp [x]; field_simp [show 2 - (1 - (17 - 12 * s2)) ≠ 0 by nlinarith]
    ring_nf; rw [hs2_sq]; ring
  have hqq := Real.ordinaryHypergeometric_quarter_three_quarters_one_eq_half_half
    (u := 8 / 9) ⟨by norm_num, by norm_num⟩
  have hsqrt_19 : Real.sqrt (1 - 8 / 9 : ℝ) = 1 / 3 := by
    rw [show (1 - 8 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt_32 : Real.sqrt (2 / (1 + 1 / 3 : ℝ)) = s3 / s2 := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ s3 / s2)]
    congr 1; rw [div_pow, hs3_sq, hs2_sq]; norm_num
  rw [hsqrt_19, hsqrt_32, show (1 - 1 / 3 : ℝ) / (1 + 1 / 3) = 1 / 2 by norm_num] at hqq
  have h1x2 : (1 - x / 2) ^ (-(1 / 2 : ℝ)) = 1 / (s3 * (s2 - 1)) := by
    have h1x2_pos : 0 < 1 - x / 2 := by dsimp [x]; nlinarith
    have hden_pos : 0 < s3 * (s2 - 1) := mul_pos hs3_pos (by linarith)
    rw [Real.rpow_neg h1x2_pos.le, ← Real.sqrt_eq_rpow, one_div]
    congr 1
    rw [← Real.sqrt_sq hden_pos.le]
    congr 1; dsimp [x]; rw [mul_pow, hs3_sq]
    linear_combination -3 * hs2_sq
  rw [hx_arg, hqq, h1x2, hgHalf_half_eq] at hq2
  have hs3_ne : s3 ≠ 0 := hs3_pos.ne'
  have hs21_ne : s2 - 1 ≠ 0 := by linarith
  rw [hq2]
  change 1 / (s3 * (s2 - 1)) * (s3 / s2 * (2 * s2 * (s2 - 1) *
    ₂F₁ (1 / 2 : ℝ) (1 / 2) 1 (17 - 12 * s2))) =
    2 * ₂F₁ (1 / 2 : ℝ) (1 / 2) 1 (17 - 12 * s2)
  field_simp [hs3_ne, hs2_pos.ne', hs21_ne]

/-- Joyce–Zucker algebraic evaluation `₂F₁(1/12, 5/12; 1/2; 1323/1331) = (3/4) * 11^(1/4)`. -/
theorem joyce_zucker_1323_div_1331 :
    ₂F₁ (1 / 12 : ℝ) (5 / 12) (1 / 2) (1323 / 1331) = 3 / 4 * (11 : ℝ) ^ (1 / 4 : ℝ) := by
  set s2 : ℝ := Real.sqrt 2
  set s33 : ℝ := Real.sqrt 33
  have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs33_sq : s33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  have hs2_gt1 : 1 < s2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h21s33_lt : 21 * s33 < 121 := by nlinarith
  have hsqrt_z : Real.sqrt (1323 / 1331) = 21 * s33 / 121 := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 21 * s33 / 121)]
    congr 1; field_simp; rw [hs33_sq]; norm_num
  have hzj := Real.ordinaryHypergeometric_zucker_joyce (1 / 12 : ℝ) (5 / 12)
    (fun n ↦ by positivity) (by norm_num : (0 : ℝ) ≤ 1323 / 1331) (by norm_num)
  rw [show (1 / 12 : ℝ) + 5 / 12 + 1 / 2 = 1 by ring, show (1 / 12 : ℝ) + 1 / 2 = 7 / 12 by ring,
    show (5 / 12 : ℝ) + 1 / 2 = 11 / 12 by ring, show 2 * (1 / 12 : ℝ) = 1 / 6 by ring,
    show 2 * (5 / 12 : ℝ) = 5 / 6 by ring, hsqrt_z] at hzj
  have hbail := Real.ordinaryHypergeometric_bailey (1 / 6 : ℝ) (c := (1 : ℝ))
    (fun n ↦ by positivity)
  rw [show (1 - 1 / 6 : ℝ) = 5 / 6 by ring, show ((1 : ℝ) + 1) / 2 = 1 by ring,
    show ((1 : ℝ) + 1 / 6) / 2 = 7 / 12 by ring,
    show (5 / 6 + 1 : ℝ) / 2 = 11 / 12 by ring] at hbail
  have hF6_pos : 0 < ₂F₁ (1 / 6 : ℝ) (5 / 6) (1 : ℝ) (1 / 2 : ℝ) := by
    rw [hbail]
    have h1 := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    have h2 := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1)
    have h3 := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 7 / 12)
    have h4 := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 11 / 12)
    positivity
  set lam0 : ℝ := 17 - 12 * s2
  have hlam0_pos : 0 < lam0 := by dsimp [lam0]; nlinarith
  have hlam0_lt : lam0 < 1 / 2 := by dsimp [lam0]; nlinarith
  have hlam0_mem : lam0 ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨hlam0_pos, hlam0_lt⟩
  have hQ_lam0 : deg6Q lam0 = 33 * (s2 - 1) ^ 4 := by
    dsimp [deg6Q, lam0]; ring_nf
    rw [show s2 ^ 4 = (s2 ^ 2) ^ 2 by ring, show s2 ^ 3 = s2 * s2 ^ 2 by ring, hs2_sq]; ring
  have hQ_eq : deg6Q lam0 = 33 * lam0 := by
    rw [hQ_lam0]; congr 1; dsimp [lam0]; ring_nf
    rw [show s2 ^ 4 = (s2 ^ 2) ^ 2 by ring, show s2 ^ 3 = s2 * s2 ^ 2 by ring, hs2_sq]; ring
  have hQ32_eq : deg6Q lam0 ^ (3 / 2 : ℝ) = 33 * s33 * (s2 - 1) ^ 6 := by
    have h1 : deg6Q lam0 ^ (3 / 2 : ℝ) = (deg6Q lam0 ^ (1 / 2 : ℝ)) ^ 3 := by
      rw [← Real.rpow_natCast (deg6Q lam0 ^ (1 / 2 : ℝ)) 3, ← Real.rpow_mul (deg6Q_pos lam0).le]
      congr 1; norm_num
    have h2 : deg6Q lam0 ^ (1 / 2 : ℝ) = s33 * (s2 - 1) ^ 2 := by
      rw [← Real.sqrt_eq_rpow, hQ_lam0, Real.sqrt_mul (by norm_num),
        show (s2 - 1) ^ 4 = ((s2 - 1) ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    rw [h1, h2, mul_pow, show s33 ^ 3 = 33 * s33 by linear_combination s33 * hs33_sq]
    ring
  have hvt2_val : deg6Vt2 lam0 = (1 + 21 * s33 / 121) / 2 := by
    have hnum : (1 + lam0) * (2 - lam0) * (1 - 2 * lam0) = 18 * (s2 - 1) ^ 6 * 21 := by
      dsimp [lam0]; ring_nf
      rw [show s2 ^ 6 = (s2 ^ 2) ^ 3 by ring, show s2 ^ 5 = s2 * (s2 ^ 2) ^ 2 by ring,
        show s2 ^ 4 = (s2 ^ 2) ^ 2 by ring, show s2 ^ 3 = s2 * s2 ^ 2 by ring, hs2_sq]
      ring
    have hpow : (1 + lam0) * (2 - lam0) * (1 - 2 * lam0) / (2 * deg6Q lam0 ^ (3 / 2 : ℝ)) =
        21 * s33 / 121 := by
      rw [hnum, hQ32_eq]
      have hs33_ne : s33 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hs21_ne : s2 - 1 ≠ 0 := by linarith
      field_simp [hs33_ne, pow_ne_zero 6 hs21_ne]
      rw [hs33_sq]; ring
    dsimp [deg6Vt2, deg6Vt1]
    rw [hpow]; ring
  have hv1_val : (1 - 21 * s33 / 121) / 2 = (121 - 21 * s33) / 242 := by ring
  have hv2_eq : ₂F₁ (1 / 6 : ℝ) (5 / 6) 1 ((1 + 21 * s33 / 121) / 2) =
      (11 : ℝ) ^ (1 / 4 : ℝ) * ₂F₁ (1 / 6 : ℝ) (5 / 6) 1 (1 / 2) := by
    rw [← hvt2_val, hgSixth_deg6Vt2_eq hlam0_mem, hQ_lam0, hgHalf_one_sub_lam0_eq]
    have h33_pow : (33 * (s2 - 1) ^ 4) ^ (1 / 4 : ℝ) = (33 : ℝ) ^ (1 / 4 : ℝ) * (s2 - 1) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast (s2 - 1) 4,
        ← Real.rpow_mul (by linarith), show (4 : ℕ) * (1 / 4 : ℝ) = 1 by push_cast; ring,
        Real.rpow_one]
    have hrpow_33 : (33 : ℝ) ^ (1 / 4 : ℝ) = (11 : ℝ) ^ (1 / 4 : ℝ) * (3 : ℝ) ^ (1 / 4 : ℝ) := by
      rw [show (33 : ℝ) = 11 * 3 by norm_num, Real.mul_rpow (by norm_num) (by norm_num)]
    have h34' : (3 / 4 : ℝ) ^ (1 / 4 : ℝ) = (3 : ℝ) ^ (1 / 4 : ℝ) / s2 := by
      have h4 : (4 : ℝ) ^ (1 / 4 : ℝ) = s2 := by
        calc (4 : ℝ) ^ (1 / 4 : ℝ) = ((2 : ℝ) ^ (2 : ℕ)) ^ (1 / 4 : ℝ) := by norm_num
          _ = (2 : ℝ) ^ ((2 : ℝ) * (1 / 4 : ℝ)) := by
              rw [← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_mul (by norm_num)]; norm_num
          _ = s2 := by rw [show (2 : ℝ) * (1 / 4 : ℝ) = 1 / 2 by ring, ← Real.sqrt_eq_rpow]
      rw [Real.div_rpow (by norm_num) (by norm_num), h4]
    rw [h33_pow, hrpow_33, hgSixth_half_eq, hgHalf_half_eq, h34']
    field_simp [hs2_pos.ne']; ring
  have hv1_eq : ₂F₁ (1 / 6 : ℝ) (5 / 6) 1 ((1 - 21 * s33 / 121) / 2) =
      (11 : ℝ) ^ (1 / 4 : ℝ) / 2 * ₂F₁ (1 / 6 : ℝ) (5 / 6) 1 (1 / 2) := by
    rw [hv1_val]; exact hgSixth_v1_eq
  have hL_eq : 2 * Real.Gamma (1 / 2) * Real.Gamma 1 /
        (Real.Gamma (7 / 12) * Real.Gamma (11 / 12)) *
        ₂F₁ (1 / 12 : ℝ) (5 / 12) (1 / 2) (1323 / 1331) =
      2 * ₂F₁ (1 / 6 : ℝ) (5 / 6) (1 : ℝ) (1 / 2 : ℝ) *
        ₂F₁ (1 / 12 : ℝ) (5 / 12) (1 / 2) (1323 / 1331) := by
    rw [hbail]; ring
  rw [hzj, hv1_eq, hv2_eq] at hL_eq
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hF6_pos.ne')
  linear_combination -hL_eq

end Papers.arxiv_2604_04799

end
