module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincenzo Lipardi, David Mestel, Georgios
   Stamoulis, "Product-State Approximation Algorithms for the Transverse Field Ising Model",
   arXiv:2601.13106, https://arxiv.org/abs/2601.13106. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_13106.SocSdp
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Certified Numerical Bounds for `β`, `γ`, `q*`, and `β(q*)`

This module defines the edge-approximation ratio functions `R_B(t)` (Definition 3) and
`R_C(q, t)` (Section 6) and their minima `β` and `β(q)` over `t ∈ [0, 1]`, and establishes
certified rational bounds under standard Lean axioms using elementary Taylor bounds for `sin`
and `cos` together with second-derivative convexity certificates:

* `0.71677 < β < 0.71678` (`lt_betaConst`, `betaConst_lt`), matching `β ≈ 0.716775`.
* `0.8156 < β(0.6312)` (`lt_betaParam_6312`) and `β(0.6313) < 0.81565` (`betaParam_6313_lt`),
  pinning the interpolation fixed point `q* ∈ (0.6312, 0.6313)` and approximation factor
  `β(q*) ∈ (0.8156, 0.81565)`.

## Main definitions

* `ratioB`, `betaConst`: `R_B(t) = (1 + t² K(t)) / (1 + t)` and `β = min_{t ∈ [0, 1]} R_B(t)`.
* `ratioC`, `betaParam`: `R_C(q, t) = (1 + ((1 - q²) + q² t²) K(t)) / (1 + t)` and
  `β(q) = min_{t ∈ [0, 1]} R_C(q, t)`.

## Main results

* `exists_isMinOn_ratioC`, `exists_isMinOn_ratioB`, `betaParam_zero`, `betaParam_one`.
* `lt_betaConst`, `betaConst_lt`.
* `lt_betaParam_6312`, `betaParam_6313_lt`.
-/

public section

namespace Papers.arxiv_2601_13106

open Real Set

/-! ### Definitions of `R_B`, `β`, `R_C`, and `β(q)` -/

/-- **Definition 3 (`beta`, `main.tex:626-634`)**: `R_B(t) = (1 + t² K(t)) / (1 + t)`. -/
noncomputable def ratioB (t : ℝ) : ℝ :=
  (1 + t ^ 2 * grothendieckK t) / (1 + t)

/-- Formula for `ratioB t`. -/
theorem ratioB_eq (t : ℝ) : ratioB t = (1 + t ^ 2 * grothendieckK t) / (1 + t) := by rfl

/-- **Definition 3 (`beta`)**: `β = min_{t ∈ [0, 1]} R_B(t)`. -/
noncomputable def betaConst : ℝ :=
  sInf (ratioB '' Set.Icc (0 : ℝ) 1)

/-- Formula for `betaConst`. -/
theorem betaConst_eq_sInf : betaConst = sInf (ratioB '' Set.Icc (0 : ℝ) 1) := by rfl

/-- Section 6 interpolated edge ratio `R_C(q, t) = (1 + ((1 - q²) + q² t²) K(t)) / (1 + t)`. -/
noncomputable def ratioC (q t : ℝ) : ℝ :=
  (1 + ((1 - q ^ 2) + q ^ 2 * t ^ 2) * grothendieckK t) / (1 + t)

/-- Formula for `ratioC q t`. -/
theorem ratioC_eq (q t : ℝ) :
    ratioC q t = (1 + ((1 - q ^ 2) + q ^ 2 * t ^ 2) * grothendieckK t) / (1 + t) := by rfl

/-- Section 6 interpolated edge approximation factor `β(q) = min_{t ∈ [0, 1]} R_C(q, t)`. -/
noncomputable def betaParam (q : ℝ) : ℝ :=
  sInf (ratioC q '' Set.Icc (0 : ℝ) 1)

/-- Formula for `betaParam q`. -/
theorem betaParam_eq_sInf (q : ℝ) : betaParam q = sInf (ratioC q '' Set.Icc (0 : ℝ) 1) := by rfl

/-- `R_C(0, t) = R_A(t)`. -/
theorem ratioC_zero (t : ℝ) : ratioC 0 t = ratioA t := by
  rw [ratioC_eq, ratioA_eq]
  ring

/-- `R_C(1, t) = R_B(t)`. -/
theorem ratioC_one (t : ℝ) : ratioC 1 t = ratioB t := by
  rw [ratioC_eq, ratioB_eq]
  ring

/-- `β(0) = α_GW` (`main.tex:849-852`). -/
theorem betaParam_zero : betaParam 0 = alphaGW := by
  rw [betaParam_eq_sInf, alphaGW_eq_sInf]
  congr 1; ext y; simp [ratioC_zero]

/-- `β(1) = β` (`main.tex:853-857`). -/
theorem betaParam_one : betaParam 1 = betaConst := by
  rw [betaParam_eq_sInf, betaConst_eq_sInf]
  congr 1; ext y; simp [ratioC_one]

/-- For fixed `q`, `t ↦ R_C(q, t)` is continuous on `[0, 1]`. -/
theorem continuousOn_ratioC (q : ℝ) : ContinuousOn (ratioC q) (Set.Icc (0 : ℝ) 1) := by
  unfold ratioC
  refine ContinuousOn.div ?_ ?_ fun t ht ↦ by linarith [ht.1]
  · fun_prop
  · fun_prop

/-- `R_B(t)` is continuous on `[0, 1]`. -/
theorem continuousOn_ratioB : ContinuousOn ratioB (Set.Icc (0 : ℝ) 1) := by
  have h : ratioB = ratioC 1 := funext fun t ↦ (ratioC_one t).symm
  rw [h]
  exact continuousOn_ratioC 1

/-- For every `q ∈ [0, 1]`, `β(q)` is attained at some `t ∈ [0, 1]`. -/
theorem exists_isMinOn_ratioC {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, IsMinOn (ratioC q) (Set.Icc (0 : ℝ) 1) t ∧
      ratioC q t = betaParam q := by
  obtain ⟨t, ht, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one) (continuousOn_ratioC q)
  refine ⟨t, ht, hmin, le_antisymm ?_ ?_⟩
  · refine le_csInf ((Set.nonempty_Icc.mpr zero_le_one).image _) ?_
    rintro _ ⟨s, hs, rfl⟩
    exact isMinOn_iff.mp hmin s hs
  · refine csInf_le ⟨0, ?_⟩ ⟨t, ht, rfl⟩
    rintro _ ⟨s, hs, rfl⟩
    unfold ratioC
    have hq2 : 0 ≤ 1 - q ^ 2 := by nlinarith [hq.1, hq.2]
    have hk : 0 ≤ grothendieckK s := grothendieckK_nonneg hs.1
    have hcoeff : 0 ≤ (1 - q ^ 2) + q ^ 2 * s ^ 2 := by positivity
    exact div_nonneg (by linarith [mul_nonneg hcoeff hk]) (by linarith [hs.1])

/-- `β` is attained at some `t ∈ [0, 1]`. -/
theorem exists_isMinOn_ratioB :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, IsMinOn ratioB (Set.Icc (0 : ℝ) 1) t ∧ ratioB t = betaConst := by
  obtain ⟨t, ht, hmin, hEq⟩ := exists_isMinOn_ratioC (q := 1) ⟨zero_le_one, le_rfl⟩
  rw [betaParam_one] at hEq
  refine ⟨t, ht, ?_, by simpa [ratioC_one] using hEq⟩
  intro s hs
  simpa [ratioC_one] using isMinOn_iff.mp hmin s hs

/-- `β(q) ≤ R_C(q, t)` for all `q, t ∈ [0, 1]`. -/
theorem betaParam_le_ratioC {q t : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : betaParam q ≤ ratioC q t := by
  obtain ⟨t₀, _, hmin, hEq⟩ := exists_isMinOn_ratioC hq
  rw [← hEq]
  exact isMinOn_iff.mp hmin t ht

/-- `β(q) ≤ 1` for all `q ∈ [0, 1]`. -/
theorem betaParam_le_one {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) : betaParam q ≤ 1 := by
  have h := betaParam_le_ratioC hq ⟨le_rfl, zero_le_one⟩
  simpa [ratioC, grothendieckK_zero] using h

/-- `β ≤ R_B(t)` for all `t ∈ [0, 1]`. -/
theorem betaConst_le_ratioB {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : betaConst ≤ ratioB t := by
  rw [← betaParam_one, ← ratioC_one]
  exact betaParam_le_ratioC ⟨zero_le_one, le_rfl⟩ ht

/-- `β ≤ 1`. -/
theorem betaConst_le_one : betaConst ≤ 1 := by
  rw [← betaParam_one]
  exact betaParam_le_one ⟨zero_le_one, le_rfl⟩

/-! ### Elementary global Taylor bounds for `sin` and `cos` on `[0, ∞)` -/

private theorem nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} (hf0 : 0 ≤ f 0)
    (hderiv : ∀ x, HasDerivAt f (f' x) x) (hpos : ∀ x, 0 ≤ x → 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Ici (0 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ ↦ (hderiv y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (hderiv y).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ by rw [(hderiv y).deriv]; exact hpos y (interior_subset hy))
  exact hf0.trans (hmono le_rfl hx hx)

private theorem sin_le_id_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x := by
  have h := nonneg_of_hasDerivAt_nonneg (f := fun t ↦ t - Real.sin t)
    (f' := fun t ↦ 1 - Real.cos t) (by simp)
    (fun t ↦ (hasDerivAt_id' t).sub (Real.hasDerivAt_sin t))
    (fun t _ ↦ by linarith [Real.cos_le_one t]) hx
  linarith

private theorem poly2_le_cos {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t ↦ Real.cos t - (1 - t ^ 2 / 2))
    (f' := fun t ↦ t - Real.sin t) (by simp)
    (fun t ↦ by
      have hd := (Real.hasDerivAt_cos t).sub
        ((hasDerivAt_const t (1 : ℝ)).sub (((hasDerivAt_pow 2 t).div_const 2)))
      convert hd using 1; norm_num; ring)
    (fun t ht ↦ by linarith [sin_le_id_nonneg ht]) hx
  linarith

private theorem poly3_le_sin {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t ↦ Real.sin t - (t - t ^ 3 / 6))
    (f' := fun t ↦ Real.cos t - (1 - t ^ 2 / 2)) (by simp)
    (fun t ↦ by
      have hd := (Real.hasDerivAt_sin t).sub
        ((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6))
      convert hd using 1; norm_num; ring)
    (fun t ht ↦ by linarith [poly2_le_cos ht]) hx
  linarith

private theorem cos_le_poly4 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t)
    (f' := fun t ↦ Real.sin t - (t - t ^ 3 / 6)) (by simp)
    (fun t ↦ by
      have hd := (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t)
      convert hd using 1; norm_num; ring)
    (fun t ht ↦ by linarith [poly3_le_sin ht]) hx
  linarith

private theorem sin_le_poly5 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t)
    (f' := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t) (by simp)
    (fun t ↦ by
      have hd := (((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120)).sub (Real.hasDerivAt_sin t)
      convert hd using 1; norm_num; ring)
    (fun t ht ↦ by linarith [cos_le_poly4 ht]) hx
  linarith

private theorem poly6_le_cos {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t ↦ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (f' := fun t ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t) (by simp)
    (fun t ↦ by
      have hd := (Real.hasDerivAt_cos t).sub
        ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720))
      convert hd using 1; norm_num; ring)
    (fun t ht ↦ by linarith [sin_le_poly5 ht]) hx
  linarith

private theorem poly7_le_sin {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t ↦ Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
    (f' := fun t ↦ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)) (by simp)
    (fun t ↦ by
      have hd := (Real.hasDerivAt_sin t).sub
        ((((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040))
      convert hd using 1; norm_num; ring)
    (fun t ht ↦ by linarith [poly6_le_cos ht]) hx
  linarith

private theorem cos_le_poly8 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - Real.cos t)
    (f' := fun t ↦ Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040)) (by simp)
    (fun t ↦ by
      have hd := (((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)).add
        ((hasDerivAt_pow 8 t).div_const 40320)).sub (Real.hasDerivAt_cos t)
      convert hd using 1; norm_num; ring)
    (fun t ht ↦ by linarith [poly7_le_sin ht]) hx
  linarith

private theorem sin_sq_ge_poly8 {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 - x ^ 4 / 3 + 2 / 45 * x ^ 6 - 1 / 315 * x ^ 8 ≤ Real.sin x ^ 2 := by
  have hcos := cos_le_poly8 (x := 2 * x) (by linarith)
  have hsq : Real.sin x ^ 2 = (1 - Real.cos (2 * x)) / 2 := by
    have := Real.cos_two_mul x
    have := Real.sin_sq_add_cos_sq x
    linarith
  rw [hsq]
  linarith

/-! ### Generic second-derivative convexity certificate for odd degree-9 polynomials -/

private def oddPoly (a0 a1 a3 a5 a7 a9 x : ℝ) : ℝ :=
  a0 + a1 * x + a3 * x ^ 3 + a5 * x ^ 5 + a7 * x ^ 7 + a9 * x ^ 9

private def oddPoly' (a1 a3 a5 a7 a9 x : ℝ) : ℝ :=
  a1 + 3 * a3 * x ^ 2 + 5 * a5 * x ^ 4 + 7 * a7 * x ^ 6 + 9 * a9 * x ^ 8

private def oddPoly'' (a3 a5 a7 a9 x : ℝ) : ℝ :=
  6 * a3 * x + 20 * a5 * x ^ 3 + 42 * a7 * x ^ 5 + 72 * a9 * x ^ 7

private theorem hasDerivAt_oddPoly (a0 a1 a3 a5 a7 a9 x : ℝ) :
    HasDerivAt (oddPoly a0 a1 a3 a5 a7 a9) (oddPoly' a1 a3 a5 a7 a9 x) x := by
  unfold oddPoly oddPoly'
  have hd := (((((hasDerivAt_const x a0).add ((hasDerivAt_id' x).const_mul a1)).add
    ((hasDerivAt_pow 3 x).const_mul a3)).add
    ((hasDerivAt_pow 5 x).const_mul a5)).add
    ((hasDerivAt_pow 7 x).const_mul a7)).add
    ((hasDerivAt_pow 9 x).const_mul a9)
  convert hd using 1; norm_num; ring

private theorem hasDerivAt_oddPoly' (a1 a3 a5 a7 a9 x : ℝ) :
    HasDerivAt (oddPoly' a1 a3 a5 a7 a9) (oddPoly'' a3 a5 a7 a9 x) x := by
  unfold oddPoly' oddPoly''
  have hd := ((((hasDerivAt_const x a1).add
    ((hasDerivAt_pow 2 x).const_mul (3 * a3))).add
    ((hasDerivAt_pow 4 x).const_mul (5 * a5))).add
    ((hasDerivAt_pow 6 x).const_mul (7 * a7))).add
    ((hasDerivAt_pow 8 x).const_mul (9 * a9))
  convert hd using 1; norm_num; ring

private theorem oddPoly_taylor2_le {a0 a1 a3 a5 a7 a9 a b x0 m x : ℝ}
    (hx0 : x0 ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b)
    (hm : ∀ t ∈ Set.Icc a b, m ≤ oddPoly'' a3 a5 a7 a9 t) :
    oddPoly a0 a1 a3 a5 a7 a9 x0 + oddPoly' a1 a3 a5 a7 a9 x0 * (x - x0) +
      (m / 2) * (x - x0) ^ 2 ≤ oddPoly a0 a1 a3 a5 a7 a9 x := by
  let g : ℝ → ℝ := fun t ↦ oddPoly a0 a1 a3 a5 a7 a9 t - oddPoly a0 a1 a3 a5 a7 a9 x0 -
    oddPoly' a1 a3 a5 a7 a9 x0 * (t - x0) - (m / 2) * (t - x0) ^ 2
  let g' : ℝ → ℝ := fun t ↦ oddPoly' a1 a3 a5 a7 a9 t - oddPoly' a1 a3 a5 a7 a9 x0 - m * (t - x0)
  have hdg : ∀ t, HasDerivAt g (g' t) t := fun t ↦ by
    unfold g g'
    have h1 := ((hasDerivAt_oddPoly a0 a1 a3 a5 a7 a9 t).sub
      (hasDerivAt_const t (oddPoly a0 a1 a3 a5 a7 a9 x0))).sub
      (((hasDerivAt_id' t).sub (hasDerivAt_const t x0)).const_mul (oddPoly' a1 a3 a5 a7 a9 x0))
    have h2 := (((hasDerivAt_id' t).sub (hasDerivAt_const t x0)).pow 2).const_mul (m / 2)
    convert h1.sub h2 using 1; norm_num; ring
  have hdg' : ∀ t, HasDerivAt g' (oddPoly'' a3 a5 a7 a9 t - m) t := fun t ↦ by
    unfold g'
    have h1 := (hasDerivAt_oddPoly' a1 a3 a5 a7 a9 t).sub
      (hasDerivAt_const t (oddPoly' a1 a3 a5 a7 a9 x0))
    have h2 := ((hasDerivAt_id' t).sub (hasDerivAt_const t x0)).const_mul m
    convert h1.sub h2 using 1; norm_num
  have hg'_mono : MonotoneOn g' (Set.Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun t _ ↦ (hdg' t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hdg' t).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hdg' t).deriv]
        linarith [hm t (interior_subset ht)])
  have hg'0 : g' x0 = 0 := by simp [g']
  have hg0 : g x0 = 0 := by simp [g]
  have hgx : 0 ≤ g x := by
    rcases le_total x0 x with hle | hle
    · have hmono : MonotoneOn g (Set.Icc x0 b) :=
        monotoneOn_of_deriv_nonneg (convex_Icc x0 b)
          (fun t _ ↦ (hdg t).continuousAt.continuousWithinAt)
          (fun t _ ↦ (hdg t).differentiableAt.differentiableWithinAt)
          (fun t ht ↦ by
            have ht' : t ∈ Set.Icc a b :=
              ⟨hx0.1.trans (interior_subset ht).1, (interior_subset ht).2⟩
            rw [(hdg t).deriv, ← hg'0]
            exact hg'_mono hx0 ht' (interior_subset ht).1)
      rw [← hg0]
      exact hmono ⟨le_rfl, hx0.2⟩ ⟨hle, hx.2⟩ hle
    · have hanti : AntitoneOn g (Set.Icc a x0) :=
        antitoneOn_of_deriv_nonpos (convex_Icc a x0)
          (fun t _ ↦ (hdg t).continuousAt.continuousWithinAt)
          (fun t _ ↦ (hdg t).differentiableAt.differentiableWithinAt)
          (fun t ht ↦ by
            have ht' : t ∈ Set.Icc a b :=
              ⟨(interior_subset ht).1, (interior_subset ht).2.trans hx0.2⟩
            rw [(hdg t).deriv, ← hg'0]
            exact hg'_mono ht' hx0 (interior_subset ht).2)
      rw [← hg0]
      exact hanti ⟨hx.1, hle⟩ ⟨hx0.1, le_rfl⟩ hle
  linarith [show g x = oddPoly a0 a1 a3 a5 a7 a9 x - oddPoly a0 a1 a3 a5 a7 a9 x0 -
    oddPoly' a1 a3 a5 a7 a9 x0 * (x - x0) - (m / 2) * (x - x0) ^ 2 from rfl]

private theorem oddPoly''_ge_box {a3 a5 a7 a9 a b t : ℝ}
    (ha3 : 0 ≤ a3) (ha5 : a5 ≤ 0) (ha7 : 0 ≤ a7) (ha9 : a9 ≤ 0)
    (ha0 : 0 ≤ a) (ht : t ∈ Set.Icc a b) :
    6 * a3 * a + 20 * a5 * b ^ 3 + 42 * a7 * a ^ 5 + 72 * a9 * b ^ 7 ≤
      oddPoly'' a3 a5 a7 a9 t := by
  unfold oddPoly''
  have ht0 : 0 ≤ t := ha0.trans ht.1
  have h1 : 6 * a3 * a ≤ 6 * a3 * t := by nlinarith [ht.1]
  have h3 : t ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ ht0 ht.2 3
  have h5 : a ^ 5 ≤ t ^ 5 := pow_le_pow_left₀ ha0 ht.1 5
  have h7 : t ^ 7 ≤ b ^ 7 := pow_le_pow_left₀ ht0 ht.2 7
  nlinarith

/-- Bridge from cleared-`π` odd-polynomial positivity on `[0, 1]` to `c < R_C(q, sin θ)`. -/
private theorem ratioC_sin_gt_of_oddPoly {q c θ : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi / 2)
    (hpoly : 0 < oddPoly ((3141592 / 1000000 : ℝ) * (1 - c))
      (2 * (1 - q ^ 2) - c * (3141593 / 1000000))
      (2 * q ^ 2 + c * (3141593 / 1000000) / 6)
      (-(2 / 3) * q ^ 2 - c * (3141593 / 1000000) / 120)
      (4 / 45 * q ^ 2) (-(2 / 315) * q ^ 2) θ) :
    c < ratioC q (Real.sin θ) := by
  have hplo : (3141592 / 1000000 : ℝ) < Real.pi := by
    have := Real.pi_gt_d6; norm_num at this ⊢; linarith
  have hphi : Real.pi < 3141593 / 1000000 := by
    have := Real.pi_lt_d6; norm_num at this ⊢; linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsin0 : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith)
  have harc : Real.arcsin (Real.sin θ) = θ := Real.arcsin_sin (by linarith) hθpi
  rw [ratioC_eq, grothendieckK_eq, harc, lt_div_iff₀ (by linarith)]
  have hmul : c * (1 + Real.sin θ) * Real.pi <
      (1 + ((1 - q ^ 2) + q ^ 2 * Real.sin θ ^ 2) * (2 / Real.pi * θ)) * Real.pi := by
    have hsimp : (1 + ((1 - q ^ 2) + q ^ 2 * Real.sin θ ^ 2) * (2 / Real.pi * θ)) * Real.pi =
        Real.pi + 2 * (1 - q ^ 2) * θ + 2 * q ^ 2 * θ * Real.sin θ ^ 2 := by
      field_simp; ring
    rw [hsimp]
    have hsin_hi := sin_le_poly5 hθ0
    have hsin2_lo := sin_sq_ge_poly8 hθ0
    have hq2 : 0 ≤ q ^ 2 := sq_nonneg q
    have h1 : (3141592 / 1000000 : ℝ) * (1 - c) ≤ Real.pi * (1 - c) := by nlinarith
    have h2 : c * Real.pi * Real.sin θ ≤
        c * (3141593 / 1000000) * (θ - θ ^ 3 / 6 + θ ^ 5 / 120) := by
      have hcpi : c * Real.pi ≤ c * (3141593 / 1000000) := by nlinarith
      have hnonneg : 0 ≤ c * (3141593 / 1000000) := by positivity
      calc c * Real.pi * Real.sin θ
          ≤ c * (3141593 / 1000000) * Real.sin θ := by nlinarith
        _ ≤ c * (3141593 / 1000000) * (θ - θ ^ 3 / 6 + θ ^ 5 / 120) :=
            mul_le_mul_of_nonneg_left hsin_hi hnonneg
    have h3 : 2 * q ^ 2 * θ * (θ ^ 2 - θ ^ 4 / 3 + 2 / 45 * θ ^ 6 - 1 / 315 * θ ^ 8) ≤
        2 * q ^ 2 * θ * Real.sin θ ^ 2 :=
      mul_le_mul_of_nonneg_left hsin2_lo (by positivity)
    have hpoly_eq : oddPoly ((3141592 / 1000000 : ℝ) * (1 - c))
        (2 * (1 - q ^ 2) - c * (3141593 / 1000000))
        (2 * q ^ 2 + c * (3141593 / 1000000) / 6)
        (-(2 / 3) * q ^ 2 - c * (3141593 / 1000000) / 120)
        (4 / 45 * q ^ 2) (-(2 / 315) * q ^ 2) θ =
        (3141592 / 1000000 : ℝ) * (1 - c) + 2 * (1 - q ^ 2) * θ +
          2 * q ^ 2 * θ * (θ ^ 2 - θ ^ 4 / 3 + 2 / 45 * θ ^ 6 - 1 / 315 * θ ^ 8) -
          c * (3141593 / 1000000) * (θ - θ ^ 3 / 6 + θ ^ 5 / 120) := by
      unfold oddPoly; ring
    rw [hpoly_eq] at hpoly
    linarith
  exact lt_of_mul_lt_mul_right hmul hpi.le

/-! ### Certified bounds `0.71677 < β < 0.71678` -/

/-- For every `t ∈ [0, 1]`, `0.71677 < R_B(t)`. -/
theorem ratioB_gt_71677 {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (71677 / 100000 : ℝ) < ratioB t := by
  set θ : ℝ := Real.arcsin t
  have hθ0 : 0 ≤ θ := Real.arcsin_nonneg.mpr ht.1
  have hθpi : θ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two t
  have hsin : Real.sin θ = t := Real.sin_arcsin (by linarith [ht.1]) ht.2
  rw [← hsin, ← ratioC_one]
  set c : ℝ := 71677 / 100000
  have hphi : Real.pi < 3141593 / 1000000 := by
    have := Real.pi_lt_d6; norm_num at this ⊢; linarith
  by_cases h1 : θ ≤ 38 / 100
  · rw [ratioC_eq, grothendieckK_eq, Real.arcsin_sin (by linarith) hθpi, lt_div_iff₀ (by
      linarith [Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith)])]
    have hsin_le : Real.sin θ ≤ θ := sin_le_id_nonneg hθ0
    have hterm : 0 ≤ ((1 - (1 : ℝ) ^ 2) + (1 : ℝ) ^ 2 * Real.sin θ ^ 2) * (2 / Real.pi * θ) := by
      have := Real.pi_pos; positivity
    norm_num [c] at h1 ⊢
    nlinarith
  · push Not at h1
    by_cases h2 : θ ≤ 1 / 2
    · refine ratioC_sin_gt_of_oddPoly (by norm_num [c]) (by norm_num [c]) hθ0 hθpi ?_
      refine lt_of_lt_of_le ?_ (oddPoly_taylor2_le (a := 38 / 100) (b := 1 / 2) (x0 := 44 / 100)
        (m := 37 / 10) ⟨by norm_num, by norm_num⟩ ⟨h1.le, h2⟩
        (fun s hs ↦ le_trans (by norm_num [c])
          (oddPoly''_ge_box (by norm_num [c]) (by norm_num [c]) (by norm_num) (by norm_num)
            (by norm_num) hs)))
      unfold oddPoly oddPoly'
      norm_num [c]
      nlinarith
    · push Not at h2
      by_cases h3 : θ ≤ 3 / 4
      · refine ratioC_sin_gt_of_oddPoly (by norm_num [c]) (by norm_num [c]) hθ0 hθpi ?_
        refine lt_of_lt_of_le ?_ (oddPoly_taylor2_le (a := 1 / 2) (b := 3 / 4)
          (x0 := 6175 / 10000) (m := 13 / 10) ⟨by norm_num, by norm_num⟩ ⟨h2.le, h3⟩
          (fun s hs ↦ le_trans (by norm_num [c])
            (oddPoly''_ge_box (by norm_num [c]) (by norm_num [c]) (by norm_num) (by norm_num)
              (by norm_num) hs)))
        unfold oddPoly oddPoly'
        norm_num [c]
        nlinarith [sq_nonneg ((θ - 6175 / 10000) + 1 / 3700)]
      · push Not at h3
        by_cases h4 : θ ≤ 88 / 100
        · refine ratioC_sin_gt_of_oddPoly (by norm_num [c]) (by norm_num [c]) hθ0 hθpi ?_
          refine lt_of_lt_of_le ?_ (oddPoly_taylor2_le (a := 3 / 4) (b := 88 / 100) (x0 := 3 / 4)
            (m := 2) ⟨le_rfl, by norm_num⟩ ⟨h3.le, h4⟩
            (fun s hs ↦ le_trans (by norm_num [c])
              (oddPoly''_ge_box (by norm_num [c]) (by norm_num [c]) (by norm_num) (by norm_num)
                (by norm_num) hs)))
          unfold oddPoly oddPoly'
          norm_num [c]
          nlinarith
        · push Not at h4
          by_cases h5 : θ ≤ 1
          · refine ratioC_sin_gt_of_oddPoly (by norm_num [c]) (by norm_num [c]) hθ0 hθpi ?_
            refine lt_of_lt_of_le ?_ (oddPoly_taylor2_le (a := 88 / 100) (b := 1) (x0 := 88 / 100)
              (m := 0) ⟨le_rfl, by norm_num⟩ ⟨h4.le, h5⟩
              (fun s hs ↦ le_trans (by norm_num [c])
                (oddPoly''_ge_box (by norm_num [c]) (by norm_num [c]) (by norm_num) (by norm_num)
                  (by norm_num) hs)))
            unfold oddPoly oddPoly'
            norm_num [c]
            nlinarith
          · push Not at h5
            have hsin1 : (8414 / 10000 : ℝ) ≤ Real.sin 1 := by
              have := poly7_le_sin (x := 1) zero_le_one
              norm_num at this; linarith
            have hsin_ge : Real.sin 1 ≤ Real.sin θ :=
              Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_gt_three]) hθpi h5.le
            have hsin_le : Real.sin θ ≤ 1 := Real.sin_le_one θ
            rw [ratioC_eq, grothendieckK_eq, Real.arcsin_sin (by linarith) hθpi,
              lt_div_iff₀ (by linarith)]
            have hpi := Real.pi_pos
            have h2pi : (2 / (3141593 / 1000000) : ℝ) < 2 / Real.pi :=
              div_lt_div_of_pos_left zero_lt_two hpi hphi
            have h2piθ : (2 / (3141593 / 1000000) : ℝ) < 2 / Real.pi * θ := by nlinarith
            have hsq : (8414 / 10000 : ℝ) ^ 2 ≤ Real.sin θ ^ 2 := by nlinarith
            norm_num [c] at h2piθ hsq hsin_le ⊢
            nlinarith

/-- Certified lower bound `0.71677 < β`. -/
theorem lt_betaConst : (0.71677 : ℝ) < betaConst := by
  obtain ⟨t, ht, _, hEq⟩ := exists_isMinOn_ratioB
  rw [← hEq]
  simpa only [show (0.71677 : ℝ) = 71677 / 100000 by norm_num] using ratioB_gt_71677 ht

/-- Certified upper bound `β < 0.71678`, witnessed at `t = sin(0.6175)`. -/
theorem betaConst_lt : betaConst < 0.71678 := by
  set θ : ℝ := 247 / 400
  have hplo : (3141592 / 1000000 : ℝ) < Real.pi := by
    have := Real.pi_gt_d6; norm_num at this ⊢; linarith
  have hsin_b := Real.sin_bound_ten (x := θ) (by rw [abs_of_pos (by positivity)]; norm_num [θ])
  rw [abs_of_pos (by positivity : (0 : ℝ) < θ), abs_le] at hsin_b
  have hs_lo : (578998 / 1000000 : ℝ) ≤ Real.sin θ := by norm_num [θ] at hsin_b ⊢; linarith
  have hs_hi : Real.sin θ ≤ 579000 / 1000000 := by norm_num [θ] at hsin_b ⊢; linarith
  have ht_mem : Real.sin θ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, Real.sin_le_one θ⟩
  refine (betaConst_le_ratioB ht_mem).trans_lt ?_
  rw [ratioB_eq, grothendieckK_eq]
  have harc : Real.arcsin (Real.sin θ) = θ :=
    Real.arcsin_sin (by norm_num [θ]; linarith) (by norm_num [θ]; linarith)
  rw [harc, div_lt_iff₀ (by linarith)]
  have h2pi : 2 / Real.pi < 2 / (3141592 / 1000000) :=
    div_lt_div_of_pos_left zero_lt_two (by norm_num) hplo
  have hsq : Real.sin θ ^ 2 ≤ (579000 / 1000000 : ℝ) ^ 2 := by nlinarith
  have hterm : Real.sin θ ^ 2 * (2 / Real.pi * θ) <
      (579000 / 1000000 : ℝ) ^ 2 * (2 / (3141592 / 1000000) * θ) := by
    have : 0 < θ := by norm_num [θ]
    nlinarith
  norm_num [θ] at hs_lo hterm ⊢
  linarith

/-! ### Certified bounds `0.8156 < β(0.6312)` and `β(0.6313) < 0.81565` -/

/-- For every `t ∈ [0, 1]`, `0.8156 < R_C(0.6312, t)`. -/
theorem ratioC_6312_gt_8156 {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (8156 / 10000 : ℝ) < ratioC (6312 / 10000) t := by
  set θ : ℝ := Real.arcsin t
  have hθ0 : 0 ≤ θ := Real.arcsin_nonneg.mpr ht.1
  have hθpi : θ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two t
  have hsin : Real.sin θ = t := Real.sin_arcsin (by linarith [ht.1]) ht.2
  rw [← hsin]
  set q : ℝ := 6312 / 10000
  set c : ℝ := 8156 / 10000
  have hphi : Real.pi < 3141593 / 1000000 := by
    have := Real.pi_lt_d6; norm_num at this ⊢; linarith
  by_cases h1 : θ ≤ 2 / 10
  · rw [ratioC_eq, grothendieckK_eq, Real.arcsin_sin (by linarith) hθpi, lt_div_iff₀ (by
      linarith [Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith)])]
    have hsin_le : Real.sin θ ≤ θ := sin_le_id_nonneg hθ0
    have hterm : 0 ≤ ((1 - q ^ 2) + q ^ 2 * Real.sin θ ^ 2) * (2 / Real.pi * θ) := by
      have := Real.pi_pos; have : 0 ≤ 1 - q ^ 2 := by norm_num [q]
      positivity
    norm_num [c] at h1 ⊢
    nlinarith
  · push Not at h1
    by_cases h2 : θ ≤ 1 / 2
    · refine ratioC_sin_gt_of_oddPoly (by norm_num [c]) (by norm_num [c]) hθ0 hθpi ?_
      refine lt_of_lt_of_le ?_ (oddPoly_taylor2_le (a := 2 / 10) (b := 1 / 2) (x0 := 35 / 100)
        (m := 7 / 10) ⟨by norm_num, by norm_num⟩ ⟨h1.le, h2⟩
        (fun s hs ↦ le_trans (by norm_num [q, c])
          (oddPoly''_ge_box (by norm_num [q, c]) (by norm_num [q, c]) (by norm_num [q])
            (by norm_num [q]) (by norm_num) hs)))
      unfold oddPoly oddPoly'
      norm_num [q, c]
      nlinarith
    · push Not at h2
      by_cases h3 : θ ≤ 8 / 10
      · refine ratioC_sin_gt_of_oddPoly (by norm_num [c]) (by norm_num [c]) hθ0 hθpi ?_
        refine lt_of_lt_of_le ?_ (oddPoly_taylor2_le (a := 1 / 2) (b := 8 / 10)
          (x0 := 6635 / 10000) (m := 7 / 10) ⟨by norm_num, by norm_num⟩ ⟨h2.le, h3⟩
          (fun s hs ↦ le_trans (by norm_num [q, c])
            (oddPoly''_ge_box (by norm_num [q, c]) (by norm_num [q, c]) (by norm_num [q])
              (by norm_num [q]) (by norm_num) hs)))
        unfold oddPoly oddPoly'
        norm_num [q, c]
        nlinarith [sq_nonneg ((θ - 6635 / 10000) - 1 / 1350)]
      · push Not at h3
        by_cases h4 : θ ≤ 1
        · refine ratioC_sin_gt_of_oddPoly (by norm_num [c]) (by norm_num [c]) hθ0 hθpi ?_
          refine lt_of_lt_of_le ?_ (oddPoly_taylor2_le (a := 8 / 10) (b := 1) (x0 := 9 / 10)
            (m := 4 / 10) ⟨by norm_num, by norm_num⟩ ⟨h3.le, h4⟩
            (fun s hs ↦ le_trans (by norm_num [q, c])
              (oddPoly''_ge_box (by norm_num [q, c]) (by norm_num [q, c]) (by norm_num [q])
                (by norm_num [q]) (by norm_num) hs)))
          unfold oddPoly oddPoly'
          norm_num [q, c]
          nlinarith
        · push Not at h4
          have hpi := Real.pi_pos
          have h2pi : (2 / (3141593 / 1000000) : ℝ) < 2 / Real.pi :=
            div_lt_div_of_pos_left zero_lt_two hpi hphi
          have harc : Real.arcsin (Real.sin θ) = θ := Real.arcsin_sin (by linarith) hθpi
          rw [ratioC_eq, grothendieckK_eq, harc, lt_div_iff₀ (by
            linarith [Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith)])]
          by_cases h5 : θ ≤ 115 / 100
          · have hsa : (8414 / 10000 : ℝ) ≤ Real.sin θ :=
              le_trans (by have := poly7_le_sin (x := 1) zero_le_one; norm_num at this; linarith)
                (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_gt_three]) hθpi h4.le)
            have hsb : Real.sin θ ≤ 9133 / 10000 :=
              (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_gt_three])
                (by linarith [Real.pi_gt_three]) h5).trans
                (by have := sin_le_poly5 (x := 115 / 100) (by norm_num); norm_num at this; linarith)
            have hsq : (8414 / 10000 : ℝ) ^ 2 ≤ Real.sin θ ^ 2 := by nlinarith
            have h2piθ : (2 / (3141593 / 1000000) : ℝ) < 2 / Real.pi * θ := by nlinarith
            norm_num [q, c] at h2piθ hsq hsb ⊢
            nlinarith
          · push Not at h5
            by_cases h6 : θ ≤ 135 / 100
            · have hsa : (9127 / 10000 : ℝ) ≤ Real.sin θ :=
                le_trans
                  (by
                    have := poly7_le_sin (x := 115 / 100) (by norm_num)
                    norm_num at this; linarith)
                  (Real.sin_le_sin_of_le_of_le_pi_div_two
                    (by linarith [Real.pi_gt_three]) hθpi h5.le)
              have hsb : Real.sin θ ≤ 9774 / 10000 :=
                (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_gt_three])
                  (by linarith [Real.pi_gt_three]) h6).trans
                  (by
                    have := sin_le_poly5 (x := 135 / 100) (by norm_num)
                    norm_num at this; linarith)
              have hsq : (9127 / 10000 : ℝ) ^ 2 ≤ Real.sin θ ^ 2 := by nlinarith
              have h2piθ : (2 / (3141593 / 1000000) : ℝ) * (115 / 100) < 2 / Real.pi * θ := by
                nlinarith
              norm_num [q, c] at h2piθ hsq hsb ⊢
              nlinarith
            · push Not at h6
              have hsa : (9756 / 10000 : ℝ) ≤ Real.sin θ :=
                le_trans
                  (by
                    have := poly7_le_sin (x := 135 / 100) (by norm_num)
                    norm_num at this; linarith)
                  (Real.sin_le_sin_of_le_of_le_pi_div_two
                    (by linarith [Real.pi_gt_three]) hθpi h6.le)
              have hsb : Real.sin θ ≤ 1 := Real.sin_le_one θ
              have hsq : (9756 / 10000 : ℝ) ^ 2 ≤ Real.sin θ ^ 2 := by nlinarith
              have h2piθ : (2 / (3141593 / 1000000) : ℝ) * (135 / 100) < 2 / Real.pi * θ := by
                nlinarith
              norm_num [q, c] at h2piθ hsq hsb ⊢
              nlinarith

/-- Certified lower bound `0.8156 < β(0.6312)`. -/
theorem lt_betaParam_6312 : (8156 / 10000 : ℝ) < betaParam (6312 / 10000) := by
  obtain ⟨t, ht, _, hEq⟩ := exists_isMinOn_ratioC (q := 6312 / 10000) ⟨by norm_num, by norm_num⟩
  rw [← hEq]
  exact ratioC_6312_gt_8156 ht

/-- Certified upper bound `β(0.6313) < 0.81565`, witnessed at `t = sin(0.6635)`. -/
theorem betaParam_6313_lt : betaParam (6313 / 10000) < 81565 / 100000 := by
  set θ : ℝ := 1327 / 2000
  set q : ℝ := 6313 / 10000
  have hplo : (3141592 / 1000000 : ℝ) < Real.pi := by
    have := Real.pi_gt_d6; norm_num at this ⊢; linarith
  have hsin_b := Real.sin_bound_ten (x := θ) (by rw [abs_of_pos (by positivity)]; norm_num [θ])
  rw [abs_of_pos (by positivity : (0 : ℝ) < θ), abs_le] at hsin_b
  have hs_lo : (615870 / 1000000 : ℝ) ≤ Real.sin θ := by norm_num [θ] at hsin_b ⊢; linarith
  have hs_hi : Real.sin θ ≤ 615885 / 1000000 := by norm_num [θ] at hsin_b ⊢; linarith
  have ht_mem : Real.sin θ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, Real.sin_le_one θ⟩
  refine (betaParam_le_ratioC ⟨by norm_num [q], by norm_num [q]⟩ ht_mem).trans_lt ?_
  rw [ratioC_eq, grothendieckK_eq]
  have harc : Real.arcsin (Real.sin θ) = θ :=
    Real.arcsin_sin (by norm_num [θ]; linarith) (by norm_num [θ]; linarith)
  rw [harc, div_lt_iff₀ (by linarith)]
  have h2pi : 2 / Real.pi < 2 / (3141592 / 1000000) :=
    div_lt_div_of_pos_left zero_lt_two (by norm_num) hplo
  have hsq : Real.sin θ ^ 2 ≤ (615885 / 1000000 : ℝ) ^ 2 := by nlinarith
  have hterm : ((1 - q ^ 2) + q ^ 2 * Real.sin θ ^ 2) * (2 / Real.pi * θ) <
      ((1 - q ^ 2) + q ^ 2 * (615885 / 1000000 : ℝ) ^ 2) * (2 / (3141592 / 1000000) * θ) := by
    have hθp : 0 < θ := by norm_num [θ]
    have hq1 : 0 ≤ 1 - q ^ 2 := by norm_num [q]
    have hq2 : 0 ≤ q ^ 2 := sq_nonneg q
    nlinarith
  norm_num [q, θ] at hs_lo hterm ⊢
  linarith

end Papers.arxiv_2601_13106
