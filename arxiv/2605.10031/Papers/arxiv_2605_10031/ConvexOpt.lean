module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amey Bhangale, Yezhou Zhang, "A
   4.509-Approximation Algorithm for Generalized Min Sum Set Cover", arXiv:2605.10031,
   https://arxiv.org/abs/2605.10031. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Extreme-Point Reduction and Single-Point Maximizer Analysis (Fact 2.4, Claim 2.5, Lemma 2.6)

This module formalizes **Fact 2.4** (`\label{fact:compact}`, Bansal–Batra–Farhadi–Tetali 2021,
Fact 8), **Claim 2.5**, and **Lemma 2.6**
from Amey Bhangale and Yezhou Zhang, *"A 4.509-Approximation Algorithm for Generalized Min Sum Set
Cover"* (`arXiv:2605.10031`).

## Main definitions

- `tailInt`: the rescaled exponential tail integral `(1 / β) e^{-u/β} ∫_{Ioi u} P(y) e^{y/β} dy`.
- `psiFn`: the antitone sensitivity kernel `Ψ(u) = P(u) + tailInt P β u`.
- `gammaTail`, `optNum`, `optDen`: the continuous relaxation of the optimization ratio `mathcal F`
  for a finite support after `t*`.

## Main results

- `fact_compact`: **Fact 2.4**, showing that a convex-over-affine ratio
  on a compact convex set attains its maximum at an extreme point.
- `claim_max_point`: **Claim 2.5**, proving via a differentiability-free
  Fubini increment identity that collapsing the largest support point `b_m` down to `b_{m-1}` never
  decreases `f(b_m) / g(b_m)` for any antitone `P` with `0 ≤ P ≤ 1` (covering both smooth convex
  curves and the piecewise multi-jump curve `Φ` of Section 2.3).
- `lemma_max_point`: **Lemma 2.6**, showing that for every finite
  discrete distribution `a` with `∑ a_t = 1` and threshold `t*`,
  `(⌊t*⌋ + ∑_{t > ⌊t*⌋} P(γ_t)) / (∑_t t a_t) ≤ e^{1/β} + (1/β) ∫_{Ioi 1} P(y) e^{y/β} dy`.
-/

public section

namespace Papers.arxiv_2605_10031

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal

/-! ### Fact 2.4 (`\label{fact:compact}`, Bansal–Batra–Farhadi–Tetali 2021 Fact 8) -/

/-- **Fact 2.4 (`\label{fact:compact}`, BansalBFT21 Fact 8)**: if `f` is convex and continuous and
`g` is affine, continuous, and strictly positive on a nonempty compact convex set `H` in a real
normed space, then `f / g` attains its maximum over `H` at an extreme point of `H`. -/
theorem fact_compact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Set E} (hH_comp : IsCompact H) (hH_ne : H.Nonempty)
    {f : E → ℝ} (hf_conv : ConvexOn ℝ H f) (hf_cont : ContinuousOn f H)
    {g : E → ℝ} (hg_aff : ∀ x ∈ H, ∀ y ∈ H, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      g (a • x + b • y) = a * g x + b * g y)
    (hg_cont : ContinuousOn g H) (hg_pos : ∀ x ∈ H, 0 < g x) :
    ∃ x ∈ H.extremePoints ℝ, ∀ y ∈ H, f y / g y ≤ f x / g x := by
  have hdiv_cont : ContinuousOn (fun x ↦ f x / g x) H :=
    hf_cont.div hg_cont fun x hx ↦ ne_of_gt (hg_pos x hx)
  obtain ⟨x₀, hx₀H, hx₀_max⟩ := hH_comp.exists_isMaxOn hH_ne hdiv_cont
  set M := f x₀ / g x₀
  let Kstar : Set E := {x ∈ H | f x / g x = M}
  have hKs_sub : Kstar ⊆ H := fun _ hx ↦ hx.1
  have hKs_ne : Kstar.Nonempty := ⟨x₀, hx₀H, rfl⟩
  have hKs_comp : IsCompact Kstar := by
    have hclosed : IsClosed Kstar := by
      have hpre : Kstar = H ∩ (fun x ↦ f x / g x) ⁻¹' {M} := rfl
      rw [hpre]
      exact hdiv_cont.preimage_isClosed_of_isClosed hH_comp.isClosed isClosed_singleton
    exact hH_comp.of_isClosed_subset hclosed hKs_sub
  have hKs_ext : IsExtreme ℝ H Kstar := by
    refine ⟨hKs_sub, fun x hxH y hyH z hzK hseg ↦ ?_⟩
    rw [openSegment_eq_image'] at hseg
    obtain ⟨t, ⟨ht0, ht1⟩, htz⟩ := hseg
    dsimp only at htz
    have hz_eq : (1 - t) • x + t • y = z := by
      rw [← htz, sub_smul, one_smul, smul_sub]
      abel
    have ha : 0 < 1 - t := sub_pos.mpr ht1
    have hfx : f x ≤ M * g x := (div_le_iff₀ (hg_pos x hxH)).mp (hx₀_max hxH)
    have hfy : f y ≤ M * g y := (div_le_iff₀ (hg_pos y hyH)).mp (hx₀_max hyH)
    have hfz : f z = M * g z := (div_eq_iff (ne_of_gt (hg_pos z hzK.1))).mp hzK.2
    have hconv := hf_conv.2 hxH hyH (le_of_lt ha) (le_of_lt ht0) (by ring)
    have hgz := hg_aff x hxH y hyH (1 - t) t (le_of_lt ha) (le_of_lt ht0) (by ring)
    rw [hz_eq] at hconv hgz
    simp only [smul_eq_mul] at hconv
    have hfz' : f z = M * ((1 - t) * g x + t * g y) := by rw [hfz, hgz]
    have h1_nn : 0 ≤ (1 - t) * (M * g x - f x) := mul_nonneg (le_of_lt ha) (by linarith)
    have h2_nn : 0 ≤ t * (M * g y - f y) := mul_nonneg (le_of_lt ht0) (by linarith)
    have hsum_le : (1 - t) * (M * g x - f x) + t * (M * g y - f y) ≤ 0 := by linarith
    have h1_zero : (1 - t) * (M * g x - f x) = 0 := by linarith
    have hx_eq : f x = M * g x := by
      rcases mul_eq_zero.mp h1_zero with h0 | h0
      · linarith
      · linarith
    exact ⟨hxH, (div_eq_iff (ne_of_gt (hg_pos x hxH))).mpr hx_eq⟩
  obtain ⟨x, hx_ext⟩ := hKs_comp.extremePoints_nonempty hKs_ne
  rw [hKs_ext.extremePoints_eq] at hx_ext
  refine ⟨x, hx_ext.2, fun y hyH ↦ ?_⟩
  rw [hx_ext.1.2]
  exact hx₀_max hyH

/-! ### Continuous Tail Optimization Setup and Fubini Increment Identity -/

/-- Rescaled exponential tail integral `(1 / β) e^{-u/β} ∫_{Ioi u} P(y) e^{y/β} dy`. -/
@[expose]
noncomputable def tailInt (P : ℝ → ℝ) (β u : ℝ) : ℝ :=
  (1 / β) * Real.exp (-u / β) * ∫ y in Set.Ioi u, P y * Real.exp (y / β)

/-- The antitone sensitivity kernel `Ψ(u) = P(u) + tailInt P β u`. -/
@[expose]
noncomputable def psiFn (P : ℝ → ℝ) (β u : ℝ) : ℝ :=
  P u + tailInt P β u

/-- Piecewise logarithmic accumulation function `A(x)` for support points `b_0 ≤ … ≤ b_{k-1}`
at or above `1` with weights `a_i ≥ 0` and mass `D` before `1`. -/
@[expose]
noncomputable def gammaTail (D β : ℝ) {k : ℕ} (b a : Fin k → ℝ) (x : ℝ) : ℝ :=
  1 + D * β * Real.log x + ∑ i : Fin k, β * a i * max 0 (Real.log (x / b i))

/-- Continuous relaxation numerator `1 + ∫_{Ioi 1} P(A(x)) dx` (normalized by `t*`). -/
@[expose]
noncomputable def optNum (P : ℝ → ℝ) (D β : ℝ) {k : ℕ} (b a : Fin k → ℝ) : ℝ :=
  1 + ∫ x in Set.Ioi (1 : ℝ), P (gammaTail D β b a x)

/-- Continuous relaxation denominator `D e^{-1/(Dβ)} + ∑ a_i b_i` (normalized by `t*`). -/
@[expose]
noncomputable def optDen (D β : ℝ) {k : ℕ} (b a : Fin k → ℝ) : ℝ :=
  D * Real.exp (-1 / (D * β)) + ∑ i : Fin k, a i * b i

/-- Extend an antitone function on `[1, ∞)` to a globally antitone (hence Borel measurable)
function on `ℝ` without changing values on `[1, ∞)`. -/
private noncomputable def antitoneExt (P : ℝ → ℝ) (y : ℝ) : ℝ :=
  if 1 ≤ y then P y else P 1

private lemma antitoneExt_eq {P : ℝ → ℝ} {y : ℝ} (hy : 1 ≤ y) : antitoneExt P y = P y := by
  simp [antitoneExt, hy]

private lemma antitoneExt_antitone {P : ℝ → ℝ} (hP : AntitoneOn P (Set.Ici 1)) :
    Antitone (antitoneExt P) := by
  intro x y hxy
  simp only [antitoneExt]
  split_ifs with hy hx hx
  · exact hP hx hy hxy
  · exact hP (le_refl 1) hy hy
  · exfalso; linarith
  · exact le_rfl

private lemma antitoneExt_measurable {P : ℝ → ℝ} (hP : AntitoneOn P (Set.Ici 1)) :
    Measurable (antitoneExt P) :=
  (antitoneExt_antitone hP).measurable

private lemma shift_Ioi_data (u : ℝ) :
    (fun w : ℝ ↦ u + w) '' Set.Ioi (0 : ℝ) = Set.Ioi u ∧
    (∀ w ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun t : ℝ ↦ u + t) 1 (Set.Ioi 0) w) ∧
    InjOn (fun w : ℝ ↦ u + w) (Set.Ioi 0) := by
  refine ⟨?_, ?_, fun w₁ _ w₂ _ h ↦ by linarith⟩
  · ext y; simp only [Set.mem_image, Set.mem_Ioi]
    exact ⟨fun ⟨w, hw, hwy⟩ ↦ by linarith, fun hy ↦ ⟨y - u, by linarith, by ring⟩⟩
  · intro w _
    have hd : HasDerivAt (fun t : ℝ ↦ u + t) 1 w := by
      convert (hasDerivAt_id w).const_add u using 1
      rfl
    exact hd.hasDerivWithinAt

private lemma tailInt_eq_shift {P : ℝ → ℝ} {β u : ℝ} (hβ : 0 < β) :
    tailInt P β u = (1 / β) * ∫ w in Set.Ioi (0 : ℝ), P (u + w) * Real.exp (w / β) := by
  unfold tailInt
  obtain ⟨hImg, hDeriv, hInj⟩ := shift_Ioi_data u
  have hJac : ∫ y in Set.Ioi u, P y * Real.exp (y / β) =
      ∫ w in Set.Ioi (0 : ℝ), P (u + w) * Real.exp ((u + w) / β) := by
    rw [← hImg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      hDeriv hInj]
    refine setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ by simp
  rw [hJac, mul_assoc, ← MeasureTheory.integral_const_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_
  have hexp : Real.exp (-u / β) * Real.exp ((u + w) / β) = Real.exp (w / β) := by
    rw [← Real.exp_add]; congr 1; field_simp [ne_of_gt hβ]; ring
  calc Real.exp (-u / β) * (P (u + w) * Real.exp ((u + w) / β))
      = P (u + w) * (Real.exp (-u / β) * Real.exp ((u + w) / β)) := by ring
    _ = P (u + w) * Real.exp (w / β) := by rw [hexp]

private lemma integrableOn_shift_Ioi {P : ℝ → ℝ} {β u : ℝ} (hβ : 0 < β) (hu : 1 ≤ u)
    (hP_int : IntegrableOn (fun y ↦ P y * Real.exp (y / β)) (Set.Ioi 1)) :
    IntegrableOn (fun w ↦ P (u + w) * Real.exp (w / β)) (Set.Ioi 0) := by
  obtain ⟨hImg, hDeriv, hInj⟩ := shift_Ioi_data u
  have hint_u : IntegrableOn (fun y ↦ P y * Real.exp (y / β)) (Set.Ioi u) :=
    hP_int.mono_set fun y hy ↦ lt_of_le_of_lt hu hy
  rw [← hImg, MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    hDeriv hInj] at hint_u
  have hint_shift : IntegrableOn (fun w ↦ P (u + w) * Real.exp ((u + w) / β)) (Set.Ioi 0) :=
    IntegrableOn.congr_fun hint_u (fun w _ ↦ by simp) measurableSet_Ioi
  refine IntegrableOn.congr_fun (hint_shift.const_mul (Real.exp (-u / β))) (fun w _ ↦ ?_)
    measurableSet_Ioi
  have hexp : Real.exp (-u / β) * Real.exp ((u + w) / β) = Real.exp (w / β) := by
    rw [← Real.exp_add]; congr 1; field_simp [ne_of_gt hβ]; ring
  calc Real.exp (-u / β) * (P (u + w) * Real.exp ((u + w) / β))
      = P (u + w) * (Real.exp (-u / β) * Real.exp ((u + w) / β)) := by ring
    _ = P (u + w) * Real.exp (w / β) := by rw [hexp]

private lemma tailInt_nonneg {P : ℝ → ℝ} {β u : ℝ} (hβ : 0 < β) (hu : 1 ≤ u)
    (hP_nn : ∀ y ≥ 1, 0 ≤ P y) : 0 ≤ tailInt P β u := by
  unfold tailInt
  refine mul_nonneg (by positivity) ?_
  exact setIntegral_nonneg measurableSet_Ioi fun y hy ↦
    mul_nonneg (hP_nn y (le_of_lt (lt_of_le_of_lt hu hy))) (le_of_lt (Real.exp_pos _))

private lemma tailInt_antitoneOn {P : ℝ → ℝ} {β : ℝ} (hβ : 0 < β)
    (hP_anti : AntitoneOn P (Set.Ici 1))
    (hP_int : IntegrableOn (fun y ↦ P y * Real.exp (y / β)) (Set.Ioi 1)) :
    AntitoneOn (tailInt P β) (Set.Ici 1) := by
  intro u₁ hu₁ u₂ hu₂ hle
  rw [tailInt_eq_shift hβ, tailInt_eq_shift hβ]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine setIntegral_mono_on (integrableOn_shift_Ioi hβ hu₂ hP_int)
    (integrableOn_shift_Ioi hβ hu₁ hP_int) measurableSet_Ioi fun w hw ↦ ?_
  have hw0 : 0 < w := hw
  have h1 : 1 ≤ u₁ + w := by linarith [show (1 : ℝ) ≤ u₁ from hu₁]
  have h2 : 1 ≤ u₂ + w := by linarith [show (1 : ℝ) ≤ u₂ from hu₂]
  exact mul_le_mul_of_nonneg_right (hP_anti h1 h2 (by linarith)) (le_of_lt (Real.exp_pos _))

/-- `Ψ(u) = P(u) + tailInt P β u` is antitone on `[1, ∞)` for any antitone `P` with
`P(y) e^{y/β}` integrable on `(1, ∞)`. -/
theorem psiFn_antitoneOn {P : ℝ → ℝ} {β : ℝ} (hβ : 0 < β)
    (hP_anti : AntitoneOn P (Set.Ici 1))
    (hP_int : IntegrableOn (fun y ↦ P y * Real.exp (y / β)) (Set.Ioi 1)) :
    AntitoneOn (psiFn P β) (Set.Ici 1) :=
  fun _ hu₁ _ hu₂ hle ↦
    add_le_add (hP_anti hu₁ hu₂ hle) (tailInt_antitoneOn hβ hP_anti hP_int hu₁ hu₂ hle)

private lemma logExpMap_data {β b u : ℝ} (hβ : 0 < β) (hb : 0 < b) :
    let φ : ℝ → ℝ := fun y ↦ b * Real.exp ((y - u) / β)
    φ '' Set.Ioi u = Set.Ioi b ∧
    (∀ y ∈ Set.Ioi u, HasDerivWithinAt φ (b / β * Real.exp ((y - u) / β)) (Set.Ioi u) y) ∧
    InjOn φ (Set.Ioi u) ∧
    (∀ y ∈ Set.Ioi u, ∀ P : ℝ → ℝ,
      |b / β * Real.exp ((y - u) / β)| • P (u + β * Real.log (φ y / b)) =
        (b * (1 / β) * Real.exp (-u / β)) * (P y * Real.exp (y / β))) := by
  intro φ
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext x; simp only [Set.mem_image, Set.mem_Ioi, φ]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have h1 : 1 < Real.exp ((y - u) / β) := Real.one_lt_exp_iff.mpr (div_pos (sub_pos.mpr hy) hβ)
      nlinarith
    · intro hx
      refine ⟨u + β * Real.log (x / b), ?_, ?_⟩
      · linarith [mul_pos hβ (Real.log_pos ((one_lt_div hb).mpr hx))]
      · have hsub : (u + β * Real.log (x / b) - u) / β = Real.log (x / b) := by
          field_simp [ne_of_gt hβ]; ring
        rw [hsub, Real.exp_log (div_pos (lt_trans hb hx) hb), mul_div_cancel₀ x (ne_of_gt hb)]
  · intro y _
    have hd1 : HasDerivAt (fun t ↦ (t - u) / β) (1 / β) y := by
      simpa using ((hasDerivAt_id y).sub_const u).div_const β
    convert (hd1.exp.const_mul b).hasDerivWithinAt using 1
    ring
  · intro y₁ _ y₂ _ h
    dsimp [φ] at h
    have hdiv := Real.exp_injective (mul_left_cancel₀ (ne_of_gt hb) h)
    have := mul_right_cancel₀ (inv_ne_zero (ne_of_gt hβ)) (by simpa [div_eq_mul_inv] using hdiv)
    linarith
  · intro y _ P
    have hpos : 0 < b / β * Real.exp ((y - u) / β) := by positivity
    rw [smul_eq_mul, abs_of_pos hpos]
    have harg : u + β * Real.log (φ y / b) = y := by
      dsimp [φ]
      rw [mul_div_cancel_left₀ _ (ne_of_gt hb), Real.log_exp, mul_div_cancel₀ _ (ne_of_gt hβ)]
      ring
    rw [harg]
    have hexp : Real.exp ((y - u) / β) = Real.exp (-u / β) * Real.exp (y / β) := by
      rw [← Real.exp_add]; congr 1; field_simp [ne_of_gt hβ]; ring
    rw [hexp]; ring

/-- Change of variables `x = b exp((y - u) / β)` on `(b, ∞)`:
`∫_{Ioi b} P(u + β ln(x / b)) dx = b * tailInt P β u`. -/
private lemma integral_Ioi_comp_log_eq_mul_tailInt {P : ℝ → ℝ} {β b u : ℝ}
    (hβ : 0 < β) (hb : 0 < b) :
    ∫ x in Set.Ioi b, P (u + β * Real.log (x / b)) = b * tailInt P β u := by
  obtain ⟨hImg, hDeriv, hInj, hRew⟩ := logExpMap_data (u := u) hβ hb
  rw [← hImg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    hDeriv hInj,
    setIntegral_congr_fun measurableSet_Ioi (fun y hy ↦ hRew y hy P),
    MeasureTheory.integral_const_mul]
  unfold tailInt; ring

private lemma integrableOn_Ioi_comp_log {P : ℝ → ℝ} {β b u : ℝ}
    (hβ : 0 < β) (hb : 0 < b) (hu : 1 ≤ u)
    (hP_int : IntegrableOn (fun y ↦ P y * Real.exp (y / β)) (Set.Ioi 1)) :
    IntegrableOn (fun x ↦ P (u + β * Real.log (x / b))) (Set.Ioi b) := by
  obtain ⟨hImg, hDeriv, hInj, hRew⟩ := logExpMap_data (u := u) hβ hb
  rw [← hImg, MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    hDeriv hInj]
  have hint_u : IntegrableOn (fun y ↦ P y * Real.exp (y / β)) (Set.Ioi u) :=
    hP_int.mono_set fun y hy ↦ lt_of_le_of_lt hu hy
  exact IntegrableOn.congr_fun (hint_u.const_mul (b * (1 / β) * Real.exp (-u / β)))
    (fun y hy ↦ (hRew y hy P).symm) measurableSet_Ioi

/-- Differentiability-free Fubini increment identity for `f(b)`:
for `A(x) = u₁ + s β ln(x / b₁)` with `0 < s ≤ 1`, `1 ≤ b₁ ≤ b₂`, `1 ≤ u₁`,
`∫_{b₁}^{b₂} P(A(x)) dx + b₂ tailInt(A(b₂)) - b₁ tailInt(A(b₁))` equals
`(1 - s) ∫_{b₁}^{b₂} Ψ(A(x)) dx`. -/
private lemma tail_increment_identity {P : ℝ → ℝ} {β s b₁ b₂ u₁ : ℝ}
    (hβ : 0 < β) (hs0 : 0 < s) (hs1 : s ≤ 1) (hb₁ : 1 ≤ b₁) (hb : b₁ ≤ b₂) (hu₁ : 1 ≤ u₁)
    (hP_anti : AntitoneOn P (Set.Ici 1)) (hP_nn : ∀ y ≥ 1, 0 ≤ P y) (hP_le1 : ∀ y ≥ 1, P y ≤ 1)
    (hP_int : IntegrableOn (fun y ↦ P y * Real.exp (y / β)) (Set.Ioi 1)) :
    let A : ℝ → ℝ := fun x ↦ u₁ + s * β * Real.log (x / b₁)
    (∫ x in Set.Ioc b₁ b₂, P (A x)) + b₂ * tailInt P β (A b₂) - b₁ * tailInt P β (A b₁) =
      (1 - s) * ∫ x in Set.Ioc b₁ b₂, psiFn P β (A x) := by
  intro A
  have hb₁_pos : 0 < b₁ := by linarith
  have hb₂_pos : 0 < b₂ := by linarith
  have hA_mono : ∀ ⦃x y : ℝ⦄, b₁ ≤ x → x ≤ y → A x ≤ A y := by
    intro x y hx hxy
    dsimp [A]
    have hlog : Real.log (x / b₁) ≤ Real.log (y / b₁) :=
      Real.log_le_log (div_pos (lt_of_lt_of_le hb₁_pos hx) hb₁_pos)
        (div_le_div_of_nonneg_right hxy (le_of_lt hb₁_pos))
    nlinarith [mul_pos hs0 hβ]
  have hA_strictMono : ∀ ⦃x y : ℝ⦄, 0 < x → x < y → A x < A y := by
    intro x y hx hxy
    dsimp [A]
    have hlog : Real.log (x / b₁) < Real.log (y / b₁) :=
      Real.log_lt_log (div_pos hx hb₁_pos) (div_lt_div_of_pos_right hxy hb₁_pos)
    nlinarith [mul_pos hs0 hβ]
  have hAb₁ : A b₁ = u₁ := by simp [A, div_self (ne_of_gt hb₁_pos)]
  have hA_ge1 : ∀ x ∈ Set.Icc b₁ b₂, 1 ≤ A x := fun x hx ↦
    le_trans hu₁ (by rw [← hAb₁]; exact hA_mono (le_refl b₁) hx.1)
  have hA_ge1_Ioc : ∀ x ∈ Set.Ioc b₁ b₂, 1 ≤ A x := fun x hx ↦ hA_ge1 x ⟨le_of_lt hx.1, hx.2⟩
  -- Define `U(x) = x exp(-A(x) / β)` with derivative `U'(x) = (1 - s) exp(-A(x) / β)`.
  let U : ℝ → ℝ := fun x ↦ x * Real.exp (-A x / β)
  have hU_deriv : ∀ x : ℝ, 0 < x → HasDerivAt U ((1 - s) * Real.exp (-A x / β)) x := by
    intro x hx
    have hAd : HasDerivAt A (s * β / x) x := by
      have hdlog : HasDerivAt (fun t ↦ Real.log (t / b₁)) (1 / x) x := by
        have hd1 : HasDerivAt (fun t ↦ t / b₁) (1 / b₁) x := by
          simpa using (hasDerivAt_id x).div_const b₁
        convert hd1.log (ne_of_gt (div_pos hx hb₁_pos)) using 1
        field_simp [ne_of_gt hb₁_pos, ne_of_gt hx]
      convert (hdlog.const_mul (s * β)).const_add u₁ using 1
      ring
    have hexp_d : HasDerivAt (fun t ↦ Real.exp (-A t / β))
        (Real.exp (-A x / β) * (-s / x)) x := by
      have harg : HasDerivAt (fun t ↦ -A t / β) (-s / x) x := by
        convert (hAd.neg.div_const β) using 1
        field_simp [ne_of_gt hβ, ne_of_gt hx]
      exact harg.exp
    convert (hasDerivAt_id x).fun_mul hexp_d using 1
    · ext t; simp [U]
    · dsimp only [id_eq]; field_simp [ne_of_gt hx]; ring
  have hcont_exp : ∀ c ∈ Set.Icc b₁ b₂,
      ContinuousOn (fun x ↦ (1 - s) * Real.exp (-A x / β)) (Set.Icc b₁ c) := by
    intro c _
    refine ContinuousOn.mul continuousOn_const (Real.continuous_exp.comp_continuousOn ?_)
    refine ContinuousOn.div_const (ContinuousOn.neg ?_) β
    refine ContinuousOn.add continuousOn_const (ContinuousOn.mul continuousOn_const ?_)
    refine ContinuousOn.log (continuousOn_id.div_const b₁) fun x hx ↦
      ne_of_gt (div_pos (lt_of_lt_of_le hb₁_pos hx.1) hb₁_pos)
  have hU_ftc : ∀ c ∈ Set.Icc b₁ b₂,
      ∫ x in Set.Ioc b₁ c, (1 - s) * Real.exp (-A x / β) = U c - U b₁ := by
    intro c hc
    have hcont : ContinuousOn (fun x ↦ (1 - s) * Real.exp (-A x / β)) (Set.uIcc b₁ c) := by
      rw [Set.uIcc_of_le hc.1]; exact hcont_exp c hc
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := b₁) (b := c)
      (fun x hx ↦ hU_deriv x (lt_of_lt_of_le hb₁_pos ((Set.uIcc_of_le hc.1 ▸ hx).1)))
      hcont.intervalIntegrable
    rwa [intervalIntegral.integral_of_le hc.1] at hftc
  -- Integral of `P ∘ A` and `tailInt ∘ A` on `Ioc b₁ b₂`.
  have hP_A_int : IntegrableOn (fun x ↦ P (A x)) (Set.Ioc b₁ b₂) := by
    have hanti : AntitoneOn (fun x ↦ P (A x)) (Set.Ioc b₁ b₂) :=
      fun x hx y hy hxy ↦ hP_anti (hA_ge1_Ioc x hx) (hA_ge1_Ioc y hy)
        (hA_mono (le_of_lt hx.1) hxy)
    refine IntegrableOn.of_bound measure_Ioc_lt_top
      (aemeasurable_restrict_of_antitoneOn measurableSet_Ioc hanti).aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hP_nn _ (hA_ge1_Ioc x hx))]
    exact hP_le1 _ (hA_ge1_Ioc x hx)
  have htI_A_int : IntegrableOn (fun x ↦ tailInt P β (A x)) (Set.Ioc b₁ b₂) := by
    have hanti : AntitoneOn (fun x ↦ tailInt P β (A x)) (Set.Ioc b₁ b₂) :=
      fun x hx y hy hxy ↦ tailInt_antitoneOn hβ hP_anti hP_int
        (hA_ge1_Ioc x hx) (hA_ge1_Ioc y hy) (hA_mono (le_of_lt hx.1) hxy)
    refine IntegrableOn.of_bound measure_Ioc_lt_top
      (aemeasurable_restrict_of_antitoneOn measurableSet_Ioc hanti).aestronglyMeasurable
      (tailInt P β u₁) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (tailInt_nonneg hβ (hA_ge1_Ioc x hx) hP_nn)]
    exact tailInt_antitoneOn hβ hP_anti hP_int hu₁ (hA_ge1_Ioc x hx)
      (by rw [← hAb₁]; exact hA_mono (le_refl b₁) (le_of_lt hx.1))
  -- Split `∫ (1 - s) * psiFn (A x) = (1 - s) ∫ P(A x) + (1 - s) ∫ tailInt (A x)`.
  have hsplit_psi : (1 - s) * ∫ x in Set.Ioc b₁ b₂, psiFn P β (A x) =
      (1 - s) * (∫ x in Set.Ioc b₁ b₂, P (A x)) +
      (1 - s) * (∫ x in Set.Ioc b₁ b₂, tailInt P β (A x)) := by
    unfold psiFn
    rw [MeasureTheory.integral_add hP_A_int htI_A_int, mul_add]
  -- Define `J(y) = ∫_{Ioi y} P(t) exp(t / β) dt`.
  let J : ℝ → ℝ := fun y ↦ ∫ t in Set.Ioi y, P t * Real.exp (t / β)
  have hJ_split_cc : ∀ x ∈ Set.Icc b₁ b₂,
      J (A x) = J (A b₂) + ∫ y in Set.Ioc (A x) (A b₂), P y * Real.exp (y / β) := by
    intro x hx
    have hdisj : Disjoint (Set.Ioc (A x) (A b₂)) (Set.Ioi (A b₂)) := by
      rw [Set.disjoint_left]; intro y hy1 hy2; linarith [hy1.2, show A b₂ < y from hy2]
    have h1 := hP_int.mono_set fun y (hy : y ∈ Set.Ioc (A x) (A b₂)) ↦
      lt_of_le_of_lt (hA_ge1 x hx) hy.1
    have h2 := hP_int.mono_set fun y (hy : y ∈ Set.Ioi (A b₂)) ↦
      lt_of_le_of_lt (hA_ge1 b₂ ⟨hb, le_refl b₂⟩) hy
    dsimp [J]
    rw [← Set.Ioc_union_Ioi_eq_Ioi (hA_mono hx.1 hx.2),
      MeasureTheory.setIntegral_union hdisj measurableSet_Ioi h1 h2, add_comm]
  have hJ_split : ∀ x ∈ Set.Ioc b₁ b₂,
      J (A x) = J (A b₂) + ∫ y in Set.Ioc (A x) (A b₂), P y * Real.exp (y / β) :=
    fun x hx ↦ hJ_split_cc x ⟨le_of_lt hx.1, hx.2⟩
  have hJ_diff : J (A b₁) - J (A b₂) = ∫ y in Set.Ioc (A b₁) (A b₂), P y * Real.exp (y / β) := by
    linarith [hJ_split_cc b₁ ⟨le_refl b₁, hb⟩]
  -- Apply Fubini to the triangle `{(x, y) ∈ Ioc b₁ b₂ × Ioc (A b₁) (A b₂) | A x < y}`.
  let μX : Measure ℝ := volume.restrict (Set.Ioc b₁ b₂)
  let μY : Measure ℝ := volume.restrict (Set.Ioc (A b₁) (A b₂))
  let F : ℝ → ℝ → ℝ := fun x y ↦
    if A x < y then (1 - s) * Real.exp (-A x / β) * (antitoneExt P y * Real.exp (y / β)) else 0
  have hA_meas : Measurable A := by
    unfold A; fun_prop
  have hF_meas : Measurable (Function.uncurry F) := by
    have hset : MeasurableSet {p : ℝ × ℝ | A p.1 < p.2} :=
      measurableSet_lt (hA_meas.comp measurable_fst) measurable_snd
    have hval : Measurable fun p : ℝ × ℝ ↦
        (1 - s) * Real.exp (-A p.1 / β) * (antitoneExt P p.2 * Real.exp (p.2 / β)) := by
      have h1 : Measurable fun p : ℝ × ℝ ↦ (1 - s) * Real.exp (-A p.1 / β) := by
        exact measurable_const.mul (Real.measurable_exp.comp
          ((hA_meas.comp measurable_fst).neg.div_const β))
      have h2 : Measurable fun p : ℝ × ℝ ↦ antitoneExt P p.2 * Real.exp (p.2 / β) :=
        ((antitoneExt_measurable hP_anti).comp measurable_snd).mul
          (Real.measurable_exp.comp (measurable_snd.div_const β))
      exact h1.mul h2
    exact Measurable.ite hset hval measurable_const
  have hμX_fin : IsFiniteMeasure μX := ⟨by simp [μX]⟩
  have hμY_fin : IsFiniteMeasure μY := ⟨by simp [μY]⟩
  have hF_int : Integrable (Function.uncurry F) (μX.prod μY) := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable (Real.exp (A b₂ / β)) ?_
    have hmem : ∀ᵐ p ∂(μX.prod μY), p ∈ Set.Ioc b₁ b₂ ×ˢ Set.Ioc (A b₁) (A b₂) := by
      have hprod : μX.prod μY =
          (volume.prod volume).restrict (Set.Ioc b₁ b₂ ×ˢ Set.Ioc (A b₁) (A b₂)) :=
        Measure.prod_restrict _ _
      rw [hprod]
      exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
    filter_upwards [hmem] with ⟨x, y⟩ ⟨hx, hy⟩
    dsimp [Function.uncurry, F]
    split_ifs with hlt
    · have hy1 : 1 ≤ y := le_of_lt (lt_of_le_of_lt (hA_ge1 b₁ ⟨le_refl b₁, hb⟩) hy.1)
      have hAx_ge0 : 0 ≤ A x / β := div_nonneg (by linarith [hA_ge1_Ioc x hx]) (le_of_lt hβ)
      have hexp1 : Real.exp (-A x / β) ≤ 1 := by
        rw [Real.exp_le_one_iff, neg_div]; linarith
      have hP1 : antitoneExt P y ≤ 1 := by rw [antitoneExt_eq hy1]; exact hP_le1 y hy1
      have hP0 : 0 ≤ antitoneExt P y := by rw [antitoneExt_eq hy1]; exact hP_nn y hy1
      have hexp2 : Real.exp (y / β) ≤ Real.exp (A b₂ / β) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hy.2 (le_of_lt hβ))
      have hnn : 0 ≤ (1 - s) * Real.exp (-A x / β) * (antitoneExt P y * Real.exp (y / β)) := by
        have : 0 ≤ 1 - s := sub_nonneg.mpr hs1
        positivity
      rw [abs_of_nonneg hnn]
      have h1 : (1 - s) * Real.exp (-A x / β) ≤ 1 := by
        nlinarith [Real.exp_pos (-A x / β)]
      have h2 : antitoneExt P y * Real.exp (y / β) ≤ Real.exp (A b₂ / β) := by
        nlinarith [Real.exp_pos (y / β)]
      calc (1 - s) * Real.exp (-A x / β) * (antitoneExt P y * Real.exp (y / β))
          ≤ 1 * Real.exp (A b₂ / β) :=
            mul_le_mul h1 h2 (mul_nonneg hP0 (le_of_lt (Real.exp_pos _))) zero_le_one
        _ = Real.exp (A b₂ / β) := one_mul _
    · rw [abs_zero]; exact le_of_lt (Real.exp_pos _)
  have hswap := MeasureTheory.integral_integral_swap hF_int
  -- Evaluate LHS of `hswap` (integrate `y` first, then `x`).
  have hLHS : ∫ x, (∫ y, F x y ∂μY) ∂μX =
      β * ((1 - s) * ∫ x in Set.Ioc b₁ b₂, tailInt P β (A x)) - (U b₂ - U b₁) * J (A b₂) := by
    have hinner : ∀ x ∈ Set.Ioc b₁ b₂,
        ∫ y, F x y ∂μY = (1 - s) * Real.exp (-A x / β) * (J (A x) - J (A b₂)) := by
      intro x hx
      have hAx_ge : A b₁ ≤ A x := hA_mono (le_refl b₁) (le_of_lt hx.1)
      have hAx_le : A x ≤ A b₂ := hA_mono (le_of_lt hx.1) hx.2
      have hJeq : J (A x) - J (A b₂) = ∫ y in Set.Ioc (A x) (A b₂), P y * Real.exp (y / β) := by
        linarith [hJ_split x hx]
      rw [hJeq]
      dsimp [μY, F]
      have hind : ∀ y ∈ Set.Ioc (A b₁) (A b₂),
          (if A x < y then (1 - s) * Real.exp (-A x / β) * (antitoneExt P y * Real.exp (y / β))
           else 0) =
          (Set.Ioc (A x) (A b₂)).indicator
            (fun y ↦ (1 - s) * Real.exp (-A x / β) * (P y * Real.exp (y / β))) y := by
        intro y hy
        have hy1 : 1 ≤ y := le_of_lt (lt_of_le_of_lt (hA_ge1 b₁ ⟨le_refl b₁, hb⟩) hy.1)
        by_cases hlt : A x < y
        · have hy_mem : y ∈ Set.Ioc (A x) (A b₂) := ⟨hlt, hy.2⟩
          simp [hlt, hy_mem, antitoneExt_eq hy1]
        · have hy_nmem : y ∉ Set.Ioc (A x) (A b₂) := fun h ↦ hlt h.1
          simp [hlt, hy_nmem]
      rw [setIntegral_congr_fun measurableSet_Ioc hind,
        MeasureTheory.setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc hAx_ge le_rfl),
        MeasureTheory.integral_const_mul]
    rw [setIntegral_congr_fun measurableSet_Ioc hinner]
    have hrew : ∀ x ∈ Set.Ioc b₁ b₂,
        (1 - s) * Real.exp (-A x / β) * (J (A x) - J (A b₂)) =
        β * ((1 - s) * tailInt P β (A x)) - ((1 - s) * Real.exp (-A x / β)) * J (A b₂) := by
      intro x _
      dsimp [tailInt, J]
      field_simp [ne_of_gt hβ]
    rw [setIntegral_congr_fun measurableSet_Ioc hrew]
    have hint1 : IntegrableOn (fun x ↦ β * ((1 - s) * tailInt P β (A x))) (Set.Ioc b₁ b₂) :=
      (htI_A_int.const_mul (1 - s)).const_mul β
    have hint2 : IntegrableOn (fun x ↦ ((1 - s) * Real.exp (-A x / β)) * J (A b₂))
        (Set.Ioc b₁ b₂) :=
      ((hcont_exp b₂ ⟨hb, le_refl b₂⟩).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).mul_const
        (J (A b₂))
    rw [MeasureTheory.integral_sub hint1 hint2, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_mul_const,
      hU_ftc b₂ ⟨hb, le_refl b₂⟩]
  have hRHS : ∫ y, (∫ x, F x y ∂μX) ∂μY =
      s * β * (∫ x in Set.Ioc b₁ b₂, P (A x)) - U b₁ * (J (A b₁) - J (A b₂)) := by
    let Ainv : ℝ → ℝ := fun y ↦ b₁ * Real.exp ((y - u₁) / (s * β))
    have hA_Ainv : ∀ y : ℝ, A (Ainv y) = y := by
      intro y
      dsimp [A, Ainv]
      rw [mul_div_cancel_left₀ _ (ne_of_gt hb₁_pos), Real.log_exp,
        mul_div_cancel₀ _ (ne_of_gt (mul_pos hs0 hβ))]
      ring
    have hAinv_mem : ∀ y ∈ Set.Ioc (A b₁) (A b₂), Ainv y ∈ Set.Icc b₁ b₂ := by
      intro y hy
      have hy1 : u₁ < y := hAb₁ ▸ hy.1
      constructor
      · dsimp [Ainv]
        have h1 : 1 ≤ Real.exp ((y - u₁) / (s * β)) :=
          Real.one_le_exp (div_nonneg (sub_nonneg.mpr (le_of_lt hy1)) (le_of_lt (mul_pos hs0 hβ)))
        nlinarith
      · by_contra hgt
        push Not at hgt
        have := hA_strictMono hb₂_pos hgt
        rw [hA_Ainv] at this
        linarith [hy.2]
    have hinner : ∀ y ∈ Set.Ioc (A b₁) (A b₂),
        ∫ x, F x y ∂μX = (U (Ainv y) - U b₁) * (P y * Real.exp (y / β)) := by
      intro y hy
      have hy1 : 1 ≤ y := le_of_lt (lt_of_le_of_lt (hA_ge1 b₁ ⟨le_refl b₁, hb⟩) hy.1)
      have hmem := hAinv_mem y hy
      have hind : ∀ x ∈ Set.Ioc b₁ b₂,
          F x y = (Set.Ioo b₁ (Ainv y)).indicator
            (fun x ↦ (1 - s) * Real.exp (-A x / β) * (P y * Real.exp (y / β))) x := by
        intro x hx
        have hx_pos : 0 < x := lt_trans hb₁_pos hx.1
        have hiff : A x < y ↔ x < Ainv y := by
          constructor
          · intro hlt
            by_contra hge
            push Not at hge
            have := hA_mono hmem.1 hge
            rw [hA_Ainv] at this
            linarith
          · intro hlt
            have := hA_strictMono hx_pos hlt
            rwa [hA_Ainv] at this
        dsimp [F]
        by_cases hlt : A x < y
        · have hx_mem : x ∈ Set.Ioo b₁ (Ainv y) := ⟨hx.1, hiff.mp hlt⟩
          simp [hlt, hx_mem, antitoneExt_eq hy1]
        · have hx_nmem : x ∉ Set.Ioo b₁ (Ainv y) := fun h ↦ hlt (hiff.mpr h.2)
          simp [hlt, hx_nmem]
      dsimp [μX]
      have hsub_oo : Set.Ioo b₁ (Ainv y) ⊆ Set.Ioc b₁ b₂ :=
        fun x hx ↦ ⟨hx.1, le_trans (le_of_lt hx.2) hmem.2⟩
      rw [setIntegral_congr_fun measurableSet_Ioc hind,
        MeasureTheory.setIntegral_indicator measurableSet_Ioo,
        Set.inter_eq_right.mpr hsub_oo,
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_mul_const,
        hU_ftc (Ainv y) hmem]
    rw [setIntegral_congr_fun measurableSet_Ioc hinner]
    have hrew : ∀ y ∈ Set.Ioc (A b₁) (A b₂),
        (U (Ainv y) - U b₁) * (P y * Real.exp (y / β)) =
        Ainv y * P y - U b₁ * (P y * Real.exp (y / β)) := by
      intro y _
      have hU_cancel : U (Ainv y) * Real.exp (y / β) = Ainv y := by
        dsimp [U]
        rw [hA_Ainv, mul_assoc, ← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero, mul_one]
      calc (U (Ainv y) - U b₁) * (P y * Real.exp (y / β))
          = (U (Ainv y) * Real.exp (y / β)) * P y - U b₁ * (P y * Real.exp (y / β)) := by ring
        _ = Ainv y * P y - U b₁ * (P y * Real.exp (y / β)) := by rw [hU_cancel]
    rw [setIntegral_congr_fun measurableSet_Ioc hrew]
    have hsub_Ioi : Set.Ioc (A b₁) (A b₂) ⊆ Set.Ioi (1 : ℝ) :=
      fun y hy ↦ lt_of_le_of_lt (hA_ge1 b₁ ⟨le_refl b₁, hb⟩) hy.1
    have hint2 : IntegrableOn (fun y ↦ U b₁ * (P y * Real.exp (y / β))) (Set.Ioc (A b₁) (A b₂)) :=
      (hP_int.mono_set hsub_Ioi).const_mul (U b₁)
    have hint1 : IntegrableOn (fun y ↦ Ainv y * P y) (Set.Ioc (A b₁) (A b₂)) := by
      have hm : Measurable (fun y ↦ Ainv y * antitoneExt P y) :=
        (by unfold Ainv; fun_prop : Measurable Ainv).mul (antitoneExt_measurable hP_anti)
      have hae : AEStronglyMeasurable (fun y ↦ Ainv y * P y)
          (volume.restrict (Set.Ioc (A b₁) (A b₂))) := by
        refine hm.aestronglyMeasurable.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with y (hy : y ∈ Set.Ioc (A b₁) (A b₂))
        rw [antitoneExt_eq (le_of_lt (hsub_Ioi hy))]
      refine IntegrableOn.of_bound measure_Ioc_lt_top hae b₂ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y (hy : y ∈ Set.Ioc (A b₁) (A b₂))
      have hy1 : 1 ≤ y := le_of_lt (hsub_Ioi hy)
      have hmem := hAinv_mem y hy
      have hAinv_nn : 0 ≤ Ainv y := by linarith [hmem.1]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hAinv_nn (hP_nn y hy1))]
      exact le_trans (mul_le_mul_of_nonneg_left (hP_le1 y hy1) hAinv_nn) (by linarith [hmem.2])
    rw [MeasureTheory.integral_sub hint1 hint2, MeasureTheory.integral_const_mul, ← hJ_diff]
    congr 1
    have hA_img : A '' Set.Ioc b₁ b₂ = Set.Ioc (A b₁) (A b₂) := by
      ext y
      simp only [Set.mem_image, Set.mem_Ioc]
      constructor
      · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
        exact ⟨hA_strictMono hb₁_pos hx1, hA_mono (le_of_lt hx1) hx2⟩
      · intro hy
        refine ⟨Ainv y, ⟨?_, (hAinv_mem y hy).2⟩, hA_Ainv y⟩
        have hy1 : u₁ < y := hAb₁ ▸ hy.1
        dsimp [Ainv]
        have h1 : 1 < Real.exp ((y - u₁) / (s * β)) :=
          Real.one_lt_exp_iff.mpr (div_pos (sub_pos.mpr hy1) (mul_pos hs0 hβ))
        nlinarith
    have hA_deriv : ∀ x ∈ Set.Ioc b₁ b₂, HasDerivWithinAt A (s * β / x) (Set.Ioc b₁ b₂) x := by
      intro x hx
      have hx_pos : 0 < x := lt_trans hb₁_pos hx.1
      have hdlog : HasDerivAt (fun t ↦ Real.log (t / b₁)) (1 / x) x := by
        have hd1 : HasDerivAt (fun t ↦ t / b₁) (1 / b₁) x := by
          simpa using (hasDerivAt_id x).div_const b₁
        convert hd1.log (ne_of_gt (div_pos hx_pos hb₁_pos)) using 1
        field_simp [ne_of_gt hb₁_pos, ne_of_gt hx_pos]
      convert ((hdlog.const_mul (s * β)).const_add u₁).hasDerivWithinAt using 1
      ring
    have hA_inj : InjOn A (Set.Ioc b₁ b₂) := by
      intro x₁ hx₁ x₂ hx₂ heq
      rcases lt_trichotomy x₁ x₂ with hlt | rfl | hgt
      · exact absurd heq (ne_of_lt (hA_strictMono (lt_trans hb₁_pos hx₁.1) hlt))
      · rfl
      · exact absurd heq (ne_of_gt (hA_strictMono (lt_trans hb₁_pos hx₂.1) hgt))
    rw [← hA_img, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
      hA_deriv hA_inj]
    have hAinv_A : ∀ x ∈ Set.Ioc b₁ b₂, Ainv (A x) = x := by
      intro x hx
      have hx_pos : 0 < x := lt_trans hb₁_pos hx.1
      dsimp [Ainv, A]
      have harg : (u₁ + s * β * Real.log (x / b₁) - u₁) / (s * β) = Real.log (x / b₁) := by
        field_simp [ne_of_gt hs0, ne_of_gt hβ]; ring
      rw [harg, Real.exp_log (div_pos hx_pos hb₁_pos), mul_div_cancel₀ x (ne_of_gt hb₁_pos)]
    have hsimp : ∀ x ∈ Set.Ioc b₁ b₂,
        |s * β / x| • (Ainv (A x) * P (A x)) = (s * β) * P (A x) := by
      intro x hx
      have hx_pos : 0 < x := lt_trans hb₁_pos hx.1
      rw [smul_eq_mul, abs_of_pos (div_pos (mul_pos hs0 hβ) hx_pos), hAinv_A x hx]
      field_simp [ne_of_gt hx_pos]
    rw [setIntegral_congr_fun measurableSet_Ioc hsimp, MeasureTheory.integral_const_mul]
  -- Combine `hLHS`, `hRHS`, `hswap`, and `hsplit_psi`.
  have heq_main : β * ((1 - s) * ∫ x in Set.Ioc b₁ b₂, tailInt P β (A x)) -
      (U b₂ - U b₁) * J (A b₂) =
      s * β * (∫ x in Set.Ioc b₁ b₂, P (A x)) - U b₁ * (J (A b₁) - J (A b₂)) := by
    rw [← hLHS, hswap, hRHS]
  have hbt₁ : b₁ * tailInt P β (A b₁) = (1 / β) * (U b₁ * J (A b₁)) := by
    dsimp [tailInt, U, J]; ring
  have hbt₂ : b₂ * tailInt P β (A b₂) = (1 / β) * (U b₂ * J (A b₂)) := by
    dsimp [tailInt, U, J]; ring
  rw [hsplit_psi, hbt₁, hbt₂]
  have hβ_ne : β ≠ 0 := ne_of_gt hβ
  have hmulβ : β * ((∫ x in Set.Ioc b₁ b₂, P (A x)) + (1 / β) * (U b₂ * J (A b₂)) -
      (1 / β) * (U b₁ * J (A b₁))) =
      β * ((1 - s) * (∫ x in Set.Ioc b₁ b₂, P (A x)) +
        (1 - s) * (∫ x in Set.Ioc b₁ b₂, tailInt P β (A x))) := by
    have h1 : β * ((1 / β) * (U b₂ * J (A b₂))) = U b₂ * J (A b₂) := by field_simp [hβ_ne]
    have h2 : β * ((1 / β) * (U b₁ * J (A b₁))) = U b₁ * J (A b₁) := by field_simp [hβ_ne]
    linarith
  exact mul_left_cancel₀ hβ_ne hmulβ

/-! ### Claim 2.5 and Continuous Induction -/

private lemma gammaTail_mono {D β : ℝ} {k : ℕ} {b a : Fin k → ℝ}
    (hD : 0 < D) (hβ : 0 < β) (hb : ∀ i, 0 < b i) (ha : ∀ i, 0 ≤ a i) :
    MonotoneOn (gammaTail D β b a) (Set.Ici 1) := by
  intro x hx y _ hxy
  dsimp [gammaTail]
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hlog : Real.log x ≤ Real.log y := Real.log_le_log hx0 hxy
  have hsum : ∑ i : Fin k, β * a i * max 0 (Real.log (x / b i)) ≤
      ∑ i : Fin k, β * a i * max 0 (Real.log (y / b i)) :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (max_le_max_left 0 (Real.log_le_log (div_pos hx0 (hb i))
        (div_le_div_of_nonneg_right hxy (le_of_lt (hb i)))))
      (mul_nonneg (le_of_lt hβ) (ha i))
  nlinarith [mul_pos hD hβ]

private lemma gammaTail_above_max {D β : ℝ} {k : ℕ} {b a : Fin k → ℝ} {c : ℝ}
    (hb : ∀ i, 0 < b i) (hbc : ∀ i, b i ≤ c) (hc : 0 < c) {x : ℝ} (hx : c ≤ x) :
    gammaTail D β b a x =
      gammaTail D β b a c + (D + ∑ i, a i) * β * Real.log (x / c) := by
  have hx_pos : 0 < x := lt_of_lt_of_le hc hx
  have hsum_eq : ∀ y : ℝ, c ≤ y →
      ∑ i : Fin k, β * a i * max 0 (Real.log (y / b i)) =
      ∑ i : Fin k, β * a i * (Real.log y - Real.log (b i)) := by
    intro y hy
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : 1 ≤ y / b i := (one_le_div (hb i)).mpr (le_trans (hbc i) hy)
    rw [max_eq_right (Real.log_nonneg h1),
      Real.log_div (ne_of_gt (lt_of_lt_of_le hc hy)) (ne_of_gt (hb i))]
  dsimp [gammaTail]
  rw [hsum_eq x hx, hsum_eq c le_rfl, Real.log_div (ne_of_gt hx_pos) (ne_of_gt hc)]
  have hdiff : ∑ i : Fin k, β * a i * (Real.log x - Real.log (b i)) -
      ∑ i : Fin k, β * a i * (Real.log c - Real.log (b i)) =
      (∑ i : Fin k, a i) * β * (Real.log x - Real.log c) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

private lemma optNum_split_at {P : ℝ → ℝ} {D β : ℝ} {k : ℕ} {b a : Fin k → ℝ}
    {A : ℝ → ℝ} {c : ℝ} (hβ : 0 < β) (hc1 : 1 ≤ c) (hAc1 : 1 ≤ A c)
    (hP_int : IntegrableOn (fun y ↦ P y * Real.exp (y / β)) (Set.Ioi 1))
    (hA_int : IntegrableOn (fun x ↦ P (A x)) (Set.Ioc 1 c))
    (hle : ∀ x ∈ Set.Ioc (1 : ℝ) c, gammaTail D β b a x = A x)
    (htail : ∀ x : ℝ, c ≤ x → gammaTail D β b a x = A c + β * Real.log (x / c)) :
    optNum P D β b a = 1 + (∫ x in Set.Ioc (1 : ℝ) c, P (A x)) + c * tailInt P β (A c) := by
  unfold optNum
  have hunion : Set.Ioc (1 : ℝ) c ∪ Set.Ioi c = Set.Ioi 1 := Set.Ioc_union_Ioi_eq_Ioi hc1
  have hdisj : Disjoint (Set.Ioc (1 : ℝ) c) (Set.Ioi c) := by
    rw [Set.disjoint_left]; intro x hx1 hx2; linarith [hx1.2, show c < x from hx2]
  have h1 : IntegrableOn (fun x ↦ P (gammaTail D β b a x)) (Set.Ioc 1 c) :=
    IntegrableOn.congr_fun hA_int (fun x hx ↦ (congrArg P (hle x hx)).symm) measurableSet_Ioc
  have h2 : IntegrableOn (fun x ↦ P (gammaTail D β b a x)) (Set.Ioi c) :=
    IntegrableOn.congr_fun (integrableOn_Ioi_comp_log hβ (by linarith) hAc1 hP_int)
      (fun x hx ↦ (congrArg P (htail x (le_of_lt hx))).symm) measurableSet_Ioi
  rw [← hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi h1 h2,
    setIntegral_congr_fun measurableSet_Ioc (fun x hx ↦ congrArg P (hle x hx)),
    setIntegral_congr_fun measurableSet_Ioi (fun x hx ↦ congrArg P (htail x (le_of_lt hx))),
    integral_Ioi_comp_log_eq_mul_tailInt hβ (by linarith), add_assoc]

private lemma gammaTail_ge_one {D β : ℝ} {k : ℕ} {b a : Fin k → ℝ}
    (hD : 0 < D) (hβ : 0 < β) (ha : ∀ i, 0 ≤ a i) {x : ℝ} (hx : 1 ≤ x) :
    1 ≤ gammaTail D β b a x := by
  dsimp [gammaTail]
  have h1 : 0 ≤ D * β * Real.log x := mul_nonneg (by positivity) (Real.log_nonneg hx)
  have h2 : 0 ≤ ∑ i : Fin k, β * a i * max 0 (Real.log (x / b i)) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (le_of_lt hβ) (ha i)) (le_max_left _ _)
  linarith

private lemma optDen_pos {D β : ℝ} {k : ℕ} {b a : Fin k → ℝ}
    (hD : 0 < D) (hb : ∀ i, 1 ≤ b i) (ha : ∀ i, 0 ≤ a i) :
    0 < optDen D β b a := by
  dsimp [optDen]
  have h1 : 0 < D * Real.exp (-1 / (D * β)) := mul_pos hD (Real.exp_pos _)
  have h2 : 0 ≤ ∑ i : Fin k, a i * b i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha i) (by linarith [hb i])
  linarith

/-- Joint induction proving **Claim 2.5** and the continuous
single-point reduction for any `k` support points `1 ≤ b_0 ≤ … ≤ b_{k-1}` above `1`. -/
private theorem continuous_reduction_aux {P : ℝ → ℝ} {D β : ℝ}
    (hD : 0 < D) (hβ : 0 < β)
    (hP_anti : AntitoneOn P (Set.Ici 1)) (hP_nn : ∀ y ≥ 1, 0 ≤ P y) (hP_le1 : ∀ y ≥ 1, P y ≤ 1)
    (hP_int : IntegrableOn (fun y ↦ P y * Real.exp (y / β)) (Set.Ioi 1)) :
    ∀ (k : ℕ) (b a : Fin k → ℝ), Monotone b → (∀ i, 1 ≤ b i) → (∀ i, 0 ≤ a i) →
      D + ∑ i, a i = 1 →
      let bmax : ℝ := if h : 0 < k then b ⟨k - 1, Nat.sub_lt h zero_lt_one⟩ else 1
      psiFn P β (gammaTail D β b a bmax) * optDen D β b a ≤ optNum P D β b a ∧
      optNum P D β b a / optDen D β b a ≤
        (1 + tailInt P β 1) / (D * Real.exp (-1 / (D * β)) + (1 - D)) := by
  intro k
  induction k with
  | zero =>
    intro b a _ _ _ hsum
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hsum
    subst hsum
    have hgt : ∀ x ∈ Set.Ioi (1 : ℝ), gammaTail 1 β b a x = 1 + β * Real.log (x / 1) := by
      intro x _; simp [gammaTail]
    have hnum : optNum P 1 β b a = 1 + tailInt P β 1 := by
      unfold optNum
      rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx ↦ congrArg P (hgt x hx)),
        integral_Ioi_comp_log_eq_mul_tailInt hβ zero_lt_one, one_mul]
    have hden : optDen 1 β b a = Real.exp (-1 / β) := by simp [optDen]
    have hden_le1 : optDen 1 β b a ≤ 1 := by
      rw [hden, Real.exp_le_one_iff, neg_div]
      linarith [div_pos one_pos hβ]
    have hgt1 : gammaTail 1 β b a 1 = 1 := by simp [gammaTail]
    simp only [lt_self_iff_false, ↓reduceDIte, hgt1, hnum, hden, sub_self, add_zero, one_mul]
    refine ⟨?_, le_rfl⟩
    have hpsi_nn : 0 ≤ psiFn P β 1 :=
      add_nonneg (hP_nn 1 le_rfl) (tailInt_nonneg hβ le_rfl hP_nn)
    have hle1 : psiFn P β 1 * Real.exp (-1 / β) ≤ psiFn P β 1 * 1 :=
      mul_le_mul_of_nonneg_left (by rw [← hden]; exact hden_le1) hpsi_nn
    have hpsi_le : psiFn P β 1 ≤ 1 + tailInt P β 1 := by
      unfold psiFn; linarith [hP_le1 1 le_rfl]
    linarith
  | succ k ih =>
    intro b a hb_mono hb1 ha hsum
    let last : Fin (k + 1) := Fin.last k
    let b_last : ℝ := b last
    let a_last : ℝ := a last
    let b_prev : ℝ := if h : 0 < k then b ⟨k - 1, by omega⟩ else 1
    have hb_prev_ge1 : 1 ≤ b_prev := by
      dsimp [b_prev]; split_ifs with h
      · exact hb1 _
      · exact le_rfl
    have hb_prev_le : b_prev ≤ b_last := by
      dsimp [b_prev, b_last, last]; split_ifs with h
      · exact hb_mono (show (⟨k - 1, by omega⟩ : Fin (k + 1)) ≤ Fin.last k by simp [Fin.le_def])
      · exact hb1 _
    let b_init : Fin k → ℝ := fun i ↦ b i.castSucc
    let a_init : Fin k → ℝ := fun i ↦ a i.castSucc
    let s : ℝ := D + ∑ i : Fin k, a_init i
    have hs_eq : s = 1 - a_last := by
      dsimp [s, a_init, a_last, last]
      rw [Fin.sum_univ_castSucc] at hsum
      linarith
    have hs0 : 0 < s := by
      have : 0 ≤ ∑ i : Fin k, a_init i := Finset.sum_nonneg fun i _ ↦ ha i.castSucc
      linarith
    have hs1 : s ≤ 1 := by linarith [ha last]
    let A_pref : ℝ → ℝ := fun x ↦ gammaTail D β b_init a_init x
    have hgt_le : ∀ x ∈ Set.Ioc (1 : ℝ) b_last, gammaTail D β b a x = A_pref x := by
      intro x hx
      dsimp [gammaTail, A_pref, b_init, a_init]
      rw [Fin.sum_univ_castSucc]
      have hlog0 : Real.log (x / b_last) ≤ 0 :=
        Real.log_nonpos (le_of_lt (div_pos (lt_trans zero_lt_one hx.1) (by linarith [hb1 last])))
          ((div_le_one (by linarith [hb1 last])).mpr hx.2)
      simp [b_last, last, max_eq_left hlog0]
    have hgt_above : ∀ x : ℝ, b_prev ≤ x →
        A_pref x = A_pref b_prev + s * β * Real.log (x / b_prev) := by
      intro x hx
      have hbi_le : ∀ i : Fin k, b_init i ≤ b_prev := by
        intro i; dsimp [b_init, b_prev]
        have hkpos : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i)
        simp only [hkpos, ↓reduceDIte]
        exact hb_mono (show i.castSucc ≤ ⟨k - 1, by omega⟩ by simp [Fin.le_def]; omega)
      exact gammaTail_above_max (fun i ↦ by linarith [hb1 i.castSucc]) hbi_le (by linarith) hx
    have hgt_tail : ∀ x : ℝ, b_last ≤ x →
        gammaTail D β b a x = A_pref b_last + β * Real.log (x / b_last) := by
      intro x hx
      have hbl_pos : 0 < b_last := lt_of_lt_of_le zero_lt_one (hb1 last)
      have h1 : gammaTail D β b a x = A_pref x + β * a_last * Real.log (x / b_last) := by
        dsimp [gammaTail, A_pref, b_init, a_init]
        rw [Fin.sum_univ_castSucc]
        have hge : 1 ≤ x / b_last := (one_le_div hbl_pos).mpr hx
        simp only [b_last, a_last, last, max_eq_right (Real.log_nonneg hge), add_assoc]
      rw [h1, hgt_above x (le_trans hb_prev_le hx), hgt_above b_last hb_prev_le]
      have hlog_sub : Real.log (x / b_prev) - Real.log (b_last / b_prev) =
          Real.log (x / b_last) := by
        rw [Real.log_div (ne_of_gt (lt_of_lt_of_le hbl_pos hx)) (ne_of_gt (by linarith)),
          Real.log_div (ne_of_gt hbl_pos) (ne_of_gt (by linarith)),
          Real.log_div (ne_of_gt (lt_of_lt_of_le hbl_pos hx)) (ne_of_gt hbl_pos)]
        ring
      rw [hs_eq]
      have hlog_x : Real.log (x / b_prev) = Real.log (b_last / b_prev) + Real.log (x / b_last) := by
        linarith
      rw [hlog_x]; ring
    have hP_pref_int : ∀ c : ℝ, 1 ≤ c → IntegrableOn (fun x ↦ P (A_pref x)) (Set.Ioc 1 c) := by
      intro c hc
      have hanti : AntitoneOn (fun x ↦ P (A_pref x)) (Set.Ioc 1 c) :=
        fun x hx y hy hxy ↦ hP_anti
          (gammaTail_ge_one hD hβ (fun i ↦ ha i.castSucc) (le_of_lt hx.1))
          (gammaTail_ge_one hD hβ (fun i ↦ ha i.castSucc) (le_of_lt hy.1))
          (gammaTail_mono hD hβ (fun i ↦ by linarith [hb1 i.castSucc])
            (fun i ↦ ha i.castSucc) (le_of_lt hx.1) (le_of_lt hy.1) hxy)
      refine IntegrableOn.of_bound measure_Ioc_lt_top
        (aemeasurable_restrict_of_antitoneOn measurableSet_Ioc hanti).aestronglyMeasurable 1 ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hg1 := gammaTail_ge_one (b := b_init) hD hβ (fun i ↦ ha i.castSucc) (le_of_lt hx.1)
      rw [Real.norm_eq_abs, abs_of_nonneg (hP_nn _ hg1)]
      exact hP_le1 _ hg1
    have hnum_split : optNum P D β b a =
        1 + (∫ x in Set.Ioc (1 : ℝ) b_last, P (A_pref x)) +
          b_last * tailInt P β (A_pref b_last) :=
      optNum_split_at hβ (hb1 last)
        (gammaTail_ge_one (b := b_init) hD hβ (fun i ↦ ha i.castSucc) (hb1 last))
        hP_int (hP_pref_int b_last (hb1 last)) hgt_le hgt_tail
    let F_prev : ℝ := 1 + (∫ x in Set.Ioc (1 : ℝ) b_prev, P (A_pref x)) +
      b_prev * tailInt P β (A_pref b_prev)
    let G_prev : ℝ := D * Real.exp (-1 / (D * β)) +
      (∑ i : Fin k, a_init i * b_init i) + a_last * b_prev
    have hG_prev_pos : 0 < G_prev := by
      dsimp [G_prev]
      have h1 : 0 < D * Real.exp (-1 / (D * β)) := mul_pos hD (Real.exp_pos _)
      have h2 : 0 ≤ ∑ i : Fin k, a_init i * b_init i :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha i.castSucc) (by linarith [hb1 i.castSucc])
      have h3 : 0 ≤ a_last * b_prev := mul_nonneg (ha last) (by linarith)
      linarith
    have hIH_prev : psiFn P β (A_pref b_prev) * G_prev ≤ F_prev ∧
        F_prev / G_prev ≤ (1 + tailInt P β 1) / (D * Real.exp (-1 / (D * β)) + (1 - D)) := by
      by_cases hk0 : k = 0
      · subst hk0
        have hb_prev_eq : b_prev = 1 := by simp [b_prev]
        have ha_last_eq : a_last = 1 - D := by
          dsimp [a_last, last]
          simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hsum
          have : (0 : Fin 1) = Fin.last 0 := rfl
          linarith
        have hAp1 : A_pref 1 = 1 := by simp [A_pref, gammaTail]
        have hF_eq : F_prev = 1 + tailInt P β 1 := by
          simp [F_prev, hb_prev_eq, hAp1]
        have hG_eq : G_prev = D * Real.exp (-1 / (D * β)) + (1 - D) := by
          simp [G_prev, hb_prev_eq, ha_last_eq]
        rw [hb_prev_eq, hAp1, hF_eq, hG_eq]
        refine ⟨?_, le_rfl⟩
        have hG_le1 : D * Real.exp (-1 / (D * β)) + (1 - D) ≤ 1 := by
          have hexp : Real.exp (-1 / (D * β)) ≤ 1 := by
            rw [Real.exp_le_one_iff, neg_div]
            linarith [div_pos one_pos (mul_pos hD hβ)]
          nlinarith
        have hpsi_nn : 0 ≤ psiFn P β 1 :=
          add_nonneg (hP_nn 1 le_rfl) (tailInt_nonneg hβ le_rfl hP_nn)
        have hpsi_le : psiFn P β 1 ≤ 1 + tailInt P β 1 := by
          unfold psiFn; linarith [hP_le1 1 le_rfl]
        nlinarith
      · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
        let klast : Fin k := ⟨k - 1, by omega⟩
        let a' : Fin k → ℝ := Function.update a_init klast (a_init klast + a_last)
        have hb_init_mono : Monotone b_init :=
          fun _ _ hij ↦ hb_mono (Fin.castSucc_le_castSucc_iff.mpr hij)
        have hb_init_ge1 : ∀ i, 1 ≤ b_init i := fun i ↦ hb1 i.castSucc
        have ha'_nn : ∀ i, 0 ≤ a' i := by
          intro i
          by_cases hi : i = klast
          · subst hi; simp only [a', Function.update_self]; linarith [ha klast.castSucc, ha last]
          · simp only [a', Function.update_of_ne hi]; exact ha i.castSucc
        have ha'_sum : D + ∑ i : Fin k, a' i = 1 := by
          have hsum_upd : ∑ i : Fin k, a' i = (∑ i : Fin k, a_init i) + a_last := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ klast),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ klast)]
            simp only [a', Function.update_self]
            have hrest : ∑ i ∈ Finset.univ.erase klast,
                Function.update a_init klast (a_init klast + a_last) i =
                ∑ i ∈ Finset.univ.erase klast, a_init i :=
              Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _
            rw [hrest]; ring
          rw [hsum_upd]
          linarith [hs_eq]
        have hstep := ih b_init a' hb_init_mono hb_init_ge1 ha'_nn ha'_sum
        simp only [hkpos, ↓reduceDIte] at hstep
        have hb_prev_eq : b_prev = b_init klast := by simp [b_prev, hkpos, b_init, klast]
        have hgt'_le : ∀ x ∈ Set.Ioc (1 : ℝ) b_prev, gammaTail D β b_init a' x = A_pref x := by
          intro x hx
          dsimp [gammaTail, A_pref]
          congr 1
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ klast),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ klast)]
          have hbk_pos : 0 < b_init klast := by linarith [hb_init_ge1 klast]
          have hlog0 : Real.log (x / b_init klast) ≤ 0 :=
            Real.log_nonpos (le_of_lt (div_pos (lt_trans zero_lt_one hx.1) hbk_pos))
              ((div_le_one hbk_pos).mpr (by rw [← hb_prev_eq]; exact hx.2))
          simp only [max_eq_left hlog0, mul_zero, zero_add]
          exact Finset.sum_congr rfl fun i hi ↦ by
            simp [a', Function.update_of_ne (Finset.mem_erase.mp hi).1]
        have hgt'_at : gammaTail D β b_init a' (b_init klast) = A_pref b_prev := by
          rw [← hb_prev_eq]
          dsimp [gammaTail, A_pref]
          congr 1
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ klast),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ klast)]
          have hdiv1 : b_prev / b_init klast = 1 := by
            rw [hb_prev_eq, div_self (ne_of_gt (by linarith [hb_init_ge1 klast]))]
          simp only [hdiv1, Real.log_one, max_self, mul_zero, zero_add]
          exact Finset.sum_congr rfl fun i hi ↦ by
            simp [a', Function.update_of_ne (Finset.mem_erase.mp hi).1]
        have hgt'_tail : ∀ x : ℝ, b_prev ≤ x →
            gammaTail D β b_init a' x = A_pref b_prev + β * Real.log (x / b_prev) := by
          intro x hx
          have h1 : gammaTail D β b_init a' x =
              A_pref x + β * a_last * Real.log (x / b_prev) := by
            dsimp [gammaTail, A_pref]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ klast),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ klast)]
            have hrest : ∑ i ∈ Finset.univ.erase klast, β * a' i * max 0 (Real.log (x / b_init i)) =
                ∑ i ∈ Finset.univ.erase klast, β * a_init i * max 0 (Real.log (x / b_init i)) :=
              Finset.sum_congr rfl fun i hi ↦ by
                simp [a', Function.update_of_ne (Finset.mem_erase.mp hi).1]
            have hge : 1 ≤ x / b_prev := (one_le_div (by linarith)).mpr hx
            simp only [a', Function.update_self, ← hb_prev_eq, hrest,
              max_eq_right (Real.log_nonneg hge)]
            ring
          rw [h1, hgt_above x hx, hs_eq]
          ring
        have hF_eq : optNum P D β b_init a' = F_prev :=
          optNum_split_at hβ hb_prev_ge1
            (gammaTail_ge_one (b := b_init) hD hβ (fun i ↦ ha i.castSucc) hb_prev_ge1)
            hP_int (hP_pref_int b_prev hb_prev_ge1) hgt'_le hgt'_tail
        have hG_eq : optDen D β b_init a' = G_prev := by
          dsimp [optDen, G_prev]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ klast),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ klast)]
          have hrest : ∑ i ∈ Finset.univ.erase klast, a' i * b_init i =
              ∑ i ∈ Finset.univ.erase klast, a_init i * b_init i :=
            Finset.sum_congr rfl fun i hi ↦ by
              simp [a', Function.update_of_ne (Finset.mem_erase.mp hi).1]
          simp only [a', Function.update_self, hrest, ← hb_prev_eq]
          ring
        rwa [hgt'_at, hF_eq, hG_eq] at hstep
    -- Apply `tail_increment_identity` between `b_prev` and `b_last`!
    have hF_diff : optNum P D β b a - F_prev =
        a_last * ∫ x in Set.Ioc b_prev b_last, psiFn P β (A_pref x) := by
      have hunion : Set.Ioc (1 : ℝ) b_prev ∪ Set.Ioc b_prev b_last = Set.Ioc 1 b_last :=
        Set.Ioc_union_Ioc_eq_Ioc hb_prev_ge1 hb_prev_le
      have hdisj : Disjoint (Set.Ioc (1 : ℝ) b_prev) (Set.Ioc b_prev b_last) := by
        rw [Set.disjoint_left]; intro x hx1 hx2; linarith [hx1.2, hx2.1]
      have h1 := hP_pref_int b_prev hb_prev_ge1
      have h2 := (hP_pref_int b_last (hb1 last)).mono_set (Set.Ioc_subset_Ioc hb_prev_ge1 le_rfl)
      have hint_split : ∫ x in Set.Ioc (1 : ℝ) b_last, P (A_pref x) =
          (∫ x in Set.Ioc (1 : ℝ) b_prev, P (A_pref x)) +
            ∫ x in Set.Ioc b_prev b_last, P (A_pref x) := by
        rw [← hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioc h1 h2]
      have hinc := tail_increment_identity hβ hs0 hs1 hb_prev_ge1 hb_prev_le
        (gammaTail_ge_one (b := b_init) hD hβ (fun i ↦ ha i.castSucc) hb_prev_ge1)
        hP_anti hP_nn hP_le1 hP_int
      have hA_eq : ∀ x ∈ Set.Ioc b_prev b_last,
          A_pref b_prev + s * β * Real.log (x / b_prev) = A_pref x :=
        fun x hx ↦ (hgt_above x (le_of_lt hx.1)).symm
      have hA_bl : A_pref b_prev + s * β * Real.log (b_last / b_prev) = A_pref b_last :=
        (hgt_above b_last hb_prev_le).symm
      have hA_bp : A_pref b_prev + s * β * Real.log (b_prev / b_prev) = A_pref b_prev := by
        simp [div_self (ne_of_gt (by linarith : 0 < b_prev))]
      dsimp only at hinc
      change (∫ x in Set.Ioc b_prev b_last, P (A_pref b_prev + s * β * Real.log (x / b_prev))) +
          b_last * tailInt P β (A_pref b_prev + s * β * Real.log (b_last / b_prev)) -
          b_prev * tailInt P β (A_pref b_prev + s * β * Real.log (b_prev / b_prev)) =
        (1 - s) * ∫ x in Set.Ioc b_prev b_last,
          psiFn P β (A_pref b_prev + s * β * Real.log (x / b_prev)) at hinc
      rw [setIntegral_congr_fun measurableSet_Ioc (fun x hx ↦ congrArg P (hA_eq x hx)),
        setIntegral_congr_fun measurableSet_Ioc (fun x hx ↦ congrArg (psiFn P β) (hA_eq x hx)),
        hA_bl, hA_bp, show (1 - s) = a_last by linarith [hs_eq]] at hinc
      rw [hnum_split, hint_split]
      dsimp [F_prev]
      linarith
    have hG_diff : optDen D β b a - G_prev = a_last * (b_last - b_prev) := by
      dsimp [optDen, G_prev, a_init, b_init, a_last, b_last, last]
      rw [Fin.sum_univ_castSucc]
      ring
    -- Sandwich `∫_{b_prev}^{b_last} psiFn (A_pref x) dx` using antitonicity of `psiFn ∘ A_pref`.
    have hpsi_anti : AntitoneOn (fun x ↦ psiFn P β (A_pref x)) (Set.Icc b_prev b_last) :=
      fun x hx y hy hxy ↦ psiFn_antitoneOn hβ hP_anti hP_int
        (gammaTail_ge_one hD hβ (fun i ↦ ha i.castSucc) (le_trans hb_prev_ge1 hx.1))
        (gammaTail_ge_one hD hβ (fun i ↦ ha i.castSucc) (le_trans hb_prev_ge1 hy.1))
        (gammaTail_mono hD hβ (fun i ↦ by linarith [hb1 i.castSucc]) (fun i ↦ ha i.castSucc)
          (le_trans hb_prev_ge1 hx.1) (le_trans hb_prev_ge1 hy.1) hxy)
    have hpsi_int : IntegrableOn (fun x ↦ psiFn P β (A_pref x)) (Set.Ioc b_prev b_last) := by
      refine IntegrableOn.of_bound measure_Ioc_lt_top
        (aemeasurable_restrict_of_antitoneOn measurableSet_Ioc
          (hpsi_anti.mono Set.Ioc_subset_Icc_self)).aestronglyMeasurable
        (psiFn P β (A_pref b_prev)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hge1 := gammaTail_ge_one (b := b_init) hD hβ (fun i ↦ ha i.castSucc)
        (le_trans hb_prev_ge1 (le_of_lt hx.1))
      have hnn : 0 ≤ psiFn P β (A_pref x) :=
        add_nonneg (hP_nn _ hge1) (tailInt_nonneg hβ hge1 hP_nn)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact hpsi_anti ⟨le_refl b_prev, hb_prev_le⟩ ⟨le_of_lt hx.1, hx.2⟩ (le_of_lt hx.1)
    have hvol : (volume (Set.Ioc b_prev b_last)).toReal = b_last - b_prev := by
      rw [Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hb_prev_le)]
    have hpsi_lb : (b_last - b_prev) * psiFn P β (A_pref b_last) ≤
        ∫ x in Set.Ioc b_prev b_last, psiFn P β (A_pref x) := by
      have hconst := setIntegral_const (μ := volume) (s := Set.Ioc b_prev b_last)
        (psiFn P β (A_pref b_last))
      rw [Measure.real, hvol, smul_eq_mul] at hconst
      rw [← hconst]
      exact setIntegral_mono_on (integrableOn_const (by simp)) hpsi_int measurableSet_Ioc
        fun x hx ↦ hpsi_anti ⟨le_of_lt hx.1, hx.2⟩ ⟨hb_prev_le, le_refl b_last⟩ hx.2
    have hpsi_ub : ∫ x in Set.Ioc b_prev b_last, psiFn P β (A_pref x) ≤
        (b_last - b_prev) * psiFn P β (A_pref b_prev) := by
      have hconst := setIntegral_const (μ := volume) (s := Set.Ioc b_prev b_last)
        (psiFn P β (A_pref b_prev))
      rw [Measure.real, hvol, smul_eq_mul] at hconst
      rw [← hconst]
      exact setIntegral_mono_on hpsi_int (integrableOn_const (by simp)) measurableSet_Ioc
        fun x hx ↦ hpsi_anti ⟨le_refl b_prev, hb_prev_le⟩ ⟨le_of_lt hx.1, hx.2⟩ (le_of_lt hx.1)
    have hF_lb : (optDen D β b a - G_prev) * psiFn P β (A_pref b_last) ≤
        optNum P D β b a - F_prev := by
      rw [hF_diff, hG_diff, mul_assoc]
      exact mul_le_mul_of_nonneg_left hpsi_lb (ha last)
    have hF_ub : optNum P D β b a - F_prev ≤
        (optDen D β b a - G_prev) * psiFn P β (A_pref b_prev) := by
      rw [hF_diff, hG_diff, mul_assoc]
      exact mul_le_mul_of_nonneg_left hpsi_ub (ha last)
    have hgt_last_eq : gammaTail D β b a b_last = A_pref b_last := by
      dsimp [gammaTail, A_pref, b_init, a_init]
      rw [Fin.sum_univ_castSucc]
      simp [b_last, last, div_self (ne_of_gt (lt_of_lt_of_le zero_lt_one (hb1 last)))]
    have hidx_eq : (⟨k + 1 - 1, Nat.sub_lt (Nat.succ_pos k) zero_lt_one⟩ : Fin (k + 1)) = last := by
      ext; simp [last]
    simp only [Nat.succ_pos, ↓reduceDIte, hidx_eq, show b last = b_last from rfl, hgt_last_eq]
    refine ⟨?_, ?_⟩
    · have hpsi_dec : psiFn P β (A_pref b_last) ≤ psiFn P β (A_pref b_prev) :=
        hpsi_anti ⟨le_refl b_prev, hb_prev_le⟩ ⟨hb_prev_le, le_refl b_last⟩ hb_prev_le
      have hmul := mul_le_mul_of_nonneg_right hpsi_dec (le_of_lt hG_prev_pos)
      linarith [hF_lb, hIH_prev.1]
    · have hG_pos : 0 < optDen D β b a := optDen_pos hD hb1 ha
      have hG_ge : G_prev ≤ optDen D β b a := by
        have : 0 ≤ a_last * (b_last - b_prev) := mul_nonneg (ha last) (sub_nonneg.mpr hb_prev_le)
        linarith
      have hstep_div : optNum P D β b a / optDen D β b a ≤ F_prev / G_prev := by
        rw [div_le_div_iff₀ hG_pos hG_prev_pos]
        have hcross : (optNum P D β b a - F_prev) * G_prev ≤
            (optDen D β b a - G_prev) * F_prev := by
          calc (optNum P D β b a - F_prev) * G_prev
              ≤ ((optDen D β b a - G_prev) * psiFn P β (A_pref b_prev)) * G_prev :=
                mul_le_mul_of_nonneg_right hF_ub (le_of_lt hG_prev_pos)
            _ = (optDen D β b a - G_prev) * (psiFn P β (A_pref b_prev) * G_prev) := by ring
            _ ≤ (optDen D β b a - G_prev) * F_prev :=
                mul_le_mul_of_nonneg_left hIH_prev.1 (sub_nonneg.mpr hG_ge)
        linarith
      exact le_trans hstep_div hIH_prev.2

/-- **Claim 2.5**: moving the largest support point `b_{k}` down to
`b_{k-1}` (or `1` when `k = 0`) never decreases `optNum / optDen`, and for all finite support
configurations `optNum / optDen` is bounded by the single-point value
`e^{1/β} + (1/β) ∫_{Ioi 1} P(y) e^{y/β} dy`. -/
theorem claim_max_point {P : ℝ → ℝ} {D β : ℝ} {k : ℕ} {b a : Fin k → ℝ}
    (hD : 0 < D) (hβ : 0 < β) (hb_mono : Monotone b) (hb1 : ∀ i, 1 ≤ b i)
    (ha : ∀ i, 0 ≤ a i) (hsum : D + ∑ i, a i = 1)
    (hP_anti : AntitoneOn P (Set.Ici 1)) (hP_nn : ∀ y ≥ 1, 0 ≤ P y) (hP_le1 : ∀ y ≥ 1, P y ≤ 1)
    (hP_int : IntegrableOn (fun y ↦ P y * Real.exp (y / β)) (Set.Ioi 1)) :
    optNum P D β b a / optDen D β b a ≤
      Real.exp (1 / β) + (1 / β) * ∫ y in Set.Ioi (1 : ℝ), P y * Real.exp (y / β) := by
  have h1 :=
    (continuous_reduction_aux hD hβ hP_anti hP_nn hP_le1 hP_int k b a hb_mono hb1 ha hsum).2
  -- By convexity of `exp`, `D * exp (-1 / (D * β)) + (1 - D) * exp 0 ≥ exp (-1 / β)`.
  have hD_le1 : D ≤ 1 := by
    have : 0 ≤ ∑ i, a i := Finset.sum_nonneg fun i _ ↦ ha i
    linarith
  have hjensen : Real.exp (-1 / β) ≤ D * Real.exp (-1 / (D * β)) + (1 - D) := by
    have hconv := convexOn_exp.2 (Set.mem_univ (-1 / (D * β))) (Set.mem_univ (0 : ℝ))
      (le_of_lt hD) (sub_nonneg.mpr hD_le1) (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at hconv
    have harg : D * (-1 / (D * β)) = -1 / β := by field_simp [ne_of_gt hD, ne_of_gt hβ]
    rwa [harg] at hconv
  have hnum_nn : 0 ≤ 1 + tailInt P β 1 := by linarith [tailInt_nonneg hβ le_rfl hP_nn]
  have h2 : (1 + tailInt P β 1) / (D * Real.exp (-1 / (D * β)) + (1 - D)) ≤
      (1 + tailInt P β 1) / Real.exp (-1 / β) :=
    div_le_div_of_nonneg_left hnum_nn (Real.exp_pos _) hjensen
  have h3 : (1 + tailInt P β 1) / Real.exp (-1 / β) =
      Real.exp (1 / β) + (1 / β) * ∫ y in Set.Ioi (1 : ℝ), P y * Real.exp (y / β) := by
    unfold tailInt
    have hexp_inv : (Real.exp (-1 / β))⁻¹ = Real.exp (1 / β) := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [div_eq_mul_inv, hexp_inv]
    have hcancel : Real.exp (-1 / β) * Real.exp (1 / β) = 1 := by
      rw [← Real.exp_add, show -1 / β + 1 / β = 0 by ring, Real.exp_zero]
    calc (1 + 1 / β * Real.exp (-1 / β) * ∫ y in Set.Ioi 1, P y * Real.exp (y / β)) *
          Real.exp (1 / β)
        = Real.exp (1 / β) + 1 / β * (Real.exp (-1 / β) * Real.exp (1 / β)) *
            ∫ y in Set.Ioi 1, P y * Real.exp (y / β) := by ring
      _ = Real.exp (1 / β) + 1 / β * ∫ y in Set.Ioi 1, P y * Real.exp (y / β) := by
          rw [hcancel, mul_one]
  exact le_trans h1 (h3 ▸ h2)

/-! ### Discrete-to-Continuous Bound and Lemma 2.6 -/

/-- Discrete-to-continuous comparison: if `f` is non-increasing and `0 ≤ f ≤ 1` on `[t*, ∞)` with
`t* ≥ 1` and `f` integrable on `Ioi t*`, then `f` is summable over integer times `t > ⌊t*⌋` and
`⌊t*⌋ + ∑'_{m : ℕ} f(⌊t*⌋ + 1 + m) ≤ t* + ∫_{Ioi t*} f(s) ds`. -/
theorem discrete_to_continuous_tail {f : ℝ → ℝ} {tStar : ℝ}
    (htStar : 1 ≤ tStar) (hf_anti : AntitoneOn f (Set.Ici tStar))
    (hf_nn : ∀ s ≥ tStar, 0 ≤ f s) (hf_le1 : ∀ s ≥ tStar, f s ≤ 1)
    (hf_int : IntegrableOn f (Set.Ioi tStar)) :
    Summable (fun m : ℕ ↦ f ((Nat.floor tStar + 1 + m : ℕ) : ℝ)) ∧
      (Nat.floor tStar : ℝ) + ∑' m : ℕ, f ((Nat.floor tStar + 1 + m : ℕ) : ℝ) ≤
        tStar + ∫ s in Set.Ioi tStar, f s := by
  set M := Nat.floor tStar
  have hM_le : (M : ℝ) ≤ tStar := Nat.floor_le (by linarith)
  have hlt_M1 : tStar < (M : ℝ) + 1 := Nat.lt_floor_add_one tStar
  -- Bound each term `m ≥ 1` by `∫_{M + m}^{M + m + 1} f(s) ds`, and `m = 0` via
  -- `M + f(M + 1) ≤ tStar + ∫_{tStar}^{M + 1} f(s) ds`.
  have hterm0 : (M : ℝ) + f ((M + 1 : ℕ) : ℝ) ≤
      tStar + ∫ s in Set.Ioc tStar ((M : ℝ) + 1), f s := by
    have hconst : ((M : ℝ) + 1 - tStar) * f ((M + 1 : ℕ) : ℝ) ≤
        ∫ s in Set.Ioc tStar ((M : ℝ) + 1), f s := by
      have hvol : (volume (Set.Ioc tStar ((M : ℝ) + 1))).toReal = (M : ℝ) + 1 - tStar := by
        rw [Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
      have hc := setIntegral_const (μ := volume) (s := Set.Ioc tStar ((M : ℝ) + 1))
        (f ((M + 1 : ℕ) : ℝ))
      rw [Measure.real, hvol, smul_eq_mul] at hc
      rw [← hc]
      refine setIntegral_mono_on (integrableOn_const (by simp))
        (hf_int.mono_set (fun s hs ↦ hs.1)) measurableSet_Ioc fun s hs ↦ ?_
      have hM1_cast : ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 := by push_cast; rfl
      rw [hM1_cast]
      exact hf_anti (le_of_lt hs.1) (le_of_lt hlt_M1) hs.2
    have hfM1_le1 : f ((M + 1 : ℕ) : ℝ) ≤ 1 :=
      hf_le1 _ (by push_cast; linarith)
    nlinarith
  have hterm_pos : ∀ m : ℕ, 1 ≤ m →
      f ((M + 1 + m : ℕ) : ℝ) ≤
        ∫ s in Set.Ioc ((M : ℝ) + (m : ℝ)) ((M : ℝ) + (m : ℝ) + 1), f s := by
    intro m hm
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have ha_ge : tStar ≤ (M : ℝ) + (m : ℝ) := by linarith
    have hvol : (volume (Set.Ioc ((M : ℝ) + (m : ℝ)) ((M : ℝ) + (m : ℝ) + 1))).toReal = 1 := by
      rw [Real.volume_Ioc, show (M : ℝ) + (m : ℝ) + 1 - ((M : ℝ) + (m : ℝ)) = 1 by ring,
        ENNReal.toReal_ofReal zero_le_one]
    have hc := setIntegral_const (μ := volume)
      (s := Set.Ioc ((M : ℝ) + (m : ℝ)) ((M : ℝ) + (m : ℝ) + 1))
      (f ((M + 1 + m : ℕ) : ℝ))
    rw [Measure.real, hvol, one_smul] at hc
    rw [← hc]
    refine setIntegral_mono_on (integrableOn_const (by simp))
      (hf_int.mono_set (fun s hs ↦ lt_of_le_of_lt ha_ge hs.1)) measurableSet_Ioc fun s hs ↦ ?_
    have hcast : ((M + 1 + m : ℕ) : ℝ) = (M : ℝ) + (m : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    exact hf_anti (le_trans ha_ge (le_of_lt hs.1)) (le_trans ha_ge (by linarith [hs.1, hs.2])) hs.2
  have hpart : ∀ N : ℕ,
      (M : ℝ) + ∑ m ∈ Finset.range (N + 1), f ((M + 1 + m : ℕ) : ℝ) ≤
        tStar + ∫ s in Set.Ioc tStar ((M : ℝ) + (N : ℝ) + 1), f s := by
    intro N
    induction N with
    | zero =>
      simp only [zero_add, Finset.sum_range_one, add_zero, Nat.cast_zero]
      exact hterm0
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have hdisj : Disjoint (Set.Ioc tStar ((M : ℝ) + (N : ℝ) + 1))
          (Set.Ioc ((M : ℝ) + (N : ℝ) + 1) ((M : ℝ) + ((N + 1 : ℕ) : ℝ) + 1)) := by
        rw [Set.disjoint_left]; intro s hs1 hs2; linarith [hs1.2, hs2.1]
      have hunion : Set.Ioc tStar ((M : ℝ) + (N : ℝ) + 1) ∪
          Set.Ioc ((M : ℝ) + (N : ℝ) + 1) ((M : ℝ) + ((N + 1 : ℕ) : ℝ) + 1) =
          Set.Ioc tStar ((M : ℝ) + ((N + 1 : ℕ) : ℝ) + 1) :=
        Set.Ioc_union_Ioc_eq_Ioc (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by push_cast; linarith)
      have hi1 : IntegrableOn f (Set.Ioc tStar ((M : ℝ) + (N : ℝ) + 1)) :=
        hf_int.mono_set fun s hs ↦ hs.1
      have hi2 : IntegrableOn f
          (Set.Ioc ((M : ℝ) + (N : ℝ) + 1) ((M : ℝ) + ((N + 1 : ℕ) : ℝ) + 1)) :=
        hf_int.mono_set fun s hs ↦ lt_of_le_of_lt (by linarith [Nat.cast_nonneg (α := ℝ) N]) hs.1
      rw [← hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioc hi1 hi2]
      have htermN := hterm_pos (N + 1) (Nat.succ_pos N)
      have heq_set : Set.Ioc ((M : ℝ) + ((N + 1 : ℕ) : ℝ)) ((M : ℝ) + ((N + 1 : ℕ) : ℝ) + 1) =
          Set.Ioc ((M : ℝ) + (N : ℝ) + 1) ((M : ℝ) + ((N + 1 : ℕ) : ℝ) + 1) := by
        congr 1; push_cast; ring
      rw [heq_set] at htermN
      linarith
  have hpart_all : ∀ N : ℕ,
      (M : ℝ) + ∑ m ∈ Finset.range N, f ((M + 1 + m : ℕ) : ℝ) ≤
        tStar + ∫ s in Set.Ioi tStar, f s := by
    intro N
    cases N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, add_zero]
      have hint_nn : 0 ≤ ∫ s in Set.Ioi tStar, f s :=
        setIntegral_nonneg measurableSet_Ioi fun s hs ↦ hf_nn s (le_of_lt hs)
      linarith
    | succ N =>
      refine le_trans (hpart N) ?_
      have hmono : ∫ s in Set.Ioc tStar ((M : ℝ) + (N : ℝ) + 1), f s ≤
          ∫ s in Set.Ioi tStar, f s := by
        refine setIntegral_mono_set hf_int
          (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ hf_nn s (le_of_lt hs))
          (Eventually.of_forall fun s hs ↦ hs.1)
      linarith
  have hnn : ∀ m : ℕ, 0 ≤ f ((M + 1 + m : ℕ) : ℝ) := fun m ↦
    hf_nn _ (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m])
  have hbound : ∀ s : Finset ℕ,
      ∑ m ∈ s, f ((M + 1 + m : ℕ) : ℝ) ≤ (tStar - (M : ℝ)) + ∫ s in Set.Ioi tStar, f s := by
    intro s
    obtain ⟨N, hN⟩ := s.exists_nat_subset_range
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hN fun m _ _ ↦ hnn m
    linarith [hpart_all N]
  have hsum : Summable (fun m : ℕ ↦ f ((M + 1 + m : ℕ) : ℝ)) :=
    summable_of_sum_le hnn hbound
  refine ⟨hsum, ?_⟩
  have htend := hsum.hasSum.tendsto_sum_nat
  have hle : ∑' m : ℕ, f ((M + 1 + m : ℕ) : ℝ) ≤
      (tStar - (M : ℝ)) + ∫ s in Set.Ioi tStar, f s :=
    le_of_tendsto htend (Eventually.of_forall fun N ↦ by linarith [hpart_all N])
  linarith

/-- **Lemma 2.6**: for any antitone function `P` on `[1, ∞)` with
`0 ≤ P ≤ 1` and `P(y) e^{y/β}` integrable on `(1, ∞)`, and any finite discrete probability
distribution `a : Fin N → ℝ` (`a_i ≥ 0`, `∑ a_i = 1`) with fractional threshold `t* ≥ 1`
satisfying `β ∑_{t ≤ t*} a_t ln(t* / t) = 1` (writing `t = i.val + 1`), the discrete ratio is
bounded by the single-point continuous value
`e^{1/β} + (1/β) ∫_{Ioi 1} P(y) e^{y/β} dy`. -/
theorem lemma_max_point {P : ℝ → ℝ} {β : ℝ} {N : ℕ} {a : Fin N → ℝ} {tStar : ℝ}
    (hβ : 0 < β) (ha0 : ∀ i, 0 ≤ a i) (ha_sum : ∑ i, a i = 1)
    (htStar : 1 ≤ tStar)
    (htStar_eq : β * ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ ((i.val + 1 : ℕ) : ℝ) ≤ tStar),
      a i * Real.log (tStar / ((i.val + 1 : ℕ) : ℝ)) = 1)
    (hP_anti : AntitoneOn P (Set.Ici 1)) (hP_nn : ∀ y ≥ 1, 0 ≤ P y) (hP_le1 : ∀ y ≥ 1, P y ≤ 1)
    (hP_int : IntegrableOn (fun y ↦ P y * Real.exp (y / β)) (Set.Ioi 1)) :
    let γ : ℝ → ℝ := fun s ↦
      β * ∑ i : Fin N, a i * max 0 (Real.log (s / ((i.val + 1 : ℕ) : ℝ)))
    ((Nat.floor tStar : ℝ) + ∑' m : ℕ, P (γ ((Nat.floor tStar + 1 + m : ℕ) : ℝ))) /
        (∑ i : Fin N, ((i.val + 1 : ℕ) : ℝ) * a i) ≤
      Real.exp (1 / β) + (1 / β) * ∫ y in Set.Ioi (1 : ℝ), P y * Real.exp (y / β) := by
  intro γ
  have htStar_pos : 0 < tStar := by linarith
  let L : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ ((i.val + 1 : ℕ) : ℝ) ≤ tStar
  let R : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ tStar < ((i.val + 1 : ℕ) : ℝ)
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [L, R, Finset.mem_filter] at h1 h2; linarith
  have hunion : L ∪ R = Finset.univ := by
    ext i
    simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact le_or_gt _ _
  set D : ℝ := ∑ i ∈ L, a i
  have hD_pos : 0 < D := by
    have hD_nn : 0 ≤ D := Finset.sum_nonneg fun i _ ↦ ha0 i
    refine lt_of_le_of_ne hD_nn fun h0 ↦ ?_
    have hall0 : ∀ i ∈ L, a i = 0 := fun i hi ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ ha0 j).mp h0.symm i hi
    have hzero : β * ∑ i ∈ L, a i * Real.log (tStar / ((i.val + 1 : ℕ) : ℝ)) = 0 := by
      rw [Finset.sum_eq_zero fun i hi ↦ by rw [hall0 i hi, zero_mul], mul_zero]
    linarith [htStar_eq]
  let emb : Fin R.card ↪o Fin N := R.orderEmbOfFin rfl
  let b : Fin R.card → ℝ := fun j ↦ (((emb j).val + 1 : ℕ) : ℝ) / tStar
  let aR : Fin R.card → ℝ := fun j ↦ a (emb j)
  have hsum_emb : ∀ f : Fin N → ℝ, ∑ j : Fin R.card, f (emb j) = ∑ i ∈ R, f i := fun f ↦
    Finset.sum_bij (fun j _ ↦ emb j) (fun j _ ↦ R.orderEmbOfFin_mem rfl j)
      (fun _ _ _ _ h ↦ emb.injective h)
      (fun i hi ↦ by
        have hmem : i ∈ Set.range (R.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact hi
        obtain ⟨j, rfl⟩ := hmem
        exact ⟨j, Finset.mem_univ j, rfl⟩)
      (fun _ _ ↦ rfl)
  have hb_mono : Monotone b := fun j₁ j₂ hj ↦ div_le_div_of_nonneg_right
    (by exact_mod_cast Nat.add_le_add_right (emb.monotone hj) 1) (le_of_lt htStar_pos)
  have hb1 : ∀ j, 1 ≤ b j := fun j ↦
    (one_le_div htStar_pos).mpr (le_of_lt (Finset.mem_filter.mp (R.orderEmbOfFin_mem rfl j)).2)
  have haR_nn : ∀ j, 0 ≤ aR j := fun j ↦ ha0 (emb j)
  have hD_sum : D + ∑ j : Fin R.card, aR j = 1 := by
    rw [hsum_emb a, ← Finset.sum_union hdisj, hunion, ha_sum]
  have hγ_eq : ∀ x : ℝ, 1 ≤ x → γ (tStar * x) = gammaTail D β b aR x := by
    intro x hx
    dsimp [γ, gammaTail]
    rw [← hunion, Finset.sum_union hdisj, mul_add]
    have hL : β * ∑ i ∈ L, a i * max 0 (Real.log (tStar * x / ((i.val + 1 : ℕ) : ℝ))) =
        1 + D * β * Real.log x := by
      have hterm : ∀ i ∈ L,
          a i * max 0 (Real.log (tStar * x / ((i.val + 1 : ℕ) : ℝ))) =
          a i * Real.log (tStar / ((i.val + 1 : ℕ) : ℝ)) + a i * Real.log x := by
        intro i hi
        have hti_pos : (0 : ℝ) < ((i.val + 1 : ℕ) : ℝ) := by positivity
        have hti_le : ((i.val + 1 : ℕ) : ℝ) ≤ tStar := (Finset.mem_filter.mp hi).2
        have hge1 : 1 ≤ tStar * x / ((i.val + 1 : ℕ) : ℝ) := by
          rw [one_le_div hti_pos]; nlinarith
        rw [max_eq_right (Real.log_nonneg hge1),
          show tStar * x / ((i.val + 1 : ℕ) : ℝ) = (tStar / ((i.val + 1 : ℕ) : ℝ)) * x by ring,
          Real.log_mul (ne_of_gt (div_pos htStar_pos hti_pos)) (by linarith)]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, mul_add, htStar_eq]
      dsimp [D]; ring
    have hR : β * ∑ i ∈ R, a i * max 0 (Real.log (tStar * x / ((i.val + 1 : ℕ) : ℝ))) =
        ∑ j : Fin R.card, β * aR j * max 0 (Real.log (x / b j)) := by
      rw [Finset.mul_sum, ← hsum_emb]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [b, aR]
      rw [show x / ((((emb j).val + 1 : ℕ) : ℝ) / tStar) =
        tStar * x / (((emb j).val + 1 : ℕ) : ℝ) by field_simp [ne_of_gt htStar_pos], mul_assoc]
    rw [hL, hR]
  -- Rescale `∫_{Ioi t*} P(γ(s)) ds = t* * ∫_{Ioi 1} P(gammaTail x) dx`.
  have hint_gt : IntegrableOn (fun x ↦ P (gammaTail D β b aR x)) (Set.Ioi 1) := by
    let bmax : ℝ := if h : 0 < R.card then b ⟨R.card - 1, Nat.sub_lt h zero_lt_one⟩ else 1
    have hbmax1 : 1 ≤ bmax := by
      dsimp [bmax]; split_ifs with h
      · exact hb1 _
      · exact le_rfl
    have hunion_I : Set.Ioc (1 : ℝ) bmax ∪ Set.Ioi bmax = Set.Ioi 1 :=
      Set.Ioc_union_Ioi_eq_Ioi hbmax1
    rw [← hunion_I, MeasureTheory.integrableOn_union]
    refine ⟨?_, ?_⟩
    · have hanti : AntitoneOn (fun x ↦ P (gammaTail D β b aR x)) (Set.Ioc 1 bmax) :=
        fun x hx y hy hxy ↦ hP_anti
          (gammaTail_ge_one (b := b) hD_pos hβ haR_nn (le_of_lt hx.1))
          (gammaTail_ge_one (b := b) hD_pos hβ haR_nn (le_of_lt hy.1))
          (gammaTail_mono hD_pos hβ (fun j ↦ by linarith [hb1 j]) haR_nn
            (le_of_lt hx.1) (le_of_lt hy.1) hxy)
      refine IntegrableOn.of_bound measure_Ioc_lt_top
        (aemeasurable_restrict_of_antitoneOn measurableSet_Ioc hanti).aestronglyMeasurable 1 ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hg1 := gammaTail_ge_one (b := b) hD_pos hβ haR_nn (le_of_lt hx.1)
      rw [Real.norm_eq_abs, abs_of_nonneg (hP_nn _ hg1)]
      exact hP_le1 _ hg1
    · have htail_eq : ∀ x ∈ Set.Ioi bmax,
          gammaTail D β b aR x = gammaTail D β b aR bmax + β * Real.log (x / bmax) := by
        intro x hx
        have hbi_le : ∀ j : Fin R.card, b j ≤ bmax := by
          intro j
          have hpos : 0 < R.card := Nat.pos_of_ne_zero (by rintro h0; exact Fin.elim0 (h0 ▸ j))
          dsimp [bmax]; simp only [hpos, ↓reduceDIte]
          exact hb_mono (show j ≤ ⟨R.card - 1, by omega⟩ by simp [Fin.le_def]; omega)
        have h := gammaTail_above_max (D := D) (β := β) (a := aR)
          (fun j ↦ by linarith [hb1 j]) hbi_le (by linarith) (le_of_lt hx)
        rwa [hD_sum, one_mul] at h
      exact IntegrableOn.congr_fun (integrableOn_Ioi_comp_log hβ (by linarith)
        (gammaTail_ge_one (b := b) hD_pos hβ haR_nn hbmax1) hP_int)
        (fun x hx ↦ (congrArg P (htail_eq x hx)).symm) measurableSet_Ioi
  have hImg : (fun x : ℝ ↦ tStar * x) '' Set.Ioi (1 : ℝ) = Set.Ioi tStar := by
    ext s; simp only [Set.mem_image, Set.mem_Ioi]
    exact ⟨fun ⟨x, hx, hs⟩ ↦ by nlinarith,
      fun hs ↦ ⟨s / tStar, (one_lt_div htStar_pos).mpr hs, mul_div_cancel₀ s (ne_of_gt htStar_pos)⟩⟩
  have hderiv_mul : ∀ x ∈ Set.Ioi (1 : ℝ),
      HasDerivWithinAt (fun x : ℝ ↦ tStar * x) tStar (Set.Ioi 1) x := fun x _ ↦
    (by simpa using (hasDerivAt_id x).const_mul tStar :
      HasDerivAt (fun x : ℝ ↦ tStar * x) tStar x).hasDerivWithinAt
  have hinj_mul : InjOn (fun x : ℝ ↦ tStar * x) (Set.Ioi 1) :=
    fun _ _ _ _ h ↦ mul_left_cancel₀ (ne_of_gt htStar_pos) h
  have hint_γ : IntegrableOn (fun s ↦ P (γ s)) (Set.Ioi tStar) := by
    rw [← hImg, MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      hderiv_mul hinj_mul]
    exact IntegrableOn.congr_fun (hint_gt.const_mul tStar)
      (fun x hx ↦ by rw [smul_eq_mul, abs_of_pos htStar_pos, hγ_eq x (le_of_lt hx)])
      measurableSet_Ioi
  have hint_scale : ∫ s in Set.Ioi tStar, P (γ s) =
      tStar * ∫ x in Set.Ioi (1 : ℝ), P (gammaTail D β b aR x) := by
    rw [← hImg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      hderiv_mul hinj_mul, setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      rw [smul_eq_mul, abs_of_pos htStar_pos, hγ_eq x (le_of_lt hx)],
      MeasureTheory.integral_const_mul]
  have hγ_ge1 : ∀ s ≥ tStar, 1 ≤ γ s := fun s hs ↦ by
    have hx : 1 ≤ s / tStar := (one_le_div htStar_pos).mpr hs
    rw [show s = tStar * (s / tStar) by field_simp [ne_of_gt htStar_pos], hγ_eq _ hx]
    exact gammaTail_ge_one hD_pos hβ haR_nn hx
  have hPγ_anti : AntitoneOn (fun s ↦ P (γ s)) (Set.Ici tStar) := fun s₁ hs₁ s₂ hs₂ hle ↦ by
    have hx₁ : 1 ≤ s₁ / tStar := (one_le_div htStar_pos).mpr hs₁
    have hx₂ : 1 ≤ s₂ / tStar := (one_le_div htStar_pos).mpr hs₂
    refine hP_anti (hγ_ge1 s₁ hs₁) (hγ_ge1 s₂ hs₂) ?_
    rw [show s₁ = tStar * (s₁ / tStar) by field_simp [ne_of_gt htStar_pos],
      show s₂ = tStar * (s₂ / tStar) by field_simp [ne_of_gt htStar_pos],
      hγ_eq _ hx₁, hγ_eq _ hx₂]
    exact gammaTail_mono hD_pos hβ (fun j ↦ by linarith [hb1 j]) haR_nn hx₁ hx₂
      (div_le_div_of_nonneg_right hle (le_of_lt htStar_pos))
  have hdisc := (discrete_to_continuous_tail htStar hPγ_anti
    (fun s hs ↦ hP_nn _ (hγ_ge1 s hs)) (fun s hs ↦ hP_le1 _ (hγ_ge1 s hs)) hint_γ).2
  have hden_lb : tStar * optDen D β b aR ≤ ∑ i : Fin N, ((i.val + 1 : ℕ) : ℝ) * a i := by
    rw [← hunion, Finset.sum_union hdisj]
    have hR_den : tStar * ∑ j : Fin R.card, aR j * b j =
        ∑ i ∈ R, ((i.val + 1 : ℕ) : ℝ) * a i := by
      rw [Finset.mul_sum, ← hsum_emb]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp [b, aR]; field_simp [ne_of_gt htStar_pos]
    have hL_den : tStar * (D * Real.exp (-1 / (D * β))) ≤
        ∑ i ∈ L, ((i.val + 1 : ℕ) : ℝ) * a i := by
      have hj := convexOn_exp.map_sum_le (t := L) (w := fun i ↦ a i / D)
        (p := fun i ↦ -Real.log (tStar / ((i.val + 1 : ℕ) : ℝ)))
        (fun i _ ↦ div_nonneg (ha0 i) (le_of_lt hD_pos))
        (by rw [← Finset.sum_div, div_self (ne_of_gt hD_pos)]) (fun _ _ ↦ Set.mem_univ _)
      simp only [smul_eq_mul] at hj
      have harg : ∑ i ∈ L, a i / D * (-Real.log (tStar / ((i.val + 1 : ℕ) : ℝ))) =
          -1 / (D * β) := by
        have hsum_neg : ∑ i ∈ L, a i / D * (-Real.log (tStar / ((i.val + 1 : ℕ) : ℝ))) =
            -(∑ i ∈ L, a i * Real.log (tStar / ((i.val + 1 : ℕ) : ℝ))) / D := by
          rw [← Finset.sum_neg_distrib, Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        have hsum_val : ∑ i ∈ L, a i * Real.log (tStar / ((i.val + 1 : ℕ) : ℝ)) = 1 / β := by
          rw [eq_div_iff (ne_of_gt hβ), mul_comm]; exact htStar_eq
        rw [hsum_neg, hsum_val]; field_simp [ne_of_gt hD_pos, ne_of_gt hβ]
      rw [harg] at hj
      have hmul := mul_le_mul_of_nonneg_left hj (le_of_lt (mul_pos htStar_pos hD_pos))
      have hrhs : tStar * D * ∑ i ∈ L,
          a i / D * Real.exp (-Real.log (tStar / ((i.val + 1 : ℕ) : ℝ))) =
          ∑ i ∈ L, ((i.val + 1 : ℕ) : ℝ) * a i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hti_pos : (0 : ℝ) < ((i.val + 1 : ℕ) : ℝ) := by positivity
        rw [Real.exp_neg, Real.exp_log (div_pos htStar_pos hti_pos), inv_div]
        field_simp [ne_of_gt hD_pos, ne_of_gt htStar_pos]
      linarith
    dsimp [optDen]; linarith
  have hden_pos_c : 0 < tStar * optDen D β b aR :=
    mul_pos htStar_pos (optDen_pos hD_pos hb1 haR_nn)
  have hnum_nn_c : 0 ≤ tStar * optNum P D β b aR := by
    unfold optNum
    have hint_nn : 0 ≤ ∫ x in Set.Ioi (1 : ℝ), P (gammaTail D β b aR x) :=
      setIntegral_nonneg measurableSet_Ioi fun x hx ↦
        hP_nn _ (gammaTail_ge_one hD_pos hβ haR_nn (le_of_lt hx))
    nlinarith
  have hnum_ub : (Nat.floor tStar : ℝ) + ∑' m : ℕ, P (γ ((Nat.floor tStar + 1 + m : ℕ) : ℝ)) ≤
      tStar * optNum P D β b aR := by unfold optNum; linarith [hdisc, hint_scale]
  have hratio : ((Nat.floor tStar : ℝ) + ∑' m : ℕ, P (γ ((Nat.floor tStar + 1 + m : ℕ) : ℝ))) /
      (∑ i : Fin N, ((i.val + 1 : ℕ) : ℝ) * a i) ≤ optNum P D β b aR / optDen D β b aR :=
    le_trans (div_le_div₀ hnum_nn_c hnum_ub hden_pos_c hden_lb)
      (le_of_eq (mul_div_mul_left _ _ (ne_of_gt htStar_pos)))
  exact le_trans hratio
    (claim_max_point hD_pos hβ hb_mono hb1 haR_nn hD_sum hP_anti hP_nn hP_le1 hP_int)

end Papers.arxiv_2605_10031
