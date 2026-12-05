module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eren Ercan, "Ptolemaic negative type and
   the values q(6) and q(7)", arXiv:2608.20606, https://arxiv.org/abs/2608.20606. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_20606.TwoSummandAndCube
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Schur-Complement Pencil and Endpoint Principle

This module formalizes the Schur-complement pencil `(U(R), V(R), W(R), χ(R))` and the endpoint
principle (`thm:endpoint-principle`) showing that every negative interior critical point of `χ(R)`
on an interval where `U, V > 0` is a strict local maximum, from Eren Ercan, "Ptolemaic negative
type and the values q(6) and q(7)" (`arXiv:2608.20606`).

## Main declarations
- `pencilU`, `pencilV`, `pencilW`, `pencilChi`: Schur-complement pencil functions (`\eqref{eq:UR}`–
  `\eqref{eq:chiR}`).
- `schurEntry_eq_pencilU_div`, `schurEntry_eq_pencilW_div`, `partialCorr_eq_pencilChi`,
  `pencilChi_inversion`: correspondence with `schurEntry`/`partialCorr` and inversion covariance.
- `endpoint_principle_no_interior_min`, `endpoint_principle_strict_interior`,
  `endpoint_principle_min_attained`: the endpoint principle (`thm:endpoint-principle`).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2608_20606

/-! ### Schur-complement pencil and endpoint principle (`thm:endpoint-principle`) -/

/-- Numerator `U(R) = 4RY - (R + Y - A)^2` of the first diagonal Schur entry. -/
def pencilU (Y A R : ℝ) : ℝ :=
  4 * R * Y - (R + Y - A) ^ 2

theorem pencilU_def (Y A R : ℝ) : pencilU Y A R = 4 * R * Y - (R + Y - A) ^ 2 := by rfl

/-- Numerator `V(R) = 4RZ - (R + Z - B)^2` of the second diagonal Schur entry. -/
def pencilV (Z B R : ℝ) : ℝ :=
  4 * R * Z - (R + Z - B) ^ 2

theorem pencilV_def (Z B R : ℝ) : pencilV Z B R = 4 * R * Z - (R + Z - B) ^ 2 := by rfl

/-- Numerator `W(R) = 2R(Y + Z - S) - (R + Y - A)(R + Z - B)` of the off-diagonal Schur entry. -/
def pencilW (Y Z A B S R : ℝ) : ℝ :=
  2 * R * (Y + Z - S) - (R + Y - A) * (R + Z - B)

theorem pencilW_def (Y Z A B S R : ℝ) :
    pencilW Y Z A B S R = 2 * R * (Y + Z - S) - (R + Y - A) * (R + Z - B) := by rfl

/-- Normalized off-diagonal ratio `χ(R) = W(R) / √(U(R) V(R))` of the Schur pencil. -/
noncomputable def pencilChi (Y Z A B S R : ℝ) : ℝ :=
  pencilW Y Z A B S R / Real.sqrt (pencilU Y A R * pencilV Z B R)

theorem pencilChi_def (Y Z A B S R : ℝ) :
    pencilChi Y Z A B S R =
      pencilW Y Z A B S R / Real.sqrt (pencilU Y A R * pencilV Z B R) := by rfl

theorem schurEntry_eq_pencilU_div {X : Type*} [PseudoMetricSpace X] {P A₀ O : X} {q : ℝ}
    (hq0 : q ≠ 0) (hPO : 0 < dist P O) :
    schurEntry dist q P O A₀ A₀ =
      pencilU (dist P A₀ ^ q) (dist O A₀ ^ q) (dist P O ^ q) / (4 * dist P O ^ q) := by
  rw [schurEntry_def, schoenbergEntry_diag hq0, schoenbergEntry_diag hq0,
    schoenbergEntry_def, schoenbergEntry_symm q P O A₀, schoenbergEntry_def,
    dist_comm A₀ O, pencilU_def]
  have hne : dist P O ^ q ≠ 0 := (Real.rpow_pos_of_pos hPO q).ne'
  field_simp; ring

theorem schurEntry_eq_pencilW_div {X : Type*} [PseudoMetricSpace X] {P A₀ B₀ O : X} {q : ℝ}
    (hPO : 0 < dist P O) (hq0 : q ≠ 0) :
    schurEntry dist q P O A₀ B₀ =
      pencilW (dist P A₀ ^ q) (dist P B₀ ^ q) (dist O A₀ ^ q) (dist O B₀ ^ q)
        (dist A₀ B₀ ^ q) (dist P O ^ q) / (4 * dist P O ^ q) := by
  rw [schurEntry_def, schoenbergEntry_diag hq0, schoenbergEntry_def, schoenbergEntry_def,
    schoenbergEntry_symm q P O B₀, schoenbergEntry_def, dist_comm A₀ O, dist_comm B₀ O,
    pencilW_def]
  have hne : dist P O ^ q ≠ 0 := (Real.rpow_pos_of_pos hPO q).ne'
  field_simp; ring

theorem partialCorr_eq_pencilChi {X : Type*} [PseudoMetricSpace X] {A₀ B₀ P O : X} {q : ℝ}
    (hq0 : q ≠ 0) (hPO : 0 < dist P O)
    (hU : 0 ≤ pencilU (dist P A₀ ^ q) (dist O A₀ ^ q) (dist P O ^ q))
    (hV : 0 ≤ pencilV (dist P B₀ ^ q) (dist O B₀ ^ q) (dist P O ^ q)) :
    partialCorr dist q A₀ B₀ P O =
      pencilChi (dist P A₀ ^ q) (dist P B₀ ^ q) (dist O A₀ ^ q) (dist O B₀ ^ q)
        (dist A₀ B₀ ^ q) (dist P O ^ q) := by
  rw [partialCorr_def, pencilChi_def, schurEntry_eq_pencilW_div hPO hq0,
    schurEntry_eq_pencilU_div (A₀ := A₀) hq0 hPO,
    schurEntry_eq_pencilU_div (A₀ := B₀) hq0 hPO]
  have hUV_eq : pencilU (dist P B₀ ^ q) (dist O B₀ ^ q) (dist P O ^ q) =
      pencilV (dist P B₀ ^ q) (dist O B₀ ^ q) (dist P O ^ q) := by
    rw [pencilU_def, pencilV_def]
  rw [hUV_eq]
  set U := pencilU (dist P A₀ ^ q) (dist O A₀ ^ q) (dist P O ^ q)
  set V := pencilV (dist P B₀ ^ q) (dist O B₀ ^ q) (dist P O ^ q)
  have hmul : U / (4 * dist P O ^ q) * (V / (4 * dist P O ^ q)) =
      (U * V) / (4 * dist P O ^ q) ^ 2 := by ring
  rw [hmul, Real.sqrt_div (mul_nonneg hU hV), Real.sqrt_sq (by positivity)]
  have h4 : 4 * dist P O ^ q ≠ 0 := by positivity
  rw [div_div_div_cancel_right₀ h4]

theorem pencilChi_inversion {Y Z A B S R : ℝ} (hY : 0 < Y) (hZ : 0 < Z) (hR : 0 < R) :
    pencilChi Y⁻¹ Z⁻¹ (A / (Y * R)) (B / (Z * R)) (S / (Y * Z)) R⁻¹ =
      pencilChi Y Z A B S R := by
  rw [pencilChi_def, pencilChi_def, pencilU_def, pencilU_def, pencilV_def, pencilV_def,
    pencilW_def, pencilW_def]
  have hUinv : 4 * R⁻¹ * Y⁻¹ - (R⁻¹ + Y⁻¹ - A / (Y * R)) ^ 2 =
      (4 * R * Y - (R + Y - A) ^ 2) / (R * Y) ^ 2 := by
    field_simp [hY.ne', hR.ne']; ring
  have hVinv : 4 * R⁻¹ * Z⁻¹ - (R⁻¹ + Z⁻¹ - B / (Z * R)) ^ 2 =
      (4 * R * Z - (R + Z - B) ^ 2) / (R * Z) ^ 2 := by
    field_simp [hZ.ne', hR.ne']; ring
  have hWinv : 2 * R⁻¹ * (Y⁻¹ + Z⁻¹ - S / (Y * Z)) -
      (R⁻¹ + Y⁻¹ - A / (Y * R)) * (R⁻¹ + Z⁻¹ - B / (Z * R)) =
      (2 * R * (Y + Z - S) - (R + Y - A) * (R + Z - B)) / (R ^ 2 * Y * Z) := by
    field_simp [hY.ne', hZ.ne', hR.ne']; ring
  rw [hUinv, hVinv, hWinv]
  have hprod :
      ((4 * R * Y - (R + Y - A) ^ 2) / (R * Y) ^ 2) *
        ((4 * R * Z - (R + Z - B) ^ 2) / (R * Z) ^ 2) =
      ((4 * R * Y - (R + Y - A) ^ 2) * (4 * R * Z - (R + Z - B) ^ 2)) /
        (R ^ 2 * Y * Z) ^ 2 := by ring
  rw [hprod]
  set N := (4 * R * Y - (R + Y - A) ^ 2) * (4 * R * Z - (R + Z - B) ^ 2)
  set D := R ^ 2 * Y * Z
  have hD : 0 < D := by positivity
  by_cases hN : 0 ≤ N
  · rw [Real.sqrt_div hN, Real.sqrt_sq hD.le, div_div_div_cancel_right₀ hD.ne']
  · have hNlt : N < 0 := lt_of_not_ge hN
    have hdiv_nonpos : N / D ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hNlt.le (sq_nonneg D)
    rw [Real.sqrt_eq_zero_of_nonpos hdiv_nonpos, Real.sqrt_eq_zero_of_nonpos hNlt.le,
      div_zero, div_zero]

private lemma pencil_exp_identities (Y Z A B S R₀ s : ℝ)
    (hU₀ : 0 < pencilU Y A R₀) (hV₀ : 0 < pencilV Z B R₀) :
    let U₀ := pencilU Y A R₀
    let V₀ := pencilV Z B R₀
    let u₁ := R₀ / Real.sqrt U₀
    let u₂ := R₀ / Real.sqrt V₀
    let v₁ := (Y - A) / Real.sqrt U₀
    let v₂ := (Z - B) / Real.sqrt V₀
    let r := -pencilChi Y Z A B S R₀
    1 - u₁ ^ 2 * (Real.exp s - 1) - v₁ ^ 2 * (Real.exp (-s) - 1) =
        pencilU Y A (R₀ * Real.exp s) / (Real.exp s * U₀) ∧
      1 - u₂ ^ 2 * (Real.exp s - 1) - v₂ ^ 2 * (Real.exp (-s) - 1) =
        pencilV Z B (R₀ * Real.exp s) / (Real.exp s * V₀) ∧
      -r - u₁ * u₂ * (Real.exp s - 1) - v₁ * v₂ * (Real.exp (-s) - 1) =
        pencilW Y Z A B S (R₀ * Real.exp s) / (Real.exp s * Real.sqrt (U₀ * V₀)) := by
  intro U₀ V₀ u₁ u₂ v₁ v₂ r
  have hsU : Real.sqrt U₀ ≠ 0 := (Real.sqrt_pos.mpr hU₀).ne'
  have hsV : Real.sqrt V₀ ≠ 0 := (Real.sqrt_pos.mpr hV₀).ne'
  have hsUV : Real.sqrt (U₀ * V₀) = Real.sqrt U₀ * Real.sqrt V₀ :=
    Real.sqrt_mul hU₀.le V₀
  refine ⟨?_, ?_, ?_⟩
  · simp only [u₁, v₁]
    rw [eq_div_iff (mul_ne_zero (Real.exp_ne_zero s) hU₀.ne'), div_pow, div_pow,
      Real.sq_sqrt hU₀.le, Real.exp_neg]
    have hU' : U₀ ≠ 0 := hU₀.ne'
    have hexp : Real.exp s ≠ 0 := Real.exp_ne_zero s
    field_simp [hU', hexp]
    rw [pencilU_def, pencilU_def]; ring
  · simp only [u₂, v₂]
    rw [eq_div_iff (mul_ne_zero (Real.exp_ne_zero s) hV₀.ne'), div_pow, div_pow,
      Real.sq_sqrt hV₀.le, Real.exp_neg]
    have hV' : V₀ ≠ 0 := hV₀.ne'
    have hexp : Real.exp s ≠ 0 := Real.exp_ne_zero s
    field_simp [hV', hexp]
    rw [pencilV_def, pencilV_def]; ring
  · simp only [r, u₁, u₂, v₁, v₂]
    rw [pencilChi_def, Real.exp_neg, hsUV]
    rw [show pencilW Y Z A B S (R₀ * Real.exp s) =
        2 * (R₀ * Real.exp s) * (Y + Z - S) -
          (R₀ * Real.exp s + Y - A) * (R₀ * Real.exp s + Z - B) from pencilW_def _ _ _ _ _ _]
    rw [show pencilW Y Z A B S R₀ =
        2 * R₀ * (Y + Z - S) - (R₀ + Y - A) * (R₀ + Z - B) from pencilW_def _ _ _ _ _ _]
    field_simp [hsU, hsV, Real.exp_ne_zero s]
    ring

private lemma expQuad_hasDerivAt (c₀ u v s : ℝ) :
    HasDerivAt (fun t ↦ c₀ - u * (Real.exp t - 1) - v * (Real.exp (-t) - 1))
      (-u * Real.exp s + v * Real.exp (-s)) s := by
  have h1 := ((Real.hasDerivAt_exp s).sub_const 1).const_mul u
  have h2 := (((hasDerivAt_neg s).exp).sub_const 1).const_mul v
  exact (((hasDerivAt_const s c₀).sub h1).sub h2).congr_deriv (by ring)

private lemma expQuad'_hasDerivAt (u v s : ℝ) :
    HasDerivAt (fun t ↦ -u * Real.exp t + v * Real.exp (-t))
      (-u * Real.exp s - v * Real.exp (-s)) s :=
  (((Real.hasDerivAt_exp s).const_mul (-u)).add
    (((hasDerivAt_neg s).exp).const_mul v)).congr_deriv (by ring)

private lemma endpoint_principle_core (u₁ u₂ v₁ v₂ r : ℝ) (hu₁ : 0 < u₁) (hu₂ : 0 < u₂)
    (hr_pos : 0 < r) (f : ℝ → ℝ)
    (hf_eq : ∀ s : ℝ,
      let a := 1 - u₁ ^ 2 * (Real.exp s - 1) - v₁ ^ 2 * (Real.exp (-s) - 1)
      let b := 1 - u₂ ^ 2 * (Real.exp s - 1) - v₂ ^ 2 * (Real.exp (-s) - 1)
      let c := -r - u₁ * u₂ * (Real.exp s - 1) - v₁ * v₂ * (Real.exp (-s) - 1)
      0 < a → 0 < b → c < 0 → f s = c / Real.sqrt (a * b))
    (hfcrit : HasDerivAt f 0 0) :
    ∃ δs > 0, ∀ s : ℝ, |s| < δs → s ≠ 0 → f s < f 0 := by
  let a : ℝ → ℝ := fun s ↦ 1 - u₁ ^ 2 * (Real.exp s - 1) - v₁ ^ 2 * (Real.exp (-s) - 1)
  let b : ℝ → ℝ := fun s ↦ 1 - u₂ ^ 2 * (Real.exp s - 1) - v₂ ^ 2 * (Real.exp (-s) - 1)
  let c : ℝ → ℝ := fun s ↦ -r - u₁ * u₂ * (Real.exp s - 1) - v₁ * v₂ * (Real.exp (-s) - 1)
  let a' : ℝ → ℝ := fun s ↦ -u₁ ^ 2 * Real.exp s + v₁ ^ 2 * Real.exp (-s)
  let b' : ℝ → ℝ := fun s ↦ -u₂ ^ 2 * Real.exp s + v₂ ^ 2 * Real.exp (-s)
  let c' : ℝ → ℝ := fun s ↦ -(u₁ * u₂) * Real.exp s + (v₁ * v₂) * Real.exp (-s)
  let a'' : ℝ → ℝ := fun s ↦ -u₁ ^ 2 * Real.exp s - v₁ ^ 2 * Real.exp (-s)
  let b'' : ℝ → ℝ := fun s ↦ -u₂ ^ 2 * Real.exp s - v₂ ^ 2 * Real.exp (-s)
  let c'' : ℝ → ℝ := fun s ↦ -(u₁ * u₂) * Real.exp s - (v₁ * v₂) * Real.exp (-s)
  have ha_deriv : ∀ s : ℝ, HasDerivAt a (a' s) s := fun s ↦ expQuad_hasDerivAt 1 (u₁ ^ 2) (v₁ ^ 2) s
  have hb_deriv : ∀ s : ℝ, HasDerivAt b (b' s) s := fun s ↦ expQuad_hasDerivAt 1 (u₂ ^ 2) (v₂ ^ 2) s
  have hc_deriv : ∀ s : ℝ, HasDerivAt c (c' s) s :=
    fun s ↦ expQuad_hasDerivAt (-r) (u₁ * u₂) (v₁ * v₂) s
  have ha'_deriv : ∀ s : ℝ, HasDerivAt a' (a'' s) s :=
    fun s ↦ expQuad'_hasDerivAt (u₁ ^ 2) (v₁ ^ 2) s
  have hb'_deriv : ∀ s : ℝ, HasDerivAt b' (b'' s) s :=
    fun s ↦ expQuad'_hasDerivAt (u₂ ^ 2) (v₂ ^ 2) s
  have hc'_deriv : ∀ s : ℝ, HasDerivAt c' (c'' s) s :=
    fun s ↦ expQuad'_hasDerivAt (u₁ * u₂) (v₁ * v₂) s
  have ha0 : a 0 = 1 := by simp [a]
  have hb0 : b 0 = 1 := by simp [b]
  have hc0 : c 0 = -r := by simp [c]
  have ha'0 : a' 0 = -u₁ ^ 2 + v₁ ^ 2 := by simp [a']
  have hb'0 : b' 0 = -u₂ ^ 2 + v₂ ^ 2 := by simp [b']
  have hc'0 : c' 0 = -(u₁ * u₂) + v₁ * v₂ := by simp [c']
  have ha''0 : a'' 0 = -u₁ ^ 2 - v₁ ^ 2 := by simp [a'']
  have hb''0 : b'' 0 = -u₂ ^ 2 - v₂ ^ 2 := by simp [b'']
  have hc''0 : c'' 0 = -(u₁ * u₂) - v₁ * v₂ := by simp [c'']
  have ha_cont : ContinuousAt a 0 := (ha_deriv 0).continuousAt
  have hb_cont : ContinuousAt b 0 := (hb_deriv 0).continuousAt
  have hc_cont : ContinuousAt c 0 := (hc_deriv 0).continuousAt
  have hnbhd : ∀ᶠ s in nhds (0 : ℝ), 0 < a s ∧ 0 < b s ∧ c s < 0 :=
    (ha_cont.eventually (Ioi_mem_nhds (by linarith : 0 < a 0))).and
      ((hb_cont.eventually (Ioi_mem_nhds (by linarith : 0 < b 0))).and
        (hc_cont.eventually (Iio_mem_nhds (by linarith : c 0 < 0))))
  obtain ⟨δ₁, hδ₁, hδ₁_prop⟩ := Metric.eventually_nhds_iff.mp hnbhd
  let ℓ : ℝ → ℝ := fun s ↦
    Real.log (-c s) - (1 / 2 : ℝ) * Real.log (a s) - (1 / 2 : ℝ) * Real.log (b s)
  let ℓ' : ℝ → ℝ := fun s ↦
    c' s / c s - (1 / 2 : ℝ) * (a' s / a s) - (1 / 2 : ℝ) * (b' s / b s)
  have hℓ_exp : ∀ s : ℝ, 0 < a s → 0 < b s → c s < 0 →
      c s / Real.sqrt (a s * b s) = -Real.exp (ℓ s) := by
    intro s has hbs hcs
    have hnc : 0 < -c s := neg_pos.mpr hcs
    have hexp_eq : Real.exp (ℓ s) = -c s / Real.sqrt (a s * b s) := by
      simp only [ℓ, Real.exp_sub, Real.exp_log hnc]
      have hsq : Real.exp ((1 / 2 : ℝ) * Real.log (a s)) = Real.sqrt (a s) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos has, mul_comm]
      have hsqb : Real.exp ((1 / 2 : ℝ) * Real.log (b s)) = Real.sqrt (b s) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hbs, mul_comm]
      rw [hsq, hsqb, Real.sqrt_mul has.le, div_div]
    rw [hexp_eq]; ring
  have hℓ_deriv : ∀ s : ℝ, 0 < a s → 0 < b s → c s < 0 → HasDerivAt ℓ (ℓ' s) s := by
    intro s has hbs hcs
    have hc_log : HasDerivAt (fun t ↦ Real.log (-c t)) (c' s / c s) s := by
      refine ((hc_deriv s).neg.log (neg_pos.mpr hcs).ne').congr_deriv ?_
      change -(c' s) / -(c s) = c' s / c s
      rw [neg_div_neg_eq]
    have ha_log : HasDerivAt (fun t ↦ (1 / 2 : ℝ) * Real.log (a t))
        ((1 / 2 : ℝ) * (a' s / a s)) s :=
      ((ha_deriv s).log has.ne').const_mul (1 / 2 : ℝ)
    have hb_log : HasDerivAt (fun t ↦ (1 / 2 : ℝ) * Real.log (b t))
        ((1 / 2 : ℝ) * (b' s / b s)) s :=
      ((hb_deriv s).log hbs.ne').const_mul (1 / 2 : ℝ)
    exact (hc_log.sub ha_log).sub hb_log
  have hℓ'_zero : ℓ' 0 = 0 := by
    have hcomp2 : HasDerivAt (fun s ↦ -Real.exp (ℓ s)) (-Real.exp (ℓ 0) * ℓ' 0) 0 := by
      refine ((Real.hasDerivAt_exp (ℓ 0)).comp 0 (hℓ_deriv 0 (by linarith) (by linarith)
        (by linarith))).neg.congr_deriv ?_
      ring
    have hev : (fun s ↦ -Real.exp (ℓ s)) =ᶠ[nhds (0 : ℝ)] f := by
      filter_upwards [hnbhd] with s ⟨has, hbs, hcs⟩
      rw [hf_eq s has hbs hcs, hℓ_exp s has hbs hcs]
    have heq : -Real.exp (ℓ 0) * ℓ' 0 = 0 := (hcomp2.congr_of_eventuallyEq hev.symm).unique hfcrit
    have hexp_nz : -Real.exp (ℓ 0) ≠ 0 := neg_ne_zero.mpr (Real.exp_ne_zero _)
    exact mul_left_cancel₀ hexp_nz (by linarith)
  have hcrit_rel : u₁ * u₂ - v₁ * v₂ =
      (r / 2) * ((v₁ ^ 2 - u₁ ^ 2) + (v₂ ^ 2 - u₂ ^ 2)) := by
    have h0 := hℓ'_zero
    simp only [ℓ', ha0, hb0, hc0, ha'0, hb'0, hc'0] at h0
    field_simp [hr_pos.ne'] at h0 ⊢
    linarith
  let L : ℝ := u₁ ^ 2 + u₂ ^ 2 + 2 * (u₁ * u₂) / r +
    ((v₁ ^ 2 - u₁ ^ 2) - (v₂ ^ 2 - u₂ ^ 2)) ^ 2 / 4
  have hL_pos : 0 < L := by positivity
  have hℓ'_deriv : HasDerivAt ℓ' L 0 := by
    have hc_div : HasDerivAt (fun s ↦ c' s / c s)
        ((c'' 0 * c 0 - c' 0 ^ 2) / c 0 ^ 2) 0 := by
      have h := (hc'_deriv 0).fun_div (hc_deriv 0) (by linarith : c 0 ≠ 0)
      simpa only [sq] using h
    have ha_div : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (a' s / a s))
        ((1 / 2 : ℝ) * ((a'' 0 * a 0 - a' 0 ^ 2) / a 0 ^ 2)) 0 := by
      have h := ((ha'_deriv 0).fun_div (ha_deriv 0) (by linarith : a 0 ≠ 0)).const_mul (1 / 2 : ℝ)
      simpa only [sq] using h
    have hb_div : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (b' s / b s))
        ((1 / 2 : ℝ) * ((b'' 0 * b 0 - b' 0 ^ 2) / b 0 ^ 2)) 0 := by
      have h := ((hb'_deriv 0).fun_div (hb_deriv 0) (by linarith : b 0 ≠ 0)).const_mul (1 / 2 : ℝ)
      simpa only [sq] using h
    refine ((hc_div.sub ha_div).sub hb_div).congr_deriv ?_
    rw [ha0, hb0, hc0, ha'0, hb'0, hc'0, ha''0, hb''0, hc''0]
    simp only [L]
    field_simp [hr_pos.ne']
    have hsub : v₁ * v₂ = u₁ * u₂ - (r / 2) * ((v₁ ^ 2 - u₁ ^ 2) + (v₂ ^ 2 - u₂ ^ 2)) := by
      linarith
    rw [hsub]
    ring
  have hslope_pos : ∀ᶠ s in nhdsWithin (0 : ℝ) {0}ᶜ, 0 < ℓ' s / s := by
    have htend := hasDerivAt_iff_tendsto_slope.mp hℓ'_deriv
    filter_upwards [htend (Ioi_mem_nhds hL_pos)] with s hs
    simpa [slope, hℓ'_zero, vsub_eq_sub, sub_zero, smul_eq_mul, inv_mul_eq_div] using hs
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hslope_pos
  obtain ⟨δ₂, hδ₂, hδ₂_prop⟩ := hslope_pos
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs_abs hs_ne ↦ ?_⟩
  have hlt1 : |s| < δ₁ := lt_of_lt_of_le hs_abs (min_le_left _ _)
  have hlt2 : |s| < δ₂ := lt_of_lt_of_le hs_abs (min_le_right _ _)
  have hℓ_min : ℓ 0 < ℓ s := by
    have habs : ∀ t ∈ Set.uIcc 0 s, |t| < δ₁ := fun t ht ↦ by
      rcases le_total 0 s with hs0 | hs0
      · rw [Set.uIcc_of_le hs0] at ht
        rw [abs_of_nonneg ht.1]; exact lt_of_le_of_lt ht.2 (lt_of_le_of_lt (le_abs_self s) hlt1)
      · rw [Set.uIcc_of_ge hs0] at ht
        rw [abs_of_nonpos ht.2]; linarith [ht.1, neg_le_abs s]
    have hderiv_at : ∀ t ∈ Set.uIcc 0 s, HasDerivAt ℓ (ℓ' t) t := fun t ht ↦ by
      obtain ⟨has, hbs, hcs⟩ := hδ₁_prop (by simpa [Real.dist_eq] using habs t ht)
      exact hℓ_deriv t has hbs hcs
    have hcont : ContinuousOn ℓ (Set.uIcc 0 s) := fun t ht ↦
      (hderiv_at t ht).continuousAt.continuousWithinAt
    rcases lt_or_gt_of_ne hs_ne with hs_neg | hs_pos
    · obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope ℓ ℓ' hs_neg
        (by rwa [Set.uIcc_of_ge hs_neg.le] at hcont) fun t ht ↦
          hderiv_at t (Set.uIcc_of_ge hs_neg.le ▸ Set.Ioo_subset_Icc_self ht)
      have hξd : dist ξ 0 < δ₂ := by
        rw [Real.dist_eq, sub_zero, abs_of_neg hξ.2]; linarith [hξ.1, neg_abs_le s]
      have hξ_neg : ℓ' ξ < 0 := by_contra fun hge ↦ by
        push Not at hge; linarith [hδ₂_prop hξd hξ.2.ne, div_nonpos_of_nonneg_of_nonpos hge hξ.2.le]
      rw [hsl] at hξ_neg
      have hnum : ℓ 0 - ℓ s < 0 := (div_neg_iff.mp hξ_neg).elim
        (fun h ↦ absurd h.2 (not_lt.mpr (sub_pos.mpr hs_neg).le)) (fun h ↦ h.1)
      linarith
    · obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope ℓ ℓ' hs_pos
        (by rwa [Set.uIcc_of_le hs_pos.le] at hcont) fun t ht ↦
          hderiv_at t (Set.uIcc_of_le hs_pos.le ▸ Set.Ioo_subset_Icc_self ht)
      have hξd : dist ξ 0 < δ₂ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hξ.1]
        exact lt_trans hξ.2 (lt_of_le_of_lt (le_abs_self s) hlt2)
      have hξ_pos : 0 < ℓ' ξ := (div_pos_iff.mp (hδ₂_prop hξd hξ.1.ne')).elim
        (fun h ↦ h.1) (fun h ↦ absurd h.2 (not_lt.mpr hξ.1.le))
      rw [hsl] at hξ_pos
      have hnum : 0 < ℓ s - ℓ 0 := (div_pos_iff.mp hξ_pos).elim
        (fun h ↦ h.1) (fun h ↦ absurd h.2 (not_lt.mpr (sub_pos.mpr hs_pos).le))
      linarith
  obtain ⟨has, hbs, hcs⟩ := hδ₁_prop (by simpa [Real.dist_eq] using hlt1)
  rw [hf_eq s has hbs hcs, hf_eq 0 (by linarith) (by linarith) (by linarith),
    hℓ_exp s has hbs hcs, hℓ_exp 0 (by linarith) (by linarith) (by linarith)]
  exact neg_lt_neg (Real.exp_lt_exp.mpr hℓ_min)

/-- Endpoint principle (`thm:endpoint-principle`): an interior critical point of `pencilChi` with
`pencilChi < 0` on an interval where `U, V > 0` is a strict local maximum. -/
theorem endpoint_principle_no_interior_min {Y Z A B S rMin rMax R₀ : ℝ}
    (hMin : 0 < rMin) (hR₀ : R₀ ∈ Set.Ioo rMin rMax)
    (hUV : ∀ R ∈ Set.Icc rMin rMax, 0 < pencilU Y A R ∧ 0 < pencilV Z B R)
    (hneg : pencilChi Y Z A B S R₀ < 0)
    (hcrit : HasDerivAt (pencilChi Y Z A B S) 0 R₀) :
    ∃ δ > 0, ∀ R ∈ Set.Ioo (R₀ - δ) (R₀ + δ), R ≠ R₀ →
      pencilChi Y Z A B S R < pencilChi Y Z A B S R₀ := by
  have hR₀_pos : 0 < R₀ := lt_trans hMin hR₀.1
  have hU₀ : 0 < pencilU Y A R₀ := (hUV R₀ ⟨hR₀.1.le, hR₀.2.le⟩).1
  have hV₀ : 0 < pencilV Z B R₀ := (hUV R₀ ⟨hR₀.1.le, hR₀.2.le⟩).2
  let U₀ := pencilU Y A R₀
  let V₀ := pencilV Z B R₀
  let u₁ := R₀ / Real.sqrt U₀
  let u₂ := R₀ / Real.sqrt V₀
  let v₁ := (Y - A) / Real.sqrt U₀
  let v₂ := (Z - B) / Real.sqrt V₀
  let r := -pencilChi Y Z A B S R₀
  let f : ℝ → ℝ := fun s ↦ pencilChi Y Z A B S (R₀ * Real.exp s)
  have hf_eq : ∀ s : ℝ,
      let a := 1 - u₁ ^ 2 * (Real.exp s - 1) - v₁ ^ 2 * (Real.exp (-s) - 1)
      let b := 1 - u₂ ^ 2 * (Real.exp s - 1) - v₂ ^ 2 * (Real.exp (-s) - 1)
      let c := -r - u₁ * u₂ * (Real.exp s - 1) - v₁ * v₂ * (Real.exp (-s) - 1)
      0 < a → 0 < b → c < 0 → f s = c / Real.sqrt (a * b) := by
    intro s a b c _ _ _
    obtain ⟨haid, hbid, hcid⟩ := pencil_exp_identities Y Z A B S R₀ s hU₀ hV₀
    have hexp_pos : 0 < Real.exp s := Real.exp_pos s
    have hUs : pencilU Y A (R₀ * Real.exp s) = Real.exp s * U₀ * a := by
      have h : a = pencilU Y A (R₀ * Real.exp s) / (Real.exp s * U₀) := haid
      exact ((eq_div_iff (by positivity)).mp h).symm.trans (mul_comm _ _)
    have hVs : pencilV Z B (R₀ * Real.exp s) = Real.exp s * V₀ * b := by
      have h : b = pencilV Z B (R₀ * Real.exp s) / (Real.exp s * V₀) := hbid
      exact ((eq_div_iff (by positivity)).mp h).symm.trans (mul_comm _ _)
    have hWs : pencilW Y Z A B S (R₀ * Real.exp s) = Real.exp s * Real.sqrt (U₀ * V₀) * c := by
      have h : c = pencilW Y Z A B S (R₀ * Real.exp s) / (Real.exp s * Real.sqrt (U₀ * V₀)) := hcid
      exact ((eq_div_iff (by positivity)).mp h).symm.trans (mul_comm _ _)
    simp only [f, pencilChi_def, hUs, hVs, hWs]
    have hprod : (Real.exp s * U₀ * a) * (Real.exp s * V₀ * b) =
        (Real.exp s * Real.sqrt (U₀ * V₀)) ^ 2 * (a * b) := by
      rw [mul_pow, Real.sq_sqrt (mul_pos hU₀ hV₀).le]; ring
    rw [hprod, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
      mul_div_mul_left _ _ (by positivity)]
  have hfcrit : HasDerivAt f 0 0 := by
    have hinner : HasDerivAt (fun s ↦ R₀ * Real.exp s) R₀ 0 := by
      simpa using (Real.hasDerivAt_exp 0).const_mul R₀
    have hcomp := (by simpa using hcrit : HasDerivAt (pencilChi Y Z A B S) 0 (R₀ * Real.exp 0)).comp
      0 hinner
    simpa [Function.comp_def, f] using hcomp
  obtain ⟨δs, hδs, hcore⟩ := endpoint_principle_core u₁ u₂ v₁ v₂ r
    (div_pos hR₀_pos (Real.sqrt_pos.mpr hU₀)) (div_pos hR₀_pos (Real.sqrt_pos.mpr hV₀))
    (neg_pos.mpr hneg) f hf_eq hfcrit
  have hlog_ev : ∀ᶠ R in nhds R₀, |Real.log (R / R₀)| < δs ∧ 0 < R := by
    have h1 := ((continuousAt_id.div_const R₀).log (div_pos hR₀_pos hR₀_pos).ne').eventually
      (Metric.ball_mem_nhds _ hδs)
    filter_upwards [h1, Ioi_mem_nhds hR₀_pos] with R hR1 hR2
    simp only [id_eq, div_self hR₀_pos.ne', Real.log_one, Real.dist_eq, sub_zero] at hR1
    exact ⟨hR1, hR2⟩
  obtain ⟨δ, hδ_pos, hδ_prop⟩ := Metric.eventually_nhds_iff.mp hlog_ev
  refine ⟨δ, hδ_pos, fun R hR hRne ↦ ?_⟩
  have hR_dist : dist R R₀ < δ := by
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hR.1], by linarith [hR.2]⟩
  obtain ⟨hs_abs, hR_pos⟩ := hδ_prop hR_dist
  set s := Real.log (R / R₀)
  have hs_ne : s ≠ 0 := fun hs0 ↦ hRne <| (div_eq_one_iff_eq hR₀_pos.ne').mp <| by
    rw [← Real.exp_log (div_pos hR_pos hR₀_pos)]
    change Real.exp s = 1; rw [hs0, Real.exp_zero]
  have hR_eq : R₀ * Real.exp s = R := by
    rw [Real.exp_log (div_pos hR_pos hR₀_pos)]; field_simp [hR₀_pos.ne']
  simpa [f, hR_eq] using hcore s hs_abs hs_ne

private lemma pencilChi_continuousAt_diff (Y Z A B S x : ℝ)
    (hU : 0 < pencilU Y A x) (hV : 0 < pencilV Z B x) :
    ContinuousAt (pencilChi Y Z A B S) x ∧ DifferentiableAt ℝ (pencilChi Y Z A B S) x := by
  have hchi : pencilChi Y Z A B S = fun t ↦
      (2 * t * (Y + Z - S) - (t + Y - A) * (t + Z - B)) /
        Real.sqrt ((4 * t * Y - (t + Y - A) ^ 2) * (4 * t * Z - (t + Z - B) ^ 2)) :=
    funext fun t ↦ by rw [pencilChi_def, pencilU_def, pencilV_def, pencilW_def]
  rw [pencilU_def] at hU; rw [pencilV_def] at hV
  have hUV : (4 * x * Y - (x + Y - A) ^ 2) * (4 * x * Z - (x + Z - B) ^ 2) ≠ 0 :=
    (mul_pos hU hV).ne'
  have hsq : Real.sqrt ((4 * x * Y - (x + Y - A) ^ 2) * (4 * x * Z - (x + Z - B) ^ 2)) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos hU hV)).ne'
  rw [hchi]
  exact ⟨by fun_prop (disch := exact hsq), by fun_prop (disch := first | exact hsq | exact hUV)⟩

/-- Strict interior bound for the endpoint principle (`thm:endpoint-principle`): on a compact
interval where `U, V > 0`, any interior point with `pencilChi < 0` lies strictly above the minimum
of the two endpoint values. -/
theorem endpoint_principle_strict_interior {Y Z A B S rMin rMax : ℝ}
    (hMin : 0 < rMin) (hr : rMin < rMax)
    (hUV : ∀ R ∈ Set.Icc rMin rMax, 0 < pencilU Y A R ∧ 0 < pencilV Z B R)
    {R : ℝ} (hR : R ∈ Set.Ioo rMin rMax) (hneg : pencilChi Y Z A B S R < 0) :
    min (pencilChi Y Z A B S rMin) (pencilChi Y Z A B S rMax) < pencilChi Y Z A B S R := by
  by_contra hle
  push Not at hle
  have hcont : ContinuousOn (pencilChi Y Z A B S) (Set.Icc rMin rMax) := fun x hx ↦
    (pencilChi_continuousAt_diff Y Z A B S x (hUV x hx).1 (hUV x hx).2).1.continuousWithinAt
  obtain ⟨R₀, hR₀_mem, hR₀_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨rMin, Set.left_mem_Icc.mpr hr.le⟩ hcont
  have hRstar : ∃ Rstar ∈ Set.Ioo rMin rMax,
      pencilChi Y Z A B S Rstar < 0 ∧ IsMinOn (pencilChi Y Z A B S) (Set.Icc rMin rMax) Rstar := by
    by_cases hleft : R₀ = rMin
    · subst hleft
      have heq := le_antisymm (le_trans hle (min_le_left _ _)) (hR₀_min ⟨hR.1.le, hR.2.le⟩)
      exact ⟨R, hR, hneg, fun x hx ↦ by rw [heq]; exact hR₀_min hx⟩
    by_cases hright : R₀ = rMax
    · subst hright
      have heq := le_antisymm (le_trans hle (min_le_right _ _)) (hR₀_min ⟨hR.1.le, hR.2.le⟩)
      exact ⟨R, hR, hneg, fun x hx ↦ by rw [heq]; exact hR₀_min hx⟩
    exact ⟨R₀, ⟨lt_of_le_of_ne hR₀_mem.1 (Ne.symm hleft), lt_of_le_of_ne hR₀_mem.2 hright⟩,
      lt_of_le_of_lt (hR₀_min ⟨hR.1.le, hR.2.le⟩) hneg, hR₀_min⟩
  obtain ⟨Rstar, hRstar_oo, hRstar_neg, hRstar_min⟩ := hRstar
  have hdiff := (pencilChi_continuousAt_diff Y Z A B S Rstar
    (hUV Rstar ⟨hRstar_oo.1.le, hRstar_oo.2.le⟩).1
    (hUV Rstar ⟨hRstar_oo.1.le, hRstar_oo.2.le⟩).2).2
  have hcrit : HasDerivAt (pencilChi Y Z A B S) 0 Rstar := by
    rw [← (hRstar_min.isLocalMin (Icc_mem_nhds hRstar_oo.1 hRstar_oo.2)).deriv_eq_zero]
    exact hdiff.hasDerivAt
  obtain ⟨δ, hδ, hmax⟩ := endpoint_principle_no_interior_min hMin hRstar_oo hUV hRstar_neg hcrit
  let R' := Rstar + min (δ / 2) ((rMax - Rstar) / 2)
  have hpos : 0 < min (δ / 2) ((rMax - Rstar) / 2) :=
    lt_min (half_pos hδ) (half_pos (sub_pos.mpr hRstar_oo.2))
  have hlt := hmax R' ⟨by linarith [min_le_left (δ / 2) ((rMax - Rstar) / 2)],
    by linarith [min_le_left (δ / 2) ((rMax - Rstar) / 2)]⟩ (by linarith)
  have hge : pencilChi Y Z A B S Rstar ≤ pencilChi Y Z A B S R' :=
    hRstar_min ⟨by linarith [hRstar_oo.1],
      by linarith [hRstar_oo.2, min_le_right (δ / 2) ((rMax - Rstar) / 2)]⟩
  linarith

/-- Endpoint principle (`thm:endpoint-principle`): on a compact interval where `U, V > 0`, every
negative value of `pencilChi` is bounded below by the minimum of the two endpoint values. -/
theorem endpoint_principle_min_attained {Y Z A B S rMin rMax : ℝ}
    (hMin : 0 < rMin) (hr : rMin < rMax)
    (hUV : ∀ R ∈ Set.Icc rMin rMax, 0 < pencilU Y A R ∧ 0 < pencilV Z B R)
    {R : ℝ} (hR : R ∈ Set.Icc rMin rMax) (hneg : pencilChi Y Z A B S R < 0) :
    min (pencilChi Y Z A B S rMin) (pencilChi Y Z A B S rMax) ≤ pencilChi Y Z A B S R := by
  by_cases h1 : R = rMin
  · subst h1; exact min_le_left _ _
  by_cases h2 : R = rMax
  · subst h2; exact min_le_right _ _
  exact (endpoint_principle_strict_interior hMin hr hUV
    ⟨lt_of_le_of_ne hR.1 (Ne.symm h1), lt_of_le_of_ne hR.2 h2⟩ hneg).le

end Papers.arxiv_2608_20606
