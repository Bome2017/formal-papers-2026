module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diksha Rani Bansal, Bibekananda Maji, "An
   extension of Ramanujan-Guinand identity for the Dedekind zeta function and a new formula for
   $\zeta_\mathbb{F}(2)$ and $\zeta_\mathbb{F}(2m+1)$", arXiv:2608.07094,
   https://arxiv.org/abs/2608.07094. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07094.Defs
public import Papers.arxiv_2608_07094.SteenKernel
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.ComplexMellin

import PaperLib.Analysis.LaplaceTransform.BromwichRieszKernel
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Complex.Rectangle
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Basic
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.StarConvex
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Number-Field Ramanujan–Guinand Identity (Theorem 2.1 and Corollary 2.3)

Formalization of the number-field Steen series $S_{\mathbb{F}, z}$, its Mellin–Barnes vertical
integral representation (Eq. 4.3), the four-pole rectangular contour shift and residue
computation at $\{0, 1, -z, 1 - z\}$ (Eqs. 4.4–4.9), Theorem 2.1 (`guinandIotaLog_eq` and
`guinandIota_eq`), and Corollary 2.3 (`ramanujanGuinandLHS_eq`) from Bansal and Maji
(`arXiv:2608.07094v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_07094.fieldSteenSeriesLog`, `fieldSteenSeries`,
  `fieldSteenSeries_eq_fieldSteenSeriesLog`: logarithmic-chart and principal-branch series
  $S_{\mathbb{F}, z}$ (Eq. 4.1).
* `Papers.arxiv_2608_07094.summable_norm_fieldSteenSeriesLog`,
  `summable_fieldSteenSeriesLog`, `exists_norm_fieldSteenSeriesLog_le_exp_neg_mul`: absolute
  convergence on $|\mathrm{Im}(u)| < \pi d / 2$ and uniform exponential decay as
  $\mathrm{Re}(u) \to +\infty$.
* `Papers.arxiv_2608_07094.verticalIntegrable_completedZetaOmega_mul_exp`,
  `fieldSteenSeries_eq_verticalLineIntegral`: vertical integrability off the four poles and
  Mellin–Barnes integral representation (Eq. 4.3).
* `Papers.arxiv_2608_07094.guinandResidueLog`, `verticalLineIntegral_omegaProd_sub_eq`:
  four-pole rectangular residue theorem and horizontal limit as $T \to +\infty$ (Eqs. 4.4–4.9).
* `Papers.arxiv_2608_07094.guinandIotaLog`, `guinandIota`, `guinandIota_eq_guinandIotaLog`,
  `guinandIotaLog_eq`, `guinandIota_eq`: Theorem 2.1.
* `Papers.arxiv_2608_07094.ramanujanGuinandLHS`, `guinandIota_rat_eq_ramanujanGuinandLHS`,
  `ramanujanGuinandLHS_eq`: Corollary 2.3.

## Source correspondence

* Section 4 (`arXiv:2608.07094v1`): `\label{Defn of S}`,
  `\label{For S(1/x)}`.
* Section 2 (`arXiv:2608.07094v1`): Theorem 2.1, Corollary 2.3.

## Formalization Notes

* Theorem 2.1 states `\label{main eqn}` on $x \neq 0$,
  $|\mathrm{Arg}(x)| < \pi d / 2$ for arbitrary $z \in \mathbb{C}$. As in Lemma 3.2, for $d \ge 2$
  and $\mathrm{Re}(x) \le 0$ the principal logarithm of $(\pi^d n x / D)^2$ crosses the
  negative-real branch cut, so the direct transformation holds on $\mathrm{Re}(x) > 0$
  (`guinandIota_eq`) and on the universal cover $|\mathrm{Im}(u)| < \pi d / 2$
  (`guinandIotaLog_eq`). Moreover $\Omega_{\mathbb{F}}(\pm z)$ has simple poles at
  $z \in \{0, 1, -1\}$, which are handled by taking limits in `SpecialCases`.
-/

public section

open Asymptotics Complex Filter MeasureTheory NumberField NumberField.InfinitePlace Set
  TauCeti TauCeti.Contour TauCeti.LFunctions
open scoped Topology

namespace Papers.arxiv_2608_07094

section FieldSteenSeries

variable (F : Type*) [Field F] [NumberField F]

/-! ### Part 1: Steen Series $S_{\mathbb{F}, z}$ and Mellin–Barnes Integral (Eqs. 4.1–4.3) -/

/-- Logarithmic-chart Steen series $S_{\mathbb{F}, z}(e^u)$ (Eq. 4.1). -/
noncomputable def fieldSteenSeriesLog (z u : ℂ) : ℂ :=
  ∑' n : ℕ, if n = 0 then 0 else
    fieldDivisorSum F (-z) n * steenVFLog F z
      (2 * ((Real.log (Real.pi ^ Module.finrank ℚ F * (n : ℝ) / (absDiscr F : ℝ)) : ℂ) + u))

/-- Function-level unfolding equation for `fieldSteenSeriesLog`. -/
theorem fieldSteenSeriesLog_def :
    fieldSteenSeriesLog F = fun z u ↦ ∑' n : ℕ, if n = 0 then 0 else
      fieldDivisorSum F (-z) n * steenVFLog F z
        (2 * ((Real.log (Real.pi ^ Module.finrank ℚ F * (n : ℝ) / (absDiscr F : ℝ)) : ℂ) +
          u)) := by
  rfl

/-- Pointwise evaluation equation for `fieldSteenSeriesLog`. -/
@[simp]
theorem fieldSteenSeriesLog_apply (z u : ℂ) :
    fieldSteenSeriesLog F z u = ∑' n : ℕ, if n = 0 then 0 else
      fieldDivisorSum F (-z) n * steenVFLog F z
        (2 * ((Real.log (Real.pi ^ Module.finrank ℚ F * (n : ℝ) / (absDiscr F : ℝ)) : ℂ) +
          u)) := by
  rfl

/-- Principal-branch Steen series $S_{\mathbb{F}, z}(x)$ (Eq. 4.1). -/
noncomputable def fieldSteenSeries (z x : ℂ) : ℂ :=
  ∑' n : ℕ, if n = 0 then 0 else
    fieldDivisorSum F (-z) n *
      steenVF F z (((Real.pi ^ Module.finrank ℚ F * (n : ℂ) * x / (absDiscr F : ℂ)) ^ 2))

/-- Function-level unfolding equation for `fieldSteenSeries`. -/
theorem fieldSteenSeries_def :
    fieldSteenSeries F = fun z x ↦ ∑' n : ℕ, if n = 0 then 0 else
      fieldDivisorSum F (-z) n *
        steenVF F z (((Real.pi ^ Module.finrank ℚ F * (n : ℂ) * x / (absDiscr F : ℂ)) ^ 2)) := by
  rfl

/-- Pointwise evaluation equation for `fieldSteenSeries`. -/
@[simp]
theorem fieldSteenSeries_apply (z x : ℂ) :
    fieldSteenSeries F z x = ∑' n : ℕ, if n = 0 then 0 else
      fieldDivisorSum F (-z) n *
        steenVF F z (((Real.pi ^ Module.finrank ℚ F * (n : ℂ) * x / (absDiscr F : ℂ)) ^ 2)) := by
  rfl

/-- On $\mathrm{Re}(x) > 0$, `fieldSteenSeries F z x = fieldSteenSeriesLog F z (Complex.log x)`. -/
theorem fieldSteenSeries_eq_fieldSteenSeriesLog (z : ℂ) {x : ℂ} (hx : 0 < x.re) :
    fieldSteenSeries F z x = fieldSteenSeriesLog F z (Complex.log x) := by
  rw [fieldSteenSeries_apply, fieldSteenSeriesLog_apply]
  refine tsum_congr fun n ↦ ?_
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte]
    have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
    have hc_pos : 0 < Real.pi ^ Module.finrank ℚ F * (n : ℝ) / (absDiscr F : ℝ) :=
      div_pos (mul_pos (pow_pos Real.pi_pos _) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)))
        (Nat.cast_pos.mpr (absDiscr_pos F))
    have hre :
        0 < (((Real.pi ^ Module.finrank ℚ F * (n : ℝ) / (absDiscr F : ℝ) : ℝ) : ℂ) * x).re := by
      rw [Complex.re_ofReal_mul]; exact mul_pos hc_pos hx
    have harg_eq : (Real.pi ^ Module.finrank ℚ F * (n : ℂ) * x / (absDiscr F : ℂ)) =
        ((Real.pi ^ Module.finrank ℚ F * (n : ℝ) / (absDiscr F : ℝ) : ℝ) : ℂ) * x := by
      push_cast; ring
    rw [harg_eq, steenVF_sq_eq_steenVFLog F z hre, Complex.log_ofReal_mul hc_pos hx0]

private lemma exists_norm_fieldDivisorSum_neg_le {R : ℝ} (hR : 0 ≤ R) :
    ∃ C > 0, ∀ z : ℂ, ‖z‖ ≤ R → ∀ n : ℕ, 1 ≤ n →
      ‖fieldDivisorSum F (-z) n‖ ≤ C * (n : ℝ) ^ (R + 1) := by
  obtain ⟨C₁, hC₁_pos, hO⟩ := (fieldDivisorSum_isBigO_rpow_max F (R : ℂ) zero_lt_one).exists_pos
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (isBigOWith_iff.mp hO)
  have hS_nn : 0 ≤ ∑ k ∈ Finset.range N₀, ‖fieldDivisorSum F (R : ℂ) k‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  set C : ℝ := C₁ + (∑ k ∈ Finset.range N₀, ‖fieldDivisorSum F (R : ℂ) k‖) + 1
  have hC_pos : 0 < C := by linarith
  refine ⟨C, hC_pos, fun z hz n hn ↦ ?_⟩
  have hzre : (-z).re ≤ R := by
    rw [Complex.neg_re]; exact (neg_le_abs z.re).trans ((Complex.abs_re_le_norm z).trans hz)
  have hle_R : ‖fieldDivisorSum F (-z) n‖ ≤ ‖fieldDivisorSum F (R : ℂ) n‖ := by
    rw [fieldDivisorSum_apply]
    refine (norm_sum_le _ _).trans ((?_ : _ ≤ (fieldDivisorSum F (R : ℂ) n).re).trans
      (Complex.re_le_norm _))
    rw [fieldDivisorSum_apply, Complex.re_sum]
    refine Finset.sum_le_sum fun d hd ↦ ?_
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_mem_divisors hd)
    have hdpos : (0 : ℝ) < (d : ℝ) := by linarith
    have hL : ‖(dedekindZetaCoeff F d : ℂ) * (dedekindZetaCoeff F (n / d) : ℂ) *
          (d : ℂ) ^ (-z)‖ =
        (dedekindZetaCoeff F d : ℝ) * (dedekindZetaCoeff F (n / d) : ℝ) *
          (d : ℝ) ^ (-z).re := by
      rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
        ← Complex.ofReal_natCast d, Complex.norm_cpow_eq_rpow_re_of_pos hdpos]
    have hR : ((dedekindZetaCoeff F d : ℂ) * (dedekindZetaCoeff F (n / d) : ℂ) *
          (d : ℂ) ^ (R : ℂ)).re =
        (dedekindZetaCoeff F d : ℝ) * (dedekindZetaCoeff F (n / d) : ℝ) * (d : ℝ) ^ R := by
      rw [← Complex.ofReal_natCast d, ← Complex.ofReal_cpow hdpos.le, ← Complex.ofReal_natCast,
        ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hL, hR]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd1 hzre) (by positivity)
  refine hle_R.trans ?_
  rcases le_or_gt N₀ n with hge | hlt
  · have h := hN₀ n hge
    rw [Complex.ofReal_re, max_eq_left hR,
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith)
      (Real.rpow_nonneg (Nat.cast_nonneg n) _))
  · have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (R + 1) :=
      Real.one_le_rpow (Nat.one_le_cast.mpr hn) (by linarith)
    have hsingle : ‖fieldDivisorSum F (R : ℂ) n‖ ≤
        ∑ k ∈ Finset.range N₀, ‖fieldDivisorSum F (R : ℂ) k‖ :=
      Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hlt)
    calc ‖fieldDivisorSum F (R : ℂ) n‖ ≤ C := by linarith
      _ = C * 1 := (mul_one C).symm
      _ ≤ C * (n : ℝ) ^ (R + 1) := mul_le_mul_of_nonneg_left h1 hC_pos.le

private lemma exists_norm_fieldSteenTerm_le {R α θ : ℝ} (hR : 0 ≤ R)
    (hθ : θ < Real.pi * (Module.finrank ℚ F : ℝ) / 2) :
    ∃ K > 0, ∃ c : ℝ, α ≤ 2 * c ∧ R + 1 - 2 * c ≤ -3 ∧
      ∀ z : ℂ, ‖z‖ ≤ R → ∀ u : ℂ, |u.im| ≤ θ → ∀ n : ℕ, 1 ≤ n →
        ‖fieldDivisorSum F (-z) n * steenVFLog F z
            (2 * ((Real.log (Real.pi ^ Module.finrank ℚ F * (n : ℝ) / (absDiscr F : ℝ)) : ℂ) +
              u))‖ ≤
          K * (n : ℝ) ^ (R + 1 - 2 * c) * Real.exp (-2 * c * u.re) := by
  let θ' : ℝ := max θ 0
  have hθ' : 2 * θ' < Real.pi * (Module.finrank ℚ F : ℝ) := by
    have hd_pos : 0 < Real.pi * (Module.finrank ℚ F : ℝ) / 2 :=
      div_pos (mul_pos Real.pi_pos (Nat.cast_pos.mpr Module.finrank_pos)) two_pos
    linarith [max_lt hθ hd_pos]
  let c : ℝ := max (R / 2 + 2) (α / 2 + 1)
  have hc_z : R / 2 < c := by linarith [le_max_left (R / 2 + 2) (α / 2 + 1)]
  have hc_α : α ≤ 2 * c := by linarith [le_max_right (R / 2 + 2) (α / 2 + 1)]
  have hc_R : R + 1 - 2 * c ≤ -3 := by linarith [le_max_left (R / 2 + 2) (α / 2 + 1)]
  obtain ⟨Cd, _, hCd⟩ := exists_norm_fieldDivisorSum_neg_le F hR
  obtain ⟨Mv, hMv_pos, hMv⟩ := exists_norm_steenVFLog_le_of_norm_z_le F hc_z hθ'
  let α₀ : ℝ := Real.pi ^ Module.finrank ℚ F / (absDiscr F : ℝ)
  have hα₀ : 0 < α₀ := div_pos (pow_pos Real.pi_pos _) (Nat.cast_pos.mpr (absDiscr_pos F))
  refine ⟨Cd * Mv * α₀ ^ (-2 * c), by positivity, c, hc_α, hc_R, fun z hz u hu n hn ↦ ?_⟩
  let w : ℂ :=
    2 * ((Real.log (Real.pi ^ Module.finrank ℚ F * (n : ℝ) / (absDiscr F : ℝ)) : ℂ) + u)
  have hw_im : |w.im| ≤ 2 * θ' := by
    rw [show w.im = 2 * u.im by simp [w], abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (hu.trans (le_max_left _ _)) zero_le_two
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog_eq : Real.log (Real.pi ^ Module.finrank ℚ F * (n : ℝ) / (absDiscr F : ℝ)) =
      Real.log α₀ + Real.log (n : ℝ) := by
    rw [← Real.log_mul hα₀.ne' hn_pos.ne']; congr 1; dsimp only [α₀]; ring
  have hw_re : w.re = 2 * (Real.log α₀ + Real.log (n : ℝ) + u.re) := by
    rw [show w.re = 2 * (Real.log (Real.pi ^ Module.finrank ℚ F * (n : ℝ) / (absDiscr F : ℝ)) +
      u.re) by simp [w], hlog_eq]
  have hexp_split : Real.exp (-c * w.re) =
      α₀ ^ (-2 * c) * (n : ℝ) ^ (-2 * c) * Real.exp (-2 * c * u.re) := by
    rw [hw_re, show -c * (2 * (Real.log α₀ + Real.log (n : ℝ) + u.re)) =
        (-2 * c) * Real.log α₀ + (-2 * c) * Real.log (n : ℝ) + (-2 * c * u.re) by ring,
      Real.exp_add, Real.exp_add, Real.rpow_def_of_pos hα₀, Real.rpow_def_of_pos hn_pos,
      mul_comm (Real.log α₀), mul_comm (Real.log (n : ℝ))]
  have hprod_rpow : (n : ℝ) ^ (R + 1) * (n : ℝ) ^ (-2 * c) = (n : ℝ) ^ (R + 1 - 2 * c) := by
    rw [← Real.rpow_add hn_pos]; congr 1; ring
  rw [norm_mul]
  calc ‖fieldDivisorSum F (-z) n‖ * ‖steenVFLog F z w‖
      ≤ (Cd * (n : ℝ) ^ (R + 1)) * (Mv * Real.exp (-c * w.re)) :=
        mul_le_mul (hCd z hz n hn) (hMv z hz w hw_im) (norm_nonneg _) (by positivity)
    _ = Cd * Mv * α₀ ^ (-2 * c) * ((n : ℝ) ^ (R + 1) * (n : ℝ) ^ (-2 * c)) *
          Real.exp (-2 * c * u.re) := by rw [hexp_split]; ring
    _ = Cd * Mv * α₀ ^ (-2 * c) * (n : ℝ) ^ (R + 1 - 2 * c) * Real.exp (-2 * c * u.re) := by
        rw [hprod_rpow]

/-- Absolute convergence of `fieldSteenSeriesLog F z u` on $|\mathrm{Im}(u)| < \pi d / 2$. -/
theorem summable_norm_fieldSteenSeriesLog (z : ℂ) {u : ℂ}
    (hu : |u.im| < Real.pi * (Module.finrank ℚ F : ℝ) / 2) :
    Summable (fun n : ℕ ↦ ‖if n = 0 then 0 else
      fieldDivisorSum F (-z) n * steenVFLog F z
        (2 * ((Real.log (Real.pi ^ Module.finrank ℚ F * (n : ℝ) / (absDiscr F : ℝ)) : ℂ) +
          u))‖) := by
  obtain ⟨K, hK_pos, c, _, hc_R, hbd⟩ :=
    exists_norm_fieldSteenTerm_le F (R := ‖z‖) (α := 0) (θ := |u.im|) (norm_nonneg z) hu
  have hsum_rpow : Summable (fun n : ℕ ↦ (n : ℝ) ^ (‖z‖ + 1 - 2 * c)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  refine (hsum_rpow.mul_left (K * Real.exp (-2 * c * u.re))).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn; simp only [↓reduceIte, norm_zero]; positivity
  · simp only [hn, ↓reduceIte]
    exact (hbd z le_rfl u le_rfl n (Nat.pos_of_ne_zero hn)).trans_eq (by ring)

/-- Convergence of `fieldSteenSeriesLog F z u` on $|\mathrm{Im}(u)| < \pi d / 2$. -/
theorem summable_fieldSteenSeriesLog (z : ℂ) {u : ℂ}
    (hu : |u.im| < Real.pi * (Module.finrank ℚ F : ℝ) / 2) :
    Summable (fun n : ℕ ↦ if n = 0 then 0 else
      fieldDivisorSum F (-z) n * steenVFLog F z
        (2 * ((Real.log (Real.pi ^ Module.finrank ℚ F * (n : ℝ) / (absDiscr F : ℝ)) : ℂ) +
          u))) :=
  (summable_norm_fieldSteenSeriesLog F z hu).of_norm

/-- Uniform exponential decay of `fieldSteenSeriesLog F z u` for `‖z‖ ≤ R`, `|u.im| ≤ θ`, and
`0 ≤ u.re`. -/
theorem exists_norm_fieldSteenSeriesLog_le_exp_neg_mul {R α θ : ℝ} (hR : 0 ≤ R)
    (hθ : θ < Real.pi * (Module.finrank ℚ F : ℝ) / 2) :
    ∃ M > 0, ∀ z : ℂ, ‖z‖ ≤ R → ∀ u : ℂ, |u.im| ≤ θ → 0 ≤ u.re →
      ‖fieldSteenSeriesLog F z u‖ ≤ M * Real.exp (-α * u.re) := by
  obtain ⟨K, hK_pos, c, hc_α, hc_R, hbd⟩ :=
    exists_norm_fieldSteenTerm_le F (R := R) (α := α) (θ := θ) hR hθ
  have hsum_rpow : Summable (fun n : ℕ ↦ (n : ℝ) ^ (R + 1 - 2 * c)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  let S₀ : ℝ := ∑' n : ℕ, (n : ℝ) ^ (R + 1 - 2 * c)
  have hS₀_nn : 0 ≤ S₀ := tsum_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine ⟨K * S₀ + 1, by positivity, fun z hz u hu_im hu_re ↦ ?_⟩
  have hsumm := summable_norm_fieldSteenSeriesLog F z (hu_im.trans_lt hθ)
  have hterm : ∀ n : ℕ, ‖if n = 0 then 0 else
        fieldDivisorSum F (-z) n * steenVFLog F z
          (2 * ((Real.log (Real.pi ^ Module.finrank ℚ F * (n : ℝ) / (absDiscr F : ℝ)) : ℂ) +
            u))‖ ≤
      (K * Real.exp (-2 * c * u.re)) * (n : ℝ) ^ (R + 1 - 2 * c) := fun n ↦ by
    by_cases hn : n = 0
    · subst hn; simp only [↓reduceIte, norm_zero]; positivity
    · simp only [hn, ↓reduceIte]
      exact (hbd z hz u hu_im n (Nat.pos_of_ne_zero hn)).trans_eq (by ring)
  have htsum_le : ‖fieldSteenSeriesLog F z u‖ ≤ K * S₀ * Real.exp (-2 * c * u.re) := by
    rw [fieldSteenSeriesLog_apply]
    refine (norm_tsum_le_tsum_norm hsumm).trans
      ((hsumm.tsum_le_tsum hterm (hsum_rpow.mul_left _)).trans_eq ?_)
    rw [tsum_mul_left]; dsimp only [S₀]; ring
  have hexp_le : Real.exp (-2 * c * u.re) ≤ Real.exp (-α * u.re) :=
    Real.exp_le_exp.mpr (by nlinarith)
  calc ‖fieldSteenSeriesLog F z u‖ ≤ K * S₀ * Real.exp (-2 * c * u.re) := htsum_le
    _ ≤ K * S₀ * Real.exp (-α * u.re) :=
        mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hK_pos.le hS₀_nn)
    _ ≤ (K * S₀ + 1) * Real.exp (-α * u.re) := by
        have := Real.exp_pos (-α * u.re); nlinarith

private lemma integrable_exp_neg_mul_abs {η : ℝ} (hη : 0 < η) :
    Integrable (fun t : ℝ ↦ Real.exp (-η * |t|)) volume := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact ((integrableOn_exp_mul_Iic hη 0).congr_fun
    (fun _ ht ↦ by rw [abs_of_nonpos ht, mul_neg, neg_mul, neg_neg]) measurableSet_Iic).union
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hη) 0).congr_fun
      (fun _ ht ↦ by simp [abs_of_pos ht]) measurableSet_Ioi)

private lemma exists_norm_Gamma_single_le {c : ℝ} (w : ℂ) (hc : -w.re < c) {δ : ℝ}
    (hδ : δ < Real.pi / 2) :
    ∃ M > 0, ∀ t : ℝ, ‖Complex.Gamma ((c : ℂ) + (t : ℂ) * Complex.I + w)‖ ≤
      M * Real.exp (-δ * |t|) := by
  obtain ⟨M, hM_pos, hM⟩ := Complex.exists_norm_prod_Gamma_le_exp_neg_mul
    (a := ({w} : Multiset ℂ)) (Multiset.singleton_ne_zero w)
    (fun z hz ↦ by simpa [Multiset.mem_singleton.mp hz] using hc) le_rfl (by simpa using hδ)
  exact ⟨M, hM_pos, fun t ↦ by simpa using hM c (left_mem_Icc.mpr le_rfl) t⟩

private lemma continuous_completedZetaOmega_mul_exp {z : ℂ} {a : ℝ}
    (ha0 : a ≠ 0) (ha1 : a ≠ 1) (haz : a ≠ -z.re) (haz1 : a ≠ 1 - z.re) (u : ℂ) :
    Continuous (fun y : ℝ ↦
      completedZetaOmega F ((a : ℂ) + (y : ℂ) * Complex.I) *
        completedZetaOmega F ((a : ℂ) + (y : ℂ) * Complex.I + z) *
        Complex.exp (-((a : ℂ) + (y : ℂ) * Complex.I) * u)) := by
  rw [continuous_iff_continuousAt]; intro y
  let s : ℂ := (a : ℂ) + (y : ℂ) * Complex.I
  have hs0 : s ≠ 0 := fun h ↦ ha0 (by simpa [s] using congrArg Complex.re h)
  have hs1 : s ≠ 1 := fun h ↦ ha1 (by simpa [s] using congrArg Complex.re h)
  have hsz0 : s + z ≠ 0 := fun h ↦ haz (by
    have := congrArg Complex.re h; simp [s] at this; linarith)
  have hsz1 : s + z ≠ 1 := fun h ↦ haz1 (by
    have := congrArg Complex.re h; simp [s] at this; linarith)
  have hs_cont : ContinuousAt (fun t : ℝ ↦ (a : ℂ) + (t : ℂ) * Complex.I) y :=
    (by fun_prop : Continuous fun t : ℝ ↦ (a : ℂ) + (t : ℂ) * Complex.I).continuousAt
  have h1 : ContinuousAt
      (fun t : ℝ ↦ completedZetaOmega F ((a : ℂ) + (t : ℂ) * Complex.I)) y :=
    ContinuousAt.comp (g := completedZetaOmega F)
      (f := fun t : ℝ ↦ (a : ℂ) + (t : ℂ) * Complex.I)
      (analyticOnNhd_completedZetaOmega F s (by simp [hs0, hs1])).continuousAt hs_cont
  have h2 : ContinuousAt
      (fun t : ℝ ↦ completedZetaOmega F ((a : ℂ) + (t : ℂ) * Complex.I + z)) y :=
    ContinuousAt.comp (g := completedZetaOmega F)
      (f := fun t : ℝ ↦ (a : ℂ) + (t : ℂ) * Complex.I + z)
      (analyticOnNhd_completedZetaOmega F (s + z) (by simp [hsz0, hsz1])).continuousAt
      (hs_cont.add continuousAt_const)
  have h3 : ContinuousAt (fun t : ℝ ↦ Complex.exp (-((a : ℂ) + (t : ℂ) * Complex.I) * u)) y :=
    (by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (-((a : ℂ) + (t : ℂ) * Complex.I) * u)).continuousAt
  exact (h1.mul h2).mul h3

private lemma exists_norm_omegaProd_strip_le {a₀ b₀ : ℝ} (_hab : a₀ ≤ b₀) (z : ℂ) {u : ℂ}
    (hu : |u.im| < Real.pi * (Module.finrank ℚ F : ℝ) / 2) :
    ∃ K > 0, ∃ η > 0, ∀ σ ∈ Icc a₀ b₀, ∀ y : ℝ, 1 + |z.im| ≤ |y| →
      ‖completedZetaOmega F ((σ : ℂ) + (y : ℂ) * Complex.I) *
          completedZetaOmega F ((σ : ℂ) + (y : ℂ) * Complex.I + z) *
          Complex.exp (-((σ : ℂ) + (y : ℂ) * Complex.I) * u)‖ ≤
        K * Real.exp (-η * |y|) := by
  have hd_pos : (0 : ℝ) < Module.finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  let δ : ℝ := (|u.im| / 2 + Real.pi * (Module.finrank ℚ F : ℝ) / 4) / 2
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ : δ < Real.pi * (Module.finrank ℚ F : ℝ) / 4 := by dsimp only [δ]; linarith
  have hη : 0 < 2 * δ - |u.im| := by dsimp only [δ]; linarith
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_completedZetaOmega_le_exp_neg_mul F
    (a := min a₀ (a₀ + z.re)) (b := max b₀ (b₀ + z.re)) hδ
  let R_u : ℝ := max (-a₀ * u.re) (-b₀ * u.re)
  refine ⟨C * C * Real.exp (δ * |z.im|) * Real.exp R_u, by positivity, 2 * δ - |u.im|, hη,
    fun σ hσ y hy ↦ ?_⟩
  have hy1 : 1 ≤ |y| := (le_add_of_nonneg_right (abs_nonneg _)).trans hy
  have hyz1 : 1 ≤ |y + z.im| := by
    have := abs_sub_abs_le_abs_sub y (-z.im); simp only [sub_neg_eq_add, abs_neg] at this
    linarith
  have hre1 : min a₀ (a₀ + z.re) ≤ ((σ : ℂ) + (y : ℂ) * Complex.I).re ∧
      ((σ : ℂ) + (y : ℂ) * Complex.I).re ≤ max b₀ (b₀ + z.re) := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    exact ⟨(min_le_left _ _).trans hσ.1, hσ.2.trans (le_max_left _ _)⟩
  have hre2 : min a₀ (a₀ + z.re) ≤ ((σ : ℂ) + (y : ℂ) * Complex.I + z).re ∧
      ((σ : ℂ) + (y : ℂ) * Complex.I + z).re ≤ max b₀ (b₀ + z.re) := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    exact ⟨(min_le_right _ _).trans (by linarith [hσ.1]),
      le_trans (by linarith [hσ.2]) (le_max_right _ _)⟩
  have h1 := hC ((σ : ℂ) + (y : ℂ) * Complex.I) hre1.1 hre1.2 (by simpa using hy1)
  have h2 := hC ((σ : ℂ) + (y : ℂ) * Complex.I + z) hre2.1 hre2.2 (by simpa using hyz1)
  rw [show |((σ : ℂ) + (y : ℂ) * Complex.I).im| = |y| by simp] at h1
  rw [show |((σ : ℂ) + (y : ℂ) * Complex.I + z).im| = |y + z.im| by simp] at h2
  have htri : -δ * |y + z.im| ≤ δ * |z.im| + (-δ * |y|) := by
    have hsub : |y| - |z.im| ≤ |y + z.im| := by
      simpa [sub_neg_eq_add, abs_neg] using abs_sub_abs_le_abs_sub y (-z.im)
    nlinarith
  have h2' : ‖completedZetaOmega F ((σ : ℂ) + (y : ℂ) * Complex.I + z)‖ ≤
      C * Real.exp (δ * |z.im|) * Real.exp (-δ * |y|) :=
    h2.trans <| by
      rw [mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr htri) hC_pos.le
  have hexp_u : ‖Complex.exp (-((σ : ℂ) + (y : ℂ) * Complex.I) * u)‖ ≤
      Real.exp R_u * Real.exp (|u.im| * |y|) := by
    have hσ_u : -σ * u.re ≤ R_u := by
      rcases le_total 0 u.re with hu_re | hu_re
      · exact (by nlinarith [hσ.1] : -σ * u.re ≤ -a₀ * u.re).trans (le_max_left _ _)
      · exact (by nlinarith [hσ.2] : -σ * u.re ≤ -b₀ * u.re).trans (le_max_right _ _)
    have hy_u : y * u.im ≤ |u.im| * |y| := (le_abs_self _).trans <| by rw [abs_mul, mul_comm]
    rw [Complex.norm_exp, show (-((σ : ℂ) + (y : ℂ) * Complex.I) * u).re =
      -σ * u.re + y * u.im by simp, Real.exp_add]
    exact mul_le_mul (Real.exp_le_exp.mpr hσ_u) (Real.exp_le_exp.mpr hy_u)
      (Real.exp_pos _).le (Real.exp_pos _).le
  rw [norm_mul, norm_mul]
  calc ‖completedZetaOmega F ((σ : ℂ) + (y : ℂ) * Complex.I)‖ *
        ‖completedZetaOmega F ((σ : ℂ) + (y : ℂ) * Complex.I + z)‖ *
        ‖Complex.exp (-((σ : ℂ) + (y : ℂ) * Complex.I) * u)‖
      ≤ (C * Real.exp (-δ * |y|)) * (C * Real.exp (δ * |z.im|) * Real.exp (-δ * |y|)) *
          (Real.exp R_u * Real.exp (|u.im| * |y|)) := by gcongr
    _ = (C * C * Real.exp (δ * |z.im|) * Real.exp R_u) *
          (Real.exp (-δ * |y|) * Real.exp (-δ * |y|) * Real.exp (|u.im| * |y|)) := by ring
    _ = (C * C * Real.exp (δ * |z.im|) * Real.exp R_u) * Real.exp (-(2 * δ - |u.im|) * |y|) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring

/-- Vertical Bochner integrability of
$s \mapsto \Omega_{\mathbb{F}}(s)\Omega_{\mathbb{F}}(s + z)e^{-s u}$ along $\mathrm{Re}(s) = a$
for $a \notin \{0, 1, -\mathrm{Re}(z), 1 - \mathrm{Re}(z)\}$ and $|\mathrm{Im}(u)| < \pi d / 2$. -/
theorem verticalIntegrable_completedZetaOmega_mul_exp (z : ℂ) {a : ℝ}
    (ha0 : a ≠ 0) (ha1 : a ≠ 1) (haz : a ≠ -z.re) (haz1 : a ≠ 1 - z.re)
    {u : ℂ} (hu : |u.im| < Real.pi * (Module.finrank ℚ F : ℝ) / 2) :
    Complex.VerticalIntegrable
      (fun s : ℂ ↦ completedZetaOmega F s * completedZetaOmega F (s + z) * Complex.exp (-s * u))
      a := by
  let g : ℝ → ℂ := fun y ↦ completedZetaOmega F ((a : ℂ) + (y : ℂ) * Complex.I) *
    completedZetaOmega F ((a : ℂ) + (y : ℂ) * Complex.I + z) *
    Complex.exp (-((a : ℂ) + (y : ℂ) * Complex.I) * u)
  have hg_cont : Continuous g := continuous_completedZetaOmega_mul_exp F ha0 ha1 haz haz1 u
  obtain ⟨K, _, η, hη, hK⟩ := exists_norm_omegaProd_strip_le F le_rfl z hu
  let T₁ : ℝ := 1 + |z.im|
  obtain ⟨y₀, _, hy₀⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by linarith [abs_nonneg z.im] : -T₁ ≤ T₁))
      hg_cont.norm.continuousOn
  let M : ℝ := max K (‖g y₀‖ * Real.exp (η * T₁))
  refine ((integrable_exp_neg_mul_abs hη).const_mul M).mono' hg_cont.aestronglyMeasurable
    (.of_forall fun y ↦ ?_)
  by_cases hy : T₁ ≤ |y|
  · exact (hK a (left_mem_Icc.mpr le_rfl) y hy).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · have hexp : 1 ≤ Real.exp (η * T₁) * Real.exp (-η * |y|) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith [(not_le.mp hy).le])
    calc ‖g y‖ ≤ ‖g y₀‖ * (Real.exp (η * T₁) * Real.exp (-η * |y|)) :=
          (hy₀ (abs_le.mp (not_le.mp hy).le)).trans (le_mul_of_one_le_right (norm_nonneg _) hexp)
      _ = (‖g y₀‖ * Real.exp (η * T₁)) * Real.exp (-η * |y|) := by ring
      _ ≤ M * Real.exp (-η * |y|) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

private lemma verticalIntegrable_steenScaledIntegrand (z : ℂ) {c : ℝ}
    (hc : max 1 (1 - z.re) < c) {u : ℂ}
    (hu : |u.im| < Real.pi * (Module.finrank ℚ F : ℝ) / 2) :
    Complex.VerticalIntegrable (fun s ↦
      (((absDiscr F : ℝ) /
          ((4 : ℝ) ^ nrComplexPlaces F * Real.pi ^ Module.finrank ℚ F) : ℝ) : ℂ) ^ s *
        Complex.Gamma (s / 2) ^ nrRealPlaces F *
        Complex.Gamma ((s + z) / 2) ^ nrRealPlaces F *
        Complex.Gamma s ^ nrComplexPlaces F * Complex.Gamma (s + z) ^ nrComplexPlaces F *
        Complex.exp (-s * u)) c := by
  let d : ℕ := Module.finrank ℚ F; let r₁ := nrRealPlaces F; let r₂ := nrComplexPlaces F
  have hrank : (r₁ : ℝ) + 2 * (r₂ : ℝ) = (d : ℝ) := by
    exact_mod_cast card_add_two_mul_card_eq_rank F
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr Module.finrank_pos
  have hc1 : 1 < c := (le_max_left 1 (1 - z.re)).trans_lt hc
  have hcz : 1 - z.re < c := (le_max_right 1 (1 - z.re)).trans_lt hc
  let δ : ℝ := (|u.im| / d + Real.pi / 2) / 2
  have hδ_lt : δ < Real.pi / 2 := by
    have : |u.im| / d < Real.pi / 2 := (div_lt_iff₀ hd_pos).mpr (by linarith)
    dsimp only [δ]; linarith
  have hη : 0 < d * δ - |u.im| := by
    have : |u.im| / d < δ := by
      have : |u.im| / d < Real.pi / 2 := (div_lt_iff₀ hd_pos).mpr (by linarith)
      dsimp only [δ]; linarith
    have := (div_lt_iff₀ hd_pos).mp this; linarith
  obtain ⟨M₁, hM₁_pos, hM₁⟩ := exists_norm_Gamma_single_le (c := c / 2) 0 (by simp; linarith) hδ_lt
  obtain ⟨M₂, hM₂_pos, hM₂⟩ :=
    exists_norm_Gamma_single_le (c := c / 2) (z / 2) (by simp; linarith) hδ_lt
  obtain ⟨M₃, hM₃_pos, hM₃⟩ := exists_norm_Gamma_single_le (c := c) 0 (by simp; linarith) hδ_lt
  obtain ⟨M₄, hM₄_pos, hM₄⟩ := exists_norm_Gamma_single_le (c := c) z (by linarith) hδ_lt
  let A₀ : ℝ := (absDiscr F : ℝ) / ((4 : ℝ) ^ r₂ * Real.pi ^ d)
  have hA₀ : 0 < A₀ := div_pos (Nat.cast_pos.mpr (absDiscr_pos F)) (by positivity)
  let C : ℝ := A₀ ^ c * M₁ ^ r₁ * M₂ ^ r₁ * M₃ ^ r₂ * M₄ ^ r₂ * Real.exp (-c * u.re)
  have hpow_half : ∀ {M : ℝ} {k : ℕ} {f : ℝ → ℂ},
      (∀ t : ℝ, ‖f t‖ ≤ M * Real.exp (-δ * |t|)) →
      ∀ y : ℝ, ‖f (y / 2) ^ k‖ ≤ M ^ k * Real.exp (-((k : ℝ) * (δ / 2) * |y|)) := by
    intro M k f hf y
    rw [norm_pow]
    refine (pow_le_pow_left₀ (norm_nonneg _) (hf (y / 2)) k).trans_eq ?_
    rw [mul_pow, ← Real.exp_nat_mul, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    congr 2; ring
  have hpow_full : ∀ {M : ℝ} {k : ℕ} {f : ℝ → ℂ},
      (∀ t : ℝ, ‖f t‖ ≤ M * Real.exp (-δ * |t|)) →
      ∀ y : ℝ, ‖f y ^ k‖ ≤ M ^ k * Real.exp (-((k : ℝ) * δ * |y|)) := by
    intro M k f hf y
    rw [norm_pow]
    refine (pow_le_pow_left₀ (norm_nonneg _) (hf y) k).trans_eq ?_
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  have hbd : ∀ y : ℝ,
      ‖((A₀ : ℂ) ^ ((c : ℂ) + (y : ℂ) * Complex.I) *
          Complex.Gamma (((c : ℂ) + (y : ℂ) * Complex.I) / 2) ^ r₁ *
          Complex.Gamma (((c : ℂ) + (y : ℂ) * Complex.I + z) / 2) ^ r₁ *
          Complex.Gamma ((c : ℂ) + (y : ℂ) * Complex.I) ^ r₂ *
          Complex.Gamma ((c : ℂ) + (y : ℂ) * Complex.I + z) ^ r₂ *
          Complex.exp (-((c : ℂ) + (y : ℂ) * Complex.I) * u))‖ ≤
        C * Real.exp (-(d * δ - |u.im|) * |y|) := fun y ↦ by
    have hA_norm : ‖(A₀ : ℂ) ^ ((c : ℂ) + (y : ℂ) * Complex.I)‖ = A₀ ^ c := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hA₀]; simp
    have hG1 := hpow_half (k := r₁) (f := fun t ↦ Complex.Gamma (((c / 2 : ℝ) : ℂ) +
      (t : ℂ) * Complex.I + 0)) hM₁ y
    rw [show ((c / 2 : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I + 0 =
      ((c : ℂ) + (y : ℂ) * Complex.I) / 2 by push_cast; ring] at hG1
    have hG2 := hpow_half (k := r₁) (f := fun t ↦ Complex.Gamma (((c / 2 : ℝ) : ℂ) +
      (t : ℂ) * Complex.I + z / 2)) hM₂ y
    rw [show ((c / 2 : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * Complex.I + z / 2 =
      ((c : ℂ) + (y : ℂ) * Complex.I + z) / 2 by push_cast; ring] at hG2
    have hG3 := hpow_full (k := r₂) (f := fun t ↦ Complex.Gamma ((c : ℂ) +
      (t : ℂ) * Complex.I + 0)) hM₃ y
    simp only [add_zero] at hG3
    have hG4 := hpow_full (k := r₂) (f := fun t ↦ Complex.Gamma ((c : ℂ) +
      (t : ℂ) * Complex.I + z)) hM₄ y
    have hexp_u : ‖Complex.exp (-((c : ℂ) + (y : ℂ) * Complex.I) * u)‖ ≤
        Real.exp (-c * u.re) * Real.exp (|u.im| * |y|) := by
      have hyu : y * u.im ≤ |u.im| * |y| := (le_abs_self _).trans <| by rw [abs_mul, mul_comm]
      rw [Complex.norm_exp, show (-((c : ℂ) + (y : ℂ) * Complex.I) * u).re =
        -c * u.re + y * u.im by simp, Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hyu) (Real.exp_pos _).le
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, hA_norm]
    have hmul : A₀ ^ c * (M₁ ^ r₁ * Real.exp (-((r₁ : ℝ) * (δ / 2) * |y|))) *
        (M₂ ^ r₁ * Real.exp (-((r₁ : ℝ) * (δ / 2) * |y|))) *
        (M₃ ^ r₂ * Real.exp (-((r₂ : ℝ) * δ * |y|))) *
        (M₄ ^ r₂ * Real.exp (-((r₂ : ℝ) * δ * |y|))) *
        (Real.exp (-c * u.re) * Real.exp (|u.im| * |y|)) =
        C * Real.exp (-(d * δ - |u.im|) * |y|) := by
      have hexp_all : Real.exp (-((r₁ : ℝ) * (δ / 2) * |y|)) *
          Real.exp (-((r₁ : ℝ) * (δ / 2) * |y|)) * Real.exp (-((r₂ : ℝ) * δ * |y|)) *
          Real.exp (-((r₂ : ℝ) * δ * |y|)) * Real.exp (|u.im| * |y|) =
          Real.exp (-(d * δ - |u.im|) * |y|) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1; linear_combination -(δ * |y|) * hrank
      dsimp only [C]; rw [← hexp_all]; ring
    exact (by gcongr : _ ≤ _).trans hmul.le
  have hcont : Continuous fun y : ℝ ↦
      (A₀ : ℂ) ^ ((c : ℂ) + (y : ℂ) * Complex.I) *
        Complex.Gamma (((c : ℂ) + (y : ℂ) * Complex.I) / 2) ^ r₁ *
        Complex.Gamma (((c : ℂ) + (y : ℂ) * Complex.I + z) / 2) ^ r₁ *
        Complex.Gamma ((c : ℂ) + (y : ℂ) * Complex.I) ^ r₂ *
        Complex.Gamma ((c : ℂ) + (y : ℂ) * Complex.I + z) ^ r₂ *
        Complex.exp (-((c : ℂ) + (y : ℂ) * Complex.I) * u) := by
    have hG_re : ∀ {w : ℂ}, 0 < w.re → DifferentiableAt ℂ Complex.Gamma w := fun {w} hw ↦
      Complex.differentiableAt_Gamma w fun m hm ↦ by
        have := congrArg Complex.re hm; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [continuous_iff_continuousAt]; intro y
    have hs_re : 0 < ((c : ℂ) + (y : ℂ) * Complex.I).re := by simp; linarith
    have hsz_re : 0 < ((c : ℂ) + (y : ℂ) * Complex.I + z).re := by simp; linarith
    have hcs : ContinuousAt (fun t : ℝ ↦ (c : ℂ) + (t : ℂ) * Complex.I) y :=
      (by fun_prop : Continuous fun t : ℝ ↦ (c : ℂ) + (t : ℂ) * Complex.I).continuousAt
    have hA_eq : (fun t : ℝ ↦ (A₀ : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)) =
        fun t : ℝ ↦ Complex.exp ((Real.log A₀ : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)) :=
      funext fun t ↦ by rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hA₀.ne'),
        Complex.ofReal_log hA₀.le]
    have hA_cont : ContinuousAt (fun t : ℝ ↦ (A₀ : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)) y := by
      rw [hA_eq]; exact (by fun_prop : Continuous fun t : ℝ ↦
        Complex.exp ((Real.log A₀ : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I))).continuousAt
    have hg1 : ContinuousAt (fun t : ℝ ↦ Complex.Gamma (((c : ℂ) + (t : ℂ) * Complex.I) / 2)) y :=
      ContinuousAt.comp (g := Complex.Gamma) (f := fun t : ℝ ↦ ((c : ℂ) + (t : ℂ) * Complex.I) / 2)
        (hG_re (by rw [Complex.div_ofNat_re]; linarith)).continuousAt (hcs.div_const 2)
    have hg2 : ContinuousAt
        (fun t : ℝ ↦ Complex.Gamma (((c : ℂ) + (t : ℂ) * Complex.I + z) / 2)) y :=
      ContinuousAt.comp (g := Complex.Gamma)
        (f := fun t : ℝ ↦ ((c : ℂ) + (t : ℂ) * Complex.I + z) / 2)
        (hG_re (by rw [Complex.div_ofNat_re]; linarith)).continuousAt
        ((hcs.add continuousAt_const).div_const 2)
    have hg3 : ContinuousAt (fun t : ℝ ↦ Complex.Gamma ((c : ℂ) + (t : ℂ) * Complex.I)) y :=
      ContinuousAt.comp (g := Complex.Gamma) (f := fun t : ℝ ↦ (c : ℂ) + (t : ℂ) * Complex.I)
        (hG_re hs_re).continuousAt hcs
    have hg4 : ContinuousAt (fun t : ℝ ↦ Complex.Gamma ((c : ℂ) + (t : ℂ) * Complex.I + z)) y :=
      ContinuousAt.comp (g := Complex.Gamma) (f := fun t : ℝ ↦ (c : ℂ) + (t : ℂ) * Complex.I + z)
        (hG_re hsz_re).continuousAt (hcs.add continuousAt_const)
    have he_cont : ContinuousAt
        (fun t : ℝ ↦ Complex.exp (-((c : ℂ) + (t : ℂ) * Complex.I) * u)) y :=
      (by fun_prop : Continuous fun t : ℝ ↦
        Complex.exp (-((c : ℂ) + (t : ℂ) * Complex.I) * u)).continuousAt
    exact ((((hA_cont.mul (hg1.pow _)).mul (hg2.pow _)).mul (hg3.pow _)).mul
      (hg4.pow _)).mul he_cont
  exact ((integrable_exp_neg_mul_abs hη).const_mul C).mono' hcont.aestronglyMeasurable
    (.of_forall hbd)

private lemma prefactor_cpow_eq (z : ℂ) :
    ((4 * Real.pi : ℂ) ^ nrComplexPlaces F / (2 : ℂ) ^ ((nrComplexPlaces F : ℂ) * z + 1)) *
      (((absDiscr F : ℝ) /
        ((4 : ℝ) ^ nrComplexPlaces F * Real.pi ^ Module.finrank ℚ F) : ℝ) : ℂ) ^ (-z / 2) =
      ((Real.pi ^ Module.finrank ℚ F / (absDiscr F : ℝ) : ℝ) : ℂ) ^ (z / 2) *
        ((4 * Real.pi : ℂ) ^ nrComplexPlaces F / 2) := by
  let r₂ := nrComplexPlaces F; let d := Module.finrank ℚ F
  let D : ℝ := (absDiscr F : ℝ)
  let A₀ : ℝ := D / ((4 : ℝ) ^ r₂ * Real.pi ^ d)
  let α : ℝ := Real.pi ^ d / D
  have hD : 0 < D := Nat.cast_pos.mpr (absDiscr_pos F)
  have hA₀ : 0 < A₀ := div_pos hD (by positivity)
  have hα : 0 < α := div_pos (pow_pos Real.pi_pos d) hD
  have hpow : ((2 : ℂ) ^ ((r₂ : ℂ) * z))⁻¹ * (A₀ : ℂ) ^ (-z / 2) = (α : ℂ) ^ (z / 2) := by
    have hlog_prod : Real.log A₀ + Real.log α = -(2 * (r₂ : ℝ) * Real.log 2) := by
      have h4 : Real.log ((4 : ℝ) ^ r₂) = 2 * (r₂ : ℝ) * Real.log 2 := by
        rw [Real.log_pow, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; push_cast; ring
      rw [← Real.log_mul hA₀.ne' hα.ne',
        show A₀ * α = ((4 : ℝ) ^ r₂)⁻¹ by dsimp only [A₀, α]; field_simp,
        Real.log_inv, h4]
    have hlog2 : Complex.log (2 : ℂ) = (Real.log 2 : ℂ) := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log zero_le_two]
    rw [Complex.cpow_def_of_ne_zero two_ne_zero, ← Complex.exp_neg,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hA₀.ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hα.ne'),
      ← Complex.exp_add, ← Complex.ofReal_log hA₀.le, ← Complex.ofReal_log hα.le, hlog2]
    congr 1
    have hlog_c : (Real.log A₀ : ℂ) + (Real.log α : ℂ) =
        -((2 : ℂ) * (r₂ : ℂ) * (Real.log 2 : ℂ)) := by exact_mod_cast hlog_prod
    linear_combination -(z / 2) * hlog_c
  rw [Complex.cpow_add _ _ two_ne_zero, Complex.cpow_one]
  have h2z_ne : (2 : ℂ) ^ ((r₂ : ℂ) * z) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero two_ne_zero]; exact Complex.exp_ne_zero _
  calc ((4 * Real.pi : ℂ) ^ r₂ / ((2 : ℂ) ^ ((r₂ : ℂ) * z) * 2)) * (A₀ : ℂ) ^ (-z / 2)
      = ((4 * Real.pi : ℂ) ^ r₂ / 2) * (((2 : ℂ) ^ ((r₂ : ℂ) * z))⁻¹ * (A₀ : ℂ) ^ (-z / 2)) := by
        field_simp [h2z_ne]
    _ = (α : ℂ) ^ (z / 2) * ((4 * Real.pi : ℂ) ^ r₂ / 2) := by rw [hpow]; ring

/-- Mellin–Barnes vertical integral representation of $S_{\mathbb{F}, z}(e^u)$ (Eq. 4.3). -/
theorem fieldSteenSeries_eq_verticalLineIntegral (z : ℂ) {c : ℝ} (hc : max 1 (1 - z.re) < c)
    {u : ℂ} (hu : |u.im| < Real.pi * (Module.finrank ℚ F : ℝ) / 2) :
    fieldSteenSeriesLog F z u =
      ((Real.pi ^ Module.finrank ℚ F / (absDiscr F : ℝ) : ℝ) : ℂ) ^ (z / 2) *
        ((4 * Real.pi : ℂ) ^ nrComplexPlaces F / 2) *
        verticalLineIntegral c (fun s ↦
          completedZetaOmega F s * completedZetaOmega F (s + z) * Complex.exp (-s * u)) := by
  let d := Module.finrank ℚ F; let r₁ := nrRealPlaces F; let r₂ := nrComplexPlaces F
  let D : ℝ := (absDiscr F : ℝ)
  let A₀ : ℝ := D / ((4 : ℝ) ^ r₂ * Real.pi ^ d)
  have hA₀ : 0 < A₀ := div_pos (Nat.cast_pos.mpr (absDiscr_pos F)) (by positivity)
  have hc0 : 0 < c := lt_trans zero_lt_one ((le_max_left 1 (1 - z.re)).trans_lt hc)
  have hcz : -z.re < c := by linarith [le_max_right 1 (1 - z.re)]
  let G : ℂ → ℂ := fun s ↦
    ((A₀ : ℂ) ^ s * Complex.Gamma (s / 2) ^ r₁ * Complex.Gamma ((s + z) / 2) ^ r₁ *
      Complex.Gamma s ^ r₂ * Complex.Gamma (s + z) ^ r₂) * Complex.exp (-s * u)
  let K : ℂ := (4 * Real.pi : ℂ) ^ r₂ / (2 : ℂ) ^ ((r₂ : ℂ) * z + 1)
  let F_term : ℕ → ℂ → ℂ := fun n s ↦
    if n = 0 then 0 else K * (fieldDivisorSum F (-z) n / (n : ℂ) ^ s) * G s
  have hG_int : Complex.VerticalIntegrable G c :=
    verticalIntegrable_steenScaledIntegrand F z hc hu
  have hterm_eq : ∀ n : ℕ, (if n = 0 then 0 else fieldDivisorSum F (-z) n * steenVFLog F z
      (2 * ((Real.log (Real.pi ^ d * (n : ℝ) / D) : ℂ) + u))) =
      verticalLineIntegral c (F_term n) := fun n ↦ by
    by_cases hn : n = 0
    · simp [hn, F_term]
    · simp only [hn, ↓reduceIte, F_term]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hα_pos : 0 < Real.pi ^ d / D :=
        div_pos (pow_pos Real.pi_pos d) (Nat.cast_pos.mpr (absDiscr_pos F))
      let u_n : ℂ := (Real.log (n : ℝ) : ℂ) + u
      have hu_n_im : u_n.im = u.im := by dsimp only [u_n]; rw [Complex.add_im, Complex.ofReal_im,
        zero_add]
      have hlog_add : (Real.log (Real.pi ^ d / ((NumberField.discr F).natAbs : ℝ)) : ℂ) + u_n =
          (Real.log (Real.pi ^ d * (n : ℝ) / D) : ℂ) + u := by
        rw [← absDiscr_def, ← add_assoc, ← Complex.ofReal_add, ← Real.log_mul hα_pos.ne' hn_pos.ne']
        congr 2; ring
      have hV := steenVFLog_two_mul_eq_verticalLineIntegral F z hc0 hcz (by rwa [hu_n_im])
      rw [hlog_add] at hV
      simp only [← absDiscr_def] at hV
      rw [hV, mul_left_comm, ← verticalLineIntegral_const_mul, ← verticalLineIntegral_const_mul]
      refine verticalLineIntegral_congr fun y ↦ ?_
      let s : ℂ := (c : ℂ) + (y : ℂ) * Complex.I
      have hexp : Complex.exp (-s * u_n) = (n : ℂ) ^ (-s) * Complex.exp (-s * u) := by
        dsimp only [u_n]
        rw [mul_add, Complex.exp_add, Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn),
          ← Complex.ofReal_natCast n, ← Complex.ofReal_log hn_pos.le, mul_comm (-s)]
      rw [hexp, Complex.cpow_neg]
      dsimp only [s, G, K, A₀, D, d, r₁, r₂]
      simp only [div_eq_mul_inv]
      ring
  have hF_int : ∀ n : ℕ, Complex.VerticalIntegrable (F_term n) c := fun n ↦ by
    by_cases hn : n = 0
    · simp only [hn, ↓reduceIte, F_term]; exact integrable_zero _ _ _
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hconst : ∀ y : ℝ, ‖F_term n ((c : ℂ) + (y : ℂ) * Complex.I)‖ =
          (‖K‖ * ‖fieldDivisorSum F (-z) n‖ * (n : ℝ) ^ (-c)) *
            ‖G ((c : ℂ) + (y : ℂ) * Complex.I)‖ := fun y ↦ by
        simp only [F_term, hn, ↓reduceIte, norm_mul, norm_div]
        have hnc : ‖(n : ℂ) ^ ((c : ℂ) + (y : ℂ) * Complex.I)‖ = (n : ℝ) ^ c := by
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]; simp
        rw [hnc, div_eq_mul_inv, Real.rpow_neg (Nat.cast_nonneg n)]; ring
      have hpow_eq : (fun y : ℝ ↦ (n : ℂ) ^ ((c : ℂ) + (y : ℂ) * Complex.I)) =
          fun y : ℝ ↦ Complex.exp ((Real.log (n : ℝ) : ℂ) * ((c : ℂ) + (y : ℂ) * Complex.I)) :=
        funext fun y ↦ by rw [← Complex.ofReal_natCast,
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne'),
          Complex.ofReal_log hn_pos.le]
      have hcont_c : Continuous fun y : ℝ ↦
          K * (fieldDivisorSum F (-z) n / (n : ℂ) ^ ((c : ℂ) + (y : ℂ) * Complex.I)) := by
        refine continuous_const.mul (continuous_const.div ?_ fun y ↦
          Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hn)))
        rw [hpow_eq]; fun_prop
      have haesm : AEStronglyMeasurable
          (fun y : ℝ ↦ F_term n ((c : ℂ) + (y : ℂ) * Complex.I)) volume := by
        have hfn : (fun y : ℝ ↦ F_term n ((c : ℂ) + (y : ℂ) * Complex.I)) =
            fun y : ℝ ↦ (K * (fieldDivisorSum F (-z) n /
              (n : ℂ) ^ ((c : ℂ) + (y : ℂ) * Complex.I))) *
              G ((c : ℂ) + (y : ℂ) * Complex.I) :=
          funext fun y ↦ by simp [F_term, hn]
        rw [hfn]; exact hcont_c.aestronglyMeasurable.mul hG_int.aestronglyMeasurable
      exact (hG_int.norm.const_mul (‖K‖ * ‖fieldDivisorSum F (-z) n‖ * (n : ℝ) ^ (-c))).mono'
        haesm (.of_forall fun y ↦ (hconst y).le)
  have hF_sum : Summable fun n : ℕ ↦ ∫ y : ℝ, ‖F_term n ((c : ℂ) + (y : ℂ) * Complex.I)‖ := by
    have hc1' : 1 < (c : ℂ).re := by simpa using (le_max_left 1 (1 - z.re)).trans_lt hc
    have hcz' : 1 + (-z).re < (c : ℂ).re := by
      simp only [Complex.ofReal_re, Complex.neg_re]; linarith [le_max_right 1 (1 - z.re)]
    have hs_div := (summable_norm_fieldDivisorSum_div_cpow F (-z) hc1' hcz').mul_left
      (‖K‖ * ∫ y : ℝ, ‖G ((c : ℂ) + (y : ℂ) * Complex.I)‖)
    refine hs_div.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    by_cases hn : n = 0
    · simp [hn, F_term]
    · have hnorm_eq : (fun y : ℝ ↦ ‖F_term n ((c : ℂ) + (y : ℂ) * Complex.I)‖) =
          fun y : ℝ ↦
            (‖K‖ * ‖if n = 0 then 0 else fieldDivisorSum F (-z) n / (n : ℂ) ^ (c : ℂ)‖) *
              ‖G ((c : ℂ) + (y : ℂ) * Complex.I)‖ := funext fun y ↦ by
        simp only [F_term, hn, ↓reduceIte, norm_mul, norm_div]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        have hnc : ‖(n : ℂ) ^ ((c : ℂ) + (y : ℂ) * Complex.I)‖ = ‖(n : ℂ) ^ (c : ℂ)‖ := by
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
            Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]; simp
        rw [hnc]
      rw [hnorm_eq, integral_const_mul, mul_assoc]
      exact le_of_eq (by ring)
  rw [fieldSteenSeriesLog_apply, show (fun n : ℕ ↦ if n = 0 then 0 else
        fieldDivisorSum F (-z) n * steenVFLog F z
          (2 * ((Real.log (Real.pi ^ Module.finrank ℚ F * (n : ℝ) / (absDiscr F : ℝ)) : ℂ) +
            u))) = fun n : ℕ ↦ verticalLineIntegral c (F_term n) from funext hterm_eq,
    ← verticalLineIntegral_tsum hF_int hF_sum]
  have hcongr : verticalLineIntegral c (fun s ↦ ∑' n : ℕ, F_term n s) =
      verticalLineIntegral c (fun s ↦ (K * (A₀ : ℂ) ^ (-z / 2)) *
        (completedZetaOmega F s * completedZetaOmega F (s + z) * Complex.exp (-s * u))) := by
    refine verticalLineIntegral_congr fun y ↦ ?_
    let s : ℂ := (c : ℂ) + (y : ℂ) * Complex.I
    have hs1 : 1 < s.re := by simpa [s] using (le_max_left 1 (1 - z.re)).trans_lt hc
    have hsz1 : 1 < (s + z).re := by simp [s]; linarith [le_max_right 1 (1 - z.re)]
    have hsz_div : 1 + (-z).re < s.re := by simp [s]; linarith [le_max_right 1 (1 - z.re)]
    have hhas := hasSum_fieldDivisorSum_div_cpow F (-z) hs1 hsz_div
    rw [sub_neg_eq_add] at hhas
    have htsum_F : (∑' n : ℕ, F_term n s) =
        K * (dedekindZetaC F s * dedekindZetaC F (s + z)) * G s := by
      have hrewrite : (fun n : ℕ ↦ F_term n s) =
          fun n : ℕ ↦ (K * (if n = 0 then 0 else fieldDivisorSum F (-z) n / (n : ℂ) ^ s)) *
            G s := funext fun n ↦ by by_cases hn : n = 0 <;> simp [F_term, hn]
      rw [hrewrite, tsum_mul_right, tsum_mul_left, hhas.tsum_eq]
    have hOm1 := completedZetaOmega_eq_of_one_lt_re F hs1
    have hOm2 := completedZetaOmega_eq_of_one_lt_re F hsz1
    have hA_pow : (A₀ : ℂ) ^ (-z / 2) * ((A₀ : ℂ) ^ (s / 2) * (A₀ : ℂ) ^ ((s + z) / 2)) =
        (A₀ : ℂ) ^ s := by
      have hne : (A₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA₀.ne'
      rw [← Complex.cpow_add _ _ hne, ← Complex.cpow_add _ _ hne]; congr 1; ring
    rw [htsum_F, hOm1, hOm2]
    dsimp only [G, A₀, D, d, r₁, r₂]
    linear_combination (K * Complex.Gamma (s / 2) ^ r₁ * Complex.Gamma ((s + z) / 2) ^ r₁ *
      Complex.Gamma s ^ r₂ * Complex.Gamma (s + z) ^ r₂ * dedekindZetaC F s *
      dedekindZetaC F (s + z) * Complex.exp (-s * u)) * hA_pow.symm
  rw [hcongr, verticalLineIntegral_const_mul, prefactor_cpow_eq F z]

end FieldSteenSeries

/-! ### Part 2: Four-Pole Rectangular Contour Shift and Residues (Eqs. 4.4–4.9) -/

section ContourShift

variable (F : Type*) [Field F] [NumberField F]

/-- Sum of the four simple-pole residues of
$\Omega_{\mathbb{F}}(s)\Omega_{\mathbb{F}}(s + z)e^{-s u}$ at $s = 0, 1, -z, 1 - z$ (Eq. 4.9). -/
noncomputable def guinandResidueLog (z u : ℂ) : ℂ :=
  (2 : ℂ) ^ nrRealPlaces F * (laurentLeadZero F : ℂ) *
    (completedZetaOmega F z * (1 - Complex.exp ((z - 1) * u)) +
      completedZetaOmega F (-z) * (Complex.exp (z * u) - Complex.exp (-u)))

/-- Function-level unfolding equation for `guinandResidueLog`. -/
theorem guinandResidueLog_def :
    guinandResidueLog F = fun z u ↦ (2 : ℂ) ^ nrRealPlaces F * (laurentLeadZero F : ℂ) *
      (completedZetaOmega F z * (1 - Complex.exp ((z - 1) * u)) +
        completedZetaOmega F (-z) * (Complex.exp (z * u) - Complex.exp (-u))) := by
  rfl

/-- Pointwise evaluation equation for `guinandResidueLog`. -/
@[simp]
theorem guinandResidueLog_apply (z u : ℂ) :
    guinandResidueLog F z u = (2 : ℂ) ^ nrRealPlaces F * (laurentLeadZero F : ℂ) *
      (completedZetaOmega F z * (1 - Complex.exp ((z - 1) * u)) +
        completedZetaOmega F (-z) * (Complex.exp (z * u) - Complex.exp (-u))) := by
  rfl

private lemma meromorphicAt_and_residue_eq {f : ℂ → ℂ} {p L : ℂ}
    (hd : ∀ᶠ s in 𝓝[≠] p, DifferentiableAt ℂ f s)
    (ht : Tendsto (fun s ↦ (s - p) * f s) (𝓝[≠] p) (𝓝 L)) :
    MeromorphicAt f p ∧ residue f p = L :=
  have hm := meromorphicAt_of_tendsto_sub_mul hd ht
  ⟨hm, residue_eq_of_tendsto_sub_mul hm ht⟩

private lemma tendsto_add_const_nhdsNE (p z : ℂ) :
    Tendsto (fun s : ℂ ↦ s + z) (𝓝[≠] p) (𝓝[≠] (p + z)) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨(continuous_id.add continuous_const).continuousAt.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun _ hs ↦
        mem_compl_singleton_iff.mpr fun h ↦ mem_compl_singleton_iff.mp hs (add_right_cancel h)⟩

private lemma differentiableAt_omegaProd_of_not_mem {z u s : ℂ}
    (hs : s ∉ ({0, 1, -z, 1 - z} : Finset ℂ)) :
    DifferentiableAt ℂ (fun w : ℂ ↦
      completedZetaOmega F w * completedZetaOmega F (w + z) * Complex.exp (-w * u)) s := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
  rcases hs with ⟨hs0, hs1, hsz0, hsz1⟩
  have hsz_ne : s + z ∈ ({0, 1}ᶜ : Set ℂ) := by
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨fun h ↦ hsz0 (eq_neg_of_add_eq_zero_left h), fun h ↦ hsz1 (eq_sub_of_add_eq h)⟩
  have h1 := (analyticOnNhd_completedZetaOmega F s (by simp [hs0, hs1])).differentiableAt
  have h2 := (analyticOnNhd_completedZetaOmega F (s + z) hsz_ne).differentiableAt.comp s
    (differentiableAt_id.add (differentiableAt_const z))
  have h3 : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.exp (-w * u)) s := by fun_prop
  exact (h1.mul h2).mul h3

private lemma omegaProd_residues {z u : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hzm1 : z ≠ -1) :
    let f : ℂ → ℂ := fun s ↦
      completedZetaOmega F s * completedZetaOmega F (s + z) * Complex.exp (-s * u)
    (∀ p ∈ ({0, 1, -z, 1 - z} : Finset ℂ), MeromorphicAt f p) ∧
      residue f 0 = (2 : ℂ) ^ nrRealPlaces F * (laurentLeadZero F : ℂ) *
        completedZetaOmega F z ∧
      residue f 1 = -((2 : ℂ) ^ nrRealPlaces F * (laurentLeadZero F : ℂ) *
        completedZetaOmega F (-z) * Complex.exp (-u)) ∧
      residue f (-z) = (2 : ℂ) ^ nrRealPlaces F * (laurentLeadZero F : ℂ) *
        completedZetaOmega F (-z) * Complex.exp (z * u) ∧
      residue f (1 - z) = -((2 : ℂ) ^ nrRealPlaces F * (laurentLeadZero F : ℂ) *
        completedZetaOmega F z * Complex.exp ((z - 1) * u)) := by
  let f : ℂ → ℂ := fun s ↦
    completedZetaOmega F s * completedZetaOmega F (s + z) * Complex.exp (-s * u)
  let S : Finset ℂ := {0, 1, -z, 1 - z}
  have hd_near : ∀ p : ℂ, ∀ᶠ s in 𝓝[≠] p, DifferentiableAt ℂ f s := fun p ↦ by
    have hopen : IsOpen ((S.erase p : Finset ℂ) : Set ℂ)ᶜ :=
      (S.erase p).finite_toSet.isClosed.isOpen_compl
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds (by simp)), self_mem_nhdsWithin]
      with s hs hp
    exact differentiableAt_omegaProd_of_not_mem F fun hmemS ↦
      hs (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hp, hmemS⟩))
  have hc_at : ∀ w : ℂ, w ≠ 0 → w ≠ 1 →
      ContinuousAt (fun s : ℂ ↦ completedZetaOmega F s * Complex.exp (-s * u)) w :=
    fun w hw0 hw1 ↦ (analyticOnNhd_completedZetaOmega F w (by simp [hw0, hw1])).continuousAt.mul
      (by fun_prop : Continuous fun s : ℂ ↦ Complex.exp (-s * u)).continuousAt
  have hshift_at : ∀ p : ℂ, p + z ≠ 0 → p + z ≠ 1 →
      ContinuousAt (fun s : ℂ ↦ completedZetaOmega F (s + z) * Complex.exp (-s * u)) p :=
    fun p hp0 hp1 ↦
      (ContinuousAt.comp (g := completedZetaOmega F) (f := fun s : ℂ ↦ s + z)
        (analyticOnNhd_completedZetaOmega F (p + z) (by simp [hp0, hp1])).continuousAt
        (continuous_id.add continuous_const).continuousAt).mul
        (by fun_prop : Continuous fun s : ℂ ↦ Complex.exp (-s * u)).continuousAt
  have hz_ne1 : 1 + z ≠ 0 := fun h ↦ hzm1 (by linear_combination h)
  have hz_ne11 : 1 + z ≠ 1 := fun h ↦ hz0 (by linear_combination h)
  have hnegz0 : -z ≠ 0 := neg_ne_zero.mpr hz0
  have hnegz1 : -z ≠ 1 := fun h ↦ hzm1 (by linear_combination -h)
  have h1z0 : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  have h1z1 : 1 - z ≠ 1 := fun h ↦ hz0 (by linear_combination -h)
  have hres0 := meromorphicAt_and_residue_eq (hd_near 0) <| by
    have hmul := (tendsto_mul_completedZetaOmega_zero F).mul
      (hshift_at 0 (by simpa using hz0) (by simpa using hz1)).continuousWithinAt.tendsto
    simp only [zero_add, neg_zero, zero_mul, Complex.exp_zero, mul_one] at hmul
    exact hmul.congr fun s ↦ by dsimp only [f]; ring
  have hres1 := meromorphicAt_and_residue_eq (hd_near 1) <| by
    have hmul := (tendsto_sub_one_mul_completedZetaOmega_one F).mul
      (hshift_at 1 hz_ne1 hz_ne11).continuousWithinAt.tendsto
    rw [show completedZetaOmega F (1 + z) = completedZetaOmega F (-z) from by
      simpa only [sub_neg_eq_add] using completedZetaOmega_one_sub F (-z)] at hmul
    have hlim : -((2 : ℂ) ^ nrRealPlaces F * (laurentLeadZero F : ℂ)) *
        (completedZetaOmega F (-z) * Complex.exp (-1 * u)) =
        -((2 : ℂ) ^ nrRealPlaces F * (laurentLeadZero F : ℂ) *
          completedZetaOmega F (-z) * Complex.exp (-u)) := by simp; ring
    rw [hlim] at hmul
    exact hmul.congr fun s ↦ by dsimp only [f]; ring
  have hres_negz := meromorphicAt_and_residue_eq (hd_near (-z)) <| by
    have hmap : Tendsto (fun s : ℂ ↦ s + z) (𝓝[≠] (-z)) (𝓝[≠] 0) := by
      simpa only [neg_add_cancel] using tendsto_add_const_nhdsNE (-z) z
    have hmul := ((tendsto_mul_completedZetaOmega_zero F).comp hmap).mul
      (hc_at (-z) hnegz0 hnegz1).continuousWithinAt.tendsto
    have hlim : (2 : ℂ) ^ nrRealPlaces F * (laurentLeadZero F : ℂ) *
        (completedZetaOmega F (-z) * Complex.exp (-(-z) * u)) =
        (2 : ℂ) ^ nrRealPlaces F * (laurentLeadZero F : ℂ) *
          completedZetaOmega F (-z) * Complex.exp (z * u) := by simp [mul_assoc]
    rw [hlim] at hmul
    exact hmul.congr fun s ↦ by dsimp only [f, Function.comp_apply]; ring
  have hres_1mz := meromorphicAt_and_residue_eq (hd_near (1 - z)) <| by
    have hmap : Tendsto (fun s : ℂ ↦ s + z) (𝓝[≠] (1 - z)) (𝓝[≠] 1) := by
      simpa only [sub_add_cancel] using tendsto_add_const_nhdsNE (1 - z) z
    have hmul := ((tendsto_sub_one_mul_completedZetaOmega_one F).comp hmap).mul
      (hc_at (1 - z) h1z0 h1z1).continuousWithinAt.tendsto
    rw [completedZetaOmega_one_sub F z] at hmul
    have hlim : -((2 : ℂ) ^ nrRealPlaces F * (laurentLeadZero F : ℂ)) *
        (completedZetaOmega F z * Complex.exp (-(1 - z) * u)) =
        -((2 : ℂ) ^ nrRealPlaces F * (laurentLeadZero F : ℂ) *
          completedZetaOmega F z * Complex.exp ((z - 1) * u)) := by
      rw [show -(1 - z) * u = (z - 1) * u by ring]; ring
    rw [hlim] at hmul
    exact hmul.congr fun s ↦ by dsimp only [f, Function.comp_apply]; ring
  refine ⟨fun p hp ↦ ?_, hres0.2, hres1.2, hres_negz.2, hres_1mz.2⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact hres0.1
  · exact hres1.1
  · exact hres_negz.1
  · exact hres_1mz.1

/-- Four-pole rectangular contour shift (Eqs. 4.4–4.9): for `z ∉ {0, 1, -1}`,
`max 1 (1 - z.re) < c`, `α < min 0 (-z.re)`, and `|u.im| < π * d / 2`, shifting the vertical
integral of $\Omega_{\mathbb{F}}(s)\Omega_{\mathbb{F}}(s + z)e^{-s u}$ from $\mathrm{Re}(s) = c$
to $\mathrm{Re}(s) = \alpha$ picks up the sum of the four simple-pole residues
`guinandResidueLog F z u`. -/
theorem verticalLineIntegral_omegaProd_sub_eq {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hzm1 : z ≠ -1)
    {c α : ℝ} (hc : max 1 (1 - z.re) < c) (hα : α < min 0 (-z.re)) {u : ℂ}
    (hu : |u.im| < Real.pi * (Module.finrank ℚ F : ℝ) / 2) :
    verticalLineIntegral c (fun s ↦
        completedZetaOmega F s * completedZetaOmega F (s + z) * Complex.exp (-s * u)) -
      verticalLineIntegral α (fun s ↦
        completedZetaOmega F s * completedZetaOmega F (s + z) * Complex.exp (-s * u)) =
      guinandResidueLog F z u := by
  let f : ℂ → ℂ := fun s ↦
    completedZetaOmega F s * completedZetaOmega F (s + z) * Complex.exp (-s * u)
  let S : Finset ℂ := {0, 1, -z, 1 - z}
  have hc1 : 1 < c := (le_max_left 1 (1 - z.re)).trans_lt hc
  have hcz : 1 - z.re < c := (le_max_right 1 (1 - z.re)).trans_lt hc
  have hα0 : α < 0 := hα.trans_le (min_le_left _ _)
  have hαz : α < -z.re := hα.trans_le (min_le_right _ _)
  have hαc : α ≤ c := by linarith
  have hf_diff : DifferentiableOn ℂ f (univ \ (S : Set ℂ)) := fun s hs ↦
    (differentiableAt_omegaProd_of_not_mem F fun h ↦
      hs.2 (Finset.mem_coe.mpr h)).differentiableWithinAt
  obtain ⟨hmero, hres0, hres1, hres_negz, hres_1mz⟩ := omegaProd_residues F hz0 hz1 hzm1
  have hS_distinct : (0 : ℂ) ∉ ({1, -z, 1 - z} : Finset ℂ) ∧
      (1 : ℂ) ∉ ({-z, 1 - z} : Finset ℂ) ∧ (-z : ℂ) ∉ ({1 - z} : Finset ℂ) := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨zero_ne_one, fun h ↦ hz0 (by linear_combination h),
        fun h ↦ hz1 (by linear_combination h)⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ hzm1 (by linear_combination h), fun h ↦ hz0 (by linear_combination h)⟩
    · simp only [Finset.mem_singleton]
      exact fun h ↦ one_ne_zero (by linear_combination -h)
  let T₀ : ℝ := max 1 (|z.im| + 1)
  have hrect_eq : ∀ T : ℝ, T₀ < T →
      ((∫ x : ℝ in α..c, f ((x : ℂ) + (-(T : ℂ) * Complex.I))) -
        (∫ x : ℝ in α..c, f ((x : ℂ) + (T : ℂ) * Complex.I)) +
        Complex.I * (∫ y : ℝ in -T..T, f ((c : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y : ℝ in -T..T, f ((α : ℂ) + (y : ℂ) * Complex.I))) /
        (2 * (Real.pi : ℂ) * Complex.I) = guinandResidueLog F z u := fun T hT ↦ by
    have hTz : |z.im| + 1 < T := (le_max_right 1 (|z.im| + 1)).trans_lt hT
    have hT_pos : 0 < T := lt_of_le_of_lt (by positivity) hTz
    let z₀ : ℂ := (α : ℂ) - (T : ℂ) * Complex.I
    let w₀ : ℂ := (c : ℂ) + (T : ℂ) * Complex.I
    have hz₀_re : z₀.re = α := by simp [z₀]
    have hz₀_im : z₀.im = -T := by simp [z₀]
    have hw₀_re : w₀.re = c := by simp [w₀]
    have hw₀_im : w₀.im = T := by simp [w₀]
    have hp_in : ∀ p ∈ S, p ∈ Ioo z₀.re w₀.re ×ℂ Ioo z₀.im w₀.im := fun p hp ↦ by
      rw [hz₀_re, hz₀_im, hw₀_re, hw₀_im]
      rcases abs_lt.mp (by linarith : |z.im| < T) with ⟨him1, him2⟩
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;>
        simp only [Complex.mem_reProdIm, mem_Ioo, Complex.zero_re, Complex.zero_im,
          Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.sub_re,
          Complex.sub_im]
      · exact ⟨⟨hα0, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · exact ⟨⟨by linarith, hc1⟩, ⟨by linarith, by linarith⟩⟩
      · exact ⟨⟨hαz, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · exact ⟨⟨by linarith, hcz⟩, ⟨by linarith, by linarith⟩⟩
    have hoff : ∀ t ∈ uIcc (0 : ℝ) 4, Complex.rectBoundary z₀ w₀ t ∉ (S : Set ℂ) := by
      intro t _ htS
      have hp_int : Complex.rectBoundary z₀ w₀ t ∈ interior (Complex.Rectangle z₀ w₀) := by
        rw [Complex.interior_rectangle (by linarith [hz₀_re, hw₀_re])
          (by linarith [hz₀_im, hw₀_im, hT_pos])]
        exact hp_in _ (Finset.mem_coe.mp htS)
      exact disjoint_right.1 disjoint_interior_frontier (Complex.rectBoundary_mem_frontier t) hp_int
    have hfront : ContinuousOn f (frontier (Complex.Rectangle z₀ w₀)) := fun s hs ↦ by
      have hsS : s ∉ (S : Set ℂ) := fun hmem ↦
        disjoint_right.1 disjoint_interior_frontier hs <| by
          rw [Complex.interior_rectangle (by linarith [hz₀_re, hw₀_re])
            (by linarith [hz₀_im, hw₀_im, hT_pos])]
          exact hp_in s (Finset.mem_coe.mp hmem)
      exact (differentiableAt_omegaProd_of_not_mem F hsS).continuousAt.continuousWithinAt
    have hres_thm := classicalResidueTheorem_starConvex (f := f) (S := S)
      (starConvex_univ 0) isOpen_univ hf_diff (fun s hs _ ↦ hmero s hs)
      (Complex.isPiecewiseC1On_rectBoundary z₀ w₀) (fun _ _ ↦ mem_univ _) (by simp) hoff
    rw [Complex.integral_rectBoundary hfront, hz₀_re, hz₀_im, hw₀_re, hw₀_im] at hres_thm
    have hsum_res : ∑ p ∈ S, windingNumber (Complex.rectBoundary z₀ w₀) 0 4 p * residue f p =
        guinandResidueLog F z u := by
      rw [Finset.sum_congr rfl fun p hp ↦ by
        rw [windingNumber_rectBoundary_eq_one (hp_in p hp), one_mul]]
      dsimp only [S]
      rw [Finset.sum_insert hS_distinct.1, Finset.sum_insert hS_distinct.2.1,
        Finset.sum_insert hS_distinct.2.2, Finset.sum_singleton,
        hres0, hres1, hres_negz, hres_1mz, guinandResidueLog_apply]
      ring
    rw [hsum_res] at hres_thm
    simp only [smul_eq_mul, Complex.ofReal_neg] at hres_thm
    have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    rw [hres_thm, mul_div_cancel_left₀ _ h2piI]
  obtain ⟨K, _, η, hη, hK⟩ := exists_norm_omegaProd_strip_le F hαc z hu
  have hhoriz : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun T : ℝ ↦ ∫ x : ℝ in α..c, f ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I))
        atTop (𝓝 0) := fun sgn hsgn ↦ by
    have h0 : Tendsto (fun T : ℝ ↦ (K * Real.exp (-η * T)) * |c - α|) atTop (𝓝 0) := by
      have hbot : Tendsto (fun T : ℝ ↦ -η * T) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hη)
      simpa using ((Real.tendsto_exp_atBot.comp hbot).const_mul K).mul_const |c - α|
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ h0)
    filter_upwards [eventually_gt_atTop T₀] with T hT
    have hT_pos : 0 < T := lt_trans (by positivity) hT
    have hT_big : 1 + |z.im| ≤ |sgn * T| := by
      have hTz : |z.im| + 1 < T := (le_max_right 1 (|z.im| + 1)).trans_lt hT
      rw [abs_mul, hsgn, one_mul, abs_of_pos hT_pos]
      linarith
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
    rw [uIoc_of_le hαc] at hx
    exact (hK x (Ioc_subset_Icc_self hx) (sgn * T) hT_big).trans_eq
      (by rw [abs_mul, hsgn, one_mul, abs_of_pos hT_pos])
  have hhoriz_bot :
      Tendsto (fun T : ℝ ↦ ∫ x : ℝ in α..c, f ((x : ℂ) + (-(T : ℂ) * Complex.I)))
        atTop (𝓝 0) :=
    (hhoriz (-1) (by norm_num)).congr fun T ↦ by simp only [neg_one_mul, Complex.ofReal_neg]
  have hhoriz_top :
      Tendsto (fun T : ℝ ↦ ∫ x : ℝ in α..c, f ((x : ℂ) + (T : ℂ) * Complex.I))
        atTop (𝓝 0) :=
    (hhoriz 1 (by norm_num)).congr fun T ↦ by simp only [one_mul]
  have hc_int : Complex.VerticalIntegrable f c :=
    verticalIntegrable_completedZetaOmega_mul_exp F z (by linarith) hc1.ne' (by linarith) hcz.ne' hu
  have hα_int : Complex.VerticalIntegrable f α :=
    verticalIntegrable_completedZetaOmega_mul_exp F z hα0.ne (by linarith) hαz.ne (by linarith) hu
  have hvert_c := MeasureTheory.intervalIntegral_tendsto_integral hc_int
    tendsto_neg_atTop_atBot (tendsto_id : Tendsto (fun t : ℝ ↦ t) atTop atTop)
  have hvert_α := MeasureTheory.intervalIntegral_tendsto_integral hα_int
    tendsto_neg_atTop_atBot (tendsto_id : Tendsto (fun t : ℝ ↦ t) atTop atTop)
  have hLHS_tend : Tendsto (fun T : ℝ ↦
      ((∫ x : ℝ in α..c, f ((x : ℂ) + (-(T : ℂ) * Complex.I))) -
        (∫ x : ℝ in α..c, f ((x : ℂ) + (T : ℂ) * Complex.I)) +
        Complex.I * (∫ y : ℝ in -T..T, f ((c : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y : ℝ in -T..T, f ((α : ℂ) + (y : ℂ) * Complex.I))) /
        (2 * (Real.pi : ℂ) * Complex.I))
      atTop (𝓝 (verticalLineIntegral c f - verticalLineIntegral α f)) := by
    have hcomb := (((hhoriz_bot.sub hhoriz_top).add (hvert_c.const_mul Complex.I)).sub
      (hvert_α.const_mul Complex.I)).div_const (2 * (Real.pi : ℂ) * Complex.I)
    have hlim : (0 - 0 + Complex.I * (∫ (y : ℝ), f ((c : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ (y : ℝ), f ((α : ℂ) + (y : ℂ) * Complex.I))) /
        (2 * (Real.pi : ℂ) * Complex.I) =
        verticalLineIntegral c f - verticalLineIntegral α f := by
      rw [sub_zero, zero_add, verticalLineIntegral_def, verticalLineIntegral_def,
        ← mul_sub, mul_comm Complex.I, mul_div_mul_right _ _ Complex.I_ne_zero]
      ring
    rw [← hlim]
    exact hcomb.congr fun _ ↦ rfl
  have hRHS_tend : Tendsto (fun T : ℝ ↦
      ((∫ x : ℝ in α..c, f ((x : ℂ) + (-(T : ℂ) * Complex.I))) -
        (∫ x : ℝ in α..c, f ((x : ℂ) + (T : ℂ) * Complex.I)) +
        Complex.I * (∫ y : ℝ in -T..T, f ((c : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y : ℝ in -T..T, f ((α : ℂ) + (y : ℂ) * Complex.I))) /
        (2 * (Real.pi : ℂ) * Complex.I))
      atTop (𝓝 (guinandResidueLog F z u)) :=
    tendsto_const_nhds.congr' <|
      by filter_upwards [eventually_gt_atTop T₀] with T hT; exact (hrect_eq T hT).symm
  exact tendsto_nhds_unique hLHS_tend hRHS_tend

end ContourShift

/-! ### Part 3: Theorem 2.1 — Number-Field Ramanujan–Guinand Identity -/

section Theorem21

variable (F : Type*) [Field F] [NumberField F]

/-- Logarithmic-chart Guinand functional $\mathcal{I}_{\mathbb{F}, z}(e^u)$
(Eq. `\label{Defn of I_F}`). -/
noncomputable def guinandIotaLog (z u : ℂ) : ℂ :=
  ((Real.pi ^ Module.finrank ℚ F / (absDiscr F : ℝ) : ℝ) : ℂ) ^ (-z / 2) * 2 *
      Complex.exp (((1 - z) / 2) * u) * fieldSteenSeriesLog F z u +
    (2 : ℂ) ^ Module.finrank ℚ F * (Real.pi : ℂ) ^ nrComplexPlaces F * (laurentLeadZero F : ℂ) *
      completedZetaOmega F z *
      (Complex.exp (((z - 1) / 2) * u) - Complex.exp (((1 - z) / 2) * u))

/-- Function-level unfolding equation for `guinandIotaLog`. -/
theorem guinandIotaLog_def :
    guinandIotaLog F = fun z u ↦
      ((Real.pi ^ Module.finrank ℚ F / (absDiscr F : ℝ) : ℝ) : ℂ) ^ (-z / 2) * 2 *
          Complex.exp (((1 - z) / 2) * u) * fieldSteenSeriesLog F z u +
        (2 : ℂ) ^ Module.finrank ℚ F * (Real.pi : ℂ) ^ nrComplexPlaces F *
          (laurentLeadZero F : ℂ) * completedZetaOmega F z *
          (Complex.exp (((z - 1) / 2) * u) - Complex.exp (((1 - z) / 2) * u)) := by
  rfl

/-- Pointwise evaluation equation for `guinandIotaLog`. -/
@[simp]
theorem guinandIotaLog_apply (z u : ℂ) :
    guinandIotaLog F z u =
      ((Real.pi ^ Module.finrank ℚ F / (absDiscr F : ℝ) : ℝ) : ℂ) ^ (-z / 2) * 2 *
          Complex.exp (((1 - z) / 2) * u) * fieldSteenSeriesLog F z u +
        (2 : ℂ) ^ Module.finrank ℚ F * (Real.pi : ℂ) ^ nrComplexPlaces F *
          (laurentLeadZero F : ℂ) * completedZetaOmega F z *
          (Complex.exp (((z - 1) / 2) * u) - Complex.exp (((1 - z) / 2) * u)) := by
  rfl

/-- Principal-branch Guinand functional $\mathcal{I}_{\mathbb{F}, z}(x)$
(Eq. `\label{Defn of I_F}`). -/
noncomputable def guinandIota (z x : ℂ) : ℂ :=
  ((Real.pi ^ Module.finrank ℚ F : ℂ) * x / (absDiscr F : ℂ)) ^ (-z / 2) * 2 *
      x ^ (1 / 2 : ℂ) * fieldSteenSeries F z x +
    (2 : ℂ) ^ Module.finrank ℚ F * (Real.pi : ℂ) ^ nrComplexPlaces F * (laurentLeadZero F : ℂ) *
      completedZetaOmega F z * (x ^ ((z - 1) / 2) - x ^ ((1 - z) / 2))

/-- Function-level unfolding equation for `guinandIota`. -/
theorem guinandIota_def :
    guinandIota F = fun z x ↦
      ((Real.pi ^ Module.finrank ℚ F : ℂ) * x / (absDiscr F : ℂ)) ^ (-z / 2) * 2 *
          x ^ (1 / 2 : ℂ) * fieldSteenSeries F z x +
        (2 : ℂ) ^ Module.finrank ℚ F * (Real.pi : ℂ) ^ nrComplexPlaces F *
          (laurentLeadZero F : ℂ) * completedZetaOmega F z *
          (x ^ ((z - 1) / 2) - x ^ ((1 - z) / 2)) := by
  rfl

/-- Pointwise evaluation equation for `guinandIota`. -/
@[simp]
theorem guinandIota_apply (z x : ℂ) :
    guinandIota F z x =
      ((Real.pi ^ Module.finrank ℚ F : ℂ) * x / (absDiscr F : ℂ)) ^ (-z / 2) * 2 *
          x ^ (1 / 2 : ℂ) * fieldSteenSeries F z x +
        (2 : ℂ) ^ Module.finrank ℚ F * (Real.pi : ℂ) ^ nrComplexPlaces F *
          (laurentLeadZero F : ℂ) * completedZetaOmega F z *
          (x ^ ((z - 1) / 2) - x ^ ((1 - z) / 2)) := by
  rfl

/-- On $\mathrm{Re}(x) > 0$, `guinandIota F z x = guinandIotaLog F z (Complex.log x)`. -/
theorem guinandIota_eq_guinandIotaLog (z : ℂ) {x : ℂ} (hx : 0 < x.re) :
    guinandIota F z x = guinandIotaLog F z (Complex.log x) := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  let α : ℝ := Real.pi ^ Module.finrank ℚ F / (absDiscr F : ℝ)
  have hα : 0 < α := div_pos (pow_pos Real.pi_pos _) (Nat.cast_pos.mpr (absDiscr_pos F))
  have hbase : (Real.pi ^ Module.finrank ℚ F : ℂ) * x / (absDiscr F : ℂ) = (α : ℂ) * x := by
    push_cast [α]; ring
  have hcpow_split : ((α : ℂ) * x) ^ (-z / 2) =
      (α : ℂ) ^ (-z / 2) * Complex.exp ((-z / 2) * Complex.log x) := by
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hα.ne') hx0),
      Complex.log_ofReal_mul hα hx0, add_mul, Complex.exp_add,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hα.ne'), Complex.ofReal_log hα.le,
      mul_comm (Complex.log x)]
  have hx_pow : ∀ w : ℂ, x ^ w = Complex.exp (w * Complex.log x) := fun w ↦ by
    rw [Complex.cpow_def_of_ne_zero hx0, mul_comm]
  rw [guinandIota_apply, guinandIotaLog_apply, hbase, hcpow_split, hx_pow (1 / 2 : ℂ),
    hx_pow ((z - 1) / 2), hx_pow ((1 - z) / 2), fieldSteenSeries_eq_fieldSteenSeriesLog F z hx]
  have hexp : Complex.exp ((-z / 2) * Complex.log x) * Complex.exp ((1 / 2 : ℂ) * Complex.log x) =
      Complex.exp (((1 - z) / 2) * Complex.log x) := by
    rw [← Complex.exp_add]; congr 1; ring
  linear_combination 2 * (α : ℂ) ^ (-z / 2) * fieldSteenSeriesLog F z (Complex.log x) * hexp

/-- **Theorem 2.1 (Universal cover, Eq. `\label{main eqn}`)**: for
$z \notin \{0, 1, -1\}$ and $|\mathrm{Im}(u)| < \pi d / 2$,
$\mathcal{I}_{\mathbb{F}, z}(e^u) = \mathcal{I}_{\mathbb{F}, -z}(e^{-u})$. -/
theorem guinandIotaLog_eq {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hzm1 : z ≠ -1) {u : ℂ}
    (hu : |u.im| < Real.pi * (Module.finrank ℚ F : ℝ) / 2) :
    guinandIotaLog F z u = guinandIotaLog F (-z) (-u) := by
  let c : ℝ := max 1 (1 - z.re) + 1
  let α : ℝ := min 0 (-z.re) - 1
  have hc : max 1 (1 - z.re) < c := by dsimp only [c]; linarith
  have hα : α < min 0 (-z.re) := by dsimp only [α]; linarith
  have hc_neg : max 1 (1 - (-z).re) < 1 - α := by
    simp only [Complex.neg_re, sub_neg_eq_add]; dsimp only [α]
    exact max_lt (by linarith [min_le_left 0 (-z.re)]) (by linarith [min_le_right 0 (-z.re)])
  have hu_neg : |(-u).im| < Real.pi * (Module.finrank ℚ F : ℝ) / 2 := by simpa using hu
  let I : ℝ → ℂ → ℂ → ℂ := fun σ w v ↦ verticalLineIntegral σ (fun s ↦
    completedZetaOmega F s * completedZetaOmega F (s + w) * Complex.exp (-s * v))
  have hS1 := fieldSteenSeries_eq_verticalLineIntegral F z hc hu
  have hS2 := fieldSteenSeries_eq_verticalLineIntegral F (-z) hc_neg hu_neg
  have hshift := verticalLineIntegral_omegaProd_sub_eq F hz0 hz1 hzm1 hc hα hu
  have hJ : I α z u = Complex.exp (-u) * I (1 - α) (-z) (-u) := by
    dsimp only [I]
    rw [verticalLineIntegral_def, verticalLineIntegral_def, mul_left_comm]
    congr 1
    rw [← integral_const_mul, ← integral_neg_eq_self]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    let s : ℂ := ((1 - α : ℝ) : ℂ) + (y : ℂ) * Complex.I
    have hs1 : ((α : ℂ) + ((-y : ℝ) : ℂ) * Complex.I) = 1 - s := by
      dsimp only [s]; push_cast; ring
    have hs2 : 1 - s + z = 1 - (s + (-z)) := by ring
    have hexp : Complex.exp (-(1 - s) * u) = Complex.exp (-u) * Complex.exp (-s * (-u)) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hs1, completedZetaOmega_one_sub F s, hs2, completedZetaOmega_one_sub F (s + (-z)), hexp]
    ring
  let A : ℝ := Real.pi ^ Module.finrank ℚ F / (absDiscr F : ℝ)
  have hA : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (div_pos (pow_pos Real.pi_pos _) (Nat.cast_pos.mpr (absDiscr_pos F))).ne'
  have hA_inv1 : (A : ℂ) ^ (-z / 2) * (A : ℂ) ^ (z / 2) = 1 := by
    rw [← Complex.cpow_add _ _ hA, show -z / 2 + z / 2 = 0 by ring, Complex.cpow_zero]
  have hA_inv2 : (A : ℂ) ^ (-(-z) / 2) * (A : ℂ) ^ (-z / 2) = 1 := by
    rw [← Complex.cpow_add _ _ hA, show -(-z) / 2 + -z / 2 = 0 by ring, Complex.cpow_zero]
  have hS1_mul : (A : ℂ) ^ (-z / 2) * 2 * Complex.exp (((1 - z) / 2) * u) *
      fieldSteenSeriesLog F z u =
      (4 * Real.pi : ℂ) ^ nrComplexPlaces F * Complex.exp (((1 - z) / 2) * u) * I c z u := by
    rw [hS1]; linear_combination
      (2 * Complex.exp (((1 - z) / 2) * u) * ((4 * Real.pi : ℂ) ^ nrComplexPlaces F / 2) *
        I c z u) * hA_inv1
  have hS2_mul : (A : ℂ) ^ (-(-z) / 2) * 2 * Complex.exp (((1 - (-z)) / 2) * (-u)) *
      fieldSteenSeriesLog F (-z) (-u) =
      (4 * Real.pi : ℂ) ^ nrComplexPlaces F * Complex.exp (((1 - z) / 2) * u) *
        (Complex.exp (-u) * I (1 - α) (-z) (-u)) := by
    rw [hS2]
    have hexp_u : Complex.exp (((1 - (-z)) / 2) * (-u)) =
        Complex.exp (((1 - z) / 2) * u) * Complex.exp (-u) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hexp_u]
    linear_combination
      (2 * (Complex.exp (((1 - z) / 2) * u) * Complex.exp (-u)) *
        ((4 * Real.pi : ℂ) ^ nrComplexPlaces F / 2) * I (1 - α) (-z) (-u)) * hA_inv2
  have hpow2 : (4 * Real.pi : ℂ) ^ nrComplexPlaces F * (2 : ℂ) ^ nrRealPlaces F =
      (2 : ℂ) ^ Module.finrank ℚ F * (Real.pi : ℂ) ^ nrComplexPlaces F := by
    have hr := card_add_two_mul_card_eq_rank F
    rw [mul_pow, show (4 : ℂ) = (2 : ℂ) ^ 2 by norm_num, ← pow_mul, mul_right_comm, ← pow_add,
      show 2 * nrComplexPlaces F + nrRealPlaces F = Module.finrank ℚ F by omega]
  have hexp1 : Complex.exp (((1 - z) / 2) * u) * (1 - Complex.exp ((z - 1) * u)) =
      Complex.exp (((1 - z) / 2) * u) - Complex.exp (((z - 1) / 2) * u) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; ring
  have hexp2 : Complex.exp (((1 - z) / 2) * u) * (Complex.exp (z * u) - Complex.exp (-u)) =
      Complex.exp (((-z - 1) / 2) * (-u)) - Complex.exp (((1 - (-z)) / 2) * (-u)) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]; congr 2 <;> ring
  rw [guinandIotaLog_apply, guinandIotaLog_apply, hS1_mul, hS2_mul, ← hJ]
  have hdiff : I c z u - I α z u = guinandResidueLog F z u := hshift
  rw [guinandResidueLog_apply] at hdiff
  linear_combination
    (4 * Real.pi : ℂ) ^ nrComplexPlaces F * Complex.exp (((1 - z) / 2) * u) * hdiff +
    (laurentLeadZero F : ℂ) * (completedZetaOmega F z * (Complex.exp (((1 - z) / 2) * u) -
      Complex.exp (((z - 1) / 2) * u)) + completedZetaOmega F (-z) *
      (Complex.exp (((-z - 1) / 2) * (-u)) - Complex.exp (((1 - (-z)) / 2) * (-u)))) * hpow2 +
    (4 * Real.pi : ℂ) ^ nrComplexPlaces F * (2 : ℂ) ^ nrRealPlaces F *
      (laurentLeadZero F : ℂ) * (completedZetaOmega F z * hexp1 +
        completedZetaOmega F (-z) * hexp2)

/-- **Theorem 2.1 (Principal branch, Eq. `\label{main eqn}`)**: for
$z \notin \{0, 1, -1\}$ and $\mathrm{Re}(x) > 0$,
$\mathcal{I}_{\mathbb{F}, z}(x) = \mathcal{I}_{\mathbb{F}, -z}(x^{-1})$. -/
theorem guinandIota_eq {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hzm1 : z ≠ -1) {x : ℂ}
    (hx : 0 < x.re) :
    guinandIota F z x = guinandIota F (-z) x⁻¹ := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  have hxinv : 0 < x⁻¹.re := by
    rw [Complex.inv_re]; exact div_pos hx (Complex.normSq_pos.mpr hx0)
  have harg : x.arg ≠ Real.pi := by
    have hlt := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hx)
    intro hpi; rw [hpi, abs_of_pos Real.pi_pos] at hlt; linarith [Real.pi_pos]
  have hu : |(Complex.log x).im| < Real.pi * (Module.finrank ℚ F : ℝ) / 2 := by
    have hd1 : (1 : ℝ) ≤ Module.finrank ℚ F :=
      Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (Module.finrank_pos (R := ℚ) (M := F)).ne')
    rw [Complex.log_im]
    exact (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hx)).trans_le (by nlinarith [Real.pi_pos])
  rw [guinandIota_eq_guinandIotaLog F z hx, guinandIota_eq_guinandIotaLog F (-z) hxinv,
    Complex.log_inv x harg]
  exact guinandIotaLog_eq F hz0 hz1 hzm1 hu

end Theorem21

/-! ### Part 4: Corollary 2.3 — Classical Ramanujan–Guinand Identity -/

section Corollary23

/-- Classical Ramanujan–Guinand left-hand side $\mathcal{I}_z(x)$ (Eq. `\label{RG id}`). -/
noncomputable def ramanujanGuinandLHS (z x : ℂ) : ℂ :=
  4 * x ^ (1 / 2 : ℂ) * (∑' n : ℕ, if n = 0 then 0 else
      divisorSumC (-z) n * (n : ℂ) ^ (z / 2) *
        Complex.besselKC (z / 2) (2 * Real.pi * (n : ℂ) * x)) +
    riemannOmega z * (x ^ ((1 - z) / 2) - x ^ ((z - 1) / 2))

/-- Function-level unfolding equation for `ramanujanGuinandLHS`. -/
theorem ramanujanGuinandLHS_def :
    ramanujanGuinandLHS = fun z x ↦
      4 * x ^ (1 / 2 : ℂ) * (∑' n : ℕ, if n = 0 then 0 else
          divisorSumC (-z) n * (n : ℂ) ^ (z / 2) *
            Complex.besselKC (z / 2) (2 * Real.pi * (n : ℂ) * x)) +
        riemannOmega z * (x ^ ((1 - z) / 2) - x ^ ((z - 1) / 2)) := by
  rfl

/-- Pointwise evaluation equation for `ramanujanGuinandLHS`. -/
@[simp]
theorem ramanujanGuinandLHS_apply (z x : ℂ) :
    ramanujanGuinandLHS z x =
      4 * x ^ (1 / 2 : ℂ) * (∑' n : ℕ, if n = 0 then 0 else
          divisorSumC (-z) n * (n : ℂ) ^ (z / 2) *
            Complex.besselKC (z / 2) (2 * Real.pi * (n : ℂ) * x)) +
        riemannOmega z * (x ^ ((1 - z) / 2) - x ^ ((z - 1) / 2)) := by
  rfl

/-- Over $\mathbb{Q}$, `guinandIota ℚ z x` specializes to `ramanujanGuinandLHS z x` on
$\mathrm{Re}(x) > 0$. -/
theorem guinandIota_rat_eq_ramanujanGuinandLHS (z : ℂ) {x : ℂ} (hx : 0 < x.re) :
    guinandIota ℚ z x = ramanujanGuinandLHS z x := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  have hpi_x0 : (Real.pi : ℂ) * x ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hx0
  have hrank : Module.finrank ℚ ℚ = 1 := Module.finrank_self ℚ
  have hcpx : nrComplexPlaces ℚ = 0 := nrComplexPlaces_eq_zero_of_finrank_eq_one hrank
  have hseries : fieldSteenSeries ℚ z x = 2 * ((Real.pi : ℂ) * x) ^ (z / 2) *
      ∑' n : ℕ, if n = 0 then 0 else
        divisorSumC (-z) n * (n : ℂ) ^ (z / 2) *
          Complex.besselKC (z / 2) (2 * Real.pi * (n : ℂ) * x) := by
    rw [fieldSteenSeries_apply, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte, hrank, pow_one, absDiscr_rat, Nat.cast_one, div_one,
        fieldDivisorSum_rat]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hw_re : 0 < ((Real.pi : ℂ) * (n : ℂ) * x).re := by
        rw [show (Real.pi : ℂ) * (n : ℂ) * x = ((Real.pi * (n : ℝ) : ℝ) : ℂ) * x by
          push_cast; ring, Complex.re_ofReal_mul]
        exact mul_pos (mul_pos Real.pi_pos hn_pos) hx
      have harg : (Real.pi : ℂ) * (n : ℂ) * x = ((n : ℝ) : ℂ) * ((Real.pi : ℂ) * x) := by
        push_cast; ring
      have hpow : ((Real.pi : ℂ) * (n : ℂ) * x) ^ (z / 2) =
          (n : ℂ) ^ (z / 2) * ((Real.pi : ℂ) * x) ^ (z / 2) := by
        rw [harg, Complex.cpow_def_of_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne')
          hpi_x0), Complex.log_ofReal_mul hn_pos hpi_x0, add_mul, Complex.exp_add,
          ← Complex.ofReal_natCast n,
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne'),
          Complex.ofReal_log hn_pos.le, Complex.cpow_def_of_ne_zero hpi_x0]
      rw [steenVF_rat_sq z hw_re, hpow]; ring
  have hpi_inv : ((Real.pi : ℂ) * x) ^ (-z / 2) * ((Real.pi : ℂ) * x) ^ (z / 2) = 1 := by
    rw [← Complex.cpow_add _ _ hpi_x0, show -z / 2 + z / 2 = 0 by ring, Complex.cpow_zero]
  rw [guinandIota_apply, ramanujanGuinandLHS_apply, hrank, absDiscr_rat, hcpx, laurentLeadZero_rat,
    completedZetaOmega_rat, hseries]
  simp only [pow_one, Nat.cast_one, div_one, pow_zero, mul_one, Complex.ofReal_neg,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  linear_combination (4 * x ^ (1 / 2 : ℂ) * ∑' n : ℕ, if n = 0 then 0 else
    divisorSumC (-z) n * (n : ℂ) ^ (z / 2) *
      Complex.besselKC (z / 2) (2 * Real.pi * (n : ℂ) * x)) * hpi_inv

/-- **Corollary 2.3 (`\label{Guinand from main thm}`, Eq. `\label{RG id}`)**: for
$z \notin \{0, 1, -1\}$ and $\mathrm{Re}(x) > 0$,
$\mathcal{I}_z(x) = \mathcal{I}_{-z}(x^{-1})$. -/
theorem ramanujanGuinandLHS_eq {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hzm1 : z ≠ -1) {x : ℂ}
    (hx : 0 < x.re) :
    ramanujanGuinandLHS z x = ramanujanGuinandLHS (-z) x⁻¹ := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  have hxinv : 0 < x⁻¹.re := by
    rw [Complex.inv_re]; exact div_pos hx (Complex.normSq_pos.mpr hx0)
  rw [← guinandIota_rat_eq_ramanujanGuinandLHS z hx,
    ← guinandIota_rat_eq_ramanujanGuinandLHS (-z) hxinv]
  exact guinandIota_eq ℚ hz0 hz1 hzm1 hx

end Corollary23

end Papers.arxiv_2608_07094
