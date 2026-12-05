module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raul Hindov, Evgeniy Lokharu, "On a class
   of sharp Sobolev type estimates with weights", arXiv:2605.25637,
   https://arxiv.org/abs/2605.25637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_25637.ExplicitSolver

import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Iterated Rolle Zero-Counting, Beta Integral, and 1D Boggio Kernel Base

This module establishes the Rolle zero-counting step, the elementary Euler beta integral for
integer powers, and the base definitions and positivity of the 1D Boggio Green kernel.

## Main declarations

* `Papers.arxiv_2605_25637.HasStrictZerosIn`, `rolle_step_interior`,
  `rolle_step_with_endpoints`, `rolle_top_zeros`, `isPolyharmonicBVP_top_monotoneOn`, and
  `rolle_maximal_interval_vanish`: iterated Rolle zero-counting and plateau vanishing for
  `IsPolyharmonicBVP`.
* `Papers.arxiv_2605_25637.beta_integral_nat`: Euler beta integral for natural exponents.
* `Papers.arxiv_2605_25637.boggioLeft` and `Papers.arxiv_2605_25637.boggioGreenKernel`:
  symmetric 1D Boggio Green kernel with endpoint reflection and strict positivity on
  `(0, 1) × (0, 1)`.

## Source correspondence

* `Final_arxiv_valid.tex` (`arXiv:2605.25637`):
  - Subsection 2.1 (lines 295–301, Rolle zero-counting and plateau vanishing on interior intervals
    in the proof of `\label{lemma}`);
  - Section 1 (`beta_integral_nat` for Example 1, and Boggio Green kernel base for Section 2 and
    Example 3).

## Formalization Notes

* Subsection 2.1 (line 297 of `Final_arxiv_valid.tex`) slips writing "strictly negative" where
  strict positivity (`w > 0` of `\label{lemma}`) is meant; the Rolle zero-counting and plateau
  lemmas below formalize the interior-zero exclusion step accurately.
-/

@[expose] public section

namespace Papers.arxiv_2605_25637

open MeasureTheory Set Filter Topology

private lemma zero_le_one_r : (0 : ℝ) ≤ 1 := zero_le_one

private lemma mem_uIcc_r {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : x ∈ uIcc (0 : ℝ) 1 := by
  rw [uIcc_of_le zero_le_one_r]
  exact hx

private lemma ac_const_mul_r {c : ℝ} {g : ℝ → ℝ} {a b : ℝ}
    (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun x => c * g x) a b := by
  refine LipschitzWith.comp_absolutelyContinuousOnInterval (K := ‖c‖₊) ?_ hg
  intro x y
  simp only [edist_dist, Real.dist_eq, ← mul_sub, abs_mul]
  have hc : (‖c‖₊ : ℝ) = |c| := Real.norm_eq_abs c
  rw [ENNReal.ofReal_mul (abs_nonneg _), ← hc, ENNReal.ofReal_coe_nnreal]

/-! ### Iterated Rolle zero-counting and monotonicity of `w^{(2k-1)}` -/

/-- Strictly increasing tuple of `n` zeros of `u` inside the open interval `(a, b)`. -/
def HasStrictZerosIn (u : ℝ → ℝ) (n : ℕ) (a b : ℝ) : Prop :=
  ∃ z : Fin n → ℝ, StrictMono z ∧ ∀ i, z i ∈ Ioo a b ∧ u (z i) = 0

/-- Congruence of `HasStrictZerosIn` under `EqOn u v (Ioo a b)`. -/
theorem HasStrictZerosIn.congr {u v : ℝ → ℝ} {n : ℕ} {a b : ℝ}
    (hu : HasStrictZerosIn u n a b) (heq : EqOn u v (Ioo a b)) :
    HasStrictZerosIn v n a b := by
  obtain ⟨z, hmono, hz⟩ := hu
  exact ⟨z, hmono, fun i => ⟨(hz i).1, (heq (hz i).1).symm.trans (hz i).2⟩⟩

/-- Interior Rolle step: `n + 1` strict zeros in `(a, b)` produce `n` strict zeros of `deriv u`
in `(a, b)`. -/
theorem rolle_step_interior {u : ℝ → ℝ} {n : ℕ} {a b : ℝ}
    (hu_cont : ContinuousOn u (Ioo a b))
    (hz : HasStrictZerosIn u (n + 1) a b) :
    HasStrictZerosIn (deriv u) n a b := by
  obtain ⟨z, hmono, hzi⟩ := hz
  have h_ex : ∀ i : Fin n, ∃ ξ ∈ Ioo (z i.castSucc) (z i.succ), deriv u ξ = 0 := by
    intro i
    have hlt : z i.castSucc < z i.succ := hmono (Fin.lt_def.mpr (by simp))
    have hsub : Icc (z i.castSucc) (z i.succ) ⊆ Ioo a b :=
      Icc_subset_Ioo (hzi i.castSucc).1.1 (hzi i.succ).1.2
    exact exists_deriv_eq_zero hlt (hu_cont.mono hsub)
      ((hzi i.castSucc).2.trans (hzi i.succ).2.symm)
  choose ξ hξ_mem hξ_deriv using h_ex
  refine ⟨ξ, fun i j hij => ?_, fun i => ?_⟩
  · have hij_le : i.succ ≤ j.castSucc := Fin.succ_le_castSucc_iff.mpr hij
    calc
      ξ i < z i.succ := (hξ_mem i).2
      _ ≤ z j.castSucc := hmono.monotone hij_le
      _ < ξ j := (hξ_mem j).1
  · exact ⟨⟨(hzi i.castSucc).1.1.trans (hξ_mem i).1,
      (hξ_mem i).2.trans (hzi i.succ).1.2⟩, hξ_deriv i⟩

/-- Boundary-augmented Rolle step on `[0, 1]`: `u(0) = u(1) = 0` and `n` strict zeros in `(0, 1)`
produce `n + 1` strict zeros of `deriv u` in `(0, 1)`. -/
theorem rolle_step_with_endpoints {u : ℝ → ℝ} {n : ℕ}
    (hu_cont : ContinuousOn u (Icc (0 : ℝ) 1))
    (hu0 : u 0 = 0) (hu1 : u 1 = 0) (hz : HasStrictZerosIn u n 0 1) :
    HasStrictZerosIn (deriv u) (n + 1) 0 1 := by
  obtain ⟨z, hmono, hzi⟩ := hz
  let w : Fin (n + 2) → ℝ := fun i =>
    if h0 : (i : ℕ) = 0 then 0
    else if hlast : (i : ℕ) = n + 1 then 1
    else z ⟨(i : ℕ) - 1, by omega⟩
  have hw_val : ∀ i : Fin (n + 2), u (w i) = 0 := by
    intro i
    dsimp only [w]
    split_ifs
    · exact hu0
    · exact hu1
    · exact (hzi _).2
  have hw_mem : ∀ i : Fin (n + 2), w i ∈ Icc (0 : ℝ) 1 := by
    intro i
    dsimp only [w]
    split_ifs
    · exact left_mem_Icc.mpr zero_le_one_r
    · exact right_mem_Icc.mpr zero_le_one_r
    · exact Ioo_subset_Icc_self (hzi _).1
  have hw_strict : StrictMono w := by
    intro i j hij
    have hij_nat : (i : ℕ) < (j : ℕ) := hij
    dsimp only [w]
    split_ifs with hi0 hiL hj0 hjL hj0' hjL'
    · omega
    · exact zero_lt_one
    · exact (hzi _).1.1
    · omega
    · omega
    · omega
    · omega
    · exact (hzi _).1.2
    · exact hmono (Fin.lt_def.mpr (by simp; omega))
  have h_ex : ∀ i : Fin (n + 1), ∃ ξ ∈ Ioo (w i.castSucc) (w i.succ), deriv u ξ = 0 := by
    intro i
    have hlt : w i.castSucc < w i.succ := hw_strict (Fin.lt_def.mpr (by simp))
    have hsub_icc : Icc (w i.castSucc) (w i.succ) ⊆ Icc (0 : ℝ) 1 :=
      Icc_subset_Icc (hw_mem i.castSucc).1 (hw_mem i.succ).2
    exact exists_deriv_eq_zero hlt (hu_cont.mono hsub_icc)
      ((hw_val i.castSucc).trans (hw_val i.succ).symm)
  choose ξ hξ_mem hξ_deriv using h_ex
  refine ⟨ξ, fun i j hij => ?_, fun i => ?_⟩
  · calc
      ξ i < w i.succ := (hξ_mem i).2
      _ ≤ w j.castSucc := hw_strict.monotone (Fin.succ_le_castSucc_iff.mpr hij)
      _ < ξ j := (hξ_mem j).1
  · exact ⟨⟨(hw_mem i.castSucc).1.trans_lt (hξ_mem i).1,
      (hξ_mem i).2.trans_le (hw_mem i.succ).2⟩, hξ_deriv i⟩

/-- Iterated Rolle zero-counting: if `IsPolyharmonicBVP k w f` has an interior zero `w(x₀) = 0`
in `(0, 1)`, then `w^{(2k-1)}` has at least two distinct zeros in `(0, 1)`. -/
theorem rolle_top_zeros {k : ℕ} {w f : ℝ → ℝ} (hw : IsPolyharmonicBVP k w f)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) (hwx₀ : w x₀ = 0) :
    HasStrictZerosIn (iteratedDerivWithin (2 * k - 1) w (Icc (0 : ℝ) 1)) 2 0 1 := by
  have hk1 : 1 ≤ k := hw.hk
  have hlower : ∀ j : ℕ, j < k →
      HasStrictZerosIn (iteratedDerivWithin (j + 1) w (Icc (0 : ℝ) 1)) (j + 2) 0 1 := by
    intro j hj
    induction j with
    | zero =>
      have h0 : HasStrictZerosIn (iteratedDerivWithin 0 w (Icc (0 : ℝ) 1)) 1 0 1 := by
        refine ⟨fun _ => x₀, fun i j h => absurd h (by omega), fun _ => ?_⟩
        simpa [iteratedDerivWithin_zero] using ⟨hx₀, hwx₀⟩
      have heq : EqOn (deriv (iteratedDerivWithin 0 w (Icc (0 : ℝ) 1)))
          (iteratedDerivWithin 1 w (Icc (0 : ℝ) 1)) (Ioo (0 : ℝ) 1) := fun x hx =>
        (hw.hasDerivAt_iteratedDeriv_Ioo (j := 0) (by omega) x hx).deriv
      have hcont := hw.continuousOn_iteratedDeriv (j := 0) (by omega)
      have hbc0 := hw.bc 0 hk1
      exact (rolle_step_with_endpoints hcont hbc0.1 hbc0.2 h0).congr heq
    | succ r ih =>
      have hr : r < k := by omega
      have h_ih := ih hr
      have hr1_lt : r + 1 < 2 * k - 1 := by omega
      have heq : EqOn (deriv (iteratedDerivWithin (r + 1) w (Icc (0 : ℝ) 1)))
          (iteratedDerivWithin (r + 2) w (Icc (0 : ℝ) 1)) (Ioo (0 : ℝ) 1) := fun x hx =>
        (hw.hasDerivAt_iteratedDeriv_Ioo hr1_lt x hx).deriv
      have hcont := hw.continuousOn_iteratedDeriv (by omega : r + 1 ≤ 2 * k - 1)
      have hbc := hw.bc (r + 1) hj
      exact (rolle_step_with_endpoints hcont hbc.1 hbc.2 h_ih).congr heq
  have hk_zeros : HasStrictZerosIn (iteratedDerivWithin k w (Icc (0 : ℝ) 1)) (k + 1) 0 1 := by
    have h := hlower (k - 1) (by omega)
    have heq1 : k - 1 + 1 = k := by omega
    have heq2 : k - 1 + 2 = k + 1 := by omega
    rwa [heq1, heq2] at h
  have hupper : ∀ r : ℕ, r ≤ k - 1 →
      HasStrictZerosIn (iteratedDerivWithin (k + r) w (Icc (0 : ℝ) 1)) (k + 1 - r) 0 1 := by
    intro r hr
    induction r with
    | zero => simpa using hk_zeros
    | succ r ih =>
      have h_ih := ih (by omega)
      have hkr_lt : k + r < 2 * k - 1 := by omega
      have hcont : ContinuousOn (iteratedDerivWithin (k + r) w (Icc (0 : ℝ) 1)) (Ioo (0 : ℝ) 1) :=
        (hw.continuousOn_iteratedDeriv (by omega : k + r ≤ 2 * k - 1)).mono Ioo_subset_Icc_self
      have heq : EqOn (deriv (iteratedDerivWithin (k + r) w (Icc (0 : ℝ) 1)))
          (iteratedDerivWithin (k + (r + 1)) w (Icc (0 : ℝ) 1)) (Ioo (0 : ℝ) 1) := fun x hx =>
        (hw.hasDerivAt_iteratedDeriv_Ioo hkr_lt x hx).deriv
      have hcount : k + 1 - r = (k + 1 - (r + 1)) + 1 := by omega
      rw [hcount] at h_ih
      exact (rolle_step_interior hcont h_ih).congr heq
  have hfinal := hupper (k - 1) le_rfl
  have heq1 : k + (k - 1) = 2 * k - 1 := by omega
  have heq2 : k + 1 - (k - 1) = 2 := by omega
  rwa [heq1, heq2] at hfinal

/-- For `IsPolyharmonicBVP k w f` with `f ≥ 0` a.e. on `(0, 1)`, the signed top derivative
`x ↦ (-1)^k w^{(2k-1)}(x)` is monotone nondecreasing on `[0, 1]`. -/
theorem isPolyharmonicBVP_top_monotoneOn {k : ℕ} {w f : ℝ → ℝ} (hw : IsPolyharmonicBVP k w f)
    (hf : ∀ᵐ x ∂volume, x ∈ Ioo (0 : ℝ) 1 → 0 ≤ f x) :
    MonotoneOn (fun x => (-1 : ℝ) ^ k * iteratedDerivWithin (2 * k - 1) w (Icc (0 : ℝ) 1) x)
      (Icc (0 : ℝ) 1) := by
  intro a ha b hb hab
  let g : ℝ → ℝ := fun x => (-1 : ℝ) ^ k * iteratedDerivWithin (2 * k - 1) w (Icc (0 : ℝ) 1) x
  have hsub : uIcc a b ⊆ uIcc (0 : ℝ) 1 := uIcc_subset_uIcc (mem_uIcc_r ha) (mem_uIcc_r hb)
  have hac_g : AbsolutelyContinuousOnInterval g a b := ac_const_mul_r (hw.ac_top.mono hsub)
  have hae_deriv : ∀ᵐ x ∂volume, x ∈ uIoc a b → HasDerivAt g (f x) x := by
    filter_upwards [hw.ae_deriv_top, hw.ode, volume.ae_ne 1] with x hdw hode hx1 hmem
    rw [uIoc_of_le hab] at hmem
    have hx_uoc01 : x ∈ uIoc (0 : ℝ) 1 := by
      rw [uIoc_of_le zero_le_one_r]
      exact ⟨ha.1.trans_lt hmem.1, hmem.2.trans hb.2⟩
    have hx_oo : x ∈ Ioo (0 : ℝ) 1 := ⟨ha.1.trans_lt hmem.1, lt_of_le_of_ne (hmem.2.trans hb.2) hx1⟩
    have hdg : HasDerivAt g ((-1 : ℝ) ^ k * iteratedDerivWithin (2 * k) w (Icc (0 : ℝ) 1) x) x :=
      (hdw hx_uoc01).const_mul ((-1 : ℝ) ^ k)
    rwa [hode hx_oo] at hdg
  have hftc : ∫ x in a..b, f x = g b - g a := hac_g.integral_eq_sub_of_ae_hasDerivAt hae_deriv
  have hint_nn : 0 ≤ ∫ x in a..b, f x := by
    refine intervalIntegral.integral_nonneg_of_ae_restrict hab ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hf, volume.ae_ne 0, volume.ae_ne 1] with x hfx hx0 hx1 hmem
    exact hfx ⟨lt_of_le_of_ne (ha.1.trans hmem.1) hx0.symm,
      lt_of_le_of_ne (hmem.2.trans hb.2) hx1⟩
  change g a ≤ g b
  linarith

/-- Plateau vanishing for interior zeros: if `IsPolyharmonicBVP k w f` has `w(x₀) = 0` at an
interior point `x₀ ∈ (0, 1)` and `f ≥ 0` a.e., then `w^{(2k-1)} ≡ 0` and `∫ f = 0` on a
nondegenerate subinterval `[a, b] ⊆ (0, 1)`. -/
theorem rolle_maximal_interval_vanish {k : ℕ} {w f : ℝ → ℝ} (hw : IsPolyharmonicBVP k w f)
    (hf : ∀ᵐ x ∂volume, x ∈ Ioo (0 : ℝ) 1 → 0 ≤ f x)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) (hwx₀ : w x₀ = 0) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧
      EqOn (iteratedDerivWithin (2 * k - 1) w (Icc (0 : ℝ) 1)) 0 (Icc a b) ∧
      ∫ x in a..b, f x = 0 := by
  obtain ⟨z, hmono, hz⟩ := rolle_top_zeros hw hx₀ hwx₀
  refine ⟨z 0, z 1, (hz 0).1.1, hmono (by decide : (0 : Fin 2) < 1), (hz 1).1.2, ?_, ?_⟩
  · have hm := isPolyharmonicBVP_top_monotoneOn hw hf
    intro x hx
    have h0 : (-1 : ℝ) ^ k * iteratedDerivWithin (2 * k - 1) w (Icc (0 : ℝ) 1) (z 0) = 0 := by
      rw [(hz 0).2, mul_zero]
    have h1 : (-1 : ℝ) ^ k * iteratedDerivWithin (2 * k - 1) w (Icc (0 : ℝ) 1) (z 1) = 0 := by
      rw [(hz 1).2, mul_zero]
    have hx_icc : x ∈ Icc (0 : ℝ) 1 := ⟨(hz 0).1.1.le.trans hx.1, hx.2.trans (hz 1).1.2.le⟩
    have hle : 0 ≤ (-1 : ℝ) ^ k * iteratedDerivWithin (2 * k - 1) w (Icc (0 : ℝ) 1) x :=
      h0.symm.trans_le (hm (Ioo_subset_Icc_self (hz 0).1) hx_icc hx.1)
    have hge : (-1 : ℝ) ^ k * iteratedDerivWithin (2 * k - 1) w (Icc (0 : ℝ) 1) x ≤ 0 :=
      (hm hx_icc (Ioo_subset_Icc_self (hz 1).1) hx.2).trans_eq h1
    have hmul : (-1 : ℝ) ^ k * iteratedDerivWithin (2 * k - 1) w (Icc (0 : ℝ) 1) x = 0 :=
      le_antisymm hge hle
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero k (by norm_num))
  · have hab : z 0 ≤ z 1 := (hmono (by decide : (0 : Fin 2) < 1)).le
    have hsub : uIcc (z 0) (z 1) ⊆ uIcc (0 : ℝ) 1 :=
      uIcc_subset_uIcc (mem_uIcc_r (Ioo_subset_Icc_self (hz 0).1))
        (mem_uIcc_r (Ioo_subset_Icc_self (hz 1).1))
    let g : ℝ → ℝ := fun x => (-1 : ℝ) ^ k * iteratedDerivWithin (2 * k - 1) w (Icc (0 : ℝ) 1) x
    have hac_g : AbsolutelyContinuousOnInterval g (z 0) (z 1) :=
      ac_const_mul_r (hw.ac_top.mono hsub)
    have hae_deriv : ∀ᵐ x ∂volume, x ∈ uIoc (z 0) (z 1) → HasDerivAt g (f x) x := by
      filter_upwards [hw.ae_deriv_top, hw.ode] with x hdw hode hmem
      rw [uIoc_of_le hab] at hmem
      have hx_uoc01 : x ∈ uIoc (0 : ℝ) 1 := by
        rw [uIoc_of_le zero_le_one_r]
        exact ⟨(hz 0).1.1.trans hmem.1, hmem.2.trans (hz 1).1.2.le⟩
      have hx_oo : x ∈ Ioo (0 : ℝ) 1 := ⟨(hz 0).1.1.trans hmem.1, hmem.2.trans_lt (hz 1).1.2⟩
      have hdg : HasDerivAt g ((-1 : ℝ) ^ k * iteratedDerivWithin (2 * k) w (Icc (0 : ℝ) 1) x) x :=
        (hdw hx_uoc01).const_mul ((-1 : ℝ) ^ k)
      rwa [hode hx_oo] at hdg
    rw [hac_g.integral_eq_sub_of_ae_hasDerivAt hae_deriv]
    simp [g, (hz 0).2, (hz 1).2]

/-! ### Elementary Beta integral and 1D Boggio Green kernel -/

/-- Exact Euler beta integral for nonnegative integers:
`∫_0^1 u^a (1 - u)^b du = a! b! / (a + b + 1)!`. -/
theorem beta_integral_nat (a b : ℕ) :
    ∫ u in (0 : ℝ)..1, u ^ a * (1 - u) ^ b =
      ((a.factorial * b.factorial : ℕ) : ℝ) / (((a + b + 1).factorial : ℕ) : ℝ) := by
  induction a generalizing b with
  | zero =>
    have hcomp : ∫ u in (0 : ℝ)..1, (1 - u) ^ b = ∫ u in (0 : ℝ)..1, u ^ b := by
      simpa using intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ b) 1
        (a := (0 : ℝ)) (b := 1)
    have h0 : (fun u : ℝ => u ^ 0 * (1 - u) ^ b) = fun u : ℝ => (1 - u) ^ b := by
      ext u
      simp
    rw [h0, hcomp, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero b), sub_zero, Nat.zero_add,
      Nat.factorial_zero, one_mul, Nat.factorial_succ]
    push_cast
    have hne : (b.factorial : ℝ) ≠ 0 := by positivity
    have hne1 : (b : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hne, hne1]
  | succ a ih =>
    let f : ℝ → ℝ := fun u => u ^ (a + 1)
    let f' : ℝ → ℝ := fun u => ((a + 1 : ℕ) : ℝ) * u ^ a
    let g : ℝ → ℝ := fun u => -((1 - u) ^ (b + 1) / ((b + 1 : ℕ) : ℝ))
    let g' : ℝ → ℝ := fun u => (1 - u) ^ b
    have hf : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt f (f' x) x := fun x _ => by
      simpa [f, f'] using hasDerivAt_pow (a + 1) x
    have hg : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt g (g' x) x := fun x _ => by
      have h1 : HasDerivAt (fun u : ℝ => 1 - u) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub 1
      have h2 : HasDerivAt (fun u : ℝ => (1 - u) ^ (b + 1))
          (((b + 1 : ℕ) : ℝ) * (1 - x) ^ b * (-1)) x :=
        (hasDerivAt_pow (b + 1) (1 - x)).comp x h1
      have h3 : HasDerivAt g
          (-((((b + 1 : ℕ) : ℝ) * (1 - x) ^ b * (-1)) / ((b + 1 : ℕ) : ℝ))) x :=
        (h2.div_const _).neg
      have hne : ((b + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have heq_val : -((((b + 1 : ℕ) : ℝ) * (1 - x) ^ b * (-1)) / ((b + 1 : ℕ) : ℝ)) = g' x := by
        dsimp only [g']
        field_simp [hne]
      rwa [heq_val] at h3
    have hf_cont : Continuous f' := by dsimp [f']; fun_prop
    have hg_cont : Continuous g' := by dsimp [g']; fun_prop
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hf hg
      (hf_cont.intervalIntegrable (0 : ℝ) 1) (hg_cont.intervalIntegrable (0 : ℝ) 1)
    have hf0 : f 0 = 0 := by simp [f]
    have hg1 : g 1 = 0 := by simp [g]
    rw [hg1, hf0, mul_zero, zero_mul, sub_zero, zero_sub] at hibp
    have hL : ∫ x in (0 : ℝ)..1, f x * g' x = ∫ u in (0 : ℝ)..1, u ^ (a + 1) * (1 - u) ^ b := rfl
    have hR : -∫ x in (0 : ℝ)..1, f' x * g x =
        (((a + 1 : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ)) * ∫ u in (0 : ℝ)..1, u ^ a * (1 - u) ^ (b + 1) := by
      have heq : (fun x => f' x * g x) =
          fun x => -(((a + 1 : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ)) * (x ^ a * (1 - x) ^ (b + 1)) := by
        ext x
        dsimp only [f', g]
        ring
      rw [heq, intervalIntegral.integral_const_mul]
      ring
    rw [← hL, hibp, hR, ih (b + 1)]
    have hfac_a : ((a + 1).factorial : ℝ) = ((a + 1 : ℕ) : ℝ) * (a.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ a
    have hfac_b : ((b + 1).factorial : ℝ) = ((b + 1 : ℕ) : ℝ) * (b.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ b
    have hsum : a + 1 + b + 1 = a + (b + 1) + 1 := by omega
    rw [hsum]
    push_cast
    rw [hfac_a, hfac_b]
    have hb1 : (b : ℝ) + 1 ≠ 0 := by positivity
    have hden : ((a + (b + 1) + 1).factorial : ℝ) ≠ 0 := by positivity
    field_simp [hb1, hden]
    push_cast
    ring

/-- Left branch of the 1D Boggio Green kernel for `x ≤ y`:
`((k - 1)!^2)⁻¹ * ∫_0^{x(1 - y)} t^{k-1} (t + y - x)^{k-1} dt`. -/
noncomputable def boggioLeft (k : ℕ) (x y : ℝ) : ℝ :=
  ((k - 1).factorial ^ 2 : ℝ)⁻¹ *
    ∫ t in (0 : ℝ)..(x * (1 - y)), t ^ (k - 1) * (t + y - x) ^ (k - 1)

/-- Definitional expansion of `boggioLeft`. -/
theorem boggioLeft_def (k : ℕ) (x y : ℝ) :
    boggioLeft k x y =
      ((k - 1).factorial ^ 2 : ℝ)⁻¹ *
        ∫ t in (0 : ℝ)..(x * (1 - y)), t ^ (k - 1) * (t + y - x) ^ (k - 1) := rfl

/-- Symmetric 1D Boggio Green kernel `G_k(x, y)` on `[0, 1] × [0, 1]`. -/
noncomputable def boggioGreenKernel (k : ℕ) (x y : ℝ) : ℝ :=
  if x ≤ y then boggioLeft k x y else boggioLeft k y x

/-- Definitional expansion of `boggioGreenKernel`. -/
theorem boggioGreenKernel_def (k : ℕ) (x y : ℝ) :
    boggioGreenKernel k x y =
      if x ≤ y then boggioLeft k x y else boggioLeft k y x := rfl

/-- Symmetry of the Boggio Green kernel: `boggioGreenKernel k x y = boggioGreenKernel k y x`. -/
theorem boggioGreenKernel_symm (k : ℕ) (x y : ℝ) :
    boggioGreenKernel k x y = boggioGreenKernel k y x := by
  dsimp only [boggioGreenKernel]
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hnot : ¬ (y ≤ x) := not_le.mpr hxy
    simp [hxy.le, hnot]
  · simp
  · have hnot : ¬ (x ≤ y) := not_le.mpr hyx
    simp [hyx.le, hnot]

/-- Endpoint reflection invariance `boggioLeft k (1 - y) (1 - x) = boggioLeft k x y`. -/
theorem boggioLeft_refl_endpoints (k : ℕ) (x y : ℝ) :
    boggioLeft k (1 - y) (1 - x) = boggioLeft k x y := by
  dsimp only [boggioLeft]
  have hlim : (1 - y) * (1 - (1 - x)) = x * (1 - y) := by ring
  have hint : (fun t : ℝ => t ^ (k - 1) * (t + (1 - x) - (1 - y)) ^ (k - 1)) =
      fun t : ℝ => t ^ (k - 1) * (t + y - x) ^ (k - 1) := by
    ext t
    ring_nf
  rw [hlim, hint]

/-- Strict positivity of `boggioLeft k x y` on `0 < x ≤ y < 1`. -/
theorem boggioLeft_pos {k : ℕ} (_hk : 1 ≤ k) {x y : ℝ} (hx0 : 0 < x) (hy1 : y < 1)
    (hxy : x ≤ y) :
    0 < boggioLeft k x y := by
  have hupper : 0 < x * (1 - y) := mul_pos hx0 (sub_pos.mpr hy1)
  have hcont : ContinuousOn (fun t : ℝ => t ^ (k - 1) * (t + y - x) ^ (k - 1))
      (Icc 0 (x * (1 - y))) := by
    fun_prop
  have hpos_int : 0 < ∫ t in (0 : ℝ)..(x * (1 - y)), t ^ (k - 1) * (t + y - x) ^ (k - 1) := by
    refine intervalIntegral.integral_pos hupper hcont ?_ ⟨(x * (1 - y)) / 2, ?_, ?_⟩
    · intro t ht
      exact mul_nonneg (pow_nonneg ht.1.le _) (pow_nonneg (by linarith [ht.1]) _)
    · exact ⟨(half_pos hupper).le, (half_lt_self hupper).le⟩
    · exact mul_pos (pow_pos (half_pos hupper) _) (pow_pos (by linarith [half_pos hupper]) _)
  have hcoeff : 0 < ((k - 1).factorial ^ 2 : ℝ)⁻¹ := by positivity
  exact mul_pos hcoeff hpos_int

/-- Strict positivity of `boggioGreenKernel k x y` on `(0, 1) × (0, 1)`. -/
theorem boggioGreenKernel_pos {k : ℕ} (hk : 1 ≤ k) {x y : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    0 < boggioGreenKernel k x y := by
  dsimp only [boggioGreenKernel]
  split_ifs with hxy
  · exact boggioLeft_pos hk hx.1 hy.2 hxy
  · exact boggioLeft_pos hk hy.1 hx.2 (le_of_not_ge hxy)

/-- Nonnegativity of `boggioGreenKernel k x y` on `[0, 1] × [0, 1]`. -/
theorem boggioGreenKernel_nonneg {k : ℕ} (hk : 1 ≤ k) {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    0 ≤ boggioGreenKernel k x y := by
  by_cases h0 : x = 0 ∨ x = 1 ∨ y = 0 ∨ y = 1
  · dsimp only [boggioGreenKernel, boggioLeft]
    rcases h0 with rfl | rfl | rfl | rfl
    · split_ifs with h
      · simp
      · have h0y : y = 0 := le_antisymm (le_of_not_ge h) hy.1
        subst h0y
        simp
    · split_ifs with h
      · have h1y : y = 1 := le_antisymm hy.2 h
        subst h1y
        simp
      · simp
    · split_ifs with h
      · have hx0 : x = 0 := le_antisymm h hx.1
        subst hx0
        simp
      · simp
    · split_ifs with h
      · simp
      · have hx1 : x = 1 := le_antisymm hx.2 (le_of_not_ge h)
        subst hx1
        simp
  · push Not at h0
    exact (boggioGreenKernel_pos hk
      ⟨lt_of_le_of_ne hx.1 (Ne.symm h0.1), lt_of_le_of_ne hx.2 h0.2.1⟩
      ⟨lt_of_le_of_ne hy.1 (Ne.symm h0.2.2.1), lt_of_le_of_ne hy.2 h0.2.2.2⟩).le

end Papers.arxiv_2605_25637
