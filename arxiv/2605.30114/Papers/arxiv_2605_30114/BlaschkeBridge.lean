/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Ransford, "On the coefficient
   formula for de Branges-Rovnyak norms", arXiv:2605.30114 (v3),
   https://arxiv.org/abs/2605.30114v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_30114.Defs
public import PaperLib.Analysis.DeBrangesRovnyak.PythagoreanSmirnov
public import PaperLib.Analysis.CoronaCauchyBeltrami.HardyBoundary

import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.InfiniteSum.Field

/-!
# Blaschke Products, Radial Dilations, and Counterexample Construction (`arXiv:2605.30114v3`)

Formalizes the technical lemmas and main counterexample theorem from Section 6 of Thomas
Ransford, *"On the coefficient formula for
de Branges--Rovnyak norms"*, `arXiv:2605.30114v3`:

* Real lacunary Blaschke condition (`\eqref{E:zerocond}`), bridge between
  `Complex.blaschkeSeqHInfty` and `Complex.IsDiskBlaschkeProductWithZeros`, and the uniform
  lower bound `\label{L:Blaschke}` (`isBlaschkeSeq_of_zeroCond`,
  `isDiskBlaschkeProductWithZeros_blaschkeSeqHInfty`, `lemma_blaschke_inf_pos`).
* Coanalytic Toeplitz action on Szegő reproducing kernels:
  `lemma_adjoint_analyticToeplitz_reproducingKernel`.
* Radial dilations `hardyRadDil` on `TauCeti.HardySpace`, `hInftyRadDil` on `H^\infty`, the
  commutation identity `\eqref{E:obs}`, and the radial-dilation calculation `\label{L:calc}`
  (`lemma_calc_radDil`).
* The general counterexample theorem: `theorem_negative_of_pythagoreanPair`
  and `theorem_negative`.

Note on `\eqref{E:zerocond}`: the lower bound $\inf_n (1 - t_{n+1}) / (1 - t_n) > 0$ is never
needed for `\label{L:Blaschke}` or `\label{T:negative}`; omitting it strictly generalizes those
results while keeping all other hypotheses intact.

## Main declarations

* `Papers.arxiv_2605_30114.isBlaschkeSeq_of_zeroCond`
* `Papers.arxiv_2605_30114.isDiskBlaschkeProductWithZeros_blaschkeSeqHInfty`
* `Papers.arxiv_2605_30114.lemma_blaschke_inf_pos`
* `Papers.arxiv_2605_30114.lemma_adjoint_analyticToeplitz_reproducingKernel`
* `Papers.arxiv_2605_30114.hardyRadDil`
* `Papers.arxiv_2605_30114.hInftyRadDil`
* `Papers.arxiv_2605_30114.adjoint_analyticToeplitz_hardyRadDil`
* `Papers.arxiv_2605_30114.lemma_calc_radDil`
* `Papers.arxiv_2605_30114.isDiskSmirnov_blaschkeSq_mul_div_sqrt`
* `Papers.arxiv_2605_30114.existsUnique_pythagoreanPair_of_blaschke_smirnov`
* `Papers.arxiv_2605_30114.theorem_negative_of_pythagoreanPair`
* `Papers.arxiv_2605_30114.theorem_negative`

## Source correspondence

* `arXiv_R2.tex`:
  - `\label{L:Blaschke}`: `lemma_blaschke_inf_pos`.
  - `\label{L:RK}`: `lemma_adjoint_analyticToeplitz_reproducingKernel`.
  - `\label{L:calc}` (`\eqref{E:obs}`): `adjoint_analyticToeplitz_hardyRadDil`, `lemma_calc_radDil`.
  - `\label{T:negative}`: `theorem_negative_of_pythagoreanPair`, `theorem_negative`.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_30114

open Complex ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal InnerProduct InnerProductSpace NNReal lp

open TauCeti DeBrangesRovnyak

/-! ### 1. Zero Condition `\eqref{E:zerocond}`, Blaschke Bridge, and Lemma `\label{L:Blaschke}` -/

section BlaschkeLowerBound

private lemma sup_zeroCond_bounds {t : ℕ → ℝ}
    (ht_mem : ∀ n : ℕ, t n ∈ Set.Ioo (0 : ℝ) 1)
    (hbd : BddAbove (Set.range fun n : ℕ ↦ (1 - t (n + 1)) / (1 - t n)))
    (hsup : sSup (Set.range fun n : ℕ ↦ (1 - t (n + 1)) / (1 - t n)) < 1 / 2) :
    let θ := sSup (Set.range fun n : ℕ ↦ (1 - t (n + 1)) / (1 - t n))
    0 < θ ∧ θ < 1 / 2 ∧
      (∀ k d : ℕ, 1 - t (k + d) ≤ θ ^ d * (1 - t k)) ∧
      StrictMono t := by
  intro θ
  have hr_pos : ∀ n : ℕ, 0 < 1 - t n := fun n ↦ sub_pos.mpr (ht_mem n).2
  have hθ_pos : 0 < θ :=
    lt_of_lt_of_le (div_pos (hr_pos 1) (hr_pos 0)) (le_csSup hbd (Set.mem_range_self 0))
  have hstep : ∀ n : ℕ, 1 - t (n + 1) ≤ θ * (1 - t n) := fun n ↦
    (div_le_iff₀ (hr_pos n)).mp (le_csSup hbd (Set.mem_range_self n))
  have hiter : ∀ k d : ℕ, 1 - t (k + d) ≤ θ ^ d * (1 - t k) := by
    intro k d
    induction d with
    | zero => simp
    | succ d ih =>
      calc 1 - t (k + (d + 1))
          = 1 - t ((k + d) + 1) := by ring_nf
        _ ≤ θ * (1 - t (k + d)) := hstep (k + d)
        _ ≤ θ * (θ ^ d * (1 - t k)) := mul_le_mul_of_nonneg_left ih hθ_pos.le
        _ = θ ^ (d + 1) * (1 - t k) := by rw [pow_succ']; ring
  have hstrict_r : StrictAnti (fun n ↦ 1 - t n) := strictAnti_nat_of_succ_lt fun n ↦ by
    have h1 : θ * (1 - t n) < 1 * (1 - t n) :=
      mul_lt_mul_of_pos_right (by linarith) (hr_pos n)
    linarith [hstep n]
  have hstrict_t : StrictMono t := fun a b hab ↦ by linarith [hstrict_r hab]
  exact ⟨hθ_pos, hsup, hiter, hstrict_t⟩

/-- Every sequence `(t n)` in `(0, 1)` satisfying the upper-ratio condition
$\sup_n (1 - t_{n+1}) / (1 - t_n) < 1/2$ satisfies the Blaschke condition. -/
theorem isBlaschkeSeq_of_zeroCond {t : ℕ → ℝ}
    (ht_mem : ∀ n : ℕ, t n ∈ Set.Ioo (0 : ℝ) 1)
    (hbd : BddAbove (Set.range fun n : ℕ ↦ (1 - t (n + 1)) / (1 - t n)))
    (hsup : sSup (Set.range fun n : ℕ ↦ (1 - t (n + 1)) / (1 - t n)) < 1 / 2) :
    Complex.IsBlaschkeSeq (fun n : ℕ ↦ (t n : ℂ)) := by
  obtain ⟨hθ_pos, hθ_half, hiter, _⟩ := sup_zeroCond_bounds ht_mem hbd hsup
  set θ := sSup (Set.range fun n : ℕ ↦ (1 - t (n + 1)) / (1 - t n))
  rw [Complex.isBlaschkeSeq_iff]
  refine ⟨fun n ↦ ?_, ?_⟩
  · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (ht_mem n).1.le]
    exact (ht_mem n).2
  · have hgeom : Summable (fun n : ℕ ↦ θ ^ n * (1 - t 0)) :=
      (summable_geometric_of_lt_one hθ_pos.le (by linarith)).mul_right _
    refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hgeom
    · rw [Complex.norm_real, Real.norm_of_nonneg (ht_mem n).1.le]
      exact sub_nonneg.mpr (ht_mem n).2.le
    · rw [Complex.norm_real, Real.norm_of_nonneg (ht_mem n).1.le]
      simpa using hiter 0 n

private lemma normalizedBlaschkeFactor_eq_diskBlaschkeFactor (a w : ℂ) :
    Complex.normalizedBlaschkeFactor a w = Complex.diskBlaschkeFactor a w := by
  rw [Complex.normalizedBlaschkeFactor_def, Complex.diskBlaschkeFactor_def]
  by_cases ha : a = 0
  · simp [ha]
  · simp only [ha, ↓reduceIte, Complex.star_def]
    have ha_norm : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha)
    have hcoeff : starRingEnd ℂ a / (‖a‖ : ℂ) = (‖a‖ : ℂ) / a := by
      rw [div_eq_div_iff ha_norm ha]
      have hsq : starRingEnd ℂ a * a = (‖a‖ : ℂ) ^ 2 := by
        simpa [sq] using Complex.conj_mul' a
      rw [hsq, sq]
    rw [hcoeff]

/-- Any bundled infinite Blaschke product `Complex.blaschkeSeqHInfty u hz` evaluates to a
`Complex.IsDiskBlaschkeProductWithZeros` on `ball (0 : ℂ) 1`. -/
theorem isDiskBlaschkeProductWithZeros_blaschkeSeqHInfty (u : Circle) {z : ℕ → ℂ}
    (hz : Complex.IsBlaschkeSeq z) :
    Complex.IsDiskBlaschkeProductWithZeros
      (Complex.evalHInftyDisc (Complex.blaschkeSeqHInfty u hz)) z := by
  rw [Complex.isDiskBlaschkeProductWithZeros_iff]
  let B := Complex.blaschkeSeqHInfty u hz
  have hB_bl : Complex.IsBlaschkeElement B :=
    Complex.isBlaschkeElement_iff.mpr (Or.inr ⟨u, z, hz, rfl⟩)
  have hB_in : Complex.IsInnerElement B := hB_bl.isInnerElement
  refine ⟨⟨hz.1, hz.2⟩, ⟨Complex.differentiableOn_evalHInftyDisc B, fun w _ ↦
    (Complex.norm_evalHInftyDisc_le B w).trans (Complex.norm_blaschkeSeqHInfty_le_one u hz), ?_⟩,
    (u : ℂ), Circle.norm_coe u, fun w hw ↦ ?_⟩
  · have hae_unit : ∀ᵐ t : UnitAddCircle ∂volume,
        Tendsto (fun r : ℝ ↦ ‖Complex.evalHInftyDisc B ((r : ℂ) * (AddCircle.toCircle t : ℂ))‖)
          (𝓝[<] (1 : ℝ)) (𝓝 1) :=
      hB_in.ae_tendsto_norm_radial_one.mono fun t ht ↦ by
        simpa only [Complex.evalHInftyDisc_def] using ht
    have hae_Ioc1 : ∀ᵐ x : ℝ ∂volume.restrict (Set.Ioc 0 1),
        Tendsto (fun r : ℝ ↦
            ‖Complex.evalHInftyDisc B ((r : ℂ) * Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I))‖)
          (𝓝[<] (1 : ℝ)) (𝓝 1) := by
      have hmp := UnitAddCircle.measurePreserving_mk 0
      rw [zero_add] at hmp
      refine (hmp.quasiMeasurePreserving.ae hae_unit).mono fun x hx ↦ ?_
      simpa only [AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp] using hx
    have hqmp : QuasiMeasurePreserving (fun θ : ℝ ↦ (2 * Real.pi)⁻¹ * θ) volume volume :=
      Measure.quasiMeasurePreserving_smul volume (inv_ne_zero Real.two_pi_pos.ne')
    have hae_vol : ∀ᵐ x : ℝ ∂volume, x ∈ Set.Ioc (0 : ℝ) 1 →
        Tendsto (fun r : ℝ ↦
            ‖Complex.evalHInftyDisc B ((r : ℂ) * Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I))‖)
          (𝓝[<] (1 : ℝ)) (𝓝 1) :=
      (ae_restrict_iff' measurableSet_Ioc).mp hae_Ioc1
    refine (ae_restrict_iff' measurableSet_Ioc).mpr ((hqmp.ae hae_vol).mono fun θ hθ hθ_mem ↦ ?_)
    have hx_mem : (2 * Real.pi)⁻¹ * θ ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨mul_pos (inv_pos.mpr Real.two_pi_pos) hθ_mem.1,
        (inv_mul_le_iff₀ Real.two_pi_pos).mpr (by simpa [mul_one] using hθ_mem.2)⟩
    have hmul : 2 * Real.pi * ((2 * Real.pi)⁻¹ * θ) = θ := by
      field_simp [Real.two_pi_pos.ne']
    simpa only [hmul, Complex.ofReal_mul] using hθ hx_mem
  · have hm : Multipliable (fun k : ℕ ↦ Complex.normalizedBlaschkeFactor (z k) w) := by
      have hsum : Summable (fun k : ℕ ↦ ‖Complex.normalizedBlaschkeFactor (z k) w - 1‖) := by
        have h1 : ∀ k : ℕ, ‖Complex.normalizedBlaschkeFactor (z k) w - 1‖ ≤
            ((1 + ‖w‖) / (1 - ‖w‖)) * (1 - ‖z k‖) ∨ ‖z k‖ ≤ 1 / 2 := by
          intro k
          by_cases hk : 1 - ‖z k‖ < 1 / 2
          · left
            have hzk0 : z k ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hk; linarith
            have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
            have hza : ‖z k‖ < 1 := mem_ball_zero_iff.mp (hz.1 k)
            have hden_pos :=
              TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hw1.le hza
            have hden_ge : 1 - ‖w‖ ≤ ‖1 - starRingEnd ℂ (z k) * w‖ := by
              have htri := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ (z k) * w)
              rw [norm_one, norm_mul, norm_conj] at htri
              linarith [mul_le_mul hza.le le_rfl (norm_nonneg w) zero_le_one]
            have hapos : 0 < ‖z k‖ := norm_pos_iff.mpr hzk0
            have hnum_le : ‖1 + (starRingEnd ℂ (z k) / (‖z k‖ : ℂ)) * w‖ ≤ 1 + ‖w‖ :=
              (norm_add_le 1 _).trans (by
                rw [norm_one, norm_mul, norm_div, norm_conj,
                  Complex.norm_of_nonneg hapos.le, div_self hapos.ne', one_mul])
            have halg :=
              Complex.one_sub_normalizedBlaschkeFactor hzk0 (norm_ne_zero_iff.mp hden_pos.ne')
            rw [norm_sub_rev, halg, norm_div, norm_mul,
              Complex.norm_of_nonneg (sub_nonneg.mpr hza.le), div_le_iff₀ hden_pos]
            calc (1 - ‖z k‖) * ‖1 + (starRingEnd ℂ (z k) / (‖z k‖ : ℂ)) * w‖
                ≤ (1 - ‖z k‖) * (1 + ‖w‖) :=
                  mul_le_mul_of_nonneg_left hnum_le (sub_nonneg.mpr hza.le)
              _ = (((1 + ‖w‖) / (1 - ‖w‖)) * (1 - ‖z k‖)) * (1 - ‖w‖) := by
                  field_simp [(sub_pos.mpr hw1).ne']
              _ ≤ (((1 + ‖w‖) / (1 - ‖w‖)) * (1 - ‖z k‖)) * ‖1 - starRingEnd ℂ (z k) * w‖ :=
                  mul_le_mul_of_nonneg_left hden_ge (by positivity)
          · right; linarith
        refine (hz.2.mul_left ((1 + ‖w‖) / (1 - ‖w‖))).of_norm_bounded_eventually ?_
        filter_upwards [hz.2.tendsto_cofinite_zero.eventually
          (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hk
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        rcases h1 k with hle | hle
        · exact hle
        · exfalso; linarith
      simpa using multipliable_one_add_of_summable hsum
    have heq_B : (u : ℂ)⁻¹ * Complex.evalHInftyDisc B w =
        ∏' k : ℕ, Complex.normalizedBlaschkeFactor (z k) w := by
      rw [Complex.evalHInftyDisc_def, Complex.bcfZeroExtend_of_mem B.1 hw,
        Complex.coe_blaschkeSeqHInfty_apply, Complex.blaschkeSeqMap_def,
        ← mul_assoc, inv_mul_cancel₀ (Circle.coe_ne_zero u), one_mul]
    rw [heq_B]
    exact hm.hasProd.congr_fun fun k ↦ (normalizedBlaschkeFactor_eq_diskBlaschkeFactor (z k) w).symm

private lemma tprod_one_sub_le_finset_prod {a : ℕ → ℝ} (ha0 : ∀ m : ℕ, 0 ≤ a m)
    (ha1 : ∀ m : ℕ, a m < 1) (hsum : Summable a) :
    0 < ∏' m : ℕ, (1 - a m) ∧
      ∀ F : Finset ℕ, ∏' m : ℕ, (1 - a m) ≤ ∏ m ∈ F, (1 - a m) := by
  have hsum_neg : Summable fun m : ℕ ↦ ‖-a m‖ := by
    simpa only [norm_neg, Real.norm_of_nonneg (ha0 _)] using hsum
  have hm : Multipliable fun m : ℕ ↦ 1 + (-a m) := multipliable_one_add_of_summable hsum_neg
  have hne : ∏' m : ℕ, (1 + (-a m)) ≠ 0 :=
    tprod_one_add_ne_zero_of_summable (fun m ↦ by linarith [ha1 m]) hsum_neg
  have hm' : Multipliable fun m : ℕ ↦ 1 - a m := by simpa only [← sub_eq_add_neg] using hm
  have hne' : ∏' m : ℕ, (1 - a m) ≠ 0 := by simpa only [← sub_eq_add_neg] using hne
  have hnn : 0 ≤ ∏' m : ℕ, (1 - a m) :=
    ge_of_tendsto hm'.hasProd (Eventually.of_forall fun s ↦
      Finset.prod_nonneg fun m _ ↦ sub_nonneg.mpr (ha1 m).le)
  refine ⟨lt_of_le_of_ne hnn hne'.symm, fun F ↦ ?_⟩
  refine le_of_tendsto hm'.hasProd ((eventually_ge_atTop F).mono fun G hFG ↦ ?_)
  rw [← Finset.prod_sdiff hFG]
  have h1 : ∏ m ∈ G \ F, (1 - a m) ≤ 1 :=
    Finset.prod_le_one₀ (fun m _ ↦ sub_nonneg.mpr (ha1 m).le) fun m _ ↦ sub_le_self 1 (ha0 m)
  have hF_nn : 0 ≤ ∏ m ∈ F, (1 - a m) :=
    Finset.prod_nonneg fun m _ ↦ sub_nonneg.mpr (ha1 m).le
  nlinarith

private lemma real_blaschkeFactor_eq {t x : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    Complex.diskBlaschkeFactor (t : ℂ) (x : ℂ) = (((t - x) / (1 - t * x) : ℝ) : ℂ) := by
  rw [Complex.diskBlaschkeFactor_def, ite_eq_right_iff.mpr fun h ↦ by
    have : t = 0 := Complex.ofReal_eq_zero.mp h; linarith [ht.1]]
  have hnorm : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht.1.le]
  rw [hnorm, div_self (Complex.ofReal_ne_zero.mpr ht.1.ne'), one_mul, Complex.star_def,
    Complex.conj_ofReal]
  push_cast; rfl

private lemma real_blaschke_hasProd_uniform_lower_bound {t : ℕ → ℝ}
    (ht_mem : ∀ n : ℕ, t n ∈ Set.Ioo (0 : ℝ) 1)
    (hbd : BddAbove (Set.range fun n : ℕ ↦ (1 - t (n + 1)) / (1 - t n)))
    (hsup : sSup (Set.range fun n : ℕ ↦ (1 - t (n + 1)) / (1 - t n)) < 1 / 2)
    {B : ℂ → ℂ} {c : ℂ} (hc : ‖c‖ = 1)
    (hprod : ∀ w ∈ ball (0 : ℂ) 1,
      HasProd (fun k : ℕ ↦ Complex.diskBlaschkeFactor (t k : ℂ) w) (c⁻¹ * B w)) :
    ∃ δ > 0, ∀ n : ℕ, δ ≤ ‖B ((t n : ℂ) ^ 2)‖ := by
  obtain ⟨hθ_pos, hθ_half, hiter, hstrict_t⟩ := sup_zeroCond_bounds ht_mem hbd hsup
  set θ := sSup (Set.range fun n : ℕ ↦ (1 - t (n + 1)) / (1 - t n))
  have hθ_lt_one : θ < 1 := by linarith
  let a₁ : ℕ → ℝ := fun m ↦ 4 * θ ^ (m + 2)
  let a₂ : ℕ → ℝ := fun m ↦ 2 * θ ^ (m + 1)
  have ha₁0 : ∀ m, 0 ≤ a₁ m := fun m ↦ by dsimp [a₁]; positivity
  have ha₁1 : ∀ m, a₁ m < 1 := fun m ↦ by
    dsimp [a₁]
    have hp : θ ^ (m + 2) ≤ θ ^ 2 := pow_le_pow_of_le_one hθ_pos.le hθ_lt_one.le (by omega)
    nlinarith [sq_pos_of_pos hθ_pos]
  have ha₁_sum : Summable a₁ := by
    simpa only [a₁, pow_add, ← mul_assoc] using
      ((summable_geometric_of_lt_one hθ_pos.le hθ_lt_one).mul_right (θ ^ 2)).mul_left 4
  have ha₂0 : ∀ m, 0 ≤ a₂ m := fun m ↦ by dsimp [a₂]; positivity
  have ha₂1 : ∀ m, a₂ m < 1 := fun m ↦ by
    dsimp [a₂]
    have hp : θ ^ (m + 1) ≤ θ ^ 1 := pow_le_pow_of_le_one hθ_pos.le hθ_lt_one.le (by omega)
    nlinarith
  have ha₂_sum : Summable a₂ := by
    simpa only [a₂, pow_succ, ← mul_assoc] using
      ((summable_geometric_of_lt_one hθ_pos.le hθ_lt_one).mul_right θ).mul_left 2
  obtain ⟨hP₁_pos, hP₁_le⟩ := tprod_one_sub_le_finset_prod ha₁0 ha₁1 ha₁_sum
  obtain ⟨hP₂_pos, hP₂_le⟩ := tprod_one_sub_le_finset_prod ha₂0 ha₂1 ha₂_sum
  set P₁ := ∏' m : ℕ, (1 - a₁ m)
  set P₂ := ∏' m : ℕ, (1 - a₂ m)
  let c₀ : ℝ := t 0 / 3
  let c₁ : ℝ := (1 - 2 * θ) / (1 + 2 * θ)
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; linarith [(ht_mem 0).1]
  have hc₀_le : c₀ ≤ 1 := by dsimp [c₀]; linarith [(ht_mem 0).2]
  have hc₁_pos : 0 < c₁ := div_pos (by linarith) (by linarith)
  have hc₁_le : c₁ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  refine ⟨c₀ * c₁ * P₁ * P₂, by positivity, fun n ↦ ?_⟩
  set x : ℝ := t n ^ 2
  have hx_mem : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨sq_pos_of_pos (ht_mem n).1,
    pow_lt_one₀ (ht_mem n).1.le (ht_mem n).2 two_ne_zero⟩
  have hx_ball : (x : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hx_mem.1.le]
    exact hx_mem.2
  have hprod_n : HasProd (fun k : ℕ ↦ ‖Complex.diskBlaschkeFactor (t k : ℂ) (x : ℂ)‖)
      ‖c⁻¹ * B (x : ℂ)‖ :=
    (continuous_norm.continuousAt.tendsto).comp (hprod (x : ℂ) hx_ball) |>.congr fun s ↦ by
      simp only [Function.comp_apply, norm_prod]
  have hnorm_eq : ‖c⁻¹ * B (x : ℂ)‖ = ‖B ((t n : ℂ) ^ 2)‖ := by
    rw [norm_mul, norm_inv, hc, inv_one, one_mul, Complex.ofReal_pow]
  rw [← hnorm_eq]
  refine ge_of_tendsto hprod_n (Eventually.of_forall fun s ↦ ?_)
  let f : ℕ → ℝ := fun k ↦ ‖Complex.diskBlaschkeFactor (t k : ℂ) (x : ℂ)‖
  change c₀ * c₁ * P₁ * P₂ ≤ ∏ k ∈ s, f k
  have hf_eq : ∀ k : ℕ, f k = |t k - x| / (1 - t k * x) := fun k ↦ by
    dsimp [f]
    rw [real_blaschkeFactor_eq (ht_mem k), Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (show 0 < 1 - t k * x by
        nlinarith [(ht_mem k).1, (ht_mem k).2, hx_mem.1, hx_mem.2])]
  have hf_nn : ∀ k : ℕ, 0 ≤ f k := fun _ ↦ norm_nonneg _
  let s₁ := s.filter (fun k ↦ k = n)
  let s₂ := s.filter (fun k ↦ k + 1 = n)
  let s₃ := s.filter (fun k ↦ k + 2 ≤ n)
  let s₄ := s.filter (fun k ↦ n + 1 ≤ k)
  have hpart : s = s₁ ∪ s₂ ∪ s₃ ∪ s₄ := by
    ext k; simp only [s₁, s₂, s₃, s₄, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hk ↦ ?_, by rintro (((⟨hk, _⟩ | ⟨hk, _⟩) | ⟨hk, _⟩) | ⟨hk, _⟩) <;> exact hk⟩
    by_cases h1 : k = n
    · exact Or.inl (Or.inl (Or.inl ⟨hk, h1⟩))
    · by_cases h2 : k + 1 = n
      · exact Or.inl (Or.inl (Or.inr ⟨hk, h2⟩))
      · by_cases h3 : k + 2 ≤ n
        · exact Or.inl (Or.inr ⟨hk, h3⟩)
        · exact Or.inr ⟨hk, by omega⟩
  have hdisj12 : Disjoint s₁ s₂ := Finset.disjoint_filter.mpr fun k _ h1 h2 ↦ by omega
  have hdisj123 : Disjoint (s₁ ∪ s₂) s₃ := Finset.disjoint_left.mpr fun k hk hk3 ↦ by
    simp only [s₁, s₂, s₃, Finset.mem_union, Finset.mem_filter] at hk hk3; omega
  have hdisj1234 : Disjoint (s₁ ∪ s₂ ∪ s₃) s₄ := Finset.disjoint_left.mpr fun k hk hk4 ↦ by
    simp only [s₁, s₂, s₃, s₄, Finset.mem_union, Finset.mem_filter] at hk hk4; omega
  have hprod_split : ∏ k ∈ s, f k =
      (∏ k ∈ s₁, f k) * (∏ k ∈ s₂, f k) * (∏ k ∈ s₃, f k) * (∏ k ∈ s₄, f k) := by
    rw [hpart, Finset.prod_union hdisj1234, Finset.prod_union hdisj123, Finset.prod_union hdisj12]
  rw [hprod_split]
  have hs₁ : c₀ ≤ ∏ k ∈ s₁, f k := by
    by_cases hn : n ∈ s
    · have hs₁_eq : s₁ = {n} := by
        ext k; simp only [s₁, Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, by rintro rfl; exact ⟨hn, rfl⟩⟩
      rw [hs₁_eq, Finset.prod_singleton, hf_eq]
      dsimp [x, c₀]
      have h1mt : 0 < 1 - t n := sub_pos.mpr (ht_mem n).2
      have hden_pos : 0 < 1 + t n + t n ^ 2 := by nlinarith [(ht_mem n).1]
      have hid : |t n - t n ^ 2| / (1 - t n * t n ^ 2) = t n / (1 + t n + t n ^ 2) := by
        rw [abs_of_nonneg (by nlinarith [(ht_mem n).1, (ht_mem n).2]),
          show t n - t n ^ 2 = (1 - t n) * t n by ring,
          show 1 - t n * t n ^ 2 = (1 - t n) * (1 + t n + t n ^ 2) by ring,
          mul_div_mul_left _ _ h1mt.ne']
      rw [hid]
      have ht0_le : t 0 ≤ t n := hstrict_t.monotone (Nat.zero_le n)
      calc t 0 / 3 ≤ t n / 3 := by linarith
        _ ≤ t n / (1 + t n + t n ^ 2) :=
            div_le_div_of_nonneg_left (ht_mem n).1.le hden_pos
              (by nlinarith [(ht_mem n).1, (ht_mem n).2])
    · have hs₁_eq : s₁ = ∅ := Finset.filter_eq_empty_iff.mpr fun k hk ↦ by
        rintro rfl; exact hn hk
      rw [hs₁_eq, Finset.prod_empty]; exact hc₀_le
  have hs₂ : c₁ ≤ ∏ k ∈ s₂, f k := by
    by_cases hmem : ∃ k ∈ s, k + 1 = n
    · rcases hmem with ⟨k, hks, hkn⟩
      have hs₂_eq : s₂ = {k} := by
        ext j; simp only [s₂, Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun hj ↦ by omega, fun hj ↦ hj ▸ ⟨hks, hkn⟩⟩
      rw [hs₂_eq, Finset.prod_singleton, hf_eq]
      have hstep : 1 - t n ≤ θ * (1 - t k) := by simpa [hkn] using hiter k 1
      have h1mk : 0 < 1 - t k := sub_pos.mpr (ht_mem k).2
      have h1mx : 1 - x < 2 * (1 - t n) := by dsimp [x]; nlinarith [(ht_mem n).1, (ht_mem n).2]
      have h2θ : 2 * θ * (1 - t k) < 1 - t k := by nlinarith
      have hxtk : 0 < x - t k := by linarith
      have hnum_ge : (1 - 2 * θ) * (1 - t k) ≤ |t k - x| := by
        rw [abs_sub_comm, abs_of_pos hxtk]; linarith
      have hden_le : 1 - t k * x ≤ (1 + 2 * θ) * (1 - t k) := by
        have h1 : 1 - t k * x = (1 - t k) + t k * (1 - x) := by ring
        have h2 : t k * (1 - x) ≤ 1 * (2 * (1 - t n)) :=
          mul_le_mul (ht_mem k).2.le h1mx.le (by linarith [hx_mem.2]) zero_le_one
        linarith
      have hden_pos : 0 < 1 - t k * x := by
        nlinarith [(ht_mem k).1, (ht_mem k).2, hx_mem.1, hx_mem.2]
      dsimp [c₁]
      rw [div_le_div_iff₀ (by linarith) hden_pos]
      nlinarith
    · have hs₂_eq : s₂ = ∅ := Finset.filter_eq_empty_iff.mpr fun k hk hkn ↦ hmem ⟨k, hk, hkn⟩
      rw [hs₂_eq, Finset.prod_empty]; exact hc₁_le
  have hs₃ : P₁ ≤ ∏ k ∈ s₃, f k := by
    have hk_le : ∀ k ∈ s₃, 1 - a₁ (n - k - 2) ≤ f k := fun k hk ↦ by
      have hkn : k + 2 ≤ n := (Finset.mem_filter.mp hk).2
      have hrn : 1 - t n ≤ θ ^ (n - k) * (1 - t k) := by
        simpa only [show k + (n - k) = n by omega] using hiter k (n - k)
      have hθ2 : θ ^ (n - k) ≤ θ ^ 2 :=
        pow_le_pow_of_le_one hθ_pos.le hθ_lt_one.le (by omega)
      have h1mk : 0 < 1 - t k := sub_pos.mpr (ht_mem k).2
      have h1mx : 1 - x < 2 * (1 - t n) := by dsimp [x]; nlinarith [(ht_mem n).1, (ht_mem n).2]
      have hxtk : 0 < x - t k := by
        have hq : θ ^ 2 < 1 / 4 := by nlinarith
        nlinarith
      have hden_pos : 0 < 1 - t k * x := by
        nlinarith [(ht_mem k).1, (ht_mem k).2, hx_mem.1, hx_mem.2]
      have hden_ge : 1 - t k ≤ 1 - t k * x := by
        have : t k * x ≤ t k * 1 := mul_le_mul_of_nonneg_left hx_mem.2.le (ht_mem k).1.le
        linarith
      have hdev : 1 - f k = (1 + t k) * (1 - x) / (1 - t k * x) := by
        rw [hf_eq, abs_sub_comm, abs_of_pos hxtk, one_sub_div hden_pos.ne']
        congr 1; ring
      have hnum_le : (1 + t k) * (1 - x) ≤ 4 * θ ^ (n - k) * (1 - t k) := by
        have h1 : (1 + t k) * (1 - x) ≤ 2 * (2 * (1 - t n)) :=
          mul_le_mul (by linarith [(ht_mem k).2]) h1mx.le (by linarith [hx_mem.2]) (by norm_num)
        linarith
      have hdev_le : 1 - f k ≤ a₁ (n - k - 2) := by
        dsimp [a₁]
        rw [show n - k - 2 + 2 = n - k by omega, hdev, div_le_iff₀ hden_pos]
        exact hnum_le.trans (mul_le_mul_of_nonneg_left hden_ge
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (pow_nonneg hθ_pos.le (n - k))))
      linarith
    have hinj : Set.InjOn (fun k : ℕ ↦ n - k - 2) s₃ := fun j hj k hk hjk ↦ by
      have hj2 : j + 2 ≤ n := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
      have hk2 : k + 2 ≤ n := (Finset.mem_filter.mp (Finset.mem_coe.mp hk)).2
      dsimp only at hjk; omega
    calc P₁ ≤ ∏ m ∈ s₃.image (fun k ↦ n - k - 2), (1 - a₁ m) := hP₁_le _
      _ = ∏ k ∈ s₃, (1 - a₁ (n - k - 2)) := Finset.prod_image hinj
      _ ≤ ∏ k ∈ s₃, f k := Finset.prod_le_prod₀
          (fun k _ ↦ sub_nonneg.mpr (ha₁1 _).le) hk_le
  have hs₄ : P₂ ≤ ∏ k ∈ s₄, f k := by
    have hk_le : ∀ k ∈ s₄, 1 - a₂ (k - n - 1) ≤ f k := fun k hk ↦ by
      have hnk : n + 1 ≤ k := (Finset.mem_filter.mp hk).2
      have hrk : 1 - t k ≤ θ ^ (k - n) * (1 - t n) := by
        simpa only [show n + (k - n) = k by omega] using hiter n (k - n)
      have hθ1 : θ ^ (k - n) ≤ θ := by
        simpa using pow_le_pow_of_le_one hθ_pos.le hθ_lt_one.le (show 1 ≤ k - n by omega)
      have h1mn : 0 < 1 - t n := sub_pos.mpr (ht_mem n).2
      have h1mx : 1 - t n < 1 - x := by dsimp [x]; nlinarith [(ht_mem n).1, (ht_mem n).2]
      have htkx : 0 < t k - x := by
        have h1 : 1 - t k < 1 - t n := by nlinarith
        linarith
      have hden_pos : 0 < 1 - t k * x := by
        nlinarith [(ht_mem k).1, (ht_mem k).2, hx_mem.1, hx_mem.2]
      have hden_ge : 1 - t n ≤ 1 - t k * x := by
        have : t k * x ≤ 1 * x := mul_le_mul_of_nonneg_right (ht_mem k).2.le hx_mem.1.le
        linarith
      have hdev : 1 - f k = (1 - t k) * (1 + x) / (1 - t k * x) := by
        rw [hf_eq, abs_of_pos htkx, one_sub_div hden_pos.ne']
        congr 1; ring
      have hdev_le : 1 - f k ≤ a₂ (k - n - 1) := by
        dsimp [a₂]
        rw [show k - n - 1 + 1 = k - n by omega, hdev, div_le_iff₀ hden_pos]
        calc (1 - t k) * (1 + x)
            ≤ (θ ^ (k - n) * (1 - t n)) * 2 :=
              mul_le_mul hrk (by linarith [hx_mem.2]) (by linarith [hx_mem.1])
                (mul_nonneg (pow_nonneg hθ_pos.le _) h1mn.le)
          _ = 2 * θ ^ (k - n) * (1 - t n) := by ring
          _ ≤ 2 * θ ^ (k - n) * (1 - t k * x) :=
              mul_le_mul_of_nonneg_left hden_ge (mul_nonneg (by norm_num) (pow_nonneg hθ_pos.le _))
      linarith
    have hinj : Set.InjOn (fun k : ℕ ↦ k - n - 1) s₄ := fun j hj k hk hjk ↦ by
      have hj1 : n + 1 ≤ j := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
      have hk1 : n + 1 ≤ k := (Finset.mem_filter.mp (Finset.mem_coe.mp hk)).2
      dsimp only at hjk; omega
    calc P₂ ≤ ∏ m ∈ s₄.image (fun k ↦ k - n - 1), (1 - a₂ m) := hP₂_le _
      _ = ∏ k ∈ s₄, (1 - a₂ (k - n - 1)) := Finset.prod_image hinj
      _ ≤ ∏ k ∈ s₄, f k := Finset.prod_le_prod₀
          (fun k _ ↦ sub_nonneg.mpr (ha₂1 _).le) hk_le
  have h12 : c₀ * c₁ ≤ (∏ k ∈ s₁, f k) * (∏ k ∈ s₂, f k) :=
    mul_le_mul hs₁ hs₂ hc₁_pos.le (Finset.prod_nonneg fun k _ ↦ hf_nn k)
  have h123 : c₀ * c₁ * P₁ ≤ (∏ k ∈ s₁, f k) * (∏ k ∈ s₂, f k) * (∏ k ∈ s₃, f k) :=
    mul_le_mul h12 hs₃ hP₁_pos.le (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ hf_nn _)
      (Finset.prod_nonneg fun _ _ ↦ hf_nn _))
  exact mul_le_mul h123 hs₄ hP₂_pos.le (mul_nonneg (mul_nonneg
    (Finset.prod_nonneg fun _ _ ↦ hf_nn _) (Finset.prod_nonneg fun _ _ ↦ hf_nn _))
    (Finset.prod_nonneg fun _ _ ↦ hf_nn _))

/-- **Lemma `\label{L:Blaschke}` (`arXiv:2605.30114v3`, Lemma 6.4):** If $B$ is a Blaschke product
whose zeros $(t_n)$ lie in $(0, 1)$ and satisfy $\sup_n (1 - t_{n+1}) / (1 - t_n) < 1/2$, then
$\inf_n |B(t_n^2)| > 0$. -/
theorem lemma_blaschke_inf_pos {t : ℕ → ℝ}
    (ht_mem : ∀ n : ℕ, t n ∈ Set.Ioo (0 : ℝ) 1)
    (hbd : BddAbove (Set.range fun n : ℕ ↦ (1 - t (n + 1)) / (1 - t n)))
    (hsup : sSup (Set.range fun n : ℕ ↦ (1 - t (n + 1)) / (1 - t n)) < 1 / 2)
    {B : ℂ → ℂ}
    (hB : Complex.IsDiskBlaschkeProductWithZeros B (fun n : ℕ ↦ (t n : ℂ))) :
    0 < sInf (Set.range fun n : ℕ ↦ ‖B ((t n : ℂ) ^ 2)‖) ∧
      ∃ δ > 0, ∀ n : ℕ, δ ≤ ‖B ((t n : ℂ) ^ 2)‖ := by
  obtain ⟨c, hc, hprod⟩ := hB.2.2
  obtain ⟨δ, hδ_pos, hδ⟩ := real_blaschke_hasProd_uniform_lower_bound ht_mem hbd hsup hc hprod
  refine ⟨lt_of_lt_of_le hδ_pos ?_, δ, hδ_pos, hδ⟩
  exact le_csInf ⟨‖B ((t 0 : ℂ) ^ 2)‖, Set.mem_range_self 0⟩ (by rintro _ ⟨n, rfl⟩; exact hδ n)

end BlaschkeLowerBound

/-! ### 2. Lemma `\label{L:RK}`: Coanalytic Toeplitz Action on Szegő Kernels -/

section ReproducingKernelAction

/-- **Lemma `\label{L:RK}` (`arXiv:2605.30114v3`, Lemma 6.5):** For $\psi \in H^\infty$ and
$w \in \mathbb{D}$, $T_{\overline{\psi}} k_w = \overline{\psi(w)} k_w$. -/
theorem lemma_adjoint_analyticToeplitz_reproducingKernel
    (ψ : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (w : ball (0 : ℂ) 1) :
    ((analyticToeplitz ψ)†) (HardySpace.reproducingKernel w) =
      starRingEnd ℂ (Complex.evalHInftyDisc ψ w) • HardySpace.reproducingKernel w := by
  refine ext_inner_left ℂ fun f ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm ((analyticToeplitz ψ) f) (HardySpace.reproducingKernel w),
    HardySpace.inner_reproducingKernel,
    diskFunction_analyticToeplitz ψ f (mem_ball_zero_iff.mp w.2), map_mul,
    ← HardySpace.inner_reproducingKernel w f, inner_conj_symm, inner_smul_right]

end ReproducingKernelAction

/-! ### 3. Radial Dilations and Lemma `\label{L:calc}` -/

section RadialDilationAndCalc

private lemma summable_radDil_repr {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (f : HardySpace) :
    Summable fun n : ℕ ↦ ‖(r : ℂ) ^ n * hardyBasis.repr f n‖ ^ 2 := by
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
    (summable_norm_sq_hardyBasis_repr f)
  rw [norm_mul, norm_pow, Complex.norm_of_nonneg hr0, mul_pow]
  have hrn : (r ^ n) ^ 2 ≤ 1 := pow_le_one₀ (pow_nonneg hr0 n) (pow_le_one₀ hr0 hr1.le)
  exact mul_le_of_le_one_left (sq_nonneg _) hrn

private lemma summable_radDil_diskFunction (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (f : HardySpace)
    {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ ((r : ℂ) ^ n * hardyBasis.repr f n) * z ^ n)
      (f.diskFunction ((r : ℂ) * z)) := by
  have hrz : ‖(r : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_of_nonneg hr0]
    exact (mul_le_of_le_one_right hr0 hz.le).trans_lt hr1
  refine (HardySpace.hasSum_diskFunction f hrz).congr_fun fun n ↦ ?_
  rw [← hardyBasis_repr f n, mul_pow]
  ring

/-- Radial dilation $f_r(z) = f(r z)$ on `TauCeti.HardySpace` for $r \in [0, 1)$, as a
contractive continuous linear operator. -/
def hardyRadDil {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) : HardySpace →L[ℂ] HardySpace :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ hardySpaceOfSummable (summable_radDil_repr hr0 hr1 f)
      map_add' := fun f g ↦ by
        refine hardyBasis.repr.injective ?_
        ext n
        simp only [map_add, lp.coeFn_add, Pi.add_apply, hardyBasis_repr_hardySpaceOfSummable,
          mul_add]
      map_smul' := fun c f ↦ by
        refine hardyBasis.repr.injective ?_
        ext n
        simp only [RingHom.id_apply, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          hardyBasis_repr_hardySpaceOfSummable, mul_left_comm] }
    1
    fun f ↦ by
      rw [one_mul]
      change ‖hardySpaceOfSummable (summable_radDil_repr hr0 hr1 f)‖ ≤ ‖f‖
      have hsq : ‖hardySpaceOfSummable (summable_radDil_repr hr0 hr1 f)‖ ^ 2 ≤ ‖f‖ ^ 2 := by
        rw [norm_sq_hardySpaceOfSummable, norm_sq_eq_tsum_hardyBasis_repr]
        refine (summable_radDil_repr hr0 hr1 f).tsum_le_tsum (fun n ↦ ?_)
          (summable_norm_sq_hardyBasis_repr f)
        rw [norm_mul, norm_pow, Complex.norm_of_nonneg hr0, mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (pow_nonneg hr0 n)
          (pow_le_one₀ hr0 hr1.le))
      exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg f) hsq

/-- Explicit formula for `hardyRadDil`. -/
theorem hardyRadDil_def {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (f : HardySpace)
    (hc : Summable fun n : ℕ ↦ ‖(r : ℂ) ^ n * hardyBasis.repr f n‖ ^ 2) :
    hardyRadDil hr0 hr1 f = hardySpaceOfSummable hc := by rfl

/-- Taylor/Fourier coefficients of `hardyRadDil hr0 hr1 f`. -/
@[simp]
theorem hardyBasis_repr_hardyRadDil {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : HardySpace) (n : ℕ) :
    hardyBasis.repr (hardyRadDil hr0 hr1 f) n = (r : ℂ) ^ n * hardyBasis.repr f n := by
  rw [hardyRadDil_def hr0 hr1 f (summable_radDil_repr hr0 hr1 f),
    hardyBasis_repr_hardySpaceOfSummable]

/-- Pointwise disk function `(hardyRadDil hr0 hr1 f).diskFunction z = f.diskFunction (r * z)`. -/
@[simp]
theorem diskFunction_hardyRadDil {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (f : HardySpace)
    {z : ℂ} (hz : ‖z‖ < 1) :
    (hardyRadDil hr0 hr1 f).diskFunction z = f.diskFunction ((r : ℂ) * z) := by
  have h1 := (HardySpace.hasSum_diskFunction (hardyRadDil hr0 hr1 f) hz).congr_fun fun n ↦ by
    rw [← hardyBasis_repr, hardyBasis_repr_hardyRadDil]
  exact h1.unique (summable_radDil_diskFunction r hr0 hr1 f hz)

/-- Radial dilation is a contraction on `TauCeti.HardySpace`. -/
theorem norm_hardyRadDil_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (f : HardySpace) :
    ‖hardyRadDil hr0 hr1 f‖ ≤ ‖f‖ :=
  calc ‖hardyRadDil hr0 hr1 f‖
      ≤ ‖hardyRadDil hr0 hr1‖ * ‖f‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right
        (LinearMap.mkContinuous_norm_le _ zero_le_one _) (norm_nonneg f)
    _ = ‖f‖ := one_mul _

/-- Radial dilation of a Szegő reproducing kernel: $(k_w)_r = k_{r w}$. -/
@[simp]
theorem hardyRadDil_reproducingKernel {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (w : ball (0 : ℂ) 1) :
    hardyRadDil hr0 hr1 (HardySpace.reproducingKernel w) =
      HardySpace.reproducingKernel ⟨(r : ℂ) * w.1, by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0]
        exact (mul_le_of_le_one_right hr0 (mem_ball_zero_iff.mp w.2).le).trans_lt hr1⟩ := by
  refine hardyBasis.repr.injective ?_
  ext n
  rw [hardyBasis_repr_hardyRadDil, HardySpace.hardyBasis_repr_reproducingKernel,
    HardySpace.hardyBasis_repr_reproducingKernel]
  dsimp only
  rw [map_mul, Complex.conj_ofReal, mul_pow]

/-- Radial dilation $\psi_r(z) = \psi(r z)$ on $H^\infty_b(B(0, 1))$ for $r \in [0, 1)$. -/
def hInftyRadDil {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (ψ : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) :
    Complex.HInftyBanachAlg (ball (0 : ℂ) 1) :=
  Complex.toHInftyBanachAlg (f := fun z ↦ Complex.evalHInftyDisc ψ ((r : ℂ) * z))
    (Complex.isBoundedHolomorphicOn_iff.mpr
      ⟨(Complex.differentiableOn_evalHInftyDisc ψ).comp
        ((differentiableOn_const _).mul differentiableOn_id) fun z hz ↦ by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0]
          exact (mul_le_of_le_one_right hr0 (mem_ball_zero_iff.mp hz).le).trans_lt hr1,
        ‖ψ‖, norm_nonneg ψ, fun z _ ↦ Complex.norm_evalHInftyDisc_le ψ _⟩)

/-- Explicit definition of `hInftyRadDil`. -/
theorem hInftyRadDil_def {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (ψ : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) :
    hInftyRadDil hr0 hr1 ψ =
      Complex.toHInftyBanachAlg (f := fun z ↦ Complex.evalHInftyDisc ψ ((r : ℂ) * z))
        (Complex.isBoundedHolomorphicOn_iff.mpr
          ⟨(Complex.differentiableOn_evalHInftyDisc ψ).comp
            ((differentiableOn_const _).mul differentiableOn_id) fun z hz ↦ by
              rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0]
              exact (mul_le_of_le_one_right hr0 (mem_ball_zero_iff.mp hz).le).trans_lt hr1,
            ‖ψ‖, norm_nonneg ψ, fun z _ ↦ Complex.norm_evalHInftyDisc_le ψ _⟩) := by
  rfl

/-- Evaluation of `hInftyRadDil hr0 hr1 ψ` on `ball (0 : ℂ) 1`. -/
@[simp]
theorem evalHInftyDisc_hInftyRadDil {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (ψ : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Complex.evalHInftyDisc (hInftyRadDil hr0 hr1 ψ) z =
      Complex.evalHInftyDisc ψ ((r : ℂ) * z) := by
  rw [hInftyRadDil_def, Complex.evalHInftyDisc_def, Complex.bcfZeroExtend_of_mem _ hz,
    Complex.coe_toHInftyBanachAlg_apply]

private lemma iteratedDeriv_comp_const_mul {g : ℂ → ℂ} (c : ℂ) (n : ℕ) (w : ℂ) :
    iteratedDeriv n (fun z ↦ g (c * z)) w = c ^ n * iteratedDeriv n g (c * w) := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv n (fun z ↦ g (c * z)) =
        fun z ↦ c ^ n * iteratedDeriv n g (c * z) := funext fun z ↦ ih z
    rw [hfun, deriv_const_mul_field, deriv_comp_mul_left c (iteratedDeriv n g) w,
      smul_eq_mul, pow_succ']
    ring

/-- Taylor coefficients of a radial dilation: $\widehat{g_r}(n) = r^n \hat{g}(n)$. -/
private lemma diskTaylorCoeff_radDil (g : ℂ → ℂ) (c : ℂ) (n : ℕ) :
    Complex.diskTaylorCoeff (fun z ↦ g (c * z)) n = c ^ n * Complex.diskTaylorCoeff g n := by
  simp only [Complex.diskTaylorCoeff_def, iteratedDeriv_comp_const_mul, mul_zero]
  ring

/-- Taylor coefficients of `hInftyRadDil hr0 hr1 ψ`. -/
@[simp]
theorem diskTaylorCoeff_hInftyRadDil {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (ψ : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (n : ℕ) :
    Complex.diskTaylorCoeff (Complex.evalHInftyDisc (hInftyRadDil hr0 hr1 ψ)) n =
      (r : ℂ) ^ n * Complex.diskTaylorCoeff (Complex.evalHInftyDisc ψ) n := by
  have heq : ∀ z ∈ ball (0 : ℂ) 1,
      Complex.evalHInftyDisc (hInftyRadDil hr0 hr1 ψ) z =
        Complex.evalHInftyDisc ψ ((r : ℂ) * z) :=
    fun z hz ↦ evalHInftyDisc_hInftyRadDil hr0 hr1 ψ hz
  have hdiff : Complex.diskTaylorCoeff (Complex.evalHInftyDisc (hInftyRadDil hr0 hr1 ψ)) n =
      Complex.diskTaylorCoeff (fun z ↦ Complex.evalHInftyDisc ψ ((r : ℂ) * z)) n := by
    simp only [Complex.diskTaylorCoeff_def]
    congr 1
    exact Filter.EventuallyEq.iteratedDeriv_eq n
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) heq)
  rw [hdiff, diskTaylorCoeff_radDil]

/-- **Observation `\eqref{E:obs}` (`arXiv:2605.30114v3`):** For $u \in H^\infty$, $v \in H^2$, and
$r \in [0, 1)$, $T_{\overline{u}}(v_r) = (T_{\overline{u_r}} v)_r$. -/
theorem adjoint_analyticToeplitz_hardyRadDil (u : Complex.HInftyBanachAlg (ball (0 : ℂ) 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (v : HardySpace) :
    ((analyticToeplitz u)†) (hardyRadDil hr0 hr1 v) =
      hardyRadDil hr0 hr1 (((analyticToeplitz (hInftyRadDil hr0 hr1 u))†) v) := by
  refine hardyBasis.repr.injective ?_
  ext m
  rw [hardyBasis_repr_adjoint_analyticToeplitz, hardyBasis_repr_hardyRadDil,
    hardyBasis_repr_adjoint_analyticToeplitz, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [hardyBasis_repr_hardyRadDil, diskTaylorCoeff_hInftyRadDil, map_mul, map_pow,
    Complex.conj_ofReal, pow_add]
  ring

/-- **Lemma `\label{L:calc}` (`arXiv:2605.30114v3`, Lemma 6.6):** Let $(a, b)$ be a Pythagorean pair
(paper $(b, a)$), $f \in H^2$, and $r \in (0, 1)$. Then $T_{\overline{b}}(f_r) = T_{\overline{a}} g$
for some $g \in H^2$ with
$g(0) = \sum_{n \ge 0} \overline{\hat{\phi}(n)} \hat{f}(n) r^n$. -/
theorem lemma_calc_radDil {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hab : Complex.IsPythagoreanPair a b) (f : HardySpace) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦
      starRingEnd ℂ (Complex.diskTaylorCoeff (smirnovQuot a b) n) *
        hardyBasis.repr f n * (r : ℂ) ^ n) ∧
    ∃ g : HardySpace,
      ((analyticToeplitz b)†) (hardyRadDil hr0.le hr1 f) = ((analyticToeplitz a)†) g ∧
      g.diskFunction 0 = ∑' n : ℕ,
        starRingEnd ℂ (Complex.diskTaylorCoeff (smirnovQuot a b) n) *
          hardyBasis.repr f n * (r : ℂ) ^ n := by
  have hφ_diff : DifferentiableOn ℂ (smirnovQuot a b) (ball (0 : ℂ) 1) :=
    differentiableOn_smirnovQuot hab
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
    (hφ_diff.continuousOn.mono (closedBall_subset_ball hr1))
  have hr_mem : ∀ z ∈ ball (0 : ℂ) 1, (r : ℂ) * z ∈ closedBall (0 : ℂ) r := fun z hz ↦ by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_of_nonneg hr0.le]
    exact mul_le_of_le_one_right hr0.le (mem_ball_zero_iff.mp hz).le
  have hφr_bh : Complex.IsBoundedHolomorphicOn (ball (0 : ℂ) 1)
      (fun z ↦ smirnovQuot a b ((r : ℂ) * z)) :=
    Complex.isBoundedHolomorphicOn_iff.mpr
      ⟨hφ_diff.comp ((differentiableOn_const _).mul differentiableOn_id)
        fun z hz ↦ closedBall_subset_ball hr1 (hr_mem z hz),
        max M 0, le_max_right _ _, fun z hz ↦ (hM _ (hr_mem z hz)).trans (le_max_left _ _)⟩
  let φ_r : Complex.HInftyBanachAlg (ball (0 : ℂ) 1) := Complex.toHInftyBanachAlg hφr_bh
  have hφr_eval : ∀ z ∈ ball (0 : ℂ) 1,
      Complex.evalHInftyDisc φ_r z = smirnovQuot a b ((r : ℂ) * z) := fun z hz ↦ by
    rw [Complex.evalHInftyDisc_def, Complex.bcfZeroExtend_of_mem _ hz,
      Complex.coe_toHInftyBanachAlg_apply]
  have hφr_coeff : ∀ n : ℕ, Complex.diskTaylorCoeff (Complex.evalHInftyDisc φ_r) n =
      (r : ℂ) ^ n * Complex.diskTaylorCoeff (smirnovQuot a b) n := fun n ↦ by
    have heq : Complex.diskTaylorCoeff (Complex.evalHInftyDisc φ_r) n =
        Complex.diskTaylorCoeff (fun z ↦ smirnovQuot a b ((r : ℂ) * z)) n := by
      simp only [Complex.diskTaylorCoeff_def]
      congr 1
      exact Filter.EventuallyEq.iteratedDeriv_eq n
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) hφr_eval)
    rw [heq, diskTaylorCoeff_radDil]
  have hsum : Summable (fun n : ℕ ↦
      starRingEnd ℂ (Complex.diskTaylorCoeff (smirnovQuot a b) n) *
        hardyBasis.repr f n * (r : ℂ) ^ n) := by
    have h0 := (summable_norm_conj_diskTaylorCoeff_mul_hardyBasis_repr φ_r f 0).of_norm
    refine h0.congr fun n ↦ ?_
    rw [hφr_coeff, map_mul, map_pow, Complex.conj_ofReal, zero_add]
    ring
  refine ⟨hsum, hardyRadDil hr0.le hr1 (((analyticToeplitz φ_r)†) f), ?_, ?_⟩
  · have hmul : hInftyRadDil hr0.le hr1 a * φ_r = hInftyRadDil hr0.le hr1 b := by
      apply Subtype.ext; ext z
      have hz := z.2
      have h1 : Complex.evalHInftyDisc (hInftyRadDil hr0.le hr1 a * φ_r) z.1 =
          Complex.evalHInftyDisc (hInftyRadDil hr0.le hr1 b) z.1 := by
        rw [Complex.evalHInftyDisc_mul_of_mem _ _ hz, evalHInftyDisc_hInftyRadDil hr0.le hr1 a hz,
          evalHInftyDisc_hInftyRadDil hr0.le hr1 b hz, hφr_eval z.1 hz, smirnovQuot_apply,
          mul_div_cancel₀ _
            (hab.evalHInftyDisc_ne_zero _ (closedBall_subset_ball hr1 (hr_mem z.1 hz)))]
      simpa only [Complex.evalHInftyDisc_def, Complex.bcfZeroExtend_of_mem _ hz] using h1
    have hadj_mul :
        ((analyticToeplitz (hInftyRadDil hr0.le hr1 a))†) (((analyticToeplitz φ_r)†) f) =
          ((analyticToeplitz (hInftyRadDil hr0.le hr1 b))†) f := by
      rw [← hmul, mul_comm, analyticToeplitz_mul, ContinuousLinearMap.adjoint_comp, comp_apply]
    rw [adjoint_analyticToeplitz_hardyRadDil a hr0.le hr1, hadj_mul,
      ← adjoint_analyticToeplitz_hardyRadDil b hr0.le hr1]
  · have hg0 : (hardyRadDil hr0.le hr1 (((analyticToeplitz φ_r)†) f)).diskFunction 0 =
        hardyBasis.repr (hardyRadDil hr0.le hr1 (((analyticToeplitz φ_r)†) f)) 0 := by
      have hs := (HardySpace.hasSum_diskFunction
        (hardyRadDil hr0.le hr1 (((analyticToeplitz φ_r)†) f))
        (by norm_num : ‖(0 : ℂ)‖ < 1)).congr_fun fun n ↦ by rw [← hardyBasis_repr]
      have hs0 : HasSum (fun n : ℕ ↦
          hardyBasis.repr (hardyRadDil hr0.le hr1 (((analyticToeplitz φ_r)†) f)) n *
            (0 : ℂ) ^ n)
          (hardyBasis.repr (hardyRadDil hr0.le hr1 (((analyticToeplitz φ_r)†) f)) 0) := by
        have h := hasSum_single (0 : ℕ) (f := fun n : ℕ ↦
          hardyBasis.repr (hardyRadDil hr0.le hr1 (((analyticToeplitz φ_r)†) f)) n *
            (0 : ℂ) ^ n) fun n hn ↦ by simp [zero_pow hn]
        simpa only [pow_zero, mul_one] using h
      exact hs.unique hs0
    rw [hg0, hardyBasis_repr_hardyRadDil, pow_zero, one_mul,
      hardyBasis_repr_adjoint_analyticToeplitz]
    refine tsum_congr fun n ↦ ?_
    rw [hφr_coeff, map_mul, map_pow, Complex.conj_ofReal, zero_add]
    ring

end RadialDilationAndCalc

/-! ### 4. Theorem `\label{T:negative}`: General Divergence Counterexample -/

section TheoremNegative

/-- Smirnov membership for $\phi(z) = B(z)^2 \phi_0(z) / (1 - z)^{1/2}$. -/
theorem isDiskSmirnov_blaschkeSq_mul_div_sqrt
    (B : Complex.HInftyBanachAlg (ball (0 : ℂ) 1))
    {φ₀ : ℂ → ℂ} (hφ₀ : Complex.IsDiskSmirnov φ₀) :
    Complex.IsDiskSmirnov fun z : ℂ ↦
      (Complex.evalHInftyDisc B z) ^ 2 * φ₀ z / (1 - z) ^ (1 / 2 : ℂ) := by
  have hB_sm : Complex.IsDiskSmirnov (Complex.evalHInftyDisc B) := Complex.IsDiskSmirnov.of_hInfty B
  have hsqrt : Complex.IsDiskSmirnov (fun z : ℂ ↦ (1 - z) ^ (-(1 / 2 : ℂ))) :=
    Complex.isDiskSmirnov_one_sub_cpow (-(1 / 2 : ℂ))
  refine ((hB_sm.mul hB_sm).mul hφ₀ |>.mul hsqrt).congr fun z _ ↦ ?_
  change (Complex.evalHInftyDisc B z * Complex.evalHInftyDisc B z) * φ₀ z *
      (1 - z) ^ (-(1 / 2 : ℂ)) =
    (Complex.evalHInftyDisc B z) ^ 2 * φ₀ z / (1 - z) ^ (1 / 2 : ℂ)
  rw [← sq, Complex.cpow_neg, ← div_eq_mul_inv]

/-- Existence and uniqueness of the Pythagorean pair $(a, b)$ realizing
$\phi(z) = B(z)^2 \phi_0(z) / (1 - z)^{1/2}$. -/
theorem existsUnique_pythagoreanPair_of_blaschke_smirnov
    (B : Complex.HInftyBanachAlg (ball (0 : ℂ) 1))
    {φ₀ : ℂ → ℂ} (hφ₀ : Complex.IsDiskSmirnov φ₀) :
    ∃! p : Complex.HInftyBanachAlg (ball (0 : ℂ) 1) ×
        Complex.HInftyBanachAlg (ball (0 : ℂ) 1),
      Complex.IsPythagoreanPair p.1 p.2 ∧
        ∀ z ∈ ball (0 : ℂ) 1,
          smirnovQuot p.1 p.2 z =
            (Complex.evalHInftyDisc B z) ^ 2 * φ₀ z / (1 - z) ^ (1 / 2 : ℂ) := by
  simpa only [smirnovQuot_apply] using
    Complex.existsUnique_pythagoreanPair_of_isDiskSmirnov
      (isDiskSmirnov_blaschkeSq_mul_div_sqrt B hφ₀)

private lemma abel_partial_sum_bound {u : ℕ → ℂ} {M : ℝ}
    (hbd : ∀ N : ℕ, ‖∑ m ∈ Finset.range N, u m‖ ≤ M) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hsum : Summable fun m : ℕ ↦ u m * (r : ℂ) ^ m) :
    ‖∑' m : ℕ, u m * (r : ℂ) ^ m‖ ≤ M := by
  let S : ℕ → ℂ := fun N ↦ ∑ m ∈ Finset.range N, u m
  have hS_parts : ∀ N : ℕ,
      ∑ m ∈ Finset.range N, u m * (r : ℂ) ^ m =
        S N * (r : ℂ) ^ N + (1 - (r : ℂ)) * ∑ m ∈ Finset.range N, S (m + 1) * (r : ℂ) ^ m := by
    intro N
    induction N with
    | zero => simp [S]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, mul_add]
      have hSN : u N = S (N + 1) - S N := by
        dsimp [S]; rw [Finset.sum_range_succ, add_sub_cancel_left]
      rw [hSN, pow_succ]
      ring
  have hfin_le : ∀ N : ℕ, ‖∑ m ∈ Finset.range N, u m * (r : ℂ) ^ m‖ ≤ M := fun N ↦ by
    rw [hS_parts N]
    have hgeom : (1 - r) * ∑ m ∈ Finset.range N, r ^ m = 1 - r ^ N := by
      have hr_ne : r - 1 ≠ 0 := by linarith
      rw [geom_sum_eq hr1.ne]
      field_simp [hr_ne]; ring
    calc ‖S N * (r : ℂ) ^ N + (1 - (r : ℂ)) * ∑ m ∈ Finset.range N, S (m + 1) * (r : ℂ) ^ m‖
        ≤ ‖S N * (r : ℂ) ^ N‖ +
            ‖(1 - (r : ℂ)) * ∑ m ∈ Finset.range N, S (m + 1) * (r : ℂ) ^ m‖ := norm_add_le _ _
      _ = ‖S N‖ * r ^ N + (1 - r) * ‖∑ m ∈ Finset.range N, S (m + 1) * (r : ℂ) ^ m‖ := by
          rw [norm_mul, norm_pow, Complex.norm_of_nonneg hr0.le, norm_mul,
            ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_of_nonneg (by linarith)]
      _ ≤ ‖S N‖ * r ^ N + (1 - r) * ∑ m ∈ Finset.range N, ‖S (m + 1) * (r : ℂ) ^ m‖ := by
          gcongr
          exact norm_sum_le _ _
      _ ≤ M * r ^ N + (1 - r) * ∑ m ∈ Finset.range N, (M * r ^ m) := by
          have h1 : ‖S N‖ * r ^ N ≤ M * r ^ N :=
            mul_le_mul_of_nonneg_right (hbd N) (pow_nonneg hr0.le N)
          have h2 : ∑ m ∈ Finset.range N, ‖S (m + 1) * (r : ℂ) ^ m‖ ≤
              ∑ m ∈ Finset.range N, (M * r ^ m) := by
            refine Finset.sum_le_sum fun m _ ↦ ?_
            rw [norm_mul, norm_pow, Complex.norm_of_nonneg hr0.le]
            exact mul_le_mul_of_nonneg_right (hbd (m + 1)) (pow_nonneg hr0.le m)
          nlinarith
      _ = M * r ^ N + M * ((1 - r) * ∑ m ∈ Finset.range N, r ^ m) := by
          rw [← Finset.mul_sum]; ring
      _ = M * r ^ N + M * (1 - r ^ N) := by rw [hgeom]
      _ = M := by ring
  exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hsum.hasSum.tendsto_sum_nat)
    (Eventually.of_forall hfin_le)

private lemma real_blaschke_eval_eq_mul_real {t : ℕ → ℝ}
    (ht_mem : ∀ n : ℕ, t n ∈ Set.Ioo (0 : ℝ) 1) {B : ℂ → ℂ} {c : ℂ} (hc : ‖c‖ = 1)
    (hprod : ∀ w ∈ ball (0 : ℂ) 1,
      HasProd (fun k : ℕ ↦ Complex.diskBlaschkeFactor (t k : ℂ) w) (c⁻¹ * B w))
    {x : ℝ} (hx : (x : ℂ) ∈ ball (0 : ℂ) 1) :
    ∃ R : ℝ, B (x : ℂ) = c * (R : ℂ) ∧ R ^ 2 = ‖B (x : ℂ)‖ ^ 2 := by
  have him_prod : Tendsto (fun s : Finset ℕ ↦
      (∏ k ∈ s, Complex.diskBlaschkeFactor (t k : ℂ) (x : ℂ)).im)
      atTop (𝓝 (c⁻¹ * B (x : ℂ)).im) :=
    Complex.continuous_im.continuousAt.tendsto.comp (hprod (x : ℂ) hx)
  have him_zero : ∀ s : Finset ℕ,
      (∏ k ∈ s, Complex.diskBlaschkeFactor (t k : ℂ) (x : ℂ)).im = 0 := fun s ↦ by
    have hprod_real : (∏ k ∈ s, Complex.diskBlaschkeFactor (t k : ℂ) (x : ℂ)) =
        ((∏ k ∈ s, (t k - x) / (1 - t k * x) : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      exact Finset.prod_congr rfl fun k _ ↦ real_blaschkeFactor_eq (ht_mem k)
    rw [hprod_real, Complex.ofReal_im]
  have him : (c⁻¹ * B (x : ℂ)).im = 0 :=
    tendsto_nhds_unique him_prod (by simpa only [him_zero] using tendsto_const_nhds)
  let R : ℝ := (c⁻¹ * B (x : ℂ)).re
  have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)
  have hB_eq : B (x : ℂ) = c * (R : ℂ) := by
    have hcx : c⁻¹ * B (x : ℂ) = (R : ℂ) := Complex.ext rfl (by simp [him])
    rw [← hcx, ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
  refine ⟨R, hB_eq, ?_⟩
  rw [hB_eq, norm_mul, hc, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private lemma exists_negative_lower_bound_element {φ₀ : ℂ → ℂ}
    (hφ₀_real : ∀ x : ℝ, (x : ℂ) ∈ ball (0 : ℂ) 1 → (φ₀ (x : ℂ)).im = 0)
    (hφ₀_tendsto :
      Filter.Tendsto (fun r : ℝ ↦ (φ₀ (r : ℂ)).re) (𝓝[<] (1 : ℝ)) Filter.atTop)
    {t : ℕ → ℝ} (ht_mem : ∀ n : ℕ, t n ∈ Set.Ioo (0 : ℝ) 1)
    (hbd : BddAbove (Set.range fun n : ℕ ↦ (1 - t (n + 1)) / (1 - t n)))
    (hsup : sSup (Set.range fun n : ℕ ↦ (1 - t (n + 1)) / (1 - t n)) < 1 / 2)
    {B : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hB : Complex.IsDiskBlaschkeProductWithZeros (Complex.evalHInftyDisc B)
      (fun n : ℕ ↦ (t n : ℂ)))
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hab : Complex.IsPythagoreanPair a b)
    (hquot : ∀ z ∈ ball (0 : ℂ) 1,
      smirnovQuot a b z =
        (Complex.evalHInftyDisc B z) ^ 2 * φ₀ z / (1 - z) ^ (1 / 2 : ℂ)) :
    ∃ (F : DeBrangesRovnyakSpace b) (δ : ℝ) (k : ℕ → ℕ),
      0 < δ ∧
      (∀ j : ℕ, δ ^ 2 * (2 : ℝ) ^ j ≤
        ‖∑' m : ℕ, starRingEnd ℂ (Complex.diskTaylorCoeff (smirnovQuot a b) m) *
          hardyBasis.repr (DeBrangesRovnyakSpace.toHardy b F) m * (t (k j) : ℂ) ^ m‖) := by
  obtain ⟨_, δ, hδ_pos, hδ⟩ := lemma_blaschke_inf_pos ht_mem hbd hsup hB
  obtain ⟨c, hc, hprod⟩ := hB.2.2
  obtain ⟨hθ_pos, _, hiter, hstrict_t⟩ := sup_zeroCond_bounds ht_mem hbd hsup
  set θ := sSup (Set.range fun n : ℕ ↦ (1 - t (n + 1)) / (1 - t n))
  have ht_tendsto : Tendsto t atTop (𝓝 1) := by
    have hr_tendsto : Tendsto (fun n : ℕ ↦ 1 - t n) atTop (𝓝 0) := by
      refine squeeze_zero (fun n ↦ sub_nonneg.mpr (ht_mem n).2.le)
        (fun n ↦ by simpa using hiter 0 n) ?_
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ_pos.le (by linarith)).mul_const
        (1 - t 0)
    simpa only [sub_sub_cancel, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hr_tendsto
  have htsq1 : Tendsto (fun n : ℕ ↦ t n ^ 2) atTop (𝓝 1) := by simpa using ht_tendsto.pow 2
  have htsq_tendsto : Tendsto (fun n : ℕ ↦ t n ^ 2) atTop (𝓝[<] (1 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨htsq1,
      Eventually.of_forall fun n ↦ pow_lt_one₀ (ht_mem n).1.le (ht_mem n).2 two_ne_zero⟩
  have hφ_tsq : Tendsto (fun n : ℕ ↦ (φ₀ ((t n ^ 2 : ℝ) : ℂ)).re) atTop atTop :=
    hφ₀_tendsto.comp htsq_tendsto
  obtain ⟨ε, hε, hε_nn⟩ :=
    Metric.mem_nhdsWithin_iff.mp (hφ₀_tendsto.eventually (eventually_ge_atTop 0))
  obtain ⟨n₀, hn₀⟩ := (htsq1.eventually (Metric.ball_mem_nhds 1 hε)).exists
  have hφ_nn_tail : ∀ r : ℝ, t n₀ ^ 2 ≤ r → r < 1 → 0 ≤ (φ₀ (r : ℂ)).re := fun r hr1 hr2 ↦ by
    have hn₀' : 1 - ε < t n₀ ^ 2 := by
      rw [Real.dist_eq, abs_lt] at hn₀
      linarith
    have hball : r ∈ ball (1 : ℝ) ε := by
      rw [mem_ball_iff_norm, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith
    exact hε_nn ⟨hball, hr2⟩
  have h_ex : ∀ (j m : ℕ), ∃ n : ℕ, m ≤ n ∧ (4 : ℝ) ^ j ≤ (φ₀ ((t n ^ 2 : ℝ) : ℂ)).re := by
    intro j m
    obtain ⟨N, hN⟩ := (hφ_tsq.eventually (eventually_ge_atTop ((4 : ℝ) ^ j))).exists_forall_of_atTop
    exact ⟨max m N, le_max_left m N, hN (max m N) (le_max_right m N)⟩
  have hk_ex : ∃ k : ℕ → ℕ, (∀ j : ℕ, n₀ ≤ k j) ∧
      (∀ j : ℕ, (4 : ℝ) ^ j ≤ (φ₀ ((t (k j) ^ 2 : ℝ) : ℂ)).re) := by
    let k : ℕ → ℕ := Nat.rec (Classical.choose (h_ex 0 n₀))
      fun j prev ↦ Classical.choose (h_ex (j + 1) (prev + 1))
    refine ⟨k, fun j ↦ ?_, fun j ↦ ?_⟩
    · induction j with
      | zero => exact (Classical.choose_spec (h_ex 0 n₀)).1
      | succ j ih => exact ih.trans (by
          have h : k j + 1 ≤ k (j + 1) := (Classical.choose_spec (h_ex (j + 1) (k j + 1))).1
          omega)
    · cases j with
      | zero => exact (Classical.choose_spec (h_ex 0 n₀)).2
      | succ j => exact (Classical.choose_spec (h_ex (j + 1) (k j + 1))).2
  obtain ⟨k, hk_ge_n₀, hk_pow⟩ := hk_ex
  let w : ℕ → ball (0 : ℂ) 1 := fun m ↦ ⟨(t m : ℂ), by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg (ht_mem m).1.le]
    exact (ht_mem m).2⟩
  have hB_zero : ∀ m : ℕ, Complex.evalHInftyDisc B (t m : ℂ) = 0 := fun m ↦ by
    have h0 : c⁻¹ * Complex.evalHInftyDisc B (t m : ℂ) = 0 :=
      tendsto_nhds_unique (hprod (t m : ℂ) (w m).2)
        (tendsto_const_nhds.congr' ((eventually_ge_atTop {m}).mono fun s hs ↦
          (Finset.prod_eq_zero (hs (Finset.mem_singleton_self m))
            (Complex.diskBlaschkeFactor_self (t m : ℂ))).symm))
    have hc0 : c⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero))
    exact (mul_eq_zero.mp h0).resolve_left hc0
  have hb_zero : ∀ m : ℕ, Complex.evalHInftyDisc b (t m : ℂ) = 0 := fun m ↦ by
    have hq : smirnovQuot a b (t m : ℂ) = 0 := by
      rw [hquot (t m : ℂ) (w m).2, hB_zero m]
      simp
    have ha_nz := hab.evalHInftyDisc_ne_zero (t m : ℂ) (w m).2
    rw [smirnovQuot_apply, div_eq_zero_iff] at hq
    exact hq.resolve_right ha_nz
  have hb_mem : b ∈ closedBall (0 : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) 1 :=
    mem_closedBall_zero_iff.mpr (Complex.isPythagoreanPair_iff.mp hab).2.1
  let α : ℕ → ℝ := fun j ↦ (1 / 2 : ℝ) ^ j * Real.sqrt (1 - t (k j) ^ 2)
  have hα_pos : ∀ j : ℕ, 0 < α j := fun j ↦
    mul_pos (pow_pos (by norm_num) j)
      (Real.sqrt_pos.mpr (by nlinarith [(ht_mem (k j)).1, (ht_mem (k j)).2]))
  let u : ℕ → DeBrangesRovnyakSpace b := fun j ↦
    α j • DeBrangesRovnyakSpace.reproducingKernel b (w (k j))
  have hu_norm : ∀ j : ℕ, ‖u j‖ = (1 / 2 : ℝ) ^ j := fun j ↦ by
    have hsq1 : 0 < 1 - t (k j) ^ 2 := by nlinarith [(ht_mem (k j)).1, (ht_mem (k j)).2]
    have hnorm_k : ‖DeBrangesRovnyakSpace.reproducingKernel b (w (k j))‖ =
        (Real.sqrt (1 - t (k j) ^ 2))⁻¹ := by
      have hsq := DeBrangesRovnyakSpace.norm_reproducingKernel_sq hb_mem (w (k j))
      have hw_norm : ‖(w (k j) : ℂ)‖ = t (k j) := by
        change ‖(t (k j) : ℂ)‖ = t (k j)
        exact Complex.norm_of_nonneg (ht_mem (k j)).1.le
      rw [hw_norm, show Complex.evalHInftyDisc b (w (k j) : ℂ) = 0 from hb_zero (k j),
        norm_zero, zero_pow two_ne_zero, sub_zero, one_div] at hsq
      rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_inv]
    dsimp [u]
    rw [norm_smul, Real.norm_of_nonneg (hα_pos j).le, hnorm_k]
    dsimp [α]
    rw [mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hsq1).ne', mul_one]
  have hu_sum : Summable u :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).congr
      fun j ↦ (hu_norm j).symm).of_norm
  obtain ⟨F, hF_def⟩ : ∃ F : DeBrangesRovnyakSpace b, F = ∑' j : ℕ, u j := ⟨_, rfl⟩
  obtain ⟨f, hf_def⟩ : ∃ f : HardySpace, f = DeBrangesRovnyakSpace.toHardy b F := ⟨_, rfl⟩
  have hf_eq : f = ∑' j : ℕ, α j • HardySpace.reproducingKernel (w (k j)) := by
    rw [hf_def, hF_def, ContinuousLinearMap.map_tsum _ hu_sum]
    refine tsum_congr fun j ↦ ?_
    dsimp [u]
    rw [map_smul_of_tower (DeBrangesRovnyakSpace.toHardy b) (α j),
      DeBrangesRovnyakSpace.toHardy_reproducingKernel hb_mem (w (k j)),
      show Complex.evalHInftyDisc b (w (k j) : ℂ) = 0 from hb_zero (k j), map_zero, zero_smul,
      sub_zero]
  have hf_sum_H2 : Summable fun j : ℕ ↦ α j • HardySpace.reproducingKernel (w (k j)) := by
    refine (hu_sum.mapL (DeBrangesRovnyakSpace.toHardy b)).congr fun j ↦ ?_
    dsimp [u]
    rw [map_smul_of_tower (DeBrangesRovnyakSpace.toHardy b) (α j),
      DeBrangesRovnyakSpace.toHardy_reproducingKernel hb_mem (w (k j)),
      show Complex.evalHInftyDisc b (w (k j) : ℂ) = 0 from hb_zero (k j), map_zero, zero_smul,
      sub_zero]
  refine ⟨F, δ, k, hδ_pos, fun j₀ ↦ ?_⟩
  rw [← hf_def]
  set r : ℝ := t (k j₀)
  have hr0 : 0 < r := (ht_mem (k j₀)).1
  have hr1 : r < 1 := (ht_mem (k j₀)).2
  let w_dil : ℕ → ball (0 : ℂ) 1 := fun j ↦ ⟨(r : ℂ) * (t (k j) : ℂ), by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0.le,
      Complex.norm_of_nonneg (ht_mem (k j)).1.le]
    exact (mul_le_of_le_one_right hr0.le (ht_mem (k j)).2.le).trans_lt hr1⟩
  have hfr_eq : hardyRadDil hr0.le hr1 f =
      ∑' j : ℕ, α j • HardySpace.reproducingKernel (w_dil j) := by
    rw [hf_eq, ContinuousLinearMap.map_tsum _ hf_sum_H2]
    refine tsum_congr fun j ↦ ?_
    rw [map_smul_of_tower (hardyRadDil hr0.le hr1) (α j), hardyRadDil_reproducingKernel]
  have hfr_sum : Summable fun j : ℕ ↦ α j • HardySpace.reproducingKernel (w_dil j) := by
    refine (hf_sum_H2.mapL (hardyRadDil hr0.le hr1)).congr fun j ↦ ?_
    rw [map_smul_of_tower (hardyRadDil hr0.le hr1) (α j), hardyRadDil_reproducingKernel]
  obtain ⟨M_r, hM_r⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
    ((differentiableOn_smirnovQuot hab).continuousOn.mono (closedBall_subset_ball hr1))
  have hrw_cb : ∀ j : ℕ, (w_dil j : ℂ) ∈ closedBall (0 : ℂ) r := fun j ↦ by
    change (r : ℂ) * (t (k j) : ℂ) ∈ closedBall (0 : ℂ) r
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_of_nonneg hr0.le,
      Complex.norm_of_nonneg (ht_mem (k j)).1.le]
    exact mul_le_of_le_one_right hr0.le (ht_mem (k j)).2.le
  have hkrw_norm : ∀ j : ℕ,
      ‖α j • HardySpace.reproducingKernel (w_dil j)‖ ≤ (1 / 2 : ℝ) ^ j := fun j ↦ by
    rw [norm_smul (α j), Real.norm_of_nonneg (hα_pos j).le, HardySpace.norm_reproducingKernel]
    have hrw_n : ‖(w_dil j : ℂ)‖ = r * t (k j) := by
      change ‖(r : ℂ) * (t (k j) : ℂ)‖ = r * t (k j)
      rw [norm_mul, Complex.norm_of_nonneg hr0.le, Complex.norm_of_nonneg (ht_mem (k j)).1.le]
    rw [hrw_n]
    have hrt_nn : 0 ≤ r * t (k j) := mul_nonneg hr0.le (ht_mem (k j)).1.le
    have hrt_lt : r * t (k j) < 1 :=
      (mul_le_of_le_one_right hr0.le (ht_mem (k j)).2.le).trans_lt hr1
    have hden_pos : 0 < Real.sqrt (1 - (r * t (k j)) ^ 2) :=
      Real.sqrt_pos.mpr (sub_pos.mpr (pow_lt_one₀ hrt_nn hrt_lt two_ne_zero))
    have hsqrt_le : Real.sqrt (1 - t (k j) ^ 2) ≤ Real.sqrt (1 - (r * t (k j)) ^ 2) :=
      Real.sqrt_le_sqrt (sub_le_sub_left
        (pow_le_pow_left₀ hrt_nn (mul_le_of_le_one_left (ht_mem (k j)).1.le hr1.le) 2) 1)
    dsimp [α]
    rw [mul_assoc, ← div_eq_mul_inv]
    exact mul_le_of_le_one_right (pow_nonneg (by norm_num) j)
      ((div_le_one hden_pos).mpr hsqrt_le)
  let g_term : ℕ → HardySpace := fun j ↦
    ((α j : ℂ) * starRingEnd ℂ (smirnovQuot a b (w_dil j : ℂ))) •
      HardySpace.reproducingKernel (w_dil j)
  have hg_norm_sum : Summable fun j : ℕ ↦ ‖g_term j‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
        (max M_r 0))
    have hkr' : α j * ‖HardySpace.reproducingKernel (w_dil j)‖ ≤ (1 / 2 : ℝ) ^ j := by
      have h := hkrw_norm j
      rwa [norm_smul, Real.norm_of_nonneg (hα_pos j).le] at h
    have hnorm_g : ‖g_term j‖ =
        ‖smirnovQuot a b (w_dil j : ℂ)‖ *
          (α j * ‖HardySpace.reproducingKernel (w_dil j)‖) := by
      dsimp only [g_term]
      rw [norm_smul, norm_mul, Complex.norm_of_nonneg (hα_pos j).le, Complex.norm_conj]
      ring
    rw [hnorm_g]
    exact mul_le_mul ((hM_r _ (hrw_cb j)).trans (le_max_left _ _)) hkr'
      (mul_nonneg (hα_pos j).le (norm_nonneg _)) (le_max_right _ _)
  have hg_sum : Summable g_term := Summable.of_norm hg_norm_sum
  obtain ⟨g, hg_def⟩ : ∃ g : HardySpace, g = ∑' j : ℕ, g_term j := ⟨_, rfl⟩
  have hTb_Ta :
      ((analyticToeplitz b)†) (hardyRadDil hr0.le hr1 f) = ((analyticToeplitz a)†) g := by
    rw [hfr_eq, hg_def, ContinuousLinearMap.map_tsum _ hfr_sum,
      ContinuousLinearMap.map_tsum _ hg_sum]
    refine tsum_congr fun j ↦ ?_
    dsimp [g_term]
    rw [map_smul_of_tower ((analyticToeplitz b)†) (α j),
      ContinuousLinearMap.map_smul ((analyticToeplitz a)†)
        ((α j : ℂ) * starRingEnd ℂ (smirnovQuot a b (w_dil j : ℂ))),
      lemma_adjoint_analyticToeplitz_reproducingKernel,
      lemma_adjoint_analyticToeplitz_reproducingKernel,
      ← IsScalarTower.algebraMap_smul ℂ (α j),
      show (algebraMap ℝ ℂ (α j) : ℂ) = (α j : ℂ) from rfl, smul_smul, smul_smul]
    congr 1
    have hmul_ab : Complex.evalHInftyDisc b (w_dil j : ℂ) =
        Complex.evalHInftyDisc a (w_dil j : ℂ) * smirnovQuot a b (w_dil j : ℂ) := by
      rw [smirnovQuot_apply, mul_div_cancel₀ _ (hab.evalHInftyDisc_ne_zero _ (w_dil j).2)]
    rw [hmul_ab, map_mul]
    ring
  obtain ⟨_, g', hg'_eq, hg'_val⟩ := lemma_calc_radDil hab f hr0 hr1
  have hgg' : g = g' := hab.injective_adjoint_analyticToeplitz (hTb_Ta.symm.trans hg'_eq)
  have hg0_eq : g.diskFunction 0 =
      ∑' j : ℕ, (α j : ℂ) * starRingEnd ℂ (smirnovQuot a b (w_dil j : ℂ)) := by
    rw [hg_def, ← HardySpace.diskEvaluation_apply ⟨0, mem_ball_self zero_lt_one⟩
        (∑' j : ℕ, g_term j),
      ContinuousLinearMap.map_tsum _ hg_sum]
    refine tsum_congr fun j ↦ ?_
    dsimp [g_term]
    rw [HardySpace.diskEvaluation_apply, HardySpace.diskFunction_smul,
      HardySpace.diskFunction_reproducingKernel (w_dil j) (by norm_num : ‖(0 : ℂ)‖ < 1),
      mul_zero, sub_zero, inv_one, mul_one]
  let term : ℕ → ℝ := fun j ↦
    α j * (‖Complex.evalHInftyDisc B (w_dil j : ℂ)‖ ^ 2 * (φ₀ (w_dil j : ℂ)).re /
      Real.sqrt (1 - r * t (k j)))
  have hterm_nn : ∀ j : ℕ, 0 ≤ term j := fun j ↦ by
    have hrw_ge : t n₀ ^ 2 ≤ r * t (k j) := by
      have ht1 : t n₀ ≤ r := hstrict_t.monotone (hk_ge_n₀ j₀)
      have ht2 : t n₀ ≤ t (k j) := hstrict_t.monotone (hk_ge_n₀ j)
      simpa only [sq] using mul_le_mul ht1 ht2 (ht_mem n₀).1.le hr0.le
    have hrw_lt : r * t (k j) < 1 :=
      (mul_le_of_le_one_right hr0.le (ht_mem (k j)).2.le).trans_lt hr1
    have hφ_nn : 0 ≤ (φ₀ (w_dil j : ℂ)).re := by
      have h := hφ_nn_tail (r * t (k j)) hrw_ge hrw_lt
      simpa only [Complex.ofReal_mul] using h
    dsimp [term]
    exact mul_nonneg (hα_pos j).le (div_nonneg (mul_nonneg (sq_nonneg _) hφ_nn)
      (Real.sqrt_nonneg _))
  have hterm_eq : ∀ j : ℕ,
      (α j : ℂ) * starRingEnd ℂ (smirnovQuot a b (w_dil j : ℂ)) =
        starRingEnd ℂ (c ^ 2) * (term j : ℂ) := fun j ↦ by
    have hxj : ((r * t (k j) : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
      simpa only [Complex.ofReal_mul] using (w_dil j).2
    obtain ⟨R_j, hB_eq, _⟩ := real_blaschke_eval_eq_mul_real ht_mem hc hprod hxj
    have hB_eq' : Complex.evalHInftyDisc B (w_dil j : ℂ) = c * (R_j : ℂ) := by
      simpa only [Complex.ofReal_mul] using hB_eq
    have hsqrt_pos : 0 < 1 - r * t (k j) :=
      sub_pos.mpr ((mul_le_of_le_one_right hr0.le (ht_mem (k j)).2.le).trans_lt hr1)
    have hcpow_eq :
        (1 - (w_dil j : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt (1 - r * t (k j)) : ℝ) : ℂ) := by
      have hsub : 1 - (w_dil j : ℂ) = ((1 - r * t (k j) : ℝ) : ℂ) := by
        change 1 - (r : ℂ) * (t (k j) : ℂ) = _
        push_cast; rfl
      rw [hsub, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow hsqrt_pos.le, Real.sqrt_eq_rpow]
    have hφ_eq : φ₀ (w_dil j : ℂ) = ((φ₀ (w_dil j : ℂ)).re : ℂ) := by
      have him := hφ₀_real (r * t (k j)) hxj
      refine Complex.ext rfl ?_
      change (φ₀ ((r : ℂ) * (t (k j) : ℂ))).im = 0
      rw [show (r : ℂ) * (t (k j) : ℂ) = ((r * t (k j) : ℝ) : ℂ) from by push_cast; rfl]
      exact him
    have hnorm_B : ‖Complex.evalHInftyDisc B (w_dil j : ℂ)‖ ^ 2 = R_j ^ 2 := by
      rw [hB_eq', norm_mul, hc, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    dsimp [term]
    rw [hnorm_B]
    conv_lhs => rw [hquot (w_dil j : ℂ) (w_dil j).2, hB_eq', hcpow_eq, hφ_eq]
    have hB_sq : (c * (R_j : ℂ)) ^ 2 = c ^ 2 * ((R_j ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hB_sq, mul_assoc, mul_div_assoc, map_mul, ← Complex.ofReal_mul, ← Complex.ofReal_div,
      Complex.conj_ofReal]
    push_cast; ring
  have hterm_sum : Summable term := by
    refine Summable.of_nonneg_of_le hterm_nn (fun j ↦ ?_)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
        (max M_r 0))
    have h1 : ‖(α j : ℂ) * starRingEnd ℂ (smirnovQuot a b (w_dil j : ℂ))‖ = term j := by
      rw [hterm_eq j, norm_mul, Complex.norm_conj, norm_pow, hc, one_pow, one_mul,
        Complex.norm_of_nonneg (hterm_nn j)]
    rw [← h1, norm_mul, Complex.norm_of_nonneg (hα_pos j).le, Complex.norm_conj]
    have hα_le : α j ≤ (1 / 2 : ℝ) ^ j := by
      dsimp [α]
      refine mul_le_of_le_one_right (pow_nonneg (by norm_num) j) ?_
      exact Real.sqrt_le_one.mpr (sub_le_self 1 (sq_nonneg _))
    exact mul_le_mul hα_le ((hM_r _ (hrw_cb j)).trans (le_max_left _ _)) (norm_nonneg _)
      (pow_nonneg (by norm_num) j) |>.trans_eq (mul_comm _ _)
  have htsum_eq :
      (∑' j : ℕ, (α j : ℂ) * starRingEnd ℂ (smirnovQuot a b (w_dil j : ℂ))) =
        starRingEnd ℂ (c ^ 2) * ((∑' j : ℕ, term j : ℝ) : ℂ) := by
    simp_rw [hterm_eq]
    rw [tsum_mul_left, Complex.ofReal_tsum]
  rw [← hg'_val, ← hgg', hg0_eq, htsum_eq, norm_mul, Complex.norm_conj, norm_pow, hc,
    one_pow, one_mul, Complex.norm_of_nonneg (tsum_nonneg hterm_nn)]
  have hj₀_le : term j₀ ≤ ∑' j : ℕ, term j := hterm_sum.le_tsum j₀ fun j _ ↦ hterm_nn j
  refine le_trans ?_ hj₀_le
  dsimp [term, α, w_dil]
  have hrr : r * t (k j₀) = t (k j₀) ^ 2 := by dsimp [r]; ring
  rw [hrr]
  have hsqrt_nz : Real.sqrt (1 - t (k j₀) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by nlinarith [(ht_mem (k j₀)).1, (ht_mem (k j₀)).2])).ne'
  have hcalc : (1 / 2 : ℝ) ^ j₀ * Real.sqrt (1 - t (k j₀) ^ 2) *
      (‖Complex.evalHInftyDisc B ((r : ℂ) * (t (k j₀) : ℂ))‖ ^ 2 *
        (φ₀ ((r : ℂ) * (t (k j₀) : ℂ))).re / Real.sqrt (1 - t (k j₀) ^ 2)) =
      (1 / 2 : ℝ) ^ j₀ * ‖Complex.evalHInftyDisc B ((t (k j₀) : ℂ) ^ 2)‖ ^ 2 *
        (φ₀ ((t (k j₀) ^ 2 : ℝ) : ℂ)).re := by
    have hrt : (r : ℂ) * (t (k j₀) : ℂ) = (t (k j₀) : ℂ) ^ 2 := by dsimp [r]; ring
    have hrt' : (r : ℂ) * (t (k j₀) : ℂ) = ((t (k j₀) ^ 2 : ℝ) : ℂ) := by
      dsimp [r]; push_cast; ring
    rw [hrt]
    conv_lhs => rw [← hrt, hrt']
    field_simp [hsqrt_nz]
    push_cast; ring
  rw [hcalc]
  have hB_sq_ge : δ ^ 2 ≤ ‖Complex.evalHInftyDisc B ((t (k j₀) : ℂ) ^ 2)‖ ^ 2 :=
    pow_le_pow_left₀ hδ_pos.le (hδ (k j₀)) 2
  have hφ_ge : (4 : ℝ) ^ j₀ ≤ (φ₀ ((t (k j₀) ^ 2 : ℝ) : ℂ)).re := hk_pow j₀
  have hmul_ge : (1 / 2 : ℝ) ^ j₀ * δ ^ 2 * (4 : ℝ) ^ j₀ ≤
      (1 / 2 : ℝ) ^ j₀ * ‖Complex.evalHInftyDisc B ((t (k j₀) : ℂ) ^ 2)‖ ^ 2 *
        (φ₀ ((t (k j₀) ^ 2 : ℝ) : ℂ)).re :=
    mul_le_mul (mul_le_mul_of_nonneg_left hB_sq_ge (pow_nonneg (by norm_num) j₀))
      hφ_ge (pow_nonneg (by norm_num) j₀) (by positivity)
  refine le_trans ?_ hmul_ge
  have hpow2 : (1 / 2 : ℝ) ^ j₀ * δ ^ 2 * (4 : ℝ) ^ j₀ = δ ^ 2 * (2 : ℝ) ^ j₀ := by
    rw [mul_comm ((1 / 2 : ℝ) ^ j₀) (δ ^ 2), mul_assoc, ← mul_pow]
    norm_num
  exact hpow2.ge

/-- **Theorem `\label{T:negative}` (`arXiv:2605.30114v3`, Theorem 6.1), parameterized by a given
Pythagorean pair `(a, b)`:** if $\phi_0$ is real on $(-1, 1)$ with
$\lim_{r \to 1^-} \phi_0(r) = \infty$, $B$ is a Blaschke product with zeros $(t_n) \subset (0, 1)$
satisfying $\sup_n (1 - t_{n+1}) / (1 - t_n) < 1/2$, and $(a, b)$ is a Pythagorean pair with
$b/a = B^2 \phi_0 / (1 - z)^{1/2}$, then there exists $F \in \mathcal{H}(b)$ such that
$\sum_{n \ge 0} \overline{\hat{\phi}(n)} \hat{F}(n)$ diverges. -/
theorem theorem_negative_of_pythagoreanPair {φ₀ : ℂ → ℂ}
    (hφ₀_real : ∀ x : ℝ, (x : ℂ) ∈ ball (0 : ℂ) 1 → (φ₀ (x : ℂ)).im = 0)
    (hφ₀_tendsto :
      Filter.Tendsto (fun r : ℝ ↦ (φ₀ (r : ℂ)).re) (𝓝[<] (1 : ℝ)) Filter.atTop)
    {t : ℕ → ℝ} (ht_mem : ∀ n : ℕ, t n ∈ Set.Ioo (0 : ℝ) 1)
    (hbd : BddAbove (Set.range fun n : ℕ ↦ (1 - t (n + 1)) / (1 - t n)))
    (hsup : sSup (Set.range fun n : ℕ ↦ (1 - t (n + 1)) / (1 - t n)) < 1 / 2)
    {B : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hB : Complex.IsDiskBlaschkeProductWithZeros (Complex.evalHInftyDisc B)
      (fun n : ℕ ↦ (t n : ℂ)))
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hab : Complex.IsPythagoreanPair a b)
    (hquot : ∀ z ∈ ball (0 : ℂ) 1,
      smirnovQuot a b z =
        (Complex.evalHInftyDisc B z) ^ 2 * φ₀ z / (1 - z) ^ (1 / 2 : ℂ)) :
    ∃ F : DeBrangesRovnyakSpace b,
      ¬ ∃ s : ℂ, Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        starRingEnd ℂ (Complex.diskTaylorCoeff (smirnovQuot a b) n) *
          hardyBasis.repr (DeBrangesRovnyakSpace.toHardy b F) n)
        Filter.atTop (𝓝 s) := by
  obtain ⟨F, δ, k, hδ_pos, hlower⟩ :=
    exists_negative_lower_bound_element hφ₀_real hφ₀_tendsto ht_mem hbd hsup hB hab hquot
  refine ⟨F, ?_⟩
  rintro ⟨s, hs⟩
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hs 1 zero_lt_one
  set f : HardySpace := DeBrangesRovnyakSpace.toHardy b F
  let S : ℕ → ℂ := fun N ↦ ∑ n ∈ Finset.range N,
    starRingEnd ℂ (Complex.diskTaylorCoeff (smirnovQuot a b) n) * hardyBasis.repr f n
  let M : ℝ := max (‖s‖ + 1) (Finset.sup' (Finset.range (N₀ + 1))
    (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero N₀)) fun N ↦ ‖S N‖)
  have hS_bd : ∀ N : ℕ, ‖S N‖ ≤ M := fun N ↦ by
    by_cases hN : N < N₀ + 1
    · exact (Finset.le_sup' (fun j ↦ ‖S j‖) (Finset.mem_range.mpr hN)).trans (le_max_right _ _)
    · have hge : N₀ ≤ N := by omega
      have hdist : ‖S N - s‖ < 1 := by
        rw [← dist_eq_norm]
        exact hN₀ N hge
      have htri : ‖S N‖ ≤ ‖S N - s‖ + ‖s‖ := by
        simpa only [sub_add_cancel] using norm_add_le (S N - s) s
      exact (by linarith : ‖S N‖ ≤ ‖s‖ + 1).trans (le_max_left _ _)
  obtain ⟨j₀, hj₀⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1 : ℝ) < 2)).const_mul_atTop (sq_pos_of_pos hδ_pos)
    |>.eventually (eventually_gt_atTop M)).exists
  have hk_lt : ∀ m : ℕ, t m ∈ Set.Ioo (0 : ℝ) 1 := ht_mem
  have hsum_j₀ := (lemma_calc_radDil hab f (hk_lt (k j₀)).1 (hk_lt (k j₀)).2).1
  have hup := abel_partial_sum_bound hS_bd (hk_lt (k j₀)).1 (hk_lt (k j₀)).2 hsum_j₀
  have hlo := hlower j₀
  linarith

/-- **Theorem `\label{T:negative}` (`arXiv:2605.30114v3`, Theorem 6.1):** Let $\phi_0 \in N^+$ be
real on $(-1, 1)$ with $\lim_{r \to 1^-} \phi_0(r) = \infty$, let $B$ be a Blaschke product with
zeros $(t_n) \subset (0, 1)$ satisfying $\sup_n (1 - t_{n+1}) / (1 - t_n) < 1/2$, set
$\phi(z) := B(z)^2 \phi_0(z) / (1 - z)^{1/2}$, and let $(a, b)$ be the Pythagorean pair with
$b/a = \phi$. Then there exists $F \in \mathcal{H}(b)$ such that
$\sum_{n \ge 0} \overline{\hat{\phi}(n)} \hat{F}(n)$ diverges. -/
theorem theorem_negative {φ₀ : ℂ → ℂ}
    (hφ₀_smirnov : Complex.IsDiskSmirnov φ₀)
    (hφ₀_real : ∀ x : ℝ, (x : ℂ) ∈ ball (0 : ℂ) 1 → (φ₀ (x : ℂ)).im = 0)
    (hφ₀_tendsto :
      Filter.Tendsto (fun r : ℝ ↦ (φ₀ (r : ℂ)).re) (𝓝[<] (1 : ℝ)) Filter.atTop)
    {t : ℕ → ℝ} (ht_mem : ∀ n : ℕ, t n ∈ Set.Ioo (0 : ℝ) 1)
    (hbd : BddAbove (Set.range fun n : ℕ ↦ (1 - t (n + 1)) / (1 - t n)))
    (hsup : sSup (Set.range fun n : ℕ ↦ (1 - t (n + 1)) / (1 - t n)) < 1 / 2)
    {B : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hB : Complex.IsDiskBlaschkeProductWithZeros (Complex.evalHInftyDisc B)
      (fun n : ℕ ↦ (t n : ℂ))) :
    ∃ a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1),
      Complex.IsPythagoreanPair a b ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        smirnovQuot a b z =
          (Complex.evalHInftyDisc B z) ^ 2 * φ₀ z / (1 - z) ^ (1 / 2 : ℂ)) ∧
      ∃ F : DeBrangesRovnyakSpace b,
        ¬ ∃ s : ℂ, Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
          starRingEnd ℂ (Complex.diskTaylorCoeff (smirnovQuot a b) n) *
            hardyBasis.repr (DeBrangesRovnyakSpace.toHardy b F) n)
          Filter.atTop (𝓝 s) := by
  obtain ⟨⟨a, b⟩, ⟨hab, hquot⟩, _⟩ :=
    existsUnique_pythagoreanPair_of_blaschke_smirnov B hφ₀_smirnov
  obtain ⟨F, hdiv⟩ :=
    theorem_negative_of_pythagoreanPair hφ₀_real hφ₀_tendsto ht_mem hbd hsup hB hab hquot
  exact ⟨a, b, hab, hquot, F, hdiv⟩

end TheoremNegative

end Papers.arxiv_2605_30114

end
